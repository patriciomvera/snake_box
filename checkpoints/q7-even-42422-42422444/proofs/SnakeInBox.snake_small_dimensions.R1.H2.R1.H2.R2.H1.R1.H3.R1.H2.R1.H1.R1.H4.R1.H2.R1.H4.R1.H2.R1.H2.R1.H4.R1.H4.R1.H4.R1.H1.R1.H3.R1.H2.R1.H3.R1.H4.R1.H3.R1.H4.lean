import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s38832 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326257) (lf 7453340372176197894166) (lf 90117)) (node (lf 15235063971) (lf 1008918476045942860) (lf 15235063971) (lf 15235063971)) (node (lf 5570617411) (lf 7379535399074901999670) (lf 5570617411) (lf 5570617411)) (node (lf 15101255887) (lf 6493920521460625080328) (lf 15101255887) (lf 15101255887))) (node (node (lf 79791760605864921497911300) (lf 3424613) (lf 8781541979780278698016) (lf 79791760605864921497911300)) (node (lf 129205167022243) (lf 918820090991149084) (lf 129205167022243) (lf 129205167022243)) (node (lf 13490512069) (lf 8412616119798322495546) (lf 13490512069) (lf 13490512069)) (node (lf 16040911047) (lf 7231916385199915925512) (lf 16040911047) (lf 16040911047))) (node (node (lf 11879456905) (lf 1026906486276390940) (lf 7453367404769078444074) (lf 11879456905)) (node (lf 11879686289) (lf 1008900880973791272) (lf 11879686289) (lf 11879686289)) (node (lf 14027448523) (lf 9150593972437638709312) (lf 14027448523) (lf 14027448523)) (node (lf 16040943791) (lf 7305631306099873546252) (lf 16040943791) (lf 16040943791))) (node (node (lf 120407060603027) (lf 981884783653765174) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524816023593) (lf 1035951066443415592) (lf 66524816023593) (lf 66524816023593)) (node (lf 65426780905495) (lf 8412679184486756958292) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178761) (lf 7453250299084138692628) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138823) (lf 3309887) (lf 7231844337501482516506) (lf 1138823)) (node (lf 15369281699) (lf 1035944471588290644) (lf 15369281699) (lf 15369281699)) (node (lf 55531042086981) (lf 8043681236124437119030) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101206689) (lf 7231799291609604079624) (lf 15101206689) (lf 15101206689))) (node (node (lf 24740957921293) (lf 3285391) (lf 8781415881189735350308) (lf 24740957921293)) (node (lf 130304007577771) (lf 9150404801462079504412) (lf 130304007577771) (lf 130304007577771)) (node (lf 58829040083011) (lf 9150548933142830039098) (lf 58829040083011) (lf 58829040083011)) (node (lf 1892553) (lf 7674728314962298044424) (lf 1892553) (lf 1892553))) (node (node (lf 10403111059) (lf 112159514787880) (lf 7453376419664914595896) (lf 10403111059)) (node (lf 12013838485) (lf 900822184887795752) (lf 12013838485) (lf 12013838485)) (node (lf 12396576851988690042896) (lf 8043735289215570313288) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1666396739890462770) (lf 7674611223571009454092) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1279039888305586188) (lf 1008908580441292858) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911276715) (lf 8043618180232095678508) (lf 105015911276715) (lf 105015911276715)) (node (lf 16577650887) (lf 8412697199984778100822) (lf 16577650887) (lf 16577650887)) (node (lf 3277077) (lf 8781559987581718446100) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3490121) (lf 7674611231267590848538) (lf 1409392645)) (node (lf 127005875364007) (lf 1026940570868416602) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 8634031089679745056822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 6272613635771236352008) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046286980775231620) (lf 3506553) (lf 6494019617145101828134) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 8486403079600620503068) (lf 4228259887) (lf 4228259887)) (node (lf 8634058124478159274122) (lf 8043681241621995257920) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962027) (lf 7010429357724455305228) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1237015) (lf 819749699509993516) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 1053947873035026472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167571) (lf 9150566955237920948296) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 6272568606372032331796) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846487) (lf 1008911878976176192) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405495) (lf 8265042159511796252716) (lf 106115691405495) (lf 106115691405495)) (node (lf 136353804878024) (lf 8486529214475047567450) (lf 136353804878024) (lf 136353804878024)) (node (lf 3440925) (lf 7305631311597431685142) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7231862348606289805445) (lf 3490133) (lf 6494001599448057430048) (lf 7231862348606289805445)) (node (lf 10920724719606218145828) (lf 1035953267681312868) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 127008023060679) (lf 8486529194683838267446) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 7453223270889304653832) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 819740903416971292) (lf 7674674288259443916838) (lf 1187857)) (node (lf 16040452263) (lf 8412724189696705167388) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323533) (lf 8486457142587358347328) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 7674521151578461880332) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825393673) (lf 1026915282369413164) (lf 3825393673) (lf 3825393673)) (node (lf 135802505322647) (lf 963886874261880872) (lf 135802505322647) (lf 135802505322647)) (node (lf 186922681647124) (lf 9150539935839179931724) (lf 186922681647124) (lf 186922681647124)) (node (lf 2023615) (lf 6272613642368306118676) (lf 2023615) (lf 2023615))) (node (node (lf 105563922071696) (lf 1008916276754251848) (lf 105563922071696) (lf 105563922071696)) (node (lf 11806208975238511067168) (lf 9150539918246993887276) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 120410684874907) (lf 5682227753418909384712) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457321) (lf 7453232285785140805654) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 7674728322658879438870) (lf 155659)) (node (lf 12013887651) (lf 1035940073810214988) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 7379562420672666271798) (lf 14161584323) (lf 14161584323)) (node (lf 1794263) (lf 7305577260705321746440) (lf 1794263) (lf 1794263))) (node (node (lf 109960357789828) (lf 3359079) (lf 6494001601647080685604) (lf 109960357789828)) (node (lf 8633913990596238000266) (lf 1053928081825529884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1646791) (lf 8265060181606887161914) (lf 1646791) (lf 1646791)) (node (lf 15503777959) (lf 7010591485112017682440) (lf 15503777959) (lf 15503777959))) (node (node (lf 14027202705) (lf 1116978478555529244) (lf 8781559999676346351658) (lf 14027202705)) (node (lf 3959873587) (lf 837769590141796392) (lf 3959873587) (lf 3959873587)) (node (lf 13893198023) (lf 8634112159970596012096) (lf 13893198023) (lf 13893198023)) (node (lf 1958065) (lf 6789140486433576091660) (lf 1958065) (lf 1958065))) (node (node (lf 981870491076804746) (lf 1026920779927552054) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953526455) (lf 1117018059967332392) (lf 12953526455) (lf 12953526455)) (node (lf 1540295949585793046) (lf 8634058127770183745620) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3326217) (lf 7231952420594004721684) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3178821) (lf 6272631660065350516762) (lf 1204363)) (node (lf 15369281669) (lf 1117009265149542484) (lf 15369281669) (lf 15369281669)) (node (lf 117111478853827) (lf 8633977046484216512566) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101206689) (lf 8781325793804024987656) (lf 15101206689) (lf 15101206689))) (node (node (lf 80999653353768227677749252) (lf 3359091) (lf 7305703376888051138596) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 7379562406379015110684) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291179273090748661770) (lf 8412724206189379584058) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16711983305) (lf 8781541966586139164680) (lf 16711983305) (lf 16711983305))) (node (node (lf 14161240211) (lf 117657073008680) (lf 7453367415764194721854) (lf 14161240211)) (node (lf 101167016476820) (lf 981886979388424232) (lf 101167016476820) (lf 101167016476820)) (node (lf 14027448521) (lf 8634031099575349706824) (lf 14027448521) (lf 14027448521)) (node (lf 1859795) (lf 7231952416195958210572) (lf 1859795) (lf 1859795))) (node (node (lf 86322065875085) (lf 1053944576715079738) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155454618) (lf 9150422824656682041388) (lf 104466155454618) (lf 104466155454618)) (node (lf 14430150857) (lf 8412724221582542372950) (lf 14430150857) (lf 14430150857)) (node (lf 3277079) (lf 6272586621870053474326) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 7453313352777456877594) (lf 4630683653)) (node (lf 1035927981531652230) (lf 1035947767908483083) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1630279) (lf 8412679167994082541622) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 7231844327605877866504) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647199) (lf 3383707) (lf 7453250308979743342630) (lf 647199)) (node (lf 7449468971) (lf 8265060165114212745244) (lf 7449468971) (lf 7449468971)) (node (lf 42336231399437) (lf 8633977051981774651456) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458690218) (lf 7674512144379207122956) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5838921751) (lf 900814492802809900) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 963880277192015912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430150867) (lf 9150593976835685220424) (lf 14430150867) (lf 14430150867)) (node (lf 2023607) (lf 7305586274501646270484) (lf 2023607) (lf 2023607))) (node (node (lf 4228112407) (lf 1035933474257109003) (lf 4228112407) (lf 4228112407)) (node (lf 12953575599) (lf 9150485875051465343020) (lf 12953575599) (lf 12953575599)) (node (lf 50033349713947) (lf 9150639022727563657306) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178785) (lf 6272631657866327261206) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 3424599) (lf 7453277327278972731424) (lf 319495)) (node (lf 1400875) (lf 1117018060974129252) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 9150620988537844842550) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 6789149491433807593480) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 900805696441352220) (lf 7305793449980110340134) (lf 5435957261)) (node (lf 35737416605737) (lf 8486529180390187106332) (lf 35737416605737) (lf 35737416605737)) (node (lf 8117504253868195217548) (lf 8265105220901695832128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1648378493627121710) (lf 6272586616372495335436) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 3825475593) (lf 1053936880133685292) (lf 3825475593) (lf 3825475593)) (node (lf 9076653869361651925142) (lf 1053958868151468072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916741) (lf 9150566957436944203852) (lf 14295916741) (lf 14295916741)) (node (lf 991297) (lf 7305631310497920057364) (lf 991297) (lf 991297))) (node (node (lf 123158188531856) (lf 1035937874518523976) (lf 123158188531856) (lf 123158188531856)) (node (lf 106115288670369) (lf 8265123224305089069100) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832853197) (lf 6272523563778688778248) (lf 14832853197) (lf 14832853197)) (node (lf 3244331) (lf 7305676347593705472022) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 8781559988681230073878) (lf 548883)) (node (lf 24741763391493) (lf 963886877550231636) (lf 24741763391493) (lf 24741763391493)) (node (lf 15235342531) (lf 8265006136212335362102) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 5682272789415183171592) (lf 1843297) (lf 1843297))) (node (node (lf 221195) (lf 3359083) (lf 7305658340891777351716) (lf 221195)) (node (lf 26941055131661) (lf 7822194192156302082076) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646789) (lf 8265096210403906191418) (lf 1646789) (lf 1646789)) (node (lf 135805726941383) (lf 7674674271766769500168) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1812111379) (lf 100059182333963) (lf 7674728336952530599984) (lf 1812111379)) (node (lf 1466515) (lf 954863182198259752) (lf 1466515) (lf 1466515)) (node (lf 16040714439) (lf 7896125307828606435400) (lf 16040714439) (lf 16040714439)) (node (lf 1712305) (lf 6272640659568023879692) (lf 1712305) (lf 1712305))) (node (node (lf 1286173) (lf 1116992772206690358) (lf 1286173) (lf 1286173)) (node (lf 136352328261814) (lf 7379517379178834346028) (lf 136352328261814) (lf 136352328261814)) (node (lf 1761479) (lf 8634085149367948017748) (lf 1761479) (lf 1761479)) (node (lf 3293453) (lf 7453340371076686266388) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3342661) (lf 7453223280784909303834) (lf 1597587)) (node (lf 56627600613411) (lf 1008923973604081750) (lf 56627600613411) (lf 56627600613411)) (node (lf 125908377215173) (lf 8265060179407863906358) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181492323) (lf 6272586614173472079880) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293082253) (lf 3506547) (lf 7231952429390097743908) (lf 95118293082253)) (node (lf 792728653582860428) (lf 8633941003393546321948) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129207314784459) (lf 8486529196882861523002) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076801099) (lf 5534689831825006821388) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5704491029) (lf 123154631229480) (lf 7674755369545411149892) (lf 5704491029)) (node (lf 34638441930791) (lf 1116994970222805032) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912724066449) (lf 8412679177889687191624) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 7674728317161321299980) (lf 2023543) (lf 2023543))) (node (node (lf 121506840682637) (lf 900825483422728203) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 8043645201829859950636) (lf 1564735) (lf 1564735)) (node (lf 16711868617) (lf 9150611998930776129622) (lf 16711868617) (lf 16711868617)) (node (lf 3522841) (lf 7305604289999667413014) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 7674728324857902694426) (lf 11074084997)) (node (lf 22542605918217) (lf 1026943869403299936) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630687899719) (lf 8265123229802647207990) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603336999258325028) (lf 8781370829800298774536) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1433745) (lf 9060024331) (lf 7231916401692590342182) (lf 1433745)) (node (lf 11879702699) (lf 8265096193911231774748) (lf 11879702699) (lf 11879702699)) (node (lf 1495237412451287052) (lf 8265060184905422045248) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1941739) (lf 6051207673089068548108) (lf 1941739) (lf 1941739))) (node (node (lf 117657878806662) (lf 954857688331354156) (lf 117657878806662) (lf 117657878806662)) (node (lf 105015777091735) (lf 1035937872303685672) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698602707) (lf 8634112164368642523208) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 6125012668180596998164) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293661) (lf 1116998270033264704) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144299327662) (lf 8633995055385167888428) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1558295504352788506) (lf 8634112177562782056544) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326245) (lf 7231862349700968775702) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1368199) (lf 3473755) (lf 7453313356075991760928) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 1117019160485757030) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453701) (lf 8412580091001303466042) (lf 44535120453701) (lf 44535120453701)) (node (lf 65427854647335) (lf 7674593206973476683784) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 3288604689) (lf 954848892238331932) (lf 7674737338654227218470) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 9150620974244193681436) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8707854109071898083468) (lf 9150548936441364922432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958123) (lf 7231817308207136849932) (lf 1958123) (lf 1958123))) (node (node (lf 1269787) (lf 864791193073483830) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 1026938369496236072) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 9150593979034708475980) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 7674584206371291693076) (lf 3195139) (lf 3195139))) (node (node (lf 2886000675) (lf 1117002668079775816) (lf 2886000675) (lf 2886000675)) (node (lf 869299194036617376) (lf 8486511174787770613804) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101304989) (lf 7305541231908302716936) (lf 15101304989) (lf 15101304989)) (node (lf 3391789) (lf 7674638250666331865110) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 6272613645666841002010) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 1008922873824018516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 6272568599774962565128) (lf 15101305041) (lf 15101305041))) (node (node (lf 1269899) (lf 3506539) (lf 6789167521225479897124) (lf 1269899)) (node (lf 1351106279510458380) (lf 7379517370382741323804) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027399305) (lf 9150539925943575281722) (lf 14027399305) (lf 14027399305)) (node (lf 1892581) (lf 7453340364479616499720) (lf 1892581) (lf 1892581))) (node (node (lf 10134659219) (lf 109960223064104) (lf 7453340390867895566392) (lf 10134659219)) (node (lf 12550824099) (lf 1026920777309929512) (lf 12550824099) (lf 12550824099)) (node (lf 53331750412361) (lf 8486421118188385828936) (lf 53331750412361) (lf 53331750412361)) (node (lf 974899) (lf 6494019602851450667020) (lf 974899) (lf 974899))) (node (node (lf 18143888187405) (lf 918836587893719098) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629418) (lf 9150404810258172526636) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14430036119) (lf 9150611997831264501844) (lf 14430036119) (lf 14430036119)) (node (lf 3244303) (lf 8781532965983954173972) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3293511) (lf 6494019610548032061466) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 1053959969877868630) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311429) (lf 8043735279319965663286) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 7453178234893030866952) (lf 15772459235) (lf 15772459235))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 7453367401470543560740) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 7896107269240841109532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8043708269824413548682) (lf 9150639005135377612858) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545428901930) (lf 6124985642184786214924) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10537312389) (lf 126453166161960) (lf 10537312389) (lf 10537312389)) (node (lf 30239992635415) (lf 963875879145439272) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027399313) (lf 8265123239698251857992) (lf 14027399313) (lf 14027399313)) (node (lf 7986798679) (lf 8781559983183671934988) (lf 7986798679) (lf 7986798679))) (node (node (lf 990879889489084556) (lf 954868683179196480) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 96111964126363120197550110) (lf 7527172396562072010796) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16711950537) (lf 8412724223781565628506) (lf 16711950537) (lf 16711950537)) (node (lf 3277083) (lf 6272613643467817746454) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 6272631663363885400096) (lf 13221601413)) (node (lf 31339370061861) (lf 1053965467167572064) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217785703672605851654) (lf 8412724203990356328502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789637) (lf 6789140484234552836104) (lf 15369789637) (lf 15369789637))) (node (node (lf 1433735) (lf 126452897726475) (lf 7010591501604692099110) (lf 1433735)) (node (lf 11745452199) (lf 8412679153700431380508) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871749) (lf 7896161332227578953792) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941733) (lf 6789077436038792790028) (lf 1941733) (lf 1941733))) (node (node (lf 1543675913) (lf 981879286095626284) (lf 1543675913) (lf 1543675913)) (node (lf 105015642841255) (lf 981896874993221672) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569875) (lf 8043735291414593568844) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 7231817312605183361044) (lf 1941725) (lf 1941725))) (node (node (lf 106113677893777) (lf 954873081494143048) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356162593) (lf 8265096202707324796972) (lf 35738356162593) (lf 35738356162593)) (node (lf 121510733373595) (lf 9150639028225121796196) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260711) (lf 6272640665065582018582) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4899020805) (lf 3440993) (lf 7305793446681575456800) (lf 4899020805)) (node (lf 102816082665643) (lf 1117021359777448042) (lf 102816082665643) (lf 102816082665643)) (node (lf 1477220814650114056) (lf 7822320309438543102010) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040911075) (lf 7231889363602151653384) (lf 16040911075) (lf 16040911075))) (node (node (lf 10805715085) (lf 981870490002604060) (lf 7453277332776530870314) (lf 10805715085)) (node (lf 11879702701) (lf 900814488306286632) (lf 11879702701) (lf 11879702701)) (node (lf 7449747535) (lf 9150566950839874437184) (lf 7449747535) (lf 7449747535)) (node (lf 1958095) (lf 6272613637970259607564) (lf 1958095) (lf 1958095))) (node (node (lf 85231410240267290920763402) (lf 918834388870463542) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825655849) (lf 1026940568519524392) (lf 3825655849) (lf 3825655849)) (node (lf 121510330671253) (lf 9150621000632472748108) (lf 121510330671253) (lf 121510330671253)) (node (lf 3350935) (lf 7453232284685629177876) (lf 3350935) (lf 3350935))) (node (node (lf 87650737709102135901454371) (lf 963882479772155980) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5033730115) (lf 8634112148975479734316) (lf 5033730115) (lf 5033730115)) (node (lf 8265136760400524181660) (lf 5682263782215928414216) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211569) (lf 7453313350578433622038) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 7674701301061115166742) (lf 155653)) (node (lf 11476983971) (lf 1026932874287022156) (lf 11476983971) (lf 11476983971)) (node (lf 6644359235) (lf 8264979114614571089974) (lf 6644359235) (lf 6644359235)) (node (lf 1843415) (lf 6789068426640514777096) (lf 1843415) (lf 1843415))) (node (node (lf 79174032212100) (lf 3457381) (lf 7674755349754201849888) (lf 79174032212100)) (node (lf 6862972516324592599178) (lf 963856087935942684) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 110514274869385) (lf 8486403096093294919738) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 7305703361494888349704) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026940553) (lf 1035913683047514123) (lf 7674728333653995716650) (lf 14026940553)) (node (lf 12953460881) (lf 1035922479140667432) (lf 12953460881) (lf 12953460881)) (node (lf 14027448519) (lf 8486529200181396406336) (lf 14027448519) (lf 14027448519)) (node (lf 1958125) (lf 7453205258689818394636) (lf 1958125) (lf 1958125))) (node (node (lf 120409073885339) (lf 1008906381149601846) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120705081) (lf 1053965465221333032) (lf 8120705081) (lf 8120705081)) (node (lf 1540295949585891398) (lf 8634040113371674230868) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3211529) (lf 7231916391796985692180) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3350935) (lf 7305631313796454940698) (lf 1204359)) (node (lf 11611185285) (lf 1035944469373550603) (lf 11611185285) (lf 11611185285)) (node (lf 97926090784102505085681668) (lf 8265042165009354391606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305041) (lf 7305586267904576503816) (lf 15101305041) (lf 15101305041))) (node (node (lf 42334217707533) (lf 3309935) (lf 6789194542823244169252) (lf 42334217707533)) (node (lf 95119232770189) (lf 8264979100320919928860) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979623499) (lf 8265123232001670463546) (lf 58829979623499) (lf 58829979623499)) (node (lf 16711999689) (lf 8781532959386884407304) (lf 16711999689) (lf 16711999689))) (node (node (lf 12013723795) (lf 116557292929064) (lf 7674737348549831868472) (lf 12013723795)) (node (lf 12416491669) (lf 918836583665713192) (lf 12416491669) (lf 12416491669)) (node (lf 12396644407632502292496) (lf 8265096218100487585864) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023651) (lf 6789194529629104635916) (lf 2023651) (lf 2023651))) (node (node (lf 88521223397525) (lf 1026922978950807610) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911211163) (lf 8264979109117012951084) (lf 105015911211163) (lf 105015911211163)) (node (lf 14430036119) (lf 8486484176279750525014) (lf 14430036119) (lf 14430036119)) (node (lf 3162391) (lf 5903651740395191353366) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 8781415875692177211418) (lf 2483134469)) (node (lf 819750800901554310) (lf 1026940568519524363) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670170696942895236) (lf 9150539923744552026166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 6493974564656153624584) (lf 15504007331) (lf 15504007331))) (node (node (lf 253969) (lf 3187075) (lf 6789167522324991524902) (lf 253969)) (node (lf 7449485359) (lf 8633977032190565351452) (lf 7449485359) (lf 7449485359)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 7231790286609372577804) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3691175955) (lf 837764098019508268) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407855654) (lf 1116998268757737512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107603027) (lf 8412724213885960978504) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 6493929535256949604372) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228128799) (lf 1026926277217255488) (lf 4228128799) (lf 4228128799)) (node (lf 12953575611) (lf 8412616112101741101100) (lf 12953575611) (lf 12953575611)) (node (lf 136354475983048) (lf 9150612001129799385178) (lf 136354475983048) (lf 136354475983048)) (node (lf 3473693) (lf 7453205264187376533526) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3539285) (lf 6789149504627947126816) (lf 1105927)) (node (lf 10920724715757726105608) (lf 1035953265466703883) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 127008023044291) (lf 8634103147273783115830) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369543845) (lf 7674584199774221926408) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140957193) (lf 837755301926486044) (lf 8781478932684030279718) (lf 1140957193)) (node (lf 16040583343) (lf 8486511165991677591580) (lf 16040583343) (lf 16040583343)) (node (lf 121509793800333) (lf 8634031095177303195712) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 5903651734897633214476) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214764553) (lf 1035922481355735084) (lf 2214764553) (lf 2214764553)) (node (lf 135801968320663) (lf 981901273039798312) (lf 135801968320663) (lf 135801968320663)) (node (lf 1531270608053633044) (lf 8043744298613848326220) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1958079) (lf 6789122476433113088020) (lf 1958079) (lf 1958079))) (node (node (lf 123156108116112) (lf 1008916277022687304) (lf 123156108116112) (lf 123156108116112)) (node (lf 106115691389105) (lf 8043744281021662281772) (lf 106115691389105) (lf 106115691389105)) (node (lf 990912328639266970) (lf 5903588682303826657288) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522857) (lf 7674593214670058078230) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 286731) (lf 3522871) (lf 7453376400973216923670) (lf 286731)) (node (lf 15235113123) (lf 1053954472319729740) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 7527136373262611120182) (lf 15235326147) (lf 15235326147)) (node (lf 1794255) (lf 7453151213295266594824) (lf 1794255) (lf 1794255))) (node (node (lf 109960827576454) (lf 3408231) (lf 6789149506826970382372) (lf 109960827576454)) (node (lf 8633913991695749628042) (lf 1116978477548240924) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490512009) (lf 8412634134196832010298) (lf 13490512009) (lf 13490512009)) (node (lf 131407143526599) (lf 7231952413996934955016) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7674638256168252833928) (lf 1116978478823964700) (lf 7453313364872084783152) (lf 7674638256168252833928)) (node (lf 1499315) (lf 864791188308672552) (lf 1499315) (lf 1499315)) (node (lf 1695947) (lf 9150620994035402981440) (lf 1695947) (lf 1695947)) (node (lf 1941713) (lf 7010501415318493364236) (lf 1941713) (lf 1941713))) (node (node (lf 981886983818403978) (lf 1035927978913873974) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16711622839) (lf 1117019159478976552) (lf 16711622839) (lf 16711622839)) (node (lf 1761491) (lf 9150566961834990714964) (lf 1761491) (lf 1761491)) (node (lf 3178765) (lf 7305739396888977145876) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3195205) (lf 6493992588950267789338) (lf 1335435)) (node (lf 1026915284114751620) (lf 981902375571374166) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289283) (lf 9150485880549023481910) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 5903651732698609958920) (lf 1859683) (lf 1859683))) (node (node (lf 81000833945388945089052676) (lf 3391859) (lf 7453277329477995986980) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 7896071240443822080028) (lf 130304007577765) (lf 130304007577765)) (node (lf 99740291233317385788735498) (lf 8486511182484352008250) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040009) (lf 7674755336560062316552) (lf 2040009) (lf 2040009))) (node (node (lf 7748434236364146507923) (lf 119855827861544) (lf 7453376422963449479230) (lf 7748434236364146507923)) (node (lf 11946721428) (lf 1008908577555300392) (lf 11946721428) (lf 11946721428)) (node (lf 15101206735) (lf 9150539933640156676168) (lf 15101206735) (lf 15101206735)) (node (lf 1859763) (lf 7453313345080875483148) (lf 1859763) (lf 1859763))) (node (node (lf 121506572230805) (lf 1116994971229945914) (lf 121506572230805) (lf 121506572230805)) (node (lf 104466155389082) (lf 7379562415175108132908) (lf 104466155389082) (lf 104466155389082)) (node (lf 16711868629) (lf 9150593984532266614870) (lf 16711868629) (lf 16711868629)) (node (lf 3293463) (lf 6493947550754970746902) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 7674674281662374150170) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 1053962168901124186) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47833655337027) (lf 8486466144289054965814) (lf 47833655337027) (lf 47833655337027)) (node (lf 1876069) (lf 7305631303900850290696) (lf 1876069) (lf 1876069))) (node (node (lf 81605370723245044590002182) (lf 85771235328007) (lf 7674611237864660615206) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 8412634117704157593628) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 9150485886046581620800) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458493610) (lf 8781316788803793485836) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84023517546408279781031942) (lf 918828891043889196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 981894675969933352) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698586323) (lf 8486529204579442917448) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 7453160227091591118868) (lf 16577781975) (lf 16577781975))) (node (node (lf 1318945) (lf 1053947874981527616) (lf 1318945) (lf 1318945)) (node (lf 12819325111) (lf 7822338316140471222316) (lf 12819325111) (lf 12819325111)) (node (lf 190221619183690) (lf 8486529217773582450784) (lf 190221619183690) (lf 190221619183690)) (node (lf 3359011) (lf 6493992586751244533782) (lf 3359011) (lf 3359011)))) (node (node (node (lf 581639) (lf 3359067) (lf 7010591498306157215776) (lf 581639)) (node (lf 32438747504683) (lf 1117018061242564708) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486466157489772093574) (lf 9150639002936354357302) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 61029808365607) (lf 7231871349203642138632) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 2214731785) (lf 900805696709787676) (lf 7453367402570055188518) (lf 2214731785)) (node (lf 26941055115281) (lf 8634103132980131954716) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707800064226900869260) (lf 8412679173491640680512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1648378493358686254) (lf 6493947545257412608012) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1261038684136980500) (lf 1116987274648551468) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 9076626847213796245654) (lf 1117009263874179112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916693) (lf 8412724216084984234060) (lf 14295916693) (lf 14295916693)) (node (lf 794689) (lf 7453205263087864905748) (lf 794689) (lf 794689))) (node (node (lf 1335331) (lf 1035937872303685643) (lf 1335331) (lf 1335331)) (node (lf 106115624272048) (lf 8634058105779951190060) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832853149) (lf 6493884492663606050824) (lf 14832853149) (lf 14832853149)) (node (lf 3260715) (lf 7453250300183650320406) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548899) (lf 3440955) (lf 8781587010278994346006) (lf 548899)) (node (lf 55528357437477) (lf 963886877818667092) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161633475) (lf 8412580088802280210486) (lf 14161633475) (lf 14161633475)) (node (lf 6510223393) (lf 5903633718300100444168) (lf 6510223393) (lf 6510223393))) (node (node (lf 352267) (lf 3391851) (lf 7453232293481722200100) (lf 352267)) (node (lf 24741897609229) (lf 8412490002516081475612) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490495625) (lf 8412670162993851039802) (lf 13490495625) (lf 13490495625)) (node (lf 135805726941351) (lf 8781478916191355863048) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1812127763) (lf 100064886702120) (lf 7453376415266868084784) (lf 1812127763)) (node (lf 12550856883) (lf 963870381587218472) (lf 12550856883) (lf 12550856883)) (node (lf 1958095) (lf 8043699260418551283784) (lf 1958095) (lf 1958095)) (node (lf 130857723101360) (lf 6789149493632830849036) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 18143888236565) (lf 1116992772475125814) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 7822239236948668891180) (lf 1531963) (lf 1531963)) (node (lf 2023639) (lf 9150593983432754987092) (lf 2023639) (lf 2023639)) (node (lf 3326221) (lf 7305793440084505690132) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3162439) (lf 6272640667264605274138) (lf 1597603)) (node (lf 30239724216359) (lf 1026938371845161046) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111478853765) (lf 8412634131997808754742) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913024067) (lf 7010456377123196321800) (lf 6913024067) (lf 6913024067))) (node (node (lf 112710479126669) (lf 3539315) (lf 7453313358275015016484) (lf 112710479126669)) (node (lf 1062946280693907620) (lf 9150449837458353291292) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 120410416439491) (lf 8634103149472806371386) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076604459) (lf 5682263784414951669772) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10182981046450943836164) (lf 125353386082344) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638441930775) (lf 900825483422728232) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101206733) (lf 8486466154184659615816) (lf 15101206733) (lf 15101206733)) (node (lf 8121147495) (lf 7453376395475658784780) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572181645) (lf 918839882200645639) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356244535) (lf 8265006130714777223212) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101239497) (lf 8634112172065223917654) (lf 15101239497) (lf 15101239497)) (node (lf 3162395) (lf 7453178242589612261398) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 7453376403172240179226) (lf 13221568645)) (node (lf 31339370061863) (lf 1026943869671735392) (lf 31339370061863) (lf 31339370061863)) (node (lf 56630151012419) (lf 8412697182392592056374) (lf 56630151012419) (lf 56630151012419)) (node (lf 1603336999258325028) (lf 6125057697579801018376) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695889) (lf 102263909990407) (lf 7305703377987562766374) (lf 1695889)) (node (lf 11879702695) (lf 8412670146501176623132) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 8412634137495366893632) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726117) (lf 6124994649384040972300) (lf 15906726117) (lf 15906726117))) (node (node (lf 963870385950048390) (lf 963864887317676076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107859607) (lf 1053952271081603112) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134467) (lf 9150620998433449492552) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161144) (lf 6272586620770541846548) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 6509830161) (lf 918844284206678088) (lf 6509830161) (lf 6509830161)) (node (lf 1581121) (lf 9150503889449974857772) (lf 1581121) (lf 1581121)) (node (lf 1558295504352788506) (lf 9150621011627589025888) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162407) (lf 7305649325995941199894) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3490139) (lf 7674674284960909033504) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 1117019159478976523) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 8633941019886220738618) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012121219142) (lf 8781397851398063046664) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5436088337) (lf 963856091224653852) (lf 7674755353052736733222) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 9150638988642703196188) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1695823) (lf 8265123235300205346880) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 7305604284502109274124) (lf 16040943823) (lf 16040943823))) (node (node (lf 32437673631771) (lf 900819990092513334) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737953558569) (lf 1053959967663112232) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832804037) (lf 8486529206778466173004) (lf 14832804037) (lf 14832804037)) (node (lf 3227907) (lf 6789149498030877360148) (lf 3227907) (lf 3227907))) (node (node (lf 3422871587) (lf 954875280248963148) (lf 3422871587) (lf 3422871587)) (node (lf 106115221553312) (lf 8634085127377715462188) (lf 106115221553312) (lf 106115221553312)) (node (lf 14832804045) (lf 7453115184498247565320) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 7010591492808599076886) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3211583) (lf 6493974574551758274586) (lf 1204357)) (node (lf 10773348921001831055364) (lf 1008922874092453972) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 46734412161093) (lf 7527172402059630149686) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304993) (lf 6493929528659879837704) (lf 15101304993) (lf 15101304993))) (node (node (lf 1400971) (lf 3539307) (lf 7010528450110397169700) (lf 1400971)) (node (lf 1351104630041640972) (lf 8264961085922410414108) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1646729) (lf 8043744288718243676218) (lf 1646729) (lf 1646729)) (node (lf 16711999717) (lf 7674701293364533772296) (lf 16711999717) (lf 16711999717))) (node (node (lf 10403094675) (lf 109955994943499) (lf 7305793459875714990136) (lf 10403094675)) (node (lf 12550824083) (lf 1035927976698888232) (lf 12550824083) (lf 12550824083)) (node (lf 53331750395977) (lf 8633995070778330677320) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 6789167508031340363788) (lf 811091) (lf 811091))) (node (node (lf 1279039888305635348) (lf 954865384912748602) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814629402) (lf 7379535393577343860780) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16577650839) (lf 8634112170965712289876) (lf 16577650839) (lf 16577650839)) (node (lf 3260687) (lf 7453376399873705295892) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 6789167515727921758234) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 1117010364392734806) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125908377182341) (lf 8265096208204882935862) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 7674539163777948139528) (lf 15369789635) (lf 15369789635))) (node (node (lf 7526974222789667537028) (lf 3424633) (lf 7674728330355460833316) (lf 7526974222789667537028)) (node (lf 1433647) (lf 8043681221830785957916) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 7527172407557188288576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630361895557480490) (lf 6272559594774731063308) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14295474325) (lf 128652189450280) (lf 14295474325) (lf 14295474325)) (node (lf 34638307581975) (lf 981890277923356712) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101206673) (lf 8412697192288196706376) (lf 15101206673) (lf 15101206673)) (node (lf 7986798647) (lf 5682272796012252938260) (lf 7986798647) (lf 7986798647))) (node (node (lf 990878240020267148) (lf 963875882433953856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732417495893935505438) (lf 7822320301741961707564) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1117015867253227720) (lf 8486511200076538052698) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3293467) (lf 6789122477532624715798) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 6493992592248802672672) (lf 11074183301)) (node (lf 26940786647049) (lf 1053965467436007520) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768226848774) (lf 8486511180285328752694) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789605) (lf 7010501413119470108680) (lf 15369789605) (lf 15369789605))) (node (node (lf 1695879) (lf 85771235426332) (lf 7231952430489609371686) (lf 1695879)) (node (lf 12819226795) (lf 9150548916650155622428) (lf 12819226795) (lf 12819226795)) (node (lf 112713566560397) (lf 8043735284817523802176) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941709) (lf 7231799293808627335180) (lf 1941709) (lf 1941709))) (node (node (lf 3825393685) (lf 1008900883591462956) (lf 3825393685) (lf 3825393685)) (node (lf 105015642841239) (lf 1008918473160097832) (lf 105015642841239) (lf 105015642841239)) (node (lf 8043744303020015894674) (lf 8265096220299510841420) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1933532) (lf 7305604288900155785236) (lf 1933532) (lf 1933532))) (node (node (lf 123705863938193) (lf 963880280480464968) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592305) (lf 8412670155297269645356) (lf 4362592305) (lf 4362592305)) (node (lf 14698569931) (lf 9150639029324633423974) (lf 14698569931) (lf 14698569931)) (node (lf 3309863) (lf 6789149499130388987926) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2751602697) (lf 3514795) (lf 7674728328156437577760) (lf 2751602697)) (node (lf 129204361732267) (lf 819740897712603164) (lf 129204361732267) (lf 129204361732267)) (node (lf 1477224663142154248) (lf 7896107285733515526202) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15504007367) (lf 7305676339897124077576) (lf 15504007367) (lf 15504007367))) (node (node (lf 11879456909) (lf 1008892087498440732) (lf 7231952432688632627242) (lf 11879456909)) (node (lf 12953460911) (lf 918828887084204072) (lf 12953460911) (lf 12953460911)) (node (lf 5302214727) (lf 8412724209487914467392) (lf 5302214727) (lf 5302214727)) (node (lf 1958063) (lf 6789122472035066576908) (lf 1958063) (lf 1958063))) (node (node (lf 85232590831888008332066826) (lf 954863185621057590) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524279136297) (lf 1053962166686400552) (lf 66524279136297) (lf 66524279136297)) (node (lf 990909030104334484) (lf 9150639015030982262860) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3514795) (lf 7674593213570546450452) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 981896878013235276) (lf 11208532131) (lf 11208532131)) (node (lf 5570601027) (lf 9150620983040286703660) (lf 5570601027) (lf 5570601027)) (node (lf 15101288663) (lf 5903624711100845686792) (lf 15101288663) (lf 15101288663)) (node (lf 3244337) (lf 7674674279463350894614) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 7305793441184017317910) (lf 286725)) (node (lf 12013854883) (lf 1026932874555457612) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 8633913996089433210934) (lf 13356277955) (lf 13356277955)) (node (lf 1843407) (lf 7010429355525432049672) (lf 1843407) (lf 1843407))) (node (node (lf 900799099506311300) (lf 3506533) (lf 8781559994178788212768) (lf 900799099506311300)) (node (lf 8633859947400709554314) (lf 1008892084880736284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399367) (lf 8633977048683239768122) (lf 14027399367) (lf 14027399367)) (node (lf 16577781959) (lf 7453277314084833198088) (lf 16577781959) (lf 16577781959))) (node (node (lf 11879587985) (lf 1035913685531148316) (lf 7453376411968333201450) (lf 11879587985)) (node (lf 864788446912544912) (lf 1053936877918584872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712335) (lf 8634103152771341254720) (lf 1712335) (lf 1712335)) (node (lf 16040960177) (lf 6272631652368769122316) (lf 16040960177) (lf 16040960177))) (node (node (lf 120409073868947) (lf 1008906381418037302) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120639529) (lf 1117015860944044072) (lf 8120639529) (lf 8120639529)) (node (lf 1540295949585891350) (lf 9150548947436481200212) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3227913) (lf 7305703368091958116372) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3522881) (lf 7453205266386399789082) (lf 1335431)) (node (lf 15369347237) (lf 1053958870366240852) (lf 15369347237) (lf 15369347237)) (node (lf 97926681079912863791333380) (lf 8412616117599299239990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101304993) (lf 7453160220494521352200) (lf 15101304993) (lf 15101304993))) (node (node (lf 42334217674757) (lf 3342703) (lf 7010555471708161441828) (lf 42334217674757)) (node (lf 130303739125925) (lf 8412553052910864777244) (lf 130303739125925) (lf 130303739125925)) (node (lf 58829979607107) (lf 8412697184591615311930) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040037) (lf 7453376393276635529224) (lf 2040037) (lf 2040037))) (node (node (lf 14161207443) (lf 116557561364520) (lf 7674755362948341383224) (lf 14161207443)) (node (lf 12349489316) (lf 954865381221548072) (lf 12349489316) (lf 12349489316)) (node (lf 114912858317001) (lf 8412670170690432434248) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023635) (lf 7010555458514021908492) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397517) (lf 1035930175722176523) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816351084699) (lf 8412553061706957799468) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577650839) (lf 8634058128869695373398) (lf 16577650839) (lf 16577650839)) (node (lf 3211543) (lf 6051225692985136201750) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 7453277323980437848090) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1026940571136852058) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172895966150788) (lf 8043744286519220420662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 6789122469836043321352) (lf 15772442819) (lf 15772442819))) (node (node (lf 647179) (lf 3219847) (lf 7010528451209908797478) (lf 647179)) (node (lf 3154468903) (lf 9150485866255372320796) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921925) (lf 8412616123096857378880) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 7305577262904345001996) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3691241495) (lf 864785695783780396) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407855638) (lf 918844280247222312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107619411) (lf 8486511190180933402696) (lf 6107619411) (lf 6107619411)) (node (lf 2023655) (lf 6789077440436839301140) (lf 2023655) (lf 2023655))) (node (node (lf 2080595991) (lf 1026926277485690944) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372719) (lf 8486403088396713525292) (lf 106115691372719) (lf 106115691372719)) (node (lf 136354475966664) (lf 8634112174264247173210) (lf 136354475966664) (lf 136354475966664)) (node (lf 3490077) (lf 7674566193072293806102) (lf 3490077) (lf 3490077)))) (node (node (node (lf 73735) (lf 3359063) (lf 7453232291282698944544) (lf 73735)) (node (lf 10920724719606218145800) (lf 1035953267949748324) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7896134315035445444742) (lf 9150611981338590085174) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497435301) (lf 6272640657369000624136) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 2214731789) (lf 864776899422322716) (lf 7453340380972290916390) (lf 2214731789)) (node (lf 1450033) (lf 8634085118581622439964) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 9150539929242110165056) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 6051225687487578062860) (lf 1957999) (lf 1957999))) (node (node (lf 3825475605) (lf 1035922479140667403) (lf 3825475605) (lf 3825475605)) (node (lf 7010591510958326464662) (lf 1008922871206674472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 186922681532436) (lf 9150548943038434689100) (lf 186922681532436) (lf 186922681532436)) (node (lf 16510730430) (lf 7010483405318030360596) (lf 16510730430) (lf 16510730430))) (node (node (lf 123158188531868) (lf 1026930675263766600) (lf 123158188531868) (lf 123158188531868)) (node (lf 106115691389089) (lf 8265105209906579554348) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305051) (lf 6051162634893771505672) (lf 15101305051) (lf 15101305051)) (node (lf 3162411) (lf 6494019608349008805910) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548875) (lf 3277113) (lf 7674737329858134196246) (lf 548875)) (node (lf 1351717) (lf 1117004866834595916) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 7822284278442500816950) (lf 13624729795) (lf 13624729795)) (node (lf 1761487) (lf 7674512142180183867400) (lf 1761487) (lf 1761487))) (node (node (lf 1138699) (lf 3457383) (lf 7010510435711887654948) (lf 1138699)) (node (lf 1417261) (lf 7379472334386467536924) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 8633995063081749282874) (lf 13490512009) (lf 13490512009)) (node (lf 131407143526567) (lf 7305739390291907379208) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1204243) (lf 94567328481320) (lf 7453340386469849055280) (lf 1204243)) (node (lf 1532083) (lf 900819985864507432) (lf 1532083) (lf 1532083)) (node (lf 16040714443) (lf 9150639008433912496192) (lf 16040714443) (lf 16040714443)) (node (lf 1941681) (lf 7231862344203410636812) (lf 1941681) (lf 1941681))) (node (node (lf 8043618171440365453450) (lf 1053942377423388726) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136902151184567) (lf 1117021358502264872) (lf 136902151184567) (lf 136902151184567)) (node (lf 14430134471) (lf 8412724220483030745172) (lf 14430134471) (lf 14430134471)) (node (lf 3195149) (lf 7453313349478921994260) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3227973) (lf 6789140494130157486106) (lf 1597579)) (node (lf 1368103) (lf 981902375839809622) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 7822338321638029361206) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 6051225685288554807304) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 8781442902787499622436) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 8265006121918684200988) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410282221763) (lf 8634085135074296856634) (lf 120410282221763) (lf 120410282221763)) (node (lf 136354878750920) (lf 8781559980984648679432) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1220629) (lf 119856096297000) (lf 7674755366246876266558) (lf 1220629)) (node (lf 12349374612) (lf 1026922976333217832) (lf 12349374612) (lf 12349374612)) (node (lf 123709085556937) (lf 8043744296414825070664) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 7674674273965792755724) (lf 1728691) (lf 1728691))) (node (node (lf 88521223348365) (lf 1116994971498381370) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816283967642) (lf 7527136367765052981292) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101255881) (lf 8486529212276024311894) (lf 15101255881) (lf 15101255881)) (node (lf 3424537) (lf 6789095455934860443670) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 7453340374375221149722) (lf 9463472261)) (node (lf 26940786663461) (lf 1117012563415990362) (lf 26940786663461) (lf 26940786663461)) (node (lf 47834058006599) (lf 8634040096878999814198) (lf 47834058006599) (lf 47834058006599)) (node (lf 195719848542276) (lf 7453205256490795139080) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1187979) (lf 85770966892555) (lf 8781415882289246978086) (lf 1187979)) (node (lf 7449468967) (lf 8633995046589074866204) (lf 7449468967) (lf 7449468967)) (node (lf 1495239061920104516) (lf 7822338327135587500096) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1062978719843958954) (lf 5682272791614206427148) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 118209782145171) (lf 918828891312324652) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 1008916274136809512) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916739) (lf 8634103157169387765832) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 7674521155976508391444) (lf 16577781943) (lf 16577781943))) (node (node (lf 4362346525) (lf 1053947875249963072) (lf 4362346525) (lf 4362346525)) (node (lf 12819325103) (lf 8043699245025388494892) (lf 12819325103) (lf 12819325103)) (node (lf 190221619183642) (lf 8634103170363527299168) (lf 190221619183642) (lf 190221619183642)) (node (lf 3227941) (lf 6789140491931134230550) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122439) (lf 3391835) (lf 7231952427191074488352) (lf 1122439)) (node (lf 32438613270563) (lf 1053968763756265483) (lf 32438613270563) (lf 32438613270563)) (node (lf 8486466157489704943750) (lf 7379562422871689527354) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 56631493189671) (lf 7305658325498614562824) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288473609) (lf 918820094950866972) (lf 7674728331454972461094) (lf 3288473609)) (node (lf 35737416572945) (lf 9150611967044938924060) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854109071898132620) (lf 8486466149786613104704) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503516619794991923246) (lf 6789095450437302304780) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1261038683465875464) (lf 1116987274916986924) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 9076653869361651826838) (lf 981902372551442472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330785989) (lf 8486511192379956658252) (lf 121510330785989) (lf 121510330785989)) (node (lf 3162371) (lf 7674566191972782178324) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 1053952273296474184) (lf 2617548835) (lf 2617548835)) (node (lf 106115624272032) (lf 9150566939844758159404) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101305045) (lf 6789032397843495747592) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 7305703369191469744150) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 6051252716781923729434) (lf 77978150488493595035746308)) (node (lf 55528357404677) (lf 981901276059746388) (lf 55528357404677) (lf 55528357404677)) (node (lf 15235375299) (lf 8486367065097252634678) (lf 15235375299) (lf 15235375299)) (node (lf 193520556703776) (lf 6051207670890045292552) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 614411) (lf 3441003) (lf 7674593222366639472676) (lf 614411)) (node (lf 26941055082509) (lf 9150359765465805717532) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490495625) (lf 8486457139288823463994) (lf 13490495625) (lf 13490495625)) (node (lf 135805189808295) (lf 7231979435594699227144) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3422740499) (lf 102263909990440) (lf 7674737344151785357360) (lf 3422740499)) (node (lf 12282388643) (lf 981884780365135912) (lf 12282388643) (lf 12282388643)) (node (lf 1712209) (lf 8265060189303468556360) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 7231871351402665394188) (lf 974947) (lf 974947))) (node (node (lf 18143888236557) (lf 864793392365174842) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 8043600165833586163756) (lf 34638576050203) (lf 34638576050203)) (node (lf 1761431) (lf 8486529211176512684116) (lf 1761431) (lf 1761431)) (node (lf 3162383) (lf 7453367392674450538516) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 6789149501329412243482) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 1035945571099918422) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377247941) (lf 8633995060882726027318) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024035) (lf 7231817306008113594376) (lf 6913024035) (lf 6913024035))) (node (node (lf 112711552868493) (lf 3252619) (lf 8781478931584518651940) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 7527172387765978988572) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 129206509461699) (lf 9150611983537613340730) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545429098570) (lf 5903624713299868942348) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10537312403) (lf 125353654517800) (lf 10537312403) (lf 10537312403)) (node (lf 31339772698647) (lf 918839882200645672) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432081) (lf 8634040106774604464200) (lf 14027432081) (lf 14027432081)) (node (lf 8121147479) (lf 7674737324360576057356) (lf 8121147479) (lf 8121147479))) (node (node (lf 720662262378037388) (lf 918839886160166976) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576148527) (lf 8412580083304722071596) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711950549) (lf 9150621006130030886998) (lf 16711950549) (lf 16711950549)) (node (lf 3195163) (lf 6051252714582900473878) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 7674755346455666966554) (lf 10000375941)) (node (lf 26940786663433) (lf 1035951068658057312) (lf 26940786663433) (lf 26940786663433)) (node (lf 56630687883331) (lf 8634058111277509328950) (lf 56630687883331) (lf 56630687883331)) (node (lf 195719848296484) (lf 6272631650169745866760) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1433739) (lf 117656804573195) (lf 7453277330577507614758) (lf 1433739)) (node (lf 12819243183) (lf 8634031075386093895708) (lf 12819243183) (lf 12819243183)) (node (lf 121510062301387) (lf 8633995066380284166208) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906726093) (lf 6272568601973985820684) (lf 15906726093) (lf 15906726093))) (node (node (lf 117659959222406) (lf 963864887586111532) (lf 117659959222406) (lf 117659959222406)) (node (lf 135802102669479) (lf 954875276826345512) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 9150639012831959007304) (lf 14430134419) (lf 14430134419)) (node (lf 2040055) (lf 6789095454835348815892) (lf 2040055) (lf 2040055))) (node (node (lf 6510092321) (lf 918844284475113544) (lf 6510092321) (lf 6510092321)) (node (lf 35738356228145) (lf 7896161321232462676012) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832853195) (lf 9150639026026098540640) (lf 14832853195) (lf 14832853195)) (node (lf 3211559) (lf 7453223278585886048278) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3539291) (lf 8781478929385495396384) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 1117019160754192486) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535120453641) (lf 9150449853951027707962) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208400242012121219110) (lf 6494019600652427411464) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5436219409) (lf 963856091493089308) (lf 8781559997477323096102) (lf 5436219409)) (node (lf 11215908654132681310224) (lf 819749693805658152) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5436465227) (lf 8412697187890150195264) (lf 5436465227) (lf 5436465227)) (node (lf 16040943791) (lf 7453178237092054122508) (lf 16040943791) (lf 16040943791))) (node (node (lf 50031738724379) (lf 900819990360948790) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362543159) (lf 1117010363385823272) (lf 4362543159) (lf 4362543159)) (node (lf 14832803989) (lf 9150611993433217990732) (lf 14832803989) (lf 14832803989)) (node (lf 3293443) (lf 7231871355800711905300) (lf 3293443) (lf 3293443))) (node (node (lf 6644097059) (lf 954875280517398604) (lf 6644097059) (lf 6644097059)) (node (lf 1597507) (lf 9150593961442522431532) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 7674476113383164837896) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 7231952421693516349462) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3244351) (lf 6789122479731647971354) (lf 1335429)) (node (lf 11611185315) (lf 1026937272333533268) (lf 11611185315) (lf 11611185315)) (node (lf 55530505183301) (lf 7822320307239519846454) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843409) (lf 6789077433839769534472) (lf 1843409) (lf 1843409))) (node (node (lf 1663115) (lf 3162479) (lf 7231889378995314442276) (lf 1663115)) (node (lf 1351106279510409228) (lf 8412535038512355262492) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1663051) (lf 8265105217603160948794) (lf 1663051) (lf 1663051)) (node (lf 15504023753) (lf 7305793433487435923464) (lf 15504023753) (lf 15504023753))) (node (node (lf 12013707411) (lf 109960491499560) (lf 7453367412465659838520) (lf 12013707411)) (node (lf 12416606373) (lf 1053942375476805672) (lf 12416606373) (lf 12416606373)) (node (lf 53331750363153) (lf 9150503904843137646664) (lf 53331750363153) (lf 53331750363153)) (node (lf 811059) (lf 7231889365801174908940) (lf 811059) (lf 811059))) (node (node (lf 1279039888305635340) (lf 963872583899070522) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414164371814563866) (lf 7527109346167288709164) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14430134471) (lf 9150621005030519259220) (lf 14430134471) (lf 14430134471)) (node (lf 3293455) (lf 7674737328758622568468) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3408201) (lf 7010528444612839030810) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 1117010364661170262) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 8412670160794827784246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 6051252706886319079432) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 7674737337554715590692) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 8265042150715703230492) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478226456714) (lf 7822320312737077985344) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407546245291) (lf 6493920523659648335884) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14295408773) (lf 136348502523944) (lf 14295408773) (lf 14295408773)) (node (lf 65425170161703) (lf 1008911876090232872) (lf 65425170161703) (lf 65425170161703)) (node (lf 8265082710607389065360) (lf 8486484168583169130568) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7986667575) (lf 5903633724897170210836) (lf 7986667575) (lf 7986667575))) (node (node (lf 990879889489035404) (lf 981890281211904064) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11732417495893667069982) (lf 7896107278036934131756) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123159665344712) (lf 8634085152666482901082) (lf 123159665344712) (lf 123159665344712)) (node (lf 3375389) (lf 7010483406417541988374) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 7453223284083444187168) (lf 13221666949)) (node (lf 31338833158153) (lf 1117015861950873696) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821735768159698950) (lf 8634085132875273601078) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909316706469) (lf 7231862342004387381256) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695919) (lf 774704906874748956) (lf 7305739406784581795878) (lf 1695919)) (node (lf 16040452267) (lf 8412697168098940895260) (lf 16040452267) (lf 16040452267)) (node (lf 121510062301381) (lf 8265096213702441074752) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941677) (lf 7305586270103599759372) (lf 1941677) (lf 1941677))) (node (node (lf 2214780937) (lf 1008900883859898412) (lf 2214780937) (lf 2214780937)) (node (lf 100617327796375) (lf 1026932871938015272) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 8412670172889455689804) (lf 1744981) (lf 1744981)) (node (lf 2023663) (lf 7453178241490100633620) (lf 2023663) (lf 2023663))) (node (node (lf 123708011454621) (lf 963880280748900424) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592289) (lf 8486457131592242069548) (lf 4362592289) (lf 4362592289)) (node (lf 14698569883) (lf 5460866824533992112136) (lf 14698569883) (lf 14698569883)) (node (lf 3326247) (lf 7231871356900223533078) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4899086345) (lf 3375461) (lf 8781532972581023940640) (lf 4899086345)) (node (lf 102815948431523) (lf 864776894657396764) (lf 102815948431523) (lf 102815948431523)) (node (lf 1477224663142137864) (lf 8043681238323460374586) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15504007335) (lf 7453250292487068925960) (lf 15504007335) (lf 15504007335))) (node (node (lf 14026940557) (lf 1008892087766876188) (lf 7453313361573549899818) (lf 14026940557)) (node (lf 106114751766673) (lf 954857684640038952) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731147) (lf 8486511185782886891584) (lf 7449731147) (lf 7449731147)) (node (lf 16040943847) (lf 7010483400919983849484) (lf 16040943847) (lf 16040943847))) (node (node (lf 85232590957989897410068490) (lf 954863185889493046) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639543) (lf 1117012562409111592) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 8043744303011894837332) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 6494019607249497178132) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 981896878281670732) (lf 11476967587) (lf 11476967587)) (node (lf 6644342851) (lf 9150638997438796218412) (lf 6644342851) (lf 6644342851)) (node (lf 15101288655) (lf 6051198663690790535176) (lf 15101288655) (lf 15101288655)) (node (lf 3260721) (lf 8781478923887937257494) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 7453367393773962166294) (lf 548869)) (node (lf 15235080355) (lf 1035940071326973963) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 9150422830154240180278) (lf 13624713411) (lf 13624713411)) (node (lf 14698602703) (lf 7231790284410349322248) (lf 14698602703) (lf 14698602703))) (node (node (lf 900799099506311300) (lf 3539301) (lf 6272640672762163413028) (lf 900799099506311300)) (node (lf 8633913991695816810634) (lf 1026906483658653724) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027399367) (lf 9150485882748046737466) (lf 14027399367) (lf 14027399367)) (node (lf 16577781927) (lf 7674638242969750470664) (lf 16577781927) (lf 16577781927))) (node (node (lf 14027071633) (lf 1053928084040663068) (lf 7674755355251759988778) (lf 14027071633)) (node (lf 1466419) (lf 1116987273641295912) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 9150611986836148224064) (lf 16040730831) (lf 16040730831)) (node (lf 1958097) (lf 6493992581253686394892) (lf 1958097) (lf 1958097))) (node (node (lf 837755303000948874) (lf 1026920779659116598) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 11511308769138242404392) (lf 1035953265466703912) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 12618104419007622332438) (lf 8412697198885266473044) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293449) (lf 7453277320681902964756) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3547567) (lf 6125057707475405668378) (lf 1597575)) (node (lf 125905692565637) (lf 1117009264881107028) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943859833552900) (lf 8486403093894271664182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709890896033) (lf 7674521149379438624776) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 42334217805837) (lf 3482023) (lf 7231916400593078714404) (lf 42334217805837)) (node (lf 130303739125901) (lf 9150422815860589019164) (lf 130303739125901) (lf 130303739125901)) (node (lf 99739700883462732043010058) (lf 9150566947541339553850) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876169) (lf 7674737322161552801800) (lf 1876169) (lf 1876169))) (node (node (lf 12013756563) (lf 117656804573224) (lf 7305793463174249873470) (lf 12013756563)) (node (lf 12349489300) (lf 963872580610506792) (lf 12349489300) (lf 12349489300)) (node (lf 14027448525) (lf 8486457146985404858440) (lf 14027448525) (lf 14027448525)) (node (lf 2023603) (lf 7453277316283856453644) (lf 2023603) (lf 2023603))) (node (node (lf 121506840682651) (lf 1035930178205564986) (lf 121506840682651) (lf 121506840682651)) (node (lf 104466155454634) (lf 8633913990591875072044) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101255893) (lf 9150566962934502342742) (lf 15101255893) (lf 15101255893)) (node (lf 3227927) (lf 6125012669280108625942) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 7231952423892539605018) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1035947770123173978) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167501956) (lf 8265105215404137693238) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 7010483398720960593928) (lf 15772442787) (lf 15772442787))) (node (node (lf 385055) (lf 3416479) (lf 7231889380094826070054) (lf 385055)) (node (lf 4228243499) (lf 8043699236229295472668) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 8486403099391829803072) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458690250) (lf 7453151215494289850380) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5838725143) (lf 900814492534374444) (lf 5838725143) (lf 5838725143)) (node (lf 93696104703966975552176150) (lf 954873077803057192) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839151171) (lf 8634085142770878251080) (lf 5839151171) (lf 5839151171)) (node (lf 2023639) (lf 7231799298206673846292) (lf 2023639) (lf 2023639))) (node (node (lf 4228112411) (lf 1035933476472012864) (lf 4228112411) (lf 4228112411)) (node (lf 12953575607) (lf 8633977040986658373676) (lf 12953575607) (lf 12953575607)) (node (lf 1794139) (lf 9150621008329054142554) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 6125057705276382412822) (lf 3522845) (lf 3522845)))) (node (node (node (lf 188423) (lf 3408215) (lf 7453250305681208459296) (lf 188423)) (node (lf 10920724719606218129416) (lf 1053967666459263076) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8486430125394151096454) (lf 8634112154473037873206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1062975421309026468) (lf 6494001586253917896712) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 3288473613) (lf 864776899690758172) (lf 7674701309857208188966) (lf 3288473613)) (node (lf 26941189365801) (lf 9150593952646429409308) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854109071898132676) (lf 8043744292016778559552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503516619794991923246) (lf 6125012663782550487052) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3825377289) (lf 1035922481624170540) (lf 3825377289) (lf 3825377289)) (node (lf 9076653869361651925158) (lf 1026937269984591912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804051) (lf 8265123241897275113548) (lf 14832804051) (lf 14832804051)) (node (lf 991329) (lf 7231844334202947633172) (lf 991329) (lf 991329))) (node (node (lf 1008911880453062800) (lf 1026930675532202056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691323553) (lf 9150548925446248644652) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832853205) (lf 6124949611188743929864) (lf 14832853205) (lf 14832853205)) (node (lf 3195179) (lf 6789167513528898502678) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 7674755344256643710998) (lf 286739)) (node (lf 55528357404707) (lf 1117004867103031372) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161600707) (lf 7896071254737473241142) (lf 14161600707) (lf 14161600707)) (node (lf 123159933796558) (lf 8781316786604770230280) (lf 123159933796558) (lf 123159933796558))) (node (node (lf 106507) (lf 3539303) (lf 7231871364596804927524) (lf 106507)) (node (lf 26941055131685) (lf 7527046286976412385308) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 9150503897146556252218) (lf 114912455598217) (lf 114912455598217)) (node (lf 127008828350631) (lf 7453313342881852227592) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1543675923) (lf 100064618266664) (lf 7453367408067613327408) (lf 1543675923)) (node (lf 1466531) (lf 918834384642424872) (lf 1466531) (lf 1466531)) (node (lf 1695943) (lf 7822338331533634011208) (lf 1695943) (lf 1695943)) (node (lf 15906513073) (lf 7453223273088327909388) (lf 15906513073) (lf 15906513073))) (node (node (lf 981886983751221386) (lf 1053942377691824182) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711688377) (lf 7084369473998944649260) (lf 16711688377) (lf 16711688377)) (node (lf 14430134423) (lf 8486511196778003169364) (lf 14430134423) (lf 14430134423)) (node (lf 3244301) (lf 7674674278363839266836) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3293509) (lf 7010501423015074758682) (lf 1335443)) (node (lf 30239321546787) (lf 1008923973335646294) (lf 30239321546787) (lf 30239321546787)) (node (lf 125908377182403) (lf 8043699250522946633782) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 6125012661583527231496) (lf 7181475939) (lf 7181475939))) (node (node (lf 95117487743109) (lf 3473779) (lf 7010591500505180471332) (lf 95117487743109)) (node (lf 130303739076749) (lf 8412580074508629049372) (lf 130303739076749) (lf 130303739076749)) (node (lf 129206375243971) (lf 9150593969139103825978) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 8781587002582412951560) (lf 1925227) (lf 1925227))) (node (node (lf 46731190509587) (lf 123154362794024) (lf 7674737355146901635140) (lf 46731190509587)) (node (lf 1499191) (lf 1053944574500093992) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 8265105225299742343240) (lf 14027432137) (lf 14027432137)) (node (lf 135255098540210) (lf 7453340366678639755276) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 121506840682645) (lf 900825487650652224) (lf 121506840682645) (lf 121506840682645)) (node (lf 855786745484361882) (lf 7822284272944942678060) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950551) (lf 8634103164865969160278) (lf 16711950551) (lf 16711950551)) (node (lf 3490073) (lf 7010456384819777716246) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 7305793443383040573466) (lf 10000343173)) (node (lf 31338833174565) (lf 1117012563684425818) (lf 31338833174565) (lf 31338833174565)) (node (lf 56630151028807) (lf 9150548930943806783542) (lf 56630151028807) (lf 56630151028807)) (node (lf 195719848542244) (lf 7674566185375712411656) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1187975) (lf 9328459783) (lf 6789194543922755797030) (lf 1187975)) (node (lf 7449600047) (lf 9150503880653881835548) (lf 7449600047) (lf 7449600047)) (node (lf 1495239061920104460) (lf 8043699256020504772672) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071985919098699946) (lf 5903633720499123699724) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 100065692762246) (lf 954857688062918700) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015777091751) (lf 1026930672914726952) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 9150611991234194735176) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 5903651739295679725588) (lf 16577650871) (lf 16577650871))) (node (node (lf 6509830173) (lf 1116998269764829248) (lf 6509830173) (lf 6509830173)) (node (lf 12819292335) (lf 8265060173910305767468) (lf 12819292335) (lf 12819292335)) (node (lf 190221619118106) (lf 9150612004428334268512) (lf 190221619118106) (lf 190221619118106)) (node (lf 3260709) (lf 7010501420816051503126) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1237127) (lf 3440987) (lf 7305739403486046912544) (lf 1237127)) (node (lf 58827831877675) (lf 1053968765970890854) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646665) (lf 8265006138411358617658) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 7453232278088559411208) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957257) (lf 918820095219302428) (lf 7453376409769309945894) (lf 5435957257)) (node (lf 91880723694654925561987088) (lf 8634112140179386712092) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8707854107422429315212) (lf 8634040102376557953088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943847) (lf 7010456379322219577356) (lf 16040943847) (lf 16040943847))) (node (node (lf 1261038684136964104) (lf 837769595577647158) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 9076653868811560468630) (lf 1008923970718318632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330785941) (lf 8634085144969901506636) (lf 121510330785941) (lf 121510330785941)) (node (lf 3187075) (lf 7453223277486374420500) (lf 3187075) (lf 3187075))) (node (node (lf 2885984291) (lf 1117002667811340360) (lf 2885984291) (lf 2885984291)) (node (lf 106115624206496) (lf 8412724198492798189612) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101305037) (lf 7231754255613330292744) (lf 15101305037) (lf 15101305037)) (node (lf 3326251) (lf 7453277321781414592534) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 6125039693076896153626) (lf 1106053)) (node (lf 10773096719422698307588) (lf 981901276328181844) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8338874188302428700867) (lf 8633941017687197483062) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843421) (lf 6124994647185017716744) (lf 1843421) (lf 1843421))) (node (node (lf 1155211) (lf 3457387) (lf 6494019616045590200356) (lf 1155211)) (node (lf 1351106279510458404) (lf 7084369465202851627036) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712329) (lf 8634031091878768312378) (lf 1712329) (lf 1712329)) (node (lf 9076870067985174806694) (lf 7305766411889671651336) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5570224147) (lf 105562176487464) (lf 7674755358550294872112) (lf 5570224147)) (node (lf 12282388627) (lf 1008906378532012072) (lf 12282388627) (lf 12282388627)) (node (lf 44535523156041) (lf 8412634141893413404744) (lf 44535523156041) (lf 44535523156041)) (node (lf 974931) (lf 7453232280287582666764) (lf 974931) (lf 974931))) (node (node (lf 15944730714125) (lf 900822189384204346) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 8264961094718503436332) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577650887) (lf 8634103163766457532500) (lf 16577650887) (lf 16577650887)) (node (lf 3211535) (lf 7674728321559367811092) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3227975) (lf 7453232287984164061210) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 1035945568885194763) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 9150503894947532996662) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 7305604282303086018568) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552966797) (lf 3375481) (lf 7453340379872779288612) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 7822320292945868685340) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129207314768067) (lf 9150620990736868098106) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098538) (lf 6051198665889813790732) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14295408787) (lf 126452897726504) (lf 14295408787) (lf 14295408787)) (node (lf 34638307680295) (lf 954868679756480552) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101206729) (lf 9150548940839411433544) (lf 15101206729) (lf 15101206729)) (node (lf 8121147447) (lf 7674755338759085572108) (lf 8121147447) (lf 8121147447))) (node (node (lf 990879889489084564) (lf 918839886428602432) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34638576148511) (lf 9150449846254446313516) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711852233) (lf 9150639020528540401750) (lf 16711852233) (lf 16711852233)) (node (lf 3244315) (lf 6125039690877872898070) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3342673) (lf 6125057710773940551712) (lf 11074117765)) (node (lf 31338833174537) (lf 1035951066443415563) (lf 31338833174537) (lf 31338833174537)) (node (lf 98530627489893313900199942) (lf 9150566945342316298294) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676963) (lf 6493992579054663139336) (lf 15906676963) (lf 15906676963))) (node (node (lf 1695883) (lf 123154362793995) (lf 7674638259462424887334) (lf 1695883)) (node (lf 16040468655) (lf 9150539909450900865052) (lf 16040468655) (lf 16040468655)) (node (lf 121509793849541) (lf 9150503900445091135552) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726061) (lf 6493929530858903093260) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214780949) (lf 981879285827190828) (lf 2214780949) (lf 2214780949)) (node (lf 135802102669463) (lf 963882476215304232) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569923) (lf 7896161338824648720460) (lf 14698569923) (lf 14698569923)) (node (lf 2039993) (lf 7010456383720266088468) (lf 2039993) (lf 2039993))) (node (node (lf 87046201075363972919820304) (lf 954873081225707592) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356228129) (lf 8043735273822407524396) (lf 35738356228129) (lf 35738356228129)) (node (lf 14832853147) (lf 9150621013826612281444) (lf 14832853147) (lf 14832853147)) (node (lf 3227943) (lf 7674584207470803320854) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2751537157) (lf 3318163) (lf 7453340377673756033056) (lf 2751537157)) (node (lf 90068884532267569981440010) (lf 1117021359509012586) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120437257) (lf 7527172404258653405242) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400238163494748198) (lf 7010528434717234380808) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9731940489) (lf 981870489734168604) (lf 7231916403891613597738) (lf 9731940489)) (node (lf 106114751783085) (lf 837764092583575592) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465223) (lf 8634058116775067467840) (lf 5436465223) (lf 5436465223)) (node (lf 1958119) (lf 6125039685380314759180) (lf 1958119) (lf 1958119))) (node (node (lf 50031738740763) (lf 918834388602028086) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524816023607) (lf 1008926169741606952) (lf 66524816023607) (lf 66524816023607)) (node (lf 14295802005) (lf 8634112166567665778764) (lf 14295802005) (lf 14295802005)) (node (lf 3318163) (lf 7305658332095684329492) (lf 3318163) (lf 3318163))) (node (node (lf 6644129827) (lf 963882479503720524) (lf 6644129827) (lf 6644129827)) (node (lf 4765294659) (lf 9150611975841031946284) (lf 4765294659) (lf 4765294659)) (node (lf 14832738461) (lf 5534689829625983565832) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 7305739397988488773654) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597573) (lf 3277119) (lf 7010483408616565243930) (lf 1597573)) (node (lf 125905692565667) (lf 1026937272601968724) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 7896107283534492270646) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843361) (lf 7010438362724686807048) (lf 1843361) (lf 1843361))) (node (node (lf 1155085) (lf 3244399) (lf 7453250307880231714852) (lf 1155085)) (node (lf 97318390292645) (lf 8633895967397272535068) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829174317131) (lf 8412679170193105797178) (lf 58829174317131) (lf 58829174317131)) (node (lf 2040039) (lf 7453367386077380771848) (lf 2040039) (lf 2040039))) (node (node (lf 14161191059) (lf 112159246352424) (lf 7674728341350577111096) (lf 14161191059)) (node (lf 12416606357) (lf 1116992771199516712) (lf 12416606357) (lf 12416606357)) (node (lf 101553310987325458780586000) (lf 7896161336625625464904) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 7453250294686092181516) (lf 679987) (lf 679987))) (node (node (lf 1279038238836817932) (lf 981886982677020730) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414162721943142426) (lf 7822257251347178405932) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14430134423) (lf 9150639019429028773972) (lf 14430134423) (lf 14430134423)) (node (lf 3326223) (lf 7674755343157132083220) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 7453250302382673575962) (lf 4630585349)) (node (lf 127005338427555) (lf 1008926172627337306) (lf 127005338427555) (lf 127005338427555)) (node (lf 7822338331541218279556) (lf 8486457137089800208438) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 6125039683181291503624) (lf 15772475619) (lf 15772475619))) (node (node (lf 7527046286980976582794) (lf 3473785) (lf 7674755351953225105444) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 8412616103305648078876) (lf 3288719399) (lf 3288719399)) (node (lf 8634058123378647646346) (lf 7896107289032050409536) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962059) (lf 6789068428839538032652) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 954848892909928580) (lf 136348770959400) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65424633159703) (lf 1026926274868150312) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 8634058121173113978952) (lf 1728595) (lf 1728595)) (node (lf 2040055) (lf 6124994653782087483412) (lf 2040055) (lf 2040055))) (node (node (lf 2214846491) (lf 1008911878707740736) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 8043681230626878980140) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136354475983060) (lf 9150593986731289870426) (lf 136354475983060) (lf 136354475983060)) (node (lf 3391773) (lf 7231844335302459260950) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3473749) (lf 6272640670563140157472) (lf 13221798021)) (node (lf 31339370061833) (lf 1117015862219309152) (lf 31339370061833) (lf 31339370061833)) (node (lf 127007486189767) (lf 9150593966940080570422) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676933) (lf 7305649318299359805448) (lf 15906676933) (lf 15906676933))) (node (node (lf 927837190414745734) (lf 774704907143184412) (lf 7453313359374526644262) (lf 927837190414745734)) (node (lf 12819226791) (lf 9150566931048665137180) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301325) (lf 8412670166292385923136) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 7453160222693544607756) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825475607) (lf 1026915282100977708) (lf 3825475607) (lf 3825475607)) (node (lf 105015642742935) (lf 1117004865827602472) (lf 105015642742935) (lf 105015642742935)) (node (lf 186922681647172) (lf 8634031101774372962380) (lf 186922681647172) (lf 186922681647172)) (node (lf 16577847487) (lf 6125039689778361270292) (lf 16577847487) (lf 16577847487))) (node (node (lf 123708011454609) (lf 981894679258415176) (lf 123708011454609) (lf 123708011454609)) (node (lf 35737953509409) (lf 8634031084182186917932) (lf 35737953509409) (lf 35737953509409)) (node (lf 14698504347) (lf 5534653800828964536328) (lf 14698504347) (lf 14698504347)) (node (lf 3408169) (lf 7305658333195195957270) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4899282953) (lf 3391845) (lf 7674737335355692335136) (lf 4899282953)) (node (lf 129205167038635) (lf 900805692213231644) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512069) (lf 8265042167208377647162) (lf 13490512069) (lf 13490512069)) (node (lf 16577847527) (lf 6789194527430081380360) (lf 16577847527) (lf 16577847527))) (node (node (lf 10805715081) (lf 1026906486007955484) (lf 7453340383171314171946) (lf 10805715081)) (node (lf 12953460909) (lf 963864884028997672) (lf 12953460909) (lf 12953460909)) (node (lf 7449731143) (lf 8634085138372831739968) (lf 7449731143) (lf 7449731143)) (node (lf 16040943823) (lf 7231844329804901122060) (lf 16040943823) (lf 16040943823))) (node (node (lf 102814874558611) (lf 963870384875814966) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543145) (lf 1026943867054456872) (lf 4362543145) (lf 4362543145)) (node (lf 47834326425623) (lf 8265105231896812109908) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 7231889370199221420052) (lf 3383707) (lf 3383707))) (node (node (lf 12013838499) (lf 1008918475777507404) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 7084387493895012302902) (lf 5033746499) (lf 5033746499)) (node (lf 1843419) (lf 6124985639985762959368) (lf 1843419) (lf 1843419)) (node (lf 3309873) (lf 7305766419586253045782) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p38832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1348b45217809a01b490b52ed80a245a2975c05123394ba6026919ca5cf131c0749228a5cb0424971c50501bd4b863e980aca5bf123404351f5829e006c8fa47a191421e8296ec68304894b6e1e981e8a5b3024c916521d90661e023cac0cb243a1e5296bc065012a1ddc95652d583220782955c06525554aa6038848725514b4e455888aa54b0ffc95252d187d207a2915d22b01954b3e1629206a59b20d4422c8c510894b2e04d82d101bd12f604e84bca59303ec06f52c780ca032c3ca88c30f020204002929ea58b0c0406f52c3820a078a960c3e903c1130604e84c0a57f01c416980dea573071c04892b8a57b0f6455452bb87b60bba95cc113256f0cec91652b58cde1e72959c03901591e76065879d256321dc45186eaa557095495552ad89ea01941ff92aca55f0194956c47508b14aae94e92068f33032c3cc925701014aa6344846a8f3f1e7c06552a78aee1712952c6b309554a8e3ca80caa5430a34178529fa41a08e294ed18d05e922ae46388ab0e414a6e17f83eea5330e541dc5297a4ae1fea94ac3d905e948ae915823a903f228440f529381961e5446187f705e94a461468304a433005406592190ee14a3e43b87eca43f026c90f528d80de16540a8482d916a20b2945c119241d20ee411883aa5132084943c8770f751f4e3e980caa50b1e5c065521b872a032c90d8178a44f07ec913528382324a06037814ea4ff495c3c74271872a09c293ec5450b9947f603891fc9023231c408527b91421faa93cc06d24ef013c8fa518b80da462a93ac85710461e4a939c7ed10ee1e42938c09701f60aa4927526f85a6090a3f0c8a70fc147f616991fc90db231c43648bb917a22ea936c79d0195216e463885aa317040491a47e58fca462c177524d83e24934903526b83ba0fba934c3f3240303e490052678a0e037a3bcc0f70ef1483e037920ea4cb0f948b95263819648643f3526191861f9292fc0512331497603681030932022a92dc1f10cde08f292cc8b50fad495e45a8784a32f01b40279196a4ab0f4c17a522d80ce032c916814a901f23244075253820e494631481e8a46f1f9c91b82f08f1b23143c65203a4060bc28e3c721238e21f2927c057017148fe049806903e248fc926c27324971f54924c8c50fcd48ae91587d6a48f07741f9524580d248fa914c1bf032a032c05587d38f2a230c3c54779812e013405c47779076032c3bc879e8edf1f4c3ed876f0eee1e0441c9228a4871e640655229a452020241bc8b5106d49063ed8877107148fe0f88238a47b06b40f0523b80a2457a91cc0a905de1e3491bc8c50ff148d60278082a467013c0425231813a140406f522f916a1e9a916c7a7245722d43cc47ff8eee1ffa914c00708b1480604b81ad24011e8e46187a2a44f0b7c038834f0485489645087b8a42b48543e9522391861f4a910c8c50f69487e0fe828aa43b1dbc42885209067230c419521b8f6a48664628796831702640c5521781ee020a3d4c7a911421f6290ac8c30f01471e46488a8a27b44f48e38894a417026c9055177813a45da909c7770fb5484602680829127231c449520f86a2053a906c7db01961ddc3ce520b85b60a1a904c49323f5481e0f88236a40b0bbc901c0cb0fee230c3ca520180aa02e28ffc07105be47f60fd8242a3f701b404451f980e20b7c0fd8244a3ef014c24751f581fe020a0c7c099031d202e37b87648efb1df440551f3840a081c39751b38bee46ca059c0b309e147c60ba819aa3df1ce42288582a3db0c2c19351eba2f600d2401c8c9100547a62a18560a3cf17a43ad51e582920d12456c8ad0e41478e29a8712a3c31f0442ec8bd10b921ae43588c90f79477e39f8764a3bb049c39751db8e7e476637c87648f5f1c241f5477b8ef61eba3bfc77f10d6172a8ebc5cd07364756439887b102d474e2af85cb23a321648e7c8c910d547360828304a39717348e4c72110de471e45e88aca38b160c8e1c85910cb232443251c187520eac18c8284a37f46dc39751bd87de46ee18182fb01bd46e6381875aa36f00bc0188648a36b082c16e8284a367076405981b8a3631cf40a48584a35f0b6c14151ad85b20a128d5c5f30dbe10d427351a98a82157a8d3c1ff03fa0eb28d2c3a9075a468e04d81fd05b60a128c9c50f232546861e183a8a33f168c2ce812aa33b01b40808082a33717b40f1519980da465e24d8088a32b17bc0f15157881a455a8c9c5910c1d464604e8509081a13028c7c2f1231b1f4c8c5c8c30fed462606981e2810b01b407f8084a30f22843d4518588ce460e33d86850e5d46061868324a2ff1d1c307517d81ae036c01a517b83fe0804397517980e6142423251778a1613028bac7570b8945ce07f81e0a2e3144c06f516f823e156a8b6c5ef09d945ae282860ea2d303fc8b3c06d0105459607f9158a2c7046409f51618bde13c28afc06d0932021a8aec6e30eb5456e0368101010d45660368495010d455e04e850909714556313875aa2a718643ad515183c6186e30d875aa29f0274203914e891f01b4081848f0109453e26985010971453611482210069452e2fb875aa2930b74143514784060a0a8a2c4a30d7121fe463887ea2871b8c8a0c5ef0eb544fe25185d0a27b18bc390513b8252062289cc54d0a9e00d289bc30907660e6289ac5450b9544ce11a837304c1) (ReplayFast.packedGroup 6 0xf641dd527784aa4a52065c0cb247f01bc2ca8154a25703e404b848f032244aa8fac22b0dbe1d6a8c9c0f9012e44ae05d80b920a7450c0f14089806e014484f824d052a48e2041cf1f20ce03c481f809100d23e0402080830112040c2468495220e441488084f7099648a23f6c103091a415427b90528fcf039c148819500051f5e0868119091e1ed63da819503263b1a3dacf03032e3daa001c093072a09dc3f688770f22123c00180a88f4f09cc3f387ed118a21dc3fc879105de02a41e992d48f2f0a441478f0e891f024c0e383950f6a05e2229c06f23e9032e3d387d721ca443482690ff200201a415f8091038a07c4229907701e2485c7978291032a09cc3f387ed118a21dc3cb8791019602a401b8045225201b4044848f090644b427b912a88a707c408981c501220afc03492ef1e5e039c14882730fce23143cb80cb08a645ae97690b688a70afc04881f1052209cc3f688770f221fa445a877301ce01a41268043247e02a400a819708a63e44895848d24651f5e3eb904521aa43e47f78091038e0e5416581f10676464a3ebc2c1242e45ac03487d7207e3fac78f833b01ce463c84f805125da419c903c09100da020c04481030926122c8839101220a132c02284f72451463e073806903da093414a918f046d1f5e160809303e21f5c7d98edf038e0e54073829104ee1fa43f688b510ee1f343c887bb240e3f0c0ca80a9000605e2903c29103e24bb47ea824d0086085a3ebc1f101260b0493b87d71dea4094073829107b209cc3f388c50ff20bca3ebc33b039207c4049806905820e5408982770fd21f9c3f688b5118a21dc3eb881b0f76481c94c817904a609341ec905d1e0641c40cb83231ed549de19d81f1012601a416092771dea0a4413987e9116a1f5c903824d22d201448185277867607240f8809305820e548c9516b858201b486490371fc23c5c04981c7072a044c14882750fda21dc3dd8179032a065c83292771ef11ee6310916a8f4f1e9c3dc8e99200205740ac90771f22493607c924c8f731e9c94390d5219239bc81b87b91fc14c2e3f388c510360eea983c3232125493e049809704ee09d40f7828d249e424a3dcc113038e0e5404982c10f7205e40c8815d20ca03e43d952fd90420efa3dcc0930f7222843f5827502ba0564146906524023de2943c7a705964a1c19d8fb31fde38947f5809104aa03b41ca81f104ee1f9c3f688c510ee1fe440d87bb25fa4a547e152fd838e03e497e83d303c24c160488191035a05e40888f4aa5fb0b2c1dd5287859601a49438e39208a40fc7d98255012607c40ae9207204a1f5c0ac88b51eba1fa4900828d04e54a1e1658091038e4a1c7f58e7d02ba419c07c81591f0249360d687b38c3e078a3d3d24d0f4e1ecc86a90c91cde40dc78b82c101260e540768039052209d43f387ed118a21dc3fc8791015206440ca906524960f4c3ed524b85820bca3d9c33b25fa3eca3d3d24d249649343d98091038e1e9c86a90c91e2e0b041ca8291103a09d23edc61f03c91e9e0e3809100d20b2c3ed8e8521f23fbc793839503e2044c071803904ee1fa43f388b5118a1dcc3d387d70f2e00540a5823d01960fd4229857d0cd213cc889846d80e611b23edc2cb038e02443ed9287872a07c48c9c277103b1f9c462881b077d1f6e16581c70122171c7f58e7d02ba09540769067103a187c3ed81e92326183c08391050afa441c27b92b8903b044c1658069038e02442e383d30c3e1f6c307857d077a052c917881ca49b4394886904d21fe3a6479782bf012207c412a80ed052248dc13947b3a61a1ecc925d0371c72411477a903f00d20b2c12a808f052249323d9d30d250e02440e3930b038e024416587b321f23fbc1ca81f1022605f43dad27b04ed1ece1658069038e1ecc1e987b504aa03b4983924b1e3e044c0ae803920ce187c1de881d116a1e143d3808102964a26237857d0eae170a3edc06909e6143c289922b220a19bc88447b5838e024473e8e25072a4a64089928902f91ece16581c701221ecc3ed8255260e492c089815d20ce187c0f2819102f61ed4462881b07791f6e73e839507562ffa3d9c2cb00d2071c04883d9260a492c08987db1cfa3c7c83380ed0072187c0f281e90322041c0bd91070f6e1ed43d988b5118a230c3c287970f160204065851701551f6e1658069038e02441ca87daa4970b2c03480911fd63b7c1ca92070522492c13a53058596071c048825505d239f4712839502264c12986d30d206e0cec7d9530d8122071c97e930ba1aa43247f08f1705820e540898291260b05f413a927ba4f61ee297ec09105960cec7f78e251fd63b7c12a80ed072a07c4148923704ed4a1e97e930b26024a1c7378fe102c2437a410c87710414a1e9439305261a3a140b08feea61b0f549838feb02c239f2983c2cb00d2071c94c9307240d4a1e1658069038e024487e8ff926060e5408987dba40e05f494387daa60b094c982530b9d3240040b09118a61343e41ea90fca60f1f5c45a881ca60b095c7425303a21609547475301a5fe3f8419990dea5ff0cec1988ff8a5fb38e482481611f65212e411884aa5f7230c3d952f9811e039c14a804301514bde04c92e4a5bb01c496e52f583f608aa908c1012421498e9318276a293026c8a452f38a0a1c4a978c6a1010d1e6e3cd80caa5df)) (q (ReplayFast.packedGroup 6 0x4a76191905ca4b73c0c797916b87b24c721edc273255e0a4477a42eda46a0bb41ed824d04aa427c9768e7c87b7032c91a82ed207e47d478f916b01ce43fc15f832f22e639f41ed9309253a496a955c1070a79496e87f8f1f22d639f41ed90fd057e0cbc11b81ed213e059c7c0811906421e1692d815087b700e407381c701220afc03483db0faa484c3c6878724da0204279846f0f0a427c96b80ab0986145c8839293820e188429e478581ce488c3fb82bf052a4aea1edc2bf065e08ec1ed80e7038e024415f8069252600e407382bf0f0a4aac04052d7832e4ae61918f80a2e703fc8b9909f230f01448b3517381ce0afc02181ed052a08dc3ea92230f1a1fdc05482ef03220f4c8b9516ba1fe0cbc1b28feb22d639f412a832f01ce0afc0e38091022645ac73e81591f0200e495c8069046e1f6490991870f0e49b40a584f30afa020400a846f089a0fd42329104a2d70afc976918f213d0bb691a82bf23ea032c19781f105da3bd414882730fd2496411b824d04aa40c49768e3885db07c415f92af0fd21fac92c881f046e093412a82ed22d63a62176c25504a609340f8931d07a60ba417692d71be63984981800306464c4a96bd17322d2064402880031e1d4ace92c92cea55f09dc139839505223cba8fad235019647d4197910da21a41140e390f9072a0b1c0f8881ca3eb485c91a80cb23ea40fc87f8e7d038e4abc83381631f020cbc87f8255057e05a487e92b3046e4ae60f6930ca5670f643ec881f07794abe9268f8102ce43f407c861f071207a2955c4f30cd211bc2279105254b166423551f5a46a0afc90b80cb065e07c48fa92a51d3241dc12a8163259e3e443ea9249262e09ca952c1f1057e0cbc95282551c9a38e41ec8395263a206e13b924910354a960f882bf065e4b3c3ea87d92492207c13b8395204a0f640e183bca4b71d3c1b351f583e20afc19780f924b63a6412a92cf0faa4924139828d051e480485b8f9100ae02f405c81590bee47d480052a38b32119292dc1f1057e0cbc92d824d04aa398471c8057232606b489581111c15496e92d80f903e20afc96787d5249209dc1398395051a0a3c8188057017a02e42fb91f58b2a054401791f4a53f0f4c94ac61f03d1496e0f882bf24b6095471c8395038e207640e8276a4b707c415f92cf0faa492413b8273072a0a3471c8fb3240205647ae436d8222123a1b2c3650e4e0db2920d24108b148d6065832f206e439486490d5072a0b1c0e392351e2e0a4440e8274a46b40dc87281c721920b1c1ca90d501960cbc90b8e6f246a41941ec83b902c6206c7bc924904ee07bc8498323249f05a486f5235a06e071c1ca924f246a06b47bc5235a06e0e540e39235249f03e416381e1249e0f4c91cc7eb103e0ee291ad0370222071c1638395032205e497e87ba8fcb0af43f24003858e000a915c08f247148a604792e0a33701a494f519580d248aa8c2c0e5245123260399184918f13ec96b48c5857e4aaa3b7c06b0edd123e163848e84e3024c13848c385824a5245ec095254922d616592b8916701ac92d48b18bee4652457c5f5233522b603692f0914f01cc96f48a589ee4aba451c08f25650206032808082f302440bc423780d208da056c08f015909ce049827282f702440bd417d812205f222cc06b08b102a604780a889530254254445780d6115a22ec06b08b9116e035845a847b01a411e423980d208e211dc0690475052e033814a894f025425340ab811e02aa13bc09304ed12ae04a84aa84eb024c13a48a180de48d244ec8bd115921a645e8868900f22f440347ad917a1eb2440c8bd11011fc646387f08f7f231c3df4773916a1dca3e6c8b50f9921ee46192a28edb230c3b6484391862272413c8c31085209641388249033209c40c47f5904e1fd23f1c8270fc51f1e41387c68f63209c3d8487390f621ca430c87b10c1213e43d884e908321ec42047c590f61f1244bc8a7112d2236453888c909b229c426483f914e20fa441c8a711051dd6464877483f323240fc489191922242444c8c91111208e41188a490af208c42b4831904620c243bc87711452036450880c8ee323143b8482b918a20aa390c8b30e4122a645887208f9722bc390477591521c820fcc7cb03f100563ba80148ee71dcc00a47718ee200523b6c76d00294c761ca81c7058e0ee298dc2db0de20f0c14552cf80d24b3a988c1bf26214aa628192a8a4df01c493751b5813646d28d6c09b235946be04d91ae8973027425c40c1812e030205ec0970179090e03882428977027425d44bf813a12fa125c0710495091e0388246848b01c4122424980e20922145c09b05150a0e04d8282850b026c142428781360a1a8a3c09b228d0a2604d828888cf01cc233415580de0552045c06d011502ee04b80ba8173025c05c40bf812e02fa0a9c06f02a505460378150810f01b4043513b813244ea0c4c0990311061e04c8186831b02640c6446980e611a2235c07308d511960398464a2f310348bc515b80a2456a91dc103247545960299164a63313843ad47e58fca09ca98bc28f216e05a41919118a62b0a4c19190aa9e67166479947e7858239343f38df2a627382c0cb8df2a6230244088819302f1053e037814f00360434895530f8c8a00d2986c323213d4a6636a875a8f0b1e1445a87fb05e91fce45387f2a50f) (q (ReplayFast.packedGroup 6 0xc2708e39204a0f940f4924d1eba44340ac8fb2a62705cc81b5303a26e3cce40c87208f2f148c0b980031e66034407b80fd1d5603c40df81f100d20af4049879724da484c94787ff046e09dc197839324aa0f42799c00302e6148c799930301e24c4a98bc28d017202f40d99318a6274cb4986c3231cc14bc627984f709f23a94756807325e14c0e02a91668f2f13e43cb529d8afa183a91ac4f31f3e13e49788fa09e673ccc07b90bf9c163ce60ab85171c493cce0e581f1057a3ce4139828d051e3cca79cc1f1057a1fa492c8237065e485c7058157247e3892799d2171cc2015c98680b88f2f1d8c756452382e607c415e800309c2093412985230f2e3c0c82e90710522039c139928f0f220c8c990479784aa094c12681f10f2e49e4730832326051e9e202846c8f2f0af43cb8f2b1f1a0a440738197008243ba3cbc2bd0f2e09cc94787911e6603d407387a71be648ec7874f33a62645a49769265006e4cd4787479785221e5c9768df28f4f3aac97690be8a47095498b852304a64bbc981452384aa09341f280f9242e078491a8e6089c305cc0f8852301da138499284e10a4605cc00187a701a2041c07681f11e663ce499193369e733ccc07681f1057a0f94945932303e201a40498f371dbe0714089929d07260f4419792cf242649b427c8f38a53b09dc3f5922502f249860c887da9e6707c4799929d263d3cce07681f1057a0f949308781253a3b1c79b803b02b2020476f847506a23ccc0aa529d81da4c8a930c1f12446498411b8277065e0e4c1e847a789c2148c0b98003253a07c43d39331266f3cac0b093331dbd3ce63b18f38a53b05cc0f8852300061e9c270929d263d1e9e07682bd01260a4401c87a6a66b0644054531f9d8e059c795529d87ca4aba270c5230006138498f929d20e14c7e98f8f6b02c23f0c999c11925194a76270800302e6148c98f8f6b01da4cbc147929ca63f05640b38fc30a2e41c293dc17924f609da96dc5f30eb5464e84184f90ec64212270c52301da05cc0f88093000603e4999931f09c205640b38ff925fa0d6c19344e181f203b47c6827502c23dbc7a5929500ae464c0d880f901da07c404983d30fca1d6c14692bb017a3e54270803f1f3e4bf423b832f0102485496751878be21d6a291c17303e2148c8c38f030522039c91b5187a30e03d40738df31e6e48ec787849524f23b1a8c3c1f1230e4c8c6f945238a464c5a13ac1f1057a0a3c13a827306ea4ace95987e88a4703e429180f5242e3aac9268e0b092a398402b919303620abe157875a8a4703e4001809702e6485c9268e0b265a398402b919303624cbc14680bd26663a3c0ad8e25263201bc26182bd1d564bf419792cf0fba488c42b87f722e23ab427c82f525b6148a8b8c2e322e14bf697e9280a66703e4998c3e5252944361a8910ca65f07c491b532d83e24cae1479236a5b7184496d532987ee1162157c2af264f138405e53259e064c8e1489236a6433c0c3da93211ed54c4e6f993132642382a8c3c0ff230e07c43cb9236a6430104054531fa40206b414687e507a6078298bd2171c9948de15e9236a61b02f42fb81b6a61310142408442a5fb048c19352f185c6037a970c1b30eb549ce3318442a49f137c3ad417382e6419400192731cde493c0b18f79251605747f052d78efa1c82939c17320ca485c78b8195057a41940788f170522496c92f9092a4b7010c0f790ef815249cc13947f98dae0ad213ac093051e07bc3f24173857a000c92d8f170522039c0b987f91cde096c12f909321be0c8c1f28f1700723de40cb80a90f16498413a839321de0f4406892af83c248ae0f485f1037543be1a881591fc11fe607f92791ef2065c02080a90f16498413981ef230e424a0b9cf17255e424c0b98f7925da39bc0b3815921be3f8428bc351247d05ce78b92d721be49e47378039255e424c02d80e7052205cc1e987f9020e43cc0b08fe102320544877819101521e3c92b8517010143be02d81e50b4e458a3fcc03903c207a40c880a90f1e495c04081611fc218a408c815121e6145e2cc847521dd05ce01c806501ce0a4415e809305de48ac3fd87f90fee064492b878d24920204056827502c205cc7f0887b0232458c0a885170b4e43cc96fc10703c54b5e78b9307255f039c14882bd03de48de91b8272a4b74abc92d825b25de39ba204c40b08121cba95dc057055e4ae627280bca55f49347bc849524b548d60d8875b00ae48d292dd09300ae03e48c981b10eb648d615791f58db602f28b5c4e50eb544363018154a09b1f3410b47e7855e1d6a24ac2bd051e011c065c1ef04e6085c3e687e88007032c197923500064432176c04f22cd020e0cb836c800747d491a82ed000643fc833808321fa12540b48e7c892b3c7c83383d9207e06541ed8089a4be427a041cf1f20ce0f6481f819507b6427c0418e7d02c64ae2041cf1f20ce0f6481f819507b6427c0738091057e01b4044832301050f6e15f824d01ce010c14a922a80070bb491a82bf23ea07c41ed92490ff2000c82690251dea0f64072829105e5000e91a80cb065e07c415f91f507b61fa492c823704aa094c126928f0f221fac40f82ed092a000c838916b223112563f38e988007496c0738291000641dc85b819500a202a48fd8045092a44a2001c0e705224c7400183d90f6a) (ReplayFast.packedGroup 6 0x65c0ca8f8124f2419a9adc30b06494d66287846ca6af120423353558e22420a9a9c02925014d460d7934f8e1a1d6a98ad3151e554d3678780831edd4d2e36a86cca62b020c7c653118daa452a93dd28b2686382c1c9811124f545ce368875a9d5b0b541628097262a037c73084f3049e45c42878ead22e63a92157c3e325164d0c705839304ee1fac9129311055e393299cd3392509120e3688482a693483c9a3c01b22cd4d1600c9166a46f0f9c16a92ed246d4d0e16a83e306a20f429a0c6d1267f1bc4365533d837e07147e1533b82460eb299cc30524920a34139533180de037a997c1c7037e41da91cd23904ed1c3e387875aa6570c14155875aa62f037429e530187a60fa498e832f25064c02826d04d06094c5607d927100ae0aa40d8808901794a961ca81c702f149961f381e0a4b73de4926d20100aa1f248265237860a47de36e82b6a1f30b5497250698db6452a826c2ad0eb53e1e09f811d06493c9e1fb8456819701040654e858de6037a0ebc57d02a1022636d875a8007000c04490452216075c742816102ce3fbc9998f8683af442c86a81d7049e47da0ebd0d503ae038487c82c5242e41320ebd0d521f20b1490b8f2703ae41a40ca920723ef497c85541d7a1aa0b140eb518f8232054a8b9c66f22434914889c7dd217f208c373504d9e4e03a488b91f7221e011424c808700a242ac065c2930195075e8b4804f00a23e1c8558173832e481a044c00302e6075c87e80891cfa1fb60b081670a451f962048442811343f4044906702ca057c291cf8126663faa044d2171e3e43f4129903f01123fac8b9832f06ea4a0c7c0819707b64bb484f4089857e0cd48c7808889c3485c78f436186c20d6c39744958a1e4a92241c6390d9909d636886cc83af05cc15f8003012607c40eb829101ce09cc3f4925904ea412412987e506ea4b3a13ac17303e20afc0eb829104e64a3c073809300d2000c29181bf032a48dc93690bf006e011413a825307be1f9213ace8f223a47dc89284f72242120c8fd41d782e6000c0eb8ef52092094c24a84e101e205a413a87ec892b094c9268f5d02ce12543f6ce3924be40c20ebc0030a46075c795815f02ca3b7c9998ec683af148c001921703ae058c0b4815d1f1a4ccc7fc41d79d1e057c0b28e252666382a001c00303ae1fb486a90f9209a41a488993171d09444e79390d5058a4114834819501ca481c85583231e4e4354162904520d2065407292072156014404880691f0e01048b391fb0206124c2459117221e444c26584f72309481e149925aa09b43e40f882c51e4e0f948268e85240e3e1c3ed8191262a42fa903c1590a2e3fba8cbc65b0e5d42fe01c80e321dd41361f280ff24ca07a42f8927903751fb60eb800302e601a415f904d01e2465c81f8ef5012607c41488273249242fc7ae928b1f66070494287ed02ba38e23f6c2bf207e3bd40f890bf1eba013c8b387ed23f542fe0788199008242fa8cbd197240e058c0ae8f8125163faa903c2bf03e2481c01c9236a40f058c763928b02ba3b7a8cbc0f1057e01a48cb8f1f1cfa4cac7f5920f0036481a995c1571f02013c9035313899602aa8cbd197006e4cac8cc9312a657465c07882bf02ae4cac6f98e0b0522065492d930ca65700dc8cc519783e20afc91b8df3232e145c76f5197857e07c491b8157232e3b1a989cdf31c4a01049458e0aa46f03c40ca90bf852243ba826c173057e075c001904d207e3bd481281f10522039c85f8e3904aa48da85fd2ed24ca40c40c8925aa09b05cc15f806903ae000c2918f1f20ce039c1f2904d1cfa095485f8feb06a244163ab8390a17f0f9404881c502b23e049298f1f0072441c85f887b0f020204237847708ea4404882805d080a15dc8ba843f08861b7c8b6504d81ce4bb4932909f032207b414a824d008602a4826878e82e740dc0b990c883af000c90b81d71d0a4c4c98b9068a633140c232531782c605747c3928b1fdd4c4e3cb924d1fde05647c3510d8a0614f279cc70b0eb5075e90b800303ae39f479c8f8125163fac926815d20cd3ce679c816320cd42fe27c876322113ce63cb81591fd51e5e1f280f9055f44340f441d7a42e000c98981d701fa1e5c12682551cc238e402b8523217e0abc3e4c0fd0366137c05d479783ae03f4989921726321e5c71c81631eba015479c479783ae03f498c931300061e5c3e4805501fa3ce698b932e8f93058c0ae85171e95075e98992170006075c07c87c9049a09547308e4d1e720c8c70547c983ae03e490b800309c24cc40eb80f909c24c4c001879701c207c499587c89f3700cc22047c9837e038403482bd01261f240b1815d1e960d440aa85990afa3e6c27b8475264b21ec3cf878110764c9299bc65b045513862709024a65b1b7c27347c982c63e7a0ebd31303e201a415e8093242e025c001932d049a09547308e391d56015c29181bf01ea4bc443d926d0f924a3c139828d05d202e405e81910986075c3ca861108de1d5c2e285c3235615242c99335a2f608aa996d21700064c6499693319c72058c7ae928b02ba3eca996d3192626000c3cb80f103e24cb4995d28b02ba4cac1918fd4a65f03c4997532d837e03c403482bd0126025c0b1815d1f3e3d2c037835102aa48d42be859910f61e7c7cd8781107611d4992c0812647001c22b5319a42e)))) (q (q (ReplayFast.packedGroup 6 0xe5440e42af81c238e4977937a82e7000c1f4808301c23de416281f1091e4b040f48191055e05cc7309370855f4d24157448f86da1c44001436d8106000c1b681cb01e64ddc9748eaa86db020c1b68e4d242e4dda1b6c36d010603847bc8003091e481c3eb436d8106000c1b6808301c23de400190e501d23c0c903922b25d63d2c8008ff91faa093c91a4f4ba42e3b1c0ad881a9e070fa40709294903744940748f2a8faf49e4915448f81c2462c1f48eab01d248f46f9436d9c9a4ba49bb417381c207c487280e907d207840c8937125de3b1c1b68f2e810705cc2478083204a058c0ae8fb31eb9020e24780031ef205cc38880828d23191c987408381064ccc34882c500d2024c99e87d724da21dc40d815d0ec61ba4808481b858a024c034926d10ee1d8c37490848faf464c0ae8763216d1a463eb80828d171a2c348872e8faf4ccc40d932f0fae0f740f882c5072a09dc3f5881f22323f0a40dd07702ba40023ebc2c503e20e54985827681071c4403481f1058a3dac40d8083241e4cec9a14083a65e3d2c93184f3103601bc3eb81630106420c78184f9012e03ec8428f8d85ae037a3ebc4f3103601bc7cf84f91f424a3416b802925921f5a7b5cf6b02ce058c8384f6b9ed605a47c64f4b9f22058c83b481b90363f0c0b18f4a903705640ae8f6a891f05cc001848f10363d7498383e9209205847d9d3331f65206e082816726d24122247c0031ef205cc2478105240e206a959c6490e5d4abe382875aa4f70414903c3e72529206e082881b252944a612b9234a2330cec1df50b7a01e13e4808481b858a07c41f4881b223205849999000891f04142479207216e0f9c0f081e90c4e44a285bd207091e3dbc85b905d83e20b141ca82770fd6207c0e383d320ba0ee41989314a40f123c1f490b6a3eb025c0dd50b7820a4942247c105091e42dc1f381e103d217c4894d129037544ae7cf8167224944a63f482d5012e181499847e98fd23fe40b38f4aa16f123c16281f11ede4acc2478f6f260e41760f882c5072a09dc3f5881f038e0f4c1dc832f06624bfc7c692810222006c8954f6fa232059c7c847e982c205647c6448f820a0fa40f081e90be206ec08283e9091e07a416a81e10be24132247c10526c60fa4082905d003600dc02b8059091e44b47c890b7225205641288477200202049408781065e488c967448f858a07c41ca81c704ee1fa43f581e124b248940c8848f02f24c14088814f04a23dba82ec105258206c43ad82ad23e9123e0ac833b1ede094496741739ef20b140f8800302e6417471c8e4d1d5a38e4388848e9d1f17d43ad448f891e3a3c0af93331c49123e755848f1d320b1493d80fb240d49ee16281bf24f6481e6f98195240e4c3293dc3e305aa0b140f880690126025c9789338891f06fc0f8806924c613dc752848f1c4a0464932c5a302a1123e0f882c5072a09dc3f5881f02260cec24781cd26393ab672681bf1c164d9c0b281571d5a4dc282ec00320ba496e0809326a0bb000c0808f7905da417291ac2c503e24daa82ec2c520ba4bac8128f5d20624ba477a8199240d417697582c503e201a491a92170f6a496c9038f6f20ba0594859525b9d8e3cac0b28f02a46b4bac080806d012648448b387b5003200dc92d92af05aa0f8c9a48305267a0a341399249251e4a143c89235264202a40ab8edea4730f9c9284ead9d1e49ec7124e618a6e022a0b9c003020a3de416281f102e649e471c8ead03c206440d681af1be6481c730832324560b54995522b9d1e0b140f88e9926da0e540e3833106fe48e2756c3e71d32206e1ca881b260105ce00181051ef207c49bf81731c72382c747815b1c4a01bc932819126e20f9c756922aa4cb04143d9417380063de49bf82c525d605cc7ae9049019740c412780cb242e3bd20b9c00325d63de49bf810524ca485c0b983e7245549969758105242e49940b9c2c526e64dbc9a68f2f02e642da9a6c1f1262a093c9a6537f87d24c1e0829294a55f3cbc90390b6a4b7123c9a68111240e3b1a872c1f11d5641547cf810525de48dc79b808322593de69578e6f21ca41940b1815d1ef24ccc7f050f38822103c39750e5a55e39bc00190e501de038c8798f1724b604140b390df25ab0fa492850e5a55e39bc87290df02c23f84001937f26663de287ac83b08ad43969578e6f00064dfc7bc93831e2e0fa408290e505aa07a40f085f103221d6c87a909305560c1287ad20705921c1487a50e5a7063c5c1f4810521ca4c1c16392d5240d4e0e1f49381820a48f29bfc10502ce437c9b4c3e92529486e04982c72435498e04982c7072a498a957c00302020bb495744e78bde139a957c00325d6424c0f78101206e3de408892af20ca05940ab819321be3f84247934921c94abe00192eb21263de481b81ef0202485c78b808321ca0f9c9575215a42a08e2959d31504ae4da20a7c1f1072a053c13b832f25654df62818466a6f73bd40749055264f126404547c98f921d6c1569326a6f306b49325377a6ee03940798f36a6ef3c0c0749082a6eb227443785caa6e74da47c88f2f019642da9b4c1f1072a4da498a53719d320db4705536f9ede093c7c6536d83e23a64747936b872a4da619892b304ed4d9e70581931c99085e0f68216a6cb0c341d6536387d24aba9b0d215046d4d7e38486caa6bb) (q (ReplayFast.packedGroup 6 0x4d563ac809701360bfc15a534d82ea292a99fc9590bf62572993c09d01364cfa898c76714b53bf63b3895c9ddf025c04c8efd1ddd3d9620d91309dfb4c9c7b281971df94cf640888049ddf3bbc80f4f55812e026480e8eed03323d5299dc37b12614ce61bd88daa667180c998c76711f927063b389c0a65f027404c85510bc54cae4e8876b14bd3d5e378871293431d9c4d04eef9eae0664777532783260654760532185b2080c122531fa62a07ec34c822aa62b0b4c978530f80b202f2986cb6716aa10745a3530b8e2a1c6c2c153058412082c39753018e5e082c1d652ff81260af493652f183f60912966c4fb07fe117496684aaa5df10149ab52e9820a0fa418252e389fa0ffc337845c88b719bc22d421784a2085a96ac3a3030d13662f784d90eb54b4e08280dea593144423552c585a20a7c960c1fd05054ae601891b3227204fa945c62f0ca5280e02f87e493cb27944e9841f14052796210841b13c9494626384c51d8544c62519130a49b217444a523d8c5a18c463152398d9e1b5425c4349820e03e4764434186821c641a4523587ca0cbc1869234a46f00e426380aa9deb128c77a523587a2180c06881e8a4670b541e8522b8d661ba290ec09b05b6037a908c127031d481e02f8034a36719048c9c74d0e5d462e17e86e3016a0ad20f7c2bd03de0a3c139515981ba034c122801d010d44b60908152a2571644894c50f08d54136284904ca23316447a4510987460b6c1e85107874646ba877c2ad21cb03ec05e50b787da06bc3ad43c187820c4c1d350858c5a193a841c5410ac141de444887ca0cf21fc327505d8bda1d6a82ac38b06d141362068466a04b220444a44478dae1d6a21ec43d003e111a7d9c72b0ccd3e8642d887f0c9a1c6c2af4f798a9615ea7b7c225065529ce186832a94db10d42bd4a638e9e0da252bc30b0651292621a8666944709fc1d649c990ba204a4b2c6390d8d23660ee83ec8fe721bc42e85608d7318f431d8034873b1ae41ce45d385f24b121cec5d3073a3de4438439d873a295c30285d310e2225c7b787f311b2023404780930c321c4c17291bb1392288c3b282d501be0c0414c896494471cfc51146b98ba621c444b86b88ba70e742e98a56946f1bec06f4a238ed229ca0edc1db01bd281e08281e093d704ec19545d3812202542ff8603149228dc2a285d2934b203c3de490384fe1b22267c2ff0e250e764f58fa111b202340488095011e024c3b589c9099e29b4378876507620f0c1e489a5073a205440b8f7910e6173c524860b0bae17548dd80df1dea03f438944cf93d61d6c531889910e6024404a902514463d2c52485eb0bd2240c2678a0694c71d9c5398fb30d4a298a812c76b13923e8404880950126179c2f985f51492281c48184cf0d721aec3b2871b0e3a0ec41e191d71349133e0488095011e226c44c87c7109e067430984ce93d702540478f6f0db62264503884f099e146c4f587670d5629ca800c1fd05093ece04a80931ed53e8639f876714e53e463b083a89f1b07440ce4f818a0a14ec06f46b9812a024c37286f10d713de644b875b1edf025404986d90da2298c5368f6b8c5e1aea7aec6dd0eb51ae635c8a6c9e97150c2e84f3780d220e441b92132486002c11c4f2f812a13f443d4f03812e03e406f4ead8bee46cc06f809703713a662f485e29cfb101423f84649cc34b4c33a43bf872a0efa71cc78d1069228622c921d0101207608392e28fdb18fc36347e985820f64936882107711f5e2f881bc8f93013405d4797813218142ff80df00460622295c6e309dd148e2ee913a89c31d1c3b2448f824e0c340c3436d82020abe029915882e7198c2488440829f08ac187832681970b140f890ee810703a402284cb0159000e00180832192032c73e814f20ce058c0ae8522829f032c73e937f0fda43f2075c0592571032e06590670202462c7c0916702ae006c9468fea8197496c88380cb01d21382065d03f220e0404036809100d24bbc8b48f1f246e006401b805326ba43fc88082cb038e132c055878b10f613cc27c8f8d2211020e0018f7901060384065807b01d603bc0719355029e4b540b98ef5209249340b38f5c82e74b540b9924d1e5644a491c8f2e82e74b543f4931f02e63dbc82e925082e7025c16a83e7266214ac0f4414fa0aa3cdc0a7912b26f2123a0a7c3e9029e403c0ac93811f3d053e82a82c50f2e053c89640cb8106000c06581731c72409403680e524223bd20b9c0cb01063de40018173055e03848c58e4d01ca37cc02a87c8855f0b140f88ead01c24c9a0b9c0cb01063de4001836d02e61f5c1578e4c8faf0384450448fa24a48d489642af81e63aaa0b9d377058a07c490b8eac8197032c0b992791c7105ce0658173010603847bc80030fae0f9c0f081af0e1e020c07080031ef2032c0b987d707ce07a40f081ad06da04640a885ad246637cc0748eaa819705cc7bc82c500060abc71c8f5d20924bac06542af82e6020c0708f7900060abc314848f10370f9c0f4448fa64e48aa157c08301c23de400190e501d20abc16a83e703c207a42f8848f209a37ca247c0e107ce07840f485f1242e06ea157c08300063de487280e902e60b1491592eb055e206c787824f26e50abe7bc8173242e48aa0b9c08301863de416281f100060abc247817325064a2c8c5832f1d32) (ReplayFast.packedGroup 6 0x24b42fd85e31c5e24a429f935512493d4e128824d1ce93c9606a802b0486026c843909726e6395478cc2551225127e3ad801900560a3424f4f05812e026c78c81971ef9232e1f283e9051a025c1ca87c509423c2a3e2c293051e3c92250c75b003200ac24fc6d904550bb606681e2845f4d4c1c787b51cb60bb4820822f06463d84998422fa6f63d4c8b9904101aa00ac121809d012e023404d875b0db61b6489887c526ee425c772909f1e0a421c82c8fc9057e238446588db11de127c25080a3014a0704089822f24314dee7a9904101aa00ac121809b07c61d6c36c86db0f8a4ddc9bcd3731dca23829bbc0970136084c46d89311242073c0538ef88f8b03540158243131224043e28f60a08345cc1379130a03323bc0ba89fc9ea73d4c137828d012e006401580990eb61b6c36886d91416241c49d822b26f2299a7a9c0d50056090c04e8097013602647748fa9206640fc7a99029052a40e41f1870f0eb640f436d90410676131c4bc4f538136026480c832302ae3d4a775c09701320a4c1478eea9e173c2c14890a4a6bb027404b853309d90bb69a9838f0f6a396c146801900561d6c176935d0b8e4ddc7b0826f0da21b6436d822b14ce4dec505537781aa00ac12188e126ee1b4448353778612236c137937707620e6440988810db224049c2c21326ad4dde04e809b21fe1b6c477535da6a60e3c3da8e5b0eb60bb48b985ff205f23e4525826f1ec3026c9ae902f032a065c7b0502fa6ba025c04d8ebb03263be2772c09701363c140ca905885db440471780cd05da00ac19180d50486025c04c937711c2244c4c081750db625e4053902f1dc94dde8808e2f019a0bb419186db0f8a1c34368809d013602649bb88db125a248449d938182ea38ca9bdc0970132241c49d934d26f3029c1098ee48f8b0c8c06682ed220238bc36d812d013a026c3e283e30db21b445028a4521fe299a3e2c6db07de0ec4368809701321f1413789071276282c9a680a7205640be77382511bc11f161848399102e1f1436c8901148a026c04c8175033e40bc81553778136084c815934d04de425c72a8255210d4d369a689069cb7025c04c8e5b203717c40ee81b89cb7033400c916701aa00ac12180d7004202649bc93770bee3ab480d83e907ca1d6c36f8767130a24c452982131cb54de606a802b04860a3404b809926f61d642fa85eb26f24e040da83e527061d9c04e809b130a28fc87f8a5aa707027400c809b0056120c366822b0e560caa9c0c371025a1d9c4c28a3f0e6e150c2b0937f90c223043a9537b819a00648b380d50056090c04b80990372406c1f483e50eb61d9c4c289311cb6084c36c8a52a6f31d9c50d53778ece280272dc09b20564dcc1ca908d1cb609548525373a1363f2419d9086a3cb128c2e54e2f813a02642f38e2e9f4f121c2334e2d8e7a4792518d35514611ed69a980cd013a025c4d68e2d1f4e242c0ba8a4f26e617942f385e914be28a48808a0f03c604c40e787b51d6a131c2e284971ed94dce4d693531c5a3e9c4858175149e264c04e8099265e178c51e853f0a9628a49aac73d029204c48e1c58523861582880c029003204fa7d3c99301aa00ac7d38243203644049aa896ca20317ac52785f7141e027404b8019013600ac04c828d064608ac0da848307ca29e487fc26f09464dcc87f4fa7932603540158fa712da090c88087590bea17dc2f58a29141e293c2a1937723d204b4195855f0e561064210866714d54dde184809d01362164407932714f209bc251839926e73fac19d90c8a2033e9c4b6809d012e00b400c809b013206e40dd81dd02761d6c51485bf265e293c36c86db0da229ac2228a0f14f2108413784a322014dc636c86db0da229ac5078a7926df18bc13784a30d7540be14a9038a057025c04d80991dca40a4148902a9c5f152c2f14e2d9c5e242c4c980d50056090c716896d1f4e4d5480dc09701320c8c0dd4fa7812e026c04c82b1056e0fa47d2c759037138b649f80cd003238b48b3936e9c5b3e9404c8fa71c593e96146809d012e006404d802b01320c8c11581bb090617dc2f58a79141e293c719c26f094640fa716c28d013a025c00c809b005602647168323045606d424183e514f209bc81e4e2f813a006404d802b013238bc1468e331f4a0c8c115848314f209bc81e83e526b93e967198e2f01aa00ac1218e2d927e033404b8019013602648b3936f1dca40bc7d290291c5a0a441f183e502ba406a9b7c09d013602641098a6b090629e41378fab9c6209448194e339c5e264c06a80cd013a006404d802b01323eac121893f1f4e084c535848322ce29e480f826f206538be4c9830912da38bc71950278a8a44fa7d3d02706763e92717c96d1326035406680970032026c01580991f560ac41f49167048624fc80f90171c5e05747d3501f867638441288fa49f5703540158243076206444c9809701320c8c7d583e91f5f4db419d8f3b1f4606647664fab927e033400c916701320fbc0f18603147a05247d38e1104aa3eaa719c0cd012e006404d80990736204c4408e33056a0ac437086d7041a29ac9ab8a789c670f8c1f48faf22ce407c0ae8e328cf319e4397536d812e026480b8f5103323b9a9b5c6dd05694da644b8814a6cf220c3265363842642129aec09701360264774901903323d4a9abc62f0c9d))) (q (ReplayFast.packedGroup 6 0x35404b802b0132029c7184e5b81aa025c01580991436233c2ff89f5142e029c0ba8e3184862912465c09d0136120c04b802d0032232a47cc0a10d6223f2465c6d511951ac646785ff11de23e4358890714df1b4499346b1813a026c1378e308943028413a8767094a027404d84a10bca17bc358826f14de23e44778e3189464ce487e4a6f84de026c04c892d203240ec532c37b124124b604e80970136029c78f8f1b09460dec49646b184ea1d9c05084a5094217bc2f287590d6129167768ecd066a3b9a4d0c4211de11ac6358932726991ac6050932714161ac41bd893a89431d6405088fd094217a451f817513424c9c52d49a181360264137933b20751286050933b11fa28040538a1b013a025c01680190136026478d8eed04de12842418a53088a108479444a58f3a08bc50d898506121cdc04e809b06fa12943ac85f70bd6280451f8543133e296c13784a321f9267e04e809b09061b34529862b13371084498c8a9125321842af44a5845e261418487370ea2025c04c81bb025a1ed452984a5143618bc2df932f147e150c482c56111c7218445447b58db21d6a3cec097013217d409d81ba894b1d6c3688a5a893f28942418a1e84eb25040508275093e0dec486449f894a237c3b3849f0ece25744a686b102ea2412358c09d012e00b400c80991dda412426484c7208e412c29b843e893f2574176c5ef119d09d64a080a126a638bc4ac809906fa129446f81751f5a05244aa85a711be033404c895d03c6073c80e40a1a6a60e3c3da80a105da08544a080d50056090c24f84a511be1ac4486809d003200ac04c876712ba09d44a88e2f0eb625640ba88cf0da21b644a689690456128c81b9031049a411213ac95d06121cdc04e809b119e2534471892902ea1e7442c91cf0eea44fc315827512d124a64ae89058bfe2562471c09d013214fc2a185e312b1233e36d935c919713bc276852d08851ac639b88cb0d622542465c8df06e24dfc3cec1310ac2420c2a189550ece4cfa24fc21501aa4ba41f1802b0486250425288df093e4404386875b0d631d9c2f6895c894b08bc77e449f9ec23bbc1ca88ca85db02844a18215812e026c17f936a81430e3c3da80a1042a2684117c0970132406a10ac9a111c608bc880899b042a17fc4cf4215851a08543ad85ef1332029c04e8097270626a409884a31d8d08be71785ed133e1d6c10ac915051a027404b801900561b4436c86db1352268c11589990426029c2518f0e842313f43ce420f90ee49b2050c38f0f6a4d4c04b809b0132396c11782ed0142083c46d82111ec2440471785f3125a24840ba80a71dd1084646d801907d20f948b4849f02ea29bc496420f813a026c24180d50056090c0668097041e0c8c252821107d20f940f1849f0bca17bc2509019042a029c7828de904aa3c4210ac09d0136238487f88f88423026c7b088e1266623d40a48f411c32058c7dc420f842203540158243051a033400c809b210e085484b8255041e395210ac099013640a406a802b04860f8c9749378842303540158243051a027404b808d0136084410a84a50d623f6473290c91e22019c12d90c10e120f8c9748711219a431482f90cb09fa0b3c97346b181aa025c04d82511ea638646f483e325d239dc720833b032a2382252c0cd2689085606680190136026481982511c62083e353808681430bb41179353071e1ed472d80d50056090c14680cd0032026c04c822b120a028449a8901131224a48b38a6f148a05d47d540a1813602743ac86cb051a00ac00c822b01aa090c04b808d01321ac446d8913119e24ec4948215041e29bc49681751dd23ea4819903f014205140a184a50ee6410c16684fd248524a604d809920523b941f293728d63026c04e87590d9603540158243019a006404c82132052427c84390a109421ac432788870fea0a5c17282551caa457c389490585da08bc9a9838f0f6a396c372892912620a3401580190456035412183710136026453282132052426c84383e51dca238437b8235120929964c4873706120e644098807068608d437b8a6492630a3401580190456035412180cd013602641d88931042624044c4916714de29140ba901f206529be06685e70bca44040f18f609263035401582430032026c04c902926e623843848ee522d23c92494c28d0056006411580d50486033404d88db122624d4184892907320e7c1d8817526e624b42f285e903c64dda494c759102a225c3b389310bca17bc993892d1242451449d42ed845e1d649a9838f0f6a396c06a802b04860a3404e809b04de0bb41f192e926be263c48384a1119644042f691309197025c04c8faf1ddd1f160cc8fa285db09bc1179353071e1ed472d80d50056090c146809d0032026c17687c51dd640ac11583230906263c49d890726da08d434c8a6e8f8b396c1378759264e12869a685e522610bb61378759051a033404b83e505da0e543e28f0b06464e0c9a685e503c50bb63ac828d019a025c04c8eeb20560c8c9c1890703c617b42f78a25141604c40538eb2845f4d4c1c787b5051a006411783e907ca45a4176849f1dd61284815449f81aa00ac121809b01323ea48199039207a38c419d8f1885db00648b483e507d2396c06a802b0486026c17688cb093e3c944948f531cca096c8604929813a026446d891302ea) (q (ReplayFast.packedGroup 6 0x9d62d783090732204c42e85ff145a16d450b824b8262420a06bc0a3045e128413a80a112da242c176935301aa027404b809b0056026450780a701ae09bc53c85ff149e05d4522824b0c7e1bf436740d7812e026c04c8ee902ea17fc52740a389420c2413a80a126a6027404b809b014625b406b8e2f149e127c5078a6f14f209bc2518feb1e3e43f419980a70732242c40a85f50eb6225c9b8449f8be6022206bc275014628a406b88cf12da12840509353013a025c36d849f09da17a42fb8a4f121605d44708a6f14f12386184809b013209bc81d8fa90666475a24fc6db0a5e127a405c7451015233e04e80990a7e150c74c8a4e893f25b406a809d013600ac38887070d9629e41378243019a006404d893f010e127c34c8a75046a430c860825f1cc9127e49f89f1145225b40168019013600ac535844311f1035e9a980a104ea128405180d704d61a9c49f8a0f145225b40168019005629ac222822b0842084c48640d7941e28a452f80d701aa03340168019005627c421f853d048623f2051c4a101424d4c06b80cd012e00b400c826b01461e7447086090b62127c29e843f119e286c4f18a3f1402150c20d855f122621648e785cb098e113447790ec91fb146c20d90ed201223be19a911e919f23842d880a30f3a00b400c849f087e035c066853d0056233c4a889d913ea146c3528a1f0456249420e88ee919f028447085b126a6128413580a30f3a00b400c849f087e233c47e894113aa1a94490842113cd250635289210836107c5024921812e244c00c809b00561a94115890d052a0a4c87b9351065924368588fd1066a423a47ec0cd0032021c01689490d4a2584221890d083e0de403f8e8a919f028447085b10c121284051879d0612035c06a8021019a027404b802d0032026c04c81b503723ab41f6812d0eb210fc29e83b111fa233c4ac89691292253428d8f6491fb1d8c36548cf91fa150c2b0885f10b2220c407839904de233c4f686a50836299c49d891d8426195247ec09b13be27f4525851b083609bc88148e181461e7449648db825a1582051c0a304db38bc2d584a48147028c05080cd04da23f447a85b103c6236c38883f291b7238447588f111be00b400c802b0d4a2404221822b11b6107c477c21321752386475809d012e00b400c851b11de1a9436d844309d509b605180a104d612849a980cd0052006413681e3027e1f140ba8a6f11c109b6050826b26a6025c01680190c12255450986ab13ba09b44fc80a7083610fc489426d8bd209b2489cedb1e520cd478a47c58132025c522936d1eaa0cd43e28f3a91c30334014801912b228b42d581e3027e40ba354c73b046a3982226c44d1dc2131476d444d898e132480440a3814615f405080d7089a183a24fc5f704d9113604e80190056026471785eb0bc61cb42de83250d5208aa051c57d01ae028c307444b87fe4862135c0d5014b00ac12140a3894202849a9809d013238bc05285e30a7e1cb4136894104da035c066809d012e00b400c809b0d5614f421f80a311e2286c4fa89d9014e146c7908f3104de107424f40a384da09ac4898859014621944ea869f23de2822136c09d012e09b424b849109d109b604e8097005a0064352844309d21c2c277426b8afa28c447e40a59c5e128439e8309012e00b400c809b0eb217a4355843f014a278c4ae88fd1436280420d80a70a82267c78e826f14b502962f48e2f005a0064355843f01ae033429e875909424d4c04b8941014a23c44fa89d9014e1a9428d8a1f083a3cc2052c02d003210fc04d802b0146275435288cf140a08ac490826f11c1028e2be80d7019a025c046802d0032026c015809908ca14f421f80a311d6029c35289e70456247421082131e19028e20d851b20a24024881912f1e620714089806704d609b4225844d014a028c90c49418afa035c06a802d003200ac4a8894d0d4a1a7c3558961088a090c486896708da2524210823508a243a2489d0830d6304b419344a184ea02849a9899309421ac44c08e2f12fa25040168019013600ac537898f0d4a1aac137898912ea110c48988f98456238620f821321391ac606b85c70d6216ac30746b18d6223844a088f9125b1aac2de48f992fa261406b80cd005a00642d88975010e23e42fb89790a7a10fc28d841b2012447c0b08ea091f3025c04c81bb0eb604b48f4885f112e1a9436886db1312263c9b789788d6326140668029003202640c881750d6216ac4be81e3027e073c0988f4e8d63171c252c0d70c1d128613a899301424d4c49685b5045e23840ba8941013a025c0168019013602644be84a10bde25e40538ee904de263c2418989088a2682250c97d045e23840ba8941019a00a400c80990d6216e409f8087026237e40b08f3a84eb028413a8767094a1284470898511f224b62ff898091f305d404b809b013229bc4c7826f1dd2029c17689788d63025c04d809920763bb413780a7131e4a644bc44a1a6a6028413a87670942129447c88fd0bda1ac247cce2f094a23e43ad85f314c923e671786d10db624b2467d327141512869a980a104ea1d9c25284a111f2396c4678a6f14b609bc3ad8097005a006404d86d90db6294c2228a010842029c78e48cf81424d4c2ff88cf14cb29bc496ca651c624d34137892c94cb026c04c901914ca282c137903a9c63) (ReplayFast.packedGroup 6 0x16ac3ab8333145e146c5298937093e25da49bc149126d294e34f8a52926f1d5c039806f00da388c70e833106f2387c34f87631c5219bc49b4a2f930628bc756892e93d31d5c037806d004e005c71c86a51cee1aac22189e91306278450c8a5f14a127a63558027002e0ccc35284430eae27a448c806f00da243c491893314bf107c74583351c4127a6352869f004e005c221807300da297c5308edb06f208d47458e8d08e227a276dc0cf00de01b44b9851b083e25dc7458e210db6057c8a581e31c913ab6037806d02920de470e4e779cee24b252fca5f124539de1998e390d4a1d5c01380170b62110c73b8973123208d434f89e8828705140a192189cef01cc23a8477223639dc0b0807300de401423a8a749cef009c00b8e9a9c731d5c199807100de009c0118017125a15f42d88e391cee3ab40b381611e7e3f7409f843f1ae6452a756c071004e005c86d8e9b8d4a110a73bc0ef019e01cc038806f08ee00fc4b98e771fb643740ae815909ee0fdc8318f7308ae078c0d6883503223c4c3c693129cef00fc23b80ef00e601c4037816106f23f7c04084f707ee396e3c0883308ad38e6038806d00e601bc01180171cda39a470b84f702b6057c6ff8e3f027e06b40c881af1bce1d6c0748d731cd611c41fb80450996115c718ce39015535ce01380170cbe110a53ac97306f22462533c74307161a6a532c07300e201b4736909104b6434a530c987046a298252fca21046a25ea529ca3512fe08d44934a45947e29145298e0314b7057c6fb4a5380de01b40b28a4b82ae3872522c06f147e01b47098dfb02b6391251fca3f02d205740b18f44947f28fc7b181611e7928fe0ac81671f7528e611e87a9029528c606d80cf0a7a17a479c4a2d82ce05647fd4a298aea1d6a458c0cf01b614f44588f38944b05740b18f4c86671d5c1994a1f8bee078a50dc29f0609282e2f5875a93bb01c403783cb06260dba199c6ab01b6033c1998a0b13ba285e0678027002e078c2fa813b0eb60cb419386610e5a053c2bd86e30881284e371822a941714f4504c70b25b52816039806f00da3fdc746815d20dd278e4938149121d0cce19989e2940301c40368e69219e096c84549f984aa094485149e38e7e036c06c80cf004e008c00b869b0d3e1a942218a010a7a1c1c388870b23be27e44f14a0180e601c4036912321c23a4488f8473123225cc11a89e886671a9419949fd8dc208944facfb306490cce39f80db019e0ccc29e87070e221c2c8ef89f513f31d6c45883f293eb036401180170d36278e1e8830d1e720c9c2fb813e8d3701c4037869a86671cfc038806f06661a6e185836a8667009c00b84430666009c00b844300e201bc0368e271ce23a8419a897312f6107c4c3433380e601c403781611fc64034804847312e61a6c3b1833293bb01bc03689dd1ff63a440ae907293bb01bc03689dd1c4e057c72749dd82d205847e249a780e2269c12f825d2111269e038806d1cce096472949a393c21dac4d7469b80e601bc0368027002e0cd4713900d2026095c337869b0886402423989188d371a6c49b433380e2268c199833521cd268e038806f1fc60cc480149a180e201bc1e38364933f126c0454989857e466a4c2c76f04712606145897d86260ea24bcc1ed121b0b3411c404d809a24324bac053241125be27a84c5094e108c416884692d3144423349678c7e1b3a4b0c68925e1257606981e892b3136c4aac407097125463a48764929b17740c74943a3e6090a424c4a90dce21dc4244941838a044c0a5493f8aa6249620a872e92430b1411e49158ec64a1c74d49138392052a486c0f7010d0bae035866f012a1acc0f882eb120f444c11c42eb85d6240613990bf0fdd0bae175820f841e1b9a47fc1b90fae046c0c748fd912e21c247cc15106dd23d650e813111fd23c603882450056037a477c30902ea472a470c62f0c6235ca435c86b0339237e2a488d38e9e1cba027c04f23f5233e20f88cb8c5e1932456c41d0c9920563ac81b9036e015405e47c58c5a1934266884f1109188e1888137065513b6317887d11221ad2250c20d0c9d09ae04b809b0dc2089415b40d7842a000a046d2150101000e050800301ae26b44a1896f26a603540668097003200ac121891506f609ac1198235134e22b434c89a30456084c72c8f0901c63f3404c902d013a42cc4d388d3011a071437b8211216909ae4a1809d012e006404d802b21863c4c86f82910526433c845870d0e2208ac33184eb21c2436c262899881af000c4a1896f01420064015826b0d3e269c35289a304562454109823506f2422a051c3332119000e25080a3045e035c2d7800312aa237c2da895104eb15049aa4003814216bc1179353000623d413a890704de03340148019013616d42dc813f010e05247a08fe702ce386213ac5af11ea033404e802d0052006404d8483120216d42dc88f1027e23ac04384430292107c7a38e2102ce3fd2001c0a104d608bc9a9800302ea00a400c85b5027e187c3e24003814209ac2d7822f013a026c04c84ed04ea09bc00188150b6a16e404e809b09064d4c04b802d0032110c46585ef0bca188c51689fd02921132465c8cb26a6025c0148019027e17fc5168a1713fa029c09881491d6120562d7809d0132292c51c8e2f0bca178c512853f26a913b61d8861f07d9))))) (q (q (q (ReplayFast.packedGroup 6 0x160408a81f503e6023c04a80911bba382c6fc85df12b107d603680711bfe0b3415f8e0f0e1238020f9c1c124da484c0f9411580da380c3ab80711bfe07b40fa81151bfa21f445b86630ca21d4c53441f3829208f208ac1f503e61dd2008c06d00e237fc0378df700c6235451d8a0908060b2c19d9243245a20dc0088115022e1174338866d1409100e03688791c1d1006921883708ba00442018401245a0cfc5024a098cde0b34921883708ba00442018401245a0cfc19c8a058ea61dd445b48798ec63812062c06d0c2214645028333018a38343d6c46f01b6033c29e870b25b61712062c6110666281428c80c500da01cc308846f1eea3a9a30ac46f066601b42e285751e7246e475740c58c2a146450280c508de01b47bb83231cc518561998519140a11bc0368f751d2103165028519018a185443c87ad02dd2456038806d254e39aa062c0db019e11bc50280c50e1614f450488cd8046005c3ecd14b027d0316036851908de0ccc9538ea10b8a0fdc0258575119a03149a78e86818b01bc0368e27038201c473881ed049a03c406287d8919b01b404780911bea38ec0e781a911991f6615f806324da484c0a18236818b01c40368e71057e01bc71381c100c6008c06284ff089e13ec75782391d561f543ec8771103e044c71d85df031e0e4c48a4a058a3211bc199806f140a284c95385c50aea3c047a784731e623ce40ae90089efb02448c24f31866617142ba92a71e72033c038907b21da3d940f183e9035a0f4c0c8911107b63cc27a7c3330b8a15d47a783330b8a15d42e180731eee41fc2c98f650eb60f9438187649eef0ccc7bac5c51ec315d479c4f4f9e7201cc037815d20193c06509846f140a1464780847306460ccc2e2857500e63ce485e4f01942611bc19985c50aea4a9c28c8f0114260c8c5024f019e7242ea71ac8450fa928c67a7853c942714641998a1300e201cc7bb8f9d0e223e1412a8e34942714642378027002e009423988491f2e3d842b98a3108823c045098f709e0301c47bd82511e013d9606781e8946301c47bd83330cc628c27b0c46f08e621247cb80711ef60ccc7908a319ee2094471a484981b6033c29e87110e0e01c47a78f751f323e0c076825510923d847ca484980e23dd433782cd09fe01bc7a380db019e14f4261870b01b2018c0118025012a0ffc42486af0d663dfc142828d24061d6c51881c50bee06247ac4f6189aa3ce27aaceb503823ac2502c51908de036c0678073140a3e3c7c5853d08e63e247a7c4dd1e712816502851908de0ccc03985c50aee22c47a74a0588de0ccc0378a0508e617142bb8f539fea05748364f4fa2463cee239911e9e43009c00b92729e030ccc71ac76712791466237833300e601b471a85191d1a28bc78092a71f153c0671a806d00e61464746806f1de705647fb46138c26408c0cb8f008c2706640c98ef28a331464237851d8666170a28cc61308ee38d428c851d08de0ccc039806f0afa3c8479d92a7200a3d060ae90789e77033c039807100de009c00b81e303d2068c0d783e50f6a1d6c36d8441200a43a489388b5209d3c8630984771c6a11bc19980cf00e601bc79d8f2503c63d040ac90050b8a15a47904f419c6a184c0378f3b1e4a033c0f1846f066627a42c585c51e433c842fa8f3d8cbe1d6a79dc16302ba4462792c07300de3f040ac8f689e43033c013801703c617d42bd8f1d8eb61b6c2204a6d8a9217cc5364f1989621b1a78ac07100e601b473682cd05963aa43b18e968c2701cc71a806d00e239b40378e230a3214742378333019e170c2be86131c96078c0f483e51d2e072419d82cb116a38dc0d281a31be23824047810f24593c3637180b709e13c261f281e89ddf15a42dd4e3588e211d428c851b0a3a11bc19980db00da008c7778f051e12183c2be85491e1a38d40c48f0f8bea04ec2bd4f0d80da01bc71080711cd6018c04881c5116a3a543b18ea3059a4ad2784c3330a96179c2e1857d1e12178c3ad8f0b81b6009c2db4f098b8e01b40388e6b0bbe3a7c1ff84a7108e20dc97191b91d453c1623785c49dfb0ffc2534eef88de0ccc77285c49ddb008c8a581889dd7179c3ad4ee588de3a6a76dc7670ed6273a6f0cde11bf637740ca8df89bc337846f181971c5537860cc81931bc13a6e2b98e398eb6268e01380170db6197c22045b78db61b4425d4333819e01b419985b70eae268c71c8e9b03d23b6c23a84711d1615dc49b4edb8eae2812756c5730eb53a6e237807300da009c00b8ead1d1a3a6c5174ead88de01b4013801708ea11c474d8e8a9cef28bc7464e398b6e38e4533897106fe243a71cc5b706ea0de448b49a38b6e1aac4d14a7586f208d47ed4a61802600144504a5f8c5a1932529c2ff07e5291623b9004945f11d423b911a9427284c3ad45b78eae26842db4a1780de01b4745815b1c4127a603989e908ea11dc7c949e980e601b44bbce0908e2381a49bc06f00da29122dbc757066601cc03789e9126e16dc23a847712ee059c0b08f490aee40124bbc07300de3fdc88d81590aee3e2a2dbc93713d216dc2d5875712e6276c0a48a75142e04ec4bb4a1793c2033c03781e311d2073c7dd497780de285c51f493793d21d5c067807100de01b449b8e691c2e056c0af8dff1c7e04ec0f1493793d216dc2d5897712e624dc4ed497793d2) (ReplayFast.packedGroup 6 0x5647ef803b019e085c0c887b2842f0a5450c878f0f9a085a0bdc06f00e601c47ef82bf08de151c80680cf00c6005c48a81a502f63ec43dd92250122071c3ff879b09ea0bc4805828d09b602f248ac0cf002e078c05d862522d505ee037807300e23f7c15f80db01b2018c0128191034a3ec404881c7254a05ec0bc8fe90b8e0e4c4ac828320160a3415384f5240a0f4c48a49e980de01cc0388fdf14263f4c0f682bf019e009c00b83e513d207841978191046e1f543c68a191dba245432f8a1f89ca110250cc2950151284e013801714133c8433189ff8ae63c724f4c0d913cb0f9453983d0933b23ec3cb8011133a0564039806f148a40324cec70b133927768a5853c933b11bc06d80cf0eb6455450f853c92fb0fa47b28625269d245630d8f6491f7004447d812d1e4a1e5a47dc01102c61e5a28cc6110a31235e2b9843e91ab146447d451d8a3a26fa458c0db019e11bc385924f0a7921e626f8f388287050c0398a6504a242a23d6c5f11e711e5e036807300de388c0088e8d0f2e21e43d640e583320394055487980e601b40378e23021e187c7b283d300da01cc0378e2307ca3a5c0e480711cda0fa474182bf0676052c3d588210779212606787b2818b009c00b85ed01891e5e03680730f2e00440378e2302ae187c72547ad82ae392a3cbc06d00e64a2474647738e5215ea339c5c50b8617cc2a4857a8ce301cc036866d9c92393c2388e4a8cd7023c15f80e70f3d185615f86148caf01bc0368e210ca311c47134615858a39d2056c2950159164e220865f1d5a10fa2c1c15d1d691606271916a8aff09bc89b45478c5222c2200c1f1233505b6162924482870b9412a8a64818b17bc21f4015849a2622008c0c5022a0044062816d002a11bc30f8617028611c42a3807100da009c00b84011cd5151e3ad84f700de01b42a38e211c9207042bf8e79058a1c0c785870d1d463a7c1758e808aff036401286dd0da20a122a3c5771ae5050e06286170eb61b6c06285ff028511e675584c91be90fee0c1897c828705b40368011018a3a440a185771d42187c72780db004e12e4755813b01b2033c03680170f2e02ec71d8df5032a1324476414380da1d5c30b846f0b821d6c18f85930b1635cc3978ea10cae1b6c4f289f3083a287200ac16d00e601b47538011004e008c2bf8015028615ac19fc58b0ab500560b6806d00e63a343ab80c50c3e392c008846f0afa17042bb80151d390ce63a489dc802b01b40398f1501e601bc71181c100e239b474680d9019e018c09d83230f2e397c71b804b03da024408983390e6a1d4c45f88b7111a21942c185470ee600549219213029213e411e930b0ce50ce64848149039a26441c489ce828705b403680731d1a1d5c0628617002211bc0a18a3b0b4e164c513875b063e35cc3978e9d0cae107c53441438afe05b403680731d1a031430f8e4b01e600440388e6d00de388c0318581067e0ce419d87531d2e22e445f883f08f2180c46a8f150ec61d8475484f90c2a22ac1fd83231cbe012c0f681428c2b01cc038862b0cd61a5c51a458180da01cc30f8e4b01e601bc71181c10b023a5c036807300de388c01186031e2a1d8c3b088d512fe3aa44ee84f9031e48b40898e368b0301b4039861f1c9603cc0388e6d00de388c06c8023004a0ec4301897f12a21d244ee899d031e38dc45a839509ea39ec75286c3051515fe2ff80c482db03140b6847308ee0454039806f201a187c0ae907e82db00440b680c4880741e423a907a880315dc201416d88de009c011801702da15dc221843f027e07d636f914a82db01cc037816d08ea401430f8f4082db1874804861f02ba41ea062c0c5080203141998a5d0afe2954399875311821dec0fa801108de01c403692a70b8a15d40b6816f0b0211c430a8f391ce11856238866f0c2916060e0833314ba29543998753117e20fc22788d708de01b4031891508fa19bc0798ea30e123a0415f879b103e0afc0e087631d2a0cec1ec83bc8aff0ccc008846f254e031400881f5080201b42bf8e8b08e23a4434c8a51083e3d8450c457f818a0044200833308de17142ba857f00da1a64528892f064639741098f5d12b515fe1998011018a11bc2e285750d3215fa201c443087e1b7c46641f583ea0ccc78241f5880607d228ec76914b907d6008857503ea0314039806d1d3a14742bfca51083a02244ff451d8aea1ed20fac011066611bc953401183ea0044039806d1c12100e062840083eb0044039806d1c1201bc7a4861f02ba3da208ac6191e7100460088473018a11bc08a884908de11cc23a81f51f2d100603f892e83eb009c00b802503ea3dc47908663045615cc8ae844083eb01c47bd8251125d0456008847500de187430f8a251ed90046008811503e716bc1994115802203142be806d08de162c2c981150b4e185c30e8e0d13d235cc3ad411580da01c46ff806f1bee380c237806311ae29743d68e0d13d213dc0f981f51412383c08a86690e12380403680711bfe24bc356824d0cc637f208ac8d7022a29520fac0cf00da03cc07a8dfb25a238020f9c06f00da37dc06781c9038238147848dfa822b01b40fa80711bfe01bc6fb80631412100470783070cf10046237851d00da01c46ff806f1bee380c06d80630c3e37ec0e0861d1c1a27a427b847101e61d5c00884510afe)) (q (ReplayFast.packedGroup 6 0x33ea80cc4211d4d404e1218696a017108420f8d1a9d2b18f474a500380be110a7ffc5431fe13fde2108fa09fe310847d8cfb110be157a7f6c0d301ba0c127f5c0f901713fa61348f6a9fcf005475c4fe38a821dd27bfcf7f11093f7e21088ca9fbb10843264fd78e761dd24ebc01113ad3f4e3a6836a9fa317843974fc59de6193a7dcc09f03413ec644188ca9f5f015c0604fab82020c12492c41312493e8e34f86ab1a953e76053829a9f3314fc2b04f938cce1a9c21f4f8b80ae02ea7c4cf751f0b1d9c3b48aac9f0703f405d4f7f90c215927bdc4150c913dde78a8e3b8ece38ea7bacae70ed62aca7b8ccd70ed635c27b6c5e50eb53a8e2808ea28f8b146c3e24f65884246a27a7c5430a8236827a5c7470e5d3b9606880d31dc93d063a586969e63130428084f09e4b47541cf4f21969a1dac5994f1d9c2e393a78acd0d0ed63752786c8971ed514c629880de9e17154c01a4f05882a1302780c5d30e253bce43088849ddb1d1434b4ee5851600cc2604ee186d23b7609081889d5f49342b0493f927e1302755d16f0e5d3aa62aa872e9d4f150c7a591d10abd3a9607a87949d4714343894e9b8c623cca74bc89d112a1aea74ac1fd0ccd39ee20f91a8844f10e411386669cf31c741cf4e4f9b261da466e4e3b8ed233fa71cc819073d38de35d90250c9d385e3b5876719c9385610182d905150bae15e82ea91ff17c447f417380be05ca705c1c7243538160e3926292df0fe44b747c5883a1f12500c0f505e90efe16383be918f03bc46348c581da2312088c6d70221206e082881a815b010c05649a7934e28024fcc25713f119ae034866a88b713fc22d4dfd81d24c4a6fcc2d525a509c61638270918703c446148bd89f622f2459c2c9116527a610289e88caf017c32b44a789ea129a072c04101c937de2fb8f0c9bc704049a448a381c6228a6efc30d074d25963698964810719f40414d738d8246d2549c2d9228d2a4625e84bb0a96101c2bd4a8f8c621aea532c66f1299291606880d3050a00cc25d4a318a260b7406f4a2d8a1e164473e4a2583f6090a50fc31306cd28663728a17878e2542509c2d3049128261098263210a1f7e43f87de93d30d2c123499d83f6091a4c2d2390d9125f618683a892b303f405f494d94c22612490c1ed049e08da48ac1f112412436210928a91f70eb414f91a491af108420f8b4491ab36742108d78916304a44a647c983da0b2c11b47a181ee1f22338ca8f152610845484657853e198c30ac1fd0455164e39784090a8f190c01a44a787f2131425345198d0225a226ec20323591366165833123290f6e07f899e84331b5432284af0d8d085e08281e103d20c140bdc5f11eb9045604e806f06c60d748f9872f082a00d2088c27f0565020e391872923e601f6169824480c70fdc27b84cb008a020c914878f028e20dc22b40478202267a01dc66f12190046037806d008e01f401d846f019e01c40138017022a00440318e171c26151c7b281e304320f4c1f481911c3645d450985731c2a1d6c1ed865f143e377a031c46f01b6033c013801700c614f42c9821880c711bc239847502f63ce4237847308ea05ec088806282f7033c03785f702f6078c7e2417b80de151c26e8fbe80c73ce4237847500de033c03882191fc63f147708a131eca078c9a78fd707a606441ed8ff0802300440b18062822345ac10c406383960454023803b002204b423780db019e01bc0368027002e05ec6ef819900c614f410c8e27087e23542b981bc80c70044023806f00da05ec6ef81990082023c0388e170396045401d812d01b2018c01284c301ca1e2c97d8827042e2354713870b0eb613742f484d51c423bb471283f71c2213ec2548111037e46140bc86af0e2218541c9828a842f17dc0de417b80da011c0378115007611bc45882191c4e05ec28c934f1c3645ac036806f00e2385c2378027002e11043318e15049a24ba08ac115008e00ec2378219134600ec0238217043301bc32b847308ea4022087c5f30af5011e0088159008e004403e8157021e1874023801100fa055c087861f0ce1043e3ab846f0b8604b423780db019e1d5c2e285490af617d42f981e30a7a19c2023c01102ae01f43ab846f008e187c74d85c4808f01f4023810f002104ce2a1855e821f1d5c237806d02b2393c4d191530b8a15cc79c40478022055c023401583da0052062c20d0ca9011e01d847508de0044087807d00da136406288d71bc61d5c0bd934f0b8a390c2ae916b00da01c471f80cf004e005c22080bd0176192c331828d032238f402381ed049a08643e787a10265235e0678027002e078c2c985f71c71085e237821689b301f4772809f08de009c00b843f11ae1364237917491af11bc6b98027002e10fc28a916d22e91f3630e85c70c1d1ece2ef81888f2f0cbc88440c588de031203ec011025a24dc036803b08de01bc3cb8e1d08e611d47fa807d14591e5e00881590f2e01b4008812d126e00ec2378a1708e2151c74840c5818a38e23cbc0110f2e04b4196407d81b6033c03e4797802e11bc0138a08842f03143ad417b804e005c27188d68287135c3ad407d8c5228c201dc01100e601bc3cb8ef308de2674008879711f625f401d8073025a01bc509814302b201f47f68fd313d23ffc10b8edd122a05ec0d281111f61085e037807300e2) (q (ReplayFast.packedGroup 6 0x158442c91cf22263fa27f7c1f520353fa68348d6a9f571d9c6c8cb3b08fa07d46cc81f508fa0c346c8909f078605c40c18ddf1b86464c0fe832b025a47a442c91cf224d36460fa847d203d2cee6c88b3b0c1a427c04c83c309c218248c9802509993abe18691a5075a0cac134812d1d5d3a563b58bb69c9f21b42e64e1781ea0b0c9014d9188fa16fa59dc47d061a2cec6c88f7720d247047278e170ed23a9c6df4e17a60233fa6dec87f10b64d5c94485609b232cec186847d1c2e1d9c3b5906919f234347538cd696770c3423e8183234a417c28dc391230111f623e909f078602648ef91db0666133637d91bb20f6037a23ec51b0b5611f426681f519f6146c3558d4320d235ac6c6841b087a37343048db9094643345f7921516fe0ba403f910f1f563a7a28dc47d099a07d467d892d0d56350c6d490691ad635cc62c8bef1b9a485497d92e716fe060c0a482e900fe36e486684a31fde3eac71244cd88fa07d43b590690a3618242d586ab19ea133466f451b88fa07d43b58d73182633ac39e8149125a157497d851b02e2491250fc421239111f659d85ab0c123fa4834847d03ea35cc50f8bf31b2235bc6de92091705287e18686ab087a4c9c8668a1f2626314250fca1f1d2a3a9c5b24e958946084c1748d5b1a46108448690b910fa46940b88e949ab7107403f90b9221e4bac74f4a1f9ab6287c68a531396ee4c4c69c837504260ba4945807f04cd2cee1868b3b1259472620f8d149fd30c34834847d19fe33447f486090b5633cc7538cdc9fd311f48348cff23924bec0c18fe8a39311f4674906919a233fc66e91b58a823fc2670c73d176315148e4447d88fa0c3459dc13b0eae0c9a420c73d236911f69978b3b20d21dac42086ab08f921063b5862f0d5621042a18ce0908321046674929999e339c5d884210a8224a4486532fa0d21cfc0c18b3b0ed60c34927853f0d5611f4670c76b20563fc465d4b3b8ed641a46668ce31676336c25186ab0d3e338259dd0690ed6338c31785c70d562cea968c38b25a1287e2a1902a909f0c4c4278a1ea18b00bc862532797d22f3c7538bd8a627359c20e8d38a61721f49ab4fe999e63fa4668530199e63a9c66852fb8bea04ec85152e982e206da973d12d02a600bc18d87c6a393472489a52d182760c9a944c12d041a0caa943c05b25e921064208cc0a4e708341924eaf9d5e498a025c04b12dd498e31786b6a49f4c043e347df8fea221a133c7df04cd493611a8674a48b151493e904fa09e161291cc50b0c1d14c62868925098114962928530a43723f435a52198066156a90ac3cd23be0b746ef483d8ac63bcc46544cd99a633142668d048a37337c90a8cf488fb402c6648cd51682146c03f8fa1107a11f259dcb3b199a48546674b3ba43221040c185eb0c12428c09d85bc9083146c20e8bb11676194c03f8885108211f290cccbd198248562f3813b0306428a904c2130ca93fa6317830d0bea04ec19590a3041a05c43278e9510f93a9e251842102663a9c42f8171112e3fa41d64ce1997a1f1467051f5881211028ecc62d17f1474661e81491b0146b62a2905097632ec41098b3aa10f1f1c1d6802f210d4146828927ca213473c43e50878066156c9824e95a39e41e232ac42102663bcc32a41f5861a07d484f83c3030646b20fac6a5061a07d484387b51d2a17ac0d5910923970e4419351c19ee21da466851b58a8224c28d6d1931bbe07f419581ab0f69464e1e18ddf22ea0a1274ac6d90d4e3a528c2c553229945d606e82dd22db1384307516b8e8a1d928b4c5531e95457e2a9872ea28f04e4114832aa28b446c02c81baa26f15148d850798946173a6b9c3130796427482c91df20f235cc898c59f1e95427e1e1909ea25f17ac3da50a18a1612ea74ac3ad07520b6c74a482983fa42823b6c76d10521092426c7270ec913362a184a30836146c2af84cd109a217a893c5430b99446e0db81bb01f202f288cc4a31d4d444e2a1913e9d2b3a54142801d006610fa884d09d20b21d241e5831312a21be46b9860f0b3e1cba881c637232544062168666a1ff36fc2a18d92a17b42f41d350f7813200ac3e350e782a20d92869d1df0a26183a866c50b09790eae1d483ab013642f2865c09901360eaa864c5491e9543160bf87c6a183417c0bf8151213942fe069860ea17b0c6418d8034a17702648fa50b58e6e1cd460750b383d206e284fc3ab0752026c393909ea1630f0c1f650a3836e06ec07c81e89e633cc427750a185a20a1284fc3c323820eac16e8764a13b0c4c1e58749109e0dba84dd1d90c1d425e06e860ea1230e9c6b9872ea11b101c25d50878bea1ed283dc1d907dd41e63a18313074e0ea426e817f11f1417e18983cb0751416618983cb074d164e3a28592a0a321bc43491b0a09f21a44374ecf82923b3a825cb4320931dac5c250479b7e41163b58cf89137190c39748998d42170a427c4dd074d1f1e1d683a905b60a12268c89b11321f1c42784d0a0871dac57350418db23baa81ec74b0e5d134605384d1033e1064096857aa077179c2a5805f00b615ea81cc7df04c140de6c68bd926c62d92819c3130e861cba74ace95050940c62a28bd4899f1b74267502f8ed240b63b58d92a057107c467892992522212814c543204715046d3501f9b9e1dac68340b38bee02ca80dc7670ed2) (ReplayFast.packedGroup 6 0x4ef69db876507da4eee1f593b985ae4b4a9dbc3c901bd4ed60ef83eea7671da460b53b18d922a4c34b50b38132025c85944ef812e027427753af813202742f153ad829a0daa754c3151d514eae392872702554ea60b181571c354e9e3b48586a74b1cac39183688d271a4c39753a383ba1f5a944c43b25114e862a5939f8a9e063a9cec317031d4dde31e9376a2bf1d3c8af538f856e0ae417c828aa69b08a49a6537f837a06e409a937e9c071bd49c78712852f09bc14b4a4b947e39145258e02a73712f47f69350a7331b648c35397885e15342bd53958dde1b229bfc09900694dde36c93769f271b64333805d1f2542ce06690b2a6f302749bf4f938db24de47c95393819a0354182539185a20a1a9c7c2d105ae1b229c6c2d105054e2e02991fa9bfb01146fe538983fa0a229c3c30d064d4e0e29e8712a6ff101c01a537b897e18ec9bcc4070ccd4dde00e80331f254dce5b282351b1d4dc617f82b8a6db0b6c145535f8d6609ca9aec41309714d560a8836aa30b234c7549184a22b0b7c12251118a1e119a3c2c30b0f09234e18588d2853709bc14d47858f0a0d92743ce87222211cc88a5023a5ce408c6c553519d4612f29a6d14d264e4d129a4c74d062a1cba9a2c135064d414620293269cb3414472c89f921154cfe1b5933b824a1cba754c74f1d514ce636686f505054cce09a8034a6630e441925327861e0c4401a5289885e4a2218ac315264d43161a6872ea0a343148285327862e00d2989c5050a794c060088918a5f70b841225289827643da887c32d06560c2c1c850f78c460cac1878034a18b096c1268e68a18304ec19650878e9e155418b872ea0a3433c4fc8e7e887f017421f830b08114046808837506fe2c7a808cc1906f22d0a64dc5411935402e3a18ff4a013047408f872e9feb0c5c1b3452b8bee14aa702c1f11c0923fe0ed80df016223fa7f4c6f10d913f8e3af872e9d5f1da465f4d5b9102356a753d0091c4211d48024da5997e05246044d73982e05246774d5b8832232a456c62f1159355e008894699cf060c2f14ccf880a11a2382c62f0d69099e13381f50be20c3409d832b0e0a07740de80571fd208aa622c3c3074d1c16133830d02760c9c0fa85b5221d161e00889ee84cf099c0fa81dd0be2161c39387050eb524a62a08b6c8b0f07d4117858684cf0c34494826697c70f2c40549298ed207d48348fe3251224a45f18cf719aa305c2108737026621844608bea97c707d48348fe325122f8c2a18ea718161cdc6de8c3991722fae1be875297c741a466784211f62180c4344929a0d2336c6718ccd181a1cdc1be8929179722e43a94929894618bc43f886d112622b47b58cbd04d216b41d68cd902e2409a434c5430a82339a133c30d04cd1c161e183ef0e0a1d92133c2670c0607d242ec5410e7a0524828858502e2219c0db885b11b5201e3ef829c84cf07d487b82670b0f07741e183ef074e0b4414280250c0a46ea133c2670e7e41a442e92e70e8a201c2c38bfd1af6376c210855f10be220c9b18b8c8b0f1d143a4873f0e623a9c6b28c371af2161c0b887490e7e2f2a2c3d1a507523abc192832b07620dc4096856110b2052440188650b0d201e39f92e70e9243140a987451b0a2f846cf8ce51ac2310c6ce84a306ea201c0b8913f10de22049b18b6a8b0f24a42c348078e8a1cfc6ce87491886367c398928907521f1c1d683b10ebe00cc13484bf1ed622540a4880710d2161c80889298cde0d0242ec73f10b9099e834826710ba4b9c9448929210e05c45f190c117d52f8e2108be297d735945e5d051186d24a642e92e7251236148609087188605c4828485da51237246c58bed1b4e35a431785410842157c42f88830ca6084c5be426784ce1aac21e9289219a24a442e85430a8a40c45f58d8290bb1aac944908702e235cc89690cd179621748058be38abe2f5642c91cf0b9921763559289210e05c46b9912d17aa3a9c2e6886f110235cc42e8d1116ae107c48e485d8b9a21bc42e8133083e414460d4bcb8d5610f46b9931317961aac21e8d7317d641446168c1d17c62c425f5cd571a3e2d845f1c4a304260ba46ad49299252150c2a28cd892531aac21e9289210e05c46b9912d219a24a45f18c1720a233ba5f1cea7260124a63558ccd2626303466c93271979099e94489290d5610f494490871ae644b45f58c390a8236946228be31a5a358c5b6837504260ba403f826712192fae3558c391afa157c42f88831f622fac48e8b7a9afb108497d4c399afa30e46ac8d21083a0dd40a487571fe924a64948cf6a65f0f3437d876497ab40c421e8d73251243345e58ea720562ee25e5cb9317aa2eec5e59327883a128c0a49006a627360c8288c40a60340ac65d52fb883e344a494c92919b540c62a19030a5cf150c2a28d84935f00444d752898bfe07d2922c8fd227d47268dd83f28b9f1ad447e85ce83eb0c340fa51c18e961cbc2a3c6410a8d464e1be8b16a22715242bd85a91fdf017c220847d806608aa0fac47d03ea04ec19591a503060c9c7f7910f9fc60e4285cc05f0af542760a48fba9fdf464c7f4c3c303fa0e9a7f1d09d0b2a43027d5c49d0b9536467f1887c8aa7154c320903c967710847bf890c83eb07d459d8d911f5636340fa8dcd061a3fbc84f83c302e2060c6ef8db92326150c0fe832b025a)))) (q (q (ReplayFast.packedGroup 6 0x49447cb4f9fa86a3e7c2648ec8a86b132c2628ec6a8671a5c35648d591aa375aa18c01f08cd50be3b38b7ea78f017c222536b87f2131493a86b310a621142545275898a4f1a90dccc50ed2353a81ed2750a413c7e9909315056d37ee164922a8c4f189c9554a7d81fa137c98947f38a861fcc2e54a4b949607540e78a7c94972cf40e68a84947f049c0c349cda6c62cca0b2ca3f149605946fd815b1c252706080808a8bab135c2ea8954928b152481e48e791ce2512277c6df09dd26f62a189b7826215824cac7691381239e47389cd137a26dc4ca8ee984de027404b809b0132029c78f8ee9094605d44d444ef8be610d427751f7812e026c8fb506b87120f1c1b440219c5e008404b802d00520064015813f0bd64dfa7f9c4a32436172a7adc6e32295259e04e809b12cd3bde04b809b26d537ae835815d1fe5112e27d844a9bd3065c77b46138c263d6a6f2cde9285e37941478deaa85f0a441498e569ce7035400183d09ccb39943598e72a85b15dc2215365906e116273ac83b27e9395604d809926c937a66f48e55052a39d23b9c5f3086a1dcc073489b8e8a226a85ec0310aae061c74c43ab875609f485e43ab806a06141d5542b81360274241411184fe0444a14c2b701f602ea10fc63d043e039aa13d181270e016c92654258ece30423efc76b18bd0a7614e87df0ca5508e1e780dea843177c307488f8efa223aa0fc4cf03e950768e3864c9c6303a414384c71c61506e0fe92b8a8331dac6e9541798be50563b58c188b9f128c2e7524d84fe0a0411551db8e764932858c38f0786476c85891dea7770e942919090a1634eec85843598d2e503c1ac872ea8270b7c8ff8243040a0c92a08c59122f1503e16f89428827104c2ed84c0a81b0f0c1f5540ba60a0a127cdc01d1f35502602a80c0a80f0c3c1924ea99d5200d29dcc51327715016289850b0fd9500e2a8935ca80308d41848342a7ff11142d98440a7fb0194033806b1c454fee0e281bf1c2547963ac82b4a38b46a42a091c49fa315148f24ee79fa20eb2295c63f0a551bbe2fa857a89cf14cc27341998dde1fb20c9c19903263b9a9fcc2df0485299627f8a64a7ef038c04053f5838603cc3cf502185ba0a2a4c1c73b046a260a77fc50308d50f160aa83c512a13bc6778819703263bfa778cef1033240827adcf5b1d893d467a88eb89eb73da40ca8f5a9ea33d440ca8f5ea7e71acc4f640a5814a037a9f8c249048a0d548f953efa60a0a0a4aac50b12a94fb610192dca52f4c148d742efa52e0bba9f5c67d0e5d4fa639b8735183d4236280908ca7531b7436d8bc9014e347252dc01b27c90e6e184839a82cb059452d4f439e864ea47004a5b839628fc52d8a4a9e6b13e427f8f34a7cf35940a48c36a7cb00c422053e389f20a5470b53e182ae057c75f53df81260af4147920485eb0af417a53dd9f9a0cc47e353db84060b6412153d982420542206c509081a11b29ebd2f527ab0c2c1c4805b064d4f4e006801323354f4620390a09db71b4c76d53cf80ce01a41a353cd8dba0aca9e5c4b11d314f261708248a78f13d429044158e52178c20a90a0a787142c25c52d186164b42751cea30de71bcc36353c18de61b2223dc45108f54e561c491ec9f1b0e249ad4c4d8c5e220c44b8c4d0c9d1ef61848f8d07661ef4407839aa573017c9bc51d5a3aa173293ec0f50a411e660328798a3df47cc1234fb78d124bba7c8c09b05b2037a143c4fb07fe115a105c2870506082c3634f4382c605747a14edb8c721b2262ac0ed010130d639381831f2129760ba927c94b33d740fa4a55846a24f2528c6a714d127863b3892e937f39a43378e8c8cef41dc33b495b839a3eda497c92f12b629744df80110d5627824dfcc3512b6299c52e495b937e1d444ad851c93070c241d9834292b73154372895b05fe1b744c18a55002227843538a510e661bc452c8bcb19cf21fc4499085189b31349314c5592b600444f08497099d313610682690565256e4c18a55002227843538a510e66256c9b18883153f22fc3a94983953e0dc41bd89830e9a1a6a61ac3791305305e1c489a0937f0dc41c0837b137e26844c14c058baa1b1a481c6d712052a7e00886a113c128061618a00877f071c1df452b8da24e5205bc0b70a5529262f58ce68a3b3b6c28e42278dc6089a073c6df149102b607380ac931f04640a847e980664ae2031c06700c513ae18c83a68423025410844e983861fa217ec4eb0eb213a217bc2fd05ee037a4c6c61f186a31ac3028a9f131e26343b48c17078646f254fc61f0bfe315461a8c6b180a47bc62085ed0b4e313430293c110de15142e6817102ea2a7c09d81b6a7831cd44c7898d11761da49e18c16a3df17fc62a91ef0c0631328f7cc3518d64ecc2e385410c3e47bc2b0812d02622a7c2f881bd036e063c017801b06220cac3f387b5045547be3028c3518d61cd4602861f131e263442c8861239e17340b88175153e46f430f85f1037223043028c3518d6263c4c693b701f64f041f94c358c0631342ff8c550a8a18742dc85b51852310461a886723de1a7c63353c5839a4782996c311064d30d642d886d278a17fc62a81330b96106420d841f093a30d49968c62a78b17bc2af841b18694f0e8e493c186e21d4a933c10724cd4efe0ef93b6946f1be451b51e18a8604c42b091e123e1) (q (ReplayFast.packedGroup 6 0x584a2f8ddca8c300bc12152dd862e04841af83a88d270b2c15d802f25b91a36346869285973ae41658ec1059a5152a1ac5131d950816a308205040e50d2a30c03326b151063598ebaa7eb121c98c53659d721a0c990535f89f20b3c921434d9d82070c75a81051d82072475881c71d6604840e18eb5247e0fa41a6815103d20e9c2fd818e98ab095462a41159d863b141fb84f700d6027423780f30a161c24765935f1d6a0454036810128a24afc96582d51d723aec760866f03864d941634115813a142c3848ecb26be3ad47628ec308de377427586690cde3ae498a82d3257e020c030932114260914017803328b6519c08a8eb089d70fdc27b806b08b205a40ae883b1d7e3ac42ca84eb02aa4f6475c83511d660b34760809127e94d7e76284f708de03cc1ed81051bba4afc30f8eb90cde0b344a6825703d20fa475f44138936104a70bc2c926bd104e1ed8eb500a63b1c285809d08263af408092bf0e123ae43378eca882719a4209925f1d6e093475c808b23f60344a30441387b63ad4a20948d1cea0b9433483db1d6a014c76384f701e601ac036820d1c2e523c75d84131d9619bc9908eb88827034428587030d86104c3ae930505720a1270bc50b013a13dc079806b01be385c75c866f1d9645c416e8ec11d760f649ef4e179f220b8475d8ecb01260a3c70b548f81260a3c9014fe787b63ad407894411fce523692f8eb6a917484c48a54898e123b2a079c0ef01e651f2a43c03f1d853c9e2388f26a90b1c1c76540ed81da520e3888ebca9034c14145547f81e203b4a3eceb507b63772a3dc689048951e60ae8eb0a8ef3aec75b8ebd05620a3c57b54758bda15eaa39c4ff09f213f47628ec91d8e51c62429410a8df0efc75d546da7b6024c75d546b865e090aa34c3490b05519e2ed8985082551968b38ddca8c7144423654458e223b22275c08309ee0b4c077847509d6511401e8eb723fa0d4c8f644eb80d61e0492b883308b219a4990824504923aec017820506be0d8c3978ec1058e071c75985dd09d6063aa22c47501de13dc03582d31bf64f647598091288a19a434184591d9620dca31835f1d820b3c0e39242a8c7090c0178152a88b0b4c98a8249288a3ada1fcc4f507f212a2a30c01d0489517e1ed815f1d694ac63838ec8928319a416c8ebb05a63af41708ecb00ce0aec9584461872a05f207acecb09f203d433482bb01ba15f423089411d62019c0e492a31d720b6475d92b1a5624bfa951c1c900ce0cec51c9243245a4964007823c947300240058a38a31b03d415d82df05b63ae475d908d24823adc0b6918d05e9250623192a28f530aec16982d51d723b040f8833b047a1ea44a0545d85620a3c12d8af8a677048c99d545b820251666ee9457820a160aa2ac7631d9547760ae8ee5a5023ac2458ceb102c23afa2d0c073074622c4287921d28aa3b1c8bc85df1dca16840c786c523b951561d1850f243a038416d8067012a13d43cf884b145a1644761925108ca0fe425480330d5e0a2aa29c48d0d124564233545180da040406f544fa7c23ac2a26c4750c3a3b22a25c1c3058221ea163c093058e490aa24c4f709ea13e47628ec71d96511e340840ca88b09741288ebf06a63ae2a21c25f01063af2903c409240d4a761ea81c91d7e0d4c758405380a603cc03584f5012a011c75e8e75253a490ca20c1c1037e3ac4759812125194fb60a88eb0a53b20dc143857d253a07040df8eb127b23aca94ece7500d6025427a80f3250a211443d883709ea025424d925f1d6e3f9c76293ed0c2225d40458ec301a611c425382870b8e4a727f3d12b0cd21a247f353ed89ea21444ba8ec324a211c428f4e7585760af415f82c31d763ae49f68eca80a711c476180531ce950fe75e825b01ea0b0c99082f1051e3aeaa1ec0ff0692377444f825b007a37ea8b2c1531d6137ee0778080913f11d42388ddd22ca3b0a400c2dd0a1a1b0c25d84bd006617647ae828485eb0a3c12682f082e7423475c81fb01ea208c400889f106e21dc27f806b001a19a499092f11d760b7c97f8ec103923ac40b9824706a63afa0b9c25f07aa0bd2006c475114a4ab400681731d8d1fbe35981ef0fde208c6fd490185922402200c0930801490612682551d6e377491dd08d24763b22846cde31e6b497c6ee4e7588de47ea6f1c0f5059a09544e0c47514c9241e269908c9087134c7614795857e01a48cd926d240607ac0f88877051a3aec3739107235e1abc1d087c689331b9c26186af0975114e0e385df1d650236000800b011905ce27b8453113e210c41b885108b249f41fa801307ee130c0b98ec288a70b0c27b86ea82e70b0c27b89552142177c3578eb302e6071c0e28eb71d823ac42298eb90cde0934483445386be48fa006c00d058603d427b806b0f3e1e5441186e909860ffc76383f50d5e42821b6c9c108de0db4761848d09323b1479a866f07ee49041b68ec30202024c16680690cde22cc27f83f7065e114c75a83791d7e378c760808b08de126422c8e751d9119fe33783f709fe117233cc67f0cf112062408518902b1b6c40a52f381be28dc979484f8e920f2c3b286f1109d50ee19291ed2873016c09f5437a036407a74ace9517e950d62cb858d0e5d3b5ea1a8293051e3b5aa1aced105223f2a666ccdb199a3f4466c4f539ea605a40b08fbe9f2f) (ReplayFast.packedGroup 6 0x374018802f249220ac1388277051a1abc11584c10c96198c7638ec307fe128c239803f08490d8e12a9464842f021c0df8ecb05c23ae403481211d660b8c76082dd1d760e540f882d71d7a51fc0d080dd01220b2c08680310faa49649249221248609dc0be84fb0d5e085a1afc1bf1d9604940918678837f068404381211d6602440928123059606fc75e82d306be0d8c1b691831d890db675c806909fe4a14079944486c70d7c3ea8087037e3af41698eb900d2048475982d11d7607c40d0809105960f5c94283631d8a00ec1b6807b1bb90d8e04381bf1d7a0b4c75c806903420484759809105960d7c1eb928501e63b2406e80311f4d0d7e0908eb3010e06fc75e82d51d820b4475d839505a63ae40f881a101ba0b2c08680312492488413b817d0d5e1acc10bc5c709823b1a0dfc08701ba04940918031005e06fc75c82171d8a1a54236814d048d085e0908eb3010e06fc75c82df1d820b6475d8395034251fc04882cb042e377403284ff0f36207c1af8ebf07aa0eea1afc123024a00bc1a98693048d085e04380d1268d06fe04380d1003606fc12a92411bba229c7624015a8fe19bc00a923b1d6d06fe01881bf09f213fc76482171d8906fe034947f0342021c0908eb30122049409182cb006249b43ff9213037e3b041af8ddd07b6230c75a435f8342048475980910596021c06e803106be3b14337836286bf168c23684650cd211bc96341bf81ba0b6c75d81f100760efa0d0c08701ba03440908eb3024a048c0188023005206fc0e38eb51d8245c41ed8df905be3b2c6ee8ebd1d720d7c7628de31d9216541e29252810f04940918031010e06841dfcec506bf168c1ee42178b464fd20d0c35f1d9606840148023010e037c07082171d72048475982cb0cde13fc2838eb5037e0efa283c0e107b60d24230c89f14ca37721eed18308d90efe0488363a32a0cbc91f41a1810e0494091803103423b1424488c8834300a4011808701be03840d08ec1042e3ae403481211d660244165810d00620d7c765866f248213fc75e94511bf204246ee8eb51d92095c0df8ebf0f3649b44639343244a21dc763839302fa171c37686af09810d7e0d083318ec63b02043c1a11d82085c75c8121024603b419880870a1e3b14a1a8ebb24823af41b68ddd04ae3afc1d69342810f021c2878ec4810f141476482171d7203b41988ebb286a07c400d803b0cde1f7441d808707fe0cde2858ec681db03cc764833701da377219bc0f31d920f6c75a80f124b63af2198c4f303423b0410b8eb902423acc1658331037e3ad4289850f0a0a0f6c7658ec51d923774337889f129a095c28b8ebe866313cc10b8eb900d2048475980910596006c3cd926d2486489443b88370a263b2c19885090a023b14764866f010e0fdc7618337067b1abc3734337821a00c4017828b050a0e4c0be85c7097e1b8c0a1408789e6034c22c88a5010d0cc60908eb301220b2c27982171d7201a42898ecb248620dc069801b1d8e143c2828ec51d9219bc1ff92ad08b2021e6ee846f010d068619885130662049409186790052008c06f8507244a0cc41b181211d66071c1d882171d72048c0868031005e1a2c0d08ec70fd60d7c8bb8ebb0b8e11820d0c03106620d8c0908eb30596071c10b8eb900d2048c09280290046037c3458507103e48941d8810d005e1a3c1af8ebb0eba0e5470583bf0e5e05f41dd833d066e18ac2e4889d0f820f740d0468f80d21abc3ae872f0d821a3a3f5c0690d5e1b0c347ce051d751a2e2928ec509ee3b2434584fb1d8d1a2e29a86f1214114962d194628a0f0cc41b181211d66071c10b8eb900d20244092812305961e6c28384f709ea3b1476385a30d161032283c33102423acc0e380910596085c75c806906c61e6c014802309e6037c3fe8ec906924b940818eb51d7a49dc6ee44d98eba1cba1b1c0230052038407980df0a0e3b22198c02300520cc41abc0e101e6037c2828ec886633b2c0908eb3038e085c75c806901220b2c1b183d7248620dc198857d0b323b14337867f08b61174761846f0026466c9c5807f1bb90cc610b8eb900d2048475980910596071c1eb9243106e49b4909803126b23b1433783571d7e0cc426c823d1242490412b80131d6e3af46ee845908de456a1abc155042e3ae4337806902423acc04882cb038e49b490983b1024a048c00d802f065e0d5c48a823d232a1cbc75d81ed2482260475b8ebd0c72493496243d78246048427f84fd1d8a3b1c8cf840c86c70d8c3a5874d02a90d8e76581211d66071c1d882171d7201a4048812502460b2c0868031005e1cbc31f835f1d7607c41ca836304ee1acc76383d70f3648940be85c722ed0f5e09181210062008c01484f309f213fc25d8ec91d8a14948cf931886c70244165810d0fd64924912928502fa13fc27e85c71d8a4644763435f87520a2a10bc1211d660244092812305965184197836306be0d4c3978ec11d7e071c3478ec500d6517c346863f1d964b7470a84ff1d760e54a21926d10424c741e983d507ae3af410b8eb4a887385475d801b004600a407080f301be459c76485011bba3b1ca2186b3165d1a3ea308123024a0d8c397802f0d1e091234ac68f0d2a1cba349c1550e964faa165c2cb0d263b2aa2fc02f04890b2e16582bb005e090c1678ec105960d7c1a78eb11d7e))) (q (ReplayFast.packedGroup 6 0x15f400980f328fe03b47648ebd01ba187408482d705a2183c7658ebb0cde245471a835680270db476280691d6215f40df8eb9002a3acc0118029002607040e48eb51d820f6c30f87631bba3b2c0c0881d1d92378c75e92d307ce25720c0c61f01a2037430783c90302079a009c1bf1d720db476280131d8208c416a82db05c63af475d8ecb012607c43379241131108c61188087067a3b2a118c0691d6206fc75c80131d820db4762806705961e7c41182310ec608f63758eca846319bca2a401386da3b140348eb1037e3ae403382cb067609c41b18ecb010e490c942925724b2004c228845504621f2413b8f351d6d08c60df8eb900d23ac4033810d003608c43b880770341004e0348eb10596019c9219259106e06fc75c836d1d8a465411e801303da116475b807f1e690d8e13881bf1d720054759836d1d8a01a475880670596008c337833d2486465441b9259248208f475e801303da4bdc22c8eb71d9211d49758ddc867b0db476281bf1d7219bc37280151d6600c40498095073a3aec763850b0bbe13043628eec84e306fc75c80151d660db4762803101ba09c404980951d763b1c16e85df09823b2c362866f1dda0e72138c2711d7a03440df8eb900d23ac403382cb0036490c92c833d1d960b7475d8363259d0cf61b68ec5059619bc920823a84e306fc75c836d1d8a01a4758806705960b5c1688ecb1d7619bc049920d122906fe0df80691d6209c41698ebd28fe0b7c76081c9128106fe13882d91d76024c16582d31d7a51fc0348eb100ce0b7c76081c924da2084086802f067a3ad41ec81bf039205241de4357802a3acc1b68ec50b8e177c45e8ec6867b09c416c8ebb01260b2c1698ebd28fe01a4758806705be3b040e4879f10960b8476580dd002a3acc1b68ec5067a15f430f82390c1e3b1c2e388bc867b09c41698ebd28fe01a475882df1d82072416c8ebb01260b2c086802f037d09c600a8eb3025200c400d8023005200bc12182450cfa4d2211cc50b2841021e00a8eb3006200bc04980951d76021c76341a1a33237720bcc66f248201f2043c50d0d860a2c0c284c080fb3cdc9e9845c802b01f400a8ecb00d23ac4011802905ae09c400a943480fb01a4758807d1d72021c19d8178810f3af404381799d820054a2a4087810e51fc00a8ecb00fa3ae40348eb1038a02441b68ec500ce0b2c01781a1250a49b445a83d702f22114410857d1d760e4c289828b0d5e1b0c76383ff0956171c307861f077a0f6475a41a186da3b140348eb1004600a427984f701be05f67648103022b0d2411c4087a8fe0054765807d1d7201a475881c506da3b14165810d0062037417182dd1d823aec19d8395010e0f5c0be84fb0b8e3b1c38084c0802b01f475c80691d620714048836d1d8a0b2c33784ff03420cf475e947f002a04546ee833b077e3b0219ec1a101ba0db4762807d1d7219bc0348eb1038a043416882d51d763b043d48395067615f445981150faa03cc9108ec90f9a05f20d0c0ed00d23ac403e8eb906da3b1427f81c50596024403392b4822b0db476284ff00d23ac40e282cb0122019c3cf883b24da484c03e8eb90cde465411e9241002607b475e84591d6e11bc03f915b1bb903b6011802906ad01f601780ed022a51fc03e8ebc822b03b408a802f067a0b6416f82d31d763b0475e81a107ad0cf6076945e842f1874307411586da3b140348eb1004600a427984ff09ee3b2c76482e124ce037c081823881db00bc07682df04860d3c75f80691d6205849f0947c81db03b43348ec10cfa1a0c10b836d1d8a3b2c27f806902e24eac75881c50122019c165810d0062006c0118029005e49b43cf922d104220ec2be83c5067a3af4972926f008e3b2418b934906d2377489c8757255a1704763849102290cf60348eb10cd23b043418ecb0cfa085c033836d1d8a13fc0e282cb012249b443b83d71d7605e41c9833d1c2905e60348eb10122071408682cb00ce49b44109285244213a41dc81791d6a0f4c93043d780d23ac404881c5021a0b2c033926d10424a1491092a5072a4c740c884e907a61f6c75a43c585b251ba10bc36d1d8a3b2c27f80691d620714048806705960434018802f065e085c75e947f04864f6c942926d01ba3aec9108877072a05f42e3898509823b1c35986ec877f0b5416d8ebd1d7651fc12a8400877713e43408eca875f3b0490e8eba821301a47588023005243e40848ec1257e0cec75c436d8a1e00c4244859108c909de13b808086bf095462a8277800a08da138c0df28a2516211cc5831bb9085e169802f28d506fe91681a1865e091a043c7bb10424a3c3db925903e20cec138823705d24c72034c031037e3b2c1af80690a4a3b12034c087037e3b2c1708eb9042e0b7475d801b01a20b5c75e8363259e0cbc0348154824307a475a4069810e06fc76582e11d720b7475d81f10036034416b8ebd06c6048475982e31d820e5409183af03420494086802f28ee01a40be87bb251e09c4146822b0b4a465a034c01b010e03440df8ecb05c23ae416b8ebd06c60b7475d821703e20b2c11c91671bba01a4a3f81a102423acc04885c704ee1e0c94284fb09ee113c7638ec918aa453ca4342778b8e021c0df8ecb05ae0b8c091812105ba0ebc7598ec11d760e5400d80d11d7a0b8475c836328ee07c416591671bba) (q (ReplayFast.packedGroup 6 0x3b2475e801500e6081475d816d24b20424052850f01bd029675d809d1272029476341099d76024c07980471bba019416b82d51d963b041a6935e814b19ec34086cf1d961acc49d403b9d7a00540238ddd0026058417840158e2200ec7628205008e377476480f308ea13dc0908ec7255a20dc42a80151d76026c95f8eb90e1214847659251059a042432b82511d6d00567628205008e377476481211d8e4ab441c921306da005475c8915058e020e197923f1d6100561b682691d8a08140238ddd1d92048476392ad106a211401d807101060b4c0528015257e1b3c1e08ecb01320b2435988bd1d66231c0bb89a886db09a40908ec71d8a011c6ee8ec908ea00ec1b68eb901060b4c4788015257e1b3c35093f31d950db61348205008e37749568839242620d492481f1058a05b446382570e123afc765834d1c2e0b549484363865e0cec8b242c789ee011c6ee847501e6019413482c5129a095c75f83e31d820d3419d82c724b22452090c03b013a4afc75c8ec91d8a08140238ddd0e123b2c166810904a2095c75b8ebf02420bfc8dd83e3004a005c0378ec104563ac419d86990712262a090c7091d963b24386875b008e377423a82050baa3b0c30b84eb02410cde1688a1a80773b1410284f3269e1d6401d87090e223b2c76483631d723c7c3508699066e011c6ee847501e64ab441b885524ea148476184c30ae610f21b1c28d09e6011c6ee82cd0212094475b829f1d7607c41b14109808e377407989c08077081427980471bba1c247f68ecb0e223b24079847502121dbc530803b1d720db475b803d06ae1e0441992ad066d04260238ddd0e223b247f6801307263ae41b68eb704ba3afc1f48eb5021247721c9c0471bba0b3412b8ebf07d20f8c75a8ec10386231c19b436da62a47f434c93d686c72404359833686af11d46fd42f1a4ca3ac2102d4450e123b2c1028eb90cde3b1403982f1067b143c96542f5a3ba3ad2178c0f30e123b2c1028eb90cde3b143348489209a3b1c0238ddd1d760b8c761840522210b8e27e847726d5081633482d311e21c341028f1f1fd9081698a8f8d142506fe8f9824480a70a3c178404780a63b2c0238ec5091a146400f91fa808f014c76580471d7a39d492e8ec901e60f6c75a82711d62070403384f709364e2c92f8ec31d6e11c40df9243106e104c11841bf8126246c75d824d26c9014e0238ebd040a3b1492e8ec900a63ae492081be840b497476484f9008e3af473a80f307b63ad41388eb10382123417182051d720bd4049809501223aec7638eb322f241342be86692546168476042f5891a497476484f9008e3f9c75e4205891a1a24a29915913d20814208846b22be091a171c3db1d6a09c4a2742cb8026054213bc83703ae115a138c0132519014602891fa846313dc238932880a7126c1ed8eb500a63b1c27b8047011625d48fd82311d7a03440698ec3003a007c41c8837058611c4122887710aa49f43348498837f3b1416183db1d6a13dc07981bf1d7242343378eb712f21f7492c88230ff61b9c17888c305ea1abc1468ec11d76482c1d0832a837f126c0df87fb106e08c627b808b12ea47ec0688ec3003a11c41fb82450cd211620dfc3db1d6a280446183d307be3b0475f834f2209068676280d31d72144c7658de3133e37720c0c20528f5052e07982df05b20b847608ebb1d960724049935e8287004c0828eb523ba049e0b48ebf02130d4ca3c40ed84aa0afca3f80650cd202341dd887a810f18e4333407d82a24a042c7859b218901a62028480802b0b8434188f0802700c41b68ec5002a3acc0938129002613cc27f84fb1d963b1c2ef84c10d7e1362009c0691d62008c014810900fa3b2c28980df02fa004c0a58eb480270604084807d1d96021c0768013037e3ae41b68ec500d23ac403382cb004600a41ed93b9113e377475e9325028620e441d92130f1205141af414386da3b1444f807d1d96004c3818513002a3acc018828708ae3b1c1fb85df0972050c761418180fa3b2c0df8eb9004600a40a58eb507b64ee46ee82551d79052e0348eb1003605740d0407d80d23ac400d814b1d7a01f475a815d233a377203ec07d0212008c00a8eb302963af497b8ec9002601a475881bf1d7203b4165836d1d8a19bc9518ec100520f6c96983e7113e37742858fed08b6094476388391d6e21dc14f94410dcd01f60848023002a3acc0a58ebd25ee3b241b68ec5037e3ae433780ed002601a475882cb00fa070475a83db08c1052e1b68ec5037e3ae4337810901da004c0348eb10596008c014924100fa070475a83db103a37746f18ec88213004c0df8eb906da3b140348eb10596060408482311d9619bc9518ec105aa0b6c75e8ebb248246340b68ec90fba20ec971867f1d8e453c761410981ba004c0df8eb906da3b140348eb1021a030c079947f1d923af408482d705a2052c7658ebb0f5619bca454231802606fc75c80691d620b2c08682e305ba3b0475d81c906764b620c0c013037e3ae400a8eb300d23ac4165810d0bbe3b1c04a818104623b2c1718ec103924ada118c181002a3acc2ef8ec70b8e004c0df8eb906da3b140348eb1059619bc95192cd1d821acc16d8eba8303037400980691d62043406180f328fe3b2475e810905ae0b440a58ecb1d761e944228356802706fc75c836d1d8a) (ReplayFast.packedGroup 6 0xdc00a800d1d720afc0238ddd04aa51fc0099195065e05b2064cec103923ac440584948107001c090407d800e51c47624037a8e63b2c0038ec5145a164476180371d92121401dc681259100de0238ddd007e03240038ec5002a003475c825509ea11dc6fd8ec70f0203b420640078026001c064803a800f004c079832f1dca01f407980371d82011c6ee8015001a3ae412a82bf000e3b24041947f129a070419a8eb51d7e51347844127865e004c0a28ee48213004c2be814727d903ce0068eb9000e3b2404180471bba005412a82bf04761f744118707047901f6009803b8076075c03e40838cde521203ec08309f601f47634083800e3b2400a800d1d720afca3f8179290901f60038ec90a0a011c6ee807d08de11cca2688430a7901f60038ec9002a003475c82bf008e377412a947f14ca521201dc0071d92521401d8669008e377400a800d1d723ac40b080071d920afc12a947f14ca13fc00884011d76141490e880a80773ac400a800d1d720afc0238ddd04aa51fc01d8ecb0cde13fc0bc839d0292465201dd2b1000f112400a800d1d720afc0238ddd04aa51fc6f181a108ea13dc76580071d76026c16e80df00de3ac401d88d100a701949218799264a49640028149046d001e0068eb9008e377400a8de31d96001c198403b802607140e08eb31d6a1c0c3ad81a70bae0622003c00d1d7207c404984f7008e377423a8015057e0954a3f80650026001c921932524b215f41b18236800f13dc0238ddd08ea00540068eb9057e095400981c91d6200dc11b87dd24461e0462a800702a215f487a40378392020a006c01528fe011c6ee805305760b8416c8ecb1d76042476484f9006e3b1423a803b1d6e05cc00686690dd500360238ddd002a51fc02982bb05c23b2c16c8ebb05be3b040848ec9006e3b1423a803b1d6e0b940068093041e2674761803f00fa097c75f87570d5a1b64389407d808e377423a84f928fe03ca01bc00d02123b2402982d91d760b8476580dd002a51fc0238ddd1f6e1a24761904d05c63b1a006c05305c23b2c00a81091d920b6475d809305be3b0415d947f008e3774237803b1d6e01f400684891d89003623784f928fe011c6ee800d0cd2267401b80f386ae1e643c3929d0ffe280201bc0471bba00fc2488ec2801b003401b407d808e377400a947f00a60b6475d846f00763adc0fd80d500e2004c12f8ebf09123b1403e81270d0e03ca03ecec3008e377400a825f1d7e51fc02982e105b23aec16f846f00763adc0848ec907ee01f44ce83550ec901f60238ddd00ca004c334867d114a01f441b814b1d61042624b81088243121c762403b807a096c04087870ffe00ea084c05305b23aec1708ecb002a011c6ee81091d8a1a24954937d209a104476386cf0d6604844ce915f13d20d7445841219d760b940238ddd1d6e0ac412d81808213014c16c8ebb01260b7c76082e11d960aec00a947f008e377403284ff024204247638907080e134c8a786af1db61104229805f24da3adc94781ee8213014c16c8ebb05c23b2c090810909fe005410787ef1d6d083e331899d0d5a0816185838b064d049e03880471bba004c12d825f1d6e3afc0fd899d06aa03ca090c0471bba3b0c239810900a60b6475d801505ca04844ce945d1d6d04860238ddd1d8611cc01f805305c23b2c27f82d91d76024c16f8ec10576037400a81271d6a048412f8ebf0eae18a4339853c824351fc0238ddd0f324a7450b8b328213014c1708ecb09fe0b6475d809305be3b0415d80d500e20054a3f80471bba19a4343867d048208fc0908ec7040a3b0c01f83f708e6042445042058a56241a090cecb09fe3aec04982e5008e377424e86b307fe1b3c0848b1d16a611cc76181211d6e0ac40c0c28f16090486a3f80471bba0194009805f0cc6481c079822b061a3afc1468b2f07aa0edc90241098cd213fca3f80471bba0194009825b04be3adc75f80f31d8611cc22c883700fa490c0e48eb081e70c74903405380e20054a3f80471bba01940298ec924623b1c04a81091d8a03cc27d83ff04b6097c3838eb71d7e3b2c9789227144a0d4c1a58355058619a433e8ec11d621cbc0e49243106e116422e846f08e615f4761944d0eae3bba084c0531d9201c428180df005a1a24243937c81e7014c7648071093a14147c880df1d761c1c76586b30e0e1c2c365893a814b0b0c92a925280a700540238ddd014a3b1427b80530cd21a0c76582c3001a00dc12d8eb702e61baa01bd47f008e37741ab8037000e00fc01e88a51d863adc41c866303f61ffc950822a801b011c6ee878110660032029c0a51d8a005417280471bba4bc475b803d04b60d5c3c387ff287e50d4478403b857a014a00acebd002a00ec75c82d3014b1a240c0403ba9063b2475e801500e6048401d84f909ea3b2c76382d7013a037a01dcebd29123af410280a51d760b14a418ec901e6011c6ee80650076024c9219259122a0cbc090801500e6004c0848ec7013a037c16a81779d8205b619d8ee482133af410280a51d760b14a418ec901e6011c6ee8065021200ee09080a51d7607c40238ddd0076095c75f8ebd002a01cc10280c9069a0b541f180df0e120c1404e8ecb051a3b1c359890082433af4287801482131acc049820e814b3af400a8073067900ee75e801500e60cf401d8ebf2906)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14a049c6f10ec9024637a8e84811b4c9c1954083886e043a040d3d51f1901f6185832514c6088c0a6803480f30c2c7c68389272a0fac1b3805b263d014e1118a72808f027428580de806f00dc7a68ffb02ce389a01bc0371c1a05847c7403782b60564748401586264e72009c2ff07d5003e217843b0af243da006c6e10ccd002e20c80c4801304f481d8a72800f12c49a54005844604f4195400184e23ac40238ddd0b06000400381051cea3af2000c00100a600147628591289100161388eb1000e011c27b81148003001475c800104e23ac400380d1008e37740b0815d1d7e3ad41a7922713c900161388eb1000a3adc0f68009001a1e049118237066a3afc000800701c2011c6ee806502ba049c75a887b07ca002a006c0051d6e07b40238ddd007a002400082711d62001c07080d3010205840ae846f1d7e3ad41a4810501060d5c75e8ec31d8a003473e840525de15f42c686691192262491a8a38800b00241388eb1000e033c0238ddd0026057475a8349001e1e040418ec3000a1f7492c883b002a024c04a8ebb28363b1a00ac0471bba001c1388eb102ba3ad41a480831d8603840329243021228b4762847526460d5a002c009000e09c475880471bba057475a8349001e1e040418ec300be001400081611d7e0f9411b832f220900160238ddd01063b0c00380cf019a004c0f58005006a0d5c2028ec4801f00040238ddd04e23ac40b08ebf02ba3ad41f28009000e038403280132446002c43d8127038a08dc9678eb303d63aec96a9107034e0a943ad400b812602440058ebb1d661e5c11b400d800e09c475881c11d6a0d240238ddd08ee28b4761400984e23ac400380471bba095403e400184e23ac400380471bba01f400080471bba002412d8255002a3adc0fd8eb88013001c07080471bba01941388eb11d820724004924324b248bc43d87810002034c0068ec3006e3ae419d919506be0234029866900f2003c1ab89131d8a15f43d34037800209c47588ec10392011c6ee8065000e0384004887b0f02003476180d10026477475a8a25006e3ada004c0011d8209c4758800701a2033c0098093012a002c75d8ec700123adc0fe92b91d8600540068781244602345128eb8811b0cec11b4015800e03440238ddd04aa090c75c400d800e011c6ee801301060d2417a4009800209c47588ec1008e377412d80091d720cec4884009a8da00061388eb11d82001c0238ddd00023ae400680151d8651a400980931d76080c04a8ec7000e033c95c8eb701223acc004832f04e23ac40238515011a3af408580370f021e8c489857d0c3e08e201bc00701a600da046c2711d62516c003401584e23ac400380471bba005403ed4571d79005600680911d66025476380931d7609c47588007008e3774a3480151066080c00380d1264251ec03e4015808e377423b800701a61e04428808304be4c8475f867d0e9a0d2c397927d0bc2130c9ae400d84e23ac40e4800701c203440238ddd00ca21ec9218781106e014c00680151d7a3b0c041825b1d6e2584978807d9d8a19a4118405384e23ac40be8006802b09c475881c9008e3774032800701c221ec3c080d3019e03340098515001a3af408581611d7e0d2c1aa80151d6e00dea1e8fb71d8900560fd9206801b001c02381431bb9000619782711d623b040e4800701c2034c0238ddd02ba3ad41a481051d7a095400680151d8639f4762847500a60004005936118a9005601f808308ee1e643c0800b244608da006c271045a1d3c185836e800f001c762850f006e001c7628073001a3ae400a80471bba01f475881c903823b0475a921d1d76049c94f88c480fb0b2c00385911d8900de03e8ec9006e001c7628073002a003475c82bf008e377412a947f0026032475d808d1d8600fc23b80830f321e0404a800b24463b1c11b8509065e48740bb408d81923aec04d807d1d9200dc0038ec500e600540068eb9057e011c6ee825528fe019420280a5248602547638509243a037c76082dd01da19a407a808d08de45e2076c0071d8a0254763850925dd02960648ebb013601f476480071d8a01cc00a80a501da119c90e80df08ca3b0416e80f481db029401b80071d8a011c6ee8015001a3ae412a947f0a2214247658ec7012a03cc234866901da1e5476040f3802a003475c82bf28fe011c6ee8065006e001c76285091d8e02543cf882304aa14447659203051a03740648ebb0dd21abc2c685972815032603e8ec9006e001c7628015001a3ae415f80471bba0954a3f80650126100497f92430cd221dc92b80831d861014052904d12d23b1c9158eca814b011c6ee8015001a3ae412a807d1d92495c0418ec3000e11fc7624083807e11dc6fd407d8e0e001c762850300e6011c6ee8015001a3ae412a8083014a032490e8ebb00fa211c92c8127259d01f604180071d8a140c079866908ce0fd477f807d1d8e3b2c03980a50192487475d86b3006e12a4261910d0b4618847aa40f380fa3b1c76580071d8a140c0398083014a032490e8ebb0d66003475c8037002a0afc0238ddd04aa4482052c07d1d8e02540038ec50a0600dc0398015001a3ae415f80471bba0954a3f80a5080203b41d740a5802a003475c82bf28fe01f476380471bba01947658f2f0fee001c7628255010619a477f85991d6205740528eb481db) (ReplayFast.packedGroup 6 0x18ce3a4869a86cb1e1c1b2863301b246049ad832507a221323c3c017004a1e24353822b0dba08343c3875b0f2a26d405289e08f2b1e2435389c30f0e421444288610f2a26e42f689e08f2b1e2435389c30f0e1d9c7b2892f0b5a26ea1b2c79512e218cc037807106ca1d7c34d47958de2272c31886e50f1218cc00b8025122e08d48ed86a70e121c0c4d3888b1386339c11547898f0e26bc3c487950c661a6a3cac7490f0e26bc3c4c97106f6245a3c3c795135e273c48b837914ce25c2319c371135e1a844e3863313761ce43cb892f0f0e16cc4e789b90ea622e442d8789049623923cbc371135e1d9c3cac6ab139d18ce1b889af0d5616b44f089ce881b18cc206478986e226bc2d989b90be202943da89b51eca270a3c3c6ab135d0e9639783a527dd1e0e02f814e8f031b1c36682dd27dd1dc616d85088edf034c05e476d946e4edc270474d8796024a38acdcd04de32a2376c09901bd1bae3fa82968dd306d40fa818e8bb7176c373c50b26b91b8625190188d9f44e42bd4381a2be3aa21bbc38106ee33c41bd8b3886ef0ddc1b98b7487032c4c6278381181d1b0e97d89508d83151466d45598e5e155e2ac855700691afe35f8c6516320e0460946bf8d7e2e241b98d068d7f0dec1bb8b3e846f113411b8edf0996403a29dc53b0e251a569fd8e2b03823842349c27f0ff11a3e04d8a3081470cd4051468b96021d9c583468989f23a92343c327062247b4940832d0d0e4bb401b46879f1e3fec0ab90728d030f1c1c482be81930ba410980c88ce710847bf8fdc819715140ba80ca8caf5014307463584821a5a310c175224d18660e791e08bc3145c2efd33d09f517563b58cae8b9b1dac69c45c98ed231ba28cc0e90a31169631891da8b470ecc2c145a18e561ca40a6812a8b0705d42a191d50735149602f86632611146626384f52451145e1d9839a8a271cac0df4511947e46fc0c3450d94b615ea227c44f19fe073457245098e4e1cb4a4045078246054a281c1870bc50d8e31f836288274c4420944ad895a42f2280c74920d513f672a90b089f70dcc4c144f389f249f2278c6d11d45099e325826689d713ec77e44e989ee3c9a273c6e323cd136e30c8a7c89b31b6c27344ab85fe4f32254c03927ed12663688fe8892b1b749b8414b835a052a246c6d10331121e01687e880c711c40314485862e4cfa240c6d1267111ae36e938e88c30f248ba42eb89fe0baa22ec6d11c05103e202840f0af5116e02d91ea88af016420384db0881115616e86c32001114e73b9122877718b41dd444f839e0754558444b8bd62962224c6dd1d1d10de1ba83b307a9104e7ad81f488231cb42ee91a0881b18b431a876c880307641f943ff8e7650021efc4890a310f7637b8a1687770eec8d44265846a09921ebc30711550f561848e2c878b1d2482f831307963b821e0c54323d2173409692e8877f18b48ed43bd8c5a10847b283bba6ce217a1dcc54b20764cd21d7cdeb1d110e4e83a8ffd02ba3a4a1b6c60b01bd0d8e37e87ed0d9e1b5c549435f8e924d521aed1530eb629f415c4355a8061cba1a9c63f0c860a2a1a6c225221d0d2e02e942c813f027c76b8ed4869304140f4433d846a0b8e0a48346859b060c3e3404385ea010a0dfc36906d60b7c0df40438eae010a162c2c504920b7c8ef4043864a2e4457c82cd177a0de402787410d4a2f0c2d78bc10d3e1cb48f78e590e1a1d6c02182e2859b2e448c08b9b06120b345dd812d0a821cf4352869f17862f1431689048677418c7ed815d1cd10cc63be82c685eb0e2c9ad42cd859a2eac1c78f8d064a16ac5c8918f0ad61c9c5de814917221a7c57c8bc523de29d2166c5b505990bc60ba81cd076647c44d2839a85c71dac5d542e18ade1d6a16ccbab059b1dac5e041d383ca0592065c4a3248a1ad2021c38f0b562eec0218bbf0bd617a45468bb9026210842b2885f11063f7431682d880872eec2a1864b0eb20b3454685f7177210f42108ff10caa3e84099820d100a217c1968f8d064a460444190b7036606bc5c8872d060e3f741d892971e5241b438a834321f6010c0e980ca859b25244a3876717921d041c785ab039e2eec8f082cd173501e61e3807885b31a7c5e242d78ece2f02169c30b23090b361e182be810f1b4c04342cb861222aa003c0070e524f2a164d08b215e0cec7e642c78c5a1ce439042c58d064f2215fc3ed07d60af69dc8764857701cc82842b19d42131c74f4237889a401a0f8c1f1046e2d7204fc09f1dae3f2414a8fe4851f0dfc1bc8c0884e300e402180451cb909068798464847f0074017813e847b0b7c1e8423b8996132488b4237a61a07c420d8b4e841f04e409a8546840701743f241f191ae4c320f7c0f9017d07ae27885e909820bf20f3c6f1142d075e28084b8834f121c88641a186ae13dc72d418180b6015c0dd417d812a112a0bcc0cd03cd047e08f8f0a82ef500444791da82e71adc9b4839882db1b7477541678d720894006415b823606220a5c0f900aa02ea0a3c2351e210516112800f8eb2003c7d9832a82871bc427041278daa3c62090c03305060a2416e8218822b1d1439f86ac821312c49a040f581ea0424721825120c1042612d824d1c7d03d682d8e3d04aa415a079c6dd102903b6017801b04550326403864e818b1b5c13f82b6814b1b6c8a040538272)) (q (ReplayFast.packedGroup 6 0x2adc3b184cc90473ffc6aa48218ece348a40fc62d06121ceca0e48159a7634946a78543102a3534251881f1a961bdc50b8c250b9621bc45d873717d5207e2a18d4f0c621ccc7f986e5142e30941658c38902b1bc40f386ad0e8a18fc246880b2786455c1e488078066404a3f7c7ef1a821da466047efa4361fbc3fe85430842201c7d88cc8872f18bc251854308421b847b2893110be0e5c78648079ffe1da46aa47ef8fde1ff6695876919791fbe37887ef0e8a18fc24687fb90161fe68ab85db06b11fbe90d84210fde332c66383bb197e1d9c3018cc28fef1c8c04947ef88421da46a987ed94be221443081328fd7320463c8c7d190e10842a187eb190a128c8e947eb98f2150c0998859239e1d9c63f860318f60eec6418fab09191fa63b48c6c8fbb0c2c3eac5db0e5d100600893bd05ee1002340c0110e921a023e6c02f2431067e053819e8f9334e43b38d408f771d9c6a147a58ece31fa3d1c7390c5a3cca3c4c76915511a4600886908e1f17a494c46339de63d922c3c2390d8d14763808764884719149e143b58da21c4a1b2c6db22c10d0e2ff8cc28673004409c933286670e0c1ba8c2a85934cec0a842b1856237ba119c47321d907ce0af8e2881470b2405193dd1f9d03d61fb842281b71b7c8a040d98a820b2a067c7bb065501ce09d89eb0e5a1bba038c149046d01be8b981f480db0c2411983b50685009e0988672802f04c479f4011802e00441b880f513421aac013893d06fa243a013c01106e203d400b86ab1342009c1bc8990804f0e14008402388e641fa00bc0170666008a012cf5d035e294a011c017125e1d9c07a801106e226840368990802f008c008806f002e0df403840178b5e02943528379123e009c00b844112661074012407180de01b40084025865e0de44f1802480df008c008837101ea01c44d089910b5e25fc34f86a50b6a01ba038c01106e203d44d08385121d01be3d1898a80db0de449e402586e201cc037806d0f1218a4753402380220dc407a8023134225cc1bd8918804700444f7891906f2299c4b9401180e2008c3b3892f03e60ce400880a513a614744b989db01b60364067806f004e005c01281490b8217b482e87b51eba45cc4d185b71aae08ac05e8285046e1c3c04f433983e601c40118767125e14dc35083390b6617fc1b287350d4e1d4c45c887f10b621b42c38633143a248c5109085041a1e949b1894e8f4b03d401284ab099e4c6c94d4633a35247a420c86330f4a17c41e047a591ea3d943d2463389b2127489a458790b621fc5238a15125629048d48ff704964d8c20c89fb11ee37dc4ab43658b6614dc5088a3514561ccc35384910ea628cc49388b910fe216c7fb9363137a27dc4a98df711e50ce603880230ece24bc07a81dd109107ce03880230ece180c497407183e61aac03889d70022276c2a0833914ce25cc0a4873d0b7a0d9409691c286cb004407a806f126e3d140ee813111d10ce61c780f480e316d4199402381ea036c06c8027004600942c3833914e218cc2d985a914761f241b280710f6a1d6c7ae91730a7e1c7c2a28a690b6e25ac1428a77149a1e9c2f18503135605c409d826f073e15ec6ad88128f9318b452840718b0e18cc2d9833914e216a451d873901ea0364038806f004a0d947ae917312d60a1453b87a7135609bc3e485011322052452a8fd88f9328ec183830b1156264443391b08f4f0c3462246338b0e29443d38633144e0ce45388421141a1b6c49e88cd125e03d4067807122964e5448481e3132204c40e782351ebd1e9e3198a270b0e1a9c5348421014a2832319c33914e2161c319885f11061a9c52f8a688c67289c8d4813314761824526451d982e03d21b2c0db0bce183a07ac3650a3a0dc43ab80f50ed20ce6350858681eb14743ab836501ea0ce40e681d5125e05ec319433981ea14743ab87a70d5a0e441b287690ed63d7449785b302f6179419c8a27121229348f089aa8f4b27cc4fb824b11d90c162f38f7881eb00943d387a500e201b400b822b019e036418287c9252a03d23e4c0cf01b21e94182851d0eae1e9c356836500de01b40118017039a075449785b30f92237409f82e91e851f261b281d5125e14743ab87a70d5a16cc00b80250456033c06c83050be245cc88780a5050a04b405e87c912be253c4a586730c5a258a3e4c06f00da027c0ae8de48f4f14743ab837100220d9435387a68f834b5c1a347bb8e5a15ea3d3c76913dd1e963d2893d0d5614741b893008f37125c38946338ed2242228ec3650ed214743cd83650c661e9a3d4c85f0c5a4d9a28ec3650ed21e6c28e879b0f76289c3e08937025a1ea42d68a3b2106217c4418023002e04fc2f887c9041a02948b987b5141a29dc4868a688f931f043cd836501b201bc036935b230226441e889ab07660eba3e0c0cf25291eee3d4879b0b6614723dbc13b0dde1cb419347a986ca1e6c3d493a68f573d4c74547a98c660d943b4879b06ca1e9e4c8837312791e963b483648f37299c3cd47a388a225cc4c3807300de01b40138017088625ec20f8e9d02c240123cdc333019e16d43d187030f3624dc8c381e08f471a9406c8017004a477c30b83d11eba08ac8c0479b8046005c8c3813e8f2f094c72b47959c2611cc7e0478980de01b43c3cf531c421a6e0af8e4886cb1e241b286a1138d) (q (ReplayFast.packedGroup 6 0x349c39f85ef1eba2eec0e6837f05d24d8c37588871a52209404983b107c1212631688a6902b213440a87c9108621242e688b31986186455448b3915605d42a18bd503cd22c63b58b4c91571dac55e48498d3e17342a184471092331c6048aa9115318b439d88ee9093212444fc76b1a8921262a1862d113e05d442488a786121cec452cf330a2d227e53f8a9906121cec96b84fa90ef05d42f045cd8b9a3302425cc0910931dac611484398da20863b58c7e8f9300bc3e48d2b014a208240fc8490e251f2640a87c9109a20540178843103e212c44f8877158922860fe8498913f05cc3dd888f02ea150c44a83090e6e1d9c5e0889f1a8e18bc137883310260e7a44fc1750a8604c48f48859101e1dd41cf862b04d2126244ec7270e560c3c04991af093122563b38c22909b41a4017484b990e02943d2481f908600bc40f8d2b1096208240fc02f10863d6c426881f1a82212c41c481f903e2b1405288778c32352240fc81f10ed1356008821505fe1b6c37887130eb614d429384d5276e1fdc363481f9096150c10a8681103e223c3b38c231a8e0c2439b862f11c626f2447c767157921de6a780a50f75219e31888e2909b00bc4218c870f4a212e29984cf10931bdc3564843902a208a41cc7671a710a2e145902105b61d92411c82319961dac6a448238ed21d9c661481f9eba1b6c378881f0e26135424686ac903f004418086ad10161234295850b24392056052802e8433007c8bb41158db61bc410c86030c0a119435681150fdf18fc9d847898f122b123f4c7e9190d1fb644e881307351ace4e4839a8cd334ec55f86191a85173e33493568b0b0c24317826f073e204c301889d0e7a32fa223c8071989079e46d820482e71d2403c402f8022079c39f802f02e6111c68d8d1313aa31dc6878d170b0a1fb460d45858a86219c411862f08021cec40a86e523be0ec441c444783ce00bc0b990cd088e348463c8d251a5216142e78a168b0b0044251873f168e276460e85850a7e151468f860d0eda03441bc8943109608d41c790de8b0b128c200884a888f00440f3802f02e6433439f843d088e210c2c289df0d661fb61c683c7057d1ace00888430b0a34fc317873f1696277c2108c210d3e34f440f823514be14fc2a0887d23de34b444490eb0c1a1db48ed80d10d665204863458588423ffc5a9858518520e341e380130caa084c5e345858a86207c42444479a7632046a6854309463e8c31884011fe6286461244018c621fb20b9c73f0de21b4453780930792108c2ed8447099e1f742fc8505071e1002017c1e70b0a344c63b8d0f1a2e32ec2a1884d1a3618bc0b98867168a275401791df079e1bac5dc86dd0fdd1bae9b1821305d219a63758886805f19a43b1873f06160e2c1b3836925f600bc9464173997631dc60d817310cf1a7c68c417387660c240b9873b0fda1acc981417386121cec39081730ed620641378d150a2e2ee40bd81751569213665d89d50e7e1bc4368809308460b6c2ed87ef8fba1dac68a47dd802218147c08f008bb70b6c10585db252d16160f387dd1a4234942c28d29197a1fbc2a28d1f0ed616bc69147ef8fde212e34f8d268fdf004431784a313b22d1c2e5876b10de21c46918881112e18149b193570d762eec10682690dba174c15947ed86121cec9ba458598f232f4690873f0ff2024c693842305b64c841e885850a8a1fb22c2c62d0e7e024c1d887ef060e1c641c5836b0282165468f858510ce21fc93990848fdf1fbc39c87ed9a3e180c3f5c76b1a451f760f387eb0fba1fb46608d3f1fe21504696876b0b5e34e23f6c4211ffe1fb4424c69f1aa1210e63e8fff19091f76210873f0de21b443fc80930762108c13482db07a2210c3ee887d110a203c43083990e3e157a3eecfdd0c561f74363484398fa1fb464147eb8d3e00446408cc51a76150c4f38d4b0fd6353425186311086477c2e5876b10e2350c44b86030c0a1aec698826f0e722f0c9ba86dd0ba60c2429d94231849210e3728ff28fd7352c6628d3b084609a499087eb0e7234c430188078ed6350a3f5c6f10e7e024c1d886d11902150c3f588070fde0e6431588170d8e21cc7d548078a860c1c1c5836b02821654698858510ce216c2b0812d23d9108e9a0842309311fae1d88c81184a0f4418482db0fde18ac24c41e78fd6344c68e8c771a1e345c2a188071976208c0f386f710161fe450b83b11a36306c317873726ea20e6317889d1026210c40a41e79046150c68b8d1d1a3218b439981e71a3622744548775102a204c43088b70dca20e43b283b126ea210e359839890731c9c3a38d1121061d4c096882b86e20c9a411c9d506121a0460d4815913a1dd444a887d24c64d5c134826f041a12ac5dc41e79a3a34643998d170c5a150c36881e7183623bc55a91870ece3452403c7691a391fe640586f70e8a18fc3fc848c8fdf22749ba8813093a0e6413493408fd71fac3f788150d5a1d1437b880b142e0f2440388231a7e34846a08d7d184218bc18487370ece507469c85410c0634b2411c6f7142e208c6948d2b183a128c31783090e6e4dd42a28d1f0c062082411c82b104520ce1848737113920ae008880b07921bdc7ff89ed0ece351c7c084cf0caa2f1c1098b52900f1b4431f848d280a455c40384b88b9f0044694862f13b21b9437c85cf02ea) (ReplayFast.packedGroup 6 0x14c609d85308c670b241b741db8e521cb431a40eb8bea1d6c85d80eb03b64e840db44e5852a2be2075c5f50af6187c3eb81b709ca01649f2818e81131e7409d85f50c0a17fc04483cf03b6233488781b701da063a044c5f50eb604ec1e880d1011203ac298c72d239503ae2fa857b0c3e03ac3eb4089827617d41c8910f064e1f9c90881ba805f00bc04484fd0a6114ee14e93b511d914d611f832a8a6300bc22580888a0b06240ad80ed14e5112e1e183c590161ab218dc3c3219641ec18d83418c1a1db218dc3c3219641ec18d8c3511da1d9218dc3c3219641ec476820b22da1c8c28284f1283d0a7630288bc84170f0c84d41e78a46062418d90908113022465e87eb03ce0224692820b005d09d607d80be819318b4064420b84ce2adc39f8605265e32f44ec80a5168e037c687820b1a5218bc0648bbb1eba179469083c5094609d460e40c9814e032213ac60513b21b742e9869f0a76349c37286b48417185c8b941e78ffa02260f38cc504ea1b3c0178b33053a2aa4098820b01121a7c2f48cc7198247a442f8883210a08343ab91808417079c0178275198a2ccc14e8aa9026232ec1058bab04260d0459d8cc8868332ec210890d197e18cc48e420b83ce32ec0178275198a2ccc14e8909197e1934105429d88260d0414e8a0a868332ec2108cc11ffe04cc664885f0f62220c48e8baa85b31cfc9978a6f0fa90a76368844a83cf00bc367873f265e09d472a829d01121a7c2f483410c1a037c29882d90ed6350c5a68d451a72084c17493630a86221444388610fc6079c8998c228a6314d436d8e55061a174c05a871305721a4c29882230fca0bf21a0c29d0d9e00bc04485e91caa1b6c34f8275061a1cfc99790d307620f2c403876b169a351469c8d2f1846150c1a08d470fab19341b6c36d0c1d0d061b982351b7a20140a4834086db034c7f688f4853b1b3c01782750ed6350c5a68d15143e0db43ea8909121a2af416c8d47014e084c14e47d59a2a2d3430488a71a721f5490482d8921b18242fc917292133d74483c6090bf1229e4538d148d9f09d4411401180221b3a347c0110d1d1bb600886ec920b00449de4559802215622abc0110aad0e06008838088b7004422d42bd80220af215fc011057d05160088144811b004404641678022059a023c011008d01f6008807c823f004408f45478022151a481c0112381083e008820e801f00440074901802246f2048c01101211db6008876c91ff004490348f780224ae247ac01125e50eae00883aa8d73004435c44fd802213f217bc01105ed23ce00893b691e300449df48ed802228da474c01127712396008937891c700449bf48dd80224d32169c01105a5236e008932691af004494448d1802243da18ac0110629233600888fe899b004426648c7802247222c9c0110b25121e0088486918b004496945d38022174a461c0111e05076e00881da903b004440e48bd802246ea45dc0112299037e00880de806b004401a48b5802244e23d8c27f08451ebe37283b109c11936378890304fe1cac9a08239075917662ec934084eb22ec2d78275197e150466288bb005e099c55481310ac2217c441864d0bde457434f8bab139a331a326c275005e331445d8267155204c465f85410ac2217c4418cbb0842297c34f8cc684eb1ec401788bb0f5e16bc052869f04ea34cc55c8d110c5a04c4210864d110a21842b18543109f17fc69642758d3e029442785ff04ea0f161c583c484eb22d413a8c1a916b108413a91a90f52309a431c88b23b5213e55a83bd15811ec601788bb0f5e2afc5a7837f026207343d885af1a611ad68ed86b51126222a3d8d08310c61ec40b58141029222d461247af84ce16bc698817b0e7e4cbc3d78c250716213a14ec2e90c5e0a7245dc6030b81099e2f8817b22e6099a45ac30d0e7e0f2c82a48b38c8a45a2453cd471ffe34e23eac0531caa0c3439f86d704fe288c0bf86910faa1b323d7c01113ce17c42ff86051a76076c42e44b1871e0fca1b6c69f1a5e345450f8d450c66297a017c02f0c1217fc2de420ba36a3322084c0110db61bc453781090f5e049c13d85d323c60db2093c6db0de212c4084812704161c8c412c2db012520560cc863f22f21a5a3f6c5eb1eb91f262f591728f5f004406e80d306d91ac65d58769179119a61a8815487c33fdc5e540798bd20222017c02f0f921cfc1f09069071a1a7c33480791a4234945a38ab7183a349c0ba8235115214fc8f7837903160e3c81a40798cd200bc3e4807907c119a63588c78871b0e341e387af142d01e639f86db071e452c05286690fda0f1c00980788fdb00441c7869f0e7e1b6c06b82bf07621fb46108b4b1a7a0c2439d862d102a1504696860d0eda46ec29a83790e261b940bb48158c5a1b6c8a58abb0eea21644db47ed8d3e029436d914b0fda351430c8ac08fdb150c05286db229618b440a882502ea1fb430c8c22909b29748849362904b18b436d914b15321cec165880506f2500240aca7f161a05d43f6c3090e761fb2358c7c907c200bc6408c7d0022265c34f8c830c5a150c39f8b21071e1a0415f8c0128261cec40a8b9b26c621f4442877510c20c1c35891e8902b00444cb82bf07921a0460086db05fe135452992f301fe462c1bc921f1cb10f863e4802f102a31e46928cbd0fd62d1c8348ab70d3e)))) (q (q (ReplayFast.packedGroup 6 0x24c1e880d105aa4c4c38944798bce04ec851817108f10d260aa8c6d18fe30045908b9b18f6084c17481d502923ed41a48fca8a63022426d8531011216ac01745318fae434a199c6f10da20cca286ccc5100e136e04485b5005d112e3eb880a880334546a28d39184634bc6a384a30a8a10021a1c02f01120d0c0b6844a89431dac3fe44798ed61932225c2d708923d742f98843089615d4102444b8d3e112c2e690cd06ba1cfc0ba84db08f215248f781e510963c842f082351976332466184a3039e419223cc17508f2128442544db913e331a250c1750bc222a42a28cbe88f32ccc5868b4916a21514424444b8e7e024c1e883c585b6108a1aec8ab15510d0e6628807005e0b5e2f68f5c81d71bc4368814301261c9c391858707510226044844b01d5099e18191e281d700bc24f80ea833b151447740eb85ae03ac5e48267158a347405383431a92321c6a78089005e05cc35a8c2b039e35040ba91ad033a34dc3e185d1112e4dbc6aa42678686099c01740eb85ae321c6a789f1011200bc0b686dd05fe11241e28d41093e2b146158d1d061203ac6a9862d06ba4a6c1cd8d550946128469b87470682152406880f908f112861848ce087374a6c37881430f72133a1aecc871a822b1418480eb1aa605d41d8839b1026205c440887306b903ae3fc80ea86bb350468e862d06ba41e46aa435d85fe1b7437884cf09420d721a1c2d7190e022401785ed078a3d746158bc906120d0c56285a71a6e17b405291731a3a3554137850f121d134624f83c3219617b42ff9173213e0a74935913b0312056c2864375956a2b0454c8ac3157229fc197c4a3029208d47f042d78112112c1ba82d70d6a20e216bc089078a0b5a075cf5d05fe1b7407542d78112035c2e38375005e136c16b88950b9600bc044849f0a6213441ba8585065e05d413385c70c6a1d1c30683410a9212f4068948103161d9c68a8e331a8d0cbe0ba83090e6e151419745cb8da24b6c2e885cb0c6917463a3854902864a5c21145cb8afa170a2c2c5cb005d136e04484d10b8e0dd401786dd05fe3d7496d8895061217442c286ad01d71d1437b880b01d6133c1e4853f09b611e231ac7671a5d174601783750b97099c44745858ff21ab2268c7a506eb14c41a185cb005e02242f68f5d0b4e05cc052917306ea161442785ed1eba05cc26885a727d2174413785ff06120df431a8d3d10160ec4716933d073118d63a988b910fe4d8c5a545d18bda45cc2ff8d3e8b0b17fc61044d18bfe2efa1bacf5d02e64fa42e886350b0a2ae46888d3502ea4dbc1ba84a30a7e13422c2c3090a8a16140ba832f81d61ac4317826f065d1ac66a8837d0c5a28122c2cab50b0a2b0a349c26f1d2d18d64758c1f183630a42edc1750a8a0dd22e8ca8d177a2ee45e38b9102ea151489f862f106621ba2e5c5cb01110f161e383c48b9700bc2f68f5d0b4e31ec0b980a522e6300463b8c850b9617fc63e45cb82921cd42a284a3209e172a1a1c02f068602222c2d13d26dd14c604487bb1902244c184802f0bda169c05291731eba34c468b8d4d178609bc1a18abf0a1e17fc69d450f894615140ba8f250ba10d0e2f68f5d014a17fc0ee813b0d264e7c0db4115889204520f3c50f048104562fa806e81d705d440583b123ad0226411802f0b4e17b40448f5d01d6029482e9173022a332c9d481cd0bfe355468e8d37032235042a284a3068605c482f81e7029230aa1a1c86b0ba1079e18687c702aa00cc25f8edf03de3f0a08ac1150706233208ac5a70bda3d740c880a522e618443b48343022a1d241e5905f03ce254208accc9198232ec2518da502aa0e448668ff881d7486c07585ff005e022464389110b4e34dc5e48d410a8a04546aa8375014a347208ac02f0b4e34dc6a08545190e332c08a85db0ff21d246a98849185503ae90d8089005e169c30886b10a620df407583830e9232fc63685db0686332466081750a8a0dd40528cba8a6318443b48343005e169c0448769197e1cd46368cc102ea15147278bca86eb49149b7432f9c721c82044c0891045099e2fa813b22e63d743ad81f50db61ad42e185490af6296c0c79144811302243c4802f0bda3d741ba832f027645cc298921b014a1bbc8a2817104ce16121bac37d06ea332a2c2c02f0b4e1db43f4921b0d6218d43088cc90b0a15141a18cc08bb71bc436885ff022a0cce04985db084503ae1998c0881131e24017813b2436099c48487490c0a02243b285ff0df603aa484c9091811065e0a483091c5a3eec402880901f220443bd8ed90736065c0b5491582ea46b2489c9e70d023092475c8eb0d022a62488c175121f17fc6a0490d90fa224493149098ed230aa481c549120523361c28b32914f1d142a3872e8ffb34bc61181cd21391fae1378f6a8faf425c1e847d58af6033c2a7854d0446087401a476d9d5e34da23cd4810569115e30680de857b0f9c15e43e5846e0ac40b083e508ae131c2628f2888af44742658f2a85630ac423c84c5099637ca1f2cf2d224a132488f41a58bea1d6c37781a5037a016487784b0834b1bbc52d85b50bea42ec2d581d9034a06ec39f818f0c160e3c48241a583b21d6c22b92bb034a178c86983e506591b3e0c781ba8d6b18242e14693a7461bbc98785ff01a2034c075464d98fe308c69783750c6b0ecc28b933d07a9) (q (ReplayFast.packedGroup 6 0x21fc9ab820d221e0c948c0830f08d601547c385090fae02ea284c6dd01a20c0428482b2924f1da439b875107220df43a98927117221fc9ab820d218241a4495c92b04262ebc1f08bac92572cdc1f08b34924f1d4439b8753117221fc9ab820d2662443c28d830f08d606cc7ae4923966a22b45994909972647a45ca48d7a36e3d2a2e5c5cb027d1ac665983e11919059e301901a81cf039c27786b10ee500363118167001a1cac00247e98e5a2422133c6db04cd1dc646b85078f3a1fa21b2c53306c91406185850087430e843b8435b86b6141a490c3a3277505de39d817682fb01ac0be491f861650ea344c2c30d11018e0748062834311d40d0491b81e2512a088c6d702210516135814482cf09ac0b343aba1960eaa46ec8dd1091246602e8f869223463c996815291af1e7446b45118e961cac48888da897713f428884ba888b017422244d18e8a13422b8c00523e910a621984290c46213446885710b25245e20f8c2c8017002c3db49138a820c2450244d18a8e1342488c4630d2d243e2a282ca92130c3c1a1808311b523f63a28ddf12fa4eec3b248f18292360a360c6c119b123ae270860d11e523367cc872e919347a46d048b5844214d23f4c13b00e61bbc11487e891630aa487248af8a461cba455c7370e66318206cc63101b102be11180af057122a63188ae88a1f1c54287489f8c1a0d040ec88c6912b029c0ba8ef4911f333467141939ea2064c6f4901690e718c4251869290df07f429a453b8ec614ea435c2bf0c0a213e47888c6900f1ccc403484d886610a446d484b9916327c7e88ca490930c94196813911b5210e19c832a90730ce446d832690670e449c3482382ea4462410c325064e03b4a1c4535861e14d240bc76928491a4e1848692900f1cd439b8c4a8ffb1d9c6e847f98ece2b8a18dc2ff063517462e882b28fd3088445a47d78dc64b6a3e1c42f061e0d0a3ddcbb51a0a09bc63847b98ece31623d8c55511751e96008865d8bda170a2f1c65d0bc500569ec801506dd1e263b4876d8ece2eca241cedb09061bfe37f84b887f71d241e5905926420fea390d009027d1bee17b93b4837b015c02d81bc879f0f3c37d89508d6b046c8d246b18c7618f41a1464d8c62032a31ac3430af5189e3b38a848bc715a439745d19f160ad22e6c8bb0c760b4a2e5d1b72011161e8db908687070e141c18b3e8b0b00cc00f822a8a6336b48418d948a23142c27e450d9f1a020411544fd8a96179c26dc5030236178a268c8b50e5d12860ec81b6890f152c39744798ece2caa226c5290a72037a223c05508d5100600f848687f70c2c1b783dba7b225f21c6c30b06a2054408c8326868704f41a1435d867206f21a4c11b03190d0e09b803486270f2c1fd42d982320daa147c48526a9022608d813e805f0224147838d01120a3c27e802e834b0c240cbc26f0a1d010e36892da805f0c4c14780d7034a022439f802f071e16ac15f849f02aa504c1a4920b032e182c1dc88bd118e0cb41ed81ef0086379404f82d906860d7472c821313f2097c844435d82922d221a1cb0d02c2396216ccb4f184a0de472c419786260224017828f093e0e3c1a481a50b6a035c39f82bf28261a7c2d58155219a0d0c1ae84470eb615d42b98327060e113416c840108f20cb40a7805100ae0ec41bc81cf02ca22bc8c48627032e0f94688447998ee31ec6428c7d09461cf43178bb08803100463f42d985b22e42226cb21161a2d2c48a8b48888f1c341f9836da312183a1aecc81184a34ec48a8d30869322748b98575064d0c4e14781a5011200bc36e905d093e3d7417f838f14a615d445791890c4e0cb407c84cf043a0ad43789020834b0a3c01785f5089245cc0d284d103e90696017828f011241a40d242d99802308460f8c1b18524dbc47e8fd0834b0e3c09d87b70ad20692147c0890e7e00bc147932f05b20f2c18991df1016024c1a485b506ba1524848435d86260f2c39f90d30a9640cc8db815106de4fc41b4434986261b7422483a707523bac99082e19dba0dba16cc02f051e022416c85b5022a179c7ae8e2f0a961cfc997830d00120ee44a1872f0656079431185ab231e010c2a3844705c22ccc6618da51552084c0e78fb485c30d2445542d9811200bc2d5836d051e022439f802f061a127c0aa84db022a14141d6844727b60b6486691a50f8e493c539801d1f360b8402180c10d3e1c2c1a1835d166636942268cba85b31b4416c444d842611347ea436d811200bc2d5836c86eb43cc464436d81121cfc147932f005e1a7c1248f5d0be61ec486685ed089205541a1835d1982331c5998c091992369465d823509463f821aec1e506931dac6a28b4d1a5e308c11a814912b50d0e1ba8aba851f00bc044873f051e0d242a5834307720e2c18585ab14ae1a7c09b8151037d0d26044802f051e136c286834325a216ac34f834906ba31b465f8cc1198e2ccc5d5884d15510d761ae882086931cfc3688a6f01260f3c1b6428f8a1a0d0c044873f005e14c42a586090772055434f91ef051e331c5998c091b4a2eac11a82131f8d0a3e01780890e7e14c4304869f0686143426d83b906920a3c084835d91621dac5e08d450dd6351a147c0890e7e136c01785310b0a18240aa860b0bce152c23c81e506ba144445885e3082a0a3c548872f063e12822c2c6f10da2) (ReplayFast.packedGroup 6 0xfcc1f69181065a1304386871111ba3e1c4fa875b003e01541d885c10b7a1a7c89485ef0bca12fc25583e512b112ae21582331282250c12781f10d350e86255801307420c924b0c05112a5257e385895da2aa4b7a4a9c95312b7187c2de4959956a306c63b8d0f0b06344a30dc61b0b7921e643c8f8292a7254c4abc38f0b81254e4a9825f02c9254e191832114a6208435285c0929f18bc065493b80b645ec397845b0c7608aa264c4c9159908ce119893a929b2bcc6cf8cb90b06372223ec47d0885252e8fe91ff07d52526018801f027d2336096831f11991a163428240928f03440f1425f92220c2c38e425784be097412b90889287397c73184711cb924ee49d8e70927b24e40f8893c92830dc449c81f11ea524f60b08ea689db13b49ab493b9cd611c473644e389c6479249cc257046708cc23b847521d108ce11990f0926f37bc6fa84711be124ce7328e6e925f057c19a8e3e925705844938ea68d371a6c753492788ee11cc806492380ba017c19640a187123954050476d96ea2c7c0388b5e88a717b479e442b88a61db479d8e9081f715dc21580fa91a30e244688a73014124660278051065923768fe940724dd233e3958416916b1cac320864310d30d0c193486782922dd241fc14918c91fc66c2814918851f865af84a316f91f0e20f8f7f119d1eee0a48c5e8f0709bc5f0477395da32d463285831b851db651784711d151cd684185410e7a0c24433471d864a0c9c02d91628e2f319c0a48db28d8331045b482351b350d2e02e834b006204fa277c9fd044a130648c832c886b19f488a421f8c5a19ca05cc77309de10d42f986df272e3cc402b8011043e02e406980fd098246aa35bc7330e6a33b2303ccd1084233722fdc7671805089e8428dd0811b0894371832b011a1cac880408d844a09ac195808d0e56089a1ebc753117218bc1eb8dbc88f7174c389444f86f60f82223d0831b5110be393902107421d921b2d397019e10ec468431990d21b02172c62f28390a6621a8304828b05141358225001a3dbc9cb843b11b507ae18c827d0337056c1d640fb8fd20c9a013c22508620032005c02727661da4005802706fa1cdc3a988b910b62ac407d8ce3049626f46778cf70bf638ea07dc02701f631cc1848b4106fa1cdc3a988b71006066c2d38d73068e0d1411a83b1101634220cdc0271c7503ee013837d001607ac39b875311721efc3a88391061a46049c391a5025a05c414c80fb1562113c0cd4299804e0df400581eb0e6e1d4c45c875107224e1c8c0805b061a469408d813f041a22dc401887f1a0a18543b3864f1bbe33fc38e83b10b4e35cc1a241eb8ed2002c1be87370ea622e442d87bf004e1d441c88ab105320b946718131049626f42b28cef19ee10644fe8d051fee107c66a8cc90dba029430384ad0a5e113c7dc81ea869b10bc4fe42e58ea20b5c7bb4299804e0df439b87531172002c558885b0532338c12589bd19de182467b42998ea20e449c382978dba28a2005c76906fa1cdc013875107221d4400593991eed002e0058d048177098c1b2400b8ea622e443f800b19c63fdc8348cd48017002c86040278ed202ec013834d152e2c2c1c28b8f0ece30443a88391088e304c07d86d917fe09bc34c8c150e6618c43a988b9117e1fc442d8893107e1adc3728603181e092c606829705ca1c4c3538515181201fc23d429784de0a5c14c820d014e039c605444784264d5c44188bf0ea6180c85a434d8ed2009c05d875107222c2c1c2881720d217c43da8c0b06ca304c60683e10e2e3fc2013c7690176111c54b875107221b741a68c130c5e1db482e8c0d004e4504605476d81765092223c0bb02f6205a217c7c30649098e3db879d085e237205dc769017503ee36c905d04c902ee05d87830ea20e441a680fb04c6180c3a880fb0b821d441c880bb0f0603ec1a687bb04c5099645a830d23024e1c22387c684c71d442e2837d0ea20e447c287370ea6248c36c88bf111a1f843b68767198601fc1318cd1014e1a6467e863123b6099437282e50e26256492e8dec84c7039c106869904c608d467e49238ece2cf2223c22901110d361358225069a27f48c083250f86111a456c42f11b51eee36c905c8f0702ec36c875101f61ed48c385f50b891afe35385c48a130c2419e40fb8d4e02ea06cc23521bd02ee39b8751072202ec35f87531172204406c850901f61e0c3b48aaf18e21eec184839f02ea17fc67a47838e6e1d4c45c87bf061a46049c380a5234a04b40b88769155e2ed40cf8cd28a13036405d87690a11111e8878535088e3e1a382d1ff27b6377a284c6dd0e6e1d4435f87531172216c557901b20ba337c4de8cf5043317947ae4167846a418a06cc7690e6e1d4405d86bf0ea622e442d8811072208641b28cdf0a1231c43dd830907320ec40b3880b19d60364681450986ca337c28d830d270e4694096818323d233d21b2d0c102761e0c3db42198dba461c07dd01b01771da405d89270e6e0df43a988b910fe224c9ab88cb08321d9c28488ad12561b6c1b2853309b2127438286e50e2603ec05c85ff043122b639b837d0ea622e443f93570ea20e443b38509119610642d385b3005e22b41b2853309b2485c8bc845308e211cc74848ad805e248c4568213175914265d98213167902ee49387370ea20e441be87531172))) (q (ReplayFast.packedGroup 6 0x1ab208ad28325f9003e08a9069001d0456007811502ae0d6432f918686b3055c08a8663022a003c1c787710b89055e0078115014203ec3da8359063a055a08ac00f06ca103c21e8a5b01f6169c09d81151eba4514304818e86cb003c1c780fb06aa180c2e243558a923c3a007c00f07c603ec38484e085d71f845c641a780be11f20abc65b1e9645a43d8400f871e003c052849f0b8903060ab83a0801f0304007838f034e462495585c5063a03ec2a482eb0cb63d2a175c0fb0a920c8c18e838f0d5a1d2c17591130ae215ea175c7590cf21c4a0d3c00f063a03ec0d3865b05d61ed42fc85511e950bae00781a70cb60c7486480fa82af0d9433681570971069e1c785c501f60e3c356874b001e0c7405081a714b63e6c47f41a781f615241c4800f071e0fbc8ff86ad034e0c8c18e857d060a15ec3ac9351128a19e433d83550036015c111920f0312468c017800105d601fc3138a8a85d71a5422082eb1cd639bc6f3893309910bae20581571c86392c7268e5105d63902205ce231c36389471482eb1c310d562a4857b0eb21ab433c87130e9645ec1f7822b10f20ad41e1936c8003184c6f084731de2000420581951eb1069e0d3800f063a0e3c07d83550da6241c3ad43558d5a1d2c246863f09e20d520d3c0fb0a92003c18e81a70c723d2a1b2c15906ca102a25cc9771c19114e7cf8f971f29110670080011bfe383c7038e0909fe19fc41d866a88173d9c2398f6886cb058c0ae8f4708e63d220d3c00f01f60c7407e838f0d5903f631f89448183180c07d400f81f6180c00740618062110a007c38f0b8a127c050838f071203ec205832b0e5a1c9c395830f0b8a003c0309189252603040d3857301fa1d6a0d3c57b0eb2207a030c38f081602842e28061001f003c1b2406180c203ec205838f0b8a0e24195830f018215cc3ad872b0e4e03f62c8847480c30e3c2e2840b06561cb42bd875907120fbc18780c10e561c9c07d86ad0882018407e87630e2503f634b80fd034d110619580a10ec61442205c0a1071e03ec18f85c5254e04f4229862312061ab20dec6d90ccd03ee0de840b0d4a06f4026840b01f641a421e40fb881e0e3c3ce90c101f63d747f7440b809a17042e185f502764e8c3da8059093e110420285f50f6a102c0bd8fee881717d43da813b27460164220840b272a07747cd84c113d61c9c23a905c881f17d42fb843c837b12e42b581bd0d3e44a20ded179009a17042e1879d027601cc20781dd09b21f549d181bd0ede11922b5c4b9009a15ac1c787b70b7a4d3c923456b809a17042e187b50f3a04ec03986ef03ba1f543928729037a1d6c97a8474897301342fa85f10b790d662fb85f50eb24ddc4fa866701421cac31d8842825719a409540c18982251c121404d818202841c7804d06b20c8c25c82210cc608a43d244b981820d6418e80a1071e013425c856b1eba01341ac84b9093e3fba2b5c05f0d5a17cc2b68a5b0b2512e602680c106b20c8c1c786ad097215ec39285c30eb61c0c4058605244e076a25cc0c1009a0e3c32e44538c7a12e21acc56b009a03041c785c30aee15a4229832b0e4e1cac38583590c0a39f21acc7030d5a0d6440546978e0e1a5c4af84c08ad71f3c019804d01820074468838f061e18f4356856b11351f464338b1e8c7b1b6431e86668f9f03041c785c301820e3c02680a109721ab431185ed019e04f418f84d089731b64333872b0c7612e23e2c149013d1c2e756804c89730d0c19540c19232030402684b9065a1a6e2ba91728973013406086d120ba170c02680c10a1a1a9434d85850da23bac24f91730eaa159c2ba9387064e1cac22e878127de4f0425c469b8de2133a23ac7032865030606084750ca3187c1f94475809a03042f6934e884f11d47344417846e2b3c6478bd31ad209bc0ba8fa887eb0cd41d0cea7124e19421c3ce5500050af693892688183013415e832d0aee0af48c083a1064a0c3c14480c083db0f9458740c1809a0cb409e8325093e03041878f8d2302000c14983f50e561cb4488855d07a6170c2ba87510d3e1a943ad8f39048e1c348948417005e1274215825303da24ac6f28afb16021f14581427197da2e645d48be7122a2a5210dc66d0e161a6a0f6c2331256250c49b824f03da09c410d87cf0fa220344188387066a3a9c71384cb084d1c2e0af86518ca2388a15ec2bd0b851436385871112ba0fca15ec3a1009a1a943aa82bd003a45ec2b5814e857b1a943aa83b90456143400c813d12220af41b684b0857b0af40b2461b9caa035a129c23304a624e47418e8708e23a021d0c3a1009a0b5c10e801385fe1b745298013128e46240f188c3020e0ad498d87128527236c434425f9f8e3f641498ed2809b097c30d804d00a2013c0458535092a0cac53980d10e560a0c24c49178da2250230dc61b04be254c29a89570da2294c1f9832523021c249c689168c37097c368861a928325747ab493d8a563b6c35649178e561b22489c6150bc923762158233127a250c158824f16462c3c5ac8a810b062d5223ad0dd08ea43821edc66907b517be48b8c328bcb1b24365809d0d21064e11a819284bf097c4ab891884bf256c12f42fb85f60f8c14283a6898349bc9fc83ee8957017439043ed87da2c143188b0287db2c1c57f8af715ea2bf4403891284bf255c4b08f8d04be) (q (ReplayFast.packedGroup 6 0x64c573443188c24b0219ac52f0d5903161108639066a03143074011844208a400884310b851eee19981d70e46228219ac1d7066a126422e92c08f63128c83842f19972263457982f11b9110de65c898d086e36da3c0cc5f1b5632bc680873d0f011e966508841180d1e8e60c8cd719e231d467c8d0d19ca1cf41cb44299c5e0c1421485c28f3b33cc5568cdd19f63f144de479599e61fcc66e47838f7636aa3c0c4370a820c2496b4773a05a3392288c949047e1442377cd07196a375c6cc8c650dde3764814873b06123a6a385c70b1a0d1c0e5788db514ba371a359cad721062b6a012cd070e1600922b1d0290ac519d65cc8ba9152a2edc5f08be717da0ecc8d481750d6519b62c988250e810e4e33a866d2052158442f88591106203c377870307251dbe2f8832722360c443a8c5ff031d1bce3798cb68e9732dc5788db51b8e31a46bc81a517f51d061e880928e2f36d46ce8f651af11c2e65a83b318c9102e2058dd88e07108432946ef8dde319237fcd751bb232d45768c651b862fdc0d28db08de72bc46da8dc71af2065c5fd46ef9bb232d42bf8bf6875f35d465a8aed18ca373c6e18bf7014e0eba27ec4bb124a13f236ac15106d11b2653c890b135a25b45078ee9149d18f6309863d0221120611f84808d7b341c60c8d0b19ae339463a8cf90d2f1084316873b0612150c49845558aaa235a20ac5eb186a060c1d6841504fa156234acc0718ca2e6462b936f18d519b66218d8b1b0a36746cc8c990cda4b9c18487a28ceb2edc60c8d0b19ae31d418c8cf91a1a1cec439466d9886367c5f0857f193119ae7b884211e39194e329928b0c5a376a334c62d0a82266a32ec601046d19460f28bb71566306466b8cf10712029c767463d82be079482181cd014e3b8c823876b02ea32ba313cc371aca46b46b4461b8e461262309cbb71566306466b8cf118ea33e40d28d0c8c0320fc6d845f3a832342a2dbcf5d0dba06cc15c4593a292482c3b245839b9e37546c990ff1fe115b618284910b8514766e18db1235a319225ac283235e1472088cbb717522e6454a82f117d9031625a86f280ab044402a80c486af1b5c1d086cd0d92007c37f403d807a0d5a2b5c72d0e4e1e042ff89548aa31d443b387691eee3c74a1b8cd10c5e19ca1ddc7510ece1da478e943719d2181c1dd8cfc8a671d241af91b7051d149e0968f771e3a1f0ca1b45118c923aaa286c7f70931075e36886f103ae0ccc3898723271a126219ac5330a4e183a0ebc33303ae0cd2278d083119106f60de834284871a4401a89250485100e717840289db18b433a44db98a6132652e8c488983152c2f3813b09b512e63a38609066512de316848c896318b416544af8daa45020e6c1d5039a2b9a246c543140912060ad87c688071a44243438987122aca011c66d080611dc011447d909a033a158c4530562056411b4475994e326442e8ca0869715dc1a544739b32370c65a8aed278a341a220c5b5069510ee21d88ac881732d41378bf68727102c64743879c8a0e1c83641f38f2a3efa0b4c393088205a40f94441a0fa42042398e50886b0ea41d381ab0d7a1d6a207c71717ba09bc64a440b99ae30dc5e9857f1af50fd683b864e87e7367c3c18c9887d71cb446742b7a5c20ada119c42b07ea08ca1d7c1750f790e86a1482b2866b1c8c19a4389839e0734680415f82be2b3a1c3c47320dd057e6478c371ad20bc466b4121875e04840b4815f1c3d04867de81611c8d004e18688db0242004a19ac6d104871204363421b95ae32645f08d611b161fc405381751d9908563058904837b12dc27e40fb98be2b9c2c18dbe804b1dcc6cc40138e56004c46d401d894613b2009c4af2695003e00780fb00260e241c780512716022c02791fb01a20cac00e82430e5606f435686f70b223d02009c919001f08549ca8013001e00940b942158026003c07d821b042a227a129c849043a088c41c421b870e004c007889f01f502065fc8bdf043e2f42009c013001e194410d8013001e03ec2d3874f061602049ca8f8d123e1c8438e802906d64c5431b83350c020bda10dc013001e03ec207825307e6077c1a04157885624ac10d4013801e03ec0ab87410b56004c9ca8081061607b611f87210e3a4e9421a836a8027004c00780fb0c36103c0f683ea86cb2c5453d8b1716221864584433586162082129ce551dee000a0abc1570b8907b63b1826711d5055e24f8012822b094c2154013801e03ec0ab87410b561a7c009830b123e1c742aa81be802703ec00982ff0606102a009c00f01f6055c2d586a5087a143434f84b107d646244a388c304920454220832d064e0c3c01781ed08ce004c2c241ed846610ac1d08763066a094c38984cf06ca07b2220c00f02ae1a7c07d87410962251c124918911861a9428685ab08ea1cac22094310e4111d611f80131041110600783eb022a0ec421e80fb061a0c8448b8609219a2374017415781f6055c17f84411f1a02042e2874f0616152446f917b266d0aee49182ba8883055c207c30301f60bfc205c38706810d962c285b682af003c1f980fb03c603342e2854902ae3e349ca808106161d3c46f917b026e15d445a86b90d2219247ae858482af003c1f5941301f6003c1f585c507e61d1c0f180cd23124aac2c8815686b31d9c61841578ec61c4c36c8475116a) (ReplayFast.packedGroup 6 0x97e80881e514961f447dd41cd9d2a07948c794091ee2194482181cd014e3bea051c043010202840629041231e04f409b800b0de222b43688403103a1d843b4876720362cf45d98c110426028a062c0a104ea03141cb83ae818b09d40508043025a097c062800b208e3c748f48859239e208c559862118e90bc60058c6b1a1a1f8457940c58db218e443980c5010e1264269845d047e0a0a12fc0a104be010a13ac0a10086127c12fc349025a5024418800b0c79028605080811042073e2d986ac81431f1c050415f864e2b5a088c81f176d028606d8081008604b4a0480a10db23db4005901102be184c0d2811127360bc4174825f14264e440e7826f04ea2a9a0e7cf1b039e43f212fd10b1e46073e25189108143010c36985ff10e64f0c82e89488103010c3e7808107220284007824906da01e41ea851d0b7e5024191918f06e204b426084bb09fa1274019873105120fa4298825f0e1a2e645fd8ba9152a2f9c1848235039e05241a3816b0ef62022386c2130d3618bc386826f1c6d1c3665b8c0711d6328234dcaf31b6e31ac6bd80a702923b4212fcbf518be374c3c1825e8a63375c6d88c65081608d40a48fd887d31f445c68b5f170a2c1c5988a8b013e029c13781cf07d23be228ec51d0b7d111e2988767088e40da28ec3910142003c1b683d5100e0dc4260849d0ea622e445b88931006143428e868b8ac615963b3850997e22f945cb85091745158e3a988b910fe084c9b193570ff914763b38dcb17de1c545478dcc8a1b1d4c45c88930d1650bc3b38b830fd62caa1eac6d10de23bac3fb823f07aa14a429c88f30e220fba1b6c36d088b127c2df43e38a3a370c65a817515d90f56378871307c64e34286436d8b7e0dc41b6869b044f09c437f81a50426089a1b6c80707220dc42ba875b22e6089c3a988b9116e21b440182df0862084c1b8870d06da0fbc1d8876717ca2e5c1ea8ba288631d9c21842df8ea622e4449868b285e1d9c5c18b5b16564dbc5bb42499426092416f818c872f20fc46e421ba14e423c12a8e5c819332dc5538c8f019231d2040c7cf0086463c1b8812d0722003c05285ff0a6e50241a48917129208fc22281d70a2212fc3988081034a1bfc10d856310be220c11b8ba917ce2ff45e9839717d9158e84185630842359211bc2131206194a040c753117221fc42d88930aca08dc38c8081121218bc44a903123d20b2c5cf4895979a0f845eb4719842624749b193570e3210846bb423789e208da2b2c3ed112a420c5b38b550aca247e592936f16c5245e1c889138b66003a488cadf014e35a2485d02526dd22565b68a8316e62d5c44a8b2692074d8c46a48eb8292097e11a825e9193002c4648e9491bb002c78e8869286e208c467c8cf176d235e35385ba8fbf0dcc3ef41a5834a2c1a2d1c5a31685234678e8e95286e21a446488cf9832342c6788c7506121cec3168d9126c521063b5884117e923263b58caf108321046ea48ad848e4f6c103849891431d9c43ccb7f16b60f845b248738de21b449a086c70e4619b22f0cc5f1ba6178465748698016412a433c80307fd210e31688ee9047002c41148419ba61bac6e7483f8db61bc4356852f10731c4c7f6860e875f20c40058613075e1dac2ed48318da21bc4199872324721b1a411c5a3208617543b58dbf18be21dc6e941a596fa2e345458b75163e2cc40d28b5e89b31b643338f0509b11f864188cb88b472df45b58a8b163e168c59845df8db24ddc9bd82470bbd1bce56f8acf15b62a9c5788aa115e64b9c25187390fc1177e41282e9064e09d44118309106215fc2ef86f2904730ac61b8c5718d6106c41148319b9221dc6ed4275996e301c6538c8f197208d425180a721aa09d478b4825960e207e5cc8bfb17522a5443b8bec864f362c6218d9d16d621dc64c404380860c9a40ec0ed122504ce35385c08087010c099880d8bfe16fa3fbc3e9128e207438947d58ece2b823ddc7d515a919c696092c5079206364a383ee82670e4400784910609010e193832b0722003c02181330f9e06342df44178b0a08343dd8226831b03b40c681530b0a267410680a50a6e3ebc3dd93c7271212fc00b92e704361bfc33884171fe24f9a338c21b002e1bfc32a8d7a82670e4400783710f9e03b42c28153026616fa229c7671b1904ce10680a50a6e3ebc3dd84bf278e201c3a988b910fe216c2298719137a150c3a988b910b604cc43f86710faa4d5c5528acb15d221cc54e47e18c621a4a3eacaeb07c22b3238cc56526ae08de8e882371ab915964c68d5f11e208da229c7531172216c43f87d50e3204c42b2841908a51c6656e83e1158d114e22987188fab36249ab8d868f9f0e443e3c6a7001d1c666ac90831ac5186e38c86f30e721cec62740179b162df462b8dc71b4e2b7c11a8149002d010e1938391001e0cac10683710b66010c24f86a7044d176e2ed8bf4844f089c13886ff0c361f0c98588030f8e315c6e38ca71b4e0c2439d833c8f8f224443287c726de30dc89b8d648f8f301c89b8ca08f8732e46db8c6b15e624546e445db9b5632bc6df8dd515ce176c6b84227900e1d4c45c876710fe21b42189357044d10c66b58da91b9a36e4654843115c1186e5be8b75163e2a2c48a8b30886305d4813404386560c9c1c8800f0b6610c4021861b06651ef65c28c5f1ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x21b4401832d09e21f5442d8f4f0abe0124436812f09b60c2403693cf0612216c408855f05960ff4212882f251e0cc40ba839f03ee09ca198cdc114861032196cd8715a629746c042bd857a020400986d71eba1bc42fc84d505be0cb4356852f0e260be43a0872309320a7c998432d844a259426b8086863f150c64d43118ece32a2163c0c91b3a36145b587f1058e08d41bc877d068d0bb60648d9917122bb46eb8db118ca08d4184824b06f2180442c8803068d057e0af8ce4857b004c0de82bc85cb2ba419e8ad8857b004c15e82df8e561c9c3a0827b09310af615e801301021ab437884af0dae14dc38982f90e821c8c24c86c7053e4f0c4a4832a857b004c25782250c72021c1ab827b057a124400742bd857a1c9c3a042bd844a4cc20cec271208e0af4064819c84e3032458f827116f90a4e6e18b8915da375c63288771a0d08a61148cae8103004c36b8eeb010108560028325043a0a4a040c01301021b5c82e821507c606f414cc227045250540648309208e09c414c82bd95662b6c5788545066213ea14cc0c90452411c0cec76b1a160674678427583a20e22138cb8b16ea2a2c0cec62d033908a66808dbf170a2b9c0ba85e0844f175463a4215802608540de86d720ba205c1138767100e0dec3a988b9116e204440185c9045209c467e8ce90c5a243a138c51709f605d4571422999e613ec6dd42278ece1da459e42158026020436b905d286e06f600780d7034b0e6c3788153879211342674111994a44dc64f40cf96f22a1c5968b71122a2c62040c027044a01341c88081064903260648c4f0e7231a2064c73b0e7a36d2051cc5f0e76374a00bd0ff1ba6471c9b14013802e111400b80130b7d027e5f08bd317322fec5f38bfd08421cec021c54105c9004e021830f034a044414480130192028c001800f0e5a1c9c8f783110772179c4268153019e140c18f94090976127425982150606231c07f809f0a621c3472c83791731027e58387d1013d065e0cb8bec834b032400b81110026010c18386ff034a1f0c113862f0c360de461b8c4f18ae128c5d840c9802e010c396872723de004c0518807019204440de8127100e22843a988b9116e21fc42d88030d16111c3b38d8d02622b820dec003001e0c44393872d0772179c42680cf0a060c7c25d849d0966241418188c724f206f40938e58837b049c28640db861e1c9c1dc85e7037a11f2064c111002e004c06483850026005c08880c900860c1c40380db04521d4c45b88030ac908a640381cd824e158a06dc7671ad636a45708bef1b7232a42878dcc8193201c09382de802f0294051800300861c9c43580430bfe032408881a500261bfc051800f0e5a16cc39391ef06220c7c0a9801701b6065e5f08bd31ffe2ff206dc6ff046e1bcc1098885110e21843fa89bd07a9032602185ff0146000c009872702221814064884f057d0326403800f0b660c1c1b880c90ea622e445b887f10b6036c0cb889520621dd431791d8832f084c9b1935715de37144de8d9a81b7051c06d8bda828f13c40a385430eea26f44548aea828f04c456e40db9b0e35745698d811926065c6cb40c9900e1d4c1f688b910b6224c05c80c907c22d644de8a8081932da448f8b5481732d9c5bc89bd150d028e00980430e5a028c088800b017203242f484ad275e1fa446840c98026028c05c849f072d02e605280a38026010c0518111001602e430588d100160c4439685e70a062a4418f9011039902e60518013075d028e00985ff0222002c37f8613034a209417882e90426173c06440138f8e010c0518147064208a406d801311ae0a6405c4013a856004a0a3c6df06220c3c395872d0cce10e421688e511b645f404c82ed1d32183a051c0430146051c088800b11ae1b641888eeb0d4e1b249cd88bb087644a41f541478146010c44e814704e204b418f8275064d09c61c8832c828f002c39586d90cce10ec71786c88147010c18885ff01460c84088800b0d9222ec09985ed272d044644e80428147010c2ff872b0146002c36481a50c261a9c36c81110cce10ec2ef86f281471cac369856b010d0206a15843b010d010e04080a3001e010c24f86a7104102865c58b1f16622dd45b58a8b171a2df4318854111dd010e051808100860c9415e805b041a252c050812d04e21f1c30a822b040212641ac836d028e087c9ab8885110e21843fa86b307aa2cec2b085411ac90f565f083f31f3a35820a3c40b1aea2bb46eb8c6517ee029c0a3421f9b3e376c10f8d7a86db2d7c5c48b6b16762e321acc8070ece0db41ea837b06b2317461d8b3b18b10f563b38753117221fc42d84470ac64d5c5f9436d96b62e0c5b28b3b16fd09c604080a3064a003c021805b0d4e161405086710456080424c84bb06da06941f1841704e21f0c1bc874b186e1a54812936286db028c0508081064a19c4021805b001e1a9c11582010932161425d8417024f1d9c062c3852325028e05080c501460db41ea840307d2049c464886887d3028c1b680430102028406283d507d2100e6838b43119e33921f4d0490fbe07321eac00b024e0eea1b6c0a30142235a193c00b1832342c6788c7519ca1cd46864275801621a43ef800b281221a4821827505d23dc43b580a718be374c791823514263c4a13ac00b1d29028e05080810086028c808849f0399) (ReplayFast.packedGroup 6 0x9ac389849f262509ae2a48759116a25147a0830f0576118c31a40258026009413542df8e7608d433b9362814f323c65b8b31180e2a9c6538cb9196a029c5d442d79862314462e9381172d0b2e83b9362857b35ac6dc8bef1b9a128c0ba8715207d0a4e5ad8b7717064e04580427599562cac6448ca31952300c5d18cad014f029c251823504263c5c7d79092834b0694199426b893e09aa0b3cc75196e2cc46038aa703a2059a135c0130b4e07941c8818b0102002c86690110452097c1354271a60a0a2a135cc75191e2a9c6538cb903a21ec212fcf7503ca09d480e8175208902063a383330e82050c37880811eb9076e0ed8b6a84972e9c5d08ba5173e150c1eb423d86fa0e1458441f795be2a2c5508ad70a860c2435440db81b6317a0edcb850c322df20cccb6915122dec30c8b82828f2bb46e78dc30c323662084cc5f1886036e30c8c568173371c6ce8af10c32374a050c5ad001d02365c58b1f16622e345b58b7d05d62c1c39d86310a861a4a012c5a9001d004e009802510161bdc7ae808107a2035c04940818dba034417c82db0ba20ad426f871280db408c6e48d8b1fe235a2013d1430e8a18fc36b86fd03323db43fd40258026012401380130e8a19b42958699004a3c74350800b286e00bc20f8f77119618bc815887d0e3e150440787a5189e2f9c2bf8cf0804b202c3a2866d0a56002c34c83b10bfe00942d1806d0d42408c0178081011a084c17493570b9e22146508c9910c239ea046cbe1083e19d2040d02b19c901b64a6898c804f004c02480270026202c34c8745047a0f4406e82d500da183c1dc83912022055412f8e590ada1a84027406d80261d142ff818b0bda202c1e882d501ba034411e8e730d321bdc0138391202205542d981db011601b472c858501da45ec22d90b9006901b65988a8b16fa1f440ba8fac809b1a343b240278026009c00580498d42003a013c01300921d1431f86fd12ce009c026800f00da183c22f850b06c63bb2036c0db090d013600987450cda14aa024c0491226002a024c6fd22d6244c1e886a105b624f2013c6d312ca1fbc34e91788027004c0408027009a035c36e82ff0f8e024c37280490142023417680b900f21f0c0368c4d0526217c08440b9819202e46218c4f18d646d461b40b9861202e4626814510be1c5a05ccd9f1b6e376c2a080b8814303245c480a1163e2cc4273830906d90426627824b154102e611a862d1cc102361388cb48093013406b801305fe024c37287c70dba003c23780270102201c16b808d0172049c45c88bf10da07dc03c804904d6313462984c9153901260fb84c3100e049c45b8803117e223445c886d10b60a341848049189a051c196404986f60c24403810900920efc3fc824b1b6507de4038127117e07dc1358c4d0f71049e093875284d71d9c62e41f7900e0c241bd8753117222fc45b885b111a200c0fb8c4d05ca114c2d2824b1b5907de403837b0ea622dc40188bf111a22e442d87bb02120af41258dae8173201c06b82ff01261b943e386dd017207dc135807906220c7c1c283d684d709ac2fd40b98ece32b2046c2d70102201c009804d0f8e0bfc36e800f004e0bc414c847905960b7c03c852f011a133c37280b906120d9216fc2df285d0bc63b38b8285af004c02680d70a76024a15ec3bf07c235da14cc62f0c622e1a05cc7750f96216462680b884d70dec3a988bf111a067462685a5196106763588c9682131b044788346811b150c494404d804e02040098109009a002ca0b404d802602040138109001601342738229011a0f8c1138309033902360098081004e0424005804d09ce08a4046812d0ed60c9a026c00b009a04bc1bb83b30e16339466b8cf1236a3432097cca1197232d464c91b5191d042600580c9228608640af9023025e0bc4026810904d6301c5508c3718ae05d4370426b9fe2323c5678d7919ae21dc6b4412f80162e345c58b1f16622a2c5a18b7d0c620c240ba88a4809b0e4427740278102004c013804d1eba1b7424f85e7025e035c17f809307c61b9413582710526313c6348aa118d630dc62b923d01950a4e13887c3028a3134438870284e332dc6038145197109ae1388b30825f004c7ae85e70dba41740268027053204261498cb4819f091c4ce9406809b004c01380810016201c06b87d705ae092436e816d05fe4d440aa80930dca01340678109025e1d9c6288c5d188e2a6c4a78c30825f1d9c1bd812f153d05163178ce710c504be4468c4d077e3742084c8070212318c6298c33153a31843268c4882130dec3a988b910da10c2067c0cf0ece2ddc5c18a8516b6253c5b7404d88f217ec3b3804c81271b7400784cf06ae14e48a8929a809b328c6568cab193a0cbc644402784d605140138225009a0e441a6408180261b5c04082bd1eda3d7453786f1021204bc04983b106ae0d64113941706ef50dc064830906da1dcc7b8866b1fee20142f983090c5a0ffc498854106ed0db65c58b7516d619a45af4359802629bc37886d7057a3d740498357010204240978f6d07750d5e0a9800e86631d9c58b42df8ece2d6c5b783bd17010b2e3b38b6481271bc40498723180909ce595844f191107de3b38c90825f1bc4112863912ca1a9c7c9804d05be3dba036c0c92046367456b8c431086362a024c8070ea650bc45c88b710b6)) (q (ReplayFast.packedGroup 6 0x460099069002e003c3508013002e0354079801101461f1c007844901ae01cc02486dd05fe02340368d79186e35d46bd81450dca054c26787650a5245fa036c06d0a8602f42108fb10abe1ea46ed40bd98ca375c6ec83090e7618c42519374811b0bfc36e8c431b3236746cf8309028a0234372815309c1028e00b81bd002102366219023058d01ce58f8b3116be2dac5be8b890d2e2e2a008c0d501e6005c0098003002201cc051808d17a62f845f68bfd1ffe2fda046c0a300e6004c00b80f30006004406a800f0d42023402480bd022235e461b8d691ac235d447093630e760c242a191c6822302f4137806d094603646328dd71b320c24318873b0a863a5a06cc90b046d01b66e18c571b8e362c1bc806d1fee2014445815e817b35ec6cf8dd924123722039c013002e03cc0018011097216fa008c13b0bea004406c86cf00e6063c2504073817a4c3c03940f381e605ec00940f3802e004c489800f0b5a17c40ee80d501e6301c61b8c4318ae2e64627811118d609bc2518fd10fe621c443a812d112e20640db86bb02e239e2088c0d51732315c00980171226310c58f91870da6482463240f38026005c007860501aa08bc2d689132046461c2f881dd022211d418487b51202231c368812107620dc4350809f01920b1c11b887d110a473c4018861078203ca090cdc31b3221746d8411196d62df442e8b7481ab004c8348017001e1a8406a40fb80ae22c206ac0d50146005c00980d701f6044444f837102421ee43b3817882431d9c009801701ae04441a0830320f60ec444f8371001e1d1c0d280a3033203ec06a81210e6e049c0a3816710ce22da090c19719510446051819901f603541c2880702221d9c0a18c588223201c09388b710ca200c3b38111028e0c2409041118222042618481088333028c06a80fb06621cdc062c767018a21e20bccc5b0e66050a0b3cd8f07c235b20afc3ff0f5e0efa0a3c73704e632420a1cc3b07c230c2090c12107c235b425b8d66824335fc9b982e2821336a419e8dca81f7028c009813b0bea3a3c36e80d901b71b3c0c7911b228a01ce02b807281b303b431140d5802e003c350801302f6004c00b80a31226036c007822f0b5a201c2f881dd22e61814463890106e20ec43a988b9116e21fc42d886d1006035406c83c101e626346298fdf185d03ce18483ff068a05246d140d9902221fc07980d9172503ce079898d270a30f2079c30907fe0d14207839881ab03541e08b7b16b23f7c5bc40db801e16b440385f122e608f40ce8753117221fc43680db10964e1412540db965a2c945918fff165103665ed8bd717ba40c425840d596c22da45aa8fd116c5028e3e380168023003c09d87710bea16a40084049991e32646538cb51ffe32e2012c77104c6141c18e85e2802f004c1c8906900920094405844b0c1a0f4406882d503d2005c079818f24224d1200bc6f7002d00960128013001641a405180490722020480880cf0d7a035430684bd20923ddc7b890470ed6128c62f80d91ba5035635e87731e2a407c317876b0f0102e6420812e8093004c1c880810c060124053c6a10b810126009817b014600940058049014e00ac04d8019012e4d4c51e8993272625b411587c480930094009800b0722020483480a3009205ec377808d019e4044019858505124cc4183809f0c0a08dc10984bd10fa426406a880304de10da053c0250026002c1c8808120d2028c0bd8849041a03b4053812d0725029e2f8876f00ae1b3a051c0130722020436c91870d7d020622480ba80931e8c6834025802600943a3906902860f143a04025802600948b985f10b7d00961c880bb0f6e1b5c75640178d424e0a009c0130c12005c0248013002e180c012880b07a20b6c295800b0762089c78e816701f5005e04080d70102003c01280130e8e0d0405086a7060614e40988121014e462c13386e501b6057c05c81470c5a07dc0ed801701464d8c43e8889077e0422051cbe10c322fb200bcc5f01462fd4184801682bf2ea465b8b31180e32d416583be81b7057c0bc8767018a065c0cc8c5b01b62e5a0ccc0c5032e1cdc184819917e22fa425b8bd883331cdc0e64197915636346e58db918b237343188309091905e60af836503321cdc18482990ece03145b2848d16ed057e3b38479195632a45d180db8e660732053c08100260d04181800f0a7204c401286a70142092430684bd0bf23d74053815f011a02e40a3862d032e08dc109887d110e22443fa817901b62b3c9b78af281b70f5406d854306123f5a0bccdc912220a6a0afc0810026003c35380250142057c3b380c515a22b245718ae10e660f820afc767002602040508249001e0d0435383030a7204c430684bd0e8e009409085f91eba029c0c580c5057a0a4c16b87370ac622545e78bf31ffe2f62053c0a70ece09d455141318da23d5a040c02500260204005815f0c060794114813102cf002c80883910316097a098d011072231d4553816703a204c4123823f1ec50486437828a81ab323c65b8b31180e329c65c82350946437a040c0130e8e1b443a081430de2020416a82db1db60cd438940258026169c06a86090049035600c80cd01aa4d4c53780d702f2459c005839107a227444d6899307660482012c0130e8e15242d3802510161bdca07804907220f442d480d105aa) (q (ReplayFast.packedGroup 6 0x263a4929727de1c044a840038006005c186807100120eb40d58f5d0006005c186800900e20eb40d5801300dd002600180170012395402582790c1a115c02a83c305ee41ea02ac04b002e000c72a800904f201c41868457016204ec30185c526620a7c1528f5d089a06bc389849b00a9012e038801700121d1c001830d00960e4405083c303ea10d427040718012000c00b8e55270e0e441e184e10c1a133200bc0090c12000c18680710f4e005a038c073000601c413c827d04fe004c0048747061a39543068f5d0dba056c2e980df234202bc1c89181044a01dc350809f0b8901de2ba85ca80e701c40019387061a3dbc13f8009072246841e181892276138433c855480e300243a38003061a395403887a7075a0e448c0938700b6066c08d80890a9624ea038c0090e8e000c186804b072246841e1892109c1012e1868e5523024e1c02d81fd023e1854397893b0c721ad200bc19b1065004e301800980060c340048c450786004c00b831b230e0a8493540178006002400983c3002e03ac0fa40178006002400983c31caa0a74935401380060024009801722861f5c2df401787860c34622849f014a01e40758461090240045394013800600241e18e550026024c37c88ed0df616fc0018e550012004c00b8225061a3114152829f281a0f0c1f792ed012623b437c86fb12ba468440086e506461d6c151827f225a05c40b6820b0e6215cc0258127117e0ac43b38d6b189a35ba00bc013000600241e18a732536052c24a40138026002400183c3061a311400b882901d6000c00480171caa0a7200bc00300260c340048c4503fa0f0c1f78017128e03ac142404b8562189a00bc30d234217fc0ef85050cc24542009c00300120f0c1868c45230229cc00980eb002e14d417d818d0509005e001800914e6395403d80170c1622f200bc00314e615dc00487c700f610442e3855d07860c34007801301d65024096918106e223f48d0912d02e231149ed846f07de072c8c4894724f21bb4083828501c22914019930508da1cc43ae80170eda012c038821304361a6c9ab88850ef605ac03b93e704763c1a038c65d1ae9012e5cc8be700e22f4a00bd3fd024e22e446087bf0ef6005c02580731f96429485490ad2156422416781c90cde0842025c04b043601de0b7807704aa424c4b7909480f70c340ad91a080e7012c0b7825100ee434486a896f21ad012e126825b1cde39ac0258e70802f1d9c5808a85033e2d6a009d1a10bfe056a004c003061a395400980092662060c2f58c35075a469c0c085590aae17fc52486c5082610541664009818a028c00486a10b75002600486dd00060e449c380c500f6088c00b807300260c344a480890b960eac47d875f011a1ab2062c00902da004a051c0090432004a004c0730012000c186839110410026001801300e601ec186800907721854051408d9caa1d6c389844d079a175c4be40558e0e042c476401780e6004c001830d002e288c36b81850e1e0154111808c80ab0154539401780261c3c3688003002601cc03d80ed1f5e1c141868e551eda3bac046805b22e603ac1e680c5017a47341dd904b002e17641d640178746005c3de40c58de21d143508814817b1bc4389844d0d590236001830d1caa493434883a70d9a17943af8ee680e71b64001801300f608940398eeb07220992039c0130da63bac4064013802601cc04680b9889216fa046c073011a000c00981f51caa1b4437880eb0cae0f34356844d107101ce0468003061a004c9988e5502f61614039813b02720ce48b7861522f6028e3b083a6811b004c3da85f10bea235a009c013014a1112036cf1d1eee20f4a1b40439b3e02346cc40178ed6010a009c003061a395400b801300e6066c0f58279013e3d74405806d0bf1027e1868e55000a04dc268408d921a4d5a03dc51b000501ce419800280db1b743b187dc80931b64389865b1fc5010e5598d0b0326306200bc003061a0e449c3819b002609fc8c082251eba005c2ba8510802f460411286ad061a4e1c0cd82a5053e3d7402d80170aea17e200bd05d0a6e0224389875f0751004e001830d072246049c3819b00b6185436c86a70b8641742e04003802641a40014011a2f64aca005c1812235000e00980110fda00443048003002201244068011002602ec48b874502760ee421440038026004400b807300da000c0518609011a04bc0058c371886319463591b5189d002e06483090016376c6eb88d51b6a010c6ce400b86f20c240648235001618c405c809f0c6208d41bc830904de08dc504821305be21f403d80770b9e07e440188910eea0b9c1ff83471ed6045c1db817c817336646d886010a821f02005cd7b1bb236dc3348d9e800701b4039800b002600442f58003001e2c7c5988b0717162e24184873b014618245c6836d04de04ec1828419228a21340b889eb073e083440988810ca5028e00987c9002101ce0098011002e01b43e48609014602e405e8385100e049c45b8803117221fc3b38072817b201c09388b910fe08f40ce8311270a232c5ce8421173d02e640380c48147004c0088609002e023609d856c80e7201c284807326c6059a039c10918b101b63e3800b802e004c00885eb072202ec005804922e6182482580b908050126009912f0021002e00980110bd645cc00540178bfe) (ReplayFast.packedGroup 6 0xbc0288003001a18241ee86031016088c10e830b0aa61d248f6804906a2171406681e5093e4c4c2b8867b0181000600280090006001c3a481730c061bdc304800d0d42062c394863700a24cd402b805b00be00bc0f2859100023e22002c005000e002430180178d421712006c8d30b3a3d02002c003000e002418588df01fa190c00680050c46134404b846a801b000c7c680090b4e001c18588df0c8603f42a9804b0686182424f804c800f000c003800d03f647e4361400d8006003400383cf0a6a0912006c0070012000c3a4830b11be1524103807700e1001e00480030e920c2c003800d06460dac38e88df052e080402d9336801b001c00b823f12920034001800900aa19242c588d280ab001c00b800d0006002430687490db2015435391e70b8a022426c4055802e002404389070f69005e00680070012000c3a48549027a09c400b86dd0fae0e8200bc00900f6000c7c680090b4e00343048007027a04dc18588df01ce0232006c0031f1a002430683cf000e04b43a4830b116629bc368860901be180c00b823f00f202f4180938d2682126424e862b00aa11cc050800d0426412a02ac7690ece1e5200bc30b11be191c1a1400d802e2eda003c00900060c2c00680071ede0cac111821d01063d7430485c5012618341e787490bf224fc297809f005a102402a82fc813f024c3a4809e812722cc5378609009300d402483808107001c001830b1ede020c004400780060f3c02592c1041a002400687490616024c0768585030e020c003809f8b160042003c00900064e5425c80072682126424e862b013e11cc050c64f1e3a411c43e85430efd005e00b8bec813f1da43b3879c8127003435f80878c060022041c5ad0d59005e5d4801717c100360048003061600347b7807b8b521ab2024c18b0b41003600485490c12000c18588df0e92062c2d0804b0402003411585850022020c25c400d8c1a169c2a4800306164e5453685a90b9a024c06693930a7a0122004c0030e92002418583fb0796417c9ec836f0a464faa004c00900061d24185800d00b60c8c0f6832300b60f3c3a4830b026e127c9aa808725e207ec27e840122fa183c2f6869900f501ce34c86a10a4e00ba006c00d00e616fa044c659095501ce00680a7000600340048749061602942ff8605079e01cc2888a6f0da202f4199830101bd01ce0068132802f4f1454a400d893e000c185800d10160224001800d10160c2c0048749010e13f409e81371f1a009c2a3809f00e50036004800306161d241e7800d048a47cc2b7801701130d3c1924017a3722542006c0030e9200241858087026e4d54050809f01120dc427e83491f1a003400b409f827a3d7436e83a10ade4c149b64017802e50dc04f85da81431d2447c409f83ca1dac1138bb715662d0c1c48cf9042605d480a400d80060c2c3a4808709fa04f409b8f8d0f6a15bc2bc872f001a023602686b88113417436c81ce810f04f409b8a6f0da21a443ad856f0e5d01e631c84ab010d01ce47387690d91004e015802d0c910026001800920b2004a02ac6e3055202d447a40278dee3bb435081e68027009c44c8027014e012c00180550e92004c39482c90c0a0c2c2a585690b660144120802f0c3e085c06040558d32009e00980550b7e159c7ae801300aa16fc2a785690a9615342e1804b00064e5418586a700e6127c25f8749079e009c978837126a901ce00480130e52126202ac0550096004c03980790b0a03b42ff855a80f3012c09980738b661ab4330905c80df254497d8092804f170c24b849b002e50dc00e928d217e02fc158401d97a635e46bd8b5f19ae1bac64740178f121d9c3b4901b0d6e158c59e4013803a004c00180170b7e1704013830b0e921cbc8a1852d00de18fc44d8605065608ac02b85ff1e0a0bf2037d14300061d24185832b095e1614008401d802e029c0018749009645ec00b85bf06161cbc2ff8027003a015630b8f5c803b16140eb86488027004c00bc0030e920c2c00b91f323da0d3c03c401780e6000c3a4830b009645ec04483050af6043c3ac91ed002e001400e91b30cf21d24037917d0c1d0076001874922f608342e19395004e0c2c397862b0012497c24b808d236e3dec049838d003a1b9402a80fb013e0ac47b8409f8ece1da41588cd081271d24946836e803b024c7bb8f71208e0074a1b40938ece1da47bb8f8518de33a466880cb19e5023632293c32681005e0018089060a012c03985c3004e4e5435080030e9216141858017002102260018749009645ec03985c3004e15cc219807b9eba08aa039c02700061d241859475081201cc025407992a201de34692fa80e745ec02f822b0fae4ffa038d1150ec901364ca86c8804f000c18587490e5e196c19540098006002482f852300060c2c00483cb0e9247b41ed836f009a0fea004c00306160cac0fe874905160024001830b06560a9411181fd013601c42ab8073004e195a039c00904f6000c185832b054a0a7c7b7809b017901c6004827b00060c2c19582a5053e3dbc04d87490e5e0d4c05e406f8eca062c09540558f361ab2004c0030e920c2c00483fb0796417c9ec836f09ba18fc45740098012000c3a4859280132a4c001874906160024394804b03fa46bc319404b80064e54887401780061d2435685b3107e0cca009c4910b81)))) (q (q (ReplayFast.packedGroup 6 0x1d0c18591ed009a08849ad40438006004c1b88033006b0e0c5c4837f1a0d00ce185874300a647b409b807126b500a688a92fb23bd0026394863b0e9e0c54004803480431d3c0214019861620aa009c0010066025c01480190132192c1b8807323da04fc00985f10c3e06e2009c07300520064015935b045647b409f806f0616033404e8097013602643a181e921663e9401091e50d3e129438493150d961e141b58013009101ce2da826c80df01cc9ca40338e86192c1b880330b5e16d434f80538616014c8f6804d043a4d6a036c76b166d00ce1b8803300da1d0c8f6935b043a0c2c037403386e201b40198077a6b6087411191ed06161d0c2de811f070201dc00b81bf026a4a3203bc743114e19f49d6407386161d0c007806f8b621a8c026403380da0dc418591ed042a00cc18587430b561a7c026406d8d5601b2029c30b00de014c19480ed00e34d548fc86d480df0c2c9ad91ed027204d497a935480db0dc4036830b0c9616f4410830b0e864d6c8f6858502720ce497a820122620daa036c3710c9616ac34f830b079e4d6c07692f106bd015639c84510b11014e11f804d809a445416c9354809b263c1b4404b80960132028c3710f0d013612b87971ca5012e12c824f04ba399a024c58f06c1010e18b93ac805b402c87340278e521cb41474025883e114439c91c480070dc4001401da5f64c5438940178e9e0c2c192821d23da252438e807d23f20daa00ad387284e0c340cd4011841210ba006d2150001002e72a85d2801305340df40078e52144a002cff521cd000e1e38749057d0006001800517c600048348009000e00140008449002d0026003800300021d241858009009a27ac01283b880130014001830b0e9200040048007002d002609d85f513d60094076801c800f001400180010e92001c1e5905f0626180c8b586830029001e000817b00060004002800720d217c43a480090b0a03b400686030bfe156c0c78181266900262f8874906160c9419581391016180c1a780270c86083c32080970c3e238a003c699000b000c0008749061600241068005000e39541e5905f062641641fd868102fe09a40fe86030b9a23fc0fa835500a60e047bd80b709c21b94005804300221dac6838cf90caa335a008c5831ae1002e3b3901b1e3a1da4668865519e5001e0009069000a002400180010e920c2c1e792f1001604d4191836b26aa18340248007043a3d7414581b323ca174c016859f0021001e00580010276000c3a4830b009200241e792f106460d9c1e38139025a001402593350a7e154400340498012002c1918001026a000c3a4830b00120f3c978935506d6196c898400b800600040048005009601240058587017203b2005c0030002002c3ac800900a2001410e85f50092012c35685bf0e920c2c24b806f0b16183439780130ec611ea028c001001617d42f580490006002400287490616161419f8010801701240018001001200143a4830b1eba002c00e85850bba0042024c00300120124028865b210d014600080030e9200940048005009616fa024c0010f6a17ac004822500064e54002804b0092000c00480010e92009435385cd0b81012e1e792f10e920c2c2f8817b0f6a1614076801100960c8c3018532809717c400585dd0039012604b80cd03d21ba2002c0030e921d340048001000600141e7906922e61b4453785eb017a4b14211401d831e002a002c01d0e920c2c8a38225044218e4a158173000a15643978031026a04a425a90a30bee120a00ec7490616461c25786d70da603b400e813906464bd499a836b0b1e4d5200ec5f10ea2002a006c0ed0be204ec1dc80da8013000c000830b0656002482f905907f606ac0d181a90c06296472a828111660d72004c00100060c2c19589eb0e92002400683cf0b6e47dc7ae86dd056e0c042f5828b04e2115c3e6400d80120004001830b065604e409a87490dae41a48fb86f114161a4436386e70e5d0026000800306160cac09689eb1f1a0024006906900920074025804d8c1216fa025c0071e3a150c823401d800241a4001830b065604e409a89eb1f1a1d2400e932b0d710126001800120d20024185832b025a27ac7c68049009618ac3b3901b1e3a1da43398cd08097000c18587490e5e14fc0009069001a0124004832b025a27ac7c6876720361da4303806c8093000c3a4800120d20024185832b027204d44f58f8d003a265435c401d8db21a9c21f8666801b0004001874920d245cc2f5833280130024000800306160cac3a489eb20d217c48b9812d064a0dc47c686030bfe0144315871b001a012402588cd10be216444191cf009a00747ef821e80a3003481180490096158442c91cf009a19cc00e404d9b62370c6ec8fd11ae9012e6c58d9917c2358464c80d91b3d01265af8b89171a3fc45b5400d8ed20c6435b87531172216c4368561111d00269cc8000800f50dc335806c800b1b4ca1582428003000c3a4830b001200041e5905f20b2202c990860905c1000600480030e920c2c003800110160d3c024800d064a088c002867d0e4100360038003001200040068a930a560124301830b0cfa237c03940498006001c000880b069e47b2006c30b142e14042cf868c800b19f446f40018012000c1858007000a000419185951fa500060028001044a002400386f70d42) (q (ReplayFast.packedGroup 6 0x13cc14682912116438c86181fd08aa0b7414290df0d5e0fe2022d0cf1cd201942658045011e20dc92b84a90096096c0388f7300b601cc03c90dd0912015a03ccf73007e418c1fb84f708b203d427484250e7215742be862d027e263c83381a31fb6222c81a81c50d1213b2039cf7300ca00c4086811902363f6c81a81c50d12438c1ef90dd07ee13dc22c84e9084a1ce420683f509d901c609681591fb601c486e8489003e16640a88031024a460c234407189d215f48f6815480c713e447490e2807f00fc734804189360014045403f80ea023201dc72b0e4e15dc255401f82464992002c06300e200fc831807b01ee3c4c044804121b601cc87080f71e26132c08090cf003e37f43c9885709e6438c3b18101219e01c403d803b007e418c395872721b20fc41ec8aab059200147ed8149152d01c602090db007e418c00f807321c20644038903500c6040407b90cf1e263e9402284cb1bfa02cc3c9885709e6438c3b190d907e20f6416089b319763df427b848b21b901c603181910082436c01f9063003e01cc87080e1020203dc8678f13099637f403c87910f261ffc42b84f321c61d8c86c83d92495010603d803b007e418c043801f00e64384070807d1cd2040407b90cf1e26023c516849321ba01ac27b809100e2024c7b981b5008201e4054878b010a21ec86c82c30105024e249804e80e300fc831807d1cd203dc78980910926040401d807b003e024c1ad80708127433c83190d907e24af2048c07b032202260ca848f2069021e0e181c121b20d6c7ed407d80ea018e01f803b00f61cac39382c9067500fe01d807b0e561c9c07f8e69007e436c1648fdb02b2187c7b98577092216f201fc03f206a034406988c31e2601cc87084cb011e03fc7348065019a2314867803b00f61cac393801f05923f6c0ac81c51ee61a24871876321b20b0403182950642422a031c07321c2132c00f808f00ca1a24871807b0e4e1cac1648fdb0072018c28c90dd288e437a01fc0d101a6230c789807321c2132c06688c5219e03fc734803b00f2228c3c588270c3e42fc11c85c7007d01e603d872b0e4e1cb4068828d0522021a01fc4a721bd00ee01f803b0b22437201dc07921b603dc789804500e64384265857d09d220d4422878d007500fe2ca857d00f2436c03990e11cd2164486e84e9106a1e3401f83f70342034c06880cd0676230c4628f130096132c04b407980e6438403e84f909ee01e48714087874a430a03ec07d0b2a01c67ed897500f60344734807102b23dcc08e805d0aee04fc0ec830d06160f4203ed0d9019a034c068808720c6231486782c100fa3c4c07f8e6900720194047857d00f6007c07085910b2a43747ed81c90f3e1e640ac883b00963dcc14381ff023a23dc86f4087810e25d4734407d81ee03e4734808720c500ee07b8f1301fe418c0728f7301c202ac01d8191032a171c0ad903480f701f486e80891e26024404990db00e643842658101219e007c04a90e309e6214c3c6807a812b01ac03990e109ee132c04a80ff20c60404867808f12361e2c03d40958ec64362049c97501230224789807321c201f486e801f01a603440668e69011a418c4628091012a027c04990da813f083406680d301a2418c46290cf00e6438401c801f07ee025c3c78793106e20b442b84e904621094279873909da41dc8424097819a034c06888c5219e187c01c80e1114602ac14682910322430c0f2940d25810256867908b007a49fc05640938922198c017409189860224789807321c2131c86f84cb21b64f4406680d301a2023483188c5026102360e580708077038407280ab09d600ea044c0f701f201c2043c59502ba3f6a042c3b107b2246c1f889b081071d8c8714071a0c601c4734407d81a616442448685225101de24485970b1a0dd201ece69009600f4845403b9ee601dc86f401f80fa11bc00f85910075007e871807321c213e403e846f01c2034c51694110b22436c86f846508ee02542628031003e39a4042810101ee499483190cf1e263f6c03d82c300ce07043e9407d88de01cc870842721ba11c49c590da80f702b492f908a80f301a486e40778322065481a811b0f6501ce0818e69020e418c038c33b02c616544c78f7280df418c734833b02c64a0c7b940618e7e0f443b24057801200ba026cb3f03aa2dfa025c04b1cb1010e1c58a56806b1aac000400d80021a9430a805700b600d4006804301a240049608131020a06d41d180ea8087003c0fe809b066e010c14193890dea0ed2021c1f50da20244389400d8be245cc9c4800d200100d630a80350f5a016c0fe804305064e2406e86d113b9010e1028027270d00d630a805b040a034480092c1004e509a015c6a5005d009e00791048043006c030401981a24c5a00bc749078e0012009c725004d000e00180098d4a0002001c0030026005c00489c4802f0dfc49a40098026000c0158371126a01bc1c28a6a8007002434c80090026000c34f803480130dc400b804326b647b402d822100120b4a00bc04300260dc400c8681006a16bc35585ab002e01dc02183710e9e0c2c1b5858f004201342c2845a802f010c1b8801300321a0401a85ab264201c436e8f5d002e4d6c0d99315056901c6943804c8087010c029c69f0001010e0218000809b0dc49ad4049844a4d6a021c04306e2) (ReplayFast.packedGroup 6 0x4018925d005e1c1c929861d0d561a7c895871100560b1491f801b02d200ec004801f070e009c0f9401f80021a94355802b005e0134525841f083a007c8348b5480134ff403f83791c8a39fc70e8e8d00de00240e082c301e2052427f867f073a1dda00dc03100021c1c91f869f058a497401792530c3a1aac89586a50056059401b803b083e3d8400d403b80a21eaa00dcb11003630fc03f8008806f304c62c8b1903aa0dfc1c3403180021a9434f86ab005600bc01b912b0076000c162923f007a180c2d58041046600c40ab801b1d42079420d90690bdd010600086ab123100f600086ab1232000401586ab006e1a7c895803b000648fc017803d007f187c0ab403d8b7a007c0f2815680771a1c027842a807301dc8944007861a46044918409000d00de00086ab0d4a1cfc01b86870aee10f41019069007500de00180010d4a1aac4ba923f007210f401086db001a00da01cc9750aee00da01ac69f00670e2c019402b8d5600aa018c075125500b62dc8440804f0584497401f8892009c05d401d87161d0c185820314060ca200dc003181a0dfc58840138006302c1bf8b0e801f46049c391a50236004a003c9ff2005001600f8b6500022f6400380030e860c2c1c583250092087400282ab06021a7c355808b0e121c446c78033003a348c1b5807f0b3200264df8e92800f30ec5b2805326e6001c000838f019e00c2003c0010d3e363c0048d8d003e2f64016801a800b014c003800f005a000c00080350716001201ac00103f600a2003c00f005a08b4003838b0001001e00086ab000600043a1925f1b1e2d9469185bd00fe1a9400389bf1d261c1c08a805f06161f92003c5990b1a001c469402d99ba30ec016899d26e6005c002400f806a003a018c3790009007e000801f19ba00be355800e803f0f4c78e8b6505d2007c61d802d051a1a9434f8d8d1b1e4dcc1099039206d00b61b98b64803f40bc5b282e90e86000c352869f07160c2c6c68d8f0d56084c9b18d2310fa221c43287e304c208b41b581410b2a01546bf401b8c5a006c6488b6519ba3c7417a86dd18760dcc1d981770dca477c03082f905b60aca00dd181002f1d5c0004013827e016c8c0400d80ba1f62002c01321c2125c01f9063002643843148005001e0792002c0170322001478980411cd200e4071801321c200fc83187070e22438c86782c3001a02a43c887ff05e60f4c929400d851a0a4414a90c3001a422a002c03f20c600140d880131e72438200bc013092e4382002c01321c200fc83180050c52078a009c013002e00fc83180050c4a078a009c0170026437427b802d0a2a00fc8318005003e18440f0802f006239a421380c30036001400b803f20c6078401880c3018e0f4c016802f00264374146875b0fce0ab4867804b05de00f2018c01f0c22005c00990dd09ee00b428a803f20c600bc734842701de00c400dd20103de3fac7b984c3003601640ac851f21b63f6c42a83f704ed00c60168017005e39a407783d30026437427b806b0fce1d6c84582a7055a00c2017c7a122ba1de200fc03f20c600140f18017805a00fc8318005035a3dcc00f8e6902b23f6c01781e90b2a005c91f4031a19e012c9ef90c2805f00fc30f9062803f485c0164013805a485c016803f20c6004c7b99201035a052c0029052802739a402290db02b23f6c2cc801f02a200c42448155002611dc2349103005d0116016803f20c601147b981591fb6166400f847f02aa004c8c18cce808b16040a5402d80ae00fc8319307007e418c02290db00ae00b47ed89751cd205647b9927b0aee0174023862511b21d6c09f8f870cca0aac076404780ae00fc831802d1fb6001402290db12ea39a40ac8f7324f643640e480671e26078c0c881a3206a044c074808f000a28b486e84f71c16430c168868f008e438c86f82cf0fa648da016c057008a436c01f9063000a16544c7815502a24f64031802d0b82170c2f687491fea0f9c0dd81e0805b0544018801b02aa1d540168485103619642da844280c7011424890da80af001402290db055e14540328fdb00ae11bc2138405003e166423481550026460a02bc06303223c4c002804521b60abc7348039219e015c845804b25f249fc6fd405780d2018c02290db00ae437c04e840700be198c129814e80af018c0c88f13000a011486d82af1cd200e426384f500ad01a60328fdb00c606447898005008a436c1578e69007214544c78119250601742be859b0b32163c9ad917b21ba109c4728e3121bd01960318191000a011486d82af1cd200fc83181591ee6068c81a81c50aee3c4c73480390a2a124403290dd084e13dc038843d0986015a032ce6900ca433c04780690a4a438c845804b27c501c68678f130cc6197c845804b05721392031c04521b61244002803f20c6003c0f0405781d240f40554045800a01142378477011639a2022cf130996106428a803f20c60104022806324f6015a031c03f20c6018c26580e900e2064481e8dfc80e300fc831927b21b2018c7348065099603a4503852110a201c403180e9011e22f403990e3059e21ec0e481c71fb640d42fe8edc80e718949574071807e4b0c8314057a1b2026404d809d219640d486182fd072a2662022c0411cd23c4c8678057105a010473490cf1e26011402bc4cb0f1e211c42a88a3015a))) (q (ReplayFast.packedGroup 4 0x24b40004007800a41a400086ab0d4a020421e80090a2a1a7c01585af006644a40aa803e800b0004352869f0032003401a82c50042000439f86ab0d4a0064003802f002a00142bb801a800b000400c800f005e0014008804b00d9003600086ab0d4a006401785af0b56003200cc0090a2a0004015802f003a10ac0018018803b000434f86ab005e44a4306859908ce16bc2d5801c801f000434f86ab005e157400791290c1a166423385af003b25240e9400f8aba000435286ab0e7e003c00f801d0b5e00860aa802d0c3e0592008c0090a2a000439f802f0d561a94003801f002a04c421e81a714063d7400884e2803f0c2c1018a030085007600086ab0aba00bc352800f001b10f436d8021087a0004006801d003748fc0e940158e12477c16a8060801f0054000869f00121454015842b00060b142ae86a5001e16bc0aa823306fe2c6458d80251625006691f87db02ad0056000869f00121454015842b00060b142ae86a5005e003c21580030b5e05541198c13182a0094607400f80021a7c0048515005610ac00182c50d4a1aac01781e50b7a008c3068a4b022a1c248ef860924660c3400a800b001d002601880010e0e1874352869f0d561cfc017925324ba006c91f8009000e018400c90690696059200dc30b0066162c2ca81be8013) (q (ReplayFast.packedGroup 2 0xc185836b08561664019400780021a9439f802f001a183491f8007002a4e1c8c0800b0b16016c99a4007800a41a4000802f001a182400485150262433430680070d561a94040843d0d3e00ac007815700720044025832102c9004621e81f10075003e0f480f9225610ac11983e5002500360028081000e) (ReplayFast.packedGroup 1 0x2e0004355891900021a7c0018029058a07ec9ad4003800a41a400086ab0d4a020421e80090a2a1a7c015873f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38832 : (runProg 6 (evenMask 217) (s38832,get4 s38832 0) p38832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  intro h12 h64 h76 h79 h84 h90 h94 h108 h111 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38832 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,Z7259,(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z4528,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1674 1),Z5419,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u111 Z2432 111),Z6737,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨Z164,Z3778,Z7473,Z164⟩,⟨Z1067,(R Z4910 u84 84),Z1067,Z1067⟩,⟨(R u116 Z1847 116),Z5526,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2645 116),Z6831,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4100,Z7661,(R u71 Z366 71)⟩,⟨(R u120 Z1224 120),(R Z5066 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2007 71),Z5636,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2866 127),Z6939,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z632,Z4340,Z632,Z632⟩,⟨Z1412,(R Z5173 u84 84),Z1412,Z1412⟩,⟨Z2209,Z5755,Z2209,Z2209⟩,⟨Z3351,Z7112,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3611,Z7299,(R u65 Z24 65)⟩,⟨(R u90 Z899 90),Z4570,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1729,Z5446,Z1729,Z1729⟩,⟨(R u111 Z2489 111),Z6756,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨Z261,Z3823,Z7511,Z261⟩,⟨Z1106,Z4964,Z1106,Z1106⟩,⟨Z1877,Z5557,Z1877,Z1877⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6858,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4148 u84 84),Z7748,(R u65 Z424 65)⟩,⟨(R u90 Z1322 90),(R Z5103 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2053 u56 56),Z5664,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6977,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4396,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1484,Z5227,Z1484,Z1484⟩,⟨(R u111 Z2232 111),Z5790,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3417,Z7162,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3658,Z7338,(R u1 Z40 1)⟩,⟨Z961,Z4626,Z961,Z961⟩,⟨Z1761,Z5469,Z1761,Z1761⟩,⟨(R u121 Z2547 121),Z6781,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z298,Z3863,Z7567,Z298⟩,⟨(R u7 Z1137 7),Z4997,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1923,Z5590,Z1923,Z1923⟩,⟨Z2758,Z6892,Z2758,Z2758⟩⟩,⟨⟨Z493,Z4196,Z493,Z493⟩,⟨Z1362,(R Z5123 u84 84),Z1362,Z1362⟩,⟨(R u57 Z2086 57),Z5685,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),Z7041,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4444,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1580,Z5251,Z1580,Z1580⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5823,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3454,Z7195,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z87,Z3713,Z7412,Z87⟩,⟨(R Z992 u52 52),Z4674,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1799,Z5494,Z1799,Z1799⟩,⟨(R u116 Z2599 116),Z6800,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z334,Z4064,Z7592,Z334⟩,⟨(R u71 Z1174 71),Z5036,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1966,Z5612,Z1966,Z1966⟩,⟨(R u126 Z2816 126),Z6912,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u12 Z554 12),Z4232,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1386,(R Z5148 u84 84),Z1386,Z1386⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5715,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7070,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4486,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R Z1627 u30 30),Z5275,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2339,Z6715,Z2339,Z2339⟩,⟨Z3512,Z7221,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,Z7267,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z4536,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z5431,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6741,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3784,Z7490,(R (R Z191 u76 76) u84 84)⟩,⟨Z1074,(R Z4917 u84 84),Z1074,Z1074⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5535,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2649 116),Z6839,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4114,Z7677,(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R Z5088 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2016 71),Z5643,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6949,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R Z647 u79 79),Z4348,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u90 Z1421 90),(R Z5181 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5764,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3359,Z7129,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z7308,(R u65 Z28 65)⟩,⟨(R u90 Z910 90),Z4584,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1740,Z5450,Z1740,Z1740⟩,⟨(R u108 Z2498 108),Z6763,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z268,Z3833,Z7515,Z268⟩,⟨Z1114,Z4979,Z1114,Z1114⟩,⟨Z1894,Z5566,Z1894,Z1894⟩,⟨(R u116 Z2706 116),Z6868,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4156 u84 84),Z7770,(R u65 Z431 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5107 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u120 Z2062 120),Z5668,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2961 121),Z6993,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z683,Z4408,Z683,Z683⟩,⟨(R (R Z1496 u94 94) u125 125),Z5233,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 Z2270 108),Z5796,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3427,Z7176,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,Z7356,(R u1 Z44 1)⟩,⟨(R Z968 u84 84),Z4631,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1765,Z5475,Z1765,Z1765⟩,⟨Z2556,Z6785,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z315 7),Z3881,Z7572,(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z5005,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1931,Z5594,Z1931,Z1931⟩,⟨(R Z2767 u125 125),Z6896,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u12 Z503 12),Z4208,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1366,(R Z5129 u84 84),Z1366,Z1366⟩,⟨(R u121 Z2112 121),Z5691,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7046,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4451,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1588 127),Z5256,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2313,Z5833,Z2313,Z2313⟩,⟨Z3469,Z7203,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3719,Z7438,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z4686,Z1023,Z1023⟩,⟨Z1815,Z5501,Z1815,Z1815⟩,⟨Z2613,Z6808,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),Z4074,Z7605,(R u7 Z338 7)⟩,⟨Z1193,Z5042,Z1193,Z1193⟩,⟨Z1972,Z5618,Z1972,Z1972⟩,⟨(R (R Z2849 u56 56) u63 63),Z6920,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u12 Z563 12),Z4240,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1390,(R Z5153 u84 84),Z1390,Z1390⟩,⟨(R u108 Z2164 108),Z5730,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7075,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4494,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1649,Z5285,Z1649,Z1649⟩,⟨(R u126 Z2382 126),Z6719,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3521,Z7231,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,Z7282,(R u1 Z16 1)⟩,⟨Z876,Z4554,Z876,Z876⟩,⟨(R u65 Z1701 65),Z5436,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,Z6748,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3801,Z7494,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z4927,Z1079,Z1079⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5544,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2656,Z6843,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z392 1),(R Z4131 u84 84),Z7707,(R u1 Z392 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5092 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u71 Z2022 71),Z5654,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6959,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z652,Z4362,Z652,Z652⟩,⟨(R (R Z1445 u76 76) u84 84),Z5210,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u111 (R u108 Z2220 108) 111),Z5770,(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,⟨Z3378,Z7139,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7314,(R u65 Z32 65)⟩,⟨Z921,Z4596,Z921,Z921⟩,⟨Z1752,Z5457,Z1752,Z1752⟩,⟨(R u57 Z2518 57),Z6767,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z287,Z3840,Z7523,Z287⟩,⟨(R Z1123 u94 94),Z4987,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1905,Z5572,Z1905,Z1905⟩,⟨Z2731,Z6884,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z453 12),(R Z4164 u84 84),Z7803,(R u12 Z453 12)⟩,⟨Z1346,(R Z5113 u84 84),Z1346,Z1346⟩,⟨Z2069,Z5674,Z2069,Z2069⟩,⟨Z3018,Z7011,Z3018,Z3018⟩⟩,⟨⟨Z693,Z4423,Z693,Z693⟩,⟨Z1553,Z5239,Z1553,Z1553⟩,⟨(R u108 Z2276 108),Z5805,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3439,Z7181,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,Z7372,(R u65 Z64 65)⟩,⟨Z973,Z4650,Z973,Z973⟩,⟨Z1773,Z5481,Z1773,Z1773⟩,⟨(R (R Z2584 u52 52) u58 58),Z6792,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3903 u84 84),Z7580,(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z5014,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5601,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6903,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4216,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1373,(R Z5133 u84 84),Z1373,Z1373⟩,⟨(R u121 Z2121 121),Z5698,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,Z7055,Z3071,Z3071⟩⟩,⟨⟨Z774,Z4464,Z774,Z774⟩,⟨(R Z1600 u79 79),Z5264,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5843,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3496,Z7207,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3738,Z7447,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z4702,Z1044,Z1044⟩,⟨Z1819,Z5515,Z1819,Z1819⟩,⟨Z2633,Z6813,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z342 7),Z4084,Z7613,(R u7 Z342 7)⟩,⟨(R Z1205 u56 56),Z5049,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1976,Z5623,Z1976,Z1976⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6924,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨Z599,Z4318,Z599,Z599⟩,⟨Z1394,(R Z5159 u84 84),Z1394,Z1394⟩,⟨Z2171,Z5736,Z2171,Z2171⟩,⟨Z3319,Z7090,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z823 1),Z4508,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1657 u128 128),Z5293,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 Z2390 126),Z6724,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3528,Z7243,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,Z7295,(R u65 Z20 65)⟩,⟨Z887,Z4562,Z887,Z887⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨(R u111 Z2482 111),Z6752,(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3808,Z7502,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4954,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u116 Z1863 116),Z5549,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6850,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4142 u84 84),Z7735,(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5096 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2035,Z5658,Z2035,Z2035⟩,⟨(R u57 Z2941 57),Z6971,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z663,Z4380,Z663,Z663⟩,⟨(R (R Z1469 u30 30) u61 61),Z5220,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2224 108),Z5777,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3385,Z7151,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z7332,(R u1 Z36 1)⟩,⟨Z940,Z4608,Z940,Z940⟩,⟨Z1757,Z5465,Z1757,Z1757⟩,⟨(R u121 Z2538 121),Z6773,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z294,Z3859,Z7540,Z294⟩,⟨(R Z1128 u94 94),Z4993,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1919,Z5582,Z1919,Z1919⟩,⟨(R (R Z2743 u54 54) u61 61),Z6888,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4172 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1355,(R Z5118 u84 84),Z1355,Z1355⟩,⟨(R u120 Z2075 120),Z5680,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3032 57),Z7026,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4430,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1574,Z5247,Z1574,Z1574⟩,⟨(R u108 Z2285 108),Z5817,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3446,Z7190,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,Z7399,(R u65 Z68 65)⟩,⟨Z981,Z4658,Z981,Z981⟩,⟨Z1788,Z5488,Z1788,Z1788⟩,⟨(R u116 Z2589 116),Z6796,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3955,Z7588,(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z5023,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1956,Z5608,Z1956,Z1956⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6907,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u12 Z548 12),Z4224,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1378,(R Z5140 u84 84),Z1378,Z1378⟩,⟨(R u121 Z2128 121),Z5709,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),Z7060,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z798,Z4476,Z798,Z798⟩,⟨Z1614,Z5270,Z1614,Z1614⟩,⟨Z2330,Z5858,Z2330,Z2330⟩,⟨Z3503,Z7215,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3760,Z7461,(R u12 Z156 12)⟩,⟨Z1051,Z4716,Z1051,Z1051⟩,⟨(R (R Z1842 u44 44) u52 52),Z5522,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 Z2640 116),Z6821,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4092,Z7637,(R u71 Z362 71)⟩,⟨(R u120 Z1212 120),(R Z5061 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1987 7),Z5630,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6934,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z620,Z4328,Z620,Z620⟩,⟨(R u12 Z1402 12),(R Z5166 u84 84),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2180,Z5745,Z2180,Z2180⟩,⟨Z3328,Z7101,Z3328,Z3328⟩⟩,⟨⟨Z833,Z4520,Z833,Z833⟩,⟨(R u1 Z1666 1),Z5303,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2396,Z6732,Z2396,Z2396⟩,⟨Z3546,Z7251,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,Z7260,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4530,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1675 1),Z5424,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z6738,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3780,Z7474,(R (R Z188 u76 76) u84 84)⟩,⟨Z1070,(R Z4912 u84 84),Z1070,Z1070⟩,⟨Z1848,Z5527,Z1848,Z1848⟩,⟨(R u116 Z2646 116),Z6832,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4103,Z7662,(R u71 Z367 71)⟩,⟨(R u120 Z1228 120),(R Z5068 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u71 Z2010 71),Z5638,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6940,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z635,Z4342,Z635,Z635⟩,⟨(R u12 Z1413 12),(R Z5174 u84 84),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R (R Z2210 u44 44) u47 47),Z5757,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3352,Z7120,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,Z7300,(R u65 Z25 65)⟩,⟨(R u90 Z907 90),Z4571,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1734,Z5447,Z1734,Z1734⟩,⟨(R u108 Z2491 108),Z6757,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨Z263,Z3824,Z7512,Z263⟩,⟨Z1108,Z4972,Z1108,Z1108⟩,⟨Z1879,Z5559,Z1879,Z1879⟩,⟨(R u116 Z2700 116),Z6862,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4150 u84 84),Z7749,(R u65 Z427 65)⟩,⟨(R u90 Z1328 90),(R Z5104 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2054 u56 56),Z5665,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2955 121),Z6982,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z679,Z4400,Z679,Z679⟩,⟨Z1487,Z5228,Z1487,Z1487⟩,⟨(R u111 Z2233 111),Z5791,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3422,Z7173,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,Z7342,(R u1 Z41 1)⟩,⟨(R Z964 u84 84),Z4627,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1762,Z5471,Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z6782,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3866,Z7568,(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z4998,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1924,Z5591,Z1924,Z1924⟩,⟨Z2761,Z6893,Z2761,Z2761⟩⟩,⟨⟨(R u12 Z496 12),Z4200,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1363,(R Z5125 u84 84),Z1363,Z1363⟩,⟨(R u57 Z2089 57),Z5687,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),Z7042,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4446,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1583 127),Z5252,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5826,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3455,Z7196,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3715,Z7413,Z88⟩,⟨(R Z994 u52 52),Z4675,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1805,Z5495,Z1805,Z1805⟩,⟨(R u116 Z2602 116),Z6801,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4068,Z7596,(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),Z5037,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1968,Z5613,Z1968,Z1968⟩,⟨(R u126 Z2818 126),Z6917,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u12 Z557 12),Z4234,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1387,(R Z5149 u84 84),Z1387,Z1387⟩,⟨(R (R Z2161 u46 46) u58 58),Z5717,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7072,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4488,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1637,Z5277,Z1637,Z1637⟩,⟨(R Z2346 u125 125),Z6716,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3515,Z7222,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3579,Z7272,(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z4540,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),Z5432,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6742,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3786,Z7491,(R (R Z192 u76 76) u84 84)⟩,⟨Z1075,(R Z4919 u84 84),Z1075,Z1075⟩,⟨(R u108 Z1853 108),Z5536,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2651,Z6840,Z2651,Z2651⟩⟩,⟨⟨Z386,Z4116,Z7691,Z386⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5089 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5645,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6950,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R Z649 u79 79),Z4350,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u90 Z1424 90),(R Z5185 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u111 (R u108 Z2216 108) 111),Z5766,(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,⟨Z3372,Z7130,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7309,(R u65 Z29 65)⟩,⟨(R Z913 u84 84),Z4590,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1743,Z5452,Z1743,Z1743⟩,⟨Z2507,Z6764,Z2507,Z2507⟩⟩,⟨⟨Z269,Z3835,Z7516,Z269⟩,⟨Z1115,Z4982,Z1115,Z1115⟩,⟨Z1897,Z5567,Z1897,Z1897⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6869,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z436,(R Z4158 u84 84),Z7776,Z436⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5108 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u120 Z2064 120),Z5670,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2962 121),Z6995,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z685,Z4414,Z685,Z685⟩,⟨(R (R Z1497 u94 94) u125 125),Z5235,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 Z2271 108),Z5800,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3428,Z7177,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,Z7357,(R u1 Z45 1)⟩,⟨Z969,Z4636,Z969,Z969⟩,⟨Z1767,Z5476,Z1767,Z1767⟩,⟨Z2560,Z6786,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z317 7),Z3898,Z7573,(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5006,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1937,Z5596,Z1937,Z1937⟩,⟨(R Z2769 u125 125),Z6900,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z519,Z4210,Z519,Z519⟩,⟨Z1369,(R Z5130 u84 84),Z1369,Z1369⟩,⟨(R u121 Z2115 121),Z5693,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),Z7047,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z758,Z4454,Z758,Z758⟩,⟨(R u127 Z1592 127),Z5258,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5838,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3477,Z7204,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3733,Z7444,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,Z4688,Z1025,Z1025⟩,⟨Z1816,Z5504,Z1816,Z1816⟩,⟨Z2626,Z6810,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z339 7),Z4076,Z7606,(R u7 Z339 7)⟩,⟨Z1194,Z5043,Z1194,Z1194⟩,⟨Z1973,Z5619,Z1973,Z1973⟩,⟨(R (R Z2850 u56 56) u63 63),Z6921,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R (R u12 Z569 12) u44 44),Z4246,(R (R u12 Z569 12) u44 44),(R (R u12 Z569 12) u44 44)⟩,⟨Z1391,(R Z5155 u84 84),Z1391,Z1391⟩,⟨(R u108 Z2166 108),Z5732,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7076,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z811,Z4495,Z811,Z811⟩,⟨(R (R Z1654 u94 94) u128 128),Z5288,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2384 126),Z6720,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3522,Z7232,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3593,Z7286,(R u1 Z17 1)⟩,⟨Z877,Z4556,Z877,Z877⟩,⟨(R u65 Z1703 65),Z5437,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2474 64),Z6749,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3803,Z7495,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z4931,Z1082,Z1082⟩,⟨(R u108 Z1859 108),Z5545,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2657,Z6847,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z398 1),(R Z4132 u84 84),Z7712,(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R Z5093 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5655,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6961,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z653,Z4364,Z653,Z653⟩,⟨Z1447,Z5212,Z1447,Z1447⟩,⟨(R u111 (R u108 Z2221 108) 111),Z5772,(R u111 (R u108 Z2221 108) 111),(R u111 (R u108 Z2221 108) 111)⟩,⟨Z3380,Z7145,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,Z7320,(R u65 Z33 65)⟩,⟨Z922,Z4598,Z922,Z922⟩,⟨Z1753,Z5458,Z1753,Z1753⟩,⟨(R u57 Z2521 57),Z6770,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z288,Z3841,Z7525,Z288⟩,⟨(R Z1124 u94 94),Z4989,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1908,Z5573,Z1908,Z1908⟩,⟨Z2735,Z6885,Z2735,Z2735⟩⟩,⟨⟨(R Z465 u26 26),(R Z4166 u84 84),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1347,(R Z5115 u84 84),Z1347,Z1347⟩,⟨(R u120 Z2070 120),Z5675,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3020 57),Z7016,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z696,Z4425,Z696,Z696⟩,⟨Z1554,Z5240,Z1554,Z1554⟩,⟨(R u108 Z2279 108),Z5807,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3441,Z7182,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,Z7377,(R u65 Z65 65)⟩,⟨Z975,Z4652,Z975,Z975⟩,⟨Z1777,Z5482,Z1777,Z1777⟩,⟨(R (R Z2585 u54 54) u58 58),Z6793,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3918,Z7581,(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z5015,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1951,Z5602,Z1951,Z1951⟩,⟨(R u126 Z2803 126),Z6904,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z543 u76 76),Z4218,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1375,(R Z5134 u84 84),Z1375,Z1375⟩,⟨(R u121 Z2123 121),Z5700,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3095 u44 44) u52 52) u58 58),Z7056,(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R (R Z3095 u44 44) u52 52) u58 58)⟩⟩,⟨⟨(R u12 Z776 12),Z4470,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1606,Z5266,Z1606,Z1606⟩,⟨(R (R Z2321 u47 47) u61 61),Z5845,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3498,Z7208,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3739,Z7448,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z4703,Z1046,Z1046⟩,⟨Z1822,Z5517,Z1822,Z1822⟩,⟨(R Z2634 u52 52),Z6817,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4086,Z7618,(R u7 Z343 7)⟩,⟨(R Z1206 u56 56),Z5052,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1977,Z5625,Z1977,Z1977⟩,⟨(R u120 Z2854 120),Z6925,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z602,Z4322,Z602,Z602⟩,⟨Z1399,(R Z5161 u84 84),Z1399,Z1399⟩,⟨(R u108 Z2173 108),Z5738,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3321,Z7097,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z825 1),Z4514,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5294,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 Z2391 126),Z6725,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3531,Z7248,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3608,Z7296,(R u65 Z21 65)⟩,⟨(R Z888 u26 26),Z4564,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1723,Z5443,Z1723,Z1723⟩,⟨(R u111 Z2484 111),Z6753,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3809,Z7503,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4959,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5551,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2694 116),Z6851,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4143 u84 84),Z7741,(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5097 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2041,Z5659,Z2041,Z2041⟩,⟨(R u57 Z2945 57),Z6972,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4384,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5223,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2225 108),Z5779,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3386,Z7152,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,Z7333,(R u1 Z37 1)⟩,⟨Z942,Z4614,Z942,Z942⟩,⟨Z1758,Z5466,Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6774,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z295,Z3860,Z7541,Z295⟩,⟨Z1129,Z4994,Z1129,Z1129⟩,⟨Z1920,Z5587,Z1920,Z1920⟩,⟨(R (R Z2744 u54 54) u61 61),Z6889,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4176 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1358,(R Z5119 u84 84),Z1358,Z1358⟩,⟨(R u120 Z2076 120),Z5681,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3033 57),Z7037,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4434,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1577 u63 63),Z5248,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u108 Z2289 108),Z5818,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3447,Z7192,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,Z7400,(R u65 Z69 65)⟩,⟨Z982,Z4660,Z982,Z982⟩,⟨Z1790,Z5489,Z1790,Z1790⟩,⟨(R u116 Z2590 116),Z6797,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4052 u84 84),Z7589,(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z5027,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1957,Z5609,Z1957,Z1957⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6909,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u12 Z549 12),Z4226,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1379,(R Z5141 u84 84),Z1379,Z1379⟩,⟨Z2131,Z5710,Z2131,Z2131⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7061,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z799,Z4478,Z799,Z799⟩,⟨(R u64 Z1615 64),Z5271,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u111 Z2332 111),Z5864,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3505,Z7217,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3763,Z7463,(R u12 Z158 12)⟩,⟨Z1053,(R Z4906 u84 84),Z1053,Z1053⟩,⟨(R (R Z1843 u44 44) u52 52),Z5523,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2642 116),Z6822,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4094,Z7644,(R u71 Z363 71)⟩,⟨(R u120 Z1217 120),(R Z5062 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u7 Z1990 7),Z5632,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6936,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z621,Z4330,Z621,Z621⟩,⟨Z1403,(R Z5168 u84 84),Z1403,Z1403⟩,⟨(R Z2187 u122 122),Z5748,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3337,Z7102,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),Z4522,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1668 1),Z5305,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u111 Z2428 111),Z6733,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3547,Z7252,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,Z7265,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z4532,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5427,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6739,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩⟩,⟨⟨(R Z189 u76 76),Z3782,Z7478,(R Z189 u76 76)⟩,⟨Z1072,(R Z4914 u84 84),Z1072,Z1072⟩,⟨(R u108 Z1849 108),Z5528,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2647 116),Z6833,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4104,Z7667,(R u71 Z368 71)⟩,⟨(R Z1229 u84 84),(R Z5069 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5639,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u120 Z2908 120),Z6947,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z644,Z4344,Z644,Z644⟩,⟨(R u12 Z1414 12),(R Z5176 u84 84),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5759,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3353,Z7121,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,Z7301,(R u65 Z26 65)⟩,⟨(R u90 Z908 90),Z4576,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1735,Z5448,Z1735,Z1735⟩,⟨(R u108 Z2493 108),Z6758,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨Z266,Z3825,Z7513,Z266⟩,⟨Z1109,Z4973,Z1109,Z1109⟩,⟨Z1888,Z5560,Z1888,Z1888⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6863,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4152 u84 84),Z7754,(R u65 Z428 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5105 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2057,Z5666,Z2057,Z2057⟩,⟨(R u121 Z2956 121),Z6983,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z680,Z4403,Z680,Z680⟩,⟨Z1490,Z5229,Z1490,Z1490⟩,⟨(R u111 Z2234 111),Z5792,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3424,Z7174,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,Z7347,(R u1 Z42 1)⟩,⟨(R Z966 u84 84),Z4628,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1763,Z5473,Z1763,Z1763⟩,⟨(R u121 Z2550 121),Z6783,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3868,Z7569,(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),Z5000,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1925,Z5592,Z1925,Z1925⟩,⟨Z2764,Z6894,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z499 12),Z4204,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1364,(R Z5127 u84 84),Z1364,Z1364⟩,⟨(R u57 Z2095 57),Z5688,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7043,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4448,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1584,Z5253,Z1584,Z1584⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5828,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3456,Z7197,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3716,Z7417,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z995 u52 52),Z4676,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1813,Z5497,Z1813,Z1813⟩,⟨Z2605,Z6806,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z336 7),Z4070,Z7599,(R u7 Z336 7)⟩,⟨Z1182,Z5038,Z1182,Z1182⟩,⟨Z1969,Z5615,Z1969,Z1969⟩,⟨Z2825,Z6918,Z2825,Z2825⟩⟩,⟨⟨(R u12 Z558 12),Z4235,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1388,(R Z5150 u84 84),Z1388,Z1388⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5723,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7073,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4490,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1638,Z5278,Z1638,Z1638⟩,⟨(R u126 Z2377 126),Z6717,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3517,Z7227,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,Z7273,(R u1 Z14 1)⟩,⟨Z864,Z4546,Z864,Z864⟩,⟨(R u65 Z1698 65),Z5433,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6743,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩⟩,⟨⟨Z194,Z3789,Z7492,Z194⟩,⟨Z1076,Z4925,Z1076,Z1076⟩,⟨(R u116 Z1854 116),Z5538,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2652,Z6841,Z2652,Z2652⟩⟩,⟨⟨Z387,(R Z4124 u84 84),Z7699,Z387⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5090 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u71 Z2019 71),Z5648,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6951,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z650,Z4354,Z650,Z650⟩,⟨Z1427,(R Z5188 u84 84),Z1427,Z1427⟩,⟨(R u108 Z2217 108),Z5768,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3373,Z7131,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7310,(R u65 Z30 65)⟩,⟨Z917,Z4592,Z917,Z917⟩,⟨Z1744,Z5454,Z1744,Z1744⟩,⟨(R u57 Z2509 57),Z6765,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z270,Z3837,Z7521,Z270⟩,⟨Z1118,Z4984,Z1118,Z1118⟩,⟨Z1902,Z5568,Z1902,Z1902⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6873,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z440,(R Z4160 u84 84),Z7782,Z440⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5109 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2067,Z5672,Z2067,Z2067⟩,⟨(R u121 Z2963 121),Z6996,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z689,Z4416,Z689,Z689⟩,⟨(R (R Z1498 u94 94) u125 125),Z5236,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2273 108),Z5802,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3434,Z7178,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,Z7364,(R u65 Z62 65)⟩,⟨Z971,Z4642,Z971,Z971⟩,⟨Z1770,Z5477,Z1770,Z1770⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6787,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z3899,Z7577,(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5008,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5598,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2770 u125 125),Z6901,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z535,Z4212,Z535,Z535⟩,⟨Z1370,(R Z5131 u84 84),Z1370,Z1370⟩,⟨(R u121 Z2117 121),Z5694,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),Z7048,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z770 12),Z4456,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u127 Z1594 127),Z5260,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z5839,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3491,Z7205,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3735,Z7445,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1028,Z4695,Z1028,Z1028⟩,⟨Z1817,Z5509,Z1817,Z1817⟩,⟨Z2629,Z6811,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z340 7),Z4078,Z7607,(R u7 Z340 7)⟩,⟨Z1199,Z5045,Z1199,Z1199⟩,⟨Z1974,Z5620,Z1974,Z1974⟩,⟨(R Z2851 u63 63),Z6922,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R u12 Z570 12) u44 44),Z4248,(R (R u12 Z570 12) u44 44),(R (R u12 Z570 12) u44 44)⟩,⟨Z1392,(R Z5157 u84 84),Z1392,Z1392⟩,⟨Z2167,Z5733,Z2167,Z2167⟩,⟨Z3317,Z7077,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),Z4500,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5290,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2386 126),Z6721,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,Z7241,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,Z7293,(R u1 Z18 1)⟩,⟨Z883,Z4558,Z883,Z883⟩,⟨(R u65 Z1704 65),Z5438,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2476 u44 44) u46 46) u47 47),Z6750,(R (R (R Z2476 u44 44) u46 46) u47 47),(R (R (R Z2476 u44 44) u46 46) u47 47)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3805,Z7496,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z4935,Z1088,Z1088⟩,⟨(R u116 Z1860 116),Z5546,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2659,Z6848,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z401 1),(R Z4136 u84 84),Z7713,(R u1 Z401 1)⟩,⟨(R u121 Z1276 121),(R Z5094 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2030,Z5656,Z2030,Z2030⟩,⟨(R u57 Z2939 57),Z6963,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z654,Z4372,Z654,Z654⟩,⟨Z1461,Z5214,Z1461,Z1461⟩,⟨(R u111 (R u108 Z2222 108) 111),Z5774,(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,⟨Z3382,Z7146,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7322,(R u65 Z34 65)⟩,⟨Z926,Z4602,Z926,Z926⟩,⟨Z1755,Z5460,Z1755,Z1755⟩,⟨(R u57 Z2522 57),Z6771,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z289,Z3854,Z7530,Z289⟩,⟨(R Z1126 u94 94),Z4991,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1909,Z5575,Z1909,Z1909⟩,⟨(R (R Z2740 u54 54) u61 61),Z6886,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4168 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1349,(R Z5116 u84 84),Z1349,Z1349⟩,⟨(R u120 Z2072 120),Z5676,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3021 57),Z7017,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4426,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1564,Z5241,Z1564,Z1564⟩,⟨(R u108 Z2280 108),Z5809,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3443,Z7188,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,Z7383,(R u65 Z66 65)⟩,⟨Z976,Z4654,Z976,Z976⟩,⟨Z1779,Z5484,Z1779,Z1779⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6794,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),Z3939,Z7582,(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),Z5017,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1952,Z5604,Z1952,Z1952⟩,⟨(R u126 Z2806 126),Z6905,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4220,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1376,(R Z5138 u84 84),Z1376,Z1376⟩,⟨(R u121 Z2125 121),Z5703,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7058,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u12 Z777 12),Z4472,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1611,Z5268,Z1611,Z1611⟩,⟨(R u111 Z2323 111),Z5848,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3500,Z7209,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3741,Z7452,Z141⟩,⟨Z1047,Z4704,Z1047,Z1047⟩,⟨Z1825,Z5519,Z1825,Z1825⟩,⟨(R Z2635 u52 52),Z6818,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4088,Z7622,(R u7 Z344 7)⟩,⟨(R Z1207 u56 56),(R Z5058 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u7 Z1981 7),Z5626,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2855 120),Z6926,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z609,Z4324,Z609,Z609⟩,⟨(R u12 Z1400 12),(R Z5163 u84 84),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u108 Z2175 108),Z5741,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3325,Z7099,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z827 1),Z4516,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1659,Z5296,Z1659,Z1659⟩,⟨(R u126 Z2393 126),Z6726,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3534,Z7249,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3609,Z7297,(R u65 Z22 65)⟩,⟨(R u90 Z895 90),Z4566,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1724,Z5444,Z1724,Z1724⟩,⟨(R u111 (R u108 Z2485 108) 111),Z6754,(R u111 (R u108 Z2485 108) 111),(R u111 (R u108 Z2485 108) 111)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3818,Z7504,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4960,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1871,Z5552,Z1871,Z1871⟩,⟨(R u116 Z2695 116),Z6856,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4144 u84 84),Z7742,(R u65 Z421 65)⟩,⟨(R u90 Z1316 90),(R Z5098 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2048,Z5661,Z2048,Z2048⟩,⟨(R u57 Z2946 57),Z6974,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4386,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5224,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u111 Z2226 111),Z5781,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3388,Z7153,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,Z7334,(R u1 Z38 1)⟩,⟨Z943,Z4616,Z943,Z943⟩,⟨Z1759,Z5467,Z1759,Z1759⟩,⟨(R u121 Z2542 121),Z6779,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z296,Z3861,Z7547,Z296⟩,⟨(R u7 Z1132 7),Z4995,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1921,Z5588,Z1921,Z1921⟩,⟨Z2749,Z6890,Z2749,Z2749⟩⟩,⟨⟨(R u90 Z486 90),(R Z4182 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1359,(R Z5120 u84 84),Z1359,Z1359⟩,⟨Z2078,Z5682,Z2078,Z2078⟩,⟨(R u57 Z3034 57),Z7038,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z704 u94 94),Z4440,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1578 u63 63),Z5249,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5819,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3451,Z7193,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,Z7405,(R u65 Z70 65)⟩,⟨Z984,Z4666,Z984,Z984⟩,⟨Z1791,Z5490,Z1791,Z1791⟩,⟨Z2596,Z6798,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z332 71),Z4054,Z7590,(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z5030,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1961,Z5610,Z1961,Z1961⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6910,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u12 Z551 12),Z4228,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1381,(R Z5142 u84 84),Z1381,Z1381⟩,⟨Z2136,Z5711,Z2136,Z2136⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7062,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨Z800,Z4480,Z800,Z800⟩,⟨(R u64 Z1616 64),Z5272,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u111 Z2334 111),Z6713,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3506,Z7219,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3775,Z7467,(R u12 Z159 12)⟩,⟨Z1054,(R Z4908 u84 84),Z1054,Z1054⟩,⟨(R (R Z1844 u44 44) u52 52),Z5524,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2643 116),Z6823,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4096,Z7646,(R u71 Z364 71)⟩,⟨Z1222,(R Z5063 u84 84),Z1222,Z1222⟩,⟨(R u7 Z1993 7),Z5633,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2862 127),Z6937,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z625,Z4332,Z625,Z625⟩,⟨(R u12 Z1404 12),(R Z5170 u84 84),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2189,Z5753,Z2189,Z2189⟩,⟨Z3339,Z7107,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z843 65),Z4524,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1669 1),Z5308,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u111 Z2429 111),Z6734,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3548,Z7256,Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,Z7266,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4535,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),Z5429,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2438 111),Z6740,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨(R Z190 u84 84),Z3783,Z7489,(R Z190 u84 84)⟩,⟨Z1073,(R Z4915 u84 84),Z1073,Z1073⟩,⟨(R u116 Z1850 116),Z5530,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2648 116),Z6834,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4108,Z7673,(R u71 Z369 71)⟩,⟨Z1235,(R Z5071 u84 84),Z1235,Z1235⟩,⟨(R u71 Z2013 71),Z5641,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6948,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R Z646 u79 79),Z4346,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1416 u26 26),(R Z5178 u84 84),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2213 u44 44),Z5762,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3357,Z7122,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z7307,(R u65 Z27 65)⟩,⟨Z909,Z4582,Z909,Z909⟩,⟨Z1737,Z5449,Z1737,Z1737⟩,⟨Z2495,Z6759,Z2495,Z2495⟩⟩,⟨⟨Z267,Z3830,Z7514,Z267⟩,⟨Z1112,Z4977,Z1112,Z1112⟩,⟨Z1893,Z5564,Z1893,Z1893⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6864,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4154 u84 84),Z7769,(R u65 Z430 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5106 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u120 Z2059 120),Z5667,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2957 121),Z6986,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z682,Z4404,Z682,Z682⟩,⟨(R (R Z1495 u94 94) u125 125),Z5231,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 Z2269 108),Z5794,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3425,Z7175,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,Z7354,(R u1 Z43 1)⟩,⟨(R Z967 u84 84),Z4630,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1764,Z5474,Z1764,Z1764⟩,⟨(R u121 Z2551 121),Z6784,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3875,Z7570,(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z5004,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,Z5593,Z1928,Z1928⟩,⟨(R Z2766 u125 125),Z6895,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u12 Z500 12),Z4206,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1365,(R Z5128 u84 84),Z1365,Z1365⟩,⟨(R u57 Z2097 57),Z5689,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7045,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4450,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1586 127),Z5254,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2295,Z5830,Z2295,Z2295⟩,⟨Z3458,Z7202,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3718,Z7428,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z996 u52 52),Z4680,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1814,Z5499,Z1814,Z1814⟩,⟨(R Z2611 u122 122),Z6807,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z4072,Z7600,(R u7 Z337 7)⟩,⟨Z1183,Z5040,Z1183,Z1183⟩,⟨Z1971,Z5617,Z1971,Z1971⟩,⟨(R Z2848 u56 56),Z6919,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u12 Z560 12),Z4236,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1389,(R Z5151 u84 84),Z1389,Z1389⟩,⟨(R u108 Z2163 108),Z5725,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7074,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z808 u79 79),Z4492,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1640,Z5283,Z1640,Z1640⟩,⟨(R u126 Z2380 126),Z6718,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3519,Z7228,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,Z7278,(R u1 Z15 1)⟩,⟨Z871,Z4548,Z871,Z871⟩,⟨(R u65 Z1700 65),Z5434,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6747,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3792,Z7493,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z4926,Z1077,Z1077⟩,⟨Z1857,Z5540,Z1857,Z1857⟩,⟨Z2655,Z6842,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z389 1),(R Z4130 u84 84),Z7706,(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5091 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5653,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u120 Z2920 120),Z6953,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R Z651 u79 79),Z4356,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u90 Z1433 90),Z5209,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 Z2219 108),Z5769,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3375,Z7132,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z7311,(R u65 Z31 65)⟩,⟨Z919,Z4594,Z919,Z919⟩,⟨Z1746,Z5456,Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z6766,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z285,Z3839,Z7522,Z285⟩,⟨Z1121,Z4985,Z1121,Z1121⟩,⟨Z1903,Z5570,Z1903,Z1903⟩,⟨Z2719,Z6877,Z2719,Z2719⟩⟩,⟨⟨Z447,(R Z4162 u84 84),Z7798,Z447⟩,⟨Z1341,(R Z5111 u84 84),Z1341,Z1341⟩,⟨(R u120 Z2068 120),Z5673,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7003,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z691,Z4422,Z691,Z691⟩,⟨(R Z1499 u125 125),Z5237,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2274 108),Z5803,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3437,Z7179,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,Z7370,(R u65 Z63 65)⟩,⟨Z972,Z4644,Z972,Z972⟩,⟨Z1771,Z5479,Z1771,Z1771⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6788,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3902 u84 84),Z7578,(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5010,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5600,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),Z6902,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4214,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1372,(R Z5132 u84 84),Z1372,Z1372⟩,⟨(R u121 Z2119 121),Z5696,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),Z7053,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z771 12),Z4462,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u127 Z1597 127),Z5261,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z5841,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3493,Z7206,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3737,Z7446,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z4696,Z1032,Z1032⟩,⟨Z1818,Z5514,Z1818,Z1818⟩,⟨Z2632,Z6812,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z341 7),Z4080,Z7612,(R u7 Z341 7)⟩,⟨Z1203,Z5047,Z1203,Z1203⟩,⟨Z1975,Z5621,Z1975,Z1975⟩,⟨(R u120 Z2852 120),Z6923,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R (R u12 Z572 12) u44 44),Z4316,(R (R u12 Z572 12) u44 44),(R (R u12 Z572 12) u44 44)⟩,⟨Z1393,(R Z5158 u84 84),Z1393,Z1393⟩,⟨Z2169,Z5734,Z2169,Z2169⟩,⟨Z3318,Z7089,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z817 1),Z4506,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5292,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2388 126),Z6723,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3525,Z7242,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,Z7294,(R u65 Z19 65)⟩,⟨(R Z885 u26 26),Z4560,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1706,Z5439,Z1706,Z1706⟩,⟨(R u111 (R u108 Z2481 108) 111),Z6751,(R u111 (R u108 Z2481 108) 111),(R u111 (R u108 Z2481 108) 111)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3806,Z7501,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4953,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5547,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2665,Z6849,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z402 1),(R Z4138 u84 84),Z7718,(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),(R Z5095 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2031,Z5657,Z2031,Z2031⟩,⟨(R u57 Z2940 57),Z6965,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z657,Z4376,Z657,Z657⟩,⟨Z1464,Z5215,Z1464,Z1464⟩,⟨(R u108 Z2223 108),Z5775,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3384,Z7147,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z7326,Z35⟩,⟨Z938,Z4603,Z938,Z938⟩,⟨Z1756,Z5462,Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z6772,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z293,Z3858,Z7533,Z293⟩,⟨(R Z1127 u94 94),Z4992,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1914,Z5579,Z1914,Z1914⟩,⟨(R (R Z2741 u54 54) u61 61),Z6887,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4170 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1352,(R Z5117 u84 84),Z1352,Z1352⟩,⟨(R u120 Z2073 120),Z5678,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3022 57),Z7022,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4428,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1565,Z5245,Z1565,Z1565⟩,⟨(R u108 Z2282 108),Z5812,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3445,Z7189,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,Z7398,(R u65 Z67 65)⟩,⟨Z978,Z4655,Z978,Z978⟩,⟨Z1787,Z5486,Z1787,Z1787⟩,⟨(R u116 Z2587 116),Z6795,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3947,Z7583,(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),Z5019,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1955,Z5606,Z1955,Z1955⟩,⟨(R u126 Z2807 126),Z6906,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u12 Z547 12),Z4222,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1377,(R Z5139 u84 84),Z1377,Z1377⟩,⟨(R u121 Z2126 121),Z5708,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7059,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z782,Z4474,Z782,Z782⟩,⟨Z1612,Z5269,Z1612,Z1612⟩,⟨(R u111 Z2325 111),Z5855,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3501,Z7210,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3756,Z7455,(R u12 Z155 12)⟩,⟨Z1049,Z4714,Z1049,Z1049⟩,⟨Z1831,Z5521,Z1831,Z1831⟩,⟨(R Z2637 u52 52),Z6820,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z361 71),Z4090,Z7635,(R u71 Z361 71)⟩,⟨Z1210,(R Z5059 u84 84),Z1210,Z1210⟩,⟨(R u7 Z1984 7),Z5628,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6933,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨Z615,Z4326,Z615,Z615⟩,⟨Z1401,(R Z5165 u84 84),Z1401,Z1401⟩,⟨(R u108 Z2177 108),Z5743,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3326,Z7100,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z830 1),Z4518,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u1 Z1663 1),Z5301,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2394 126),Z6731,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3545,Z7250,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3610,Z7298,(R u65 Z23 65)⟩,⟨Z897,Z4568,Z897,Z897⟩,⟨Z1726,Z5445,Z1726,Z1726⟩,⟨(R u111 (R u108 Z2487 108) 111),Z6755,(R u111 (R u108 Z2487 108) 111),(R u111 (R u108 Z2487 108) 111)⟩⟩,⟨⟨Z247,Z3821,Z7506,Z247⟩,⟨Z1103,Z4962,Z1103,Z1103⟩,⟨Z1874,Z5553,Z1874,Z1874⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6857,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4146 u84 84),Z7743,(R u65 Z422 65)⟩,⟨(R u90 Z1317 90),(R Z5100 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2052,Z5663,Z2052,Z2052⟩,⟨(R u57 Z2947 57),Z6976,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4392,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5225,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 Z2228 111),Z5784,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3390,Z7158,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,Z7337,(R u1 Z39 1)⟩,⟨Z956,Z4624,Z956,Z956⟩,⟨Z1760,Z5468,Z1760,Z1760⟩,⟨(R u121 Z2544 121),Z6780,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z297,Z3862,Z7552,Z297⟩,⟨(R u7 Z1135 7),Z4996,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1922,Z5589,Z1922,Z1922⟩,⟨Z2757,Z6891,Z2757,Z2757⟩⟩,⟨⟨(R Z488 u76 76),(R Z4184 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1361,(R Z5121 u84 84),Z1361,Z1361⟩,⟨Z2083,Z5683,Z2083,Z2083⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7040,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4442,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1579 u63 63),Z5250,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5821,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3452,Z7194,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,Z7411,(R u65 Z71 65)⟩,⟨Z987,Z4668,Z987,Z987⟩,⟨Z1797,Z5492,Z1797,Z1797⟩,⟨(R u116 Z2598 116),Z6799,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4056,Z7591,(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1172 71),Z5034,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1965,Z5611,Z1965,Z1965⟩,⟨(R u126 Z2815 126),Z6911,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u12 Z552 12),Z4230,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1384,(R Z5146 u84 84),Z1384,Z1384⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5713,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u127 Z3255 127),Z7069,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z804,Z4484,Z804,Z804⟩,⟨Z1623,Z5273,Z1623,Z1623⟩,⟨(R u111 Z2336 111),Z6714,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3509,Z7220,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3776,Z7469,(R u12 Z161 12)⟩,⟨Z1058,(R Z4909 u84 84),Z1058,Z1058⟩,⟨(R u108 Z1846 108),Z5525,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2644 116),Z6829,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4098,Z7654,(R u71 Z365 71)⟩,⟨(R u120 Z1223 120),(R Z5064 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u7 Z1996 7),Z5634,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2865 127),Z6938,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z631,Z4334,Z631,Z631⟩,⟨(R u12 Z1411 12),(R Z5172 u84 84),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2204,Z5754,Z2204,Z2204⟩,⟨Z3341,Z7110,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z845 65),Z4526,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z5418,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6735,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3550,Z7258,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38832 ok38832)
