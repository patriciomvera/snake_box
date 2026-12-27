import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s23952 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116992772206690358) (lf 155653) (lf 155653)) (node (lf 1515685) (lf 8264979109117012951084) (lf 1515685) (lf 1515685)) (node (lf 14966972619) (lf 8781541966586139164680) (lf 14966972619) (lf 14966972619)) (lf 16577847519)) (node (node (lf 1695879) (lf 1053965465221333003) (lf 1695879) (lf 1695879)) (node (lf 11216124826914795126800) (lf 8855401024664405458996) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 630813) (lf 828755800259641370) (lf 630813) (lf 630813)) (lf 3522861)) (node (node (lf 1261056275853262856) (lf 8265006119719660945432) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953526455) (lf 963872580610654266) (lf 12953526455) (lf 12953526455)) (node (lf 13208400242012121219142) (lf 999903577189843006) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3252619)) (node (node (lf 88521223381137) (lf 7379535384781250838556) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115691323553) (lf 1008923970718318668) (lf 106115691323553) (lf 106115691323553)) (lf 16040943847) (lf 837764092583575563))) (node (node (node (lf 2483101701) (lf 1116994971498381370) (lf 2483101701) (lf 2483101701)) (node (lf 129204361715875) (lf 8265105209906579554348) (lf 129204361715875) (lf 129204361715875)) (node (lf 123709085524113) (lf 792710506137124876) (lf 123709085524113) (lf 123709085524113)) (lf 17248952545)) (node (node (lf 14026940557) (lf 1080990361923141643) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 7896071254737473241142) (lf 16174686353) (lf 16174686353)) (node (lf 14967038111) (lf 999900283084193824) (lf 14967038111) (lf 14967038111)) (lf 3473723)) (node (node (lf 12550627475) (lf 1053925882802569240) (lf 12550627475) (lf 12550627475)) (node (lf 1414164371814563866) (lf 8634103149472806371386) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 2040039) (lf 123154362793995)) (node (node (lf 2617548835) (lf 8265042150715703230492) (lf 2617548835) (lf 2617548835)) (node (lf 1646787) (lf 1080990361923141708) (lf 1646787) (lf 1646787)) (lf 17248952529) (lf 819754097288069172))) (node (node (node (lf 13490135177) (lf 963880280748900424) (lf 13490135177) (lf 13490135177)) (node (lf 130303739125901) (lf 8855256909476329340980) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232641470487) (lf 720658409657204758) (lf 52232641470487) (lf 52232641470487)) (lf 3178765)) (node (node (lf 12013756563) (lf 8855139800492854706200) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 1035927976699068470) (lf 12282388627) (lf 12282388627)) (node (lf 1859683) (lf 855785095410728998) (lf 1859683) (lf 1859683)) (lf 3391821)) (node (node (lf 2214846487) (lf 8634112137980363456536) (lf 2214846487) (lf 2214846487)) (node (lf 12953559213) (lf 8412679173491640680512) (lf 12953559213) (lf 12953559213)) (lf 131407546245291) (lf 1008889885857349639)) (node (node (lf 55528894275619) (lf 8855401011470265925660) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489772093574) (lf 8486529217773582450784) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8121147479) (lf 1008905281906409524))) (node (node (node (lf 774704907479523466) (lf 131950455947340) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702699) (lf 7896107282434980642868) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348761) (lf 999900282413105174) (lf 53332287348761) (lf 53332287348761)) (lf 3244321)) (node (node (lf 84023517546408279781031942) (lf 7896017195049270280216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 8634112154473037873206) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876069) (lf 936845485422542896) (lf 1876069) (lf 1876069)) (lf 3359083)) (node (node (lf 14966841503) (lf 7896017197248293535772) (lf 14966841503) (lf 14966841503)) (node (lf 12953575607) (lf 1080973869248512072) (lf 12953575607) (lf 12953575607)) (lf 15906676909) (lf 837755296490422283)) (node (node (lf 56628540137507) (lf 8264952087519248678956) (lf 56628540137507) (lf 56628540137507)) (node (lf 15772246211) (lf 828750301493461000) (lf 15772246211) (lf 15772246211)) (lf 206716307161176) (lf 900819990092513334)))) (node (node (node (node (lf 548899) (lf 102263641702458) (lf 548899) (lf 548899)) (node (lf 828759099600830600) (lf 8412580083304722071596) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040845519) (lf 828744804203675660) (lf 16040845519) (lf 16040845519)) (lf 140753999085790)) (node (node (lf 1140957193) (lf 1117015862219309152) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 8855446060660679245876) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101321423) (lf 7674611231267590848538) (lf 15101321423) (lf 15101321423)) (lf 3309873)) (node (node (lf 12416393367) (lf 900803493458673688) (lf 12416393367) (lf 12416393367)) (node (lf 12953526453) (lf 1053944574500241466) (lf 12953526453) (lf 12953526453)) (node (lf 15504007367) (lf 999907975236354118) (lf 15504007367) (lf 15504007367)) (lf 3449251)) (node (node (lf 123705863938193) (lf 9150422815860589019164) (lf 123705863938193) (lf 123705863938193)) (node (lf 7121298999747529801888) (lf 1080981565829988428) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16040911023) (lf 94563100622859))) (node (node (node (lf 188423) (lf 1008911876090232843) (lf 188423) (lf 188423)) (node (lf 8633913991695816810634) (lf 8486511174787770613804) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1080978823360086160) (lf 7674737324360576057356) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3187075)) (node (node (lf 11879587985) (lf 1117021359509012586) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 8855301946572114755638) (lf 3691421747) (lf 3691421747)) (node (lf 53332690018337) (lf 891800693055733792) (lf 53332690018337) (lf 53332690018337)) (lf 3375425)) (node (node (lf 2214830107) (lf 8412679151501408124952) (lf 2214830107) (lf 2214830107)) (node (lf 105015911276699) (lf 900825483691229248) (lf 105015911276699) (lf 105015911276699)) (lf 1876169) (lf 774702701744422923)) (node (node (lf 11208532131) (lf 8855337961075482624028) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1117024657037197388) (lf 1630279) (lf 1630279)) (lf 974947) (lf 837768496066019380))) (node (node (node (lf 221195) (lf 1026930675532202056) (lf 221195) (lf 221195)) (node (lf 8707655931444491223180) (lf 8264979113515059462196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151174) (lf 8781388851895389683734) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211535)) (node (node (lf 1482899) (lf 7379472332187444281368) (lf 1482899) (lf 1482899)) (node (lf 1482805) (lf 8265105215404137693238) (lf 1482805) (lf 1482805)) (node (lf 6778806307) (lf 999900283486847014) (lf 6778806307) (lf 6778806307)) (lf 3178841)) (node (node (lf 4228112407) (lf 7379472334386467536924) (lf 4228112407) (lf 4228112407)) (node (lf 12684992669) (lf 8634085138372831739968) (lf 12684992669) (lf 12684992669)) (lf 131407411962027) (lf 1026904286984699928)) (node (node (lf 10773132750418740527108) (lf 8855446047466539712540) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453641) (lf 8634112177562782056544) (lf 44535120453641) (lf 44535120453641)) (lf 7986667575) (lf 1035926877187244043))) (node (node (node (lf 94568470126730) (lf 136348770959436) (lf 94568470126730) (lf 94568470126730)) (node (lf 12819226795) (lf 8855337974269622157364) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769417) (lf 891795195497594902) (lf 66526963769417) (lf 66526963769417)) (lf 3162407)) (node (node (lf 118209782210711) (lf 8855247886883911794712) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512780695877238806) (lf 7379562422871689527354) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 23891583012) (lf 104465953390654) (lf 23891583012) (lf 23891583012)) (lf 3539307)) (node (node (lf 53328528777241) (lf 8855247889082935050268) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325111) (lf 8486466154184659615816) (lf 12819325111) (lf 12819325111)) (lf 62129856897103) (lf 85770967285788)) (node (node (lf 10847144912192639614982) (lf 6863008545114027376684) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495239061920104460) (lf 738665111585325064) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 17249018041) (lf 1008906381149601846)))) (node (node (node (node (lf 1597575) (lf 1026922976333217803) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 9150485875051465343020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843418185) (lf 7453178237092054122508) (lf 62127843418185) (lf 62127843418185)) (lf 135255903944894)) (node (node (lf 2214731785) (lf 1053967664244621323) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 7379535399074901999670) (lf 12953460909) (lf 12953460909)) (node (lf 123710025162911) (lf 936833390794637338) (lf 123710025162911) (lf 123710025162911)) (lf 3473717)) (node (node (lf 1269787) (lf 8486403077401597247512) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 8634040099078023069754) (lf 12953526425) (lf 12953526425)) (lf 15503777959) (lf 3187075)) (node (node (lf 123708011454617) (lf 8265006121918684200988) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933327044768) (lf 1053965465221333068) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 202317723713616) (lf 1026915282100977708))) (node (node (node (lf 1237127) (lf 1035933474257109003) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 6863008549512073887796) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151171) (lf 5903651740395191353366) (lf 5839151171) (lf 5839151171)) (lf 3482023)) (node (node (lf 1812127763) (lf 6715317487938654404632) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 8412616117599299239990) (lf 3959873587) (lf 3959873587)) (node (lf 12986944728738332016672) (lf 765702102512386084) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3522881)) (node (node (lf 103914654638235) (lf 8412724187497681911832) (lf 103914654638235) (lf 103914654638235)) (node (lf 855787295844155546) (lf 8633977051981774651456) (lf 855787295844155546) (lf 855787295844155546)) (lf 1117024664420122824) (lf 819738698689216523)) (node (node (lf 11476983971) (lf 1035913683047907356) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 8855446079352376918102) (lf 56630687948871) (lf 56630687948871)) (lf 679987) (lf 900818886352863243))) (node (node (node (lf 1269899) (lf 1117002667811340360) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 7379562419573154644020) (lf 3288719403) (lf 3288719403)) (node (lf 122609976533143) (lf 765694405930991638) (lf 122609976533143) (lf 122609976533143)) (lf 3326223)) (node (node (lf 98966516727954) (lf 8412490000317058220056) (lf 98966516727954) (lf 98966516727954)) (node (lf 20669964324) (lf 8855401025763917086774) (lf 20669964324) (lf 20669964324)) (node (lf 15369789635) (lf 999890383050309670) (lf 15369789635) (lf 15369789635)) (lf 3514795)) (node (node (lf 10805829783) (lf 8412490002516081475612) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244527) (lf 8634103152771341254720) (lf 35738356244527) (lf 35738356244527)) (lf 1071986469458493610) (lf 1053925884748972056)) (node (node (lf 15369281699) (lf 8855464061865049227292) (lf 15369281699) (lf 15369281699)) (node (lf 1477229061658451976) (lf 8855473108646722584676) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 16712130743) (lf 1080962874132037643))) (node (node (node (lf 1302673) (lf 1026938369496236043) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1026919677798481972) (lf 16040583343) (lf 16040583343)) (node (lf 12691900407449987383320) (lf 999881586957287446) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3309863)) (node (node (lf 7896026205551489900678) (lf 8264961083723387158552) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 8486367067296275890234) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15906676901) (lf 1071965575314260038) (lf 15906676901) (lf 15906676901)) (lf 3375473)) (node (node (lf 53330676293649) (lf 819740899189112860) (lf 53330676293649) (lf 53330676293649)) (node (lf 7084410014100092207262) (lf 8412724213885960978504) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 13503521126143398363182) (lf 1026906486007955484)) (node (node (lf 8486322024707295297670) (lf 7896026213243641315372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 891813890416492552) (lf 7449731147) (lf 7449731147)) (lf 1941693) (lf 1026920779927552054)))) (node (node (node (node (lf 1335443) (lf 1053944574500093963) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 1035922479140929580) (lf 129204361732267) (lf 129204361732267)) (node (lf 101553310987325458780586000) (lf 7453250294686092181516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105537)) (node (node (lf 5436219409) (lf 1117018061242564708) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607917) (lf 8633913996089433210934) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967038111) (lf 792721501253402656) (lf 14967038111) (lf 14967038111)) (lf 3522871)) (node (node (lf 10537361555) (lf 963853888912982040) (lf 10537361555) (lf 10537361555)) (node (lf 9150449853405433594008) (lf 8634085135074296856634) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 15504023753) (lf 83571943604235)) (node (node (lf 8265006124671624773784) (lf 8855301932278463594524) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1663171) (lf 1053967664244621388) (lf 1663171) (lf 1663171)) (lf 16175194321) (lf 1053936877918584843))) (node (node (node (lf 40133852209157) (lf 109960223096904) (lf 40133852209157) (lf 40133852209157)) (node (lf 1351106279510458404) (lf 8264961099116549947444) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232775721031) (lf 828750302432985110) (lf 52232775721031) (lf 52232775721031)) (lf 3178761)) (node (node (lf 1269907) (lf 8264843990133075312664) (lf 1269907) (lf 1269907)) (node (lf 12148170915) (lf 9150485880549023481910) (lf 12148170915) (lf 12148170915)) (node (lf 123709957996704) (lf 891802892078989348) (lf 123709957996704) (lf 123709957996704)) (lf 3342663)) (node (node (lf 12684894365) (lf 9150593950447406153752) (lf 12684894365) (lf 12684894365)) (node (lf 12685107381) (lf 1035933474257207360) (lf 12685107381) (lf 12685107381)) (lf 1630363545428901930) (lf 900803497418096664)) (node (node (lf 15235113123) (lf 8265105201110486532124) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 8855464093750886432854) (lf 127008023044291) (lf 127008023044291)) (lf 1859763) (lf 963869285364187188))) (node (node (node (lf 42334217805837) (lf 125353386082380) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 8412580087702768582708) (lf 3154468903) (lf 3154468903)) (node (lf 135254360244374) (lf 855785094336987158) (lf 135254360244374) (lf 135254360244374)) (lf 3293463)) (node (node (lf 47830836387863) (lf 6862999526919656341528) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622757) (lf 9150593966940080570422) (lf 12416622757) (lf 12416622757)) (node (lf 15504007331) (lf 891806190613872682) (lf 15504007331) (lf 15504007331)) (lf 3457381)) (node (node (lf 12819095707) (lf 6862999529118679597084) (lf 12819095707) (lf 12819095707)) (node (lf 11732412989545260630046) (lf 1008916274136842312) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15906726117) (lf 810733698323546123)) (node (node (lf 15369412773) (lf 6715425585324827770924) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 7305586267904576503816) (lf 1663051) (lf 1663051)) (lf 16577781975) (lf 837769595309211702))) (node (node (node (lf 1433739) (lf 1026943869403299936) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 1116991671688069172) (lf 35737416605713) (lf 35737416605713)) (node (lf 14899822746) (lf 7453205266386399789082) (lf 14899822746) (lf 14899822746)) (lf 3260715)) (node (node (lf 48930482233367) (lf 837753098675372056) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651826838) (lf 8412616119798322495546) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 61029808365607) (lf 130854232637528) (lf 61029808365607) (lf 61029808365607)) (lf 3482023)) (node (node (lf 123705863954589) (lf 8486322014807327686684) (lf 123705863954589) (lf 123705863954589)) (node (lf 175926223028256) (lf 9150593976835685220424) (lf 175926223028256) (lf 175926223028256)) (lf 132507192090799) (lf 810742494416699403)) (node (node (lf 1450151) (lf 8633895976193365557292) (lf 1450151) (lf 1450151)) (node (lf 14027448519) (lf 855758701897170952) (lf 14027448519) (lf 14027448519)) (lf 17249001663) (lf 1035927979182309430))))) (node (node (node (node (node (lf 286725) (lf 864793392096739386) (lf 286725) (lf 286725)) (node (lf 1515697) (lf 8412553061706957799468) (lf 1515697) (lf 1515697)) (node (lf 16040714443) (lf 936823495189987336) (lf 16040714443) (lf 16040714443)) (lf 16577847487)) (node (node (lf 1433759) (lf 1080987064931844192) (lf 1433759) (lf 1433759)) (node (lf 11216124835161333678096) (lf 8412724202890844700724) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1826911) (lf 7010528444612839030810) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 10330573015638421454856) (lf 8412580072309605793816) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106115288719513) (lf 1008908577555447866) (lf 106115288719513) (lf 106115288719513)) (node (lf 13208400242012121219110) (lf 1071961172301512766) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375481)) (node (node (lf 106113677893785) (lf 837755297698627612) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557171361) (lf 1026938369496236108) (lf 106115557171361) (lf 106115557171361)) (lf 16040943823) (lf 864785690750451723))) (node (node (node (lf 2483134469) (lf 900825487650652224) (lf 2483134469) (lf 2483134469)) (node (lf 129205167022243) (lf 8412679162496524402732) (lf 129205167022243) (lf 129205167022243)) (node (lf 132506252353681) (lf 909828289194442764) (lf 132506252353681) (lf 132506252353681)) (lf 17248952513)) (node (node (lf 10805715081) (lf 1117019160485757030) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607889) (lf 8412580088802280210486) (lf 132504104607889) (lf 132504104607889)) (node (lf 1843297) (lf 7674701306558673305632) (lf 1843297) (lf 1843297)) (lf 3277119)) (node (node (lf 6862900449933387776138) (lf 1080947480969445400) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414162721943142426) (lf 8855464078357723643962) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1892553) (lf 126452897726475)) (node (node (lf 2885984291) (lf 8412616103305648078876) (lf 2885984291) (lf 2885984291)) (node (lf 1876163) (lf 1117019159478976588) (lf 1876163) (lf 1876163)) (lf 16174948529) (lf 819754091852234763))) (node (node (node (lf 900803498022609030) (lf 1008916276754251848) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130304007577741) (lf 7379535397975390371892) (lf 130304007577741) (lf 130304007577741)) (node (lf 47834326425623) (lf 8191075027137100775446) (lf 47834326425623) (lf 47834326425623)) (lf 3195149)) (node (node (lf 1253523) (lf 6641602569237720039448) (lf 1253523) (lf 1253523)) (node (lf 12550824099) (lf 1053942375476985910) (lf 12550824099) (lf 12550824099)) (node (lf 6913040483) (lf 891813892429758502) (lf 6913040483) (lf 6913040483)) (lf 3342673)) (node (node (lf 4228128799) (lf 8855473066865280729112) (lf 4228128799) (lf 4228128799)) (node (lf 12953559197) (lf 8634040102376557953088) (lf 12953559197) (lf 12953559197)) (lf 130307900334283) (lf 1008889888475185176)) (node (node (lf 55528894341157) (lf 8412724189696705167388) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 8634103170363527299168) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8121147447) (lf 1026919680147488820))) (node (node (node (lf 85771571798154) (lf 136347495530503) (lf 85771571798154) (lf 85771571798154)) (node (lf 12819243183) (lf 8265042163909842763828) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882121) (lf 1071957876451164182) (lf 66526426882121) (lf 66526426882121)) (lf 3195173)) (node (node (lf 100615985504407) (lf 8264952076524132401176) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 8855473083357955145782) (lf 34638307581975) (lf 34638307581975)) (node (lf 23891583074) (lf 1071953475720118320) (lf 23891583074) (lf 23891583074)) (lf 3391851)) (node (node (lf 1318945) (lf 8264952078723155656732) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 1117002666804346952) (lf 12953575599) (lf 12953575599)) (lf 1080994218402152620) (lf 864776894657298443)) (node (node (lf 56628540203047) (lf 8412526040109193527340) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576127045770) (lf 7305631303900850290696) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 25233924214) (lf 100064618446902)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102259682131979) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 900814488574951468) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 675616915825278988) (lf 1712209) (lf 1712209)) (lf 140753999085758)) (node (node (lf 2214731789) (lf 1035953267681312868) (lf 2214731789) (lf 2214731789)) (node (lf 12953460911) (lf 9150593965840568942644) (lf 12953460911) (lf 12953460911)) (node (lf 1843423) (lf 8781415875692177211418) (lf 1843423) (lf 1843423)) (lf 3375413)) (node (node (lf 10805780617) (lf 7896107267041817853976) (lf 10805780617) (lf 10805780617)) (node (lf 136902151184565) (lf 1080966172667117626) (lf 136902151184565) (lf 136902151184565)) (node (lf 16577847527) (lf 1071965570348023878) (lf 16577847527) (lf 16577847527)) (lf 3473785)) (node (node (lf 123708011454621) (lf 7379562406379015110684) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595545776) (lf 1117010363385823308) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8855513644349823500462) (lf 963864887317676076))) (node (node (node (lf 319495) (lf 1026926277217255488) (lf 319495) (lf 319495)) (node (lf 8633913990596238000266) (lf 8855446056262632734764) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080987069898670224) (lf 891789697939456012) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3195139)) (node (node (lf 14027071633) (lf 1117024658043895920) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 900819986133090358) (lf 3959857203) (lf 3959857203)) (node (lf 53332689952801) (lf 936836689329520672) (lf 53332689952801) (lf 53332689952801)) (lf 3408193)) (node (node (lf 2214830093) (lf 8486466127796380549144) (lf 2214830093) (lf 2214830093)) (node (lf 105015911211163) (lf 7896107289032050409536) (lf 105015911211163) (lf 105015911211163)) (lf 2040049) (lf 810731504870522904)) (node (node (lf 11476967587) (lf 9150485866255372320796) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 8412724221582542372950) (lf 56629748359235) (lf 56629748359235)) (lf 974899) (lf 864790093561856052))) (node (node (node (lf 352267) (lf 1035937874518523976) (lf 352267) (lf 352267)) (node (lf 8707709976289488486540) (lf 8412553066105004310580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151126) (lf 828753600967917590) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244303)) (node (node (lf 1286297) (lf 774702703892070424) (lf 1286297) (lf 1286297)) (node (lf 169328347856932) (lf 8412679167994082541622) (lf 169328347856932) (lf 169328347856932)) (node (lf 7181492323) (lf 7674737338654227218470) (lf 7181492323) (lf 7181492323)) (lf 3211615)) (node (node (lf 6375596055) (lf 774704902915325980) (lf 6375596055) (lf 6375596055)) (node (lf 7084401006900703232156) (lf 8855446067257749012544) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 131407411765419) (lf 1026904284635267083)) (node (node (lf 10773348923200854310916) (lf 9150593952646429409308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964745) (lf 9150621011627589025888) (lf 48933166964745) (lf 48933166964745)) (lf 2040055) (lf 1035926879670681652))) (node (node (node (lf 81605370723245044590002182) (lf 1008923973335646294) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 9150485879449511854132) (lf 16040452267) (lf 16040452267)) (node (lf 53332287234073) (lf 8191246163922941165590) (lf 53332287234073) (lf 53332287234073)) (lf 3211559)) (node (node (lf 6715326495144419672198) (lf 7379517368183718068248) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091763) (lf 864793388137316410) (lf 105015777091763) (lf 105015777091763)) (node (lf 1876195) (lf 936857586492899398) (lf 1876195) (lf 1876195)) (lf 3285391)) (node (node (lf 53330676293661) (lf 9150395794262824747036) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325103) (lf 8634040106774604464200) (lf 12819325103) (lf 12819325103)) (lf 62129856897071) (lf 85767007469579)) (node (node (lf 12282290339) (lf 7084369473998944649260) (lf 12282290339) (lf 12282290339)) (node (lf 5436465223) (lf 7305658325498614562824) (lf 5436465223) (lf 5436465223)) (lf 140754200477880) (lf 1008906378532012043)))) (node (node (node (node (lf 1204363) (lf 1035930177937129530) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 963864884029259820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 738667310608580620) (lf 62128917192781) (lf 62128917192781)) (lf 2105593)) (node (node (lf 3288473609) (lf 1080989263955099748) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 837769591349788726) (lf 11879686289) (lf 11879686289)) (node (lf 15101321423) (lf 738678305724858400) (lf 15101321423) (lf 15101321423)) (lf 3522869)) (node (node (lf 10404098780955983101962) (lf 8633977029991542095896) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711688377) (lf 8855401027962940342330) (lf 16711688377) (lf 16711688377)) (lf 131407143526599) (lf 3219847)) (node (node (lf 123708011454609) (lf 8412580074508629049372) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602263833815416992) (lf 1080987063388209228) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 202317723713584) (lf 1026915279751708683))) (node (node (node (lf 1368199) (lf 1053947873035026443) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 7379517383576880857140) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 7010456384819777716246) (lf 5839151123) (lf 5839151123)) (lf 3514795)) (node (node (lf 3422740499) (lf 7084252369413516525592) (lf 3422740499) (lf 3422740499)) (node (lf 3959840787) (lf 8486403093894271664182) (lf 3959840787) (lf 3959840787)) (node (lf 123710025113761) (lf 792723700276658212) (lf 123710025113761) (lf 123710025113761)) (lf 3547567)) (node (node (lf 10537361549) (lf 8486511163792654336024) (lf 10537361549) (lf 10537361549)) (node (lf 846779546229620890) (lf 963875879145537600) (lf 846779546229620890) (lf 846779546229620890)) (lf 1925227) (lf 837753102634795032)) (node (node (lf 12013854883) (lf 1053928081825824796) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 9150593984532266614870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1666396739890462770) (lf 98965106819124))) (node (node (node (lf 1400971) (lf 117656804573260) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 864790089602433076) (lf 3288719399) (lf 3288719399)) (node (lf 135254830145734) (lf 7674638250666331865110) (lf 135254830145734) (lf 135254830145734)) (lf 3162391)) (node (node (lf 30238247673875) (lf 8486276976612030644248) (lf 30238247673875) (lf 30238247673875)) (node (lf 12416622771) (lf 8412724203990356328502) (lf 12416622771) (lf 12416622771)) (node (lf 15369789603) (lf 1071947978161979430) (lf 15369789603) (lf 15369789603)) (lf 3375461)) (node (node (lf 12819112095) (lf 8486276978811053899804) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244511) (lf 8855464081656258527296) (lf 35738356244511) (lf 35738356244511)) (lf 1062978719843958954) (lf 1080947482513244184)) (node (node (lf 125906229436579) (lf 8634112140179386712092) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 630578720528236552) (lf 14027399367) (lf 14027399367)) (lf 2023655) (lf 1080962875944468532))) (node (node (node (lf 1433745) (lf 1035945571099918422) (lf 1433745) (lf 1433745)) (node (lf 8781505959783715651750) (lf 1035926877187440692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966939803) (lf 1071939182068957206) (lf 14966939803) (lf 14966939803)) (lf 3326247)) (node (node (lf 7896026205551422750854) (lf 8412535036313332006936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 900822185156345914) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876133) (lf 114361558040656) (lf 1876133) (lf 1876133)) (lf 3408241)) (node (node (lf 87045020344130017658339344) (lf 7896026204447548293148) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1581121) (lf 8486511190180933402696) (lf 1581121) (lf 1581121)) (lf 13503516619794991923246) (lf 1026906483658555403)) (node (node (lf 11879637157) (lf 8264961094718503436332) (lf 11879637157) (lf 11879637157)) (node (lf 6375989319) (lf 936849886690279432) (lf 6375989319) (lf 6375989319)) (lf 17181802684) (lf 1035927976698888199)))) (node (node (node (node (lf 1597587) (lf 1080966174210916410) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 1053936877918847020) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085573321) (lf 765688908372852748) (lf 123709085573321) (lf 123709085573321)) (lf 17249018097)) (node (node (lf 9731940489) (lf 1053968765702455398) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 8855274924974350483510) (lf 132503030833297) (lf 132503030833297)) (node (lf 1827023) (lf 891813892027105312) (lf 1827023) (lf 1827023)) (lf 3359035)) (node (node (lf 12550643867) (lf 1008889885857775640) (lf 12550643867) (lf 12550643867)) (node (lf 1531963) (lf 8855446063959214129210) (lf 1531963) (lf 1531963)) (lf 1892581) (lf 98965106622475)) (node (node (lf 8265006124671624773776) (lf 9150449837458353291292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1859779) (lf 1080989262411497548) (lf 1859779) (lf 1859779)) (lf 141303419363505) (lf 1116987274648551468))) (node (node (node (lf 9739988966106397196292) (lf 963880277192015879) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351106279510458380) (lf 8412535051706494795828) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232775720983) (lf 7010483406417541988374) (lf 52232775720983) (lf 52232775720983)) (lf 3211529)) (node (node (lf 1466515) (lf 8412417942723020161048) (lf 1466515) (lf 1466515)) (node (lf 12148170899) (lf 963870381587398710) (lf 12148170899) (lf 12148170899)) (node (lf 140752589668512) (lf 936838888352776228) (lf 140752589668512) (lf 140752589668512)) (lf 3457353)) (node (node (lf 103914654638221) (lf 8486529178191163850776) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107373) (lf 1080969471202000960) (lf 12685107373) (lf 12685107373)) (lf 1630361895557480490) (lf 900803497686532120)) (node (node (lf 8338730055520019054755) (lf 8412679153700431380508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 8634112172065223917654) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16510632114) (lf 963869282075574283))) (node (node (node (lf 80999653353768227677749252) (lf 125351037075467) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 8486367063997741006900) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568553853078) (lf 891813891356016662) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3408153)) (node (node (lf 47832447000599) (lf 7084360455804573614104) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058213) (lf 8486529194683838267446) (lf 12685058213) (lf 12685058213)) (node (lf 15772442819) (lf 936849889374634032) (lf 15772442819) (lf 15772442819)) (lf 3539301)) (node (node (lf 14966579355) (lf 7084360458003596869660) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405495) (lf 1026930672914759752) (lf 106115691405495) (lf 106115691405495)) (lf 15906726061) (lf 810733704162213916)) (node (node (lf 125906229502117) (lf 7379508371979579588652) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175202411205714526218) (lf 675614716802023432) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16577781943) (lf 837769590141796363))) (node (node (node (lf 1695883) (lf 1026943867054456843) (lf 1695883) (lf 1695883)) (node (lf 62126769446957) (lf 8265105214304626065460) (lf 62126769446957) (lf 62126769446957)) (node (lf 1654938) (lf 7453223280784909303834) (lf 1654938) (lf 1654938)) (lf 3391789)) (node (node (lf 48929945346057) (lf 7896044216647034552344) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 8633977048683239768122) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 56631493189671) (lf 891817185730150462) (lf 56631493189671) (lf 56631493189671)) (lf 3539313)) (node (node (lf 106113677910169) (lf 8633895967397272535068) (lf 106113677910169) (lf 106113677910169)) (node (lf 175926222913568) (lf 9150611991234194735176) (lf 175926222913568) (lf 175926222913568)) (lf 16175194343) (lf 819749699241558060)) (node (node (lf 1515687) (lf 8855256905078282829868) (lf 1515687) (lf 1515687)) (node (lf 14966989007) (lf 7674737322161552801800) (lf 14966989007) (lf 14966989007)) (lf 17248936159) (lf 1053942377423388726))))) (node (node (node (node (node (lf 548869) (lf 864793387331960843) (lf 548869) (lf 548869)) (node (lf 1450121) (lf 7379562415175108132908) (lf 1450121) (lf 1450121)) (node (lf 14966972615) (lf 999873890375893000) (lf 14966972615) (lf 14966972615)) (lf 16577716415)) (node (node (lf 1695903) (lf 1117015861950873696) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 8486511179185817124916) (lf 11879702701) (lf 11879702701)) (node (lf 1576312652513787934) (lf 7305676349792728727578) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3211569)) (node (node (lf 1261056276323049480) (lf 8633941001194523066392) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 12416639129) (lf 1026922976333365306) (lf 12416639129) (lf 12416639129)) (node (lf 13208400238163494748198) (lf 936857580050448454) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408249)) (node (node (lf 123705863938201) (lf 8264979100320919928860) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557105825) (lf 1035945568885194828) (lf 106115557105825) (lf 106115557105825)) (lf 16040943791) (lf 900814492534374444))) (node (node (node (lf 1105927) (lf 105558217064459) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 9150548925446248644652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1080987069898670280) (lf 936849886958714892) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 17248821441)) (node (node (lf 11879456905) (lf 1117019159478976523) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497320592) (lf 8486367065097252634678) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510338129) (lf 855771896036704288) (lf 6510338129) (lf 6510338129)) (lf 3309887)) (node (node (lf 1286173) (lf 1116976278525280280) (lf 1286173) (lf 1286173)) (node (lf 11584834533905444192282) (lf 8855473085556978401338) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1974501) (lf 136348502523915)) (node (node (lf 2886000675) (lf 8486403079600620503068) (lf 2886000675) (lf 2886000675)) (node (lf 1876169) (lf 1080992560946430028) (lf 1876169) (lf 1876169)) (lf 141303419117745) (lf 837768495797583924))) (node (node (node (lf 1138699) (lf 1008916277022687304) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 837768491838160948) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232641372183) (lf 8781370837496880168982) (lf 52232641372183) (lf 52232641372183)) (lf 3244301)) (node (node (lf 12147990675) (lf 6715389545532692463640) (lf 12147990675) (lf 12147990675)) (node (lf 12550824083) (lf 1080963973643862070) (lf 12550824083) (lf 12550824083)) (node (lf 7181475939) (lf 936849888703545382) (lf 7181475939) (lf 7181475939)) (lf 3359063)) (node (node (lf 2080595991) (lf 6715389547731715719196) (lf 2080595991) (lf 2080595991)) (node (lf 12685058221) (lf 8412724209487914467392) (lf 12685058221) (lf 12685058221)) (lf 130307900137643) (lf 1008889885857349643)) (node (node (lf 55528357404677) (lf 8486511165991677591580) (lf 55528357404677) (lf 55528357404677)) (node (lf 1646665) (lf 8855464099248444571744) (lf 1646665) (lf 1646665)) (lf 7986798679) (lf 1026919677798285323))) (node (node (node (lf 94567664820362) (lf 136348502523980) (lf 94567664820362) (lf 94567664820362)) (node (lf 16040468655) (lf 8412616116499787612212) (lf 16040468655) (lf 16040468655)) (node (lf 48934106505241) (lf 7305766419586253045782) (lf 48934106505241) (lf 48934106505241)) (lf 3227941)) (node (node (lf 118209782161559) (lf 8412526029114077249560) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512784544503578662) (lf 8855491097756464660534) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 195719848542244) (lf 891817192172601406) (lf 195719848542244) (lf 195719848542244)) (lf 3441003)) (node (node (lf 35736342749209) (lf 8412526031313100505116) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 8265105225299742343240) (lf 12953575583) (lf 12953575583)) (lf 1957999) (lf 900805696441352220)) (node (node (lf 10846928735012479320070) (lf 8486313016404165951532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436448843) (lf 7674566185375712411656) (lf 5436448843) (lf 5436448843)) (lf 206716307161176) (lf 963870384875814966)))) (node (node (node (node (lf 1204359) (lf 1008908580441292858) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 7896107278036934131756) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843434573) (lf 8781325796003048243212) (lf 62127843434573) (lf 62127843434573)) (lf 140753998954686)) (node (node (lf 3288473613) (lf 1035953265466703883) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 8486529193584326639668) (lf 16174686383) (lf 16174686383)) (node (lf 123710025162959) (lf 7453277323980437848090) (lf 123710025162959) (lf 123710025162959)) (lf 3391797)) (node (node (lf 12416458905) (lf 8265042148516679974936) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 1116994970222952506) (lf 12416622745) (lf 12416622745)) (node (lf 16040911047) (lf 999913472794493008) (lf 16040911047) (lf 16040911047)) (lf 3506553)) (node (node (lf 106113677861009) (lf 864776895462899740) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602264933595545760) (lf 1026943867054456908) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1974385) (lf 963864884028997643))) (node (node (node (lf 581639) (lf 1026926274868150283) (lf 581639) (lf 581639)) (node (lf 8633913991695749628042) (lf 9150593961442522431532) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8855446076609906933904) (lf 936825694213242892) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3318163)) (node (node (lf 14027202705) (lf 6346382606463792283672) (lf 14027202705) (lf 14027202705)) (node (lf 3557187619) (lf 7896107283534492270646) (lf 3557187619) (lf 3557187619)) (node (lf 6510223393) (lf 999887084515426336) (lf 6510223393) (lf 6510223393)) (lf 3440961)) (node (node (lf 10805813403) (lf 8634040080386325397528) (lf 10805813403) (lf 10805813403)) (node (lf 855787295844221098) (lf 8265042170506912530496) (lf 855787295844221098) (lf 855787295844221098)) (lf 1974473) (lf 810731505138958360)) (node (node (lf 12013838499) (lf 963856087936237596) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 8486511197877514797142) (lf 56630151028807) (lf 56630151028807)) (lf 811091) (lf 864790088797028363))) (node (node (node (lf 614411) (lf 1053952273028038728) (lf 614411) (lf 614411)) (node (lf 8707709974640019669132) (lf 8486340042399976734772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511405016791359471638) (lf 747680007421476886) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260687)) (node (node (lf 1482905) (lf 7895981166252251250712) (lf 1482905) (lf 1482905)) (node (lf 20669964338) (lf 8486466144289054965814) (lf 20669964338) (lf 20669964338)) (node (lf 15504023779) (lf 891803991590617126) (lf 15504023779) (lf 15504023779)) (lf 3318163)) (node (node (lf 6375858207) (lf 7895981168451274506268) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 9150593972437638709312) (lf 1564735) (lf 1564735)) (lf 1071986469458690250) (lf 1035911486239457304)) (node (node (lf 11611185315) (lf 8486529180390187106332) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852041) (lf 9150639026026098540640) (lf 48933703852041) (lf 48933703852041)) (lf 16712130791) (lf 1053941275965161483))) (node (node (node (lf 1187979) (lf 1008923970718318603) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 963869282075770932) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769369) (lf 936831191771381782) (lf 66526963769369) (lf 66526963769369)) (lf 3227943)) (node (node (lf 7895918115861830975622) (lf 819738700165857304) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957911) (lf 7896071256936496496698) (lf 101717107957911) (lf 101717107957911)) (node (lf 15369789605) (lf 108863999901766) (lf 15369789605) (lf 15369789605)) (lf 3309935)) (node (node (lf 35736342700049) (lf 6863008536317934354460) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819292335) (lf 8855401035659521736776) (lf 12819292335) (lf 12819292335)) (lf 61030076833871) (lf 963856091224653852)) (node (node (lf 12282355879) (lf 7379517379178834346028) (lf 12282355879) (lf 12282355879)) (node (lf 6376005711) (lf 747672310840082440) (lf 6376005711) (lf 6376005711)) (lf 2105581) (lf 1026920779659116598)))) (node (node (node (node (lf 1335435) (lf 1035930175722176523) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 1008900880974053420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843418129) (lf 747674509863337996) (lf 62127843418129) (lf 62127843418129)) (lf 2105585)) (node (node (lf 5435957257) (lf 1080989262411497483) (lf 5435957257) (lf 5435957257)) (node (lf 16174686381) (lf 8264979114614571089974) (lf 16174686381) (lf 16174686381)) (node (lf 15101321375) (lf 747685504979615776) (lf 15101321375) (lf 15101321375)) (lf 3359031)) (node (node (lf 10671595675) (lf 8855337958876459368472) (lf 10671595675) (lf 10671595675)) (node (lf 136902151184537) (lf 8412724206189379584058) (lf 136902151184537) (lf 136902151184537)) (lf 9076870067985174806694) (lf 3416479)) (node (node (lf 7084274890716363292816) (lf 8486367050803601473564) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 6644359235) (lf 1117015860944044108) (lf 6644359235) (lf 6644359235)) (lf 202317723467824) (lf 1035922481355735084))) (node (node (node (lf 1630343) (lf 1080969471201902603) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 819754093328646196) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 6125039690877872898070) (lf 1761367) (lf 1761367)) (lf 3547567)) (node (node (lf 5570224147) (lf 7379400274593406222360) (lf 5570224147) (lf 5570224147)) (node (lf 12282405043) (lf 8633977046484216512566) (lf 12282405043) (lf 12282405043)) (node (lf 141302345375905) (lf 101166076330020) (lf 141302345375905) (lf 141302345375905)) (lf 3162439)) (node (node (lf 12684861595) (lf 8634085116382599184408) (lf 12684861595) (lf 12684861595)) (node (lf 855786745484361882) (lf 1008911876090331200) (lf 855786745484361882) (lf 855786745484361882)) (lf 1630363545429098570) (lf 864774700399067160)) (node (node (lf 15235080355) (lf 1080949679992700956) (lf 15235080355) (lf 15235080355)) (node (lf 127008023060679) (lf 8486529212276024311894) (lf 127008023060679) (lf 127008023060679)) (lf 2023651) (lf 98961147199499))) (node (node (node (lf 1663115) (lf 123154362794060) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 7896071253637961613364) (lf 4228259887) (lf 4228259887)) (node (lf 122060220711062) (lf 792716003695263766) (lf 122060220711062) (lf 122060220711062)) (lf 3227927)) (node (node (lf 47830433718291) (lf 9150359763266782461976) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170917) (lf 8486511180285328752694) (lf 12148170917) (lf 12148170917)) (node (lf 15772475619) (lf 792726998811541546) (lf 15772475619) (lf 15772475619)) (lf 3391845)) (node (node (lf 14966595743) (lf 8855211860285916020764) (lf 14966595743) (lf 14966595743)) (node (lf 35738356211759) (lf 8634112159970596012096) (lf 35738356211759) (lf 35738356211759)) (lf 1071985919098699946) (lf 1116976279532273688)) (node (node (lf 12148121765) (lf 8855473069064303984668) (lf 12148121765) (lf 12148121765)) (node (lf 1646791) (lf 6493929528659879837704) (lf 1646791) (lf 1646791)) (lf 2023639) (lf 1116991672695062580))) (node (node (node (lf 1695889) (lf 1035945568885194763) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 1053941275965358132) (lf 1450033) (lf 1450033)) (node (lf 1818826) (lf 6272613645666841002010) (lf 1818826) (lf 1818826)) (lf 3162411)) (node (node (lf 1253401) (lf 8633895965198249279512) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 7896107285733515526202) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15906676901) (lf 1071971072872398928) (lf 15906676901) (lf 15906676901)) (lf 3441009)) (node (node (lf 88521357631641) (lf 8264961085922410414108) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738356162593) (lf 8634085142770878251080) (lf 35738356162593) (lf 35738356162593)) (lf 16175194347) (lf 1035913683047514123)) (node (node (lf 12416508069) (lf 8412535047308448284716) (lf 12416508069) (lf 12416508069)) (node (lf 7449731143) (lf 101164197281800) (lf 7449731143) (lf 7449731143)) (lf 17249001711) (lf 1035927978913873974)))) (node (node (node (node (lf 1597603) (lf 1080966172666970123) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 1080958476085723180) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353743) (lf 828759097855049740) (lf 132506252353743) (lf 132506252353743)) (lf 17249018081)) (node (node (lf 10805715085) (lf 1053968763756265483) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 7379562420672666271798) (lf 12953460881) (lf 12953460881)) (node (lf 1826975) (lf 936849888300892192) (lf 1826975) (lf 1826975)) (lf 3391803)) (node (node (lf 10671579283) (lf 1026904284635693080) (lf 10671579283) (lf 10671579283)) (node (lf 1414164371814629418) (lf 9150593969139103825978) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1974503) (lf 109960223064075)) (node (node (lf 8265006124671624741008) (lf 900805692481929244) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13624729795) (lf 1117018059967332428) (lf 13624729795) (lf 13624729795)) (lf 16175177937) (lf 1116987274916986924))) (node (node (node (lf 9740205138888510980100) (lf 963880280480464968) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351104630041640972) (lf 8486322028001467220020) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48934106488855) (lf 7305631311597431685142) (lf 48934106488855) (lf 48934106488855)) (lf 3227913)) (node (node (lf 10403111059) (lf 8486204919017992585240) (lf 10403111059) (lf 10403111059)) (node (lf 12550856883) (lf 1008906378532192310) (lf 12550856883) (lf 12550856883)) (node (lf 1153045214564843680) (lf 1071946878650351652) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3195211)) (node (node (lf 846764701413228684) (lf 8634103130781108699160) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107357) (lf 1116998268757835840) (lf 12685107357) (lf 12685107357)) (lf 13355938164155175485482) (lf 83571944030232)) (node (node (lf 1351717) (lf 8486466129995403804700) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 8855473100950141190230) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023543) (lf 1008905279020367879))) (node (node (node (lf 81000834017446539126980612) (lf 126450682920971) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 8855301945472603127860) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348809) (lf 936849887629803542) (lf 53332287348809) (lf 53332287348809)) (lf 3490073)) (node (node (lf 84022336846697872777953286) (lf 7379508360984463310872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846777897163571364) (lf 8634103147273783115830) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15772442787) (lf 101166881636400) (lf 15772442787) (lf 15772442787)) (lf 3359079)) (node (node (lf 12819095703) (lf 7379508363183486566428) (lf 12819095703) (lf 12819095703)) (node (lf 12953575611) (lf 1035937872303718472) (lf 12953575611) (lf 12953575611)) (lf 16175177957) (lf 819740903148535836)) (node (node (lf 1026919682631049378) (lf 810742496027377708) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13893198019) (lf 8191029983444245594120) (lf 13893198019) (lf 13893198019)) (lf 16577650871) (lf 864791193073483830))) (node (node (node (lf 1302663) (lf 1035951068658057312) (lf 1302663) (lf 1302663)) (node (lf 62126769446929) (lf 8412679166894570913844) (lf 62126769446929) (lf 62126769446929)) (node (lf 794701) (lf 6272640667264605274138) (lf 794701) (lf 794701)) (lf 3440941)) (node (node (lf 48930482233353) (lf 8264979098121896673304) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288719541) (lf 8855337977568157040698) (lf 106115288719541) (lf 106115288719541)) (node (lf 61029808136231) (lf 936853182003937342) (lf 61029808136231) (lf 61029808136231)) (lf 3359091)) (node (node (lf 123705863954585) (lf 8855256896282189807644) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421881) (lf 9150639012831959007304) (lf 106115691421881) (lf 106115691421881)) (lf 16175194319) (lf 819749693805658123)) (node (node (lf 12416589989) (lf 7379535393577343860780) (lf 12416589989) (lf 12416589989)) (node (lf 16040730831) (lf 891787498916200456) (lf 16040730831) (lf 16040730831)) (lf 17248936127) (lf 1053942377691824182))))) (node (node (node (node (node (lf 286739) (lf 900822189115768890) (lf 286739) (lf 286739)) (node (lf 1515657) (lf 864785691555921964) (lf 1515657) (lf 1515657)) (node (lf 16040714439) (lf 1071931485487562760) (lf 16040714439) (lf 16040714439)) (lf 16040845503)) (node (node (lf 7600842271574581133446) (lf 1117015860944044043) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 8634085131775761973300) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101321431) (lf 7453250302382673575962) (lf 15101321431) (lf 15101321431)) (lf 3244337)) (node (node (lf 10805780631) (lf 8855301930079440338968) (lf 10805780631) (lf 10805780631)) (node (lf 16711622839) (lf 1035930175722324026) (lf 16711622839) (lf 16711622839)) (node (lf 16040911075) (lf 8191291226307494019142) (lf 16040911075) (lf 16040911075)) (lf 3424633)) (node (node (lf 106113677893777) (lf 8412553052910864777244) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197695649) (lf 1053959967663112268) (lf 141300197695649) (lf 141300197695649)) (lf 16040911055) (lf 900814488306286603))) (node (node (node (lf 73735) (lf 963875879145439243) (lf 73735) (lf 73735)) (node (lf 8633859947400709554314) (lf 8412724198492798189612) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1008921229322158224) (lf 101164465717260) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3162371)) (node (node (lf 14026940553) (lf 1080992560946429963) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 8633941017687197483062) (lf 1466419) (lf 1466419)) (node (lf 53332690018385) (lf 8191210140623480274976) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 18143888236557) (lf 8265105198911463276568) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559979) (lf 9150620990736868098106) (lf 105016045559979) (lf 105016045559979)) (lf 2040037) (lf 702645113813434392)) (node (node (lf 3422871587) (lf 8633977032190565351452) (lf 3422871587) (lf 3422871587)) (node (lf 15302459586) (lf 1117021358502264908) (lf 15302459586) (lf 15302459586)) (lf 9445818464107209818288) (lf 837768490630152203))) (node (node (node (lf 106507) (lf 1026930675263766600) (lf 106507) (lf 106507)) (node (lf 8707709976289488486564) (lf 7896044232040197341236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 65426780905495) (lf 738672808166719510) (lf 65426780905495) (lf 65426780905495)) (lf 3162383)) (node (node (lf 1286291) (lf 7084324427007554584600) (lf 1286291) (lf 1286291)) (node (lf 6863008549520194945170) (lf 1116992771199696950) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6778806339) (lf 101166210547750) (lf 6778806339) (lf 6778806339)) (lf 3490135)) (node (node (lf 4228112411) (lf 7084324429206577840156) (lf 4228112411) (lf 4228112411)) (node (lf 12685058205) (lf 8486511185782886891584) (lf 12685058205) (lf 12685058205)) (lf 131407411962059) (lf 1008889888743620632)) (node (node (lf 55528894275589) (lf 8634085118581622439964) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852103) (lf 9150612004428334268512) (lf 48933703852103) (lf 48933703852103)) (lf 7986798647) (lf 1035926879402246196))) (node (node (node (lf 774704907479523466) (lf 136347495530507) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11745452199) (lf 8486403092794760036404) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882073) (lf 7674737329858134196246) (lf 66526426882073) (lf 66526426882073)) (lf 3309861)) (node (node (lf 118209782145171) (lf 8486313005409049673752) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578646) (lf 9150639002936354357302) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 195719848542244) (lf 936853188446388286) (lf 195719848542244) (lf 195719848542244)) (lf 3457387)) (node (node (lf 35736342732825) (lf 8486313007608072929308) (lf 35736342732825) (lf 35736342732825)) (node (lf 105015911309471) (lf 8412679177889687191624) (lf 105015911309471) (lf 105015911309471)) (lf 62129856929895) (lf 900805696709787676)) (node (node (lf 10847144907794593103878) (lf 8855247897879028072492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436448781) (lf 720650713075810312) (lf 5436448781) (lf 5436448781)) (lf 25233924184) (lf 963870381587218443)))) (node (node (node (node (lf 1335431) (lf 1026922978682372154) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 8265042159511796252716) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750395977) (lf 6272586616372495335436) (lf 53331750395977) (lf 53331750395977)) (lf 140753462083774)) (node (node (lf 5435957261) (lf 1053967666190827620) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607919) (lf 8855473082258443518004) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101321431) (lf 7453340374375221149722) (lf 15101321431) (lf 15101321431)) (lf 3424565)) (node (node (lf 828750302635278472) (lf 8412616101106624823320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622837) (lf 8265105217603160948794) (lf 16711622837) (lf 16711622837)) (node (lf 16040911015) (lf 1071971067906162768) (lf 16040911015) (lf 16040911015)) (lf 3539321)) (node (node (lf 123705863905425) (lf 7896071240443822080028) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933595480224) (lf 1035951066443415628) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 62129856716849) (lf 1008900880973791243))) (node (node (node (lf 1122439) (lf 1035933476472012864) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 8486529189186280128556) (lf 1417261) (lf 1417261)) (node (lf 1080987069898621072) (lf 1071933684510818316) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3449251)) (node (node (lf 7674638256168252833928) (lf 6641530511643681980440) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557187603) (lf 8265042165009354391606) (lf 3557187603) (lf 3557187603)) (node (lf 53332287299617) (lf 1071944679627096096) (lf 53332287299617) (lf 53332287299617)) (lf 3473729)) (node (node (lf 88521223397517) (lf 9150548914451132366872) (lf 88521223397517) (lf 88521223397517)) (node (lf 855787295844221082) (lf 8412616123096857378880) (lf 855787295844221082) (lf 855787295844221082)) (lf 2040009) (lf 819738704125280280)) (node (node (lf 15235063971) (lf 1026906483658948636) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 8634085150467459645526) (lf 56630687899719) (lf 56630687899719)) (lf 811059) (lf 900818890580885556))) (node (node (node (lf 1155211) (lf 1080973870792310856) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488437388) (lf 8855274923874838855732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215052822) (lf 8781397859094644441110) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293455)) (node (node (lf 1482909) (lf 8264916047727113371672) (lf 1482909) (lf 1482909)) (node (lf 169328347856932) (lf 8634040096878999814198) (lf 169328347856932) (lf 169328347856932)) (node (lf 15772459235) (lf 936839987864404006) (lf 15772459235) (lf 15772459235)) (lf 3490145)) (node (node (lf 10805829787) (lf 8264916049926136627228) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244535) (lf 8486529200181396406336) (lf 35738356244535) (lf 35738356244535)) (lf 1071986469458690218) (lf 1035911484024225803)) (node (node (lf 12148056227) (lf 8634103132980131954716) (lf 12148056227) (lf 12148056227)) (node (lf 1477229061658452038) (lf 9150666047623862812768) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 16712130775) (lf 1080962875676033076))) (node (node (node (lf 1187975) (lf 1026938371845161046) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 1008905279020564532) (lf 16040452263) (lf 16040452263)) (node (lf 66526426767385) (lf 8191291199919214952470) (lf 66526426767385) (lf 66526426767385)) (lf 3260711)) (node (node (lf 7896026202252887867526) (lf 7896026202248525037592) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642841239) (lf 8265006138411358617658) (lf 105015642841239) (lf 105015642841239)) (node (lf 1941733) (lf 999907981276201030) (lf 1941733) (lf 1941733)) (lf 3342703)) (node (node (lf 53330676293657) (lf 7379517370382741323804) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819292319) (lf 9150548940839411433544) (lf 12819292319) (lf 12819292319)) (lf 61030076833839) (lf 1008892084880637963)) (node (node (lf 15503646887) (lf 819749695282135084) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 792708307113869320) (lf 7449747535) (lf 7449747535)) (lf 2105533) (lf 1026920777309929483)))) (node (node (node (node (lf 1597579) (lf 1053944576446644282) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 1026915279751970860) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192777) (lf 828755799320117260) (lf 62128917192777) (lf 62128917192777)) (lf 2105569)) (node (node (lf 5436088337) (lf 1117018060974129252) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 8412553067204515938358) (lf 106114751766673) (lf 106114751766673)) (node (lf 1827031) (lf 765699903489130528) (lf 1827031) (lf 1827031)) (lf 3408183)) (node (node (lf 102814874558611) (lf 9150485864056349065240) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622809) (lf 8486511182484352008250) (lf 16711622809) (lf 16711622809)) (lf 16175128805) (lf 3383707)) (node (node (lf 8264866511433774596240) (lf 8633941003393546321948) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1630403) (lf 1035953265466703948) (lf 1630403) (lf 1630403)) (lf 132507192107185) (lf 1035922479140667403))) (node (node (node (lf 1122313) (lf 1116998269764829248) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 7896026217641687826484) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106587207) (lf 6493974572352735019030) (lf 48934106587207) (lf 48934106587207)) (lf 3383707)) (node (node (lf 1237139) (lf 7895909108658213191704) (lf 1237139) (lf 1237139)) (node (lf 12550840499) (lf 8855337975369133785142) (lf 12550840499) (lf 12550840499)) (node (lf 140752589668560) (lf 7674737337554715590692) (lf 140752589668560) (lf 140752589668560)) (lf 3293511)) (node (node (lf 10805813389) (lf 8855446045267516456984) (lf 10805813389) (lf 10805813389)) (node (lf 12953559227) (lf 1026926274868248640) (lf 12953559227) (lf 12953559227)) (lf 1630363545429098538) (lf 864774695634010123)) (node (node (lf 12013887651) (lf 1116978477548535836) (lf 12013887651) (lf 12013887651)) (node (lf 118211393151171) (lf 8634103164865969160278) (lf 118211393151171) (lf 118211393151171)) (lf 2023603) (lf 98965375254580))) (node (node (node (lf 1155085) (lf 123151745384459) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 8265006135112823734324) (lf 7449485359) (lf 7449485359)) (node (lf 135254830145686) (lf 8781442895090918227990) (lf 135254830145686) (lf 135254830145686)) (lf 3277079)) (node (node (lf 30238650343447) (lf 6715425574329711493144) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685090997) (lf 8634085132875273601078) (lf 12685090997) (lf 12685090997)) (node (lf 15504007363) (lf 101166478983210) (lf 15504007363) (lf 15504007363)) (lf 3424613)) (node (node (lf 10671579287) (lf 6715425576528734748700) (lf 10671579287) (lf 10671579287)) (node (lf 35738356211743) (lf 963880277192048712) (lf 35738356211743) (lf 35738356211743)) (lf 16175177963) (lf 810733703893778460)) (node (node (lf 15369347237) (lf 9150620974244193681436) (lf 15369347237) (lf 15369347237)) (node (lf 1712329) (lf 828744803935240200) (lf 1712329) (lf 1712329)) (lf 2023607) (lf 1116991672963498036))) (node (node (node (lf 1302667) (lf 1117010364392734806) (lf 1302667) (lf 1302667)) (node (lf 62126769446959) (lf 1080962874132234292) (lf 62126769446959) (lf 62126769446959)) (node (lf 1818778) (lf 7010483408616565243930) (lf 1818778) (lf 1818778)) (lf 3195179)) (node (node (lf 18143619768329) (lf 8855256894083166552088) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076626847213796245654) (lf 8265042167208377647162) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1892455) (lf 122058139484248) (lf 1892455) (lf 1892455)) (lf 3457393)) (node (node (lf 106113677910173) (lf 8412535038512355262492) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926223028272) (lf 8855446071655795523656) (lf 175926223028272) (lf 175926223028272)) (lf 132507192090831) (lf 1116978478555529244)) (node (node (lf 11879637129) (lf 8486322023603420708908) (lf 11879637129) (lf 11879637129)) (node (lf 14027448523) (lf 999900281473581064) (lf 14027448523) (lf 14027448523)) (lf 17249001695) (lf 1035927976698888203)))) (node (node (node (node (lf 873787397950750854) (lf 1116994971229945914) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 129205167038635) (lf 1116987273641558060) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353737) (lf 7674638245168773726220) (lf 132506252353737) (lf 132506252353737)) (lf 17249018049)) (node (node (lf 11879456909) (lf 1080990363466727526) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 864791189114060854) (lf 16174817457) (lf 16174817457)) (node (lf 14967038159) (lf 101165807894560) (lf 14967038159) (lf 14967038159)) (lf 3440955)) (node (node (lf 12550660251) (lf 1035911484024651800) (lf 12550660251) (lf 12550660251)) (node (lf 1414164371814629402) (lf 8486529196882861523002) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 16711999689) (lf 117656804573195)) (node (node (lf 8265006124671490523280) (lf 7896107269240841109532) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15235375299) (lf 1053968763756265548) (lf 15235375299) (lf 15235375299)) (lf 132507057660081) (lf 819754091852234759))) (node (node (node (lf 10268844169) (lf 963880277192015883) (lf 10268844169) (lf 10268844169)) (node (lf 130303739125925) (lf 8633895980591412068404) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232641470535) (lf 7674566193072293806102) (lf 52232641470535) (lf 52232641470535)) (lf 3293449)) (node (node (lf 12013723795) (lf 8633778871607937433624) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 1026920777310109750) (lf 12282388643) (lf 12282388643)) (node (lf 140752589553824) (lf 792724799788285990) (lf 140752589553824) (lf 140752589553824)) (lf 3375437)) (node (node (lf 2214846491) (lf 8855464059666025971736) (lf 2214846491) (lf 2214846491)) (node (lf 12953559221) (lf 8265105220901695832128) (lf 12953559221) (lf 12953559221)) (lf 131407546245323) (lf 963853892201398296)) (node (node (lf 55528357404707) (lf 8634040082585348653084) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486466154191170060422) (lf 8855491115348650704982) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8121147495) (lf 1008905279020367883))) (node (node (node (lf 95118293082253) (lf 128649974611979) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 900818886621462580) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769431) (lf 101165136805910) (lf 66526963769431) (lf 66526963769431)) (lf 3277083)) (node (node (lf 84023517438318590189256710) (lf 810731500911099928) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 8855464076158700388406) (lf 1499191) (lf 1499191)) (node (lf 8634112179769926238370) (lf 891809489148756016) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457383)) (node (node (lf 14966579351) (lf 810733699934355484) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372703) (lf 1053952271081635912) (lf 106115691372703) (lf 106115691372703)) (lf 16175177901) (lf 819740897712504843)) (node (node (lf 1368103) (lf 7896017206044386557996) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 8781325793804024987656) (lf 15772278987) (lf 15772278987)) (lf 2039929) (lf 864791188308672523))) (node (node (node (lf 1433735) (lf 1035951066443415563) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 8486466143189543338036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 794653) (lf 6494019610548032061466) (lf 794653) (lf 794653)) (lf 3457325)) (node (node (lf 1261056276323049494) (lf 8633913979596758794264) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 12416639157) (lf 9150485882748046737466) (lf 12416639157) (lf 12416639157)) (node (lf 65427854647335) (lf 8191291221909447508030) (lf 65427854647335) (lf 65427854647335)) (lf 3391859)) (node (node (lf 123708011454623) (lf 9150404801462079504412) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389089) (lf 9150666034429723279432) (lf 106115691389089) (lf 106115691389089)) (lf 16175194287) (lf 837764097751072812)) (node (node (lf 1450149) (lf 837764093791649836) (lf 1450149) (lf 1450149)) (node (lf 13893198023) (lf 8191246156226359771144) (lf 13893198023) (lf 13893198023)) (lf 17248805055) (lf 1080963973643681803))))))
set_option maxRecDepth 524288 in
private def p23952 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe9a336c71706e108560d28d830cda079410a82df06360dc26c7c1ad03b934fe203839707791c5e13886088e2b156c1234249816e03aa122c2490be20912389c2511b36084a388c397074d092e2ad824a8e130e6c2dd47018c2634e237fc6170baa123c30446fd84a61be60468023046e1bba17cc0ab084d0bc617885b705f11bde6cc83b282e709440b946ef808e364a375c02b0dd518a601686288ddb050437b46e79a7e115a329c1410ca51b5e1f586fe8da309646c7403d804e00f201dc0270075079601581e480bb011c02e42138096084a089c04902250ece01683b280b7011c02d41e9805607a206ec02901b90f6e02683da842b012c10a46c18e121b5a359c7150d8119ee38a867a8ccb1c0433246838e221a0a313c7110c4d1ac635986b08d271acc34946818d661a02367c6d10d9d1b1e36886c68dc31be437346df8df21b7a35dc6f90d751b6637c86d88b671c5c2d946dd8e2e1b82366c7170db91a9e35386ee8d871a9c36146678d9a1bb2331c6cd0ccd002e389800a8c571c4c33145b38dfa16ca005c62b0015189e313800a82a3024401381509b83173c2f54d5580a63552217c053085d35460298d5080d3013c03443e380aa0f8a0f8c03303e108b6029822c844b014c112422780a6089a114c053045134ae0298d2a8457014c1154d2f80a634ba1dec035077903ae01880ea81e300c407840f3806203ca021c02f0085019e027806681df00c407740ed806203b2091c05102450efe01a83be878300d41e043bb806a0eea69ec39d1a7934660198d189aff04dc03146758c2e17ca0b9c675042505460b9803a820f054401881071afd36fe26d801e9b7b08f46ddc6910cff1be433f4d918682091a33bcd910ced018e027809d00c519363268358878700d41e14db18aea1a9630a860e8cbf36c432f43918d9a1a921c4c3910bde0e226dcc047011a08dc011805a9b6f02e400f4d2d876a1162141c0531a5901ae035858f0505079e01581e69b6b026c6c64d95815a0fec0434d758516021a146c28d010d1af635a86388c970c14179464980d6192438986bc85370a6c04340df80d6192c06f400785c6001a37fc02707920eca320c64100b51946328806a8c8f01ac32387110c7200f2341c64700d50a0e34182828dd735d40f3464d8c9a01aa338c7150dfe16ca32cc027004200ea329c0f70122094c003c0270cb21b3433881e5000e000c3294659804e18fc32c8d948c9b1934351c6eb0d453606005806b1b0218aa35cc6a70d711906320806a9b671924035463d8d360dea0b9c63d02e5084602582108d3b1c5434e4db18dd619e234dc7070d5918de31b869a8e0f1c24383464f8c9e01aa6a4c2ab059919d633a8d4904fd36be180838a9b5b07cc1794dab9ad60b2a6d4c18b071d369e15582ca9b1702746c54da58d361c5c38185e29b470ff4043406180e201dc030466d8e2219d2330c7010cd918f633087010c790386014806b0c9603826d0c7170d35367e1658d9d9ad6178a6cdc6771b220a026cbcd6d0bc5190e389864280cb013c0324d7b8b6635ec3694d8f809600ac0d28d97042619ac35bc7130ced19a60c5839280cb028403246418c8e1c44320462d92a6259c0e189cc8c5319a433886290c5a18e435b8d8f0079366633886cd0d6d365e0d281e69b2b00ec00080dc9b27016c13f86431b231c4c342465580aa0fdc043464b8caa1c0432546898c5a1a226c7c0050765363602780649b17013c09b80608def00a4010809101ee00ec03586f70c713626375865e9b0f013c0314d7d9afa19a26c2c26d05ed360e38886688d6b1c4435a4d818e2619226bfc0b701d5194e06e803b0ca635f638886389af71c5c37e4d6180a635826bcc62d0ce135de0c584bc8dc71c543714d758ce201ac316864e9ac309a411446838d061bde38886468c6318c437b46998c2a15ec30546358c6a1a620dacd610d3506ce0d981b50b7535ce07282f69ab7356c34d4d71855635be2f28d6d859a35ae382868d8e2a1a32317c7070c5e1ab41bb4d698b8a0ebc2244d67835a007a354c16f06f118de31b86a906f1359635486958e2e1a526b1c16b06f11a3e34783790c5e1ab26b0c7170d15357e15482cc9abb036c1734a17944e11f450b465d8b96182a319c6330cb9356e38b87029ab3062c25f46c58e2e1b126abc32f06620b0c11342a38e121a3a147c2a3051e021a6aac1b904d6089a6a9c5c908c2036c2254d5184d208926a7c27d02da0dea217c267044d10962128075085d35361ae832e9a970cfc16e4d498e221a0a6a3c33b0665351630c8d43868217ca6a0c075010a065a085c02f0146042c02146578dd6195a0d7c339056e0b7203dc07b0102007a0d6c1ad035e16ea69fc5d908aa00d41ff83bc9a7b00d41ff83ba9a771024043419f80de01f40cd4199833e01c40cc4d398b9617aa69bc38501520a9269ac5cb0ba614c225ac4b50be50fe622b84550bb20f4e1fc803507a60e5c1de41d383a6007a699c3490be534c61a185f29a5f1504696c26b045134ae0d882249a53178c2728d278e0a1b5638a86d49a4b106c21080869a47170423385e49a43170c2f24d1f8bca16ac1654d1d84f6165268dc2b1069e0c7268cc1b104ce07c268bc45d081e344268acd15155a11a45644d1588be118c557423984f608e2689c411082e2e52688c3af079d) (q (ReplayFast.packedGroup 6 0x2f7601a8031005e30145ee843d17fd341e297859898df00c401a8455010201bc2168d0d18de341c1e5843d107934e603e806f006203d47528ea901f603f469c8c389d533a9407a807d00de00c462f80f71a72327a752c0f500fa01bc7528d399a720672752cea5006200bc753cbf501f22f5a752c02f17c13a8e03e806f033a0d0c0cb4ea1810201bc2134e9f806a33ba39ec74308fa1cf23f4c7e902de1f7274ec8430e7205bc4114e9b86ba0cdc1c74e99806600c41b482bd05f5326e01a8031005e316c5f880f719353a5e0198031056a0bda74ac031005e31745f980f719391666040806f0b313a4e019803106c20bc2375c2530dd518a631481e69acb35941bc4e9186760cba747c1a11d1b09740f3409b8136010a745c07b0779101e20383bc9d1313542aa4dd38c2a374a743c5d70c15395e0338359867a17ca0a6c14d04be0d62717c0290296193a5dfc39f0b752ef60998df88d4305bc29ac3210bcd144e29a85bd05dd0f4e2018547073e0f8a177c48f0dfe373c30b8e2f1cae12dc08382ef08a60f4c28985ba8a6b185c2df85c10b8616f45688bbd09161834304834d06d215942c08b13177e16ac2d4847708ea04441ec831f0d4214d2742c111063d382619b8e089d071c14740c6d509c539fe19b85f29cfb15ec73dc5d30c1139e62df85e09cef17742dd4e758c4a350a2e8c5d1060e17aa739c5af059d39c626284e29cdf177422b4e418bae0d847204e6d88ea351c22d4d9f9cda1b6427285a90b5e367a736c6910e160b3c2d585e29cd712cc6ed84769b5317c42f68da89cd3054c7094e678be2363409e4e658bba114a452c4c5114a14d2731c567099614d26e1c05500a6370a730c6c10de9397e2628e5d89ca228645086da83b7013c029856103b6093272dc1d504891a662e986989cb310442c8447980aa014423c4d398c3e34e22ccc5990859395e2478e558baa115a729c191072539462b2860e9b97155c6e54e4f8386369a726c7051c971a346a44e498db21a42722c343009e01447224d2d8bb234b2333c68d059915c61f885710cce193a3fcc5c30b7e1fe2723c05500a2122c23c4e45831604f26aec5c91ab9390e188830901a1390630c860c8a0f141c2dd4e3b868a38ea71fc6310b2138f62ad8d448d431b84350463585ce18d42f14dcb80aa014c6e54e3b83aa093271ac5c31c6938e630c81911c5d38de34e86969c6b0b9c2f286358c6a1c3a719c05500a211ea718c04f00a204f2717c48f097538b62e7861f0bd506de0db81b90b75189e2dd81b90665019603283491b0d00ae01581a10c4d38ae0d081c8815302a40aa80869c5313a4713cd270bc5389630b84b69c3300c470c4e23898a139a710cdef0a6d387e2c98e1d8c621c2a70dc3211a41386601a84549c2f101c3044e15891e115a709c05304d2021a31dc00b0c75037e01480de9c23185c3044e0f89ae38362ed85ba8cef094413f867704210f0620283c09a8f0ffc6a3432b82b20cac13483709c170cac6a842a385461ab2704c35b057a0cb2703c39304c612fa702c1d505b9380e30f85f29bf302e40914df18aae17ca6f3c0a108550c5630f83150bd5351e1ce83bc914b138c36086e48d7f37cc35f83e891431a4c165489d856e0cca446c5dd05e921fe31085f290eb0cfc2f9485d8d3e0a8c6a44831843e351a40ac4cf0a991fde0c5838c8d7f1b7435f47c98bba039422b4797823611da3bac623053e0e4a3a7c7050bc914e629c82cc89a3134c268801e8a7316ac2f241898312185c6f8887e85370134025853885130a2414d4723867617ca34dc179097919fe2bf808686431a6c1bc41898e9e0c846f8887f091619fc304857d0afe1c8c02284bb02f306240bc80868cff172c45285d70fee175443a83210cfe1d3e3ba848110b919fe023804b0cfe1d3c2f9855d0abe379c44687970dd21a0411e81c3019e1f223a7c343067a37e4418834f102919fe34f87071a46032c3a743219be221fc245804900962174240877508ee046c40a83211be221fc245889d1142217423a84810eea1a7c35087070cfe380c70285f30a7e1822702c5bd0b96178c4524e03808e012c1a1834910621e5c6ffc27b0475227644e885d1be221fc024804b09021dd4245847508ee046c40a8dff06430c84191834d056218342eb87f69bff37c443f86a10dc237cc6ff888c9c031a0411e4dff896e12ec1fb80ab074a10a26fec21f0a9d37ee10f832c9bf30124025833d064220526fbc2ab064537d60d582269be701340258de49be311f442e4def8e0e1b926f6c291071537ae302832e9bd30fec21180869bcf0134025855d0aae223444e8de5898a14ea6e3c04f013a021a60fc0ab1b8d1af604a80890126307a1d9c3b30d7a00f26f1c4d50a9937860ab80bd0245377e08480ea9bbb121c23a4ddb8172053c09681229b3315646cc47138462068c3894dd98c7200f26dfc4dd1b7d375e26f85ba868f0d1c16e4dd58c2a17ca6e9c57d0c1119660d086591afa07926e8c2b505b9373e2ea8617091e18326e6c15f01d5372e2ba85508b4b16942cf85f29b93130c2734dc78966066a6e2c6190c1536560b0837084c7098c0b08d949b8713542a945778aee021a079c0b701e5366e076801b077534ee1388d3a9b33133c2a94d9385560c722d0c2cb0d1a1aac1bb459d8b4216742f94717803a) (ReplayFast.packedGroup 6 0x1c7c1008e2f17d235e40d081e505c62fe4712807d00de0ecc0868ec0807300ec2418e19078a00bc1e3843900723aac435810d0b4500e670c8038807700d401784831c3200c45fd8bfd17b2129c21d886b007312dc25c85e9021a21dc237873e80031a142418e19006a00c40008039079a319c07d843b0e7e0c5c0868877097211a44354039806a2fac24180311a0a337c634809507da094c0a5820110c2008401c86fd195212ac39086ec807301f40378035004a12dc25c8625021a065409281371856011c11b864080031a142418e19006600c41f983cb0792333c6368ce10402052c2228093000232ec38f80f50072068475186eb096e0eac2f480b280030fcc012814b088a1c7c04982530d06037c31c80010075079e06981e7096a080c34245a389522f9225ac5ef09060f14040807f00de168c21684bb1a6e0cec73541e781a6120c70c83c5010201bc01a8031005e080c342885517e22f5c5fa85a5085a32dc25a810f03ce2f8242ac685090638641e2808100de00d4018802f0b4610b442a8ced18b610ec07d873f196e12d408748558d0a120c70c83c5006200bc1e58c5f088a32dc25a810f1d9a1cfa342c0350d0a21541e58883879233ca42acced079a33aa1d9c4831c3200c40178be718062f6c255844510d504e6006834506920342069c88310aa0f2c1e480d30c2e0ecc3928cf3027212fa685c1c305a2332e72484e88767185c1d94215810201bc10a43b3878a00441d9485581a6220c30b83c5006a00443928ccb079a21546754ccb806a0f14008885519d932de040806f0c9210a2441c0d3078a1c9434286170022215625f813907670ecc2f94139821a003416b813901a11a1601a802f17e22fd41e38bf28c5718ac342472580de0f14040842900223b1a327c55f0be513fe2e184479b3a357a1e8c11b057a0cba0a8c5d71d31034e39280d30e32221401a803307a20f241e584ff10fa3b4443585c10bc21c1438586d50c6205442e985150aca15ec2c8888287a31c940698719110a00c4017864f180a2f6c27f887d1da221ac2238e9d0bc200d401987050e161b5435d815107a214542bd885489ff0ebc27f48559106104442a472581a61c6439288848dfb01f40378035021a065c0ce8125026e0dcc37e8c2a8c9f034c38c864f110931be382868d1abd1c961e2808100de109c00883a70e4a21525f5c035006633345f58cca90c332e41e68cb68e4b00d4292888308223414327c46309ff3aec43542158b3a10a20f3c0f9087a1cfa0a8c4c109d6138c43c40d38946054438c88610e4a0f140178ea1180502d63bb816b106d02ce12980251b66193c375800b1af213fc27d80b3016a07942d980d30e0617843aa41519d9221841e28215079631bc2f3870d0e1e1b3c35884b108fe0804040806f084e0244019803118da333c6868cbb01ee050401081a10076054431c8d8303ce0ddc003c25b000d079e0198ccf006231b412986531a1e079a637c21507963b2443083c5010201bc0198d0b18de10b46678201197600840d0820319c2024c1298ea30076196431c8d0f1b06079a751c033199e094c0188c6d00fa01bc07a80f71956065c0ce8125026e0dcc37c8c2c9a17085438c851d11460ebc66ccebb10ed085638c82150e4b11a423587550196166623f8776842b3b247698861078a1c64040806f006a341421685990b46342c66f8ed7114608042928cb9042a32a40868ea30b390856010803500663334392809304ba00c4634807f00fa03dc0a086530dda1d54003803b05be15b4188830d19f618e445482151d720dc410f8cd89daf179c76ac70b0d760f3a769c861078a1c64040806f006a3b4c682851d08593b4e234845d10ee3b462ec8ea89d9f188c73f4ecb8d1a0b42764c861078a02040378ecb006a21841e2808100de0f2c7644ecd98be03dc64f4ecb884e33ca764c42719d521862078417078a00444308ec78a4a0e9a224c5b10b561122762c4c51d873a0c2f34ec186fe067275fc1a10dd51926008855d074d0f6e32483da9d7b020400880089d3b00cc0178bed00622f6c2eb86010ba618147588e9d17f13aee2ea8ea89d731e6c3ea81c3112d3ade26184e29d6b39342f34eaf838613a21d9c4ef074d00262ab83e28007002400183b281af0d0414c839281a7035c0698d809d3b0b8c3fa4d398ac235123f4c5610be51c665ff8eaf0e3234e474e870106260c1c3f44e9d806a00bc60283c91a111fa603e806f033a00c401785210a561d0c7568e9d17b62f9c3f480db05c62fe475a86071d6221ca74ec03500620f2463480f719511d0e3a184170ea534e62978bff1d5e01f403780310e7234e41898307033a3a743f08c4101b6172c754883c9d5f3abc018802f062e043c2e585eb0c3e032c0cf4eaf8a5e3abc2e78eaa8b430aa42d04eb58b9e3aa25f5c035006600bc1e383cd17d51c6638083170e313ace4508dc89d6300d40178c0709fa2ff2687c035006231b468282e309fa33f43038d0e8e33172c7528701010201f40378035006600c4017819d0a5e080c10085210a5610b47578c0318da333c6828cbb1956338407b8e9d04a61c643a683ad0dd93abe7548eaa9d5b00cc018802f17da313407b8c949d573aac756886b08d620f2756c46108ca210a755c7430e72117439f4ea9806a00c422c4ea586261c025ffc3170e01))) (q (q (ReplayFast.packedGroup 6 0x38c2493c92708ce11bc5b24927921a118c4934ca3994633fc2578ca6994712a42538ca2994b329467e84ab1a013d4616182c5003d3d3e2f285c30b822a826abc331065e014c2db8d569dbf3b7c7a34f4d86ba0e326abc61906ba355c198826b0c153d2e2e085c315913d262f6860a9e8f18641ae860c9bab15746ea4f458f2e046c23d84011de93d0e23e8ba8974f11f45d34f41830e0e3a79fc5b10599192e2ed864a9c7f1c2c2088e3e9e7b11bc06589349e770af41b4832e9e73082c15e836906593c062e9850c9de3184c7784be5866e2f9430c8f009ad735ac16848a1838638a475785ab11413c46075845a8c37186c78884768c371e5c30d8f349e6f157c3914f359e623cba799c47d16bd3cc623f847d13653cbe5c88481138d3cb623f897a9e07117c2348b6a9deb0e641f1461b9dea186c7814f2b8bb613642dd4f2987e60cb2793c333065e09a41134f25855235ba791c2bd1ced3c862dc832c9e3f118c5d54f1d9a4e178278dc399074d3bd62928ef49e3311fc3ab4f1388fa271277ac4770f2e3bd478889c29deb3c343cb8ef51e253c5e2ec85ba9e2b0c147744ef588ee3c4478a89af07563bd428e862c9e2b26bc240847f142a070c77acef51ce13c4e23b879712c63c4678883e3003a00446db4f118c423b924e1c9c3136e11f44e549c3890211fc5ca49af938611f423f89ae9e1f3c3c59a848113213c3e23e847f13193c362af86150e45270e5c6848113853c2e2ed850c92c73c2c537848112c53c2e23e847f12bd3c26538848112c92fee2af8bfa8c5f18bc2f14f07857a0cd2713ce271ce13c160e189f88e9f0aa4338874e9dd307bc7744f038b9621ac30483d308ee0ca42dd4f0186ba1bea77ec3af08c63bf277fc11f08ed3bf62f2870b0dbe140277dc1c31df3130c2df8d288b8f0aa42e385b29a3f1b6c36c86930e16347a77bc29f07153bd672482d09de7176c17b4dab83860a866d58d20851b0a84146464b83de192a778c5cb0c113bbe2df85e29ddb064425d4eeb8386384a774c5db08353b9e13a82469dcb0fdc25b44df873e137a771c565069a1a92770c12108ed3b7e2db88569dbb0fdc1f14edb873a0ffc1f14ed983ae091a37dc6fb0c193b5e00088429b570aa46d5472188c6178222ac72108a93b4e2ea85ba9d9b352416682a9152d34de69b85e49d9716bc29d4ec980aa0e64763c0c7003d35ae6b585e69d733ae45b8846f12613ae6234846d121d3aae0b588be9b6f01541cc8db69d470c041784e038682380a74ec0b901a13a666ed84ba9d1b11a42318bae9cfb0d3c70d4e2b8c2621aa712c00110a1208e0008822909b00044264e1385520b3a31ec63d0bc938062e185e282eb05d40434ddf86d2377a144c2890b4d37be30c86089bbf175c3084db39ab6364a6aac5d30a291a0e2df86831cc535366d585e68d1f1a3c6af4be586ba2f9269dc7070bcd34de76587049a57357c151837a9a1f0ed43274d0d81e6043a5f2c61917c932de041819c836b37dc0da8da68a3f0ebc28043bb8a2a147c1dd4c1f8d260b32601cc6f1a412fee14c842e97e31a7468d4beb80021eba133c0010ec906c60d8826704592f96307860d0ba618a2435c5cb0c191a8623686a08ddf02343774173809605ca1e3c55b078d0176011805c81af188c06b42ef8baa0bba032c0a100c921860aa8c1e90af0cdc6a646fd8c321bf2375c2b70dd520562ac881483b70d140ed461d8c3a370242ac6151cf915262a48d548cbb184c32e47cd84ce34aa3dac48110ad1ec639288108f2713f400147258092012c6fb471b881209ac04346fb8b6e0cb2374c1c304791afe35f87930ab21e6235fc5610ab62242340cdf303863804374441b857a0bca0b0c1610f621bec3e88681009a011c3da841108361eb413d87790ac2156c3e286bf0f99106e3da84810eb2106c3df85ed0316108624584ba82c305843df841b88fa1ed20b0c6fb08361ed41d281610ac5106e2b0855b0f8a1bb43e641618d021bec3e8855b0ef209ec3d682750e3617b402283a109021d64063818b1b52007c25f84bb02c21374210841b1cce34ec70984730aa91c8673281068df7155c3e6855d0f8a1bb66f986e58dca1b047384681808e012c37687d10abe155c2ae87790f9a1f146f986e90d0208ea376c6fb0f9a1bb40c487211be6146c3e247218dd21a0437286c10df61f34023804b04761de42b08e710f891bb637d87cd009a159c3768e628df7011c025855b0ef208ec3da867d0d021b0437d859508221ec4390852303111c862ac8eb70f891c7e1ae860a8dfb0d8474346ed8dc61bcc2c946eb86720cb2342c5d51b891a0e6f785e48ccb165470e85e68c53100c135854b0b15000e00186288c9f175424b84528c8b125c23b46418c2e18322d1c15b1bf114362dd8709096b136400f442f8c46169a203c50d080d0fce0d8842e87db188432743cb816e0bb46ef43c7843e091a1d9c183068618641c643ab8b7e130c74185e283cf13f4746413b8cd60792086c7b9075e1f1a02dc2370342094c37c805b06e6191433286611c56079416482df0631016e11b805a81bf09ec1bd40078112001a069c13b0be5001e0a4800681670b8c329405d846e017201dc20d1a3500e62e085e48003034c2418e19006600c401781e70e4a1a14000803b07e600e45f78c0317b62fb404c8253088a) (ReplayFast.packedGroup 6 0x1f1c2eb87a10bca1c0c2418035088a036c39586c705c20c4474f86030b6613e467846c781b61cac1888e04821b339c42185d50f72117c01a80330d8e33342ea85d3021a1ebc67385d31dae1f1a363c5d70f42174c3e387b908be16f401886c709f617843818c6b1f4631c2635c5d30f8e13ec2eb87a10b7a31ac7d1c44305c216ca635c6010ba61f1c27e803118e51b1e2eb87a10b7a31ac3028e9f089e1b1c7d14e9f806a036c171872b06223392635c035006231ac74f80db06221caa67bc03105c63182673c5cb0002214429685d510ee339c180880106221d5406d884308c200c42e988a319ee3f9c6398033006213f46264fe7806a00c46344cf78ba61864040807f0b16180423a84770a7e3f8a673c00110a214b46734cf599de318421e8cf699cf175c40085d3114622ac421808100de00d4019803110ca10ac2098ceb198a317417184fd19ce180c67a4fe380fa003473f85f30686048a7a6c8431e0b11f44324ed7874a0eac3e14e1d88fa1eca43ec311021d21e670e85e2908721e443e80010a46210a702c0350066330c2228cc89ad706f46b54dfb855616ca6ecc03300620bfc15a85d705ed221634682ab1e7e16ca43ccdfb110a00044218529075621e2015c021005637626fec095012e040a31dc63b007937ee2978ed69b47185474342e585620d3c1724d778a6e06f4105824695cf0cec6fd486b8ab637f23bac6191e991bde19f8774878f18946bb427186760f1a02ec08d00b90226309827080b7022402d4571809a15c2353c4fd0dee079a25ec617097909c62e5860904e221aa2b9c6510d4e15ca3fec3451c091fee2e985890c1505e60bc84218c2e108220fc3450be5063e0a98271096e02ac6d1417982f2063c4bd4179883e122c32086170c1209c43fe87fb1e0a05e20c7c41f091619040a986170c1209c47f187fd0ff62b9c47a818f010e3c161fe84b695cf049407a8195147f02ac25b441f8ba62b842e58ae71dde1c2c35d8f05147e3f9c57285cb15ce175456785d315c2185c06688f508ce122c25b840b083e344455a4f058b962b9c2e98ae11fce2b947f48eef0e0a1a34782852515b93fa630b8f370abe2a642f98345147e3524349870f1ddd3f9e2e58ae71fc62a9c2e98ae10b7a058c30b85e30e0a1c3c34686b101be27e47f385f30e460d1454c8d49147d3f9e2b08fe587562b72190c3210bc519fe2be867e9fc7062c7f0c97b1fbf120456140a984ca02a27eec36506c6021a25ec48b09793d3619b8f4c9fb7039c22c8fc708ad07d617a81f505f52116609847a8e772114234846d0e7521163a3846f10893f662dc85b505e93f5e0f581ba9fab177407284589fa7032c6534cb780e632da7e6c48708ed235646a8a2c99ab0cf443f4cb384620dda658c9ff08fa280260dc05100a60cca609c0551f9908d61198cd5184208d46594233846608c411b8c1a8467304c1198cb08233046423b426184c209942a74fd184c208927bac0711ee9055e0ab80ec9f9f055c05e80ea9f9b0e6400f4fcb8532093a7e4c2f705e605740764fc7880a0ef27e1c1191f863f167b5847a9f8711d423b83e3023201ea0e9c11508ed031606281d29f83176c7dc85ba924f0e5c7de490b9216249a628cc4718a208c462a4fbf99ba32d41188cd69f7b0ae415d801e9f730afc7dc4fbb82be043a7dcc2c1003d109e1fd84269f6f177416085ba9ae717746b94fb5882234427d9cce919ba0dd464f40bb817616ea7d8c075010a06720c0c2c105e505d60c081749f5f0aac1548a949f5b0d24267855b043e153c08d84770c0e0cc273ac55b1ce93eae26281c31a5216ac72f4ccb99960b2a7d4c4591b9a114a7d3caa7120a036c5a14f05859a0b441548f04877f0e5c1df477586121dd27d2c6250ac621d27d1c70d0bcd3e8606d8c5e9f1b3e3416e4f9f89161e5a28fc5670a3d3e764988467175524a622f846d12513e6e23e8a709d9311f45ce42c38c4e0b0c08d879708f6126c1f180111d91135e2ec850c896b135c25a4f9987562a127cbc4830c1d3e561808ef78c463bda72ec1c3055239727c9c27b1a3a12b41bd4f9186d2175c20d4dbd855236f27c7c16f01b630e2313c11b067a189c1974f8d839e007a7c5c3110ee93e2633d86aa9f0f08c429b46e58dca14da3a7c5c30e9d349e2f08d271c45189e31386050f2d3dee1ec8de49e5315fc1478f41010d106e15e8f2908353dc636d86d50d621bcc1bb8f710b253da63098f7b0be53c9e13d8f689b7b070c6de4537898a14da313c6271e4d3e160e18e5e8d5f09ec68e86af06ed3e0e35482a385460b3232dc68d0cb52e6623e8b989f0311f45ad4f7f82363c6c23d4f7d823611ea7bdc52b0ac53de60b788d08d5f18c43574f7787b2398a7bac085084d3dce2e9860a9ee315941a6865c9edf09ec2c946f18d9a1bc27b6c5ed0725355e1ae8d569ed710041f14f6982de0dea7b3c5d51e8d38362668e0c9ecb125c3cb4f6384f618ba710ce210bc536f66de82ca87f3041c1fc4f6180021ce27afcf5106593d76000883908fa210a7adc46911b93d66209841714bd3d5e2378a629eab10042018ef09ea7132c2b3853694eb11f453a4e3188fa29da680cd0111c6119c53d4d0188da117c4704a25865e0cc40298f5091ab23542308a2499ff01440298330921711b422f84691215329e0368077033a)) (q (ReplayFast.packedGroup 6 0x162c204860c913309ac11648798c323f7430645b18b621132055c4b7015612ea3cec8790b290b6644c879d03861f5a07ec33f05b20e4a07bcea701fa03dc62f4bd597aa03f407b8c5497ab2f5407c8bee994702c40894ca1868604f264dc1b7044931c60db8d509867050c6194c678b4a02b42144c5180e202142144c0b87ee3bd218fc2b1063d2f760ad8122917b057c078481b803e0e8c0ee425780960124607406b84ae01aa33bc1a3046219da40bc01b074d203e1d38809803a006c16387089007330c1718ce487ff271445e816f1329055e6518ca4817b02f40ab439d87fe0e741e1443b8ab210ea3eec09b04111ebe2af8d908f57122c23b477f82121da605b80ee82bb0574078448989123b9423a473d83060d0c7c5473588fe28521cfc47708f60e7c7b547338baa125c304472b8822164473084e28e3b05ec1af83888e333b542f046e1867e1b82378c3e108e91b8617e8dd08ca7131436c86e11aee1392323c3410532188c1c7444b892e11d2220c1bd049d10fe0a781228453009c32341b9845208940dc854c8877133c2a7438786063a4a11bc43f0d5505c62ba854e80ff1bc4280402b888202d44218035006205c401587190c261c04241860d0c1201fc21d807f0e3200044218653095608dc06d852f0e7108de0188d0718d901fe03e806f1d8100ae0b883870552172416f8001016a210c0198031005e08dc03f8e250e3a1ce469180db0e0a1c0c3868bdb189a317c71a868d0d8a18cc18c834d0c321834241844b1d4210cc2188c6d059e37f4015407f908608dc0b883870552172403f80db1ade1d52344ccc705c633a211bc45f08c21d5203fc17105be0004040807f00de00d40198031005e003c6348bdb189a317c18c83730c320804291852d0406311c62a80210342094c049803d0c7218fc6c1868903ce09fc639822f18a208dc2c582251816150472b438782e2172416f80b5108600c45f5872b08c2036c62f852f0faa0c6469187050e061b5434a86c5070e120c6a985ad074a138c3e146598abe35121c3c6190c1a3d1c1a687a505620b9a0b8c84300fa01bc0b884830e320e1c0ce87330e5e054432c473388c21ccc0a88e1d1e0a1184174877e8e670c643ee816f193d1966395875506fe1cca1c3c38706023a4a1c3c809108505c60b8873d1086118403e806f0cb20e1c3d08e410f5606740b786528cb302d432c8f471c821f6232cc84308c201f4037800d033a0344329816f0f2e200a329c035006219621c3c84308c21da403e806f006a00c41c38653033a0ba441b816f0cb331042228ca88ca739041748800870f38ac1a6838706260c1c3ee438785563e0c421437f88be0ba62e08d7082e3210c03e806f0e320ba43aa872b0e5e117c01c8e4102a21c14387819d0e6a1ccc34686b102e2369c019803117ba33446388cad0ca619641a8c35106ed0ba605a884300fa01bc018846105d22f7463880f7195a06741c3837f0c19129626a886a88831294421443b887610e42548c3c85d300d40188cf4821b11fc42140b58b9602d408685d50f5d04364218599021a11042ea85d710ee032c40740b5821a0ba422080b50e32205c2eb881b101d2fde2db811b0f2e0cf46f5481b8e32032c4e1480f9002210c03e806f0062203a40bc2e9016a1c642ea8876816b0ba424180b50b96386443b40b5821a0ba4220884300fa01bc01885cb0bae200405a880f8eaa067418c8f8e816b172c1748843021a00c44078445019602d40cf8c40901f04341748843006a032c05a819f19511da601a803119da111462f44418b9620da174c10d05d21eac2de85d71e4a1f72174c84308fa0ba42eb87e285d30ba42de8f2485d30ba424188430bae1e8469087050e1e1a743588441069e1e943cb8f18888311043cb87a508ee0ac474244419ac61d5a174c5d705d105c638786b10e1a1b3c0b884b101320dea174c84308fe0ba422080cb0ead078e0f185028883210c2de847f05d2032c792875c85d30ba42eb85bd0baa1ee479287e485d3175c2de8843021a01bc03e819d05d21cac792872e85d3174c2de85df0bca1c0c36286950e0a1a3400083190b6e00c40068c9b01a21da42208d490c02181417487d902360cf419742e98552036c6a982cf18c60ba421886a787ea0684353476980621eac7c787a0888300d40198031005e31846778cc917ee328422180f70e9a110439746838a960f8a21fc69d09f1043621f884319ce04342ea87af0d0611fc23e87688d07175c341880988fa1f8a341c3430c3217cc2de85d30bca1c1434685b70d063df4725877f88fa2022341c3d908e63af442b8d490d06204a21fc5bd19ce04342e985d70baa1ebc2f287050d3a1864633847508ee3f8c1ec8ebd022210fc307834d09f2204c3ec868390361a0c40b855b0ab21dfc6d5880e98d7020403f855b0abe162a3d7c5d31086117c3d74c678c3211d473f8ebd17c91ebe3d788728f9f14b421547af800220f41d283ab10dd1b1e1d5874889f30aac18f44a588fa214a220c4fb0e9d10fe040807f0a7e162a086c8430baa0204037803500621ee430c810d09061294220843f08ea11dc7f18ebd0f9e1ecc215841318cd12962ea87b9108604346738beb08be16f401980310bca1c2c381863109f2313436285bd08be11342e987c709fa14b43e784a50b2113e62de845f0ba6) (ReplayFast.packedGroup 6 0x196c6af4fed8c4237c27f5cfbd0b753fa62ea86150c153c7678e84e89ccf157c7334fe7882616427f1c6d50d1a39ce73984e49f5715d43054579869e059c69445778af215da128cfd501860ee41284fa382ce14d27c7c1bd1b3d3e2e2f380ff0c661c323c9c34503aa1e4a6d6c33f056a1b8417e8dad07153e0e1b08dce9ebf006c0684f258bda17c41c54925927211f449247f78c4a0d0c3fb4be189aa133c29840f781ee2f826ddcdbb05953c1e2b385909e0b159421d4ef78196242a774c55b043e154a2ccc59910853b9e2dc85b505e5198e1a1838e8c7f08bc14041e987923b020e5c1a100423b040e586630c7d00f60f4802100793b961828388880f0e5c20343f38ab6093a19ace9107e60cd2361c6090b6a153220cc6c308313b5e0db822c83ef07dc1c44d7d817e16ea01ecd7d00793b56384801e9d9f057c0764ec1812a00f2737c26b0806152c31483e30c2a00741168f37044d30fe04c825d07920fd2285c85d09f1141e2858506880f0f542034c39819637e220dc5d70c2a0da419c860b0aea106a253cc3f094e310a5f0cc9f17c203ec61c488d9f722232074c0e91cdd3af630a862a9d4f124c6e946f982fa12ea060c0c10245049e09386f89d3f2aec24089729d132aac240896e9a4334846ad8d1a9c77013c0298e3a9d0f189443a4e85809e014c1254c1b866e306a6e1c55b1b853a0e02a80531d1139fe0de82449cc31574767405180a601441b48f06802f005c1d34e5780a6014470e4ded868237b2710c05300a20cec1984e1d866e0cc244ec05300a20ce444e4e05803a006c1634c1f9ce2389c36d85ab183d37f62e08deb9e3a39c26e8c33b1ba2086c7af4dd1803e0484512498588fa12044c24dc580a601546cc4db3843e0cec1388dab849a027c6c34da5868a07541234d9b855e0b326c8c40308e9069e0d081a7059507a60d081e89af7170c6ce8e129aef09fc4994d63831612ea6a9cd7b09c534a62e1832099eb127c6e9406b813201aa5f8c2ab17b3083419147458ab613542a747418996159c71044d986123bda18ec155029e3b7a161c4d50b02153a13fc52112720b0c28e89370a3624c42e984f7063a24d426a85810e82233c13f890109b217bc1a2860b06320bac2dd427f926a160427b851b1262147449b82c30a4224e413f84d50a9e082c3a088cf094a23f42e9861906020c2430588e3069a36cc5ec44d9863a24d42c084f70a3624c428e89370586148449c827f09aa153c1058741119e129447e84d905fe1d144788bf10d55136618e89350b0213dc28d89310a3a24dc161852112721d0446784a511fa238c67a87050bc616a426c4cf5863a24d42c084f70a3624c428e89370586148449c8741119e129472588fc8e8b0bfc0ea88f10dba170c6d247418e821d1445088e305fe0c2447889010b8609ec2f1870b0e1e18c435880df1a3a164c1bb8143012e0fbc1aa8572863b146c498852112720b0c18e82ff19de23c236ec34f1a360ddc1058ee6863b146c49884c511c60c7426c88fc880b1b64271431d91c6146c49882c30a4224e420286191f56233c18c81ef0bde174c1b482bd1e760bec05e86dd0bc616ac24b8ddf063a1a4416646dd8a3624c42628e82880b146c498852112720b0c2028301061234a447144058a3624c42908939058609fc20282ff11c63eac46784c50e4623f426c88e28ca7131468f85e2880b240449c88f10632170c2f185f30e0a0d1419c869d119e00ec47e431d8c62147449b827f0a3624c42b285810b2624d413a865285870b0c29089388587174c161893509aa0c74471840511e20ad42dd4405863a238c13f82c3126a160426a854f0a3a24dc36e85c30416178c382867b0d3a346c47e821f035e233c0de8238863b0b0c49a858109aa09fc2a7820b0a3624c42e9840511e22f6415488a10e0a233c34e821f11fa0c7468d834d1b8a2402202c2c3126a160426a827f0a9e082c28d89311142233c10f88fd080a0d3442e8d92880b07bc2c084d5080a0bc226cccf109c50b0e16188e319ea146c49884d91a5313144788bd90b860aa438287030b661a3479f4d1f8e0a22143814cf58a3624c467a8e70880b174c28a86110a461144202815f1b35341e30c834106c237b267ac2c311c623f4678c6db0d263522161c2c3119e33c447882b50ff933c628d893119df33bc36c8e7099df170c38585e28e8f0d741c546dd9202186443a44d986d23ba2161c51b126239c436986dd098a14cc2e982c311fa083429d83d919de22e426c82a7019e3e1447144d98e8e210c38485bb09b23b1a677c125123711ec2d18474858708bc1618cf084ff246c28d89310e8e210c290893919ea0e8413f88e31f7a0324780427f874209fc47885c31142389c467855b126909fe3a3884304fe3b1c6774cf58a36148449c8cf511c6341c48583a7072e193a683c51b1262341c0e188cf0ab63b1449a4d078a3624c468f84e899eb246c0678cee99e3246c677c4811171339e0de8d2899cb160437e4bd99c0223c2054c409015118ae2ea84a10c1909fe00e801904a33ee4785402d804e00a40168bd88393024c12881a3004208c413f862b03911be61ba82550df1332638e83611d0e0e240c6867e9987156c10f8331065a16e4239855280bb120402e4cad817211da3c9c2ff1ba10fd61fa87928ca3050c04b8650994b)))) (q (q (ReplayFast.packedGroup 6 0x312c62f8439086e11c467b85b30d92218427d83950d6a1b5c62e468f90461c043478800987301f40a8c15118721eaa41bc02f0062043c06582ef033d20be737847481230244049863c8a7303d403e806f006200bc07b819d032a04b43d544ab8e0e178a133c8230e0220bc41b8163006200cc178834d1c4a000403e806f006a099c7b08195019e2fac29c8467095620f2133c0010196099c2408838906f00c4017810f01ee3d82417c0011d7620f43f08823006200bc417834d106e036c7b080cd021e2fac0b1868e906f00043f088230e02389401a8033006200bc62d8bd71896317c233845f08723d844218c61019a043c259860717d6058c62e8c63187e34aa417c001107a1c0471280350062200c62d8c5f08be10e4421848b18c1200e41780350066200c171843d198d20be018882f18b210f4674482f806a00cc018880318c9107e2af841e9057122c4214823904620dc41185230a5220bc1d5882a99f3123c70c48378a5e20da66dc035006621ae26a85811aa90cc62ad821f10620cc42dc85f30bfa21aa63bc6db0d26393a62ac33706ba33fc7fd47e58b82170c3f24c53893611da621cfdd073530ee1888ff8986f15342a9826b193530ce6198af308262bf2619c40f082e2c2a618c47d15e530960b6863d0126041260ec2b1055628e2608c483089d2e4e2ea83bd08b11d0675e8fdd1fd1023e1b48d0680d70fbc035408d811a309404c8c1c811b02340478cda8b1f011c0268c10895f0cec19644ab8bba1162254cd050b1e337a253c04b008e013460c4157894e12bc0ab83751885129e24184ab0952129a255c4ab18d912be6298c37095e3152255c4ab1881063e30b8641031e12ea33bc5bf0ace3bbc1098ef91c3e1c2c33b86310132164212cc6d51ce1084e2df8740834b069412c8212828f156c26e821d0a9d05060a381450282052463b4147972604fc0a38c3a972730cc618424b8676087c12549b5a00626d423f8b928d07100c341471b80a61c6a194c159065203025adc2fb06063b3a30dc61b08e9245e5ad84811345196e50688c913da196c4ed45438a8611ea216c0ad085910d621a890b16f2118448b400599f232d46798ced000a331a80cc61906ba198a054ce4106c20bf4054499b921624bc5b7846b1765262620584bc92ff06f46d3496b8692406419d89890682266c1a2896b203e25fc811901c9faf087426e8fd6a0470d34810c5d70916190280fc34f203b35243458da109f204443d5463788060f8a084c5cf0211127e1a786371f950ef62ea8397093e0ef280dc5811bc536167dc801f09ba39da11bc23706f1223623e89b081d31244074407980f23ee42ee8d8511191ab60558195097514e61bc86ab0d5a1a34383853893072614581847f130540661a489c29e530d2419d8f28a00711f424089c89f970d3c18f4dc1860e37027e1ca8312ca05ac52c4f298bde125c3998f2b1e513eae24b86450baa378422b4f4183f206c41224ea98412346412240b5816a3aa25a4c1691692271c0b38934920f24dc483816b11813cae1e984749e53125c32285d50c1a3b4c0ac80c09dff125c39986450baa11d46f0845b1cda160476d4eed8aea1cca70bc5b71dad127e24f8e169d57030c00f4e8f89aa400a661c33b1985379e1a18f409b6b00647e14d838c4a3bb26b1c6251ac5341e30a8faa8f5f0c04683429985321eba1fbc3f71bcd05c62ab81708e3b0c0c38e46b98abe1ae267ac5d519e9095e02382569aaf188c79445cd8b823bf21ddc5cd07751ae61a08fca8ce70cdc6ab463f893a3bfa0f4c2bf1e5500160f48005184d07a60d081e71b0618e401181e917ea01741028cdc800b06840f386610d0e09740de81df000a337410480990b1e18fc6da400589fa3a3c6c186390ce600140f48eaa8ce713f474786730d721b5c755c20517e9265e06384b482d33aac0b4816f132d3aae75589048c9f125c32790179db611d2084c1091b8140562af8d32a01f0d3c8094f8b86020e6a6e9c0db1f150e6e30c839a8af715ec37e4a878936374a53ad00f14ea2a1a809c2b11ab9381e31283431c0e1fda807c48b201d387e70f85e2a01f185c807501183de3a8a807c4b7201b302c23a4fa188ce3e82805cf1b08e91b4617286d11a3500261cc80089db315841a082911db140260558429096d211615e82bf0246211268fc5bf1a3d36e620b8d109a3f347c777464383863aca02ec66b0c8601746dc50078bb21162802c5fb08e921e68028087093a21e2802c49b0b0637ba24cc49903a5400e2c08de30aaa156c3e64fc98bae3f22785ce33090e3f346ee80b91c320e6460586e70972041c6f08455057a3c2c6a343f9896e0fe425d5001899a3c5a7ffc459016e3ea2203c64f080e1cca32dc0db0cb53ff611181ba8bd7283c23e8a0a84db184c2e841f1841209b40f8430b8c3e0cfc18582dd0b6e17aa18ac5cb06290f2e1b08dac873702a43064109874e006c1cd839708a611640af810901d60f2c73b4ffb86ba02a47a34ff9831a3fd23a3c619066e1d1a7f1c4970f9100a60e18fe2804f00a401381029fef117c01c4ff5853a0e4a2cdc59b0b2e17ca665c2ab19953af67ee8ebd0cfd02a630c838d071602a43054927806a249a6cac26d1b293fce2ba86fc9fe3174c306466d8cda18327f7c20d1ea507de0fb8ea29c07156c701465b81fe) (q (ReplayFast.packedGroup 6 0x3340cf846d08be3aec39f419f8bc21c1436a84e908fa21620cdc5bd1d2e170c2df85230fe9003e04c8003001e14a42918320801f0264001819b001e00443d785290a4610e2007c011001e0c043bd852911421fb2007c033005e003c104852903b9066e27f80998006067c44b8523114600440cd8301100202643ea8eb70db61a4c6af419f8a52000a0cdc0990faa0044019802f041214a429181bd112e228c6e486db0d26369c3a3881e813300441848f4d002201f400681570e8e048c3d540039c4a3d740088625006600bc0068003097e06440c580d104fa21d410484f1013203f607e846f08c61cfa07ec73908ce20f204cced10c9214c2001cf5d033606f40088625006a00cc017800d0002067c13e809101a203f404c81d91b16211c66e8ced17ea33cc663808d1df2094c1f5800284fb00440068e42833f000400880cf02ae2fac18082a10fc1066e0088033005e0034104831106020c2400087e117d603442e18d710316406440341578c4a0d0c33441518fca178209ccdf11e8903660088031005e03560c8887c81330044019802f0522066a048c011006200bc0c8810e80b7159c7b7403d867a0f42012c5611a650046000808100de004402d8099007a212c0488429004900f641181510002004402d8099033e14bc10085230e9a228c012840b1d7621cc2e08d2308ce1e74385870d04ee09f431886cf0b2200f406a80d8807b00d4018802f007a2ff42228bda807b00d40198031027233346348cb901b600f209cc03300620fd42228c4c81b300d4019802f180a33441fa8d0881ab102c0cf874d1046120c415816f096102664278523113d0246290852310a100960008011012200d401880250272401c291883c8123146c294884a804b177c02d81570856024429185c10bc61c2c31887050daa00440cf8001006a00cc018802f0e9a062444582a308ce138c2c985910992131c04c802517fa2fb45ed83eb01b23afa012c035006200940108ec10c7618e406a86b50dae31a2048c15702a217042f1870f0d62080c008819f006a10dc291874d08ce1b242548565104605442f187050d3a1b541018011000200cc018802f004a0804291818911161e54151889b09c6156c13884c10b5e1324263854f10261a9c105832317da313404880b1004218ea21bc5df00b610ae2988cdb1099055e2e080110002055c713884682af389c291888a80b7004402d41399d7621ca02dc0010a3a14b442540118b6614e40cf815100221d443aa88970a5a080c26188ab00b61d243cd405b904614e43a880110a5a22ac2d98897033e1d5402d816f02ce210c4b588650d1e10da02dc5390ea2004429688ab02a2080410185b3112e067c27b807d00de04e40ab819d0856016c635875c80b701f40cf806f033a0d240928151006600c421e876d0eae31246278c57026e008402d8c0c8edb00c4017875717bd10f603e819f00de06741a48755006a00bc07d8757180210f437f88768eaf159c21bc5c9115110ae03e819f00de06741a488ab09ee10ac21b87570ace22a43b2c55b0ebb185c6994757824a067c0a88033197a338c669802100b604dc617442b98d619d20abc8ab02720d240cf875509ee00d40ab8ead195213f465780cf18d619d4015cebb0055055e1a4819f0eaa13dc411808100de00d401980310eae30d461e84fd188a31ac2f986750bf617f4421842b02ad1d5e01a802f01f62f8c21e8cd8827321940cf806f1b0e1a3c454855b0272093a3a8c52f00211d263648e810d551a3e2b382590de616441f288a4802316cc00883a68b6714e429485271c4914e61d585b30a721a3c0a882030002211c41c85bf0bc61c3c358819f1ec21b243c2856109021d941a4847d0cea210a347c3ab033e1a3c29487488d1f14a42df83ab0b6614e40a885e30e1e1ac410186c90d1e1e42364c823006200bc13d8bd501bd1a3e411819f02a23aec43784670d1e210c015816f05fe374c3f6468f8b7e178c3858631033e1a3c363c617091612da347c40b0b22159c09c888f0b93156c33a45b3875600042968525108d14e6000884f0a52224a27dc34f1966346a238c46702ce374a21bc033005e3ac45f6419f82a20c140cf43178b7e159c70f42a39c52222a0cfc0cb033e0544186831705461ddc24088648547170c2f187050d1a357c3ab84810f65099e30b8f72833f032c1ca40b5819a02d20cdc1d504110546380853902a21d541338185830a1cfc2e083a50e920eac3a68cdb1c4e1d420c2ced1074a1b1c3a6415182a201f40378031005e043c065819a82a300d4018802f021e06140a8819f1faa1db42408852833f067c0a88437005e00c4133810f030a11c43f282a288e300d401883a508b23b442de8d97055210e63f683ab0fe910de13380cd0f720e9476883218f860eac3e34151805e00c4087819f00fa0c840668437087205443d0443982c6208c401834d1a5110de24584388643067c2e0802f0062099c087816300660c841788436887300d40188c5b18be10e463044378b820e946cb85e30b5e0aa43828e810fd90c86411834d06410a8e4118163006600c421b82f10bae0d3417b8379054e0a8a21bc447072b1d7424087e2833f14e413383c50e0200d40198031005e043c06680cb02c61f540cf84a3106e21dc61c8801055217246af868b0d1e0d344018c5b17ae) (ReplayFast.packedGroup 6 0x102c136840b0a42102c1de80cf0d2e06143bb84070b96184c3b880350ef634cc2ad849f02220e7c23d85bb1c0a3daa24fc49f0ead0ef62e58613077a3ffa3bdc77b141d1e16557847d15551dc615587708ef727b4506874d1191101e3098a63146623743a6840714c11dde6188af6830b0614205477184f6070c1d98eb315651db65ea8c988d2f102c4878b2f019e29943a0861305de2d9c2e88af915620d3c80986970d1a3b323aecb2908fa2cb224fc47d155624240b7849e8eaf2bdc4868aaf16ca0d3c7e58e3720251d361a7816f1aca404a205c0cb08161d44205900b0e9a125c05a474d8eae175c20580cf074e1c24153874c8eaf033c3aacd35101d1d4e5b0847d16ed08de088834d046d1d465b1847d16f11d362f387050d1a0b343a4ca630e8711f452f47419f022dc2397c72f14d51cfe5b9845f16d1102e245840a8e730aac2e08d968e5f070c508440b9c8e185c205872f0bae063e0c78608881701dc041840a8e5f34d433647278936183a32accf50ca91c6e1ae8e570c32198c6f3817717ee15ec30546f597ca11d22d9c29d0b651bc60c984be812b122c04a46d788fe26aa000c0010e351b3e0008c428d93000462a418f8002063a35ac0011b091a9e0008d668d3700047554079800201e2347c001132d1a2600088448cff00047034669800221e21cdc00107350a36000828c84a3000412844b5800212d226bc00109ad196e0008fea8aef00042bb465580021d02326c0010ca919260008ed48c7700046e8463980023f02268c00109a116ce0008d748b430004664459f8002206a2ccc0011fb915ee000867e82eb00040ba45398002304a062c0010189147e0008ec68a2b00047de450d80023ee2278c0011aad13260008f508967000478044b1800236da252c0010a1911160008e68887b00046e342638002098a147c001051d021e000808688730004692401f8002007a21bc4db1da510d60b18988807300e45b2442d9a7a145220ec6151be10f1e00083430916391c1e386750b3e108c20e8fdd1b5110ae2ba86151b6218242da85d708ee0cac0b8425b8aea122c07e825b1b62175c0b8832b0f55102e000808518a21a6a1cac5d707290fbe4c4859087af122c1eb43eb8916185c1ebc48920110f462db85b90572341c6a8817084d32dcc2bd8aae845b08b444c82690c150f2e30a841e87670d3c2d0439580020d847c543878bae0f2a144c0010c2a3a9c6f4828881530cfc00085d701510cc626a858103de3552190c4d50b021552189c5d30b023d2480d42e186760cc2151c21f1e423ba213ec001067a046c7be83e114490986130809f0549097e00086f1003d096e24585b508ea151c07e425392ba070c4d14215940a232432d81671291067e1b48f148337055c2dd41858b96050a0abc0011b7d0546000848b0c2e02ac3d58143091211d425b8db70b6a4034214822302e1050e000848b1c8e063c07e410d8b02129207ec48b1c2103660008f8c81ab11cc2a640b5886a266a04bc20b1e09025630c835d1fe2183c19b882f0df502062c08e7a80fb0c441c4406f86c20eca033c55b0be500d62e5861303a619b2019c49708ad00c626a85810a9e17b473d402b8286387c3ce825f07de025c32640119c7e1782006cd7d01d90006000801106261c0400040078996147a001c46705d10006000800d0022001c00183d7005600be3128d588007033c006400180220034000818b0c4a0d0c001808118ce12fa000ce250022001c421802f06120c040008f6117d61f842368c02805f210c712800300220a7c0038275005e1d4c39c874308d2165437a87070bc2170c749872e805f0004001808100220a7c2168843109e00bc1c080671d2900be4218e2508da0034019803105e21f842e1802f18b2330417080cf1ade2faa017ce25006200cc17887e10b86000c008829f109e02042168275006a00bc0378c5b18962f5c62e825b012a0fd470f406f908600c401982f10fc2000c008829f109e020421682e3198a019e2098838801b001c0068727021a33e4033400d802200341848031005e03dc033800700fa01bc67c8196801b003400380d080cf003400380d11bb2001c008830900de000c1488067006202d43aa879b0eee21dc40080db1812016443240b5800e02d407e8185000e03f423383a510de0eac2918872816b1f942f2870d0c660e540038011061201bc001829100ce02d4393873f002200c462f8c2710060e040958c9e816b00441848003006200bc07b80110066058c1c0868901fd02462338dd2800f036405a80910006004410182910196001c00180110522036442180b5012211a422f80cd0f721e2c41e88a10a5221ba003c0d50e0a1a340378067108603d40088033006200bc06683870fca055c0a8835d19d2331c5fa8c5f000e309a0abcd711e3105463ec8d5f0f490356008838702a102d60088031005e035405a4091800600441018031005e21f404881830b31003e31281910719000e00183d70022003c1a18215000502662458d62801f003c00680d100060204037827d01221f3c750400f8006003c008833f061218941c984b30b3a020480483d70005003e00183d71d41000e0cf800f0132000c0088033005e0c242948209033606f400881571c5221642408770833f003c04c8003002200cc0178843061214a410481bd0336))) (q (q (ReplayFast.packedGroup 6 0x11b451448a3971e11fc4d8489f81960ed244dc3a10a29226654a847d15250ed62ec83b51ffd225e24c81191e210aee15d8fa8911f14541a3485990b2223a449cb0f08ce23f2447c97108fa25d2446cb370902264a445c4811e2521f62e085c3159921e62408b9e90ef25e42408ac090e73754001482f8b6a20ba194c48b065121be59d84811331190653a89e714ba2114527432986521902432cac5090225f2430c3a30a29124624883f890b311fc2408abc90a717641d383b91ffd21462408b36909f11fc5a24849909222ea426cb9917851f8e3f18b1490972b4c23e8abe9093120448e484792ee120455f4845841a3482421ca5708fa294a41ec3a30a3d20e605e81f4906f01d425c482f89163cac07e482b8bae0bcc5ad8e4090470e8c2868e771006134240fc4971cd915fe1b6857f1b4513361d184cc903711f45444813970a12044de48078c4a34c2131c38d0976098c25f463989120f8a266c4cd0c7100d605b80b900690d7e240895c8607133c7db40e386060d7c07182f0900717747ed480187fe059c0b589328f9f1f3c3ec44d389a61a6a1b7c5d706de125430647f589022ce23f6c5651b451f96236845f12551f8e23e8b048fc311fc4b247d9938a12045c747cf88fe22321adc33706b63e523e3c4770802246a3cdc177022a363465041b9837215423cacf0316e91dee794824c896b032425a467f8cfe2d12378cf9b150510e621c86f1010d1dc672084090df901be181806e8ecf38c4544448f88fa2e220c7c48f031d1d5e064801e8ea7064c3a0c301053a0e22397c3a10d35063e30b818e8df302f417d46c188fa2e6a2c4c5890b0e021a33fc47d166d19361da8fd48c7b064c7fa459b9e662dd2149c3110525139e15b83090ff913664a48481141510b619f84d880fb064403e43bd87c2153219ac11108ed0ba6312818b0cc50a4e3128e5284d3062c722867f1ac5094e2168de2806b0cd417d4009893a38ac0ac8476800700d429580350c2a000c1298009012a04e44e140d58aea155c6838db10b6e16d406a832e8013094c00489ab04d21dc2004c2530c7a284457f8b7b000600d430a83431a6237c45be80cf0e5e00242cd8ab88013083414982b106460444629800908f50a4e262869f0d82139a134c253077a1d4a129c00304a600d404a86f884a70a4c00180350c2a1e4417482df0bae0d843d78dad0b36094c23f8af7141e09a4531828f8986070c63b84e484a700d430a80030bae1ebc1b08dad0d323fcc4d38949134a1d9c12985bf051e1e5469342e9806a000c3c882930c9a19643c287770dae18541a18df105d21d2423e8a0b0fb22d7a174c2b105d2298a326c791019e1b5a2cdc0350dfa0d8430a83430b3636ba31ec0350cb2000a2d0c4270c9a1b0a249c48116ad108e2b286a4877b00d41e3800285270a4c3a0428f8c2a175c7208303150e127414785a085270a4c5328af91092000c01a8615077a06446c18495092612fc14784230d2e01f21dec2ef16ce170415583bd1add0a4e0678916800718f400180350c2a054409c82928c7b1e443a88003800618f401a86f98c2a04e436b463d82a2000a20fc4950df1000e001879101961b5a174ca0f1f0a2dd201cc4c31a3d000e01c8003006a0ba44648615202a22d4240890885d32374450890e807300e43c8875680730b2401c80cb0f3500e600180cf1169000e01c81250dae00e42408b63006a000c01c82e904b7096c245861a85d300d430a8f3709020bbc09283391fda245c5058b5f16ae2ca424584670b82348c0b3885508ea1c1431e8b5d07b21b8c77c82311bc9000e01c848116c600e424082ef006a1854174841f00050ba601c87cf09020bbc1748b571a461c14371848115e6282c5af848b041a3dec23a42e98072049448b400395e6297c0018b5680731dec36b877b006a185406787c7007204e619e8138807300e43a84237841a14da01cc0390c2a405411b88a10e9108de2ea8a0513b6283c4fe816f046d00e607a8615202a02d417487e10fc61aac3828d231cf200e45b48699069a1aa459547e38d1a393c3a447e194862bd40e185c11a6d0ba64ed8a0d05d227f23e3c77b0e8108de24b8645046e18323bdc0350c2a0bbc3e387e11356268c4ae899f0ef63cdc28e89491df626923bdcd230e061c142e0895d134600d44c0851d0ef51f867cf87908fb3131472e47d5a01e346c506820d16d51f3e12d80348f8f00d406789ab134614741d589a48f87122c72047b9862237b23d9c43d04891e96652860a8d5b12cc298463f8c2e18fc24586ac8f433524519479b819a25723cac9ab116a11b44d0403587d600d23c8c6170f56122c74c478b891632b4068400d801a0bc23bdc9a5098622123b8c47f16f100d601a86d68ebb25bc23f8aae8daf1b5c3abc48108fe2d6236bc9a108fa2672149c6d716f10a161428293010d1d562408b608ea72d8c24089aa8e9f262c308c481165106562e985810c2101d603a8085032900d67bf803484870d7430c818702ee04b476f88571c3a16dc000860a8483061c0bb800102363872097c35d0486090480c812f1c391a5e7198598893f162c3074035819e005c3aa803508170d0c1ca4407889614fc39943bd96f6243c2338b66807b0da401e40359efe00d2136c7111ffd06162628f3f0e9d00d60658035030a1d7201ac1850ea6) (ReplayFast.packedGroup 6 0x12047d1834d157617342458422886b21f42f0870b0dbe000c1188b5087e325f44b9800712f10f6e38286d515ba3adc57040278136139c0b483f1004e10d4428823190fa37aa013c00310fa1784382870d0c661c3c358843504621204013891d09963e8c1a686210ae22e0a013c87d0bc21c1438686330e1e1ac421a823109021b8c36a8e23098e009c4658e230996188448c85cd0916159423a860f07b20d346598de4804f37cc0b38fa306f6009c1ab835507b612422b8c5cd09163942248c091142508c62408b970902163437186d51c46286448f81671f460dec013835706aa09e41188de50ae214da21ac87d0bc21c1421a80030bc21c1436a84911ce222ea248c4cb0bc21c0c36286950e0a1b5475b89bb075e17342458ee30b6110d636a8e7113990fc643e85e10e161b7c38286d5000612441f887f51ce224f21f8c87d0bc21c2c318843507e237ac468805b127d0fc643e85e10e0a120400186d502ce39c45cd870f0d621c2c36f800701be288a1edc2790462379429b83f107b510d643e85e10e0a1c3c358870b0c621b5433b894311a6347421a80de8cef059c7388a2f01be2f42248c87d0bc21c143718491128e264c4ca89991fde19da248c87d0bc21c2c24883cb8e460f2c46047238c621b7c2b380071ede25321e5c4cb0bc21c0c362869513820ebc06d85cd0b62113c2b283ca8af3185c3074491937a0fd44e643cb869a185c7cb416989ce21f42f081690e0a1b5443c8eb70921076e0488b8682d31c1436a89d31d6e273a081c5df0a61026e0ed852509ce21f42f087050daa177c1e58319013606640b48c9e81370f2c0ed855f09ce21f42f087050daa1884391809b020615e457c848110fa35c4549457992ae25e44bb803912d9040e53a8d711531026e2ef81db0abe1884391800307960c64273887d0bc21c0c34a8449115e026c0de8d271156292c53e8a59201e239204dc55f0c421c8c60185e109020a5438686330e161b7c2bc84cb120e077c1048037013609141058a531a4223640b38fa305c6040a483c505075e29b22bcca5b11ce15e452648af915e2bcc45d89bb1326403c4c348af92c2256c457900f12b123de4b38af3139911262f087050d1a2d721ffca8712ed0f2e1e581da8723157c1a2887e83b7139c43e85e10e161b7c2ef8b5b03ae076c18c83910332327c5a483ff16ca241c3b3844902ce120443bcc03153d11264cc816f13910ffe1ff88010fe90e462ef81db06322d6c0eb84e710fa178438686330e061b1438586df1572293c43b84cb16ca2adc5548a4112fa2b4447b87ff075e3bf47d18d7102ce35bc224856d029a15bc07f8c25072238ba527c5610bc21c143468b571abe29744b488e90af2293c19d867496af15840eb85e10e161b7c5b28c0316ad2d9626582130ace0c5c105850304ea09140ef87dc96af296c4738b5712cd076e5ad856103ae0d140ed83a30eae145416e82031b4a086c3e341cb992632ac64f81fb040e32545f381cb07920efc6544b5f8ac219d25aecd5f14e92d6e2ef84e70a612d5e30b85790e4629325a8cadf15b62b740038aca927b2d4c0038b408923273c49e8b5108e22eda20fc617083d101e2f68406831f17540c743298b6e0ca2074c0e909211cbe719872e85470cec15143878c320e1a4f4c6151dd925d600d8db486df185c1b7458f8092163a278c34309e11a26160868883ef0c040fb488f8ab636ca1fac4631bf9097612e83f48c77388431d40078b8a001a062c0c5111d230e45084c513e227a42e088848fe3230c01d88d889cf146c4ba8b570bce1c143468c03059a0a9c76287f109ce031c259497594862d5c2f387050daa25d47388a5892eb2d6c52185e70e061a542738a3b11ca29f48078091149605bc7cf897496b7179c38286d51ce22d5e28d8a4316ad131e26384e296af29d42f387050d1a1b5460182cd15ba16bc2714b2f8822347257fca7701be277257cce7114752bce2f387050d1a061255cca75180605e2273c4e71486177c18c85e70e0a1b540cc8c9f0a3605a60b48ab9159b300c42c4ab99ce23f0a0b4ca7502d2300c56b44e78ba6050a04ec4e7013906c64908481117d0276148830903aa0d140678ab91e8206c46c3809d1eda369255cc7fd03aa082404d80431cb601cc70b445b9db6116a3e3c91b07c602146fc87c686530ca43d54ab18192226c2594a8792e637f44bd4a6b8a46000a493c0c901b1135e49384d6948729ac15b889d148529ae0678e331236032425983990a2929962e18dea948f3cb456b427f88d211bc13f45b181b616c46ae4a438ba612d42dd4a338c3217ca512c859135e170c7138f3494230e843ab4a05916227f623f88f0908b21147e5834f1cfa04a44a69013115926ae1ae87a493471da47d0499b95aa11f4560499788fa28d24c4c97508fa300c538497598062a0a494c9291f3904b609684b8926724cc4dd479b80e21e6a4b8c2b117b1123e2478bb0906f121c6ee900d106e0f8a49bc47f126d25ae00d83e2926712045c1492b8c320d747f849179596119c479429386820a44149490f8b82170c565490d8742147a455c8ab0d261c3c2f288c98b8616fc56d48ab9b4e384c54b48a994ea295452389df007628da2cbc49d08e9056e30a807106ca05dc733866302b6165c352462b8c2a18ac2bd8fe890fb16fc43e48a591a6)) (q (ReplayFast.packedGroup 6 0x21f40498149019e072c07f82110a4a132c2f0870b0dbe03c410a42118292132c43e8efd075e178438586df0e06084460185650d8a1a5446d80db0b620f6c2274211842a2bcc49e40ff98062952049c2110a4a077c04980ff01c2009c273887d0bc21c14346825b1abe1c2c36f80071e8a190212dc87d0bc21c2c382868d1abe18c436f8a8100b61242108c1df0126038401384e710fa178438186950e0a1a341088deb1e8a357c472900f14950846382869d0d1a0844113cd5f14f908467a28af31151077e067802681ff024c070802709ce21f406780ff0a4a1784601870b0c622a3c4f28d1d082229ca07fc5e10e061a54382869d01fe077c7a28af30fe2403c52641df98062a32070c0e1004e0d24273887d0bc2077c439870b0dbe1c14346887d0bbe000c0eb80cf063207845b28d5f14d107866378a6683bf0d2400185610cea166a070c027020a03820e5cc0314b50386273887d0bc21c2c36f802701c205240678c030429052643e85e10e061b147d38b4316aa0ebc227848308ea074c08c8d3d01da31a2070c02701c2041630a901481ff29fc5798bb481c3139c43e85e10e0a1c2c36f80270126033c34680e101fe357c2bc40ff81c2177c27380270126033c18c887d09960d2411785e10e061b1434a870b0dbe03fc1d780db201e14142d8844f03c20d5c24181050f2e0ffa082c4cb0b9a15bc2b6870b0d761c14371847d090a1b2c35b82110a760f9468840ff8bc21c2c318810515022bcc07f8b5f091d04162f0870b0dbe159c5b28011037a075c7148b8281c3139c2ef887d0bc2009c04980cf063231bc5478a7310fa178438286d51ce20d2438186950e1618c4208859504ea03840eb8561013503860708f9f131103fe5dc8b830ace3962070c93b176a403c58f409b848e093c68c87dc8127009c273887d0bc21c143468037819e2d72013c4e710fa178438586df0136009c04981cb09022a7c27380270136024c43e85e10e161b7c0e5870f0d621c14346803713da23ac3d081671522037c3ae825b156d00de27380270136024c43e85e10e161b7c0e582270bbe0c6401b88f3118a228446b403790fa178438284810e1e1ac438686330e161b7c34681671f460dec13a8255146a366c6b782d1184a041407f85af037a00dc0a4820903be0b8c28283af075a1f9c07042e393ee228456d41cb928a255c4bd896f07e2228429289768127009c049848103960f2a10aca5514b6001c52e41cb86f2139c43e85e10136009c04981cb05c60854292870b0c6210d4488805b122910d638786b10e0a1a346af816701be29a2171c3790126026c01384e710fa072c29285e109021c2c36f82e3086a15c22bcc8e9000e23822b8cc0311cd0b8e17185e08923277c00389e686f3024c013848106f20f2e6018a5286f3024c01384e710fa1784382868d039612041bc8d5f02ce02445364379923a2bcc46f42e38e1e1ac4382868d1abe059c57f41cb980629d2049c0270126300c4ad4093804e024c601895c81e31c1434682e30e05024e07884e710fa178438185df004e0c64049809b0e161c1429286310d1a072c265872312d20b8e79f85c683970b8c4a940f189ce21f42f087030bbe009c18c809301361a5447b88af00061784382870b0e4603c42f087030d8a1c1436a8e71117626ec06d83af1822186a078c9d112aa00a44b44093934e03c40cc8b49193d009e27380270126072c113c87d0bc21c2c36f8fdf09022aac55d8ac1000e149443241cb8126009c273887d0bc21c2c36f897b12de14941f84093804e026c273887d0bc2024c0e586d7044e124429283ca844f139c43e81cb0dae178438586bb044e26444ca898f1a2e2632113c1cb0126009c04d84e710fa178438583790e4614944da41cb8126009c04d84e710fa17840e582270c22139c43e84918a4a178438586df090221bc59c80071665089e38586310902149411383cb1416016c5b043cb8e0a120438186950e161b7c371869d108a089c1ff83cb086b246400389228797059c7d1834d07950ffe585800716010f2e375820b01223d4c5c44227923e059c1ff41cb8126009c04d84e710fa178438286e30d3a0f2c4d2898b129200ec4c083390916375423a8f771351024e01381d909c2139c43e85e10e1e1ac404981991692149421281cb1e1e037c4da4093886a009c04d8093044e2cc221ac0270136269c4d9809308fa271a1ffc70f0d622e8406f8a188797026c013809309ce21f42f087030d8a1a5438586df079626544c788b30996001c1d78efd01b626642d8844f0aca0f6e1a684830d490f2e04d80270126139c43e85e106f214942f083cb0e150de6385863112a61494171c9d5165e26c2049c4e710fa178438186c50d2a03c410082e3168624147d3809285c7139c43e85e10e0603c4113c4e710fa178438786b1090206c450d81670a4a037c5d24201977625042388b5481e31b1434a88bf13a626fc06d8093875e113c22685b1090616b41a685cd0aca15e2013c0270126139c43e8deb135d024e2ef81990136139c43e85e10e1e1ac45a48c9f0a62080410181fb040e16346498c99192a2f9c0498713192e03c46208fa706f20b8c52340f181de03c400c8083044d009e273887d0bc21c1436a802707b610d41ff84239ce22a8a1ffc87d0bc20f6c1ff84811582000c24088ed0996) (ReplayFast.packedGroup 6 0x842368467004e170c5a18baf01e2178c58887050d1a00dc31f4027804e03840108101029623b407f8481116103fe1d288eb074611a407f88f08297009c010810101c223bc23183a511d5040601380e111e604040a588b105de27f20a5c0cf183e235a080c0e1004e23bc2e08e2711e50386080802108de009c07083a51d110386080802108da11bc233802702960bbc070414b88ce3a7a080c021004e119c237846d0202052c17783a51559052e1d28aae82030084067802708ce11bc23680e105de119c48b8c1f146d03865698ac9155e0ed41d58ad4804f008401380e10202193c1d2814a8203038401385c30042033c08085e30e0a1a341d282ef1abe238423188dc81c3009c07085c31c4e2122070c027019e170c2f187050d1a33bc6af88e4804f0084237846d01c2009c078814d05de0084233846f0b86178c382868d02ca05a4249899e82d3033c6af8a6082cb0e94070414d874a2bdc5ac8f450299009e070802108da11bc233802705de0e9459540e182ca0bbc01080e1019e119c677893282cb03840678a2481370e8c04d414d890226820a5c14b090224642318908829722dc23188b48293357c78441018b86178c38286d509fe238c23488dd074a39c447240f18b86178c381869505620d3c17380f91a51038601080e108ce0bbc2e184ff1c4e29f2070c46d0b86178c382868d0daa357c7388a82804f0e945964021804e03840a5810101e20524010414b804e03c42f387050daa39c44234149874a3c2a080c02701e2216207fc4991bba121c12486e681e300ec010402780420bbc0138f35019e170c0138448813714547694027804e146c0138021074a026a06ec4171e0d00ee2ea89750932112c24b80eb08b5009e0138021019e037401d8f0a81bb009c0678a65135d026e2ea881f1f9e191201dc3a1106d009e0138021013600ec5328c0312ca23947d1847f069a373c541403b8b861784382869d0d1a29946af89e300763d14525409b8b861784382868d14ca357c52c40278042026c53285df0632214c2ef85311e52157c01381bd1af629c423e887f1505026e01085c30bc21c1434685230a5a026c53280dd1abe29c206ec5e10e1618c438286e30902273402d89d08137031c1ea85d51f51009e14a855f01350086013852900420374070c17915ae11f456140dd8042009c273887d0bc21c1429682590bc21c2c31887050dc62b6c55f8adf00b7159c73183e50b2100860138529004100ae5c1847d17550086010802709ce177c067831910fa178438187050d1a1b545ae876918be00ac4d183d51ce233b449d88e50886132c2e3402b9ce2089a010c0270a52139c43e8169004237ac44640218042139c013802b02d221f406e82310bc21c2c318805b090211c448e405b92a2016c29689d0812726e423e89ac8043024c2ef84e7004e00ac0b48021063221f42f087050d1a089c4d18c0311c9008643e85e10e1a18cc06480ef0042038411889931206036c42781d505920e446238b5304260c5c0e4810081c321f42f0870504b22d02010c1d510fa178438586df01c203c407f82311092032407785e10e1a18cc06d83c5188e0244080816702ca05b40108773045103fe265856d07621402078c87d01bb178406e870481c3132c2b781e281bb1b54738893281270eac015c4e710fa178438286d50056024c7388b4e8127139c43e85e10e0a1b5401588131ce22734238893a805708044e94027804e139c43e85e10e1618c436f85df012600ac54e8ab3156a000c067831901ba27b402d8525156d03761a481d71baa2d9455b402b8126009c273887d0bc21c2c36f81df0056038406e80f11542001c2928aa881e3139c013809303be00ac07080dd0a4a024c01580e10996139c43e85e10e161b7c2ef8631004e077c18c80dd01e205241d785050b9a15bc07f87050d1a069c0f2866f0d4635e42b6800713f61ffc0a5414993e2016c2928ad081ff28dc0038525148103c643e834903ae37545b28ad1075e0efc67640dd90fa178406e80f101fe27ac4508aa281ff132c43e85e10e161b7c07f83af0a0a1c1434687030b9a15b42b781a703ca19bc6bc86a302921fbc4fa814b8b9a0ebc2f087030d8a1c143468f3f110a35a42268e2f029a09e431741499e8a230a07fcacb114227c2078c4cb0e161b7c38286d5146e1e8c3cf8a3b13b20ebc2e68e231e8a131c0df81c50a0a15bc51881e50cd6002c21982b30ce1037643e85e10e161b7c38286d501e2163407f8423045e132c38186c50e161b7c382868d1e7e19c46fd82af055a05241d785cd1ad21414226856f0296079433786610cae1a8c34380dd029a18bc29a816d0501052636a8e71159503fe36a8af881e339c45a840e18056024c01384e710fa178438586310d762a9c56780e101e227e407f852515c903fe68e841702f22b5a078c3491baa2b947da8ac281c321f407085e08057024c0ef802709ce21f42f087050daa28f455280f101fe27dc015852515c500ae3f981890bc21c3c35887050d1a037c13d83771a9200aa07fc3490ac219d44cd40f195c239c456d40e18e0a1b5475b8adc8127009c04980cf01c2300c52840e189ce009c0708093019e21f42f081e101e2000c292870b0c621c143468d5f13b6016c53440f190fa178438186950e0a1a7448987d51e8a2bea049c02709ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3341278926855f0abc0f180d9056a07ae06780c9019a175c7d585bb12363f240f584de856717042df8bb4855f03642eb82b5019209e2156c5d7033509e6719819a849f175c7c88f3b06d210dc41c41cf8986140a06cc0d9056e078c0d781cf113a177c0648a110d5903663c880cf01b104a6638860a81b3005c01080d91f56033400b802101b209e4094824f125109e60548e330ba6135432d4129802e008406c812883c7005c17f802103c6155c30a82d70be5078e00b830d019e078c31f879083c70bfc00b81e30042036413c42a584fe29aa13cc30d019e38cc1088fab12522ac4127c3ab0fca1f620f1c0cf05fe005c010827901b20c3409485d309aa0b4c2dd412980423eac787887d0bca14cc38786b10e061a54382869d136a21640f18e7d1f9604a412741e3930a078a13cc0cf04c7005c3c8830d0c7d096e158834f1c69093e2e18e7d056234841a78fcb05ca38d47b1813f0162044c32f81a483c727fc5818f2711f1036619c841d019e03620b3cbf70b75036615b889d02ce0ce4131834d065e02e406c8437035e06f4196820b049e26bc06689b501720adc44e801709663be412d88591002222c04882791701059e4da82b70672098c1a6832f065a088c105824f061a0adc44e80b9135e096c13c84b303c610dc43e85e30e1e1ac40b383ab1389059e0b3848101be285213cc47f08fa11b40b785e70e1e1ac406f894a84b7281412d85c304f6178c382870b0e1e19ec31886b104763e4c06f812b1171098e12780cd04f2098a140c6451f9e00ca13cc9b510b21a842e18d291ec6059c4a74263940a170c12d8f63126e230212dc8cf08fe22b2127c0171e1d08fe23e8b3284233c6c48d41bb899e06ec12d41ff9a8e34fc2a641e3913a1d5a0dfc1bf17a5057e7dd8d0c81e73784079815f08ed05960b28aea83c3046c1f0847a838b2f2c23e8ba2835336ac12340a39a26028a0c9ce33020f02a43ab40ad99fa2fe41e48cfa813b020c03882a4802f02740e780171c662842054c3e1123502965d1848113ad02761848d4b1c66226c00bc309002d01b6122824f0ab63b5a00bc017067e042c0f08017014a03340214017819e01b4370809d0bba0c2415a801705ee06a40f780c908b21c247454017813a1b842ee82b501ce39dc0d6864909da005a036c0ad01520cfc03683090c4a0e4c0c98e330caa0272056c29f015301b405680a9067e0c243128393020e027430e81d90a6217640e240ad80da38cc056828b067e01b418481e30c4a02741c6817f010e12341fc40a980da0c2404e81ff1a9616dc19f8625072602a408381c5838a11620ffc30900da38cc0ff8381067e098a056c33f0702189405641ff85160c2419f8d4b057201b40f18e330b6e189404e838d020e05fc22c8087076e1d5a0e2c1c505aa142478b41c58a220822054c33f042101b61c3830900da38b404e406d815201b41848e33038a14c2054ce33013a02a41dc84b50a2a3c5a054ce33013a12d478b85d9019a0aea036c29f019a0cfc311830907160e4c0a9819700da02a419f862306120e2c1c98153032e01b404e81070baa03247ff84d7172506fe0df8c2c815b12fc25d80ad0b4a0fec214409d819e02720f2cbef19c20f2466f40a396fe2d8c2098b78813b0c24066833f013a010c14e80a303c318641c9409d867e0274124809d0e0207840648d4b035e38cc15c88610a7214c40f281ff1d1e08220ffc5311fa20c820f2c55b0522378c287820883c3075404e870103b238cc0e78757073214c40ff8be105aa141c6f185551e4a382c23d41bf879a0f24615409d867e02740df862503c21b846a58e3305723a1c43081e50ac507860df8625067e078471981cf085a1d5c2ce84b705aa181438441e1837e078427a8e8683c302747d281bf837e352c15c81af1c661d5c1cc891a837f06fc37b80cd085a078405a8d4105f2076400180cd02a6065c03681cf0eae0e5c11f41e18a5606fe52181bf03b214c205ac1e101690276066809c83c3242c0f042638c4a098a12dc5391b3109263118df0847f33b44418bf4846309ac11242298a9e154402a815683cb0a7c28e81e4844f2fa465d83c9197108560c9857a8423352c15c81e484032fb466683c9199d07c60398083032d07960f8838a83c7189431e41e183c211ac22e892e83c324e42328bb2837f03340df41df881e2ea20e5c42519e5072611f85f2838b13cc4308d4a837f187c185887509e602742b140dd89a2143473b400781ba001c5c0412d9bba3f342438f0b181604b20a8c369204103c601b839908f500860788021004e3f820a4c1bd04790086010814902870e940a887908043050c07880210196211a0a1c1491c4e16f40a141b1883219420a4c0f10042032c42c40f181e20522019c5d5006505262e185e30e0a1a340a48b5c809f014c027824c834f357c4b141698656183a0a4c0f10291052e2348463175905260a4814b02d205b629483ea829713fc0a5802082d314940a4416596062c2c4ff8c331a390536580847d161d052e06589628293170c2f187050d1a009c67781488203174c07fc3290b7503c6066802081c313146a940379f8a11da013c0cb00430084013803711ea119c2378acf156a0ed41d28fe515c100de013803701c206c201bc0e1006e0084236802705de3cba070c0270b86033c2238a74806f) (q (ReplayFast.packedGroup 6 0x245204ec4971ecd026e2c085d301f902362ba843a810716fc2e18ad480d7253c2408a1480cb10447ac8a6280c705fc10a405d9b2e111c1558a9a800b017469c8004800f0c440c880411c72001a01fc15f0975001e20f8d0c800b1494002800700ba14a400b851b007e0302003c05d0c3214a41eb400580c626d403180650bce0174002870b0dbe18c403589b30a3614a44d8803f000e2672035c70b0c621b7c02e80050a3614a401f8f3508fe1b5c0038b8e80cb017403180050a3614a401f887d0bc21c1438586310dc63cd402d888a80c7146c002805d012a020c3d54005800a14a4292805d007f186477f84970de9001602e8529000a018c48583110c32146c2ac801700ca205421d8d190be60f7c19b806b007d0196485831100c9018e30c85290a4a0f5a002c05d00d214a4292801700c61094002406b870a042c10440658c3215642f9833700ca0f7c267811d007e00b60bd812a800b18642ac85f3099e14a428d81ff011a10ec68c802d06220012016c33706e603cc06880050172080c103837d07060504062809b005a02cc04e804700d633f464881271975023630c85590be60cdc03283df099e152c04680af023a00fe01f80f3021d00fe102803f0d2e0e2208ec0d1023a02ea057c5851b8a0c441018207015e0344334811d8c0232b2046c53306e60e0c1c2808d023904ae0c68262823b3efc66b8cb519ba068c0b9406380ba18642ac85f3066e1e4202ec05d0042005c1d2888f00c6146c7d58791018321f468a85e30e0a1a346af80c108d21d0a060ca7b08c6298a031c51b002e0084292805d00c6223c7d583a5018210ec2b289b510fa178438586310b221b5c72c841714de35c458140c18042149402e8063099e223c1d284250ab207fc03283a31a321a0c00285df002e0c64010805d043a3714049c3a30d350196267859704ba11ec06085ba80c714942ac8dc50cea0ca424587ab08ea03241ef862900c609140fc8285023a06ea031c06500c612f202ec51b0a4a008402e8dc5074613241d2801706523eac43e8093159a258a02ec05d002e008426783a51da621f41f580939a2a178c382868d034d01761588021099e0e94769816d084a26d443e85e10e1e1ac40108559099e0e940ff80690746005c6e285df00ba1b5c0d08ced184e33cc04984170256285406f8b3483430c640fd8ffd0d3501762f0870b0c620ae415d86d7040607ec1038227037e08040f284a9034201740f3425d84ba205215dc6d7082233ac24080928573396426c8f6f0e9d0ac600b8021099e0d2c2ac867505620e9421281ff0b7617cc2fa80051a3210ea158c0170042133c2ef834b0ab219d40fd83190b7617cc06185f7037611dc105811105610ade5858b1b16262c9468b8afc8563179c382869d130637dc1918c1d0562265a126c4d10b75027e0ec8247013e09320b4c16911a90a0e2c0843a84c737140ec425387fa0fec307423589aa094a116c1ad1bad07ae0188c71032907662c28583010d074e2ab8575085d06de0db822c835f18641b187fa8353170c1588634820320bc0804193912611b422f88fa82d305a4236845f119905a646784671441020e30c8df90b46020a049c7cf075e024a064c169087502165d784671269020e041808506ca127a03ac6170b021d140408267043207aa021cb9d08fa2f1a00bc0cf046a01d40d781d9056e1ff400b833901923da200bc043138601d406680170c7d032615b889d0192055c2e585ba80eb033411a870103a6064c00b8074832706a415c81928353010c06482790b9606a203ac421091601d43d5847512d610fa12ec60108e908d6067830f0086098c4e141eb892a0dc20f1c2ef138507561418d610c15074e02189c283531e444e141298a8204a20ccc8bd0c1905a62f7816908ed041e00f80b708ad010e067804281ef12740e940a78b061532021c043002e1e4c01081d5111e010c3c980170042156c71d834503aa06a410e81068087029c28d8043056a029c2eb80c90b7638cc26840d98bae16ea062cce317de337c0f28cbf0d7a097204dcc2f18422f4c6168c2b187e3052021c0a703b2005c01084cf1b8a010c15b81af03f63ff41d187568087029c00b8021099e371404d80cf014e005c0108043040e07ec101830d099e14a42ac81ff0a4a0b4c16b877f0b7617cc33a85f50bf2242c21281990166027436b81e5015a0dd478740b3995e334c6038c7319c602cc681409d995632a464a8c99187e2f9a021c0a7002e008426781d91b8a027404d8042813b133c2ac8dc5018a0d1c1cc85b7186d010e05381d9002e008429284cf0a52371443082dd019a03242f785bb07ae03bc01080690a4a14a4485819901b201c404e8043041203dc68c843b046a180c7d988c681b30084292852912161094267855903fe048c01084770c02153c68c8004814f036428e81e3014e036420d81ea855b1c1436a84e884430dbc2bd41eb814e078c15a822103d50a362bb854e845308a40298157077a007a110c0d91b960ab4053c01700420364053861505b637c2053c0d9002e00842ab857503c606bc1e88347019208a43e685570aea372c06481570a9a08a40d78615002e02a421583df0eae1274110828d010e169c0538208855f0e643e342ad856a0324156424f8bae0db40f682f281b3290c06c82b503c60abc44e8339035e) (ReplayFast.packedGroup 6 0x95411380230ddd05061e380fe8203130c2e640ff802e040407f8a350b86001c0de8e28824311b446b40ff890203fc080cf8f000d03fe4b18007037a3be40808966800f001400389af002e0604003800501fe29c4081c4ff157d03fe00b8007000a26bc0c08481000a001c4b28007000a13fc42340f383d21cba003c01701e6001c081817b057a074c45081a701fe38cc79a847f06d228542578e911e1a048410589b5042612cc45140ff857a26cc07f85d706d20cec257820b1e1a16ec4da82131146067c0f78141092e05cc22541a781e6040c0e988a102f6223c0d341d38206258a0bdc0f30206001c0a1896303a6156c4c18039114605ec0b8c5d702e1074e45081a78e6a03fa083cd5b1ddd040e0c0800681ff041c4af408f8bae023a03ac6210bae0dbc2ba8dcb00e903ce00b80f3000e0da42eb82bd08fa120407f818112c63cd4450894f067612bc786820b136a084c4e281ef0c96383c0a08497089618dc6ef40ff800e175c44780ff12c622844a740f3800e001407985d7020600e40c0888b0a4608420c0c5d701fd05c62c081ef0a4608d2081c98301ff20bc07f40f38f22258a03ac57f04461822031c10d00e9001e003801712c613fc42c40078202005c00380630bc61c1434680d70756357c56040d7875629ca003c017000e0084002848100c6178c38286d5075613a4316888f0f2102861b5860e80830af42dd4007800e00144d78041035e18640b883410522028418887b918760e4c1b281030b0e126c73d40a1830201040028007054901062ef8007002e06040b88291014200143d78041034e035c07941a7868218641ae8271071e07c43d285b7034e215a06bc0d71f561f9401c819281af020c7d78d9681430a4430c800705321ae406b81e7062214b448580a10baa06da0b8c00701e605c40798007114201aa050c55f0c3215d40e9821901423dd42d0418183da03cc3d78007159901062988041030107b600380f302e203cc00385e70e0a00a4035417188fa05c20c0c291062208241a08ea91a32361c12385ed1875035e35c8d7f01ad05c60b888a1142905c623f81079142252a079c01712c6001e3e1800681d307e4773400d86c2175c72080e90dfa0c042c281ed01e60032074c30103de40440c08ece80f318942ee80e90742034400c8013016e041c03c848d087100fe0c883110c4a010401f41238b021bfa003c101000d040e22287b280c70bbc43e4007802e00140318103000e1e2a04ac29d051638cc04340638cb2391c2458625012a018c25d4095812a20bc24586250c1e11dc1b18365024611d400c801b044a05c431c42238abe0a2210ac0171b1d08162be84f0806b0b1401a420186c220aa0ffc47904bd04a680d81290641079e30c835d042e191c18e843d0afa094c5fd4085810a117c236892c8377220423e885e834f048406841a39c923aba05ece05177d001628d8004816738cc2664005817a02cc00285d7074638cc28689750499050615e86f9065d030e1ef8474817b02cc0a180c3016605040028369057a175c2dd839f017a3f640fd82fa818702cc0a180050bae014415e80c28343134c2dd40c3818609320c1cdc5099e0e8c0bfc50d0b7505ee7d5849708963c8c0b9c3d31bbd057e6e2830302bd050600283a5028105b674687948283005c0a0813082cf0484078416583060e4a093c529024d057e1d180dc82870abc48d41418f923f541d18fc6824f02cc00281270c320d842eb86fd04ca0a7c28d8ca4824f146c0938343000a18641b08dae824f02cc0028017024e050472083610712055437e85d70c3204c429287a504de3b9c0064141824e02cc002871d0a4a18641b085d70dfa1e94137868905e504c67af880301a104ae0c08ecf05e1049e180800481fb125c72040f3860216d42dc8361049e1e9206cc1911dc902ce00284cf0746371404fc50d01b101761b085d70735009e0658f5b11c5001602e8005004e34e404f801700ba00140a180b3074a00ec7a28d150bce03c438281110d3a03cc44c403b819600ea079c0f308fa2b0c5f889ee81e72b5c5f889f280bb001404f801700ba03cc1d28899016639342f38d1501960a02079c3a3099e371407940b3946a026e23e8a3880bb1564002809f002e149430b809b05de0d6443e85e30e1618c402e85590cea201c24580b280bb21f402e8a408183082c109409f800a03042b0809f1a8a009a04fc0c1000a0d242b08dc501ee03f404f843a81fb371410e883c818300140608143002e03c408884ff1e8a29d42e185e30e0a1a7407e847d13ba25c452240fd93c225c452440c98446147a060c5250192133c6e285590286001400b83a50746146c0ff80f301fa3bdc2e185e30e1e1ac438586bb0e0a1a7434681271c2604ac060813108fa050427d8b29166636e459c4141941628646dc8a12826304c459a84fb142904c609884fb165a2cfc7da8b468263283c5108fb51451030638586310d760594060847d14022cbc57b412b8b86178c382868d1c261c3c358870b0d761a7415b812b08fa287427d8b3a825728ac27d8b4a824f170c2f1870f0d621d9c0938843069e0ddc13d89e108fa2772093c70b0c62059408ec47d149103f624b85d50196225a079c4c902cd03262ac8005018b0d0c51940c195d62ba45768fb515e102ce3d580c9026215941f740af8196))) (q (q (ReplayFast.packedGroup 6 0x122c30b8a3e8157122c30b80ab02a6122c30b81d306d639ac25b41d39c8e185c2448086838b126c6c841bf837a001a050c6191d3501f646f807d0e5a02820d7c1a70001066617680ee82bb05740cc4055835e174c02a417d83ae05f20c8ca770322206a0d9ce2714e9003e0078a7483231f4c05040b9817204cc068405599360a0a00ac01500a601540ee855b0aa5007600e81dc814f156c05341738c321c7a049c1d10125057e2288d3c82b7115425c41198812021a087c19f054103a608d82e080470d240118714814b02940e280e91f3e2c9a076c2a319862f92074c31b0f220712072c15b0409036616f80db01b21dfc63440d9878a0efa03ec47d11c501e652b8a8904f6278203bc0cb000d00b603b8dc50dfa00b408c40779b8a005c0af8172801f0d84180807900ee003c06c85f100fa014c02a80e90aa501de180801702e6014c009805500ee03b47518fd90aa607e4792407980f20c04072819103ee043a03cc3010fee01e20d3c337057a306c1ca41a18baa37ba057c7551352022c5bf801714d2069c57e82ab034206f46d38d4d0d261c3c2f1851316ee11b405741a18116068400141a78006022c5bf80050eaa26a4045801714d22dfc0de8d7b007a2ada0d0c00516fd05f67d6888e8117149c001405d834e21040be8b6701162cac0d0805d155906860be8b6703a605f45b3819f1af5022e0df808b16d605f45b381a116d22db40d98a0d04f60c5c0e9c52716dd06c60108f390425022e0df8b6d03422da40d88b6f011616fc2f1870b0c623dbc506817d16ce072e0eb8004836305f42938b66811705f45b3855903422da441f883b0aca10ec10581bf16da15ac2b481b3141a09ec0458b6f0c2619741a683770d5617cc34e83271b262bd2045c27b0b7e178c317879d0e0a1c2c387867b0c621ac411d8f9301be022c1f381b0836705f45b3852703ae06ca0dfc17d0a4a2d9a0d9c00516dd069e00b8a608343146c001419f837a00120bec4e10005028630b848b08421e4405584b71dc211d42448797073203440be80871dba0764050418b800200820c2c525030306ac00b81dc82f701cc0388370815302d4054417994123de4513417380ba0032054c0a30395017618080a8801b003402e412b9b3a0b4202ec12b0602175c3d7805d0a5e363c00389c282570c042eb83611c8204ac0fc83010bae0d84720805d071205540b9868905e905de00c81dc82e7205c07641718b821c820b2c559100d058e059882280bb0d0c02e40a98bae1b2420580a9028500c624b803081c705c42f680e282970e8c28681a08153133c2dd80a90a19044e23f811282830d0402e412f857e0b0448680d0822f0af414a855f04962b9c418821f00be0d9c146811702ad046637e836102321d040ec4119893a390204cc2bf023101e600b807901320342094cba7179904867a18bce80f309a403c813081c707bc2eb817110d6148c2ad8d3d0251026616080b70131020e0f780e30dfa0d8404185888147028c5e781df16fd047615e836915cd04660e68fd6815b126c043400d8c4a3e0c37e83610ee20dbc3a98221001a021a013c02708da3d5a04cc1ef1de501f61b0877106de16cc03e4091857e00642eb81b30401020e0c6874080470874011402982961cfa000c0170001008e08c81fe80030004011802901fe1864148816501320244062855b015a020c23688ed124223e42e18652810713840418178812303fc30c829102ca0264062855b015a11f404840ad84864062048c4e10106178c38282590121020e7a5808304fe0ed4001409181fe138458c817b02e60212014c4e1004603fc00080990bbe228406581690baa3ffc1cb83ab074e227c4524023800203fc04c80230b86178c38280ff0002026436a80cb028211b40138eb70159008e51c80cb0241000604880230bce1c1436a861901fe00a4148811d02ca03142ad817706ba406409781630302170c0008e7103b624820c0c6e30daa2b145618e23037a09141058537042615947b98ac082ef179c382868d02ee35242f387050d1a061458441799606194c5c841778d1a3524549416586860c440b2411d805202442f387030d2a1c1434686d501fe0474062855b1abe05e2000c291203205dc30c835d1bce03140978f670d0a000473f8f1c82f311f47388ad6823b0a4407f818b05260ba480c834d1a920bbc73a84e31ce216bc47f81791aba2c42014c0230bce1c14048802901fe13840c080c50ac604743468d4913fd06062f38705012200a40c08c0308fa27ca048c5e70e0a1b5407f80c50122156c04dce7114e9024607f80c5004613842b1809b023a28d406588df0f6e03142f387030d2a1864522879b080e29b4809834d034e024204dc0ff018a008c2708563013604761ae827c8137008c2f38181013603fc3818695018a032c2708563023a38cc30c847d0f36101c4718a7b20260d340cf81a7853a02540ec8726833f238c062840714f6024630c8343071e058c0484181813203fa0bdcf3d000505ce44f80391791050607f80cb09c23404471846f00060ed47cc40ad9a020ed447340238a5a138407f829f02821c6c71980230e2e402c28f86051011008e00180c502b60d0c1248105053e1c6c39e862306e6049434c8de7071e18ac102890b0d4a109c1e087171b1a205c08581e50b3e08ac0df8233015a) (ReplayFast.packedGroup 6 0xee01d80438c263ca401987e9021100ee2ea80330026010c01086190076125c7a38efe8077004c01d4043802600ec0f140338026013c1da8033009e049a019c2ef009e004c7948043006603fc0108ca7121a031c03381470bf612640758e54806714bc02780131386126406380eb0065010e29783a5002e004c02186f1020611f4464844715a5013e794864f00ce0e840658e330d36051c2fe863b1f55007e00b82c68027193c00982bf058214e400985b9057e0b042ad8f290aa6014c00f839700ce39942ad85b90bf6153200cc01f194e0342009c5dd002e39dc26e84db002600642ad8f2901ce007c027867503fa07cc7e98d7301a1039e2ee8013052200667948e850335004e06380e70bba385400983a50bba0b0407380131a5a04c400b801908ae006c0ee81f51e5208b42ff80668263004c003852f1385004e00980170262146c40b40138032004c00d869a8257186414e8de6824f03f4140411982aa0462066c1a31dd502d6001846903b5021600b819080bb02ac04280b508d2117c0a1805c816b02142ef8e33028602d40b680f5019a049c27f8d15183e076c002814b037a16f409541439c660e841d281431e6a001c0b389af0d4e16f47134085833a033c0658057121602141d28c1f1251076e78f80028367352406c419d88da11f422f80cb1231066600b8056832f369c06c4195832a14bc56c4195832a0e945694195819603fa0c9c47d00ad01ce1ae89ab0142182c0398241032d06167118a7482bf0d24033415d9eaa0f8a0a9c017063105162e184aa81773d7c06883a709d602ea05fc0bf033103260a28ca28183014c064407988fa036202bc0571516009c0608078824f015c545802700ca2a2403c88e303961cf454181db01fd0196013807900ca2a2c060c0c100022a0c0eb812680cb019453a80791c06009a032c0650183076c0134065804e01e40328a8302a62a2c28d8ed901822a120a9c0650a4e2a0a032ca390b1a009c0008a8b0c3e054c53d8a6f0b960c5403e815d01b614bc5318065084a11946364153804e000454584e102a6009c30f810882a7009c000819c804f009c02bc15f0a422a12013c15f150a009c53a817315122a2c010815303c9009e4b1815f150a079403c855b1a66061402b861314de05cc544806500f20d245458027032619942d48275088238a202bca6f030a05cc544806500f2156c0af8a8500ae065454580272036179c1ec87050d660fa20cac0790ab6184c699418580f21f040af8a850b02051c486417382be1474542415f82e6057c2958a8882e72a2c2df815f151201e408285251506130c673800682bf05cc541818502bd05ce0b98a6300f2130c5378eb70e561b642b389630e1629d41a480670c263bbc5454185839601e20b9c52f15160eac2948a8280f306545448185150a05cc03c8a57011a2a2c7b885271d6e2a0a0cec52f15150656046852b151506160468521151505ce0468ea51515057e2938a8a811b258c0af808d150a0eac541408d82be2a142df89e102e6156400280c5037a295c0468a89012f178c382870b0cf618c411c80971edd02360c2808c82e7057c54289e114ea3d1406c820d04261494544415f8a3a079c541815f0002295c537818b0a6628e42e189e109ee1ef43df8a8900f23d8c3ce8e1f06aa0d5c20684150ae5057e0af851d02e5057e28e85df03ce2a0c0d9807903de1f04435852314c607b407183b90062057c6a880190d69057e0f7852303da038c018886b0bb60654189815f09420bc464d8305040e080c039807d04fe06743b641ed8b0221ac2ed8369057a377c189815f05f505ce54481e71506054c53a40558b02174c0b9805483cf079c2ac82c30416145c54489e112c6001428c80c5037a009c52b82391a7619f20f3c517151227843e08a7503ce258c7a280d9041a00140de840b14ae08e433e87070bce146401341e792c63d144f080d900420d0c0c58a8314ea08340f38a850426375454441e78316079628d8a8283bf00b453a41db8f82102c4b141d3868618646f3838f02aa1622072c0e5018906ce27081b319ca2a120d9ca8307562a2a0a9ca6f0366054c4b141b38ace2a142908567150a131454589630a46064e0138ec282a713143e0872b14c6054c54581930b7a16fc54280cb0d1e04bc2dd41938a6606ca0a9c4c50e5614bc531414f9c0a10da06cc01102a6043c0a780d91639053e00b8a49029e043e0878b1d0a5e0042087c011021e054e1d28b14821f005c52489830196031c008880d021e1774097819b183e2c62087c0171492260c06588fd161e064c2e08d231ade1c14049c5af1d0100460e98b1d0126054c0088a95002e043c524401182a6146c0a98b170022149458d401183a62c7404985bf02a62bdc5818005082200440eb879d0aca280437e827b15dd024e0498b1d03a7149c0a9409382a62bdc406846f11fa024c002415382a62c7430985d102a62c7458a80d98a4203620a9caf7002e054c4c18b0314922c5445083ab14022c5c0e9827f0bce1c1408286d51636138c73884110b522c6438c83a90661074e1d58b17101a094458780e307ea2c6206ccbff0a5e2bdc06c87010a5e13842f4810881b323f458b8a95161e1c041d7846501b1054e524814f89fe2a52055c4211c8e122c30b80ab0c1e11d43d5814f02a6076460586c682a7)) (q (ReplayFast.packedGroup 6 0xb243ef8009004201d441681450d3e05f404440838106001203ac0090fbe170c01080ff0bc61c1434e80e9011100e6292882d002e1eb401c87df015a1e0c0678621003e40543b140398192005c3d680cf0a4a20b4024804b011e01d440280390f05032600b87ad019e14944168621003e1d8c41980c9202a1e0a067c009019e1494416801100a61e0c00b801f0ec6002402281170a3a0342067c829003e1d8c41980cf0e0a1a743718df3105a035c072c0170111035e00f80d30ec5033e06780cb0e6d034e19e8dd481a306240838088819f002423685e6817b013c02b40ad808e012c6de40898f5a1c944024009801211fc05587b50013002405580ad0edd020e0de81b4803f120441240098156020c00f80ab0012046c7a281e1067a01142e586130be6150c26485ba80f7035c4144067808e012c067400980f611dc03d80670012184c2e5804900960224068865d01a6039405e40d38096012464182570a7e341c2a380d307ee098463a8c8918fe0dd42568828817b005c05e8f6a81cb0c1c64040d1892e01ec0048067011203443038f550b96005c1cf8049009616ec07282eb190103960258049191638146ca8c7d077606241ce84fd19090346033800900f60224303804b0092322c12b85cb008a125c1f080d10b763634286817a81a3012402584d503120e7464284fd18fa07ec64040898c26172c044407b80ce184c2e5800900f602260ea854b18e2197203dc07b0c2604d42f9407b80ce04cc23985cb008e012c7158ef10112056429f8371182e0bac5df815c80cf0024033813300f600242e58049009a012c6388c8680f7002403386130b96005c024804d0096197403d8c87191e07541188d2f0a92341c0d580d304c231ec63c8c8d06ea1e0c3d681c301a101ee004813300cf184c2e5804d008e012c60c81d500ce19746978549186d019e023804d009630642c7832b060e308a004c0e50692011402480470096002408d80e90b1e04f4607821b042e25d40338fb11de9019e0ba83dd00f500260728349008e012c2e586130012019c0db8257094e11cc0ae860d0cda2efc1758c1681cb0d24099861300ce03c206fc0170f59035e23e882481a3149c41640cf9bfe3e2406f40c9808e012c340401f8156007a05cc85d0e4902c623f8760815b11fc23e876a8107020c443401f803e3a94041c47d10cd00e60e181b4803f3a944434011802211f427080390002062c05680ff02be00641a48717102e020c1d5855b1e9603642f187050e1e1b5434e86b109d206f400f8b470dba2b5200fc4e10072062c05680ff02be006438b881701063d2c2f187050daa138c26085d3003e16ea056c053015a27cc2e185e30e0a1a3400b8d5f00ad02b623e801181fe014c000818b0a66004401c8a0b13de28542e185e30e0a1a743818695015a13840f083a6815b11a42e18a0713fe34841728fcb1cfa096c0d2813f016219e46c48112802303fc01c818b09c2057c40b87170106004400140838a72087c2ad82a30bfa1542008c0ff00720004270801903160d247e9801108d21c5c40b855b0a72055c2a685530aca082c0418101015a02e45838d21158102e60c5855b203502b62c08b3881072ccc5808d21157500461d580530002062c00c8f4b0bc61c0c34a87050d3a2af459a80390a662e3c368810d002100e605c803901fe0004041845f08ce032c48040838002020c01c818b01fe3d3c382868d015a033c064847d00850326000803901fe033c43b8842817300040418039047e2cfa01cc18b01fe000401c80ad867a3f4c0374039810602e40a680ad08fa02e404180ff019e015c01c8523175902e605680b908fa032406880ff0196033c02b80391aed034623380db04b503262e080ff032a23c40678467183a35bc02b40b980f202b607f80830002177c05680b901922a4c06581530ed23e8447c40c99dde1c0c34a87050b7e062c29980ff024a014c0648017007228d2064c69d069e346c7e582e5035203060d2865f019102b604180ff015a02e65c08abb1602032c1a786a1123102b60568523160d02b60c5801700a617042f187030d2a1c1434e85330da22af41bf8a348047008c10c805f093a02b2041c0330a46020c0298a191dde1c0c38284c313de170c00b89dd01fe3d9444289fe8107148c23e8053075628a2037c1e102360304264833280a7228405c801700de179c385870f0c621ac423e80531f26064428e80d680a7014c00b884280df08bc270806f01fe175c10a800680df005c05c846d019601f2029c0b9002e014c00088a101a23bbc2f3846d00fa01bc3ad808312cd034600088a1002e03440c886fd0aca014c382870b0daa1b8c318859301ca33940738ef90f96102c4b340e7837a000437e80170aca228438286d50dc603440c8870b0c62164c072858504ea0d847208619000e198c6f38e330231039653a8f870309034600080b911421bf42b28361002e014c2708ff314ea03442f387050dc614dc11b820b1c1225643d480e481a311a429680028173005c450805680a7228423f8198809f11fc3ac40438366015a01dc6c1178900663228f2900a6032c177803b0ab6031465380130086013c2ea8017018e02e400c86a7043a1dea029c0431f55013e00b814e808700ec0278033020a010c0868fad0a61013e2ea803b111e06b432284b10895) (ReplayFast.packedGroup 6 0x24ac0e989ae809f0c442d98746809b13cc002404b96462c7c7318b2080931a346d38962808f065c02b40298156178c2f38047009216fc02582b30a5200a2025c0490bce011c025892901e602d2025c5e7008e01742c08e830999012600b85e7008e01742f185bf0b82177c0248a7f0b0201341b4804b04ce014a026c5e30b82011c2f3805d002e16fc0718a7e8097160415e8369021a099c32581688093178c2d585a9059a1014348404785de179c02383a51fc61cec0b14047802e004c2f385e30b7e16f46c78047000611a423780771aed011e00980170bc616f46c780070196031c719864f025e09e2022ce331219006e11785d7099e37140bf85d71b8a006c0cd85d7099e156415e83e1186d002e005813a801300246c0400b8012002a020c31d014100fe02e8eb480730d74076402d9b7608e2013c619050e0a5c2c58087093a183a012c49b1b22183a00fc0ab178d003e05589248013002401287050bc616fc0c4851b004e002401287050bc6170400b800f10e222843dd400f804e00240128705001e178c2df81890bce007c091805310f611b4234874b0c9a000a013c009004a1c1400785e30b7e06242e085e7003e009c016878d02461e3c23684690e5219343c3402d80120094382800f0bc616fc0c4801f023a038c00480250e0a178c2df8189003e048c5358009001e009438285e708d2178c2e0801310d9009e00480250e0a178c2df8074801f009438280091c02009c00f80390fde05f43be80ab0fd600b4007806702d605bc3af80cb0e6100e600b87a3004a1c1400f8009001e0dcc0088eef03122284031877c805b009c00f8009005a1ffc2ab80390fde03fc66a8010807300b429287fe805b00b400440278012009c3ed802d804a1c147004027804a1c140048e01004a1c1400f80090092012c00b87a3036a06f42f185c10b7e1f9c0c48123002200143f74025802e009c012802d0cf6003c0048047009605843bc8dff0fa200e466a81bf047900e63bc8009011a014c02780d30f89009e012802d003e003c1b980170072009c074804e80730cec2e4801e804b005c016869d003e003c024804b0f4e3f2c19187a3054e175c01c8025099e16ea01cc04900961a740498322805b00b434e872500120b2401c8781007e367c0e58088807f1a74392802d101600e43c08009003e06f4003834908fa172406c403985921a7433d8009008e012c37480ad033e0222016c68d005a06f4168402d8012001c19e801f008a01ba012c0170111007e00f80250e09007e00f8038804b00940168009001e0dcc010804900961b5434e83ab09c6062426085af0bb60c8c0208818807306ec016c6ed004b00b40c480250e0a1b8c34e8017009a012c01c803f00f500e601c802d0312009438286e30cf600240078047009601846ff82130f321afc19d867503750186292804d0096229c01fc4cb0a7500e60168189004a1c14371869d002e002400783730042013402588910112084c2658369112a1fb429e402d804a1c1434e8009001e0dcc01080170a36022415e80250e0a1b8c004800f06e600842eb804d009616ec70684c10a762242012c009001e0dcc01085e30bce16fc02e8189003e343c7f180b31d71007e00485e700ba01140c7400f8012003c01c8025003e0274004801f005a0004007851b10e2348c0b88ff70e96000c01f887a804b007c00b802502c218640558d3101790096004801f005a000401280b910210096016800900c2170c007802480c30024024804b01061f6a016c009001e007c0168ce50073178c2df8188805b03f402e85e6804b178c004400f803e1c1434e8025005a00e400b86e30d3a01340258659001e022419b8249112214ec265851d0311003e371869d0cf60024023804b000237cc03080530dd2003a044c7b10f8900e60048895035e20743928084805b005c01c87050dc61a340168e6100121f4406487fe805b00b41ad87d1114e02240de804d00963b2c16540398e0a00e440e86230aba350c00480050f0219ec023804b029100e600b87050d3a1c942928190804b007c01c8705011e009400480010162224473a887b08fa216a064c19f1c2502c600481cb011d0096371804d009614ec7a9829b0b5e06242b2800900021a74024804b0c32174c305834d06ba0c9440880ab004a02c406c40ad808e012c11e408f811e1e2423e80ab0f1d023e0568017011d02b6382867b0096011c11e81bd0012000434680051abe1fba047c00900021c1433d804700961f140a48089800a002201cc0090e0a1b8c00f80391be6022402988a1002e003a044c01f0602007c382869d00720184022814080f729d4392881880c313840048049008e012c0d787810e4a1de417e86e10302305c6408bbd0266018201cc0170e0a00e403d81df0e0a00e40d3869d0e4a00b440c407b8012012c10980758a36062201cc69d002e1f1439281a71021007e06f801f0f060024023804b114220b401c87050cf6023a01cc07500720af400485e30b8216fc4139001031100e6004804501121c142f185c1104e063c03d401f8072007c3b140898d3a039201cc0ad0e0a1b8c34e834900ea00e441a8009002e022415e811d106606c46f981891c1a20b2056c00900ea178c2e08013104d01d606f87df0012011c02580750f0602b441681450cfa023e0cf823c80eb)))) (q (q (ReplayFast.packedGroup 6 0xf4010401b803638cc013803f867a01ba013c52901560044065852d007600443f18a17004e1c14385870f0d1a18c4358803e80870004008867e807f000400b80111a92010c7c98a58804f004401485e70bc624a41da88c880470044031401b8002008400d82bd0c4d006e29480110156006c296803a8037004450b801100020084014870f0d621c2c318801b08fa3e4c59b401b8002008401487050d1a005c02140158092260a008c02700521c2c31887050daa005400380170022013c270801b0ab6008c01f800309c6130402280851cb2159478d854c808b0044027834907da11f40b9403f802a001c027801b01320112011c0290e0a1b5427185af0b52365a00dc0290e0a1b5427185af002e39c43338a74802b005c02784e1037a008c00d80151b86130427286d90e1600a43fc85e28037013c0e6804d00961384486801a8047005c0c580290e0a1b54346803e8023000402f804f0692008c0c585c90021008e01487050daa018415382b50046026c6b680288047013c1a4855b0cea3f4c03082b50b7200a4382868d0daa019c00c80f700d6038c1428023037a3724029406b87be029a030c0290e0a1b542eb80610b75019e033802100521c1436a8e7100d6019c0a8802080d7019c0108b91007a3cc2033c04f0ab60cec33a804f023a0042029cb071b4e29ca027c04f0156014a032c27706a1013e0558065002200a4382868d002e013c23e8d4913b9013e00880290e0a1a3400b804f0085019602780531961018626084e280bf03fc01487050daa001c0de84e8809f02ac0088053009e01ac055803d0021013e23e847f007a252a026c0ff009706f41568028807f39cc0c2401f9d92007a015c013005614cc00b8013009629c45ce803f1609012e00b847d021e019439c8bc6808314a401cc01b09e6001400dc01b004f02ac008401b8002000c00b801b154629642e182a901562d142348d6e803702ac4258001004214cc00d85c3024a02ac0138039069e010405a85e51a42096c38287030d3a1a5418f80c105c9010600d8019019605e475c8e1a8073009c00d803900323d9450140398156170c000801b0bbe005c05a85e50e0a1a3406380cb1abe03bc0a98a7d1f4201f2013c01b019602ac00b8eb9004e300c03e40278b8600040558eb90bca0084001802713d21c2c3188039171a2cbc5e240398e1e1ac423e8f271735009e00085df0156054c0138fa1005500de00d8846803b006c07f88468037001c0de801705be03fc6bd8f088007022c00180370036007401c82ef000a01746b540398002005c0e589db14ea14940578a5104f60c5c28d8a66803b006c0018037003a00a4382868d00721b5c7a2800512fe1dda01cc0170e91007600d801d006d006e0018039003600e42678041006e00a4382868d0bae00140de82cb054e16ea020c037002e072c4ed40398a4a02ac3c28039006e02bc00281d70bd600dc00281bd0b86025a01cc037002e00e402087050d1a012c00281bd1c261d22025c039000a06f47098a5114be05941af4041806e380401cc001153900de0558750804f03d43b4402580ae364c06c402386921c5401183f2803b0004010400d9b4e0a8454b4001804e009424e849b009a02ac00b80071c6616cc0068041003a05dc01b803903b21bf400089ae80730c440c683890c0a1a9a01bc027004a00e400b804d000e126c719800d008205dc5ee801d006d0106188861906821ee461d86050d9d00360138025092e00e402680ab002e0034000890f12521794382868d00863b343f04027802e00e41a18e33072a00040268025092e010402e890f0bc21c1434680ab004d0106012849b00820d0c24e80390c321a5c0258e3303b2021c2d9838b0be6013c2a281fb04e5013e6ed847a809702543314041804a0d0c24b8039009a02ac30c8017030e0a7433183610002243c61d89290bca1c1434680279d9a3e6c0214025802e00e47208001009a009402080c3004e061c03880ab08f20d0c30c8081119216cc61d8663069a1f8c23b85f30222101c494804f0bc9009e06184790c32166430780f703b1009619a8067007201840268e41000202ac02f85bd0baa174c02e85e10e0a26bc371869d0c3211e423b84750cb20f6402584f9069a00940138ddb0cc5017e03380611c82000402680ab0c3218346f78565135e071423c834d000200e402680ab0b32017c28580d9152e2c142e182a90bc61c14385868d0c620b3c7f381bd0d722c8a033ce41000201340558063802e1bc2030c04d0c32010403085631a610186020804d1c82000401c801708ea38cc23b811510aa232403083d3080608141f186031c0a16ea030c04d1c8200e423b8111002e000405586190342183c02e834d0bc21f8c027c7050d3a13e418f8a3a80833904000804d015626ba01cc619066e0d7401c804f1e8a010437d860f04d637d400340418072013c3398f451c66005c24d80411d39013e1ae8e33066e0e54000804d01561864027860b17ee26ba027c04f00720d74719804d0c32005c2c185b303b2379c03086011b1e001a030c35d066e035437a404f893a047c76f40418622013c18e877480730d7430c83370072182c2db8bf7095e07240034039808215d401c404186ba186414887b900c2010405586190cb21bd4300807280c301341ae8e33066e0e5400080ab0522) (q (ReplayFast.packedGroup 5 0xcc066803480e3054c038406f809e011402780cb001e018c00f806f000e0bbc0398153084a007c025807080e713bc062407198ba33cc07d80f917e6042c64e406f80d602dc0038fcf1b9a11da035c0cb00cf013c02240638baa125c1ea8452809f149c2e780070a5e2ffc1364007800e149c02780c70089013e00383a31c660372024c0cb0089001e00b80070c263702020c01b1a16015a009c01f009d001e009803f008a001c06384971cca0e5c35a9016800f000400380491996010201fc0451e8a38cc01f406188fa00aa02fc01f084901762c183df09361b0a001c3cf0005016e1d7800280a711740014047806611f40558056803f14ac029801f0a4a000400b851d009a011c0068033051e00d2023c053003e149400080170a3a013405581931d6e1b6c23e86930036070c023405380a6185409c40538a5601160558044803f02ac30a901500890006000801e80a30004054400f8002003a027c0010241013600080a480970004051404980020b62022c0011385010e0008868808300043eb403d8002222201dc001176500e60008b4c806f000456340358002287a019c00114f100ae0008b8a8053000459e402780022e52011c00110c5008600089b6803b00044e5401b800228b200ac001179d00460008ad8801b0004586400780022082002c0ab02520006002800100820af402883690bae16ec267803509a100060088001002e001c0de800d00521c1434682d11e110036000801c800b00040088005007214a401b40058156000400381bd00521c1400b80148003000401c80050bae060c0558001000a003440b80390132057c2ad853908ea17ec114400d800200e4002801b001a155c2ba857f1e3606e2006c00100720034002801b01c6004405a80290e161aec0018021171a2f145e08fb51755008600880290e1e1ac438586310076010c7c98a168037000401e8038801b3d9400280010072175c00c85df13d2125c0f58530800b001400680010072004401e80ab0fc63ad4011400d8002000c008846908de0174065812d126100164ba8e33002e072c00281d10b3d000600d8033001a01742948001002214b42f3870b0c621c143718021002e38cc013890d032229d453881e900b62a32013c01b0066003402e85290002004429685e70e1618c438286e3004238cc48680f103d23ad408d8b0516422c8c02d8b1e801b00343b2801a801b006c1a485290066004401380430fc6032c494802b0ab6011448785e50e0a1c3c346869d0d62008c00681bd0dba212a015c027003614a400080110bbe00844268105005600ea022c01b00020d247e980991219009e000801b01d2) (ReplayFast.packedGroup 4 0x40068013002e00cc014801b0556001c0158023000a397c0e381c10a46013475b85670b8a1b4c37280e10d9a083c21884330016073a00dc007005611fc3a68021002b032c00740138022128c00940118022007c0558014802302ac003803b001a005c02b8011000a007c00d800119e239c200dc5290a36012c02685670996171402d807f1e0d00662e986191fe2182c24e812b0b11004600680190ab6006c00e8039008a057c003803b007a005c02b80c7019635240ab800f0d161a548078011013e0f84802854c803b185c00c815f0089006e71e8019801a0c6c00b80190c3200b415580ab003600740008643038601346d385d30b02135473d8ce50d16182c00886951b420d34012820b0aaa0b0c39984010be200ec34b90131876003a00ec0190156006c0138619003e156402a804d00ba34c4034801d00b2001c1d1803b078614a4212804b00b630a200cc019005b005c0234019801a0c6c15580ab003600e413d80190002070c321802d0766013410580110062038a00cc4cf00360e8c01e800d003e14a402586af069e027c008400d807e00340558078800f013c0318007003e02ac0254007800e0bbc031805e800f005c027806b001e01bc031800700ce0064388815b018e00bc6e68070803301bc02780190002001c020847d006e))) (q (q (ReplayFast.packedGroup 3 0xda002c0110946007c002804b00520034003802b00a611fc010831b001206f421280130bae005413a827b006a0d24065800f02de32ac65b813700d9005600880050946007c02580170066004c00685951c961bca004c0110946007c002804b0052005c019800d000e00ac029847f0042010c6d386910db21aec001804d002a002401b4015800e00ac005c74d0029002627484cd0001000e02d8002800b14a4006801700660aac003802b0052008c00980110636000400d8037008a032c007800501c6013475b84c31d66171436986db038e07046a986cd0d6210c421980650d52353c00583530a0a0ec400440058022) (ReplayFast.packedGroup 2 0xaac0218007000a352448686910d161b6434a8091074a00dc0008d5d1d6e0d3400c804c8007003400b80090066007c00884a3008600141a1800f08c2001c212804b00a2031c6a486910d76000c02685d3094a02fc63680db072a00da004c47d00210016008847d000e00440068029005611fc01080050016)) (q (ReplayFast.packedGroup 1 0x1e003800880032ffc000400b8b960002004c7010001001e1838000800b14bc00040038a4e0006008800700c201240228009001e000c00680170066) (ReplayFast.packedGroup 0 0x280170002000c00580ba8007000c7bf8003000e002c0028017101d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23952 : (runProg 6 (evenMask 217) (s23952,get4 s23952 0) p23952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h74 h84 h102 h106 h108 h109 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s23952 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4362,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5228,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2018 71),Z6868,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z329 71),Z4659,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u20 20),Z5387,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7333 u28 28),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3534⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4831,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R u84 Z1425 84),(R Z5533 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2634 u52 52),(R Z7791 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3854⟩,⟨⟨Z795,Z4967,Z795,Z795⟩,⟨Z1640,(R Z5718 u102 102),Z1640,Z1640⟩,(R u127 Z2862 127),Z4199⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4416,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1062,Z5278,Z1062,Z1062⟩,⟨Z2074,(R Z6988 u108 108),Z2074,Z2074⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z364 71),Z4699,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1227 84),Z5434,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u127 Z2446 127),(R Z7450 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3594⟩,⟨⟨(R u109 Z644 109),(R Z4855 u102 102),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5573,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u116 (R u84 Z2701 84) 116),Z3947⟩,⟨⟨(R u1 Z814 1),Z4995,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 (R u98 Z1740 98) 106),(R Z5744 u102 102),(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,(R u116 Z2921 116),Z4254⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4480,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1112,Z5324,Z1112,Z1112⟩,⟨Z2202,(R Z7198 u108 108),Z2202,Z2202⟩,Z3372⟩,⟨⟨(R u65 Z430 65),Z4748,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R Z5459 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2507,(R Z7588 u28 28),Z2507,Z2507⟩,Z3672⟩,⟨⟨(R u7 Z710 7),Z4894,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1541 126),Z5619,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2749,Z4021⟩,⟨⟨Z873,Z5026,Z873,Z873⟩,⟨Z1816,Z5838,Z1816,Z1816⟩,(R u57 Z3021 57),Z4288⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4542 u102 102),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u71 Z1158 71),Z5354,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2249,(R Z7254 u28 28),Z2249,Z2249⟩,Z3471⟩,⟨⟨Z519,Z4790,Z519,Z519⟩,⟨Z1355,Z5499,Z1355,Z1355⟩,⟨Z2560,(R Z7723 u108 108),Z2560,Z2560⟩,Z3801⟩,⟨⟨(R u71 Z751 71),Z4943,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1586 127),(R Z5660 u102 102),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u126 Z2816 126),Z4067⟩,⟨⟨Z932,Z5201,Z932,Z932⟩,⟨(R u109 Z1914 109),(R Z6783 u28 28),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4378 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1017 84),Z5241,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2023 71),(R Z6907 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u7 Z335 7),Z4668,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,Z5400,Z1212,Z1212⟩,⟨(R u109 Z2429 109),Z7338,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3550⟩,⟨⟨(R u74 Z575 74),(R Z4838 u102 102),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u84 Z1431 84),(R Z5538 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u116 Z2642 116),(R Z7827 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3861⟩,⟨⟨Z799,Z4977,Z799,Z799⟩,⟨Z1653,(R Z5722 u102 102),Z1653,Z1653⟩,(R u127 Z2869 127),(R Z4211 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4443,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1073,Z5293,Z1073,Z1073⟩,⟨(R Z2079 u102 102),Z7017,(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3318⟩,⟨⟨(R u71 Z368 71),Z4714,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),Z5440,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2461,(R Z7470 u108 108),Z2461,Z2461⟩,Z3614⟩,⟨⟨(R u46 Z656 46),Z4870,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1485,(R Z5587 u102 102),Z1485,Z1485⟩,(R u116 (R u84 Z2708 84) 116),Z3983⟩,⟨⟨(R u65 Z840 65),Z4999,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5750 u102 102),Z1765,Z1765⟩,(R u57 Z2939 57),Z4260⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4492,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,Z5333,Z1125,Z1125⟩,⟨Z2210,Z7214,Z2210,Z2210⟩,Z3384⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4772,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1288,Z5474,Z1288,Z1288⟩,⟨(R u57 Z2516 57),(R Z7594 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3725⟩,⟨⟨(R u7 Z722 7),Z4925,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1546 126),Z5634,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2758,Z4026⟩,⟨⟨(R Z885 u20 20),Z5039,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1825,Z5843,Z1825,Z1825⟩,(R u57 Z3034 57),Z4295⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),(R Z4548 u102 102),(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨(R u71 Z1169 71),Z5360,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2259,(R Z7274 u108 108),Z2259,Z2259⟩,Z3498⟩,⟨⟨Z538,Z4796,Z538,Z538⟩,⟨(R Z1365 u28 28),Z5509,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R Z7737 u28 28) u108 108),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3809⟩,⟨⟨Z771,Z4949,Z771,Z771⟩,⟨(R u127 Z1592 127),Z5675,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2831,(R Z4078 u102 102)⟩,⟨⟨(R Z941 u20 20),Z5208,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1947 u34 34) u54 54),(R Z6802 u108 108),(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,(R u116 Z3115 116),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4399,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,Z5256,Z1044,Z1044⟩,⟨Z2042,Z6926,Z2042,Z2042⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u7 Z339 7),Z4679,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1219 84),Z5419,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2434,(R Z7388 u108 108),Z2434,Z2434⟩,Z3568⟩,⟨⟨Z599,Z4844,Z599,Z599⟩,⟨(R u84 Z1437 84),Z5555,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u116 Z2649 116),Z3866⟩,⟨⟨Z803,Z4984,Z803,Z803⟩,⟨Z1657,(R Z5734 u102 102),Z1657,Z1657⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4230⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4451,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5313,Z1077,Z1077⟩,⟨(R u57 Z2097 57),Z7173,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3335⟩,⟨⟨(R u1 Z398 1),Z4736,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5448,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2479 u64 64),(R Z7508 u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3619⟩,⟨⟨Z681,Z4883,Z681,Z681⟩,⟨(R Z1497 u125 125),Z5594,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u116 Z2713 116),Z3991⟩,⟨⟨(R u65 Z849 65),(R Z5007 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,Z5799,Z1782,Z1782⟩,(R u57 Z2947 57),Z4267⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4506,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5340,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2233,(R Z7234 u108 108),Z2233,Z2233⟩,Z3390⟩,⟨⟨(R u74 (R Z487 u66 66) 74),Z4778,(R u74 (R Z487 u66 66) 74),(R u74 (R Z487 u66 66) 74)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5478,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2541 121),(R Z7627 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩,⟨⟨(R u71 Z736 71),Z4931,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1555,Z5639,Z1555,Z1555⟩,(R Z2769 u125 125),Z4034⟩,⟨⟨(R u84 Z894 84),Z5044,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5854,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R u121 Z3048 121),Z4303⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4599,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5367 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2268 u42 42),(R Z7287 u108 108),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3505⟩,⟨⟨Z544,Z4806,Z544,Z544⟩,⟨Z1388,Z5516,Z1388,Z1388⟩,⟨(R u116 Z2599 116),(R Z7753 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3826⟩,⟨⟨Z778,(R Z4955 u102 102),Z778,Z778⟩,⟨Z1600,Z5687,Z1600,Z1600⟩,(R Z2850 u63 63),Z4098⟩,⟨⟨Z969,Z5213,Z969,Z969⟩,⟨(R u7 Z1993 7),(R Z6841 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3208 126),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4407,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,(R Z5263 u102 102),Z1053,Z1053⟩,⟨Z2052,Z6976,Z2052,Z2052⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u7 Z344 7),Z4688,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1223,Z5427,Z1223,Z1223⟩,⟨(R u109 Z2440 109),(R Z7440 u108 108),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3579⟩,⟨⟨(R u109 Z632 109),(R Z4850 u102 102),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1443,Z5568,Z1443,Z1443⟩,(R u116 Z2695 116),Z3895⟩,⟨⟨Z807,Z4988,Z807,Z807⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5739 u102 102),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R u116 Z2910 116),Z4239⟩⟩,⟨⟨⟨Z156,(R Z4470 u102 102),Z156,Z156⟩,⟨(R (R Z1098 u30 30) u54 54),Z5320,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2194,(R Z7192 u28 28),Z2194,Z2194⟩,Z3351⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4744,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 Z1270 121),Z5452,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7548 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3651⟩,⟨⟨(R u74 Z690 74),Z4887,(R u74 Z690 74),(R u74 Z690 74)⟩,⟨(R u126 Z1533 126),(R Z5603 u102 102),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R Z2743 u54 54) u61 61),Z4002⟩,⟨⟨(R u65 Z856 65),Z5022,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,Z5804,Z1805,Z1805⟩,(R u121 Z2962 121),Z4278⟩⟩,⟨⟨⟨Z267,(R Z4530 u102 102),Z267,Z267⟩,⟨(R u7 Z1141 7),Z5346,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2239 u105 105) u108 108),(R Z7248 u28 28),(R (R Z2239 u105 105) u108 108),(R (R Z2239 u105 105) u108 108)⟩,Z3428⟩,⟨⟨Z500,Z4785,Z500,Z500⟩,⟨(R u74 Z1328 74),Z5492,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u121 Z2548 121),(R Z7669 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3780⟩,⟨⟨(R u71 Z745 71),Z4938,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1579 u63 63),(R Z5656 u102 102),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u126 Z2803 126),Z4059⟩,⟨⟨(R u84 Z905 84),Z5193,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,Z6757,Z1871,Z1871⟩,(R u121 Z3058 121),Z4314⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4650,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,(R Z5371 u102 102),Z1196,Z1196⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7301,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3522⟩,⟨⟨Z553,(R Z4815 u102 102),Z553,Z553⟩,⟨Z1392,Z5526,Z1392,Z1392⟩,⟨Z2626,(R (R Z7765 u28 28) u108 108),Z2626,Z2626⟩,Z3830⟩,⟨⟨Z788,Z4961,Z788,Z788⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5691,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2855,Z4191⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5218,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u71 Z2010 71),(R Z6852 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 Z3244 127),Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4370,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5229,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2019 71),(R Z6874 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z330 71),Z4662,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u20 20),Z5397,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2401,Z7334,Z2401,Z2401⟩,Z3545⟩,⟨⟨(R Z571 u28 28),Z4832,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1426,(R Z5535 u102 102),Z1426,Z1426⟩,⟨(R Z2635 u52 52),(R Z7793 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3858⟩,⟨⟨Z796,(R Z4968 u102 102),Z796,Z796⟩,⟨Z1644,(R Z5719 u102 102),Z1644,Z1644⟩,(R u127 Z2865 127),Z4203⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4422,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,Z5279,Z1067,Z1067⟩,⟨Z2076,(R Z6995 u28 28),Z2076,Z2076⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z365 71),Z4702,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1228,Z5437,Z1228,Z1228⟩,⟨Z2454,Z7456,Z2454,Z2454⟩,Z3610⟩,⟨⟨Z646,(R Z4856 u102 102),Z646,Z646⟩,⟨(R (R Z1472 u30 30) u61 61),Z5574,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u116 (R u84 Z2702 84) 116),Z3955⟩,⟨⟨(R u1 Z817 1),Z4996,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 (R u98 Z1746 98) 106),(R Z5745 u102 102),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,(R u116 Z2923 116),Z4255⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4486,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1118,Z5328,Z1118,Z1118⟩,⟨Z2204,Z7199,Z2204,Z2204⟩,Z3373⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4768,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u121 Z1279 121),(R Z5460 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2509 57),(R Z7590 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3696⟩,⟨⟨(R u7 Z713 7),Z4895,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1542 126),Z5621,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2751,Z4022⟩,⟨⟨Z882,Z5036,Z882,Z882⟩,⟨Z1817,Z5839,Z1817,Z1817⟩,(R u57 Z3022 57),Z4290⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),(R Z4545 u102 102),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u71 Z1163 71),Z5356,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2250,(R Z7256 u28 28),Z2250,Z2250⟩,Z3489⟩,⟨⟨Z525,Z4792,Z525,Z525⟩,⟨Z1358,Z5500,Z1358,Z1358⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z7729 u108 108),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3803⟩,⟨⟨Z758,Z4945,Z758,Z758⟩,⟨(R u127 Z1588 127),(R Z5661 u102 102),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R Z2821 u102 102),Z4071⟩,⟨⟨Z935,Z5202,Z935,Z935⟩,⟨(R Z1920 u102 102),Z6786,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4326 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4379 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5247 u102 102),Z1023,Z1023⟩,⟨Z2030,(R Z6913 u108 108),Z2030,Z2030⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u7 Z336 7),Z4674,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1213 84),Z5401,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u127 (R u109 Z2430 109) 127),Z7342,(R u127 (R u109 Z2430 109) 127),(R u127 (R u109 Z2430 109) 127)⟩,Z3563⟩,⟨⟨(R u74 Z583 74),Z4840,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1433,(R Z5539 u102 102),Z1433,Z1433⟩,⟨(R u116 Z2644 116),(R Z7829 u108 108),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3862⟩,⟨⟨Z800,Z4979,Z800,Z800⟩,⟨Z1654,(R Z5723 u102 102),Z1654,Z1654⟩,Z2874,Z4218⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4446,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1074,Z5295,Z1074,Z1074⟩,⟨(R Z2080 u102 102),(R Z7018 u108 108),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3319⟩,⟨⟨(R u71 Z369 71),Z4722,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),(R Z5443 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2463,(R Z7479 u108 108),Z2463,Z2463⟩,Z3615⟩,⟨⟨(R u46 Z667 46),Z4871,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1487,Z5589,Z1487,Z1487⟩,(R u116 (R u84 Z2710 84) 116),Z3986⟩,⟨⟨(R u65 Z843 65),Z5000,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,Z5796,Z1768,Z1768⟩,(R u57 Z2941 57),Z4262⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4494,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,Z5334,Z1126,Z1126⟩,⟨Z2212,(R Z7217 u28 28),Z2212,Z2212⟩,Z3385⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R Z4773 u102 102),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5475,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2518 57),Z7613,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3752⟩,⟨⟨(R u7 Z723 7),(R Z4926 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1547,Z5635,Z1547,Z1547⟩,Z2761,Z4027⟩,⟨⟨(R Z887 u20 20),Z5040,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1827,Z5845,Z1827,Z1827⟩,(R u127 (R u121 Z3045 121) 127),Z4296⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4594,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z5361,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2260,Z7275,Z2260,Z2260⟩,Z3500⟩,⟨⟨Z540,Z4801,Z540,Z540⟩,⟨Z1368,(R Z5510 u102 102),Z1368,Z1368⟩,⟨(R u116 (R u98 Z2589 98) 116),(R Z7749 u28 28),(R u116 (R u98 Z2589 98) 116),(R u116 (R u98 Z2589 98) 116)⟩,Z3823⟩,⟨⟨Z774,Z4950,Z774,Z774⟩,⟨(R u127 Z1594 127),Z5676,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2832,(R Z4079 u102 102)⟩,⟨⟨(R u84 Z945 84),Z5209,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1984 7),Z6811,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3120 u108 108) u122 122),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4402,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,(R Z5259 u102 102),Z1046,Z1046⟩,⟨Z2044,(R Z6955 u108 108),Z2044,Z2044⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u7 Z340 7),Z4682,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),(R Z5420 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u127 Z2435 127),(R Z7407 u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3570⟩,⟨⟨(R Z621 u45 45),Z4845,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u84 Z1438 84),Z5556,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2651,Z3868⟩,⟨⟨Z804,Z4985,Z804,Z804⟩,⟨Z1658,(R Z5735 u102 102),Z1658,Z1658⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4231⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4455,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5315,Z1079,Z1079⟩,⟨(R u57 Z2099 57),Z7179,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3337⟩,⟨⟨(R u1 Z401 1),Z4738,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1254 57),Z5449,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2489,(R Z7518 u108 108),Z2489,Z2489⟩,Z3620⟩,⟨⟨(R u74 Z683 74),Z4884,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1498 u125 125),(R Z5599 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2719,Z3994⟩,⟨⟨(R u65 Z851 65),(R Z5008 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5800,Z1788,Z1788⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4270 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4518 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5341 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2236 u105 105) u108 108),Z7243,(R (R Z2236 u105 105) u108 108),(R (R Z2236 u105 105) u108 108)⟩,Z3422⟩,⟨⟨Z496,Z4779,Z496,Z496⟩,⟨(R u74 Z1317 74),Z5488,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u121 Z2542 121),(R Z7629 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩,⟨⟨(R u71 Z739 71),Z4932,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1556,Z5640,Z1556,Z1556⟩,(R Z2770 u125 125),Z4038⟩,⟨⟨Z899,Z5047,Z899,Z899⟩,⟨(R u98 Z1845 98),(R Z6727 u108 108),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u127 (R u121 Z3055 121) 127),Z4304⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4602,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1177,(R Z5368 u102 102),Z1177,Z1177⟩,⟨(R u109 Z2336 109),(R Z7289 u108 108),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3506⟩,⟨⟨Z545,Z4807,Z545,Z545⟩,⟨Z1389,(R Z5521 u102 102),Z1389,Z1389⟩,⟨(R u116 (R u98 Z2602 98) 116),(R (R Z7759 u28 28) u108 108),(R u116 (R u98 Z2602 98) 116),(R u116 (R u98 Z2602 98) 116)⟩,Z3827⟩,⟨⟨Z779,Z4957,Z779,Z779⟩,⟨Z1606,Z5688,Z1606,Z1606⟩,(R Z2851 u63 63),Z4099⟩,⟨⟨(R u84 Z997 84),Z5215,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1995 7),(R Z6843 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z4349⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4410,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R Z5264 u102 102),Z1054,Z1054⟩,⟨Z2061,(R Z6978 u108 108),Z2061,Z2061⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z361 71),Z4694,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,Z5428,Z1224,Z1224⟩,⟨(R u127 (R u109 Z2441 109) 127),(R Z7446 u28 28),(R u127 (R u109 Z2441 109) 127),(R u127 (R u109 Z2441 109) 127)⟩,Z3589⟩,⟨⟨(R u109 Z635 109),(R Z4852 u102 102),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1447,Z5569,Z1447,Z1447⟩,(R u116 (R u84 Z2696 84) 116),Z3911⟩,⟨⟨Z808,Z4989,Z808,Z808⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5740 u102 102),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2913,Z4246⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4477,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5321,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2196,Z7193,Z2196,Z2196⟩,Z3352⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4745,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 Z1271 121),(R Z5455 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7557 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3656⟩,⟨⟨Z692,Z4889,Z692,Z692⟩,⟨(R u126 Z1535 126),(R Z5605 u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R Z2744 u54 54) u61 61),Z4004⟩,⟨⟨Z859,Z5023,Z859,Z859⟩,⟨Z1813,Z5807,Z1813,Z1813⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z4279⟩⟩,⟨⟨⟨Z268,(R Z4531 u102 102),Z268,Z268⟩,⟨(R u7 Z1146 7),Z5347,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2241 u105 105),(R Z7250 u28 28),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3433⟩,⟨⟨Z503,Z4786,Z503,Z503⟩,⟨(R u74 Z1331 74),Z5494,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u121 Z2550 121),(R Z7692 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3783⟩,⟨⟨(R u71 Z746 71),Z4939,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1580,(R Z5657 u102 102),Z1580,Z1580⟩,(R u126 Z2807 126),Z4060⟩,⟨⟨Z908,Z5196,Z908,Z908⟩,⟨(R Z1893 u45 45),(R Z6760 u108 108),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 Z3059 121),Z4315⟩⟩,⟨⟨⟨(R u71 Z326 71),Z4651,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1197,Z5383,Z1197,Z1197⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z7314,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3528⟩,⟨⟨Z555,Z4817,Z555,Z555⟩,⟨Z1393,Z5528,Z1393,Z1393⟩,⟨Z2629,(R Z7778 u108 108),Z2629,Z2629⟩,Z3832⟩,⟨⟨Z790,Z4962,Z790,Z790⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5696,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u127 Z2856 127),Z4194⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5219,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u71 Z2012 71),Z6864,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z3245 127),Z4354⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4371,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5235,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2021 71),(R Z6878 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z331 71),Z4666,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1209 84),Z5398,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2425 u45 45) u63 63),Z7336,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,Z3546⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4834,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u84 Z1428 84),(R Z5536 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2637 u52 52),(R Z7823 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3859⟩,⟨⟨Z797,Z4972,Z797,Z797⟩,⟨Z1646,(R Z5720 u102 102),Z1646,Z1646⟩,(R u127 Z2866 127),Z4206⟩⟩,⟨⟨⟨Z88,(R Z4427 u102 102),Z88,Z88⟩,⟨Z1070,Z5283,Z1070,Z1070⟩,⟨(R Z2077 u102 102),(R Z6996 u28 28),(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z366 71),Z4703,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1232,Z5438,Z1232,Z1232⟩,⟨(R u46 Z2456 46),(R Z7457 u108 108),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3611⟩,⟨⟨Z652,(R Z4857 u102 102),Z652,Z652⟩,⟨(R Z1473 u61 61),Z5578,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u116 (R u84 Z2705 84) 116),Z3967⟩,⟨⟨(R u1 Z823 1),Z4997,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z5747 u102 102),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,Z2924,Z4258⟩⟩,⟨⟨⟨Z194,Z4488,Z194,Z194⟩,⟨Z1123,(R Z5329 u102 102),Z1123,Z1123⟩,⟨Z2207,Z7201,Z2207,Z2207⟩,Z3375⟩,⟨⟨(R u74 Z472 74),Z4769,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u121 Z1280 121),(R Z5461 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2512 57),(R Z7592 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3716⟩,⟨⟨(R u7 Z716 7),Z4922,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1544 126),Z5632,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2755,Z4023⟩,⟨⟨Z883,Z5037,Z883,Z883⟩,⟨Z1818,Z5840,Z1818,Z1818⟩,(R u57 Z3032 57),Z4291⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),(R Z4546 u102 102),(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,⟨(R u71 Z1165 71),Z5357,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2251,Z7258,Z2251,Z2251⟩,Z3491⟩,⟨⟨Z529,Z4793,Z529,Z529⟩,⟨(R Z1363 u28 28),Z5503,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7734 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3805⟩,⟨⟨Z764,Z4946,Z764,Z764⟩,⟨(R u127 Z1589 127),Z5673,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2825,Z4074⟩,⟨⟨(R Z938 u20 20),Z5203,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u46 Z1926 46),Z6788,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4396,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z5249,Z1032,Z1032⟩,⟨Z2033,Z6916,Z2033,Z2033⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u7 Z337 7),Z4675,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1215 84),Z5403,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2432,Z7347,Z2432,Z2432⟩,Z3564⟩,⟨⟨(R u74 Z584 74),Z4842,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R u84 Z1434 84),(R Z5540 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u116 Z2645 116),(R Z7843 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3863⟩,⟨⟨Z801,(R Z4980 u102 102),Z801,Z801⟩,⟨Z1655,(R Z5732 u102 102),Z1655,Z1655⟩,Z2878,Z4219⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4447,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1075,Z5296,Z1075,Z1075⟩,⟨Z2081,(R Z7027 u108 108),Z2081,Z2081⟩,Z3326⟩,⟨⟨(R u71 Z370 71),Z4734,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1244 57),Z5445,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 Z2469 46),(R Z7483 u108 108),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3616⟩,⟨⟨(R u74 Z679 74),Z4872,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R Z1495 u125 125),Z5591,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u116 (R u84 Z2711 84) 116),Z3988⟩,⟨⟨(R u65 Z845 65),(R Z5003 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,Z5797,Z1771,Z1771⟩,(R u57 Z2945 57),Z4263⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4498,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,Z5335,Z1127,Z1127⟩,⟨Z2213,(R Z7223 u108 108),Z2213,Z2213⟩,Z3386⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4775,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5476,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2535 121),(R Z7614 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩,⟨⟨(R u7 Z725 7),Z4928,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,Z5636,Z1553,Z1553⟩,(R Z2766 u125 125),Z4030⟩,⟨⟨(R u84 Z891 84),Z5042,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1836,Z5848,Z1836,Z1836⟩,(R u121 Z3046 121),Z4299⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4595,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5364 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2261,(R Z7283 u108 108),Z2261,Z2261⟩,Z3501⟩,⟨⟨Z541,(R Z4802 u102 102),Z541,Z541⟩,⟨Z1370,Z5512,Z1370,Z1370⟩,⟨(R u98 Z2596 98),(R (R Z7750 u28 28) u108 108),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3824⟩,⟨⟨Z775,Z4952,Z775,Z775⟩,⟨(R u127 Z1597 127),Z5677,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2837,Z4086⟩,⟨⟨(R u84 Z948 84),Z5210,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1986 7),(R Z6814 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3201 126),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4403,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,(R Z5261 u102 102),Z1049,Z1049⟩,⟨Z2046,(R Z6967 u108 108),Z2046,Z2046⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u7 Z341 7),Z4683,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),Z5424,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u127 Z2437 127),(R Z7419 u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3572⟩,⟨⟨(R u109 Z629 109),Z4846,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1439,Z5566,Z1439,Z1439⟩,Z2665,Z3875⟩,⟨⟨Z805,Z4986,Z805,Z805⟩,⟨(R u1 Z1675 1),(R Z5736 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4234⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4459,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z5316 u102 102),Z1082,Z1082⟩,⟨Z2189,Z7189,Z2189,Z2189⟩,Z3339⟩,⟨⟨(R u1 Z402 1),Z4739,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1265 121),Z5450,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2500,(R (R Z7527 u28 28) u108 108),Z2500,Z2500⟩,Z3642⟩,⟨⟨(R u74 Z684 74),Z4885,(R u74 Z684 74),(R u74 Z684 74)⟩,⟨(R Z1499 u125 125),(R Z5601 u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2740 u54 54) u61 61),Z3998⟩,⟨⟨(R u65 Z853 65),(R Z5009 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1799,Z5802,Z1799,Z1799⟩,(R u121 Z2955 121),(R Z4271 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4526 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z5343,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2237 u105 105) u108 108),(R Z7244 u108 108),(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,Z3425⟩,⟨⟨Z497,Z4782,Z497,Z497⟩,⟨(R u74 Z1322 74),Z5489,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u121 Z2544 121),(R Z7639 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3776⟩,⟨⟨(R u71 Z740 71),Z4934,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1558,Z5643,Z1558,Z1558⟩,(R Z2771 u125 125),Z4042⟩,⟨⟨(R u84 Z901 84),Z5048,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6753,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,(R u127 (R u121 Z3056 121) 127),Z4306⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4603,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5369 u102 102),Z1182,Z1182⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z7295,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3517⟩,⟨⟨Z546,Z4809,Z546,Z546⟩,⟨Z1390,Z5523,Z1390,Z1390⟩,⟨(R u98 Z2605 98),(R Z7762 u28 28),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3828⟩,⟨⟨Z785,Z4959,Z785,Z785⟩,⟨Z1614,Z5689,Z1614,Z1614⟩,(R u127 Z2853 127),Z4103⟩,⟨⟨(R u84 Z998 84),Z5216,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1996 7),(R (R Z6844 u28 28) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 Z3242 127),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4411,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1056,(R Z5265 u102 102),Z1056,Z1056⟩,⟨Z2064,(R Z6982 u28 28),Z2064,Z2064⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z362 71),Z4695,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1225 84),Z5431,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u127 (R u109 Z2443 109) 127),(R Z7448 u28 28),(R u127 (R u109 Z2443 109) 127),(R u127 (R u109 Z2443 109) 127)⟩,Z3591⟩,⟨⟨(R u109 Z638 109),(R Z4853 u102 102),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5570,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u116 (R u84 Z2699 84) 116),Z3927⟩,⟨⟨Z809,(R Z4991 u102 102),Z809,Z809⟩,⟨(R u65 Z1698 65),(R Z5741 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2916 116),Z4248⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4478,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5322,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2198,Z7195,Z2198,Z2198⟩,Z3353⟩,⟨⟨(R u65 Z424 65),Z4746,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R Z5457 u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2504 u110 110),(R Z7563 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3663⟩,⟨⟨(R Z702 u110 110),Z4890,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1536 126),(R Z5606 u102 102),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2745 u61 61),(R Z4006 u102 102)⟩,⟨⟨Z864,Z5024,Z864,Z864⟩,⟨Z1814,Z5808,Z1814,Z1814⟩,Z3018,Z4285⟩⟩,⟨⟨⟨Z270,(R Z4535 u102 102),Z270,Z270⟩,⟨(R u7 Z1148 7),Z5349,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2247,(R Z7252 u28 28),Z2247,Z2247⟩,Z3437⟩,⟨⟨Z514,Z4787,Z514,Z514⟩,⟨(R Z1336 u122 122),Z5495,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2551 121),(R (R Z7693 u28 28) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3784⟩,⟨⟨(R u71 Z748 71),Z4940,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1583 127),(R Z5658 u102 102),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u126 Z2809 126),Z4062⟩,⟨⟨(R Z915 u66 66),(R Z5197 u102 102),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u109 Z1908 109),Z6761,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u121 Z3060 121),Z4318⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4654,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1202,Z5384,Z1202,Z1202⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7320,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3530⟩,⟨⟨Z564,Z4819,Z564,Z564⟩,⟨Z1421,Z5529,Z1421,Z1421⟩,⟨Z2632,(R Z7787 u108 108),Z2632,Z2632⟩,Z3833⟩,⟨⟨Z791,Z4963,Z791,Z791⟩,⟨Z1633,Z5703,Z1633,Z1633⟩,(R u127 Z2859 127),Z4195⟩,⟨⟨(R u84 Z1007 84),Z5223,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2013 71),(R Z6865 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 Z3246 127),Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4374,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5236 u102 102),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2022 71),(R Z6880 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z333 71),Z4667,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,Z5399,Z1210,Z1210⟩,⟨(R u109 Z2428 109),Z7337,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3547⟩,⟨⟨(R u74 Z573 74),Z4835,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u84 Z1429 84),(R Z5537 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u116 Z2640 116),Z7824,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3860⟩,⟨⟨Z798,Z4973,Z798,Z798⟩,⟨Z1651,(R Z5721 u102 102),Z1651,Z1651⟩,(R u127 Z2868 127),Z4207⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4435,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,Z5292,Z1072,Z1072⟩,⟨(R Z2078 u102 102),(R (R Z6997 u28 28) u108 108),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3317⟩,⟨⟨(R u71 Z367 71),Z4711,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,Z5439,Z1235,Z1235⟩,⟨Z2459,Z7458,Z2459,Z2459⟩,Z3613⟩,⟨⟨Z654,Z4869,Z654,Z654⟩,⟨Z1475,Z5579,Z1475,Z1475⟩,(R u116 (R u84 Z2707 84) 116),Z3974⟩,⟨⟨(R u1 Z825 1),Z4998,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u102 102),(R Z5748 u102 102),(R (R u98 (R Z1761 u66 66) 98) u102 102),(R (R u98 (R Z1761 u66 66) 98) u102 102)⟩,Z2928,Z4259⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4490,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,Z5331,Z1124,Z1124⟩,⟨Z2209,(R Z7211 u108 108),Z2209,Z2209⟩,Z3382⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4771,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨Z1282,(R Z5462 u102 102),Z1282,Z1282⟩,⟨(R u57 Z2515 57),(R (R Z7593 u28 28) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3722⟩,⟨⟨(R u7 Z719 7),Z4924,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1545 126),Z5633,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2757,Z4024⟩,⟨⟨Z884,Z5038,Z884,Z884⟩,⟨Z1823,Z5841,Z1823,Z1823⟩,(R u57 Z3033 57),Z4294⟩⟩,⟨⟨⟨(R Z297 u102 102),(R Z4547 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1167 71),Z5358,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2252,Z7273,Z2252,Z2252⟩,Z3495⟩,⟨⟨Z535,Z4794,Z535,Z535⟩,⟨(R Z1364 u28 28),Z5504,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7736 u28 28),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3806⟩,⟨⟨Z770,Z4947,Z770,Z770⟩,⟨Z1591,Z5674,Z1591,Z1591⟩,Z2826,Z4076⟩,⟨⟨(R Z940 u20 20),Z5205,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u46 Z1939 46),(R Z6789 u108 108),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4398,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,Z5251,Z1038,Z1038⟩,⟨Z2041,Z6920,Z2041,Z2041⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u7 Z338 7),Z4678,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1217,Z5409,Z1217,Z1217⟩,⟨(R u127 Z2433 127),Z7364,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3566⟩,⟨⟨(R Z597 u108 108),Z4843,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1435 84),Z5552,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u116 Z2646 116),(R Z7845 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3864⟩,⟨⟨Z802,Z4982,Z802,Z802⟩,⟨Z1656,(R Z5733 u102 102),Z1656,Z1656⟩,Z2888,Z4227⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4450,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5298,Z1076,Z1076⟩,⟨(R Z2082 u102 102),(R Z7033 u108 108),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3333⟩,⟨⟨Z386,Z4735,Z386,Z386⟩,⟨(R u57 Z1245 57),Z5447,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2472,(R Z7485 u108 108),Z2472,Z2472⟩,Z3617⟩,⟨⟨Z680,Z4874,Z680,Z680⟩,⟨(R Z1496 u125 125),Z5592,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u116 (R u84 Z2712 84) 116),Z3990⟩,⟨⟨(R u65 Z847 65),(R Z5006 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,Z5798,Z1773,Z1773⟩,(R u57 Z2946 57),Z4266⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4502,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,Z5337,Z1128,Z1128⟩,⟨Z2214,Z7226,Z2214,Z2214⟩,Z3388⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z4777,(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z5477,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R u121 Z2538 121),(R Z7623 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3762⟩,⟨⟨(R u71 Z733 71),Z4930,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1554,Z5638,Z1554,Z1554⟩,(R Z2767 u125 125),Z4031⟩,⟨⟨(R u84 Z892 84),Z5043,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1839 u34 34) u52 52),Z5850,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,(R u121 Z3047 121),Z4302⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4598,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5366 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2262,Z7284,Z2262,Z2262⟩,Z3503⟩,⟨⟨Z543,Z4804,Z543,Z543⟩,⟨Z1379,Z5514,Z1379,Z1379⟩,⟨(R u116 (R u98 Z2598 98) 116),(R Z7751 u28 28),(R u116 (R u98 Z2598 98) 116),(R u116 (R u98 Z2598 98) 116)⟩,Z3825⟩,⟨⟨Z777,Z4954,Z777,Z777⟩,⟨(R u127 Z1598 127),Z5678,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2838,Z4095⟩,⟨⟨(R u84 Z952 84),(R Z5211 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1987 7),(R Z6835 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3203 126),Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4406,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,(R Z5262 u102 102),Z1051,Z1051⟩,⟨Z2047,(R Z6972 u28 28),Z2047,Z2047⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u7 Z343 7),Z4686,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,Z5425,Z1222,Z1222⟩,⟨(R u127 (R u109 Z2439 109) 127),(R Z7430 u108 108),(R u127 (R u109 Z2439 109) 127),(R u127 (R u109 Z2439 109) 127)⟩,Z3574⟩,⟨⟨Z631,Z4847,Z631,Z631⟩,⟨(R u84 Z1440 84),Z5567,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u116 Z2693 116),Z3881⟩,⟨⟨Z806,Z4987,Z806,Z806⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5738 u102 102),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2908,Z4235⟩⟩,⟨⟨⟨Z141,Z4462,Z141,Z141⟩,⟨Z1088,Z5318,Z1088,Z1088⟩,⟨Z2191,Z7191,Z2191,Z2191⟩,Z3341⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4742,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 Z1268 121),Z5451,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2501 u108 108) u110 110),Z7547,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3649⟩,⟨⟨(R u74 Z689 74),Z4886,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u126 Z1530 126),(R Z5602 u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2741 u54 54) u61 61),Z3999⟩,⟨⟨(R u65 Z854 65),(R Z5010 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1802,Z5803,Z1802,Z1802⟩,(R u121 Z2957 121),(R Z4272 u102 102)⟩⟩,⟨⟨⟨Z247,(R Z4527 u102 102),Z247,Z247⟩,⟨(R u7 Z1139 7),Z5345,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2238 u105 105) u108 108),Z7247,(R (R Z2238 u105 105) u108 108),(R (R Z2238 u105 105) u108 108)⟩,Z3427⟩,⟨⟨Z499,Z4784,Z499,Z499⟩,⟨(R u74 Z1326 74),Z5490,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u121 Z2547 121),(R (R Z7648 u28 28) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3778⟩,⟨⟨(R u71 Z742 71),Z4937,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1559,(R Z5654 u102 102),Z1559,Z1559⟩,(R u126 Z2800 126),Z4058⟩,⟨⟨(R u84 Z903 84),Z5049,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z6754 u28 28),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R u127 (R u121 Z3057 121) 127),Z4308⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4614,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1191,(R Z5370 u102 102),Z1191,Z1191⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z7298,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3519⟩,⟨⟨Z551,Z4810,Z551,Z551⟩,⟨Z1391,Z5525,Z1391,Z1391⟩,⟨Z2613,(R (R Z7763 u28 28) u108 108),Z2613,Z2613⟩,Z3829⟩,⟨⟨Z787,Z4960,Z787,Z787⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5690,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2854,Z4114⟩,⟨⟨(R u84 Z1002 84),Z5217,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2007 71),(R Z6845 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 Z3243 127),Z4351⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4414,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1058,(R Z5266 u102 102),Z1058,Z1058⟩,⟨Z2073,Z6987,Z2073,Z2073⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z363 71),Z4698,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),(R Z5432 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u127 Z2444 127),(R (R Z7449 u28 28) u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3593⟩,⟨⟨(R u109 Z641 109),(R Z4854 u102 102),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5572,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u116 Z2700 116),Z3939⟩,⟨⟨Z810,Z4993,Z810,Z810⟩,⟨(R u65 Z1704 65),(R Z5743 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2920,Z4253⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4479,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1109,Z5323,Z1109,Z1109⟩,⟨Z2200,Z7197,Z2200,Z2200⟩,Z3357⟩,⟨⟨(R u65 Z427 65),Z4747,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R Z5458 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7584 u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3671⟩,⟨⟨(R u7 Z707 7),Z4891,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1539 126),Z5618,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2748,Z4014⟩,⟨⟨Z871,Z5025,Z871,Z871⟩,⟨Z1815,Z5811,Z1815,Z1815⟩,(R u57 Z3020 57),Z4287⟩⟩,⟨⟨⟨Z287,(R Z4539 u102 102),Z287,Z287⟩,⟨(R u7 Z1149 7),(R Z5352 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2248,(R (R Z7253 u28 28) u108 108),Z2248,Z2248⟩,Z3446⟩,⟨⟨Z515,(R Z4788 u102 102),Z515,Z515⟩,⟨Z1341,Z5496,Z1341,Z1341⟩,⟨Z2556,(R Z7714 u108 108),Z2556,Z2556⟩,Z3789⟩,⟨⟨(R u71 Z749 71),(R Z4941 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1585,(R Z5659 u102 102),Z1585,Z1585⟩,(R u126 Z2813 126),Z4063⟩,⟨⟨Z917,Z5199,Z917,Z917⟩,⟨(R u109 Z1911 109),Z6763,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z3071,Z4319⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4655,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1203 u20 20),Z5385,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7332,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3531⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4822,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u84 Z1422 84),Z5530,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2633,Z7788,Z2633,Z2633⟩,Z3835⟩,⟨⟨Z794,Z4964,Z794,Z794⟩,⟨Z1638,Z5705,Z1638,Z1638⟩,(R u127 Z2860 127),Z4198⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5224 u102 102),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2016 71),Z6866,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 Z3247 127),Z4359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23952 ok23952)
