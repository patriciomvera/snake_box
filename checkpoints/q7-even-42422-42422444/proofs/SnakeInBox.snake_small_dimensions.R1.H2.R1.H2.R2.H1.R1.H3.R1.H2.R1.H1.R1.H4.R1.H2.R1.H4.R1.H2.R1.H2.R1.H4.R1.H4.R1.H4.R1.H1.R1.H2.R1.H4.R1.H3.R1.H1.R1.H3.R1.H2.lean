import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s37466 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 10805780625) (lf 1117021359777448042) (lf 10805780625) (lf 10805780625)) (node (lf 936861435992506508) (lf 1008926169741606956) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194661) (lf 6272559594774731063308) (lf 7584194661) (lf 7584194661))) (node (node (lf 11342651529) (lf 92369178419224) (lf 11342651529) (lf 11342651529)) (node (lf 1053937981793255562) (lf 9150539907251877609496) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12544182333624451366932) (lf 9150539935839179931724) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1007667) (lf 765693307493105684) (lf 1007667) (lf 1007667))) (node (node (lf 14027202705) (lf 131952670539787) (lf 14027202705) (lf 14027202705)) (node (lf 135252682260630) (lf 1080980466318344220) (lf 135252682260630) (lf 135252682260630)) (node (lf 1826911) (lf 1035951066443415638) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 7453277332776530870314) (lf 3211529) (lf 3211529))) (node (node (lf 119307280507017) (lf 1080980467862077524) (lf 119307280507017) (lf 119307280507017)) (node (lf 125908377247941) (lf 125355600674902) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134568226422340206660) (lf 9372026982006338224234) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3227961))) (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 92369177640984) (lf 12013887651) (lf 12013887651)) (node (lf 14027448519) (lf 1117019159478976556) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332299202606) (lf 6051252709085342334988) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 918813498284261508) (lf 1035911486507892760) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228243499) (lf 8486511163792654336024) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470535) (lf 8634103159368411021388) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800679) (lf 1071938082557460500) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 123154631229484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732696719070832476190) (lf 1035953265466703900) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 140202699612367) (lf 1117024657037197398) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227927) (lf 8191327255104513048646) (lf 3227927) (lf 3227927))) (node (node (lf 120407194820755) (lf 131950724382806) (lf 120407194820755) (lf 120407194820755)) (node (lf 14564253893) (lf 1144037461929738336) (lf 14564253893) (lf 14564253893)) (node (lf 57731273252903) (lf 8190984947447971807240) (lf 57731273252903) (lf 57731273252903)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 83568655433752) (lf 1368103) (lf 1368103)) (node (lf 12396716473473078755344) (lf 1144030862041055290) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140203773452495) (lf 8191327223218675843084) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433745) (lf 116557561364508) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 9371999915328597213208) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 1035944469373567060) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712122584) (lf 972859989864153110) (lf 16712122584) (lf 16712122584))) (node (node (lf 116558434312324) (lf 126450682773515) (lf 116558434312324) (lf 116558434312324)) (node (lf 4765294659) (lf 125355600674860) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401054597152) (lf 9372026973210245202010) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277089)) (node (node (lf 2214846491) (lf 1144034161448697946) (lf 2214846491) (lf 2214846491)) (node (lf 58829979623499) (lf 5771837484) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108012517094375590) (lf 6272586614173472079880) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457357))) (node (node (node (lf 581639) (lf 3391869) (lf 581639) (lf 581639)) (node (lf 97318121824393) (lf 1116976278525132824) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728595) (lf 1117018059967332410) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 7969687075554907602964) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 11275427884) (lf 5435957261) (lf 5435957261)) (node (lf 1466515) (lf 5771722780) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 8634112170965712289876) (lf 1794139) (lf 1794139)) (node (lf 140204310388927) (lf 7969759141945038684196) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 48930482233367) (lf 1053954472319729740) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042021381) (lf 1026932876501614668) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772459235) (lf 8634112179761805312100) (lf 15772459235) (lf 15772459235)) (lf 3375405)) (node (node (lf 14966579355) (lf 1080989262411497483) (lf 14966579355) (lf 14966579355)) (node (lf 8634058123378647646346) (lf 116554004594732) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 109412288176133265261609002) (lf 7453277314084833198088) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3490135)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 1008894837821472912) (lf 1144050653854679160) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1695823) (lf 1035951066443415596) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 7305577262904345001996) (lf 7315693613) (lf 7315693613))) (node (node (lf 221195) (lf 954846689523597319) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 1026904284635775000) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 1035940071327055948) (lf 119311307530389) (lf 119311307530389)) (node (lf 13651140118577370775602) (lf 7969849205141493235732) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1812111379) (lf 136350717116427) (lf 1812111379) (lf 1812111379)) (node (lf 34638576115739) (lf 123151745466396) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701855) (lf 1144037459110920278) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326217) (lf 8781541985277836836906) (lf 3326217) (lf 3326217))) (node (node (lf 720660063086346376) (lf 1144030862645379156) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630279) (lf 136350717116502) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 738667312957390860) (lf 125909316706469) (lf 125909316706469)) (lf 3391803))) (node (node (node (lf 1597579) (lf 3539307) (lf 1597579) (lf 1597579)) (node (lf 6778298403) (lf 92369177985048) (lf 6778298403) (lf 6778298403)) (node (lf 14966972619) (lf 1144042956669141036) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090831) (lf 7969732107153134878732) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 253969) (lf 1080947480969019403) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 9371954879332323426328) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151174) (lf 8855473095452583051340) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 7305649325995941199894) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946361877) (lf 128652189450284) (lf 1946361877) (lf 1946361877)) (node (lf 1564831) (lf 1144039658134208540) (lf 1564831) (lf 1564831)) (node (lf 1144037465621479582) (lf 8486511200076538052698) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162395) (lf 8191327257303536304202) (lf 3162395) (lf 3162395))) (node (node (lf 119857170497674) (lf 139646433148939) (lf 119857170497674) (lf 119857170497674)) (node (lf 14564253833) (lf 1117018063188721764) (lf 14564253833) (lf 14564253833)) (node (lf 108203214782563847118798918) (lf 7231790284410349322248) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 3473779) (lf 13221568645) (lf 13221568645)) (node (lf 1324114368627269638) (lf 1035911484024389656) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 16174948559) (lf 131948912230458) (lf 16174948559) (lf 16174948559)) (node (lf 8855513644349823500462) (lf 5903633724897170210836) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695883) (lf 123151744991239) (lf 1695883) (lf 1695883)) (node (lf 1369155862660481040) (lf 11274649628) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 12691900407449987498008) (lf 1144030862041071700) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1007723) (lf 7453205266386399789082) (lf 1007723) (lf 1007723))) (node (node (lf 84023517438318590189256710) (lf 136348502523962) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13356277955) (lf 136350717116460) (lf 13356277955) (lf 13356277955)) (node (lf 123709958062288) (lf 8855464099248444571744) (lf 123709958062288) (lf 123709958062288)) (lf 3227941)) (node (node (lf 2080595991) (lf 1035951068926492768) (lf 2080595991) (lf 2080595991)) (node (lf 99740291233317385788735498) (lf 131948912001068) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755045) (lf 8781343808202534502408) (lf 66527500755045) (lf 66527500755045)) (lf 3244369))) (node (node (node (lf 1630343) (lf 3506557) (lf 1630343) (lf 1630343)) (node (lf 792726454291169416) (lf 8412634115505134338072) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6107619411) (lf 1144040757645852730) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 6272613642368306118676) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288604689) (lf 116559507972180) (lf 3288604689) (lf 3288604689)) (node (lf 169328146415636) (lf 136347495268380) (lf 169328146415636) (lf 169328146415636)) (node (lf 12765696389844703002650) (lf 8855491114249139077204) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140204243140798) (lf 792723701350400036) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214797333) (lf 1117004867103031372) (lf 2214797333) (lf 2214797333)) (node (lf 11953940565911115702276) (lf 1117004869049188428) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15504007363) (lf 8855491123045232099428) (lf 15504007363) (lf 15504007363)) (lf 3211569)) (node (node (lf 8191210140627843104918) (lf 1144039659006836836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 59928820162635) (lf 1053958868151468076) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407411962027) (lf 8191246156226359771144) (lf 131407411962027) (lf 131407411962027)) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3359079) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 954846689523630104) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 1144037459110920236) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574827) (lf 8191020978444014092300) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1269899) (lf 83571944112152) (lf 1269899) (lf 1269899)) (node (lf 11068532857727317475340) (lf 1116976278525362200) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118761551708308) (lf 9150566957436944203852) (lf 118761551708308) (lf 118761551708308)) (node (lf 1859795) (lf 7674755343157132083220) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 112159246352428) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 1008926169741606940) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658228184424664121374) (lf 1144039658134208598) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162383) (lf 8191291214212866113584) (lf 3162383) (lf 3162383))) (node (node (lf 972865490711134344) (lf 123154362794070) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12027736550504384708614) (lf 1035947772337766490) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 125909249589412) (lf 747680009770287126) (lf 125909249589412) (lf 125909249589412)) (lf 3162431))) (node (node (node (lf 7158066364012550996100) (lf 3260783) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905424130211) (lf 1035920283473330200) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040845519) (lf 1008918473160097850) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058031) (lf 7453250294686092181516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647179) (lf 1143997877296545816) (lf 647179) (lf 647179)) (node (lf 16040468655) (lf 9150611964845915668504) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215052822) (lf 9150639015030982262860) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023655) (lf 7969741119849947774998) (lf 2023655) (lf 2023655))) (node (node (lf 5704425477) (lf 139646432804871) (lf 5704425477) (lf 5704425477)) (node (lf 17114325167) (lf 1144046255204073500) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 8486529214475047567450) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 999913473465630800) (lf 3293467) (lf 3293467))) (node (node (lf 15944730714125) (lf 1035947767908483083) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564335753) (lf 1144040760464621670) (lf 14564335753) (lf 14564335753)) (node (lf 127008828350631) (lf 6124994647185017716744) (lf 127008828350631) (lf 127008828350631)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 11745435815) (lf 1143997876691894296) (lf 11745435815) (lf 11745435815)) (node (lf 132506252353741) (lf 1026943867054456890) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 7969669061156398088212) (lf 1974385) (lf 1974385))) (node (node (lf 1433759) (lf 126450682527755) (lf 1433759) (lf 1433759)) (node (lf 11879653521) (lf 123156577386524) (lf 11879653521) (lf 11879653521)) (node (lf 16711885013) (lf 8634085149367948017748) (lf 16711885013) (lf 16711885013)) (node (lf 25502367852) (lf 7453250302382673575962) (lf 25502367852) (lf 25502367852))) (node (node (lf 10268893331) (lf 954875280517398604) (lf 10268893331) (lf 10268893331)) (node (lf 13624729795) (lf 123156577386554) (lf 13624729795) (lf 13624729795)) (node (lf 123709555343520) (lf 8855473106447699329120) (lf 123709555343520) (lf 123709555343520)) (lf 3260711)) (node (node (lf 6375596055) (lf 1117015861950873696) (lf 6375596055) (lf 6375596055)) (node (lf 120410282221763) (lf 112155958018092) (lf 120410282221763) (lf 120410282221763)) (node (lf 1621361843598311524) (lf 7453232278088559411208) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3375445))) (node (node (node (lf 1188959098322862084) (lf 3408255) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1400875) (lf 9371864807339775852568) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 1117024657037197370) (lf 14295916691) (lf 14295916691)) (node (lf 132507124760752) (lf 8781370836397368541204) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10805715085) (lf 123156577706080) (lf 10805715085) (lf 10805715085)) (node (lf 12819161239) (lf 136347495383068) (lf 12819161239) (lf 12819161239)) (node (lf 122610245066907) (lf 9372026969911710318676) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 972867686445547556) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233353) (lf 1008922873824018516) (lf 48930482233353) (lf 48930482233353)) (node (lf 125907840311491) (lf 1026937274548125780) (lf 125907840311491) (lf 125907840311491)) (node (lf 8634112179769926238370) (lf 9372063007504822370404) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326257)) (node (node (lf 53328528777241) (lf 1080990363735162982) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535388872717) (lf 119852807929900) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857656139946) (lf 8191327221019652587528) (lf 130857656139946) (lf 130857656139946)) (lf 3277151)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 1035911484024258584) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 1117018059967332396) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291535) (lf 6272586616372495335436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 80999653353768227677749252) (lf 1008889888743620632) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 8486484142194890063896) (lf 3288719399) (lf 3288719399)) (node (lf 48934106587207) (lf 8855446073854818779212) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 8191327227616722354196) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 5771722763) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705583) (lf 1053965465221333020) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862875) (lf 1144040757645852758) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293455) (lf 972881980096708670) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 126450683002891) (lf 50031738740763) (lf 50031738740763)) (node (lf 15503777987) (lf 1035951070872649824) (lf 15503777987) (lf 15503777987)) (node (lf 57731273482311) (lf 5682227753418909384712) (lf 57731273482311) (lf 57731273482311)) (lf 3309887))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 1026913085091496068) (lf 1144006674530418712) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 62128917192721) (lf 1144026463994478650) (lf 62128917192721) (lf 62128917192721)) (node (lf 131407411994831) (lf 8781415867995595816972) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 81605370723245044590002182) (lf 2953019403) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 9150620972045170425880) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603545) (lf 9372062994310682837068) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121032793) (lf 7305676347593705472022) (lf 8121032793) (lf 8121032793))) (node (node (lf 954846693886673028) (lf 9060401210) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819243169) (lf 116559507521580) (lf 12819243169) (lf 12819243169)) (node (lf 53332287299617) (lf 9371972930014716657754) (lf 53332287299617) (lf 53332287299617)) (lf 3490077)) (node (node (lf 1279039888305635340) (lf 1117012563415990362) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 118760544960648) (lf 1144046258022760560) (lf 118760544960648) (lf 118760544960648)) (node (lf 135805189808295) (lf 7453160220494521352200) (lf 135805189808295) (lf 135805189808295)) (lf 3260747))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 981868287690752024) (lf 15503581351) (lf 15503581351)) (node (lf 15101206673) (lf 1144037459110920250) (lf 15101206673) (lf 15101206673)) (node (lf 62129856913457) (lf 6051225691885624573972) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187857) (lf 136348502523932) (lf 1187857) (lf 1187857)) (node (lf 1080961229026295952) (lf 131952670539804) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 15101272217) (lf 8634103163766457532500) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902529086) (lf 972862188887408666) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1253401) (lf 1008918476045942860) (lf 1253401) (lf 1253401)) (node (lf 15235375299) (lf 136350717116474) (lf 15235375299) (lf 15235375299)) (node (lf 6778806339) (lf 9150639026026098540640) (lf 6778806339) (lf 6778806339)) (lf 3195179)) (node (node (lf 12819112095) (lf 1035953265466703883) (lf 12819112095) (lf 12819112095)) (node (lf 129207314768067) (lf 1053954470104891436) (lf 129207314768067) (lf 129207314768067)) (node (lf 59930564976683) (lf 7305676339897124077576) (lf 59930564976683) (lf 59930564976683)) (lf 3490133))) (node (node (node (lf 10268778629) (lf 123154362793995) (lf 10268778629) (lf 10268778629)) (node (lf 90068884478223274941366282) (lf 8412670144302153367576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 8412670172889455689804) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 7969732111551181389844) (lf 974931) (lf 974931))) (node (node (lf 11879456905) (lf 126455112318987) (lf 11879456905) (lf 11879456905)) (node (lf 104465551376534) (lf 981901273039798300) (lf 104465551376534) (lf 104465551376534)) (node (lf 122060489244826) (lf 1080983764853276758) (lf 122060489244826) (lf 122060489244826)) (node (lf 3350935) (lf 8781415882289246978086) (lf 3350935) (lf 3350935))) (node (node (lf 84122774184073) (lf 1035944471588290644) (lf 84122774184073) (lf 84122774184073)) (node (lf 13758931077) (lf 1117009267095699540) (lf 13758931077) (lf 13758931077)) (node (lf 57731139264549) (lf 9150666050922397696102) (lf 57731139264549) (lf 57731139264549)) (lf 3473717)) (node (node (lf 10625756950164750401552) (lf 1144040758250029158) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12249124496039062568972) (lf 128649974693932) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194667) (lf 5682263784414951669772) (lf 7584194667) (lf 7584194667)) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 1144042957541720170) (lf 123705863905425) (lf 123705863905425)) (node (lf 114362968260748) (lf 1080983764853276716) (lf 114362968260748) (lf 114362968260748)) (node (lf 7584194637) (lf 6493920523659648335884) (lf 7584194637) (lf 7584194637))) (node (node (lf 6198790635083801870468) (lf 83572212203544) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128654538793098) (lf 9371900836136794882072) (lf 128654538793098) (lf 128654538793098)) (node (lf 1531270608053633044) (lf 9371900864724097204300) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 811091) (lf 8781415872393642328084) (lf 811091) (lf 811091))) (node (node (lf 7674638256168252833928) (lf 131952670761072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989973884518550) (lf 1117009263874179100) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332690034775) (lf 1053965465221333078) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227913) (lf 7969786166841337839658) (lf 3227913) (lf 3227913))) (node (node (lf 88520954912905) (lf 1080980468130512980) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111747289221) (lf 126455112319062) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134568226422340206628) (lf 9372063010803357253738) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3277113))) (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 92369177755672) (lf 15235113123) (lf 15235113123)) (node (lf 14966989007) (lf 1144040757645852716) (lf 14966989007) (lf 14966989007)) (node (lf 110621361574202983892762670) (lf 6272613637970259607564) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 112159850864778) (lf 1053925885017407512) (lf 112159850864778) (lf 112159850864778)) (node (lf 7449468971) (lf 8634085116382599184408) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 8855464088253328293964) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800663) (lf 8191048005539336503318) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 125353654517804) (lf 1220629) (lf 1220629)) (node (lf 1432213954964602910) (lf 1053967664244621340) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 140202699612319) (lf 1144046255204073558) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277079) (lf 972886378143219782) (lf 3277079) (lf 3277079))) (node (node (lf 86871821664394) (lf 136348502523990) (lf 86871821664394) (lf 86871821664394)) (node (lf 13356277897) (lf 1035953269895905380) (lf 13356277897) (lf 13356277897)) (node (lf 56631493189671) (lf 5534689829625983565832) (lf 56631493189671) (lf 56631493189671)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (node (lf 1324083581831888902) (lf 981868287690637336) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 14027448525) (lf 119852807929914) (lf 14027448525) (lf 14027448525)) (node (lf 140203773452463) (lf 972854492306014220) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695889) (lf 9060401180) (lf 1695889) (lf 1695889)) (node (lf 1369121227842879504) (lf 9150666008041444212760) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53332287332377) (lf 1053958868151484500) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712122584) (lf 999881587628425238) (lf 16712122584) (lf 16712122584))) (node (node (lf 1237015) (lf 126453166161978) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 126455112319020) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 9372063002007264231514) (lf 123710025179345) (lf 123710025179345)) (lf 3293473)) (node (node (lf 2214846487) (lf 1026943869671735392) (lf 2214846487) (lf 2214846487)) (node (lf 99739700883462732043010058) (lf 119852807700524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720617126) (lf 7305604282303086018568) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490125))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 97318121808009) (lf 7822338305145354944536) (lf 97318121808009) (lf 97318121808009)) (node (lf 5839167571) (lf 1144039658134208570) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992432) (lf 693635713455046676) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731785) (lf 11275427898) (lf 2214731785) (lf 2214731785)) (node (lf 417829) (lf 123151745122332) (lf 417829) (lf 417829)) (node (lf 52232909840411) (lf 8855473099850629562452) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 765702103586127908) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1677910025) (lf 1080976068271767559) (lf 1677910025) (lf 1677910025)) (node (lf 11953868503918561476612) (lf 1035940075756372044) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15369789635) (lf 8855473108646722584676) (lf 15369789635) (lf 15369789635)) (lf 3457325)) (node (node (lf 12819095703) (lf 1080989264223535204) (lf 12819095703) (lf 12819095703)) (node (lf 8634058124478159274122) (lf 1008922871206674476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 109412288176133265261412394) (lf 7305766411889671651336) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3277145)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 1144050654123114616) (lf 1335331) (lf 1335331)) (node (lf 5436465227) (lf 1053965465221333036) (lf 5436465227) (lf 5436465227)) (node (lf 7315497005) (lf 7453151215494289850380) (lf 7315497005) (lf 7315497005))) (node (node (lf 352267) (lf 954846692946640920) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 1035911484024733720) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 1080976068271849548) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 855765300040679444) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 136350717272184) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 126450683002908) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 1035953265466703958) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244301) (lf 8191327239711350259754) (lf 3244301) (lf 3244301))) (node (node (lf 7969714099905612644488) (lf 1144030862913814612) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 56630687883331) (lf 139649252048982) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369781444) (lf 909808496844292116) (lf 15369781444) (lf 15369781444)) (lf 3473723))) (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (node (lf 3020201989) (lf 981877087944785944) (lf 3020201989) (lf 3020201989)) (node (lf 16040714443) (lf 1117024657037197356) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090799) (lf 8191093036038052151308) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385041) (lf 1080947482781679640) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 8486529178191163850776) (lf 11879702699) (lf 11879702699)) (node (lf 103366625961301253300994070) (lf 9150621000632472748108) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2040055) (lf 7231871356900223533078) (lf 2040055) (lf 2040055))) (node (node (lf 46731190542357) (lf 131950724382764) (lf 46731190542357) (lf 46731190542357)) (node (lf 2089151) (lf 1117019159478976540) (lf 2089151) (lf 2089151)) (node (lf 9371954918371161129118) (lf 8855446081551400173658) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195163) (lf 972888577166475338) (lf 3195163) (lf 3195163))) (node (node (lf 981871590588432522) (lf 139647305891926) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14564335813) (lf 1144039660952993892) (lf 14564335813) (lf 14564335813)) (node (lf 108203214782563847118798886) (lf 7969660047360073564168) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227975))) (node (node (node (lf 10000375941) (lf 3506547) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 1053925882802307096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101206733) (lf 136347495612474) (lf 15101206733) (lf 15101206733)) (node (lf 9372026984762365821102) (lf 6124994653782087483412) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1302663) (lf 123151744991243) (lf 1302663) (lf 1302663)) (node (lf 11879702697) (lf 112161460944924) (lf 11879702697) (lf 11879702697)) (node (lf 15101272277) (lf 8265123246295321624660) (lf 15101272277) (lf 15101272277)) (node (lf 1007707) (lf 7969714100451206758426) (lf 1007707) (lf 1007707))) (node (node (lf 10256777027746147745798) (lf 136348770959418) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13624713411) (lf 139649252048940) (lf 13624713411) (lf 13624713411)) (node (lf 123709958062240) (lf 9150612004428334268512) (lf 123709958062240) (lf 123709958062240)) (lf 3162407)) (node (node (lf 4228112411) (lf 1053965467436007520) (lf 4228112411) (lf 4228112411)) (node (lf 113813212455107) (lf 136347495383084) (lf 113813212455107) (lf 113813212455107)) (node (lf 66528037642343) (lf 6272613635771236352008) (lf 66528037642343) (lf 66528037642343)) (lf 3260753))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 92919873962120) (lf 8486421091800106762264) (lf 92919873962120) (lf 92919873962120)) (node (lf 5839151123) (lf 1080992560946430010) (lf 5839151123) (lf 5839151123)) (node (lf 16175186128) (lf 7453205263087864905748) (lf 16175186128) (lf 16175186128))) (node (node (lf 5436088337) (lf 11275395158) (lf 5436088337) (lf 5436088337)) (node (lf 12819259559) (lf 139646432804892) (lf 12819259559) (lf 12819259559)) (node (lf 12765696389844702937114) (lf 9150639019429028773972) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1148553160883421374) (lf 7969849213937586257956) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1677893641) (lf 116557292945492) (lf 1677893641) (lf 1677893641)) (node (lf 14295802051) (lf 1144026466813460556) (lf 14295802051) (lf 14295802051)) (node (lf 15504007331) (lf 9150639028225121796196) (lf 15504007331) (lf 15504007331)) (lf 3244337)) (node (node (lf 1318945) (lf 1053968763756265483) (lf 1318945) (lf 1318945)) (node (lf 44535388921869) (lf 1080980466318344236) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411765419) (lf 8781541966586139164680) (lf 131407411765419) (lf 131407411765419)) (lf 3440987)))) (node (node (node (node (lf 548899) (lf 3408231) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 83568655302680) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 1035953265466703916) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574823) (lf 666609717644263436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1400971) (lf 83572212547608) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786243596) (lf 1143997876692238360) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 972894631594852500) (lf 8412724216084984234060) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1859763) (lf 909808495569223700) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 112159514787884) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 1035947767908483100) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105785658228184424395685918) (lf 1053968763756265558) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211535) (lf 972874283515314224) (lf 3211535) (lf 3211535))) (node (node (lf 972865490711117960) (lf 123154631229526) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12027736550504854511622) (lf 1080983768611553370) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15369535652) (lf 90168208719908) (lf 15369535652) (lf 15369535652)) (lf 3211583))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 125905424130181) (lf 1053934681982844952) (lf 125905424130181) (lf 125905424130181)) (node (lf 8781650092566125297862) (lf 1026932871938015290) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 7674611223571009454092) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 385055) (lf 1143997877564981272) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 9371972893730832941080) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 9371999943915899535436) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 8191102048734865047574) (lf 2039929) (lf 2039929))) (node (node (lf 117108257235091) (lf 139646432804875) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325151) (lf 1144050653250650140) (lf 17114325151) (lf 17114325151)) (node (lf 53332690018385) (lf 8634103167064992415834) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375389) (lf 999917871512141912) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 1035947770391609434) (lf 18143888187405) (lf 18143888187405)) (node (lf 118761216065732) (lf 1080992564704575594) (lf 118761216065732) (lf 118761216065732)) (node (lf 135805726941383) (lf 6272568599774962565128) (lf 135805726941383) (lf 135805726941383)) (lf 3162443))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 15503532199) (lf 918817891968040984) (lf 15503532199) (lf 15503532199)) (node (lf 123709085556881) (lf 1035951066443415610) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946281) (lf 8191029990041315360788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1695903) (lf 126453166161948) (lf 1695903) (lf 1695903)) (node (lf 16174686377) (lf 125355600674844) (lf 16174686377) (lf 16174686377)) (node (lf 14564368537) (lf 8855446078252865290324) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 8781415875692177211418) (lf 2089087) (lf 2089087))) (node (node (lf 10671562903) (lf 112159246434380) (lf 10671562903) (lf 10671562903)) (node (lf 14161600707) (lf 125355600674874) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 9150621011627589025888) (lf 1859683) (lf 1859683)) (lf 3309863)) (node (node (lf 6375858207) (lf 1117015862219309152) (lf 6375858207) (lf 6375858207)) (node (lf 129206375243971) (lf 1008918473160097836) (lf 129206375243971) (lf 129206375243971)) (node (lf 1621361844068098150) (lf 8191102041038283653128) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3391829))) (node (node (node (lf 1188963496369373188) (lf 3441023) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 58827026571307) (lf 954846689658306584) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698569923) (lf 1144046255204073530) (lf 14698569923) (lf 14698569923)) (node (lf 16174940336) (lf 6272631656766815633428) (lf 16174940336) (lf 16174940336))) (node (node (lf 11879456909) (lf 125355600674823) (lf 11879456909) (lf 11879456909)) (node (lf 16577454247) (lf 139646432919580) (lf 16577454247) (lf 16577454247)) (node (lf 122610245001371) (lf 9372062998708729348180) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 8781623046772594769956) (lf 3227907) (lf 3227907))) (node (node (lf 5972959257) (lf 1008922874092453972) (lf 5972959257) (lf 5972959257)) (node (lf 125908377182403) (lf 1035944473802883156) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 8855491124144743727206) (lf 1876069) (lf 1876069)) (lf 3375413)) (node (node (lf 53328528777233) (lf 1117019159478976519) (lf 53328528777233) (lf 53328528777233)) (node (lf 12249124497688531386436) (lf 123151745466412) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130857655943338) (lf 8781650052977196253192) (lf 130857655943338) (lf 130857655943338)) (lf 3293535)))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 1080947480969052184) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 1144039658134208556) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567834702) (lf 7453178237092054122508) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 81000834017446539126980612) (lf 1026904287253135384) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 8855419023669752184856) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 9150593979034708475980) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817079) (lf 972858890352525332) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 9328836652) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705567) (lf 1080987063388209180) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025195679) (lf 1080992560946430038) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326223) (lf 8191327254005001420868) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 126453166162006) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15503843527) (lf 1053965469382164576) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616135) (lf 6272523563778688778248) (lf 61029942616135) (lf 61029942616135)) (lf 3326271))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 1026913085091496068) (lf 83566776385560) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12396644407632502292496) (lf 116554004594746) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 131407411994799) (lf 7969786150348663422988) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187979) (lf 9328492572) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 9371981900930087698456) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769431) (lf 981901273039814740) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264484952) (lf 7305703369191469744150) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 116558434312338) (lf 119856096297018) (lf 116558434312338) (lf 116558434312338)) (node (lf 1450145) (lf 11274993708) (lf 1450145) (lf 1450145)) (node (lf 1585320401457315920) (lf 9371981937213971415130) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522845)) (node (node (lf 1279038238836817932) (lf 1117012563684425818) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 118761216065672) (lf 1144050656069271672) (lf 118761216065672) (lf 118761216065672)) (node (lf 1108016365720846534) (lf 7969669054559328321544) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342667))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 1008889885857628184) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16174948497) (lf 1035953265466703930) (lf 16174948497) (lf 16174948497)) (node (lf 62129856716849) (lf 6272586620770541846548) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140957193) (lf 136348770959388) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 136350717116444) (lf 1466419) (lf 1466419)) (node (lf 136904298930329) (lf 8855464092651374805076) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544902398014) (lf 8191093047033168429088) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1677910037) (lf 1026932874555457612) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 139649252048954) (lf 1613893) (lf 1613893)) (node (lf 6778806307) (lf 9371999954911015813216) (lf 6778806307) (lf 6778806307)) (lf 3244331)) (node (node (lf 14966595743) (lf 1035953267949748324) (lf 14966595743) (lf 14966595743)) (node (lf 8043708269824413548682) (lf 1080976068271767596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 7453250292487068925960) (lf 61030076604459) (lf 61030076604459)) (lf 3539285))) (node (node (node (lf 11342520453) (lf 136348770959367) (lf 11342520453) (lf 11342520453)) (node (lf 90068884532267569981440010) (lf 8486457120597125791768) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972254741) (lf 8486457149184428113996) (lf 48933972254741) (lf 48933972254741)) (node (lf 974899) (lf 738671709728833556) (lf 974899) (lf 974899))) (node (node (lf 14026940553) (lf 126455112622182) (lf 14026940553) (lf 14026940553)) (node (lf 135252682358950) (lf 1008922871206674460) (lf 135252682358950) (lf 135252682358950)) (node (lf 122060489179290) (lf 1117012562409111638) (lf 122060489179290) (lf 122060489179290)) (node (lf 3482023) (lf 8191246172719034187814) (lf 3482023) (lf 3482023))) (node (node (lf 119307280507029) (lf 1035944469373550603) (lf 119307280507029) (lf 119307280507029)) (node (lf 15369674949) (lf 1144030864859971668) (lf 15369674949) (lf 15369674949)) (node (lf 55531981545509) (lf 9372026979807314968678) (lf 55531981545509) (lf 55531981545509)) (lf 3522869)) (node (node (lf 10805829785) (lf 1144040757645852683) (lf 10805829785) (lf 10805829785)) (node (lf 12249124497688531337228) (lf 131948912230444) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315742821) (lf 5903624713299868942348) (lf 7315742821) (lf 7315742821)) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (node (lf 15100813465) (lf 1117024658312331376) (lf 15100813465) (lf 15100813465)) (node (lf 112713499443340) (lf 1117012562409111596) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584194605) (lf 7010429357724455305228) (lf 7584194605) (lf 7584194605))) (node (node (lf 1138699) (lf 83572212318232) (lf 1138699) (lf 1138699)) (node (lf 128654337392778) (lf 981868287690981400) (lf 128654337392778) (lf 128654337392778)) (node (lf 1531272257522401300) (lf 1008918473160179788) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 811059) (lf 7969786154746709934100) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 136350717116423) (lf 1204243) (lf 1204243)) (node (lf 991257) (lf 1144030862041055260) (lf 991257) (lf 991257)) (node (lf 69825498701915) (lf 1080987063388209238) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 792726999885283370) (lf 3260681) (lf 3260681))) (node (node (lf 119307817394325) (lf 1117009264881107028) (lf 119307817394325) (lf 119307817394325)) (node (lf 125908377182341) (lf 128654135607382) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134568224772871192612) (lf 9372063014101892137072) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3309881))) (node (node (node (lf 1204363) (lf 3441003) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 918826693161484312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040730831) (lf 1080992560946429996) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090855) (lf 7453205258689818394636) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 112159649513604) (lf 1080947480969019399) (lf 112159649513604) (lf 112159649513604)) (node (lf 4228243495) (lf 8855446045267516456984) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 9150611993433217990732) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 6125039690877872898070) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946329107) (lf 126450682658827) (lf 1946329107) (lf 1946329107)) (node (lf 11732696719070832476190) (lf 1080989262411497500) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1144037465621479630) (lf 1144050653250650198) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293463) (lf 8781650087062056714310) (lf 3293463) (lf 3293463))) (node (node (lf 981871590588432522) (lf 136348770959446) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14564335815) (lf 1053967668405420132) (lf 14564335815) (lf 14564335815)) (node (lf 61029808136231) (lf 5903624711100845686792) (lf 61029808136231) (lf 61029808136231)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 1008889885857513496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085573325) (lf 123151745466426) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762366017742) (lf 999876090070286348) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302667) (lf 9328836636) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795126800) (lf 9372026936926361485336) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426865689) (lf 1080980466318360660) (lf 66526426865689) (lf 66526426865689)) (node (lf 2040024) (lf 6051252716781923729434) (lf 2040024) (lf 2040024))) (node (node (lf 47830836387863) (lf 128652189450298) (lf 47830836387863) (lf 47830836387863)) (node (lf 5570601027) (lf 128654135607340) (lf 5570601027) (lf 5570601027)) (node (lf 123710025179297) (lf 8486529217773582450784) (lf 123710025179297) (lf 123710025179297)) (lf 3326241)) (node (node (lf 4228128799) (lf 1035951068658057312) (lf 4228128799) (lf 4228128799)) (node (lf 99740291179273090748661770) (lf 123151745237036) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870067985174806694) (lf 7453178234893030866952) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178833))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (node (lf 792726454291169416) (lf 918817892639277080) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6107603027) (lf 1080990361923141690) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510795824) (lf 8781343814799604269076) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473609) (lf 112161461461068) (lf 3288473609) (lf 3288473609)) (node (lf 417813) (lf 125351036813340) (lf 417813) (lf 417813)) (node (lf 50033349713947) (lf 9150621005030519259220) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204243271902) (lf 8781415881189735350308) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 48929945346057) (lf 1080976070084001868) (lf 48929945346057) (lf 48929945346057)) (node (lf 11953940561512599404548) (lf 1053954474265886796) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789603) (lf 9150621013826612281444) (lf 15369789603) (lf 15369789603)) (lf 3522861)) (node (node (lf 14966579351) (lf 1117018060974129252) (lf 14966579351) (lf 14966579351)) (node (lf 1679437) (lf 1026937269984591916) (lf 1679437) (lf 1679437)) (node (lf 109412288167125515646877738) (lf 7305793433487435923464) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3342681)))) (node (node (node (node (lf 548875) (lf 3506533) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 92369177509912) (lf 2617548835) (lf 2617548835)) (node (lf 5436465223) (lf 1080987063388209196) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999))) (node (node (lf 614411) (lf 954846689523597323) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 1053925882802651160) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 1117004865827684428) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023635) (lf 8191246162823429537812) (lf 2023635) (lf 2023635))) (node (node (lf 3422740499) (lf 139649252122750) (lf 3422740499) (lf 3422740499)) (node (lf 32439015923739) (lf 131948912230428) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364418639) (lf 1080989262411497558) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260685) (lf 972870984980430890) (lf 3260685) (lf 3260685))) (node (node (lf 972865490711134356) (lf 119855827861590) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12027664488512300269574) (lf 1008926174573494362) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15369781412) (lf 972858891627593748) (lf 15369781412) (lf 15369781412)) (lf 3506491))) (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (node (lf 6778363941) (lf 1008898685709058072) (lf 6778363941) (lf 6778363941)) (node (lf 14966972615) (lf 1144046255204073516) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735783) (lf 738667311682322444) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 647185) (lf 1116976279532273688) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 8634103130781108699160) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 9371981929517390020684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 7305658333195195957270) (lf 17114783975) (lf 17114783975))) (node (node (lf 5704458261) (lf 136347495268359) (lf 5704458261) (lf 5704458261)) (node (lf 17114325167) (lf 1117021358502264860) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621381278) (lf 9150593986731289870426) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244315) (lf 999910174930747466) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236565) (lf 1008926172627337306) (lf 18143888236565) (lf 18143888236565)) (node (lf 14027366537) (lf 1080990365681320038) (lf 14027366537) (lf 14027366537)) (node (lf 131407143526599) (lf 5682272789415183171592) (lf 131407143526599) (lf 131407143526599)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 11342766243) (lf 1080947480969183256) (lf 11342766243) (lf 11342766243)) (node (lf 16174948557) (lf 1117012562409111610) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762097385646) (lf 6272568606372032331796) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1433735) (lf 123154631229468) (lf 1433735) (lf 1433735)) (node (lf 132503030849705) (lf 116559507521564) (lf 132503030849705) (lf 132503030849705)) (node (lf 136904298930389) (lf 8412724220483030745172) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007675) (lf 6272631660065350516762) (lf 1007675) (lf 1007675))) (node (node (lf 10256777031044749778950) (lf 139647037456442) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 14161584323) (lf 116559507521594) (lf 14161584323) (lf 14161584323)) (node (lf 123709957996704) (lf 9371972933313251541088) (lf 123709957996704) (lf 123709957996704)) (lf 3211559)) (node (node (lf 6375596059) (lf 1080987064931844192) (lf 6375596059) (lf 6375596059)) (node (lf 120410416455883) (lf 139646432919596) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642341) (lf 7969732104954111623176) (lf 66528037642341) (lf 66528037642341)) (lf 3293521))) (node (node (node (lf 9739988966106397196292) (lf 3359103) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768366002312) (lf 8855355973274968883224) (lf 96768366002312) (lf 96768366002312)) (node (lf 14698586323) (lf 1117021358502264890) (lf 14698586323) (lf 14698586323)) (node (lf 16175186096) (lf 7674566191972782178324) (lf 16175186096) (lf 16175186096))) (node (node (lf 5436219409) (lf 11275427926) (lf 5436219409) (lf 5436219409)) (node (lf 12819259543) (lf 123151745237020) (lf 12819259543) (lf 12819259543)) (node (lf 12765696388194831515674) (lf 9371999948313946046548) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162371) (lf 8191291207615796346916) (lf 3162371) (lf 3162371))) (node (node (lf 5972893717) (lf 116557561380948) (lf 5972893717) (lf 5972893717)) (node (lf 15369543875) (lf 116559507538004) (lf 15369543875) (lf 15369543875)) (node (lf 15772442819) (lf 9150666049822886068324) (lf 15772442819) (lf 15772442819)) (lf 3260721)) (node (node (lf 53328528793629) (lf 1053968765970890854) (lf 53328528793629) (lf 53328528793629)) (node (lf 42336231399437) (lf 1117009263874179116) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207851638955) (lf 7674755336560062316552) (lf 129207851638955) (lf 129207851638955)) (lf 3473755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1008889885857382424) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 1053967664244621356) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574799) (lf 8781316788803793485836) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1663115) (lf 981868290979348504) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 8265123213309972791320) (lf 1433647) (lf 1433647)) (node (lf 117112082825364) (lf 8486511192379956658252) (lf 117112082825364) (lf 117112082825364)) (node (lf 1728691) (lf 7969930269934786052116) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 116557561364524) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 1026943867054456860) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658223678075989245982) (lf 1080990361923141718) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244303) (lf 999895881279586352) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 125353654517846) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 1117012565630582874) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455)) (lf 3244351))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 92370051022980) (lf 1080956279747117080) (lf 92370051022980) (lf 92370051022980)) (node (lf 1712209) (lf 1080976068271767610) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 7969759128750899150860) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 647199) (lf 11275427868) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 8634112137980363456536) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 9150666036628746534988) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147497) (lf 747680008495218710) (lf 8121147497) (lf 8121147497))) (node (node (lf 117108257235077) (lf 112159514787898) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564849) (lf 11274764332) (lf 1564849) (lf 1564849)) (node (lf 53332690018337) (lf 8855464095949909688410) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391773) (lf 1071978764487688286) (lf 3391773) (lf 3391773))) (node (node (lf 10477894764999764770828) (lf 1053962168901124186) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 972891882010476680) (lf 1117021361723605098) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 135805726941351) (lf 7231799291609604079624) (lf 135805726941351) (lf 135805726941351)) (lf 3195211))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 11745419427) (lf 954846689523875864) (lf 11745419427) (lf 11745419427)) (node (lf 132505178579089) (lf 1080987063388209210) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946257) (lf 675621314945531924) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1695919) (lf 128652189450268) (lf 1695919) (lf 1695919)) (node (lf 132503030800529) (lf 126455112319004) (lf 132503030800529) (lf 132503030800529)) (node (lf 136903762026649) (lf 9150593983432754987092) (lf 136903762026649) (lf 136903762026649)) (node (lf 69826438225983) (lf 8191291202118238208026) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671546515) (lf 112159514869836) (lf 10671546515) (lf 10671546515)) (node (lf 15235342531) (lf 128654135607354) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 9371981940512506298464) (lf 6913040483) (lf 6913040483)) (lf 3326247)) (node (node (lf 10805829787) (lf 1144037459715145824) (lf 10805829787) (lf 10805829787)) (node (lf 129207314784459) (lf 1026932871938015276) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621361844068098148) (lf 6494019600652427411464) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3424597))) (node (node (node (lf 1188963496839159814) (lf 3473791) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 58827831877675) (lf 8043735262827291246616) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569875) (lf 1144050653250650170) (lf 14698569875) (lf 14698569875)) (node (lf 1007735) (lf 6493992585651732906004) (lf 1007735) (lf 1007735))) (node (node (lf 14026940557) (lf 125355600674827) (lf 14026940557) (lf 14026940557)) (node (lf 16577454231) (lf 1117004865827602460) (lf 16577454231) (lf 16577454231)) (node (lf 120410684874907) (lf 1026940568519524438) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 999889284209819684) (lf 3252619) (lf 3252619))) (node (node (lf 5972893705) (lf 1026937272601968724) (lf 5972893705) (lf 5972893705)) (node (lf 14295867589) (lf 1053958872312397908) (lf 14295867589) (lf 14295867589)) (node (lf 59930430972003) (lf 9150639029324633423974) (lf 59930430972003) (lf 59930430972003)) (lf 3391797)) (node (node (lf 10625473221738958618640) (lf 1117019159478976523) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12248998395249496195084) (lf 125351037157420) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 129207784521898) (lf 1071931485487693832) (lf 129207784521898) (lf 129207784521898)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 1116976278524887064) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 1053968763756265516) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 7969687071156861091852) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112709673787525) (lf 1035911486239457304) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485359) (lf 9371927857734559154200) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 9371954907919625748556) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 8781623037976501747732) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 119856096297004) (lf 12013756563) (lf 12013756563)) (node (lf 1432179320012783646) (lf 1117015860944044060) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 140202833862863) (lf 1117021358502264918) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162391) (lf 999906876395864132) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 128652189450326) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1035941177349128326) (lf 1080987067146436704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029942616103) (lf 7305541231908302716936) (lf 61029942616103) (lf 61029942616103)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (node (lf 125355399856260) (lf 918817891967926296) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396716465226540220432) (lf 1008922871206674490) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140203773485263) (lf 792710507210866700) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187975) (lf 9328607260) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 8855491081263790243864) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348761) (lf 1008922871206690900) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712122584) (lf 8191246163922941165590) (lf 16712122584) (lf 16712122584))) (node (node (lf 954846693886673028) (lf 123154362794042) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12752126112) (lf 119858042454060) (lf 12752126112) (lf 12752126112)) (node (lf 1585320401457315872) (lf 9150639022727563657306) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178785)) (node (node (lf 1279039888305586188) (lf 1144034160575987719) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 118761216049288) (lf 112155286781996) (lf 118761216049288) (lf 118761216049288)) (node (lf 1108016365720846502) (lf 8191029983444245594120) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375437))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 1026904284635545624) (lf 97318121824421) (lf 97318121824421)) (node (lf 132506252353681) (lf 1053967664244621370) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695761) (lf 7453178241490100633620) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214731789) (lf 139647037456412) (lf 2214731789) (lf 2214731789)) (node (lf 483379) (lf 3892674588) (lf 483379) (lf 483379)) (node (lf 16711884953) (lf 9150611997831264501844) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544365527102) (lf 8781415878990712094752) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143619768329) (lf 1035940071326973963) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042021443) (lf 112161461026892) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181492323) (lf 9150666047623862812768) (lf 7181492323) (lf 7181492323)) (lf 3260715)) (node (node (lf 10671579287) (lf 1053967666459263076) (lf 10671579287) (lf 10671579287)) (node (lf 8634004080183119200394) (lf 1117004865827602476) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 58830516477995) (lf 8191120055436793167880) (lf 58830516477995) (lf 58830516477995)) (lf 3359063))) (node (node (node (lf 10268844169) (lf 83572212072472) (lf 10268844169) (lf 10268844169)) (node (lf 129204361715875) (lf 8634031073187070640152) (lf 129204361715875) (lf 129204361715875)) (node (lf 1531272257522516036) (lf 8634031101774372962380) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1007715) (lf 7969741118750436147220) (lf 1007715) (lf 1007715))) (node (node (lf 11879587985) (lf 128654135877738) (lf 11879587985) (lf 11879587985)) (node (lf 135252682358934) (lf 1026937269984591900) (lf 135252682358934) (lf 135252682358934)) (node (lf 120410617757850) (lf 1144034160575987798) (lf 120410617757850) (lf 120410617757850)) (node (lf 3514795) (lf 8191327237512327004198) (lf 3514795) (lf 3514795))) (node (node (lf 88520954929289) (lf 1035944471856726100) (lf 88520954929289) (lf 88520954929289)) (node (lf 14295801989) (lf 119858042454102) (lf 14295801989) (lf 14295801989)) (node (lf 59930430971973) (lf 9372063008604333998182) (lf 59930430971973) (lf 59930430971973)) (lf 3178809)) (node (node (lf 123705863954585) (lf 1144040758518464614) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912724082885) (lf 136347495612460) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742797) (lf 6051198665889813790732) (lf 7315742797) (lf 7315742797)) (lf 3440993))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 548869) (lf 548869)) (node (lf 15100813457) (lf 1144046255808168048) (lf 15100813457) (lf 15100813457)) (node (lf 114362968211596) (lf 1026943867054456876) (lf 114362968211596) (lf 114362968211596)) (node (lf 7315693645) (lf 7231790286609372577804) (lf 7315693645) (lf 7315693645))) (node (node (lf 106507) (lf 918817896196046872) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 1008889885857857560) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 1026932871938097228) (lf 119311307530437) (lf 119311307530437)) (node (lf 679987) (lf 792714905257377812) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 136350717239416) (lf 1543675923) (lf 1543675923)) (node (lf 20938948632) (lf 119852807929884) (lf 20938948632) (lf 20938948632)) (node (lf 69825498701911) (lf 1117015860944044118) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293449) (lf 8781442906086034505770) (lf 3293449) (lf 3293449))) (node (node (lf 119307817394313) (lf 1117009265149542484) (lf 119307817394313) (lf 119307817394313)) (node (lf 8412670172895966150788) (lf 131952670539862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134568226422339960868) (lf 666609718919331852) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3359035))) (node (node (node (lf 1335435) (lf 3457387) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 954855490180513816) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 1117021358502264876) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735787) (lf 7969714092754625363980) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 139275) (lf 1080947482513244184) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 9150593950447406153752) (lf 7449468967) (lf 7449468967)) (node (lf 65426780905495) (lf 9371972922318135263308) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114800375) (lf 7305631311597431685142) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704425491) (lf 126453166161964) (lf 5704425491) (lf 5704425491)) (node (lf 1564847) (lf 1117018059967332380) (lf 1564847) (lf 1564847)) (node (lf 1008928926708908190) (lf 8412724223781565628506) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326231) (lf 8191291228506517274698) (lf 3326231) (lf 3326231))) (node (node (lf 119857371897994) (lf 139647037456470) (lf 119857371897994) (lf 119857371897994)) (node (lf 14027382921) (lf 1080989266169692260) (lf 14027382921) (lf 14027382921)) (node (lf 65427854647335) (lf 6272559592575707807752) (lf 65427854647335) (lf 65427854647335)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 3424627) (lf 11074084997) (lf 11074084997)) (node (lf 1324114368157466630) (lf 1026904284635430936) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 15101206735) (lf 125351037157434) (lf 15101206735) (lf 15101206735)) (node (lf 9372026984762366017710) (lf 8781650055176219508748) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1433739) (lf 119856096296988) (lf 1433739) (lf 1433739)) (node (lf 1369155862660497424) (lf 9372062965723380514840) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526963769369) (lf 1117009263874195540) (lf 66526963769369) (lf 66526963769369)) (node (lf 1040507) (lf 6272613645666841002010) (lf 1040507) (lf 1040507))) (node (node (lf 10256524826167014998022) (lf 131950724382778) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033746499) (lf 131952670539820) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 8634103170363527299168) (lf 123710025113761) (lf 123710025113761)) (lf 3195173)) (node (node (lf 6375612447) (lf 1035951066443415563) (lf 6375612447) (lf 6375612447)) (node (lf 99740291233317385855918090) (lf 125351036928044) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129454243941) (lf 8191047997842755108872) (lf 62129454243941) (lf 62129454243941)) (lf 3211601))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (node (lf 96768366002340) (lf 8265060162915189489688) (lf 96768366002340) (lf 96768366002340)) (node (lf 5704933395) (lf 1117019159478976570) (lf 5704933395) (lf 5704933395)) (node (lf 13577312604388730732592) (lf 6051252713483388846100) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435957257) (lf 116559507939412) (lf 5435957257) (lf 5435957257)) (node (lf 303125) (lf 131948911886364) (lf 303125) (lf 303125)) (node (lf 12765696389844703002698) (lf 9371981933915436531796) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140204243271870) (lf 7969786163542802956324) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5972893719) (lf 1117004866834595916) (lf 5972893719) (lf 5972893719)) (node (lf 11953940565910645915652) (lf 1080976072030158924) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772475619) (lf 9371981942711529554020) (lf 15772475619) (lf 15772475619)) (lf 3178801)) (node (node (lf 14966841503) (lf 1117018061242564708) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921925) (lf 1035944469373550636) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 7453376393276635529224) (lf 131407411962059) (lf 131407411962059)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 83565836730392) (lf 2885984291) (lf 2885984291)) (node (lf 6376005711) (lf 1117015860944044076) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929895) (lf 7969660049559096819724) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1155211) (lf 954846693215076376) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786292772) (lf 1080947480969527320) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 118761551708356) (lf 1144026463994560588) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023603) (lf 891794097059708948) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 139649252155518) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 136347495612444) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418591) (lf 1117018059967332438) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293453) (lf 999892582744703018) (lf 3293453) (lf 3293453))) (node (node (lf 972861642219094152) (lf 119856096297046) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12027736546106338197510) (lf 1026940573083009114) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 125909249589412) (lf 81372115697684) (lf 125909249589412) (lf 125909249589412)) (lf 3522875))) (node (node (node (lf 1597603) (lf 3244399) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 1026913084218572824) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040714439) (lf 1144050653250650156) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058063) (lf 747674510937079820) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 385035) (lf 1116976279800709144) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 8855464059666025971736) (lf 12819243183) (lf 12819243183)) (node (lf 103367511405016791359471638) (lf 8855491109851092566092) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089207) (lf 7674593214670058078230) (lf 2089207) (lf 2089207))) (node (node (lf 5704491029) (lf 136348770959404) (lf 5704491029) (lf 5704491029)) (node (lf 17114325151) (lf 1117024657037197340) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915530023070) (lf 9371954915616207143002) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277083) (lf 8191327260602071187536) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 1026940571136852058) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564237449) (lf 1117019162700349542) (lf 14564237449) (lf 14564237449)) (node (lf 131407143526567) (lf 5903633718300100444168) (lf 131407143526567) (lf 131407143526567)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 127004935774371) (lf 1116976278525018136) (lf 127004935774371) (lf 127004935774371)) (node (lf 14027432081) (lf 1144034160575987770) (lf 14027432081) (lf 14027432081)) (node (lf 9372022478413690945710) (lf 7305586274501646270484) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1695879) (lf 125353654517788) (lf 1695879) (lf 1695879)) (node (lf 16174686383) (lf 11274993692) (lf 16174686383) (lf 16174686383)) (node (lf 123709622493337) (lf 8486511196778003169364) (lf 123709622493337) (lf 123709622493337)) (node (lf 1007725) (lf 7969732114849716273178) (lf 1007725) (lf 1007725))) (node (node (lf 10256777031044682629126) (lf 139647305891898) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235326147) (lf 11274993722) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976446263456) (lf 8634112177562782056544) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227943)) (node (node (lf 4228112407) (lf 1080987065200279648) (lf 4228112407) (lf 4228112407)) (node (lf 129206509478091) (lf 954875276826345516) (lf 129206509478091) (lf 129206509478091)) (node (lf 1621357445551800420) (lf 6272640657369000624136) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3342673))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768365985928) (lf 9150503878454858579992) (lf 96768365985928) (lf 96768365985928)) (node (lf 14295916739) (lf 1144042956669141050) (lf 14295916739) (lf 14295916739)) (node (lf 132507124760752) (lf 7969714097152671875092) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 9731940489) (lf 119858042855514) (lf 9731940489) (lf 9731940489)) (node (lf 12013854871) (lf 125351036928028) (lf 12013854871) (lf 12013854871)) (node (lf 122610245066955) (lf 9150666041026793046100) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 8191327236412815376420) (lf 3187075) (lf 3187075))) (node (node (lf 2214797321) (lf 981901276328181844) (lf 2214797321) (lf 2214797321)) (node (lf 117111747289283) (lf 1008922876038611028) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442787) (lf 9372026978707803340900) (lf 15772442787) (lf 15772442787)) (lf 3309873)) (node (node (lf 53328528793625) (lf 1080990361923141643) (lf 53328528793625) (lf 53328528793625)) (node (lf 59928820162629) (lf 1144030862041055276) (lf 59928820162629) (lf 59928820162629)) (node (lf 130857656139978) (lf 8191264170624869285896) (lf 130857656139978) (lf 130857656139978)) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 1026904284635299864) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 1080989262411497516) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324327) (lf 6051225687487578062860) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 42334217805837) (lf 1008889888475185176) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 8412697165899917639704) (lf 3288719403) (lf 3288719403)) (node (lf 118761551593620) (lf 8634085144969901506636) (lf 118761551593620) (lf 118761551593620)) (node (lf 135255098540210) (lf 936830093333495828) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10403111059) (lf 5771722759) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 1035951066443415580) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 1117019159478976598) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260687) (lf 8191327250706466537534) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 126452897726550) (lf 50031738724379) (lf 50031738724379)) (node (lf 13893165251) (lf 1026943871617892448) (lf 13893165251) (lf 13893165251)) (node (lf 61029942616163) (lf 5534653800828964536328) (lf 61029942616163) (lf 61029942616163)) (lf 3277119))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 125355601207458) (lf 1116985076766146584) (lf 125355601207458) (lf 125355601207458)) (node (lf 62128917192781) (lf 1117004865827602490) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485287) (lf 765688909446594572) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 647215) (lf 2953019399) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 8855473066865280729112) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882133) (lf 9372026965513663807564) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147481) (lf 8781397859094644441110) (lf 8121147481) (lf 8121147481))) (node (node (lf 83572884127876) (lf 116557561364538) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564833) (lf 112161460944940) (lf 1564833) (lf 1564833)) (node (lf 53332689952801) (lf 9150612001129799385178) (lf 53332689952801) (lf 53332689952801)) (lf 3440925)) (node (node (lf 1279039888305635348) (lf 1080983766665396314) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 114362498449544) (lf 1117024660258488432) (lf 114362498449544) (lf 114362498449544)) (node (lf 131407143297191) (lf 7305586267904576503816) (lf 131407143297191) (lf 131407143297191)) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 83568655548440) (lf 15503515811) (lf 15503515811)) (node (lf 16175079633) (lf 1117015860944044090) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913489) (lf 5903651739295679725588) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7600842271574581133446) (lf 131950724382748) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16174686353) (lf 128654135607324) (lf 16174686353) (lf 16174686353)) (node (lf 16711950553) (lf 9371954912317672259668) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902529118) (lf 8191327230915257237530) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 711652314142883974) (lf 981896878281670732) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14161633475) (lf 131952670539834) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 8855491120846208843872) (lf 7181475939) (lf 7181475939)) (lf 3162411)) (node (node (lf 10805829783) (lf 1144037459983581280) (lf 10805829783) (lf 10805829783)) (node (lf 129207314800843) (lf 1035940071326973996) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 7010528434717234380808) (lf 1925227) (lf 1925227)) (lf 3473749))) (node (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (node (lf 90067113590792198824411146) (lf 8265096191712208519192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981901281160872082) (lf 954875276960628812) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 974947) (lf 7010501419716539875348) (lf 974947) (lf 974947))) (node (node (lf 10805715081) (lf 125355600994404) (lf 10805715081) (lf 10805715081)) (node (lf 16577257623) (lf 116554004594716) (lf 16577257623) (lf 16577257623)) (node (lf 122060489244874) (lf 1035947767908483158) (lf 122060489244874) (lf 122060489244874)) (node (lf 3318163) (lf 1071946878650482724) (lf 3318163) (lf 3318163))) (node (node (lf 88520954929301) (lf 1035944469373550599) (lf 88520954929301) (lf 88520954929301)) (node (lf 15369609413) (lf 1080980470076670036) (lf 15369609413) (lf 15369609413)) (node (lf 57731139264581) (lf 9371999958209550696550) (lf 57731139264581) (lf 57731139264581)) (lf 3424565)) (node (node (lf 10625756950164884619280) (lf 1117019160754192486) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12249124497688531386380) (lf 126450683002924) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1071985919098699946) (lf 5534689831825006821388) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 1143997876691763224) (lf 15235080355) (lf 15235080355)) (node (lf 14027448523) (lf 1080990361923141676) (lf 14027448523) (lf 14027448523)) (node (lf 110621361578709332567638062) (lf 8191048000041778364428) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 79174300680324) (lf 1035911484024225803) (lf 79174300680324) (lf 79174300680324)) (node (lf 3154468903) (lf 8412724187497681911832) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 8486529206778466173004) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 999880488116797460) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 123154362794028) (lf 14161240211) (lf 14161240211)) (node (lf 1432213954964701214) (lf 1144037459110920220) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 140202833862815) (lf 1144042956669141078) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211543) (lf 8781650085962545086532) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897410068490) (lf 131950455947350) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14027382981) (lf 1117015864165466208) (lf 14027382981) (lf 14027382981)) (node (lf 65427989127239) (lf 7453115184498247565320) (lf 65427989127239) (lf 65427989127239)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 125355601207428) (lf 954846689523761176) (lf 125355601207428) (lf 125355601207428)) (node (lf 12396716473473078771728) (lf 1117009263874179130) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203773485231) (lf 8191291194421656813580) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302673) (lf 112159514787868) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 9150638986443679940632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882073) (lf 1026937269984608340) (lf 66526426882073) (lf 66526426882073)) (node (lf 2040054) (lf 8191327228716233981974) (lf 2040054) (lf 2040054))) (node (node (lf 116558232961156) (lf 123154631229498) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 123156577386540) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 9371999951612480929882) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244321)) (node (node (lf 1302559) (lf 1144034161180262490) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 116553870164012) (lf 1663051) (lf 1663051)) (node (lf 1071983720075411622) (lf 6125012661583527231496) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391821))) (node (node (node (lf 319495) (lf 3375485) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 1080947480969297944) (lf 92919941079177) (lf 92919941079177)) (node (lf 8855446076609906966672) (lf 1080989262411497530) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129454063665) (lf 7674539170375017906196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 139647305891868) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 116553870049308) (lf 1466531) (lf 1466531)) (node (lf 1117015867454554264) (lf 9371972926716181774420) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 140204310388959) (lf 7453250307880231714852) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214797335) (lf 1035940073810214988) (lf 2214797335) (lf 2214797335)) (node (lf 55531042086981) (lf 1008918477992099916) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 9372063005305799114848) (lf 15504023779) (lf 15504023779)) (lf 3309867)) (node (node (lf 12819095707) (lf 1080989262411497479) (lf 12819095707) (lf 12819095707)) (node (lf 8634058124478226456714) (lf 1144026463994478636) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 109412288176133265261609034) (lf 8781415865796572561416) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424599))) (node (node (node (lf 11342585993) (lf 92369178386456) (lf 11342585993) (lf 11342585993)) (node (lf 95668988559498) (lf 8855392002071987912728) (lf 95668988559498) (lf 95668988559498)) (node (lf 1531272257522515988) (lf 8855392030659290234956) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1007699) (lf 7969759133148945661972) (lf 1007699) (lf 1007699))) (node (node (lf 14027071633) (lf 131952670539783) (lf 14027071633) (lf 14027071633)) (node (lf 135251876954262) (lf 1035944469373550620) (lf 135251876954262) (lf 135251876954262)) (node (lf 999919527894007962) (lf 1026943867054456918) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178761) (lf 972868785957175334) (lf 3178761) (lf 3178761))) (node (node (lf 119307817394327) (lf 1053958870366240852) (lf 119307817394327) (lf 119307817394327)) (node (lf 15369543813) (lf 123156577386582) (lf 15369543813) (lf 15369543813)) (node (lf 57731139018789) (lf 9150666053121420951658) (lf 57731139018789) (lf 57731139018789)) (lf 3211577)) (node (node (lf 15100813471) (lf 1080992562758418538) (lf 15100813471) (lf 15100813471)) (node (lf 114362968260804) (lf 139646433148972) (lf 114362968260804) (lf 114362968260804)) (node (lf 7315742765) (lf 6124985642184786214924) (lf 7315742765) (lf 7315742765)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p37466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x425608090938846035a848c4570aa1423e32d843ca11b022c80b4433873610ca845c7a70dfd1bde02d808d0dee3fe283bc05b20ed40ae81581f6a1130d1c833508780b605bc036800504853fa67f480b8a10b0a7c7e250838f521ed642e87b49fd7024c15580d687bf02541ef471180b602e4388885b0dfe01c40028fc68f571b5428a471581723fac0a4406f81721c4438a885b109a1bfc3d5806f000e0e321f1c09507c5406e03382ad01ad01d603a901b03ed41ee0e5808920f54206298843aa0ff14c421f507d884614ba83dc10b202d41e622780d6813700d404d5077858e3e147e24ff98816016c7fc507580b60e3a839c0b90e22216c3e2843ca0e30e940c8506f80b6001c037471b8e3602e2836c53103ed41ae36a8324a0d3016c0ae8148a0cf176c1e450658a6e3d6a37ac05b0de9418e38880b88e071c0c426876b058d418602d8074a0bf02e4388885b0dfe01c27e3cfc7048941760b18fd2a0b73e14163484590c62114344505980b600e4036505786160c7282ad0190ed5414e7df8074a0a3057407182991fa5413e02d806ea09b016c01d806ea09714dc21f5049837e411a7e9c05b1fea1fd43a98243001e00147e94ff580b61c1c3928ff49fd33fa412450478daa0c8a822c0b906461c5c3cbc8330f2d1d7e3fa875ea0870ac4327504180ca07940ab47a5909a1e923d8c79d0f6140fe3cc903d8fea1cc281dc21504691c4e38980b89eb702e421f8f5b0e2140e6158866aa06f406c0fa503580a240ce10982348e17406438550318216051a13bc30b04ed40be234850309d140b604582768f13218c3c4502b9fda1cfa387c75f0fea1c3a802c08f01e64012814c6d110a2218c4304ff3817e032c7f946fd8dfa1f62813c8710fd3218c3f4485390aa214a38cc719017140963f0880110ed1f4e43187d2a047094417d502184a60bea36dc6a30a0e1b6a436c86f10da3eaa041c0f702fa020a80fc42501ad1d2e077874a9f7b02fc0628fbc9faf02e47eb87588eaf216c3ab424b84221694125501d909a1d3a80dc73f20332134381501380be404a80bc05d01723fac0a7478790de1e1a80ac7590ed20b12809c03700d940467e082c4a01f1d9c1634f518d121b447a88842a01b402436d500b9f5640263688f5110d9401e79d8804a00b013404f4ffb90ba1d627f4cfe90e9d3f9602f8ffa8e97023c021809e8df3184460f46f78f6202e437c871a8ddf1d2c3a986ef0dee1bfc3d78fe4a0071c5405c46f581721c4438a86ef0dea1bfc3d58fe59fca01c2800c0b9071e1c547ffc84d0f553ff63a987f50f5d3fee10882449ff30d1c1c74ff7868e12941ca472180ba03940b180b90e221c5437786f50dfe1c847fac06d0006051a3b4c85d0ed13fce02280829fe3025420f80d69fdf3fac05c4fe79fce02e27f6c84d0e413fae3908fe9909a1c527f3c7171efa051a3b7c6f70edd3f96003838e9fc7023c7de471d90b61c727f0c05d0072038c0ae8fdf80da3efe05c8fbf0dfd1cbe419872e9f9f3f3c3a54fdd8392051a7edc85b0e953f6603180828e57217439547a790b61e9a7ebc85d0e253f560fa80b91f7e1cf20d3c091034d1c8e39188330ea13f4e0a3806d1fa31c747e7c85b0dfd3f360748fc2847f024c11f4f6f812a3dba7e5c6f70ea53f26438882390c6208a7e3c75301721bdc38c423f856a0a0a11bc237003a08fa0d5c09103553f1610882428357045c0d54fc385863f0605c87671f7f216c3884fbd8096027a7ddc0670572084c12d483f8cc61bee37d883e9f731a6c36c8f3d9e7a1aea7dbc01f005e08d27dac09103553ece216852e9f6318b43734faf86ea123a10ec21d043e1a5a35ec4d10d791bf637e88589f5b07c429e41b7832e06da7d5c69b1ee51dd643187749f53116c06b4fa18da214fc7d088609f4f1aac3604fa59ee200c27d1c53b0fa63e8643187fa9ee71b1c36d47778da23dcc3bb4847908e1a227cfc7370fab21543ea4f9d8d521afa3f3c86f0fcd3e6e2548f998fa21f7643787dc8ae315c434b4f9790aa1dda7cac2d7059e035a2b8c02b005a15c23d0c2b504fd1bb6159828086c70d8c00a87a110b61bb27c9c3d507fd20e636386d70cc221b443788389f2314ec7c7c85310aa1ff27c6c21504fd3e2e03180f904c6020a7aac3511ea93e2604a842706a20f8a7c3c177021e04da655cf871f12171c2e68caa9f1332d42e48ca89f0f329465185cb193d3e163a5885b0ecd3e0e21681e50a4d1e4642d87909f03030c06982089eff1eb47bec8330e453dee06480cf00613de63008f778b0e3dd636888091ee721544324f71842e086434b4f6f88520f8a7b6c66b0ce60ac47b5c43101ad3da608a84769d1b108c7b34e539d32394c24f8e8c9ecf076c2934f658d521b0a7b1c5050a7d3d8607b81d702fa08227afc4d70d893d763d38f5b90b61f127acc2b10c993d5604a842707b514a604a834b1ea9149629480d30a493d5e0ed8547084614aa7aac3fd083e0f6a7a9c6cb078217f427386d10fce3d46437885e9e9f0adc1414f4d843609fa7a5c6cb0bfa0f042f1480790c6201a7a4c28f1e8f1b443b1884110cd3d1634a868d04a60bfa7a1c6950d1a07740ef82fc9e831b2c1e084ec9e7f111c22c80d69e7b213c79dc86f10d9069608f81a49e733ce466984b71a093ce625d84c119893cde23784710061) (ReplayFast.packedGroup 6 0x453e046808b229b155c2f2514b88ca13b28a4c05f0f5e3ffc7e59003001609128a3c08d082e20028a2c08f01e2035a8a1c01b0469210e2d588171085450602780a0864b0c2c192513f87be0f8c1a58406a27b0d1c89dc38f2273422c038513783aa069289ac1db01fe424a42dc05d094a216c7bf814ea26700ec898c0e500e144be2b385eea25b00ec1c7912ba116413a021c043014144a61588669084a1922278c1dd022e068a0d2c4f10349449e2b3864aa24b195c2cd861ca24713642a75121838a01b288fc1cf028d4476088911b83aa068a88cc6b90ba5445e0d181a7023e13da80ac287041e405288ac49d029d404e2b79012a22716b42d9869686a70d541a98696a223075c0ab4fd781160a841858fd6a21f3f3c1225031a0621c8c121510d8c661b927f1c0f31fc5442e03281e301ad442638487cf087d441e31e86e49bdb19a46f6510580363f62881c5610b15440631385f2a143019485050ff8616072c0cd50fd808e08d287dc2af03ce42527b5c1e71ed51d2610782790e9208ba87cc64d0c9643de2b385f4a1eb0d041c650f38c52035a878c6ff20c140de0f18065206d43be0f18156a1db151c10450dba1b60c3a875c24500260e3a868c43121a143a600d8156a1cf0bd41768696a1cb10b41ce50e38532167432c861c9ed70af47b550e18ac217d286fc5670b81434637190d0a1bb0b7418750db8f0e217a86cc0d920c1435e400871b0dfe1ec40388007071943561f2836486cf09143a687550f461ec440f8367072212dc2e850d3894a053a868c2bd0c99433e3b782c6a19b0d241ce50cb8b2a0e72864cf710479431e7e5870720c143162d0904b1fc9430e32d82c6a183168485fc341071d42f6210839ca177115c33950b9857a42de21780d6a16b11343395015852e405413c50b38c0220aa858d01d0f9142be7ba8584a15b1f8434450a9881a200284bc16b209d42261828882a10f0b0c805876a869f0d3c1a68696a0f7413c3adcfd11fb91d263a4875a830703dc0c180451fb141de43287ff0a7541d63e18864a0d31b4c2965067821e055a831c15d1fb90c0607a809e85f30be43478300a0a30924825cffd071d403635c8306a0174064038407580b601d27e3c05f1f8d3fa602f8fe89fef1b1c8064fe181c6421a37bc4130ded3ee614c90768ddf0184377486f83863f82435c05f215109de045827690d3103c825486785360b1a431c08d20cd218604690888f5710743d5485d854a41ea125c0610495216e20a8ff690ab1b1c805484d80d2425a423c1c320d121060e19050906f103483a409b810e026a41ac6c71f7101c602d807080e7016c03945e38d92178a2f2c6c90bc9178636485e08bbf1b242ef44eb8d9613aa273c6cb09cd066e044819a8487017c1214279811609e20cec0890339067e044819e872301841c8438f80c20e3a04cc08701310f1604683c4871b01841c6439580c20e521c9c0610725091e02f8246848b017c122424980be09220a7c05d029d052602e8148829701740a5414d80ba05320a3c05d028d0f0e04683c2878f02341e3427b811609ea1e4c08d07911b5e36386d6861f1b3418744ed8d9613b2274c6cb09d10c56366831486271b3418943118d9a0c4236cc6c70db11b7636386dc90672154423481590aa20523efc8550fbd202642a88089057218c43047bf90c61efa39ac8630e69005642680149037213440d4781909a1e023a4c84d0e91200642d90628f67216c415479f90b61eca3c7c79f0f1d1dee3cf877a8ecb1e7c3b2473b8f3e1cea3ffc8010ffd1fbe40087ee8fc320043f047d990021f623e1c8010f851ce64008738904f210441348179082205a3e0c8410f81202e420880a8de721bc379482190de2082408c86f10211e763ce8836903f1e7440f47f78f3a1fda3f2c79d0fc91f3e3ce87ce8feb1fd441a481d8fea20723c2c7f50f091fc641987f08fc720cc3f1478390661e0a3a0c8330e811bc642e86f08f4721743d1474790ba1d1a368c86b0da1219643486d090c32184368485f90be1b42425c8670da1212643286d08d13212c344484390921a22379c8430d11005637980148de31bc400a406d81c6016c03650ab8616072c150831ca10b017c8424fdd821601747ee505781de010c7ec502f8d9640ba36dc6c70db5020e03180828ddb024c37647a181261e827c6c0931f190f6e04a83da814b023c05243dd812a0f721f0c09507c1096e033825a84ff024c13f428181260a02141c09305053d360498f4c850b024c14240a1811e0282051c08f0145055e0328156834b02440d241a38122068a0d4c091035140de15e901e80db40dc03640758a7201d2809c56d00611d8e42087629cd70394809409f811e027a712ce25035e06b47054e259c4a06c47354769853603a416147598ed21d623c9c08903960c2c15282110f2540c60e5805f20613a362a38e8c8f2709ec3ac885d0f250e76034839ca07b076c29747998fea1e627e2c0e520b91d3e152805f0396415c3a78fc48ea740f43a950a9854a072c1858fc5064a1d3e3a7884d0f29429e2838bf08f771e743dd4f8b808e3e2a852c44d07fd1ca642d8728a14700b41c350a183ae035a84fc02f070d4276218901a9faf3f5c13d4f4f81263d3a84dc17303ed1c5e0768fc281731c5c05c47938f26415a84cc4d90aa1425e080842101ad)) (q (ReplayFast.packedGroup 6 0x27742fc89e2813700d4827870b01351bf637e847ea3bb455423e51db8d7621448ecc807105619f42c14e278362389a8ebc2b30436096a8ead04d23a73f440a351d1855a084c12e825aa39f19dc34184a8a1b717fc13a90da844308841118696a39b14b405f845ea107104c1a3839521060f228e5c5450a594726080845ea38f105c1a385a5072947162d28392a387042c38a51c1811a105440051bf854a074c801416582ca05328dec5330a2546ee35086d8a373076406b51b781fa46d60ed80d6a3670aac7c651b181ee011c7ec51af8c022342436c86d109d46b61f583e71c0d46ae33191a98df6215a895d12b0719469e70781651bed409e81384e8a34b03fc0788e0ca273103489c8392a02b176c80a470f85121c3a816c05102791c3e04c870f2059468e3ff8864a33b176c30f519b81260ad406b5191820e042c6fc471580ba1c528b2c0550061455e2b48fef8d621a5a3acc29705861d648164279852e083c143827893f7106c2cd838e93eb070c7f7814c93df0ab413082d8938f1fbc43b87ed104e18442ef86770dad26c626c854a93333cec36b497b89ba1b124aec1eb0a7923462aa8582913f118c25a847e900716ac4088804899b118c266478d8ffe21da266c4b50db611fc3ea887286271aac35f41418222068a09dc141003604ea0dcc6110db1029e3c691570e72021c4688089037207ac0538313138e42442a889ef0896180c4ae43138e72022404388d10376048c3f7831313f602344cc917f12f645f44d840a78e72021c4688089037206ec05389f5099a271c0f8889f09aa04bc4bd44cd91a2029c4fa84cd09b625ec095889e8f1b1e344bd880322c945b61bb858aa2cb029c36289f493332344044808722c9200e46880a713ea022404384b31006271c26d889f133204ac23181bb1f3f3e7c23f480391a20224043916511a2029c4fa880303e24642401c73b100612cc189916d13f51e3646880a713ea0c4c4fd8089010e1e3425984cd09aa271c4cc889f0a0e07c47d681b90e6a1fea3c6d19d23361e328cfc375092d467618989fb0d8e21928cdc37b091e4666348858aa323137444f516d8a7a141c4cc516788da3eba8a7c46d091d27ae2c088091049276617486850b09250642586fb0ccd23e607a80a089db1a2c2c640a7928245b44bd88f90966029c4ec808d010e125c248835b06ea13b44ae87ed0c0e1f041fc48f9a2da25ec8a789eb22ce214405389d912820c4c4fd869b0d7617344f788f9138e132c22b909122fa152433581db0c5214ba47cd167062627ec47c916d12f61fec4a08305113e134c8cd81eb22fa26c4282853ca2fb11b4248516d814e27648b6860712ba464425b8998a2db45b44ae917d2323029c4ec916710a20c4c4fd869b233145f68b6895d0966130426289c7113e112c8bcc2050aa145b605389d9062627ec363808d010e0d7c83ad07507f1453e05389d90bf6453c410831313f61b1c42f5167a2ce029c3c65167862627ec363882a924b0dd424a48238fa6201c2c0868308f91efe2658490814f029c42887e90f7e271c411895d109e3cec39a831313f61a6c3638089011a021c415892511a218142ff81b913de27ac0f584510a9a140436b84eb0c1a26c41ea9190a29711b424a4823814e214418989fb0d8e459c41547bf8f7e0d6c0538851062627ec363882b124a17fc8bc47bf811a029c42887e9011225048be897b229626c4260884f1e76208c3e9831313f6022c23e84610d061efc4ae916d0d3615841ea84f7233a17ba8c0c60d0dad1efe05388510f7e0234043916707f145f6276837b09291d862ff885f1042178a1fac2670ac20aec32743ef8c1a06d6169866c814f45f44e3831313f61a6c05384b30d760c1444f84d3133225ec28384630ec20234043835b06ee11f44ae87d70fa21f0479d918107e9029e8be89c712820c4c4fd869b234225ec26086bb11f22344182889f138e13044a0831313f61b1c053800d000202c404480870102064c0f5812f036a0fbc39d88030a8145f68be919ea3430dec24b517d89b245f28cfd17d040a25040c9808111f1467630685010dad466e4a080810325179642588270bc91d862c5856113d6164c113858b0aa60234043808b124a17fc14885e510421d828ccc6bb0b9a27bc47c919785a642d28cac4cb091d464e1c08590a2ef11fc8aac7d910c925060918089011625048bb91550e65464630485ff13b227ac8c7c5610bdd46361ea84f6a3171ce4432518981020ef28c3c35b091d46162b0918386f6162a8bbc089010e45da8c0c435062627ec34d86d70c1a195c33589eea2ff141427544ed81120234230846d09d945f6182889ea2db27ac8b685e4a2f71fac3ea847ea2f3440c4f55177837623421f7c7370e761f5436884850cba0fbc2be843d06ca45d63d187c6a2e715942b18030a2e311b427b516f811a022c2fc85e2a2db17fc49244ed89da26c28b5c1df034545a631a80d6a2cf182c4925165825e06ea8b1c1df222d4586413884aa2bf132c2a4515d823a068a189d15706261e364ec860912490c4e4a0892522ae1abc044808d0116182c2ff860512ba27ac4f785610c4e17bc37286e70a020c5c1ea831313621e343f784eaa2b70ad47c651598ac216328abc08901162504366885f22ab0b743c38314a05340a435d515385ba0c528a8c2150501) (q (ReplayFast.packedGroup 6 0x103c8de513981ce44e242dc1d110b50c961508324a24b106c8925031854a40c27e2c2991f891bde07386f69f7303947dc49c78c22271a92dc1cd24b544560e89114a38b106c8e251cb83b6472a434c0eb10d14bd60748866a5e7105c4314861882621823d5c1d30f55092e151824aa067097c81952b988164ae2959c1e125654a760f0929c82ef075c0bb49ef81f227ba8d7c5c7235d248e3058922929f1b344a741a583c206927a6c2b31e990f7e1ef83dd08da4bc61a58494a5df05fc7c052ed8b4a1bba975c0890116454a974c43125cf0adc06b52e5886e14ea971c6c710954b86366884aa5bf08b414851f1825a47c296ec32b033501be0378001001a44aa89dd13b048d4b6e35882ff25b31a4c2e052d7858209b22e1c15d0b85425e0b18107006e425c0a380b3015209247e7904ea12f00dc3928f7d1f961c1412480ab212d4b567e8904ea5a71a5417f5033808e40ca968c34107214b3e07a80a2a59b10ac15b85eb0c911bbe89d86eea597083412152c98862079c371852a9f33014409f4e2788c6389c25b8f9898b717342e58c5a9ac317342e58d609d972fa43028ce89c4f12dc23184ae9c3b38747138eca9b5739246dd815b1b55368e352869f0d4635f20b6c16d1b454b1e358855f0b754b1629c843ea58702dc05a82430e460532077c20d054a090a021c0ef00854b0623684f8a57f07840a052bd8d2e0d3c95dc56b00613cf634d8f3d0dad4ae61a183e707851bb610d86eca56f0a947f452b582de038c8274365808215fc1b252b3885213cc29552b18ada0f4c2f74647959208b456946458c8a035432348038aaa46bc3098802a55f0a6c0768f5b8cbe3d6a956c04f013d39466d581631ca14aae25c84bd097e3352954c6070b014a9e9538971097625aa953c4c1096e26423afc5a50ebd4a96232847ca5471f4c3fd8540a543083480551a3a346150294fc54309c2149a94ec4f31f6938760d981ad1c394a6e0e89299894a052294bc0cb0042068a94ac58b25271a4424a52918fee1c9a2d4c6130b514a3e1088fc69fcb0a7c7f2528d82c2070c0fb528b8f5a3ffc7be900300120522944c5570bf6160a943c55f0b194a163da874c8b870a947e945bf8b861a2c2df5283838637da940c0351fbd49fe34d86d6a4fb0f542f752698d5a49a28e1c1c9238549ee11686090b0d44ee0098005227549e601d904f06ca1e8c380527789ba04f26d7c06500c636ba93ac601242d49ce034806500c637a40b18ebca4e3118c23e512d868244b2937c06900ca018c6f88dbd093e37a2893c5c1224e170a6d7ce491b5e05a4936c15f1b4536be0328e4900c636966d7815b1b4939260b7816b02c63922935c2450e46053a4ccc0cb017a08223fcc9990ff149a603480670c5a170a7d1cfa308f91a9e35386bea4cf01a403392658abe1702931c06700ca0cac17c5261841a497e3d78fcb048d41be38287ad20de0e3292ec5eb0bda16ea805c2991f8d1bbe37782449fab08343afc2a704891c3e80587c88bef159c2fb470d86960f6a13bc1c51fa9066e35786e681330c2c14480990336000c007870e81331cc4397875f0e1a09dc0028098a4b7138c0cf506b83a60aa4835470f852e1c3a92cc1c90216053a92bc05d03a21c6292ac3590d2d05de0bb8156a4a713cc7aa5251853e0912927c42b0bce0d641ee467b8d3e19ec67c924d8a3248e2923c195077e13ea33dc69d0d3e19ec34c8677248d492e13883bf0bed492642588270bbd1fb641387eca48f345419586e70c1a18dc68d8c49161a2fec922c19723cd490e410877295fb490c50b812d15f9490e094812f14f149060328157004a035a91fc62d0d5a1b9291ec69d0d7542f61dc90bd077948ee2ab8580a4731abc19586e8a46307648cd49c78bf214144e386830cf2177c7e486d6938f14142fc89c7246148de34d86ba88f31a0c23c8584a46b0f5420252338abe162a1fdc60b012e212c3e083faa4631414273522f86da0dfc01850a38036428a916c4cf22f948ae02780a4a1ef025404990f6a453172c47d44d589aa1b02887d10f00e1253e36386c9129e44044a25227810209ba912c095011e488e22684029f631ab47d852218aaa3d4290fd21f135a141c4e0521f8a06142c4eb521d89aa1b1290dc8950a06226290cc43720ed485e8d1853ca42b455444f521389ae1b02908c2050271483e04a808f24014836344920b8fb211f2904c7d90d11256e305895aa40f18342fb52058c1a1b62901c2d30c4a19b2900c44b0805248e04a80930c0e17f449190e112511de64058778a3ff08b470b51fd9cce06bc6fe51fb91ee172447d51f9812a023c2288402a3ef09d47114e5b812a024428c84fa9c47024c72d8e23035e06c47344e239cb6023c0498e01035a388a4adc095012617fc304895aa3eb0f0427351ed812a02448f651f3a3e604a4097888ea3e721f409688c0a3e3118c25c847e9f333e6423f51ef8ef61f6a8f6c46d09f947ae01a904ea3d3212c37d8660a3cf17fc13a83150bc21e2e413878a907f20fc4254ec79096202c2c04e5b811e024c0488e191d8e06cc72d513d882644f28f2c27522c345842f051e3a0121b628f0c095012617e4301860112b72584870895aa20302540499100a3bf477c4ff86051251477e2fc85ff1255240e2e68902a1b71b3486d470b8e1618042fd89fe8e17) (ReplayFast.packedGroup 6 0x136e26d86c0a8ab21c436c509988964262a02c5c70c1e5012229c453088a035aa29c305153d3d0654f84bf19fd1fb63f68f40a8a312ec2638a88a89f12ec65f43f386b60fca275c5df0fda13aaa26c65f20214aee2b492baa14b0dd4852424f8ad6093c2e0544b896e3422a24c4c51459511e25f8aa8a88b409425654438d0e13a2a20c123287150fe3e78744a87b03ac839471785361c5aa1dc4bb09822f82a1cc35b092d50de35882530ad20e642e054358c1217ec61354338c5a48fc33690fb0cd55016304882b10be4d6c41d88210cc60a1ca02543181da196c14e9010a85f17245cc542d845a2ff2a15c4c5096e2a1aa14c22d16954f3e23493cf09d14d5618b9354a84f1a8c234850b204e3dca8d1c4372345305660a85f90bfe17ec60b47f98ff214f2a12c5050a0e33e2853c505214d508e2828507150950162ab85e08df3185c37c523b8d923dd491d53cfa79e12b292ac42b24aa0f8a83cc44320f14dce3f685dea16f01a485b47eb8fd65012650d373194150861a9839ca83f162ca0ec0550469506e061852ca70f1fec4389386a833137c85e54178fce13a23f5c7eb0faa4a929c3c6a30a0e4e1aa0ac5072661504e40e85d0a8230dfc2c7540f86ee0ffaa06c82b10e21b5aa05c6c70d92360aa04c42907b9501e31984490cd531f62af858e97d331f430585fd17d131f663e85ff179d501623284e8a80719e48ee4fef8abe3fba69fc6c91a7d325e64b85fd0bfe2f4a64bcc970c16302aa00c2330b253b2e76585f90bfe2faa9ffc60520510f3621183cd07fd4ff6214852ca7f7157430785e0a7f30c5c19e53f783d64fd6160833ca7e7293c25e8bfca7e308cc2c753ef86960f729f6c61124fd271e1e089c6996732cc2fe85ff17bd32ce614860b19654f5e9eb85ff0bf230b29f5c30514a12f665ec85fd0bfe17e45ed53d9a7b217fc2fc8c2a996332c42fe85ff17b932c6613860b19614d4e28384bb26a649fa9f4c6b104a6157c2de50218d6240829f3c5f90bfe30329f2c50b24fd4f8e30985cb0cc14f861bd9232a7bf141c25d8f3ca7bb3dc411a4d3f8d8e1b2c69f53a58d964e921fbc437012e0fda9edc74b076d4f666bf8605184d4f5e6c0860518514f561168f76995f141c7d64c258aaa46bc402880b1e76204442b93310b52126c99f4bd997b232bc3058c24a7a707c490b53d186960f825ecc6030c0a2f629e7c7df0fd530569e786050c0230529e7cd690c1230929dec22d277933d62828cf4a79b134436253cb845a2cfa9e4cf97278f1a1417453c58d6215ac34b53c38a16141468349eb8aae4de42e489eaa78302041db53bf8a1633fa9dec8491f2e202417493b70b094eee2b282310b194ee634d869d19594ede1ad812309294af635892bca76b11b402a93b380a212527e4c61726f23f248dd4f919f2248da905c60910552036905880ca76311942318cfaa75f04b423f53878dae4e1c29d53ad8aee3d429d5c60706be47729d4c12305d10b964328f510fb20b9423f53a78c2e1a8436b53a588ca47729d1c35f10454e861728f50a73f212440482e508f23d4213bc0eb04ed4e7604083baa73708b49ad5399894a38429cbc80911a14e5622b9122a72720743d753918a0e1b5a81cd0390ce5410e8218672a71f1ac417f536b8d0e0d6c9b582e8a7174e2c432538d8c121dda99bd33705d14e2e3ec91f0a7130b5416680d6a6071134335409d813a4c0a9c3c435270b18343355383809a02929c0c2050a9549561ab9254a6ff1ac42dd537d896e130467f537b845a4d6c17486870d7211fa9b9c5fb26e54de62ae86170bbd4816902866aa6ef115c33553758856035a650cca10c12181c5ec4ca1982a182c65053738bfe17f45ea53719e8e0a4283ac09720e94dbe02680a09ce339c4174536d883e15229b5c2270b2539c634384829ccb399473881af1c294da6917858aa6cf107c1ee5155a2aa12129b2c12f22ed4d8e2839216a6c30d4421383dca6bf0ecc02483baa6bb12dc5844d03896e340a9adc6c90aae17ec9accf750b05492636485570bf649229abc3fd083e123c237846d07c54d56351850b1fed4d4e3c6853aa6a30c1455952f1812a00c409b92f0a69f14f47c7cf8f0d7533d62838cf4a69b0dd49a64a07940e2734283899ea69b3ebc24a84d3026d4d2e30b8d30a693121423e82e708f145362fd914ca68f21dc36b534589061f6440653438d5a17129a0c6b105f54cfe2e5923ca67b0ddc919533b86b6162a99cc6130b9620d20d5c1dd03554cde343847ea66b173433153338aaa171c3008ec6a6631a8430986d6a65f33a43098ce0a65b0a9482e532b8c22185c67153298a0a141c65d5327825e04b450f532581da41ca991cf970fd54c861828a32a63f183c673531d8fb2216491b531b828612b298cc61110694c5e2268377076d4c5630991ba93eb01744fa53138b423cf297dc4bb25f5179636485e4a6231b1c4158851246d4c3e2fc8d6ca61b214435d530b831a0ebc0c4530983d60cf2983c3a50b7d4c1625d8a72a607113c1bc8406a60317e42fd8b24a5ff39bc74a85371d314bf66bf86011ad54bee30985071e794be615b864a81330a6c04c4fd783963f5a03ac0e700e9389e34f8e26a5ef039c962512182de4482401c5c7100516a635085a8a0df039c83750c381da430a8dfc05f237d473621191cca37b)))) (q (q (ReplayFast.packedGroup 6 0x16449e8313141223c44d1898508c6531c4ccc06900c6266443888770fa61ffc23e94cb0a75266634c806700ca3dcc18b82f8932326646d7497180b2508c28385051319259e4588507112124f635786990d1a016406780cb00ce0194296893d062628244d182f9062e1b6c4a4887110e621dc16e87890fbe1ffc188819512e2259c7d784b309a613e445689b908d212b40af853c92e31a643458ff70c0e460c4f2493da79a23c650485071345225e28392730a0e01a403380651d7a3bec17c8307062e1df436d89490e3a3f6c4388fdd210a1e248a948799eea4aa202cc05913211f5e033806305a609b202cc05903f22712379c4d32999171603380650d261a2c17f405980ce019417c831700c623c413680590626274406780cb24c60b4c4ea852d139a165406780cd00d2194430993390c9a127424f8f248a1b1b3416e86f283f301a4033806525b5016618989d1112e07e4478806700ca018c00b802300b20be4195831713aa24f416e850d0b4209ac4e286b124ce08f2286c6c70fae12cc0fc831313a21a7c03480670d7621b441a884f094218342d286f3138a154c2e2405980d201940318db702b207e443c80cf0196019c02c82f912e20624727832b067227542968ebb1d7a039414c8e6b0a1a143c7df497180ce019417c81590fae01a40c28ea700d201940318db701c607e443c80cf0196016419589d50a5a3af40e3850d03ee1cfc39e9019203a200482c908505323aa475c91b31d751f5e18989d10fae225e1828896923f008400b813e8faf0194031819111e2019c032806305f20ce413641f9819e032c034806700ca3ab40fc8eb109363acc931852c83f3019c0328d911c96533c0ac84d3030a25c4752846300ca018c0338db101c6418438487cf0e0a1d0437f87a7096601a4756831313a223c475a826d1d560edc757835b081a10fc21d84810b9619743eb8ff90f820fe448f809703f13aae032806300ce36c483086ff0f4e01a4756831313a2033c1d58eab068227ec75b8669139a47242e683e524f136460338065299e05640348ead00c636c418989d111e2033c0918037031e12cc269807312e21bfc380870908c61e9c3d187cf1d6a09b46c883ab1d560d044fd8eb70cd227348e485cd21a9364603380651d6a018c6d880691d5a36441db8eaf06b6039c206843f0cba4772a67c89706260c144e846fd8dfa1aea2e2c6b10b8953361bd914ea9970d6ca64c435076d531e9538985096a2742945c2b704420a02861c5b72651200e350880298df0a74861432583960c92627c6c7189d1aae3638c6e82ef043c0bb44db8d56136a824c2a920913f9e02e8fe68ec31b243b0512b80ba4a2a837c29b0e321dbc433504b8b4a412c3af484782ba41bc7be88470022000c89551c38112470aa62c0471f491e3629d878d1ee50cb619686e8a9871ab432186e6a98311a40cb84e8a97f50cc7d854bd8b164eec91754bb81fe407aa5cc4cf092145a63199168a8eb172ca3a432f856246da196c32f065a035a9c0c4cf2701410e821866aa7e30b8416f86b124ce157ca1b922f27e251fa436c86d246d52de1828a26a96b023c04a8404a967024404a84fca963054417f4eeb8c6219ba770c68d0d1e04821b9c56306e6162a767ce3509f9026606f809882133b3c73c8eeb1de63b8477781cd021152be17c825d0b1a52b6349868b05f951a634d9468a95716d434b54a18d621702779ceeb29563bcaa39c46d08e23ed29e1c053027933ee9e18cfb1a594fce2b2858c9b47368ca395243a1b63472147c275051d3c0e9f98c0e9dcf490c2f04c6f8d9a1b246374c4f8d961b346274e3b8c4a17c271ac095294138a67148f031c760a2c7734e299c520a1c1468e349c5338a41448ee0a9571b5477754a989f6529e211852ca94b14b427d54a385560ac42f85481855609faa0fc1dd02ad39462b0858d290201542c542178d26085ca0f4dbb9ca205ac0ad8dba9e9309d47a451438056450aa50c34b00611e6e3ce879aa93f0c1451c549d856a0a02a4dc35707b5526610990ef85fe43bc17d54978d221642a4ac69109f9515e05f9456a8d3368ca3453fd8572096a87fd3fd09f940fe15e864e8213042487f903f06495216a428c2ea9270c2c511549182ae0be2a47d40909f92dae3058b6aa91b1ac4a3f8696a31f0a14a41918ea9170bfca44c11b0d2d521ea3f82faa90b360c13a8c74a90717d4315827ea90315842fa903b0b1951fe16f82e100614ca615d825a99f7141c67d4a95a6522a52a3ec6db19f5508e4ea89bf0a06269a665c69505f52a5665e850b19952a1ea118a950a162a1a54eca9d0a062a4a037c06100dd4b2696494768227044c08a8696a8f70b8417d54798c063fdaa3bc1e505f13f5e1088fd6a8eb180c81454738d3a346265dccbb096e13145424a8d88e60f7253eca7d096e13145465471897e29fa65dca75097e32ea1e5c3cb080544fe6778ac3097234821e5d13f07963dbaa37d46f096e1314520546f97c212fc51f4a7d998612fc53e546d97da2ff425c8a4ea8d71a6c34f8d22a8d31a8468b5467845a3082a32c22d169133e6232846319f1481634d88712409518e35885bca8c31b1c3648ceca35718448d59236a8bf1364848545d845a30aaa2dd41710bd516635194450dad484e3549212a04f1a8c2858469204e1b5aa2bc0c30a5d) (ReplayFast.packedGroup 6 0x303c2618a4e9007131c2628be289db51bca3643d784a60be203bc07715a20f5c58d84ed06262c72276c2d3119a01641828a151292200c33984ed0cd9200e1698949064e0b4c46680590ce619b42128fa889db0cf4a5d825112190f5e4668ad100b20c4c58e8305142a247c4018b15046208cc571860510ea0c5c464824104a209741298f4d12920cf458b820101ae2c242e5869b09da4cfc79e88570a16205c58885ab0aa6157458c83d70be9232658e8305142a233402c82f902a200c42b194bc90eb1a6c36391e29007247c34d82270c02200c46483170db221d437d933501024b5a464c2271006253458b86b10b9a194417d869301022324136494d907a2c22401c24104a6200c58b491f8c1a184c3088b171632094c35888cb8ace16f241ec5cb184913b625988cd00b212dc57d837b1e6e123a03bcad1123e2c742768b1500ee253458d85cd107a23261608b1b0c021b1c464883b0cc618343098b1704a6518a464d0b3163520f62768b1515a2247c4a68b1b107a099448f8b1d060a254a41ecb1d0b9a180434d88cb15a223241208253162e155441e4953810228524a6c91f163a233402c8305129a285224cc6290be101de2768b1515a2247c58e88cd00b20c1450a895d15da0b744a9869316121a2c17d831705fe05442a98691119a01642e68499162e4f148ab803100ee09aa24cc69b0d8e4c5499c887110e6211440a84990b512576568891f09da2c741828a150aa62c5434d88cb119209041298b170b92257458d8601107b200c309822d0b56205c40a8875107a4cc498a93e30cc61c5e20781d30e2d257646680591299254e58d894d85a619cc336826704de109415d80fb01ae25260fd893986520cf2276cad1123e2c7434d86d3119a01641fa8b1b127213b49dd858d0b26154c349855f0ac2158c58b86450b963bdc1738ea100a600c408782ff05fa090418b85ab2376205c43a491f923e2c5427686be923f252448f8b1a92933e7458b86010b8e184c4a482c10cc62b8c41d8807140d25263008f9d162e1b1c42586130b8e155435088170b560904133491f85a6247c33949398c22456458c491f8d8a0ec413743f585a64a1c339866d0b1a10941fa490d85f20cf47b0826c91e3015471a48eb8ff621c429d86570dad239e076908e91bb016c82f436587ce0d9246cc41921e9230e07d806303ce424a44bc0930566035a3ebc413068e0e32111c28304fe088c2f74735822e4a72360c1c902911a260e890d289bb17ac97c44d58ac217c2268c23d04d5133619c818884d3019c031826c836f498c05040cf847a09a2066c705209d02860db80cf019a0284266830500ce019403182f90b8a134445883370311134618b8059096601a403385070db621dc3ff85c109a221fc4c0889c89a30194031895d031113360db80cf019a0284182812300b2019c03284cd1162243417f82db09a2134c4e844d180ce018c3ed877b05d2089c13544cd860a048c259806900ce019417c85c5062e13342e084d111ce134c344887e89a312cc99c889d09a625e20dbc0cf019a12cc4d388eb0fae36444cf8317267207e44cb40cf819a033c4d181b70042005c2689276836f033c4d180cd036e137444841b782b22642067c0cf019614b4050805900ce01941898a0905f20bfc18b86950db6252443892970f1213e44ea88d9032e26e2066c0cf019614b4050805900ca018c066818f036e1354360831311591b0625e8dba89ab1b044d141b780ca018c0c781b71122131c6dd41b780ca018c0c7806900ce12ec6dd88b112ce49bc7908efd1d7e394c49e9096819b247c06689a7014201640db84bb097a282426a88b0836f247c06689a7019e032c29680a100b2019c03281b724de254c45882ff252e237434a89cd129a3b5c0cb89be836f23c44b840cd8042005c09f88f112e20c4c06689a3131a048c033806500c60c1444882f903220c5c49c88c303d63eac0db873510e1033647889710626033c065852d00b2008406689b911b23ed444b8989093e261476b498980ca3a8c4c2c1971291254e25e81631d7d033602c84bb00ce3bf40328ebf00d23c8449e80cd0196008400b8023026e3ed40ac8ed71fba1c947e58fe504fe3c2a478c46d019e032c296898488d7041c23584ac814323c435780a11b6e02844a988f1060a019c03286b1113a0be443f831713034ce4344c7d7114d02864a98db10d5e271447880a100b21a643588d91062e313c34488e713322624232898c91cf25e447393390fae26024c4c46313311a264d3898913f2253423189d105ba1f443ec86890fba21648e785990d7502860ac80cf019614b434680bd00ca018c010801709a63ebc75f8df101423ed47208ed7006a036c83d49538d5e271402c88f10d321a340338065096612ec95389a71f5e254c47582f90fae0c5ca3c899e9b6f0c144584db1a52e033c06586af0a5a1a3427c4d9180ce019417c4a07845a46ba4f2c197205d271635789c493ab0b7418849c5938a25c428088f10d1a016425d8507060a24344b386b113f2273426989d10fae1f645038859267d274602c8989113e04bc46e49cd80ca018c4e649c592e21404478868d00b2019403189a7060a23ac4b389c5139b063c0c8911d09f12716033806505f20c5c358899711e212cc99c87d7133d261694b84f8927b169498948f18d5e)) (q (ReplayFast.packedGroup 6 0x23b23c6c0910f1a176c6f992231b911e3604980911bca3702354d2010d7e1aa236ec0c9018e449a35fc6bd0f6e0f0c73583172402367436e86bf0ace165404a808f010a024c0488a0b137628044d2849f094e12946f78da11b8e377420983470bb60f040e48df312d216bc8fc8dd313a60a7ca71878c8dbb16ec30680931c761afc90086bd1a7e39ac18b89e7141626ec50085fb21aa274c28290090db91af604a809109f6480435e80c9018a14b235ec095012213f434686910b764354354c0c9018e025404990f8878748042ca8d9d0192031404a808f0052006435486bd1b2e36e43db84e123da14b41e18db5241e0e1a1e1c34708260fb41e147b7a4020324062852e8d7b39ac90080c9018a0254048852f05e25254a5046a99cd6025404980910d5237046ed8db31bba138c3db46a99cd6025404780910d521edc35e8d9f1b32138c6d046bda40239ac6ce809501221af46e28def083207342ca80c9018e025404286b105e216fc75b8dd1053e3fa406f80e11bda378235ece6b0f6e1af41e086b105e252842b386bf14011ede04a80910d620bc4a50869109fe1afc4dd46bd9b3a0d1c2098e6b0b2a024435e838f0f5e3f2c1788fe51b7e138c6e946bd868e104c1e146a98b2a367404a80911b5a36f46dc84e308320d1c35483c38d7a0f0a354cdbd012a36e40488dad09c61aa46e189ba8d7b53843db46a98d5202546dc808f1b2e00a400c83e507da36d435e83869cd73e7473554e380c2038480054e19ffe0e3a911c10b10b539ae3588e6aa4031ab419586a71cd7242c6f5c2530b82379e34982fa9bcb042c42d8ddc9bc724ac4ff8275128d370e04a809109f536766ce8f9d0126376404a8de7012243dc50085db1bd6379473589bb1b861b8c27d4dc38122370c0498de31bb139ae0488dc30126376404a8e6b0dc6378e6f1830b129537a604a808f1cb626ec1e0920112d137960498dd9012a379c2ed8deb0192031c6f490d521f13676a6f8313011e367404a8de713ce171c50290d51bd2440450092231bca0edc1f6844d12d1488e04a808f244600a400c8969070e0f048f689baa1ab00a400c845723f20eec86a83b69bd3282c06480c513a614b46f485071349537e18989f6a9bb1b242fe882aa9b700b42398c2589fa309427b50e18126025487053358c024cd2a6cc537038e07daa6bc42f214153561828a92a9a713cc7b354d1841a091a9e5d3cb172d016602c8aa0a99f0b9c9cbd3971091533603b8b1ea99704943784ec78aaa3b1a91dc5fb2475531e21885baa97f172c5575479999e131c53d546d898213145505445825a2c0aa11c4c1098a2a92a0fcb2b0b8e2cba166c2cd04a209b29f7c32f0cd54f762628a88a79b04bc568536d88b619ca98ec63129754c4e318866ca5f3116496dc2030aa12a763cc8322950f2a1c54e8aa893f303b44fc52bd8d620c0a275c5fd078213aa18ac2dd04ea0c52953d239065e4b7202cc0590d4e2a9a1abc35709de0f8a551c1130061016602c926d1545016602c8a44a52f0bec17f81e32916055a933c32b05f501669338a9f00b22a942e6939aa4f311b4248927789fa4afc27b482390464c32939c04b014949be366902880b3016444c94bea4cf499c516526d8c6e4b72933c8990d5a0cac1299261a7e20bea8fac381091d0cbe218832ea2af10c4214912ea23b1ab431b85bca1bf51fc95e50d589960e1a869c0e50cbe2712729ce5320b142ce4a4832b03360cf41009168a13f141493f50978d4651147b9509388c61a8c36d8507096a511247cc04d11f1423e029848e9f3749c42318f9aa0bf11a48fa50558ace38ea08ac111022a13e2828c625225d412e04982b7297540be2a38f609ffb345c55c84b919c93f0e15282489f8309247fe92d099971a346654fbf8b42265a7d4c5a1054a41427bac41b25d93c9625986b90d8a2da277dc6450c9210c43744ebd856e0a0275dc25304cd3ae601784f907b53ade32590df0c993ad61308aec9d6704bc49b4eb19c1e39840d78e6e9d5f381c6ff8e09083608341a0904a9d5b2e8c5d48bb70b8e2eba5d1cead174e172c5d14ead8b9217345d64eab808e4f72754c9e7045a24ba753c2bd0c953a963a0876c9d4700ac3d04221844209fa735cde909c6379a729d0550585393e18b93089c97154c2fa4db7899e064a6d8c3c11cb9364620f93ee984b07840d14b1182d22c4258cc76f25e92c460f58e4924d92bb6178833c941316244a949f9853a3f046374759841e0a1c3ac47939c0a37e46ff87931c0127460e1902b028d27360458297050e3f0a4e2c297058d26fe1d685509373045ca0f49a7808a04f24d1c42706a20e724cfc59d1faa1d5440f85ce93331684930838e932f45241c78991801a004c7e3498d869650224c4c41d082214ea311c41d0c4526161ea84fc9303146427c49798a2e4db427b495d8246064a489c2fb05fe09b419382d1221524461898bdd12222f6c2e68bd50b962f5c2af8b3712260c1451e808104a61ac49f882fb04da170417f832705a20e6c8854911966e2444489895d147a020416981b50ce609b44a482bb08923ea24b8c055213e08f24b3c40b08792576189830517b9254e02a823c929b115c8af491f88c612dc98e847e921b173430088c9a3b619dc33a935890eb1a4427c84fd06b25022401c803148a130451f481797da) (q (ReplayFast.packedGroup 6 0xd445580350b9a248a6d9c03511570c144554d9d8fd60214500803503d6367c6ce8899860a22626cfc6cb0d9a24ea6cec82b0ff60c144558895110e10dc7d08f630a0248e44594a01818a02ec412820892d30254852495b8032009c11e4923860a226a481d1fb0069209619d90ba8fd7256c49189108d4317242e689f08d1f00d446985c9119d0a4647b8139920600d2042c0c50122025427e86950d1a00940ab833705f900d606280bb104a367c4e98035010a26ec1488209027112ae19582fc827322bc8f68987098604e425581f111b504e68f68025003204e2255ce6f0256236a148d1ed09bd02166cf88db1b3e00d4457882513a607c406280bb0412021445780250032024409b81291cad02160cb894a806b20946cf803523da26ec4e98dbf1b3e00d4042882509561a3c4b491ed1376274c3508a051b3a1fac1e08a0b05222802350cdb3140244043508a0a9b6747b44dd83c10bfa1b2c42f8f5310421a0c9c285de9b3b47b406480c5012a10dc2938f268fd7274c8f689bb0d960324062808f01221b4c29586a1140a367421b8e3f1daa3e840d788da8d4347b44dd80c900521a844f3837b24660e72350c6070d960254049882b10be21c43f387eb140241544fb85f30d4246023f5d05f13491a3e4b491ed1376274c06480bb0052024c22f839f074a0e9c24790bd134a118482a85031ea62802255c035095636cc04244ab812a023c1ba8400806b05646cf8825010a02540488db505221a3c6e28dc91b3e261c04a808f1b9e10041ad8465104a367c4e98085071226941d083a3096a140c9388df10fd639043e8803501b61f7483d84aa9b9f367c1488a010d9220944e98435089a28144d28d9d096a140c83b4dc594020324014839d12d2274c06480bb012a024491f8a0508be10dc6e28dc989f626ea6e2c09507823c9c6dfc50313491a3e6df868e9b870f042fe937309cd370604a808f06ee10026dfcdb525ba36d43568825010a032406285b70dc6149c04a809105f61a5427e42919b3e438488089e7140a171c4fb8637052136d60428db5019200a43548567073936d66cf8085104a36d46dec0c9018a025404894a49b6b28044e98a0b1376261c2828db49b7302540478403296a10d41ad8fa29b6b119404a808f1ea625a42018db3873e52d26cfc085019200a47ce839c9b33024c6cc8da690530a2c1448e74904b02140648029104a484c1ce4825810a1a3c4128d9f125e47e44b4809320aa2804047809111b6025c4a5827525ba38645058197105226ea6cfc82523f225a449780930d1e41545008085012a023c3168a0b11b6025c41489bb078238c413a894a905347e44b488db012e0e2404a808f012602448f684fb130e269428084570d46252c13a8e331c620f9c7cd84b30972154410288ae904b24bc4a5868f1052209450588db140a0324063808f004a006404980910bae09d4308864b1da638e40cb81b1035e26ec7418edd23da4842414c8db0126252c04a809125ba396c31b89bb1402065c13a8de91da1209687b8a008d1f02140648029073917de16990ba8523025404985f6819f1a3c34985ba810b367c042806b0192031c14886b104a6033c6f585bf05a60cac75b4291810a367c189892f12960b740358019004e27dc6d982d304de089c11e90e1036a280430685ff0aba09d48f385e1104a20a47cb876511b60ba40d882909b670c4c4fb892f129628146ce85c713ce4384500855d0c1e36b613a85e1104e4b826d0c25304d9033e00c80270d62094c93280ce9b3b18042fc89e721c228026ccc0931c4639a4726815d10f9271e8fe8e5890f7388476281b11ccd02166cf8313010914561bb94b4878724ec13a89b4810b0f0c6d6892f1b3227dc8708a0110f603240638095011e02140498091129609d46ce89c71b82366c6ed8dd91baa037c2cd84131bbe193c32485150ca2072c8374d9d878636b449790e11402252c13a8d9913ee0324063808f0126368412f8d9d0c9228143078f071c720a347724d9d9b3a164a6d0c3c31b5a24bc8708a01129609d46cc80c9018e36840da86730c9e48e4195833d205e0be26d0cd9913ee0f0c8708a010192031c0498649140a183c6d08f089b5b36641e190e10192031c0498d9f06260b4c50089f712961924502892f04ea183c6ef8f0904c236862d08ef89b3f0c4c4854d998786157c6cc94a09b3b0eb43394d9984a6365e00c8027046a4a1a4fec0c701760b624e3cdd90b42373a3dbc3af0b251e3634792d88dbb174c40f87548d7f37f42bf8e0687870c4c1e146a793e227244f689fd1366271c4af43c387861a9c4f3890b0d7e28142e389f70d62094c36e46bf8786242c04a80930d7e17d43488081115e023c01280190126009c16990bb125e08f433989d307620eb409b8e290926130c4c346bf94020f0c353890b1416032406380190126009c169894b125e09d4754823d1d7627dc32786171dc91a9e353890b06561a9c06280bb0d7e281404082d3067a42ec10446bf86561a9c4f386af0b8e37ac4fb45158da602540498ddb1bae377c20982f10dc636cc6ee810b03921294271851525221a221e1c3c329be006401386bd0b8e0c4c4858a0505a608f413746bd8626279a354c095012617d21e1c6b10d7a1edc1e192010b2a367404a86bf0dba1aa42dd856704a623f43c68def094a) (ReplayFast.packedGroup 6 0x64036813f006a47b40d783c723da01b409181af12d2255c87089b50d9217f41e182270eee0a421e1c37b0b250a4617482dd127506be8f680351b3a26dc2e593e1136501b603681af006a07ac8f6870b0d520a4439688b50fd647b43ed83c312da253c90b85010a0e48e44c543c3825e0f0c4aa889f0fb2253c43247db918a253c90b85010a0e48e446f43c3812a04bc3ed889f08fe246c33f918b07851f6e3ed87d90fa61cec43287fb037a362c1f58540916b25cc4c98959119a2484231812f1f3e0f0a148c70b010a00d414890e1116a08144b289ff0bfa1b248f68983139e13044d0846326ca235a45ac6a90e16478401a85cb052243848f681eb0e5a22d44f689c91176257a45ac03523da1aa4396870b23c20a4487081eb1b7a1ab445a897f12e6254445dc6c9234522d687081eb116a272c4ac86c910ca248439c83c3119922d687081eb06561ba42809217105b1b3436489448e5b1cb425b84c113251cb64b684bb12e50a468f68085012a00a400c8091070e1cb426c84fb0a8e0ef404082908e5b47b400c8029070e032405d845f29661a84042882d0e5a23da416c08502721cb604083bd02fe3d12385d1ed006a0254047809109fa118427d8501244a100ca5a844b06ee37043858db9139e17344e1470b9e7217349be41af80da06bc385919711dd1c2e03681af03d61fac3858db5129e26b490b85012472487c4c7470b80da1aa61028084835f07ac0428035019202ec6ce89b721c2172c4da88ef13661b242fc8081267a255c48e81af12de219439c83c3118d177621b85408787025c09781bc835f134c1bd8dbf08be0ef2036c06d118e388c0d78d9d21c20f0c48e41af80da00d40d783c7935e172447783c7136506be03688c71246388c042803521c226d436485d90bb620ac2ee8871138249fc0d7898f011e0244463921f0e16133c09e45dd810a00d42ee86a9131e1c2e25d8dbf13591aa60478091118e0324062813d099e1a3e29392388bbb00d40d7c8c71246388c87089b50bb21b2443287d912de04bc098898e80db01b40d790e10ae6177446a88bb117a0b7486d8317067a0b4c6e845dd811e02448f68e23124636d409e85dd0d92176443288490fb23e5c347812f22aa4dac23f468f922a09d449b45dd8ae6031404a80911b920b4c19e867309f60cac2a194a8835f01b40d7868f078e22d20d7d1ed00da00d40d7812f12ea1724474897d078f006401382d3047a3aea0d7c06d035e0f1c35489dc878f248c71191ed0ca202140ac80350052006404985c90bba1cb482a88fd01021c2c15184170c3a20bc41690190f6a0f1c1e483e506be001c1c380731b511c2e04780910e163992396c0350b9227b4354c6a90d2252ca385c09320aa18b4501870b0c1224a2385c6c710ca1f64098899c8bbb024c4bf905512f906be4918e2323da021401a85d9035e25d42e488e912fa08ae129808112b609aa0d7c6c910ca21243ec8f97026226549bd891a8263118c25b847e80db47b40478091006a0324063806d0d4236cc6e0870b0262173446789dd025e388c49186c90bb6219473287d90c96396c4e1889f132904c604780910192031c4ff88d7025e1b247118131124501b68f6808f0122032406390e100da27fc46b89830d92388c491812f0bb204c62ed8e650c96396c4e79215134101b687091ed011e024401a80c9018e172c036864911a627b44be8e231246176c06ec12f1cc901b603688bd010a238c8f680c90176020499e819309b2117c759893f126a10dc0d7406da1c247b4047808502b2024c36685dd11aa230445a85f905ba217c04088bb0f0e09d486d9153039601b40988127033a1cb439490190e7a01cc6e58d9b01ba07d2036c8491f2e0ba47348da7045601b22eec2dd1c461b3401a90e123da477c2ee827512fe04bc43286b90fb211fc231899c8bbb477c4918e2323da00d449489150bba1ad47a884631235374645a88e123ee37226e7c37b18f922fe4958de3117e25926e0c035130617344ba4db3a1ee1a8601a86a113c6172c4ed46a18d4200d26d8c2750bc922fe04a808f0126024404b8e311c320f040cb8944910f11346e0413d9c3a3ac2042c8bf010a02540128019027a47b46d98137124636c485288869b9323f487088f6910f00d40498895110e0f0445190e11b91248e04a808f012238944918ec90366386a6d9c035060a21f2500c4cb212104f60128019027a280445f8085006a024c1828db31b93226c82a85c9114106be04780911cda397c0d78e0c9403021400c8025027a280401a4db3860a21f4451888323ee2212491c095011e02447128e5c917f021401a80250032248c45f813d14030c146e7887c917f021401a8db30b96248c50091ed21c2009400c81371b921b2c45f8dd10252217c45188a10fce4cf46df8893110e486c82f4dd1a7c2234a45fd1ed1b920064012813721c2032405d80951b9e2354469933d1b7e22fc22f88cd078210dc7484dcfa1c2388c18288a3110a09d44414dc9860a22526e2c37b23324652385d0f70e1536d635c803494034784455c3812969021601a8a011156021401a85cd0a2a226c6d8c3050069367601a89b70b9a26ba042cd9d010a00d404a80250032024409b8db521c23714182887d110a225444388a3032e36c26e2c019004a04dc8f98dbf899646826daca011247))))) (q (q (q (ReplayFast.packedGroup 6 0x382c4ad8f8892e738344b7c3a71c1125b61058211293a3802381c659006a0a648718411083a3834708896d000a084470082b511861c0c6ca496d8cb2167414c905b0489259e32c859d05322584045800b1c02091415a875505061e742eb861c92c30a647e392a1042237f48ad8e008ec716744a8876292b706fc05a88e7086a256c8d28dfb0382071c4b3495b884e01a432c859d0532466c7008fe50eaa3f6c3ce86ff0c3a175c9b083fd1c0e44cc1d38d9491cf19642ce80b5037e0a6470689271c1201a4213835112c225a4702895b233638047f287550f9e1e74473861d07ca175c1ee496983a6072c4b3ce1109e637e24b0c351084e19647aa83e307ca175c21e90e312bf1fd43e6495b9c1a249c704835100d21834160866f0cb2167405a81bf006a0a64120895b1bf207040e481cd1bf637dc70884ef1346257c0ab801b291a09242b3875510ea1f3c1f288e692bf03dc0bf820304da3d94707917d1e722eda4adc4f31c2207446fb811722d525666fd8103038a3dac70245ad9c1a165414c8951006a01ac1608711081a10442078e091c2a384403489431bf6040c7b58e05108237dc0f285ac92a30004005910e928716540ed842d00d216dc6ff8e13053200d44a8913501ae383407b8d9512ae250c7054957811a102c38849439c2603dc6ca85b71bfe16540ed89571c0a16b44a18e071f863f3c89945ad873200d42d6859500d23f0c7ed86ff20c201c40ac803302ae046ca46495781ee10b437191cb28ae0ef4277894305da444a4aacfc51bed254670985b71bfe0a642ca82b70c8618ec700808b04223f947e387550f9e076c216852d0a62151c706865f0816110470583e526c1253e05481cf1bee26e40ac817d128b41846ca4943869216dc6fb89432812494c2eb85eb066e1e4a4a1c5b71bfe01a47098035065e380c14c83e507fa3834076865f066e38140e7809500d216dc6ff83a10696076c21489451bf213cc92983e3128618ec49d80d701ee36524a2ce050b6e37fc1d0834b128a250ca0486250bd638041858c34928b24ec1d18d94928716b4034834b012a0de41ba948d023613bc23b493b9bee469c7e94735866e38140e581cf1bf21cd46fb49379c0a0cdc6fd4935924e384a494cf4d1c01249e637859b053a196c076840d0ed61d9c3b88fff0f661f3c4fd8393224a1884473843f067e0d1c28385d707ca382ca048e109247380c14e865b01da384c86789218f5e1c1c4fd800700e11c0e3818070923b384439a8df8922b18848de87f11061240e01a86570cb2383470182af109923f62d2834108360e5247dc41101ce196c884906091df050424848e985aa19cc07d826e86ab0ca41aa48e58a7214cc76d48e3948e237e3058a6891ab18243038bde91a7181c51e4817898a131c66643558b6e268c1aa48039006205a465d32715050fb61f68129025a2b7a1f6ca3f025e283a1aac5b7085e0e741aa85f50b6e10bc15d864f0d5e1ba40ed88bf07da097419e43ed917e232c16988be87cf0f9c74883ed1c190f9e1f883e71c15232e33983a704dd1c3e073870f0eed231e0ae814c918b00bc10f858d070d23061a089fa917f10bc86185b7005e0e7245ec1c3093e053245dc40d258922d628e910c8137036c04d4887809604fa3f5c3e70eee176c3edc7c70f6a0f123e0c053027d1dde1f389668ec70a9c38846a98e0a01ca350c2a32339179631288ca89cb00441c644d183fa152a1f9ca19025a2bfa10bc217046d04e6232917b09cd0216a51862b0cd901b67248b111b4900d601a808500da00640138235250e23ea036c035010a04e447085731b9201b444388e5078217f42ae8db111c506be1cf858a810b04e4169867300da1384042923906563a3419e4085827200d40da82d3035e02121e3c2dd0aba4912148c205067906be87080c9018e22d432740358272021400c8027006a06bc470403580da04e401a83c70b920fcc36580950032024c0138091045a08f4148890320aa23f42ab88e305ba09d476f8ecd09ca1ad47a843f3812617ec304892920aa249a1e3c8f7052304e40428019004e06be169823d244d04e604281af006a04e42e6829111ed04e604281af13c604e4148c0810d420064013825309a106be03690e10d520f940d7806d0d9600d487091df0d52212c3e0876310be20843f383c70782172c14880c701761f6c3f582c105b21ddc13a828f1e96179411386570aa60fcc2c74777922a1ddc49347eb806a172c04287eb04ea238449388b5810236823f5c06d078202540498f4b0cb23c023edd0e123be1b2c42f87e71286238c49b877788ca139c28090e10192031c91c864b27d10f1e87083c700da0a444bf91df006a48cc1ad86b927491aa687086a912c24cf41e346a98d52259403682911306119487091df0d9600d44a3933d13e21a742ae82dd1ea11aa687091df006a172c35487770fb64cf44a147db8e16089c03686cb04ea217c42588210ec60a3c32c85e10aa645b23bbc06d006a1aa42e590e123be1b2c04288e512be02043bb822710961d8c49a825325ae0a3a3bbc08511ca00d404085cb12be094c135470b86ee164a354c0350b96249c99e8910878f00d44ff85cb13d90a464558085019202ec14883c709a60dec8c48dc508bd0f1e01a8019004e08d46e79228852322ac870806d035f22fc46b406d804a) (ReplayFast.packedGroup 6 0x412c2db8e011bfe431c7f24943815a02d4206840b081e10447048e0b1c22385404a89a3065e250c70147959b6a365405680b702b21e54706840d081610447048e0b1c2a0e844d18e070b2a16dc8268dcf1bfd1e566da8d950812054c03283a51c1236e420c8413083638447058e150a861e5404a852d0a4e37fc35784ef05de0aec34b80d7249e179c2d784551df536d60c08db485db09040ac8dd11c2201ac3ca8e0913460e7c6e986b1260e381c2de82ed1bcd1e5603580b5016e102421a815302b236e47028dd51bf6064c2a1852d0da60c8c3ca9019203a3f826eac065234a37026e9c1591ba2384404a840902a601944d183a51b92064c06b85470c8614b26e8c0ad016e107420c8e151c12268c1d385950b6e0e7c6ca8dff1c0e41346e7cfcf0491372e21286e30a8614b26dcc15300ca102420984190836382c7088e15012a1b8c7b5852d0a8637226dac17d1b6a38346dc8e05074e382420d84e5057a38526dac065081a102c2088e091c16385404a8351134636d435885b700f2521a6e4cdc900fa064a6e4c0ad016a469407e840d0816103c2088e031c12382c7088e151286268a6dccdb901f6064a6dccdb90325370605680b70812104c20d8e0b1c2a025406b82b71c02084486382429b7305440a9806508120e9c70484130832106c7058e111c2a025406b82bb056e37fc7008db38e9e4a746fc42ed80ca025417882ed05ea37fc6d981931b6a383407d90371c2a106c4b74db5812a103c2088e111c2a01f47b54db380ca056405680b7081205f46ca803b209e1bfc7ed9085049238042ca9231284246942068e089b630d3c8b24da980ce41648278dfd0066084c01d8031069e381a6d3c38f13f616542d08e151bfe0984994801d1fb1369603180f7075e076c70383a9076238247068341081a384c01a838b0862035c14a82b7057638048628dfe9b3b06fc0e181c11bee37e40c0811702ad366e7078181208136461788dfe9b171f2c3a081f693df104470a4355804e084c6fe8adf0436384c10f83a30b1e1afc61a901b0426086c709821f0746163c35f8c35074e27bc1aa866a986b38046fe8e03050e2d0256fc21f0436380411380f91c060a1c1d18e130b1e1afc5a048399bee017470082b909ca20e47078adf01b203dc07c8dfb1c06070c4e64adf80c6089c1d78e070b1e384c2bf859b1c2a2e044c5cf6b273120e66fb84b3093e052c70180f91fb20ce40c647698426097c12d44e58832262c708414b89ca37fc0b3814b0ed20a5c14e8e011c2a1f5c4f68e0a8297019c3d687b11efa1c2492c88bd029605346fc8dfb000602a40e781d10122413c7028e111b2a0ae407b88c31ed6384c1c58e0c8ed313946ff81670ed2365407290590dfe1c740a5814d002202d41c6476982ce1da420680ed071a00344fa8dfb01de384a3b4c06702ce38344e580b50836104c20c814d1c2a382c7088725057602544c587990ede1e1489a8e051bf60c8c97a8769060e403434d86051071272e87a83ad1c0d13960b38299041a4b2c96187510eaa3df43d884e502951ea61a0840d006a0e2c3f1857f1c0603b432f89990b4237fc15d87a9071a272c2158e0b0eee45d41b249cb81ee018c85080d71bee076c9cc47a98afe01041a087a90f460d9470587b10e121ebc40e89f11b2a0e2c3f1842b1c06197c4e585ce93e3039c03849cb8b3638542d08dff0576019c3d887091ffe00d4206806101da44cc4f88d9501ee035c0df81d920060a6c702499993960e3a3f1c38b01de383c1d78e070682061c07b840d1f1637f435f89991bfe09847ec801d2652165463e838f145e1ebc1829412871703bc70783af1c0e0d040c38e15124e195c7018f8b139d03be0778389096610d41d940ef806a03dc031840d00c2012456f800d00260d1c7058c3501de10ac6c585a1071637fc15d90a101ae37dc0df81db03b238447028533255e380c3f187270d72059c3f284c89b1703dc031840d0726127c24d8df71c22075c0be89b924820cbc7b58df90576380c70281cb1bfe03b48054c35809212cc20683891c2a249c2cd8e030d7230d41c9849f1bee075c0be808302ae3e9c130811b092216fc7fe4c358cae166c61a4adf95be38542cd89fb0cae30d63d78b11903a446256fc0f7081a03bc1c7838d0b42127c24d8dff1bee384415d81d702fa10c492040ef806a03dc031840d0f5a1ebc7ff8f7d1f961f2407787e31c062b7c57f47e381ee018c158832f01ae428470881d51bee464434440ef9ffe1f243d78fcb0f5a1f8c07b840d0862384424d853315fe380c35c84c902b23e2c7ec8dfd04c237fc07783391c092bfe076865f087d2b7e2998e1103b6035c14a82b7057638046ff82110b420912501ce0f075e381a4f8c08d1c16022c70089270b4238546ff89ed8bd61bb24e7c59b0d7e27ec4e5d3930b9d0d5e21483569393054c17e49c182be3f724dac347068638241d18e069367017c38d8fc70f76004c1e449af81164a3a4cece130cb2169420d83b11c1e1ae42e988190f4e3f6c4ce49a193421dac63749a18b4a106c7ff901d133b0e3c009875e93270ff46c8498f81d2071c4b3498b882610347058e0d012a230a4bfc97f1c023f943aa879d0c3a175c2ed8e0b09e63e224bfc42d03ce018c8cd80f71bf6070c2788df692b702a42ce8fe50eaa1e7438185d70bb6)) (q (ReplayFast.packedGroup 6 0x38242d081870ba638341b38e07006a03dc0318703057a0ac47028e031cea20646fb89b90e9e37e240cd0850eaa1ec424f92d08f27174c74147039bfe084414f8271084a52ec89a90a10e05174e0c38dff1c2600d407b806301de38242178e651c020a7c10885d301ae42840ed870383b207546fb8e111c0a37e43c9849d10de21ac2eb85950da6193a2e9c1871bfe384c15e82b11c0a380c076865f10ce3e14842438b8562099a0c3c18706cf0ebc7078e13075a0e8c70680ef1c11061e7098dff1c2a16741538367030e0e2c70789cb04c6380c35c85d310323f6c3d98fc3048a395c702896d0bae1c0a1c5ce1307620ea4706838b1c11061e7038e131bfe16741b380f70cae19647068e0304c637f435f8fd50eaa1ec440f86dd1c1e061c6d28e11074e107470483411b4d1b7635c85d086cf37fc70980f706ce385436e8e031cd63e2c7ec8dfd00921afc4cf86571d5e3a0e1d38e0c9cd7384c2ce82a702b2061c7078e6b04911b76709859d054e19645018e0f0d721b7412449cb9bfa1afc4cf43679bfe384c4e58e031406383c1b38e091cca380473a91b107461afc2c98c349ceb084414c8e1302b2090c735c7510f0640321b3ce131406383c14c80ef0b4238341d68e0706ce05f46fb849f1f810d9e7098a031c1e03bc70683ad1c0e0d042d0829901ee3f648d880331bfa1afc10683669407384c0c383b1236238341d48dfd0f5238224e5c33905f2075c0be90e9010517567098e6b01ee280c7ec81871c1e020c6fb82b903b2018c01a85d501ae3824204849f01de383489a89cb1c221eb40e88f7d1ccd280e15c81d901ee018c12f82611bfa380c70980350baa035c7048e75084a38343d4c7a901de280a73ac03500c638541c5859b0cb2383489a83b1083e38447078e0b0d72126c3eb93930ba539ae15c81d900c6006402380491bfa381c73582611c06384c2ea8e0906821ea47068e6da976385432c89ce9cd7384c15c801d05e237dc12d859500c603dc0ec801901ae10240248e07008e37f42ea8e090f520d04706838f226a1eb41d88e111efa383c0e88e668bab018c07b81d9006a0ae406b84211c1a10bc70a8657085a384420483391c0603b472e86b90a6610fc3e4881b0baa44642ca876907461afa734c3a51c1918560e7829b07523654072905d02c637fc7fa87990ede0c8c16386d30ca23d34700808b0e42102430a8e15057616dc3264e67893e059c0a64e65885e03dc031809324620adc70280d721420a940ed81d51bee38448c88e5f0e4a3f2c9658f8d1bf9397e88a8e5d8752383a72dc0350b42167470490b91c29395e05582489c9b0c2c0cf4de1839e01747249003202e40746f04e498012002c9354e3b857226846ff4e25852a0ab46ff821110df091439192588e8f196c9924279838638ea117ce391bed083e04585b71c12018470980d9018602fc06080bb041e365407d80f71bb638346fd8e03081a197c14b828720220b143b887cf1b3a22ec707420f841e089c2db8e091c26165406c80c3007201c489e86ff0e021c1c705875710de1d1c3b78e03052e0a1c13c822f058a175c35f865f069638341fe83dc90df0404706886f081a104470485b71c2921be07e8dfb0202383406c80c3017e00e42ca808b1c4a382489c89f10e0a1d0443780b305420a8c7028e1505e237dc0ae84a51c221b8c836852c9c7f0464a44486f80b621bc4008e3b9bee071471cc2f11c09389607e8dfb0202383401c89f10b2a089c37f87070e123f6c40e87cf1c4a37fc2db8e151c26195c2e792f70d7e38c61d08e0e9c4b083c9284e218202383471280d901f2365407e8dfb1c4237fc04580c31c62382443782a11c0a38ce17582f3284138c607e8dfb01f236540ae81c30116016c0808e0d01b2030c05f8847094a416470886ff0e12406440087cf1b820a8c7028e1521a21b8c328907f0a593896205840d1c47382c4d18e089c43070c14f905c9c3b1c741788df702c605326f4ce130cbe0b0421a81eb020601f403f83a91c1e05cc6f44e1b881e41924afc0d91c1a469407d83a51bf63654707817120c1187679f861d0822383230ec29d0a623cfc706865b087e257c30e4e1989fa14ba6f7d05d1bfd37b607b8dfb01f6383407c8e0300fa01fc1d48e131c1e197c0b08de98ce628d26f3c5d705013796008801302921c8c1224de38f5a1ebc7be8fcb0292378600782449bbf00d47094ddd8b42384a6edc06301f2035a4e0c2f1138237da6ecc0891b9d375e03580fd03120bb40c9815901b237541d08e09068e37426eac1011c1a03f46fd80d9018602fc70391ad209a1bfc384879f0f9e4ae421d84e10a6214dc2938e109ba7071414d88009ba30e3c84590608f2b0bc470282bb05de0bdc176815102a6019404a842b01ae03643ca8e0f02fe37ec6e889ed93da38026e8c1c501160a8405c87972156373e0d18df89b9317ac1404dc181160a84801479581b202540ac8da90e0a1e0c8068e1285db054c0328159081236d46ca87951b920bb47048413083637047058e151bfe025415d80d685db01946da87951b923654056840902a6056417689a3219a0e747058e070052105c82680d71c2a1bfc15d82b71fb637fc6dcd0851c010bb60328db50f2a064c4a18e0d1b2a02b40a981591b72385420b841d1c16384404a82ed226a09646ff4db98b2a) (q (ReplayFast.packedGroup 6 0x372c0814793843638041098dfd005e009c01182a31c2a1cec7b58e11094a38243c0c5b70e8b10bc1ce473b8546385414b8e03041e388239bc0350e6e381439d8e01016e02ac14a810120362134212841f1c123854705859b068e167c6ca873f85e237dc0b18dd08b3f086c2cf861a8e6f0a6c15487368e770a5c15187379c063854080842520351cce2cd82a913f644b400683471c0e1bd470589690a511ca62d0913a8d8710a4708461b9bee020c6fd827901f209841568e13006a019c12d85950d62186c7ec8159031a4c2c1d883a91c0e38347048341081a0e3c3d68f7d1fba05340a38df9094a0414708803103c215a4a638dda8c37384c023804918fa012402386bf1bee020c6fd826102be01e4517459f84c20eb408082ad1c2600d417b859f04b6186c02386bf18fa0c4c5d486b9060a383c0c08a2e8c370984156825b05ee040403383a71fb2054c0a88ddb006210942b485ba8b3f384c00e821f04263f6435f858f0302383c36186b917510fa607e90a08613103401c89f10e121f3c383881d0dfe1ecc3d380e70612385432b859b13f610fc21e85cf22723fe41a086071c160fe421487bd1c222084283861b0c420a8c8a6430981a6103401c89f10e121f3c37f87290f4e039c21584311c1638447fc87d709361294250859f0b32383c6fb8733087a21a41f48dfb02fe0c22399c0d3007227c438287410dfe1ca432e830902fe1b746fd43099b0e055c4dc810505e237e492d8e0506123d4236ec0e702de5362350c06705de1a5c1a7811b1e6e11da2eac41101d614e42ea87450f9e10fc30ac6571c25175607585392519174e04189270cae380c07c857900924c2c7ec45799c0e0d044e744a384c224d4701410d83ea38140868e150477166c709410d8b2a08ec6ff8143021a380c1308ddf2652475c00e821f1071043620684a3010637ec07581c300c2018c4e6810d1c021f2c0498f6b094f3844709853715fd128e2ca823b1bfe020c6fd80eb0386018407c8e03139a380403f91d6847737741068247021a1d420fac3b11c1a052e03080831bf6070c0af840d01d6052c6ff8389021a1eb411d87251fda1e643c2873f1b820c1c0fb81f51c0214dc10d82b30376022405c829b0552380c70a8261265216d4140859524ba0d9e705831f868e0e3a0ddc1bb0e663cec3c39153063a0c7c154927e8477020c6fd81c300c205340a384a50012464470880b90122078414d82a91c06385407c909c821b020c6fd80eb081a057c0e18d871efa1d040a681471fba07d425384a3002204340dd87370e7620cc3688e130b3215e432e89988297083415282430ea240747be90030012051a077c2610679020e1b38187010609442e98e091c26097c6fe87a91c1a0984701803500c6381c1a080ef1bee075c73640ef830e020c12f8dfd1c0e174c7048e1300c61ea470680350baa38140a583b11c1d020e7098a031c1e1ae42e98e0901de38341d68e07030e1754702803500c608ec6fe86bf029637dc04182f7003a1b0c5d48c7d26522ebc2cd8e148297073c24f8e6702961c9c70187b1055a236489a8e108477174c7048e131406383c0778e0d075a381c1a081870baa38140238213010608ec6fb8573039e399c3928727103a1ec436e89fb0b2a4ca470a45d3830e384c01a80f70ba6075c1b38e070c2a380c13082ad2036280c42684271c1e10041f38f248c2b03dc7098035030e174c35083670baa381416087930f0218523c9ce131c2a196414d82c11c0e10242168421084e3844706866f1c1610041f381d3011a258c3a34781830e075c709803501ee018c12880d68d430aeca6b46158ba6061c7098a030106383c17b801d074e1ae436190c31c1a19bc70a8657176d174e7098df70ba638446d2842d1c1e207c0c3806301ee076c709803501ae0aec70a901b1c060a542ea8e050f021dac3be879103b6073c1918c6f0da638342a3852c8ba7061c2ea8e051bee073c2e98e1505521b5435086150efa1e4419146a19bee174c3cd8595030e17547028e150daa14040e78a031c1e12743c986a10fe61f8a350c18723ae38042e98e15083a175470286d51c261fd44338421084e383470586570d41219e3fa8799030e475c700808b0ba6385420e85d51c0a1b5415481cf00ba384c01a80f72036380c32c906b0c3e09d4a188e828ba7061c21785d30e4a1e1430a8355218518560c385d51c0a384c1308e030c2a383c40fc16720191e6e0c385d51c0a37dc0e78e131c2a0aa436a841d103e0984701865906461e6c310481f9c2a10740c385d51c0a1b5415485011bee073c7098a031c1e12743c9881f0842383432b8914903f10740c385d51c0a1b541548e13006a03dc80d8e030cb2188441887f10fc746f47414793830e175406880d306aa096c2dc86eb1715174e0c38e13006a03dc03182bb085e035c0ea91911cbd061e2e98e0f030e1c0e1d48e08830f174c7078da51c220ebc70381871bfe384c01a80f700c616841a08419071e1ebc7ff8fcb0f923f9470082b70e0637dc0eb90a1297610ac7068e0b0fc6380c076865f0eed1c0e6ff8e130b42174c70783af1c0e0d046d28e1108320e3c3d78fcb0f5a3df4123800f0d11174e0c38dff1c2600d407b806306ce381c2e98e0d084a1e4c70483410e06380491882b71c0a44d470884191f511c0e6ff8e130f26) (ReplayFast.packedGroup 6 0x17449be83688fc703441404733815a170c70884191c121ccc37f9061074a24522e1c0231bfe06fc0f281e703b637dc2e18e048f7b02dc0118dff0b420922399cfdb016e008c6ff87330b2a09223d4cdc91c151cce05680231bfe06fc3d48e050e6638440f281db1bee170e2e18dfa8f53079c7088733882a04364d18e0a804704340118dfb0106075c4638d948047043401181eb0e663654130815f1bee078c19e473382de04322eac0e901ca174e6fd80831b290d560df81e303be079c6fb9191253238420b9c29d0fe50436011810d1b2a05cc12e8e0301ca43c4011817304ba1c740fa893882e704346ca8dfd007201cc37f871d02ca381408680231bfa05cc7018e13139a38446ca803904a6093406980d10f221e9c38e81f51bf6038c3d492b51bee1c140ee82ef05ee054c3a087831bf2508436e900d060e42ac7048e0d1c1e380420c8733050238541d589cf22b219a435f94be83eb075c0ea818b9bee3f746fc4173821a365401c80e5209e1bfc38e8165029a38120b2c1d903c6077c6fd87bd1bed0536072829b1ca60a1c494410d8046020c1308938819737f47ee87250f0a403470783a907620ebc7048e0d1c0e1afc1a0810d03e9008e05f80d10046078c0f281d71c0a38446fd80cb1b2a054c7ec801d04b605344b492391c2a1b5451c414d8b2a02fc7ec80491c0e011c6c381731c1e0ec41d48e0d1c12384c63e840d0a6e0d0435f8b9713322e04265865d27162dc2065c02303ae37ec0b780cb0046075c6fd80e3209e1c143a087830046075c6fd81e51c2206fc0a98a29060e07dc2839239293d032e01180d10196031401c803b1bfa381c109825b0d620bbc0aa8db08047008c0a68e09140605920a6ce13010637ec0c58e151bee06fc06983550c36380c074829d0cb2057c2ea814d058e1dbc39241659c26020c6fd818b1c2a37dc0df841b02ca186c70180e9053a17543f141658316385405f801d04263f644cf83b10ba63832011cdf7037e365446c883301c6008c70789cb02ca31be7be870520c1062e6fb818b12d2280c54ec1631b29280e6fb80830a6b057c6fd41f58cbe10344cc418b9bee02fc00e821f0426062c7ec8159133e0ebc0fa8e130b1e1afc5c0418b9bee36545018d951bee07ac0ae80231c1e062c29a4a0382c620ca4fac40f11b920ce6fd81d91c0a076c70881d51bf220cc4b48e151fba1c943cc9048906737ec0ec8e0503aa37e410d8e01061607ec51140239b2a038c0ae89f51c2a25a41098dfd0072413c37f871d106606fc0ef8023232205224facd9502ba038c0df886713ea000400180391fce37f414e82a31c0646cc70049f582ba038c0df89f5209e00248e949f591b2016c0df80e320f63f7c6fc82a903be38124e5cd951c1e245424e8e11139a384a2eac15f03ea383c24f8e09074e22fc70685d51c2907d60a180d1075238242528e1103ce3814a5681f51bfa084c3b4896926fd267e041818c93170b64701496981a2096c70990c31c1216540df80bf1316267c4e58d95139a384420c89cf1bee12944b449cf8832075c6fd80e3225a4184703870507561d0436e8e0c939b07940f381db1bee1ea46fd49cb9c263f641d7804718fa1afc517499f9c26054c6fb89cb094a38440f381db1bf6267c3d449cb81a2054c6fb825b0b2a06fc0a687271efa1ec438289cb1b2a01cc00383909397054c4cfc61b1291262e068825b218638242ca81bf1c1e262c0a98df7093e05343938f7d0f621c141c892d10726001c703840d00e638341d68d949317430c70480d104b6384c7078595017e262c4cf8e1103ca076c6fb8dfb0f52127c45e8fd90e4e01243d892d11c0d267e8618e09093628a24c5ce0f03c6079c6fb8e11093a28a229acd95037e084c6fe80390a6a38140ec81e303be079c6fd8df723223844071849d209e3f440a445358436380429a8dfb03aa524c6fc4535862e36541098dfd0072038c82787050e8214d47088e1303ca1ea46fb4535837e14d40fb4969829a258e39387b11071256e0eb81731bf5255e3f887ac922b383c8d3817103ae37ea46cc16f1bf6075c463c1631bed219e20d84111cd2382241cc4a5072520ce3d48e12903f10741308e131c060a7432c80e9219e495a3f1d12b13ea022c0068e01072a16548eb47a98f5238546ca80e3037e1f8c6fe803920f6413c6fc86ff0e02078438e87a31c22231c0a384a5093a00447048e0f0b6e0e844d183a51c0e382c1b28e0c8fc71ea470a8d9501c6381440f8e090fc6418470886ff03c21c743ded0631bf11ea66ca80e30f7a37e40f087a91c0a384436a80e3037e2a747fa481f83d616dc8e8833c8fc7038c0df80bf01a2129420c806f108e0aa414d8e0d1c2a380c334825d05b11ef63d487e31c12106c3de47e382161ea43de84110fc638323f9c659058d1f8e0df8d9523aa1f2e1cf8e068f7b042c04481bf1fcd1ea606980bf0196365405582a305520a747008e051c0648c40f181df1bf637dc6fc815d236637f401c907a8f370e84703450980d200d406b919b05720abc7008dff1c06022c1088e5b01ca256c805420f854e10242168421084e18847088e0d1c16039c4ab8509087d008e10d8e01042637f401380230f3616dc107898b1c111e6e10d8e01042637f4017802700461d1470484a5093e384470784311ed61b8c0f38e212396)))) (q (q (ReplayFast.packedGroup 6 0x1d543e7879d041d173e15384a50b4a21ba2e1c05d00be36446fb45b38822106c20b8e0d1c12382c04a884c8a2737ec06c815d0386003c26484dd98de051a264c105034646420ddc00f1c2600d40dd82d120350da61508e00837710bc1848e0880231c143c187410dfe1e440e7815d22421b740dd83068013073c02e835502ba0da41c886ff20321e9c38e8147001200441b28e15117e382420688371b821654220d1d71c010e461aa904e86d3073c02e83550002001c0018039028e37f43938fed23a21ec42ca88371c1216dc70a836588220aa480141f59c1208ec7048341081a0e3c7ff87c90c2a21a20f1ce071c120d042068061012a0d54007842903c638540fa8dfb2992018c07c8ddb20363fac1578dff1c0238142d281c529c237020face09081a0d54007808301fa365480d8dff0b4a0a9c37741e3885210d400782b1037f376c1db418b8f62381c29c835503163824030840d11760d0487a86510cb60e3c24d8e150b2a384496690d11c02381404581c51ba61cf484d418b8a7201d4708840f15fe384a03ac351084e01a429c84b306aa10d40078e13077a197c57f844108220f9470a93611eaa01d42778dfd0e8a16cc31d8f7101ae01fc87e417186aa10d470583e7081610ea03ac1eb086a01a41608e13006a05c44ac807482e3384c01a822700d20e8c70386bf02e238146f48f6a82e3197c29c8355086a4bd43b5877110361f3c2e784410b2a268c1f340759b2a05c403a4187885e003c1588ddf1bb505961aa8dff1c1208343af87550f9e020c6fd861511750586158901e82931d547ed87b10dfe0e3c0038072821b384c1848dfc815f003c14a829d1bb6380a011cfcb1fc9003e0c58e0d06aa003c2078e110046170c6ca402383ea382472e818b1c1a003c2078e1103ca37dc0ed8dfb03c246441aa853902c22742007c18b1c1a0d540118dff037e361c08681871bf605946ca80af001e38140f181df03ce37dc8c88e110a6e057c1b28e0f093a1c540a482a70e4e1f3c3f287f710d210ec26491bd0c0620ac34d945486cb05946ca81f50e05003e0c58e0d06aa04340b28d95015e061c6fd81f51c12008c6ff805f037e0a9405c8741001e37dc0f28e110a6e07dc1d4895b1c1d003e0118dff00be062c7068355015e06fc1529003203a07d47048245001e0ea47f381dd82c2383a057c18b1c1a0d540fa8e09004637fc04480af1bf207740ef81e11bee38147088de1093a39720b2c1871bf6062c706835502ca022400080091bf207740ef8df71c0a057496a911e82cb062c7068355021a008c6ff81bf02ca1c420ecc75b20c1061e0c58e0d06aa008c6ff81bf030e075c0ec8d951bee4cb4702435581ce03ac2e9410d8b2a07d4704818b1c1a0d546ca80831bf60e8c1d48e131c0e383c29c810d03ea38244d1818b1c1a008c6ff805f037e034470583e7068610ec3e487c70f8a1e943da880106ca0f1414f8dfd0bae4544700435586aa008c6ff8165854a38141b48c6f02c90d562ca83551c1e24542e880010ec50d560fa8e09037e0e84703803b11ba0436046810c83eb062c70680231bfe10340fa8df703c6075c7028dfb054a03ac1aa8d951bba1bba1aac18b1c1a10340fa8df703ba37e404481bf004637fc02f81d71bf603ac0f18e05054a02e43f890031ffe079470880d301a2386c32884dd1c1e126c8de8393238a1b4c2ca864d1c2907d60c58e0d081a008c6ff805f037e07d470783551bf603ac1c884a51c22079c0f08e051bf24644152808920063f9c7ff815d1b2a13761d78e132182381a1c8c18b1c1a0d546fd80eb081a0e4470281df1bf213740af91c289bb1aa40c58e0d06aa37ec1c88e0503ce384429b840d01d6211c6ca81f51c1e008c6ff81bf01a60a9c14f8e151c020ebc1c98e070f5a3ffc3f887c90a2610ec21f86d307ce194426e46a9804637746ff4391831638341aa8dfb081a03ac0118dff054a37746f043558316383420680231bfe061c0ea81db03b236546fc8e111c0a039c252885c83eb062c706840d004637fc24f81f51bf6061c0ea81d91b2a37e470280e710b907d60c58e0d037e03ac29c81612056058445e418b83ea384c0c58d95004637fc1c88df703c638141aa8fc287231aa40c58d95010607d41c88e031c26008c6ff8143031a3e2c6fe820d06aa091a354c18b076236520fac7550f62384c0c58d95004637fc1d883a7075a383c7048e070b424b4424d849f03ea38421c8ce13031636540418dfb004637fc0df829901d20ec41d383ad1c1e382470385a10682265c3de84190eaa38443d881e50722127c6fb43558b4225ba0fac1e51bed062e70980231bfe062c0718dfb03ae07540ec8df71bf2381446c81f520623df400286a883171ccc0118dff037e062c70485a1132e0a94702836918de0d520c5c8d903150da60ec81e31bf605746fb418b86d2382c04685c31c221ccc2e88e0f031641343cd418b811a008c6ff86ff20321c748df8e0503c6077c0c545d1804637fc2e18e1120c21bfc80c871d237e38140f181df1bee37e424e91910d810da60118dff0e6606fc1d2839f122a381c830803b0e021c1c3d1881d0ba238543b1829f0532380470185eb06d244a23b1c915004637fc02f81bf1fbe02246fc81dd12751746153876286d316541cf8e07074a383c9b083e508964cf43f182150d7e) (q (ReplayFast.packedGroup 6 0x37ec218842d0106385470492ed1b290c7e20486eb1bfe017c08b8df90112001c38c871b0fea1eec2888e15063e109c20f8e091c1a1db42eb91251c251db601582808c2b10241c7431f822e37e4044800708121bac6ff805f0e361eec288802b0502382c70a84090112001c02f871b0f76400c80c8fff0bae14d42718e11085a38242d2831e8a6b10241e483470686382470383a30742365430a90608a231024015842f086210ac7048e111c16138c1a38534833b1bac6ff805f022e37e40448007020a00ac0e5819d0e021db439787ab081210bc218842b0e3638247088e0b0f76138c92d8347061614441e447ab8eda1cbc0ce8701022e37e40e586eb1bfe022408d8119000e00ac00787ab0b2a444c70487db1c020a043dc85d70bd63844705841909c626ca3edc1cb000e04140168211061626bc7f2819f08261d342708e0b1ff60f8c2eb827a8f730a042f485eb0d2e13f43f247ab804a008400780d70eda1cbc0ce8701022e37e40e586eb1bfe046c08c8105005a00ac3cd87db0f56382c3dc82811ede38042708e4c8f5700b40ce87db0e8a382438081171bf2022400381cb0dd637fc02f811902360094010800f01ae1e6c38d87bb0eda1e5c01583470f560a043278e010da60c923d5c05f001e175c1e484e10fca1a5c2f487aa8fcb1b7c29747db833a1c0408b8df90112001c0e586eb1bfe017c016811902360094010800f01ae1e6c38d87bb0eda1cbc082802b1c221f6c70584e324b60c2c70082810bae1f8e1e483470f491f6e6fc87b90f8f13e41f147b980be175c2f587ab9fae38023cdc79b1c2210643d2c7451c111e6e00787451c121034706879b0826382a3cdc7a508aa1174a0486270a591db60ce8701022e37e40e586eb1bfe017c044811b0232001c05c876d081a102c7048e0b2226268a3b6c1190236067438281171bf2072c04480070dd637fc02f870101720094010800f0812035c3cd8e110eda1d440158e0d212a380c163865112be38242098e0b0f4a16547f28dc91c011e96324864d0bce1b7c34b479b881e10644af8e088e030084012800f01b20d5406b84251c19067608b8df903961bac6ff8007020a0084012802b001e385438080d906aa035c70684210846107c7048e111c16169436a84e30f36126c707819d10621ee431188610a23175c1408e00833b0d5470684231c22107c70584e3015a1cbc3f8819d0a2214c40f992ef1bf51e6e8e389570f551c0670a8701022e37e4044800703961bac6ff805f0eba1c643fa8fcb0f3638443d287bd8b3a384a3d2c6d50dd637fc003802b0c46175c14087a39fca38023cdc6eb1bfe017c08b8df90112001c0e5875d20063ffc38c8fcb005a439470487638b4a43aa3aec41b082e388a380c6b10b2a385408b8df903961bac6ff805f02360464003802b0d2e159c1408e0104220c2c380827b0bb6382c4d78733805a0084012800f081210441ee90791c191c060448007020a1d747fd872f0e26067c20d841709c238247c48e0a8dd7045c6fc80890236046400382f705e21a5c70281cb0e02382403086eb04a61aa42b38e150dda106c700830b0e661d6e38c873d8f3242aa399c6ed1c020084012800f01b20d5406b8e0d083e382c2ed8b548dd71c0470482f11c0a0bdc08b8df902360084012800f0e6603641aa80d71c1a107c21284231c1613fc70a8e110dd6138c36a823b1a751cce3808e0900c2045c6fc82f11c0a072c08c811b05ee1a5c04480070e66385439e8e0d081a1c643cc802b215638042f48ebc8e7b045c6fc82f11c0a1c0470487331c2a0084012800f2976109406b810115d91cce03081cb0112001c015841b0e321e64855827f1c01128e20d84a31b2a08ec37a4701822e37e41788e050396046408d82f70d2e0224003802d0b621d144d1839d1c2a382c2048421085a383470884ff0dd60d5427186d5137a41122dcc5b10b721a5a29acde7079113763b78172853f003c3448147029e384424f852d1c1e151429a40cb9c1a469407d8dfb1b2a057483040078e6638543808e09000e0a7c05b8105001e0b8406585950c6e18e4354811b08ea37dc2978e1112c61a22065c2e10e663854003829f016602ac14a81050056096c39e8e03052e0a6c7008e050bd20bc417986971bee047c6fc84dd1b2a020c12f8dfb1c26057c06544dd82c6137239ec00f23a209846fe8d951c2606ec39b8e0c8e671c047048007053e02dc055829500561834154829d1c0a380c3998e0b068e0bc46fb912f04b609846ca8e1302c6166c6e84733800e0a8c70085ed053a380c1548e050c1a1c0414f80ab052a00ac17082f105e61a5c6fb811f1bf216ec12d91d104c237f46ca803902c641ea380c29f00561c0470287031c2a0a8c3d08e008e0700b43c04701853e00b415487811c29001e14f80071c2a0a8c360c6ed1c010da6360814e800f0414003842f086210ac7048e111c160da46fb84a50d121b067bf87d686d30a7c08d82f705e2381494583688543216c6fb4007853e02dc0558295005a006c01080250056003c06b82811c020a5c1508e031c0a376c07e8d951bf61b042ca85af0b6e3824a4682f10e7e05bc08f8df7000e41ec6fc46c18c920b5412d46a98b5e52aa14fcdff054a381414f8ea31c0118560ba8e0e8ba3104421a8e0b07ce05c42ed83430fb5083e2ce82a7048a) (ReplayFast.packedGroup 6 0x1f3c24e8e0f0742381c70986570eed033607281191efa1c140b88d95031637fc0668e03033a469c1d091331c0d06762ea9060819b003c06682ad0b6606720c5c1711b2a04647be87050e4a3f2c00381cd063e380c05680cc82e3046439387cf004a020c1d383a3075237ec7068e071c1e14e40b8818b1c0603340c389ee863f001c0ccc19900e107368988199800a090a08cc0e51bee00b4007831f1c0a046405480b503a2070c0e48e111bf637e4041811d023e36540e68dff073a0c8488991a503323852190c0cd1c06001c016800f073a165488982491c2a1d5432d87cf0f3a10fc310853120d104660728df7020a051c08c8a9c863f03946fb8007020a00b401081cf028e0e742ca81191b2a469c0ae83a1074a37ec7038e0d1c26250c01d8355019a07747018dff0cbe16dc46e866f04a624020eec9511fd1046604183a903ba37ea066c0e51bee01740038105005a033415882ad055e0aac70a8dff1c0a38040e7808b0232400c1aa8e0d074a384c2ce8fe51f960e9c3928d95234e447a0f9c7231fc903360728df7000e04140108025001e035c6ed80d901fa36546fd815d0386051c7f38f7d000203320e6c0e51bee00b40e881c3039238446fd8df9226e047418f419d8e06385208cd01d21963f9208bc73d0e61039601681cd1c2a04643d280e5039a385415d8dff056e380484280e5039a385415d8dff00be045c6fc82bd1c0a0adc700830b04220ac470185d5033a03540448007020a00b43a6901d1ff61cac801827b033e104c2eb81f2823303940e68e15057637fc15b8e0104220ac470185d5057a381406a81171bf2046c08c80070b2a444c70487db0ea609120e6c0e5039a380c15582ad1c0237fc190874d08aa16547f2445586421d3407281cd1c060ab46ff82ab1c0211541258e0888ab039406a802d07390c8608b8df901ca073470182af1c0a0aac700830b055a37fc108819d01aa001c082802d1ff61cac13d819f0bae176c0f9c4e107c6382a0e6c0e501aa046c08c802d039a37fc0f98e09063f16e41ce41f3820a045c6fc80e5039a37fc15c8e0505663804185819d0baa022400381f31b2a016c20d80b90e5e067c270879705820c844fc86d30daa383419e8f571c2107ce07281cd1bfe0ae404193f4839b0734208886708361d747068e0f1c1216541cf83a71c0e3654709865922662c4438341cd80be17540ce81171bf2022400387190ede073470281f31b2a020c6fd92f5061b196470941f3833a045c6fc8089000e039406a802d03e638242d292b683e70e742ca8710839b17544b38e12833b039406a80c1022e37e40038021004a02a405a81cd0382072c7088dfb1c0a3dac04182b91c2a36546ff819d1eea38220cec00f0333142470940e58042009400786eb1bfe039406b80d9033238540f98e0b061a37ec07f83e91c0606744738e12833b0094010800f01ca035c1868dfb234a066470a83e91c06104406c819d1c0a1bac6ff81171bf2022418f8960861b07cc70581991c2a0094010800f01ca035c06c86eb063e0c3420e84110b661d743998e111c1a380c2b385d70c3a447483c845b23990c7e0cc8e150dd61ef46ff430d822e37e40e086eb1bfe066470a87bd0dd637fc08b8df90112001c0128021001e039406b80d91fd107ce0cc8e15004a008400780e501ae03643758dff022e37e4003841703e638242d2830d1bf607044cb430d81b20bd60418f751b2907ce0f986d30332385420b800f01ca067470286eb1bfe046c08c8007005a0e742ca86ad0d2e159c70989030c4220bc80e896d048907ce0f98e090332385420b83bf004a008400780e501ae03643758dff022e37e408d8007005a0e742ca831f1c3238420f9c1991c2a1bac6ff85a5094106660128021001e039406b80d9033a38143758dff00be045c6fc808902360464003802d03e6175c22a8e0b09c60bd43cd86970bd2380410890850e9a40747fd87b5200609ec0cc830c85eb067417a8e0489c7046408d819d1c0a07cc22a8e0b0b2a444c2508e0888ab179c17a869683e707cc0128021001e039406b80d9033a38143758dff02360464003802d207e192c2ca91130ca238242508e0b07ba0f9422a8e0d081a10f4858824889430094010800f01ca035c06c86eb1bfe045c6fc80070826265c0e08dfb01061bbc6ca431f811207347f441f3804a008400780e501ae03640ce8e050dd637fc02f81171bf2022408d8119000e00b401586e10dc61a5c70881cd03e6382c20a91c109c61c6c3b387bb061a0a0470089af0b2a19243288f95058e380a186c5d70ace1f8a0f9c5e70f8d03963758dff01ca0c7c700840900be045c6fc8089000e07cc704842d084e10bc7088e0b1c2a073427191470bb61c6c37f87bb0a6907ce3758dff01ca0c7c70082110812017c08b8df90112001c0828d8703e63854218842b1c22382c0e684e3068e02e4801871b1f8e1cbc7ff87bb0b46169c92d87d707920c3425085d91ea107ce1088409022e37e4003875f0b4a1d544d787b1039a185470883470852382a072c19d1c0a1bac08b811b06aa1c047068423083e13fc0f98d9501ca038c701876d867237ea0f9cdf906aa383420f8e0b0846384427184211c2a16fc0418dfb1bfe0d5470684211c12169458981f3088e34a218fc4090dd637fc08b8df9000e0c7c0e681c11c22))) (q (ReplayFast.packedGroup 6 0x2340538e011c1610a427983e301ae515c2f69342817300046ff81f31c22045c6fc80cd1c1200b400780d50172022c0468e011c160adc27983e31c2a14bc2f685a52686029a05cc0011bfe03946fb805d000e400c80e80b91c2a0adc6dc40b9819a382400385a5049100060f98e1100020acc70082bb1c2a022c00382ad1c0617540728df700ba0ae470281cf0e361eec03787190f32035400781cf094214ba037c1171bf2033470484e109e62184705400183e638440728df7000e04140108025001e08ec000806f1c2a0c7c21880d7202e070c0e78dfb1c0a1b8c103852c80df000403781f31c2208ec0668e0901ca37dc1908d95108e37ec05c859507261ec438480e51bee032e0b1906081730c846ca80cd1c120084012892323a204348db400180de07cc708823b022e37e40668e0901ca37dc003802b093e383c0008145017238541908d9502ba37ec2a280cb1c16023437b84a30b2a096a05cc0e51bee00040a281f31c2208ec08b8df9023a0334704805d000e041418f843101723df414f86e30d5e0bf2000c06f03e6384411d80e51bee001c08280011b2a020c6fd81c30642385418f8fe68643033470480e50056384c30d89271c0500060728df700de07cc708823b000e04140008fe70386073c49b424b88621b8c8e540cb8852534a000c1f31c22045c6fc802d001e02340008e0b209e10a427983db0e12149c1f287cf210101be0f98e110476045c6fc80cd1c1203946fb805d000e0084012800f1c1a44d42118dfb01ae070c07d8d9502ba01bc24f8e0f0a86149c2798e0b011a200437f80ca80df0334704800700dd08ee0108025001e03641aa80d7084638320f9c1f31bfe092c15c80e51bee07440668e09094a045c6fc811f023a001c082823b202e022c0468e011c161bb42f682f30d2d08ee0668e090e0208ea125c1f31bfe03347048021004a003c12580d906aa17547068e0302c20ab411dce1504760c82125ce05019a382408280e51bee1a247f681f31bfe074425281171bf2047402e8007202e370470082b3063e385417e86af0daa26a20f9c24b1c060334704838d1c2a16940f980e51bee07442528007020a0c84724901683e7033470480e51bee04141558e0103e61a221c6c24b1c0603946fb81d1019a38242528007020a0ac43809017063f00ac045808d0f523802125c0e51bee07440668e09094a001c08285d5049636540418dfb063e38541c6839582be1c521c6c02b011602347008e0b064b17ac75e431f8baa03946fb81d1019a382425280070b4a067a125c5d501ca37dc00381d120b9067e8a489910729045e1928e05004a092c70181170042003c2ea838d01ae0c7c6ff80e5019a38246fb83c9081a13940cf43c98496380c2ea849c864b092c1928e028497092c70a831f1bfe03946fb81c9000e009400782b10e020e346ed905d1b290e361258e1501ca37dc0e48089019a382402e8007081210ac218871b1c1638443d88347094a0e32192c1170baa092c70a831f1bfe03946fb81c901120334704805d000e0084012802b001e1154389871910ba0c943da8799094a380470885110502035c2eb85eb1c160d1c1e484e128ae1286369832288ab033470480e51bee0084012800f0812103406b8e0d01f6067e8d28d95108237ea08bc5d5049638540728df7039203347048105005a003c06a82bd056e3814700830b022e0c940cf8419082613847088e0b07c618fc297424b8496380c2ea84548497128406a80cd1c120c7c6ff85a501ca37dc0e48105001e0aac1578e011c0a0844712830b0b9e127c12584551c22383c3a683550e56383494f819e89430334704831f1bfe16941908455819a382420d80e51bee0724003808900ba1c6c3d887191f960c7c3b18dfe8643033470480e51bee04140108025001e03641aa80d71c1a108c20f8e1110b6382a18fc0cd1c1203946fb810500420094007831f01b20d542ea8e0d1c060ab480d8161212a107c70a8e111c16384c2cd885a863f0c8418f82b3057238041928e04863f115470a808901ca37dc0e4800700ba065418f832101723df40668e09020a00ac007825b05c2128c80b86890242383424f8e1108ea383c21185430a4d115604480e51bee0724003805d032a0c8405c8f7d1dc20334704810505c21a247088431053e1b8c17e4321819a38240728df70042009400784090836103470a8e0d057652ec06b80fb0a26365218fc195019a38240728021004a003c19082b908aa0c7c70182e1024211d424e84090836106406b8e151c221b8ca2b449d81ca37dc0e48089000e04147f3872102be174a18fc08901ca37dc0e48007032a0c8415c845500ba0334704831f1c1a103405c8f7d13821db218fc195019a03940108025001e04040b0831e88ab03340728701063d0c960728df701120724003805d0eb50c867028195019a38240728df700420094007831f05761c041908409081a035c70691a5019603ec6fd86ff1b2a1c74831432181ca03340ca831f05761c042ca8df703920224704805d000e041438c871b01721e643d88f7d0d123844218838f068e382c19086d3053d0c8619289ec863f3b8406785bb0d2204820c5c4211c1905c608e811f0b7104663b789c4819b03946fb805d000e04140668409085a109c210842f1c22382c7068e1503a202341aa871b202e) (q (ReplayFast.packedGroup 6 0x386c7088ded074602c4208840b1c2a382c7b580751c0a2c643e640b18532017c7ad400b8532384c04680b10016382c1a8842715fe1f2480e90cb04890e360418dfb001e14c429b8e11071a02340448e0b1bf210a42798526871b020c6fd85391c1e070c14c805f1c26197c2ea83a9058e38248548766864310ac1588dda863f37ec0e381c112390bd60418dfb000214dc29c8d9b1c210ad620690be8333020c6fd840d0862129a055ce091bfe0a641aa84091342385421584311c1638440558ddd132d02ae0e381d11bf637dc04180ab1b2a1f5c3d787b11f961c240cc429f9c06197c2ea842f084e3854705829f0426086c6fe90151c010a7e2138e0b011a10b4708842f1c2a1754000825b045e0a7c6ca80831bf6207c75a8df6845f07440e9822e853f016c046829d08121d1c46e91ad00660d247bd423b83763844207835523a237f401c823b085e109c70a8e0b1c26195c038870f0e12381c3e7843f0a6638c20ddc42d037608ee6ef816e837710b4701839d0692381c01d83511c161c3c32f8e1282df003c008901a80d7380c984816f04f207ac2ea806b00020bc417982eb037637dc0c4823b1b52220412988a08477003c37f871d0992051a0ddc16f04f207ac2ea806b00020bc417982eb1bee06247fa876f0f0a0c1c0dd8d991b5207ce37f871d039b3f7403741bb8baa27140cfc5cb1c25004607e8dfb02de040470680fd1bf609e48e88dfd00b60364000800f20c21c1480c8741002237dc1788e050dba376470883652082385417681bb1b821102008c0d9020238348e88dfd20c21bfc38e80fd1bf600e47108fdd1c0200440b0c21b0f4238120a7c49f05e237da0a4c299203240740e6411f886a17542d68e12823b37dc0e7893a822f15842c840e592aa3652071c2f1208e3812055c001001e126c0ab817f1c1d02a601a85d51c060d54706800f00d604144268e09015a02ac6fb88c701521294708909500ce37fc2d08149049102a64638df7006a175470183551c1a003c0358105109a382405680a90156038c708909500ce37fc2d08de51bc60e3a071c8c71bee00d42ea8e0306aa3834007806b020a213470480ad01c6033441c80670b4237fa071c7ad0f623df438480e5253502e601a85d51c060d54706800f00d604144268e0901c637ec05683391c0a045c05c8dfe822f16840a48fc2820b36542ea8e0306aa38340568001001e0ac415682ab1c2a37fc700859d1fca1d543d881051c1227ec0a4834102b2381c0ab83ab234d04166ca85d51c060ab46ff82b11c2a16741558e011fca3f6c37f83551c1a0414086815900e600ec3e5410d8002003c0ab41059bee175470182ad1bfe0ac470a859d055638047f28fdb0dfe1d447be82af1c0a058c88f80e5800601ca066c00f01b20d5470680350baa380c0b08e15109a035c704841f13f60d1c70540b9806a175470183551c1a02ac06c800f00ce0ab480d8161212a213420f8e151c22382470586d50b360d1c4fd87af0fea188c2eb85db1c02086c14040b7855a0bc46fb8163016e382412d8595001e0d0405c8e150b6644b4071876c81731654033800f1c2602e401a805d1c1902e61aa840d0e7d02de15682f11bee0bac12d86b10b2a019c000800f21860d4c2dc8e151c26186c2d9803512063654426803102c638340198355072241ec38387091bf220743e79119087a383c1f283a11c0e0f9c21384f507b501be8b58df880bb04040b040079b2a02b405a80b700ba377c00780070562425202ec0671bdd001e6fd8d951c06001c204800f0a26035a011c6e30a59001e15d88411bfd000601680cd1c12045c6fc811d023e0004204841b0832104c2068e151c22382c70684f307c60f6c2f386970dbe112c9594001804607cc708806f1c2a0c7c11d80b901ca37dc0038105000237ec0e18394800301bc70a81f31c2200046ff800700420094041832f1b2a380c02e87af0f623f2c38481cc80bb0334704806f1c2a07cc70880831b2a03946fb800700ba02e4011823b063e435c3eb87351c1501be01181f31c22033470480011bfe169411d80b901ca37dc003819f03860bd46fd4023817200046ff80cd1c1203946fb800700de008c0868e150b4a378470282af056a380c7008e3b1fca38343aa87b1238e23f470585291c0d008e05c80011bfe033470480e51bee041405485d51c060ac4155814f1c2a380439285a50045043605c80e51bee001c08282bd056e381470081cf211901be05c81f31c22045c6fc80e51bee001c08284f31c160234037810d1c2a0af470281cf202d043603781171bf207cc70884f31c16138405c80011bfe033470480e51bee001c2d28de1210638142ed82b51c0101be05c81f31c2203946fb81050152175470182b10556053c70a8e010e3e1ed403740b9800237fc0f98e11019a38240728df7001e127c70780b906aa175411d8e0d1c0603542a182b10556149c70a8e010b4a3f94942806e8173033470480e51bee127c70780011bfe07cc70880070172070c0e78dfb1c0a020c1258d951eea385205cc0cd1c1200046ff80b9021a385418f8ddd01ca37dc003805d200640747ff80011bfe03348758e08821b02e40008dff019a38240728df700ba001c2d2810d200605167ff901d21d504360668e09000237fc2d2860d03e6384408b8df9005a0084012800f0116) (ReplayFast.packedGroup 6 0x2b470a80350106018c007800b1c06197c706842501ae0af419e400b80be38240568e150016384c01a80831bf6018c007805d05620c8470680d71c160d542068431068e38441c781c70a6e1eb47ff87410f9207dc21d8159235a01247ec40b1815a38540058e13006a020c6fd8063001e0aec8eb93290ed209e4700801d1bfa02c406b8fd9084a0564706814b0ca2197c4c5414b810637ec0568e15084a38342188e110a6e0d542048d8b087d02c6045805f1c12018470980d901f203ec7018e0d052e0a1c206944c80bf02b470a81871c06017c07d8e0d010637a46fd40af80620d241a880b11c0d017e0568e15030e380c2178e13006a020c6fd8063001e035c14a82bb056e0af46ff8e011c0a084402f8595048a40743b592f50cbe3a0a02fc0831bf602b470a82bd1c0a071415b8e010116061c7018e13057637fc02f82950baa0e9c706865f25ea1d9c400840b1c160d443a240ad8016384c01a8063000202b42ca859d0b3637fc70491d71c020e9c70683550822195c0578dfd008e084c018833f06920d4470387eb1c1502be70980ad0b3638242ce8dff0b2a002c05780c115be096a057ce13001602b42ca859b1c120e9c706865708220d542ce8dff23ae38041518035010637ec00783a30752381c7078539087e17443e684270ede406c7018287058902b60578e0d015a382420d800b075a381c1a0838f0f5e3f2c0b08dff01f6018c007899d1c061e8c7f582ab029505860b280a7015a382420d8e13001602bc70683ad1c0e0d041c787b101f6018401a80831bf6003c8eb8e01054609e438d85d502c2380a0b2c0ad1c26183401a8063000216fc0b28047042600c42b4937e82cb183405685bf1c12106c709800b015e38341d68e0706820e3c7ff80fb00c2020c6fd8063001e31f40b2859f112e380c22485d50cb2240413c829d20050596709800b015e38341d686bf01f600d40078c3502c3406c156814b88920b62057c0af1c1e02b47048e13124e380c32b8355010637ec1d78e07056a07d47ff8e110f92078c05840af8296029c0568e091c26195c1aa841b00c200d40418dfb11761f243e78fff071e0e4c1a3849b093e382c7088df7063e10a4057871a829702b47048e13124e380c07c865706aa106c3068035010637ec00785bf2036052c70383af1c1e22ec3e48fff071e0e4c1a3849b0d86382a0a5c0ad1c1218342df8e13006a003c4938e0301f2406c32b8355010637ec15a81f51ffe38443e4842901631ddc70540ad815a0e6c0568e130842383432b80831bf610b47088537016235441d4854e8163183405684210cd502b67098035001e02b46ff80b11c0603e480d40b1815a37fc0418dfb016238440a58e05038a0e9c70684111c261964160860d00163834337890111fe27e20a5ce130cb20b04306800b006a020c6fd82b91186383433782790b8610440a540b19c2619641608035015e183400580831bf6018c007841d038e02c470282b901ae03ec2e18e0d0cde052e48089f88163107436a92f50c421ecc3b340ad9c2600d405780831bf602b470881c7016238140b08e030baa19640a592f482c302b470880831bf6071c20e8e13006a02bc031800f01f23fac70089af06aa3a0a058c41d1c2600d40418dfb001e263c70182af1bb502b67098035015e020c6fd800f015a02d40e281c11c0a37e4481897e815b384c01a80af015a380c2ea86590162052e02f8e13006a018c000876b0ece40748a382451faa382c1058dfd06a2011c01840ad9c2600d4031800f01f23fac6ed8e01055e38147f2874d0f6a0004007874f1bf23ed427084f31c16105c4da88628017052c1aa8e0d074e002c701800f1c2600d405682cb1bb502b6704800b1c06098c6fe82611bfe003c709803500c6052c1aa8e0d00ba38542ce8fd50eaa1ec4056841f06cd052e0058e0304c637f41308dff041a03e4709803500c6003c0a58ddb0812058415382a51c2a38140c383211cb63824705834724be0e3a0b0ce13006a003c0058e030296376c20482611bfe020c6fd81611c2a061c2188e091c2216840e3899682c3384c01a800f0016380c0a58ddb081209846ff805f04c637f40418dfb0b3a3f5480e81612006071c70884231b3a10b470681651c1d05867098dff0b3a183404680a71c16109c2df414b8016380c1308dff1c26020c6fd829505620abc1558e151c0a38042ce81c5135e104420d89728017002c70683a70016383407d85d51c2600d40418dfb00c600040078e090296058470a842501ae0aec15b82bd1bfe3804702808b0422071480584130832382c6d98e1082c338240058e0d1c2619640b083ad0af105860058e0d04be26746ff414b81f6384c01a8063001e16842cd8dff1c2a0aec80f400b810637ec0058dff071a37dc0e1815f02c2052c70441619c26197c2ea80831bf60e440fb87430ede271497a81611c010e460418dfb0a7239720a5c00b1bfe020c6fd838d1bee057c0e1825f1bfa1754709803500c6249c0a58e151c0a0e4429b8e1100fe3daa1c8c40d03ee50fc57f438d81020432005ce130cbe00040078299001637dc17a80b10ee21f3c57f81459b6a055a058c5d5058d01d614c840d0b422bfc0a287c880170a642ea8e13010637ec0e1800b1c1210347df400b871a397400580831bf6070c14c805f1c26197c2ea803500c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f6c84282430492380400285950126268c86680d71c16381c15b80231c29022e0058d95033a0032041c08b1c02024c03a80131c1201a400680031bfe0a640058d950baa016c007808320060234705842701ae0adc70a80a90b2a2542054c0031bfe1ef4053408b80ea00340018dff0532002c6ca85d500b6022c8018083801636540068003029237fa038c07500263824034800d000637fc14c800b1b2a175402d800f0842020c709803501ae0adc700808b0152400c80c80708153020c0098e0900d210840078e13006a035c15e8e05056e38040018dff039607146fc8dfb210a3f3c4a740839c2a00340018dff001636542ea81491c261dac0b9407580263824034800d000637fc14c800b1b2a1754007840900ea02a408e91a71c0a466c70080831c1a02bc70a839f1c0e00ec82786ff1c263f6c2ce8fe4815f02bc708800d000637fc14c85d50016365403a80a9023a38140098e0900d2377c7b540af801a000c6ff82990baa002c6ca80750152047470280131c1201a4007840f083a10547068e151c160af47f840a98026382473480838016365405a80131c1200340018dff0816382c08f89a280eb0004007807480e344cc3e540138002003c03880b5002601d6176815680e3000c6ff8ddd001a0a640058d950baa1bba02fc17f02ad004e00680031bfe002c072400380060aec70a800d0026383432d84110566380404582b91c0a0a5406380670baa002c6ca80751bfa084c49a8e0900be384412c81ba80bf002c6ca805b0002074c4fa880100661f1405740138006003415d8e15061a0a5415d8e150566380415c8e0500e203542ea805f00261d9c4e24013811617540058d9500b6003c3ab879f0f6620046e9861f03a6072c6fd86d3063638446fc85470a5609ec95984e100264bcc705405f857638541598e01001636542ea841b1c120e7c02f4071801636542ea85d70bb6382c4c98e07007601c4383876f061a271203ac039050e421a02fce072266046438340038006017c704400380063834033800f0842377c06b405f800638340338e13001a17540058d95001e00d406b84251c2a1374490400380ce00342ea82c10016365402d800f1c2600d432f80d70812017c14f8e09124e3854218842b1c22382c117808d000637dc178906f1c09000e25283690fae000c058405f9c26017c1cd8e0880bf16540058d95001a249c70a842b0c72382c7fc87af0ede434c360400d9c0600347094023886a0f9c387834313e2183c37f879f078900360058d95001e00d40068595004637fc033816f23a237f402f8e090b36385402e807480bf002c6ca823b0315008e0068035001e16742d08e151c120ac485b400d801a002c6ca802300ce01946fb82f902c6133444e402383f200360068e15006a002c6ca800f00be008c6ff405f80be003470a8035001e406c204839b1c12033c0418e0d083e108c39b8e0b1c22002c6ca834713f61eb43cb808d045e1bd407180a88107002c6ca803500020d540418dfd04261ac46d88e07056a00ec058c7b10e1227c202fc03500163654007805f1bfe05bc15691d11bfa02c40418e09109a08ec70640b180163654000800f015202e4056c15902ad02ae10e825a8107002c6ca8039227a382c20f80758612383202fc00d1c2a00d40058d95001e008e15380231fd6035c70081051fca3f6c37f805f1c12106c377405f80163654830807102b200ec0868e070742469a011c2a7006a002c6ca800f01aa102401186ef1c1221347068657041e084470091b3041a37f2011c0cd0f5e3f2c124400d806a002c6ca800f00ba0ac470680d706aa1024217842b1c12382c7fc87af1f96008c89e80391bfa47440068dfe8047003c01a805d1c1a002c6ca842b1c1610bc7048ff90f621c243d78fcb086238442048355001a37fc2da8071001636540008003007600e47038dfd042636c417782a0801b002c3948d94801702c42ca800d0046002c7014023801a02c42ca805f1c1202b470a8e13006a020c6fd80630002003c2ea80231c1a10941d680d71c0e0a5415d82b7057a37fc7008e050762022c10881c51c1e3f1c40c81451bed008e00680b10b2a017c70480ad1c2a384c01a8063001e103432f80ab0576035c21581991c161f241a394e0801b01d46ff8e1301f2380c07d8e0d0cbe017c704840d010637ec0068df705ea2bfc3e6876f25ea38e2006c0751bfe384c07c8e0301f6383432f805f1c12103406c80b10b2a01840418dfb00c600040e1802315fe1f243e687c51ffe1dbc1c782b507264bd400683471c0e38144008e0b00921e4c71a4023816202b470a80fb1c1a03e470180d90186165402f8e091c26020c6fd800f0a6214dc708814b0536008c702414b83861034030814b0f4e2004006838e8297197c807407580be382470980fb1c1a103407c8e0301b202c42ca80831bf60a640b080748163017c7048e13010637ec0588dff0b42052c06c80f901f6380c7068075053210340b0c2f52506265a0a5c05f1c12384c0588dff0b4202b470a8035010637ec031800f029602ac701805d05620c8470680d71c16103421883471c220e3c7ae8868815737fc02f80ad1c2a384c01a8063001e058406b8425015638320b0ce1300be38242d080ad1c2a020c6fd82b7057a38047028fe51f0a4bd20a5c05f1c12384c0588dff0b42) (ReplayFast.packedGroup 6 0x118c25487e1268d0a4e8b6844d0e160ddc2b28235009a101a143c5f923550a06097848484f71a5416f81a31d9d09e611688d084c7160c3bc81f48497092c6bc86171afd092e30886131ae909266be8d850c1e360a02dc08700b6036c94041c7838e07144364245a22e13ea121c24301ae148c19642438a42441a11dc0971e8e0a4a117c45709bd086e305882a842315848b6420f99921314549420d8bea17bc15b864c84174fbc33941f9a2863e620fac2dd05d107ce904889e83c70bf417f82b9015507761e087ed0bbd07662999330839f0c4c5fe41cd8c1208b44038775278e160a0e1c0110b79070634982e105be4da20ddc01d026d06a623683d524ee1252019c56100d6045c91a8215009a00ca0cfc6ad0a3a1904372419d9f5621c43c487e928860c420ccc1a30352078427b418b87e604bc0948a7a81e303c405141878d9a20aa0bac62725b905ce0be82f882df0c2c3ac416d883e0f6a0b2c27500e9058e424867d0b0103be07782f882c317843c5830e82bb04440ea8fb4829f14143fc414d99f6357a0a5c02f04fe0a1415b92b0829313048144145886e1982095c35907c1047e69c934b1a65047682890551eaa497208cd4bd277645cc9179400821b18ac879410586be4aa2080c383092903f62af941081eb19e433a917681cb094c2df40e3880e100c1a583e281b3080c89140cf825645da066c02d003e04da059d2ab016613142638cbc8197025403382bb26e902f6a3694788173025421491b48013002471e8e2d050e38da05bc129165d02ce95580b31a0d02d6225840681674aac2618cc6816302c479886591e2102c632b865b1e2902be69594251a8102b60568aa7150212d454840ad815a50ac53b40ad89824c12054cf810a590236346869505f9008e033802281170b742fd822d062a09d496f81b105d1022630590748107182c04b937080eb17e49fd40718d16460a037c1e70a5901ae1ea85f48067027c06080f51f260a02009ccfb0dad0046349868b05f500366dd816702ea05b2005c2bd237100260048f0505163ba2004c28d05123b8a003c21323a2097411b941d24650016322864d085617d2001c6b105f900060028df7001636540068dfb02ba001c00180d900020024701829b1c0a07cc830400980d637fc00380051bee000c05e80bb001636540008011001238140198e010e760a8c6fe8e15042609742da82eb002500ce0048e0500d637fc0028df7001636540068dfb02ba000c06c8001043645ac6fc907b006600e46fe825d0469002600181011c1a01ac0048dfe80d7001c00082a51c0a01bc0028df70006002c6ca800d1bf6057406c81d8801b001c00180fd1c060a6c702829d1c2a0a646ff80b3000a37dc0058d95001a382403586ff1c3a053c2528e0f04963842035c003001636540028df701b2032a006c0070536381414e8e15053237fc00180c30b6e38ca003c00d016a00146fb800301b2002c6ca80071bfe01ac07e8dfb02ba3f4a035c00d000e37fc0358435000602f40058943020501ae0028df70006002c6ca8e0d234a04046fd88411c05001e001800b1b2a001c70691a5020201ac6fd4007800e38240058d95081e10447088e150b6e06ea003c0051bee000c005840d0836106470691a51c2a001c7084013804602dc703400d801636540028df702c6003400986ff0e3a00146fb80010399004e00180d900162512007c05b20a50036702800d1bfe004c0448df90002003c0d14013800a37dc0e7800301b2002c6ca805b20063fb400980051bee000c0058d950002003c8d28dfb20c6373a009c0051bee073c0058d9500261c847014023842636c2009c0030013002c6ca80051bee03f40088dfb04a60022006c00504820be2002c00301b202f405d800b1b2a0004007815702b20bb40028e09001a380c0098dff05e20bdc1778e05053636a438287070f061dbc18382c7004637f41098db11c0e067c896402382b2002c0a68d94802700147048ddd001a380c14c800b1b2a00147048001001e055c176800301b21bba006c0051c120004007815705da056400180d9001636540068e0505e237fc83086ff1fb6377489d400d800a3824000800f02ae0bb40068dff1bba000c06c800b1b2a0a9407e8dfb038a0772006c00301fa37ec0e2800b1b2a04047068001001e055c0ac80d900b600442ca8dd71c1643643ca90191c2a37641b240058002003c0ab82ed02b2000c06c800b1b2a016c002805f0742381c0068e0d020641346ea86ff2032382c7ed89a3063e16540098e051f8637646ff83650f2a3852009c001001e055c002800b1b2a0bb40ac80030742017c00681031baa382c4d185951c0e036482686ff1fb60bc46ff908529a238048d98dfc801b0e94002c001001e055c001800b000a46940c940058002003c0ab8003001600340028e02801b002c21a8001001e055c00182c10402040a002c0fd0325000e0058d950002003c00680131c1201c47068083000610b42178e111c2a071c0e88dfb1bee001402f8e0f0a6623ea002c08300263824001842d1c2207446fb8001001e02b2001c08300e238340098e0900d2000c6ff800d0016365400780051bee073c0e481d11c0a37e4708919b01223dac7008e150cb63ee2002c0711c1a01d40098e0900d200340018dff0532002c6ca8001001e055c0ac808b0dfe)) (q (ReplayFast.packedGroup 6 0x16f431c863b060a2a7c0408da105a2035c194815307ad1d462fc8ba487f710d41fd45058a0a3fda3a3c6390c76035a187c6af24720c3c29186f70e35134628f84d08e8707c493a4741845a07d239fc2d10596035a39ec32b25ba017419e473b8c7e18f410080d68e6f3bec3734735a5b6035a399c11506cd1cc603182f88e5f11a4153472b820200c22efc1010e21106e8eb85f4865f0ce419741d18662530a083c1d1020e106a079c0f30145005e00b85de8c37005c30d40b3802e02ca2cec0170b39175600b85d482e3005c0b845d3802e174a2ebc0170bad15c600b8570871b005c1c6432f802e0cba20ac0170829082e00b820a8827005c209438f802e0e3a21fc017087d09ee00b827a8543005c1504243802e090a394c0172711070600b81c08173005c05c4727802e4aea086c01702191c9600b8db08e47005c478405d802e0172005c01700151c8600b948c8e3f005c8b9471d802e4a9a38dc01721651c6600b931c8e2b005ca5d4713802e45a208cc0170231114e00b84528e23005ca3f470f802e41e2384c01725e11c1e00b922e8e07005c7f54701802e451237fc01722691bf600b8f6a8def005c7ca46f5802e3db206bc01701ad1bbe00b8f3e8063005c01846eb802e3cda372c51913022a3427d46898d1215d42be920c868f0d7c1a386770cf22034954440d881a4c32371c465025a10749d746e18aba482236fc09f003e3dba274c19709d24c8c0fa46dd8a020a9a1f9c25307e51b1600b86af033643ec37246c1845a04bc13146a1812e065c8ff465987aa458c27d45c5a3da21d40dbc017202502868d4814480d30f548c684fb08ea068a033c36f091d019612b946280c738fc0ab4021826e124200bc017036e1b1200bc0170042018c09b86dd0dbe005c0108063026e019c032926306b2171403484b309221962034c06700ca1b0417c831701420b4c031806929421a8236fc0170042018c09b8063115a1b76050833b1b5d1b5628c86e48d83018c36089068d8719d433f86fc84d3118c8bb40a18d860c14134887f00c7498c03180a08d8709a448346c1860a21fa35fd2e5028a140430686e48d4322b445388b126722272031c4d900ca018c10281908cb3196444884b711150d1e30383468d134eb48ee465f8c0e155443c4659898a12fc4b544d7824604c20dbc4d7036d195e93e8691231918b625b92708b0315542e385808c4711b449242b7900a203c3c387650ef6022a110c5ef0bea0adc110462187024a5230fc3051489187626991a08c37044c245838c8c2b1594109858c8bdb50ec5f984b717c506b60d689c68213191c08441ad90f606cc0d68e16851f1d9414745eb812e00022f0c281025e10722efc2ef0baa1a822ecc4ef0852526a252c197284d106e25283688683132c24b40b39e6e1252030c34100c102b605980ac80c3018420d90008baf105424945d58d2e174e23a8473006117462608b7682e30e640b880308b9f12dc2608b7e8b8705e40878ff302ad16d62a881db0a9107de2b081f7041916ce0fa8c568b5b080c08145a78d8e1b3463a45a59e72357469084b519dd168e6a48d0d0a0e35ba2d0c6cd07c1167e25b94708b3b024c9744579a77e35322b8c56d0ade10522a7cadb0b922b522a3c063008a2a8a2a1c049070d0a260008e7f05123a1229cc829000114de6be8d850b8e35c2197c6e7065e1ba2124c24b049114d622884038ce6100c0798530834b069495f84908a63100c95683fe8a5714ac652860b183114ae304860717b9144ea1a8c190bfe35aa288c6090c0e2442105c4d908ae517c10585488a1311c409b44f5a3ea1a448c941a986ea06a2279c24d04d51396269919e89c7134c8b344e18c02488226ec601030d133621b86668993189498144a7a64e232c0948b04858700b400f813e83ef18ec897419d832e067209cc12f027106c6579812f188102660d8809881d303a41618ea503ed128e06d91ea89431284094944489432a040978a1c893f31542e58c52893b0c1455440b7816e2b0a22ac613028911068ae8571034510fe34982e126d110f65b0860116cd10ee6ae84c319dd10b66a98d59274e357a213c377006510862108aaf0bf62af2210c6010bf22ab220fca690c0229b220ed1ef05d10fae0ef915c81373ca47978e411be20fac04d441999f6350a20ac133026a00c2209c15121bd103630393a2854303fc150436583a60d92204c6a327210f461e894da851f17fc14743a9840a36da0e5c3a91f6102660e580988573134c15c40d988b2036202fc1d700bd0fce2b3911c8433086450443e78da651a21c9c6b307250f8e30493bc87c31a74a3a43c980c653121e2c2e129150f063649404875349a4a1943958bf627aa1c9c69b1b450e4616f93c4871f17bc2fa842f25cd0e360288fa486cf04dc09d8053229d0bde17b835286cb0aa482343598d1a4b4a1aac62f07364b1a1a8c44b281d0d1e1af84c110450cfe2308691267611f2196c61323d10a4e8cb82928643096c8e893f2863f0b5c9b643118c5a4b72187c52122190c3622d8309877a43341dd42f588c24c6c04642ed8c064862162c1db01510ae609a837d092505163018144856b154c2c042b386d6123a155c25104a61922153c19728b50a9621a91228547181442442a1884a002a14fc33b0a990a660ff854c852f1ac46f542958d46) (q (ReplayFast.packedGroup 6 0x64c0c88123026a04cc17b872f18c90bde01a824d05de00c41b582f707711cbe16e86cd04d6089c174938d183d1486195923925ba0cf439a84310562035a10cc4630a423192101c1390b9a086410185c1860a28d2101c1390b9a08643ae81390b9a086415c81390b9a086434f8203060a094c52f8ac50b82182452645c18a0e1ac40c38ff710e20c5c3aa840885730c145474219857204e42e68219170e04e42e68b9d0ede2ddc25d877117721b1c28385c10e5e2d5a2e0c6b1006a04d409987270eea0b7c12b80650e4a170423091128eeb00d409a813309a61bac15980308e5f134c272917d16ce2e4c303872e8ee34b74306863716ae2d1c5d98c150d9a155c8f2476f89761a7c09c85cd08c62d5c290c6cd0edd086601a86b104a602041358da10406148434980110432244c194839b01ca01741db42b98272173415c8ad88edf0b7434442b98272173415c875f860a286a3aec30515491c9634d86b1294216f41c4860d0952409493f44d188c61a22252c4a51a0a12fc55244a5898e12ec54742b984a61ac409c85cd006a190c58d8b0d04062cc429086910d261c9c00882ff05720c5c0a190931601080e1f9875c8017080c0054139894a1d4c35984d11d5a1db409c4353810200d4321826b0e4a00c41a983b88477182c11d44d1894a1d4c09c8035040a0abc3af819f833e13423afc4a50272081462f82af1a1a2c9401a8d6f040a136484c8653194634d4234850b0d8e0a9c3058c16894b172c25286b31d5a04e43b6875e819f118c067476d806a081426c80810322054c3a886ef23124e7489190e5072e43323a8c32705960a42252c139006a12940cf81d1065648e428f80d7040e13443ad873585a20cf2268c4d909a21bbc39a44a5827212945c0838d0ead129609c84a515a62eac3ad86c7006a081426c909916c2180c1578653171e11a428582a716a5194e2a8854b0a361bba157c32704b20abc19e44a582721db43b88c4f0ede4d4425284bf152e2974234850b032e194a252c775062e1d4418284a5152d1dd634f83d702860c1454b8a5d0a16065c9e747718d6204443b787710eee1dd23bcc30514f11dde25f84b714f11dd61828a5d14f20b7420e8227066a3aea3b8c2530d620f5c0088ccb09e2018c28d84f88edf0c1450b476d871a04e2329c2a70ca6409a1c6c6b104a6190c1028035286e148426c80810d2209ac1c681928ed3142c23482fb05fe0c5c0a190968ec70dac20a40d9a8ae0362157c6b1055d0446265916722fa0d9c08881130ace21d2157c2af0562070a321c2e12961165e16e869d08c6190c0a181890246227c3e88f3b0a1a165c93f46438d8e5164256859721591906321864101ad1d6e1828a2e8eaf0c1454447558c1a070a3a8c30514b918e69da90c882c3141c0b045218102368416582530c7219720f9c603234505864758755105504e609c81f302c22e8c5698751172e2d4c366885f0fce21243ef86b10d6a1ae401a875b04b22e043ab89e517562e3c195923925ba148429185010b5e035c90c82f516c21a5c1e8809d0e211d6e35886b50d721d6c5d5832b24720bec17c85010f1a050c5c0838909611d663648c5c82c31d6412981f302721d8c5778b230eba4c045948611060a0b7450b80811b420b2c572865d04ea154c008831702c11d8e3ac81f302721d74355876918a20c143b18a9e8ed3094c35586b50ed2318c62e83050bf22974415808110e236840dc82cb062e004432e4769860a1d8c559875715111d8e16e82530d6202046d0826b0596089c60a884910be3e5c3c382e9025e1974348801121920c5c15c90dd17ca09d466c465d8d6216f432e94a08ebb50dc12986b1006a0cac91c92dd298637ac1eb82fb199651ec21881e51f061c4406b8c25013a4d823acc1f30b9604e46a28d610d9217e435c875d0eb11d7e1828aaa8ebb1abc19592390e6e14041659309242d07ce62f813903e62e9a32ec39b0c9507ce0f9865d01021d4e1828aae8cbb094c3668d691b4209ac1608227182e30547a441f39ad2358c2ae865d1ade185c36681f31ad119766b48d630aba1b346b492dd0c1a07ce60b8c1523c904e63a9813903e62d4c32e8bab0eb72e043abc6b50d721d5a32ed26d174507ce3a9813903e6172c35a86b9060a1d6c5558ab314ba1ac42b382530b7a1834544850726a623ac32e81868eb71d6c2b387588eb702043ac8639806a18e23acc5cb0d6a1ae462d8d671a161d5e28388eb030e1d5632e865326a507ce2e586b9006a0fcc5908c5b0d9a1abc195923925ba140431f8c130c0a217c90b87e703d6342c19e89e505a2090c6984139964a04e43a98c5f0d9a1ad401a830505ba2abc5d380810eaa154c3ab8cdb03e634323abc69109a615c415c818f02a206da0f9c463025e07ca3aac081006a1d5c31cc6b104a636842de82cb05a218e43aa832901ad1d5e040847f04da09ac8d982cb0bcd11fe1288756883b118c097841d08fd1d5e7a685e7800a17c209ccb250d721acc357832b24724b7431b863f0c7a3ab41828aaf01021d5409c8691295a179c0a88153184a149a3aac03504da0be4168815301ad04e660b8c5f0d9a3d342fa83bf049a020428080351a1a268c09c8cdb09a60eec1dc86ff06fa005c0c8413988c604bc09c91771a6a182c0358ca28ea700d46a485cb172e351412986b10ace) (ReplayFast.packedGroup 6 0x1ac409580a90c620e1a054c0350cde0a6437b404f8136013c09c8203006a040c02f80a926c20e6c17740a981520eda177c5bb0a9902a62a680a9040e441204dc04f0272000c1888203013608dc35980ad09be05ae292875b01ee3c6c2bf8eee81ef0c14543409b81360e94027813900be0c44101854307660ef41cd93611fb214b4037801b03ca0234612409b8272017c04d936106221aac1d2804f1942080c01a83bd073603dca4f82af105605ac18b920482d70cf42398dda81ef03dc7ec801b01ee446c7b0820909fe0ca4046409b874a0ecc027c1390622080c027809b02d61524a2b84d1073640f4848416b806a15242da85510a2e081c06b86f71dd5026e10181390006013c851835b00be328425983a1075e05ac17785452082026a177c1390006428c02783a102d6017c358812b08b61e342df863105de0ca417d445b84b20e1e14c82ef806a035c103854c82d700d405481038a36145c3ae40a980be1ac42a6911b09f221d40548574809f04e4188845b0a4a013a04dd4b700da4e94515404f82721ac4001845b00be04ac9e890a3040608dc18886b3084202b426f862507320e8c1c38477009e026c08182f91372055c0eb813d095e191c97f8dcd02d62832081c03506520c9c11f86f701ae19bc71481030c1a2d2c0f5814e81371bb4177800d150e026c7778e4105163c2a312c4d105ae19ca22dc00302720c4410183a508b614041ad86b3084202b42a1914109a20e241cd83a30a5a07940ed81e11b5604f45088f9b1425150e05f941a88b70e940018139006a116c1cd854306521d722ddc57509ed150e09c8003074a116c2a1805f26c20be44dc8ccb09fd150e09c8203117e19aa239c4fb1e8613da22dc3bb0a8611cc1a584f6874b1acc00184de823b15ac3b740a98c5e16ea02fc6250cd5000e09c831100be000c1a0914b0a49000e1ba805f02720c4410186b1046e000c8be811d0151065610383390dfa19ba054d17d0a4a1dc434887be8007017c09c83110996149410183af099600d41b5837d0e220dd402f85010d621c942b38875032a07844dc8003062e0cac054806d14723eac438878913aa288a02fc3a5092e00d402f836b06fa0e7c22d94a104ae12a222dc03506d60df4388805f0272121c22d844907621c9a235c4c7097628a21d8c6b108d50e9601a813900be113410183a507620eac3b494a104ae125431c86ea8ed3017c1d59292890f0ca419381c488d70bec17e825902aa490202fc1390d6200d402f832908d645f48cf877488d711ac09c86b1090e452c3b4813900be11ac243914b06521ac401a8775823a1d7a02fc46b040604e411b86b100be45f48cf811d092e1dc601a836b06fa1c44254876f84ae01947a7822480bf11ac09c86b1090e452c02f8769a14a125498186950c4a495202fc13908d6121c8a584b3040608dc8af923f0d6204746508d3f092a1a54238949f05fa26e4031805f017e19ac051860d095e20ac4388569a70e427c5be414f860a28ac0a78a2c890f1ac401a836b06fa121c388869688d71a4424a81390ad2159c23583290d6200d41ba875f82561d7637b86728ad3159c09c923f0d5615a4348915f04064b048b8917d09e20efc24a83af06b60dd41ee8f8100da28945068089144111ae348849502720df4358875d0ace0dd40958139006a1c9c34986910d620bec17e825908d6055416b92408ebb1a4c35892c109e20bf23aac33306620712392c46d0d2d12be9e581ad15a1015e1be8056895b00d41d9935f06d61c82254c6eb0e4101161be83bd008a125a1d3d4ad074e16ea0e1c6b10385120643888730fa61f7c24084af16d90716224845b01ad051e363850710be21947fb92171e761f743ec81c5028e1022235c6a90cdd10ce1ad9270825718bc1cd8433025616ea219c62f0865051e098846324e211ac25484ad028e3dfc4604109827a04222e7c5cf0e491cbea278ccc8e4b2db425d8b6e874f0e9c83846dd82a60be233dca9524fd18e6967823700ad16c61de9057080d03e62d885af07764d7c33780f91fb115d6239847507ba446c27d44d187764d7c7ec44218d361a7c5c543f387e61244247836f08290fce23786eb082a0e0c24b402187720082177c6b105de16c434b43b9a11e1242101c2030271083e10784b7097e2a0a101c2d31d76368402382530d620204101823c871b0e3468484c715250e3625d944685730efc8b8421988da18e2101c02b05be43ba0cfc24d04d904e609c86b30406067c756876d0b92173417b419f827217340cf8b87040617042e6803509b2081415790990ca62d5c5b38b930d9a181c234821916ee12dc9d5421996ae1b3456c86dd2701067e09c85cd040608640cf82b884330c1435c838d0272173452f82dd0d9a0ee412986b1040608642688a7f02222a6c2348575158a0fcc21092388aeb11a435887690a161a4c392442188421b721dcc38d027217343af438d8406067e3a88035033e0e3210cc67b28d5080e09c85cd0b92080c10c82f7860a2ada10cc1390b9217341018d511a2a04e42e685c90d663ab404084bb0d3e086467184d305ee07ec1008c6503d612ec34f86b31d5a04e42e685c9006a1b3416e83b904da094406b871d1af6141c29e92170ff6181c2ba8845195611847d7471da47210c496e43b983d61c7460f8d7b0c124d8a17bc4d30102)))) (q (q (ReplayFast.packedGroup 6 0xf6a07dc6b3027608bc05680f90316172457e40f981ee3a62055c6cd0eb102a637f833c8137000c00e805f8eb61724029c305146100760108139003a017c193832901360b4c0548053085e134c9ce40a9806a109415080d701f623a413682f1049a062409a823c8137017c194832b062e00740108003027200d424380530c5210c421586ab214a45c465080f880bf00740108003027200d40b584d3013619cc16782d700be0c3c38992390d5e054c964808d0155017e09c8021003a000c0b584d3013619cc16b860d006a040c37b810d0dea10ac35590a522e23284415887100be2eac5c0840927ca2e3202fd42f0152102402f4103800604e40b584d3013619cc16780d302a6193ca56808d05f23ebc24791d706b617d41df814f17562e045b081090d8e219408187c30a0e0fe460380971629053e35985c90a9e02a45b18b430d8e022204dc66912920cf40a782bb19960be40bb8490803b00840018139006a00741958329090e014c0618629085e10ac04d82d3232e020413683b704de0bac17990a30045026e0ac809a803b05640108139000600d40b5801d033219cc16b86f7021a1c4c215809b813614c4650409b8842026a0ccc035038a113431a862b0842328404d401d800604e40b5815901a202fc4a481fb02a619a404682f904b60074015821d013e04fc34c86af2616101c04d8511032b2d84084c60b1681026e2e7810917561b1c415809b270e2e5a0b5c2d312920cf40a782cd057605ca0a7c0350ce61c5419e411f8af2349a010c021027200d4243866a823b047496041098b9250bc054805f028e2dca07cc421105621c407c8bab1fee1b640848579023d042667a8ff681f31724a1780a90a0a2e42010c139004219aa054c5c91761026e5c0805f8b922e0a010c1390cda0b4c01a81390cda0b3c00181c508921134010805f05f2004466584f103ca17bc2f88eb904fd017e12d91d70ade17c2010c139000600d433682cf038a113402f82d70d6600840eb823701f2026a010c1390cda0b3c1418003006a0714226805f25ba1acc05480f909e205540f292c10212332c010844d09660a3a084c1390006113401a82cf038a079427892c102aa08dc16b80a325ba096c00e8137095e11ac14740f9811a0be412d801d005604dc24883ab092902a611b866d05ae028c167813b013613c40f284df015a042204dc2f904b6007401788c51fb2506202fd2dd01a207ec0a994ad011a0be412d91d7005600bc2f89367184a066429281e88073088c2f94003807204e4001805f0cd22524054405f827200e401a8487027200e400181c304b21ac401a81c503f6054c1d34039827200e4194809a807304e40018035041600e2022c4cf22f100e609c80450072000c01a86730dee19ac0a982f90b6e1ac417e82df05c252b402f82c30f82151c1db405f8406011400185cf02720c442108039006a19cc37b81fb02a61ac417e82db00be1aac98581890e96101c65080f916f62e2c2318689175503e641586d10eca1dec3c7814f270e4f2c17493cd16dd00e601c8138808b04e400180450652054c33582f9011a52b42db80f8829f2b3c5a78b3b170a022c5c040f989a612b206dc4d30319026e01c8053806a1d72022c035027219cc37b80398c5e19aa001c0390276000a01cc1390072115c09c8039008a00d4500819522bd01161018139000600e406680350996280402282071f0e04dc38884d1257a11c42dc4039807204e422681390072000c09d866b0c5e19cc16b804f065200d40298fbd080d014e358805309160dbc38886a905f500e6001813b02721ac414c8203013603e40018ff3062216540669367029e04ac35c92cf046e149407b816b1be23bbc7208f29073e00e406d913d1e41053e04d8139040603e400180cd0d620a649b38311084212cc2449277293e0a3c49c81eb0cda18340a7428f8d56328421a82c101ee41dc36893cb16a22e6c1478b3e825711b493b40f98406000c04d8ff30d6603e426f812b21460ef207cc139040608dc04d86b10532000c15f8329019a3fcc01a83bd00a61dc409b871101f2043c95e42bf8272080c188949f0006026c06981390d620a6406683dd091249dc1888ca10d5603dc081409b827202a4001809b027504ae9e189a70779026e00181390622026c2968525023b10a423692bf09f9026e09c86b10532000c01a875f02824b02027c0350dee4c4c06b40038272013c2268139009e00d402f90390ce619ac16b862f01ae000c0ff854d0a360f2c36f8534800704e402790390ce60b5c01a866b0c5e035c1948203046e017c00186b30d6200d426f84d1073222fc2d883790e22047418181550061013e027813908ae04e43588299009e000c1888203006a02a4068812b0a02078437f8ca1046e1acc05686ab013504ae09c86b10532080c11b86b3000602b41d28311025603dc74c82e71ddd0a6682a8f4d0bc904ae01a8139009e121c095829903ae075404684f8853300d424384490d62071437b871904b20afc2de856b050904ae09c804f006a121c0548ca1040608dc09c83110d561acc00180ad074a013c21a949f127219a44158ef30ff64f2c32393870a8207c451440a9889200d40e286f72625026e21a92cf20ee12ba027c04f0272017c18886ab01363284101949f01521404081c82b10e24e1493f40a980be) (ReplayFast.packedGroup 6 0xc1e1801c874b0ddc654401d800e00342398007001a0e941ad8393003a116c5ab8b9d17722ddc5d68b870d9a0b742318507241a16647cd43a5801a11241d280470796000a1d2c007001a000c3859159003a11cc0ac83a48893001c0068003089212cc00e837b0902164a00ec4770b9600745cc44778ba22e72224c477000600342248487091300340038472890f0dec26984819f6e42f223bc0030786112205fc0d1017e0b62224c007001a1124239c5c10b96014a224c007001a116c5ce8bb916ee11245d6445b8726172c5d88b9917061b1c0b0444996ae04245c343cb857e162a1c0c70f07020eda1d2c39317b20e942e58bb117322dcc0a38b82874b2e745dc8b77028e2e1a1c2c0110b190de634e8c22853f2d1c2ff8bb282e3143424f40f99ae617fc60f404f8182035422f400d80064f843588007000600dc1bf80f9001a3f641d183a50182030c96391590c95003600180f9006a00dc1bf836d0e22157c35892970006013c35980f909be0eec358855f006e0dfc01a836d0e22095c2ea85cf0e4200c408d811302e2003207cc0030b9e00dc2af86b101f20e942c6414396d62d2a07cc0030abe1ac407c85bd053e18ec01b837f006a0db438892652226118430683a107360e241ad82ff1996050c88586b5062e08040c9812309021b645bd8e2717150a7e0018007006e0dfc01a836d0e2203e435892650abe16f41cd8ea7268103e6001803706fe095c11a80e7a50e000a01bd23300050036292800d01f22a1c76b8ebf1be23cbc01b80e720f504f62af86b10c2a01942179264809f000c2af86b1250e162c0d7837f24ca095c11a4007827a17dc001813d08ae42ec9bb831f070a001c0278431053d013e81c803501ae410c0ff91591ca23edc1bc83da800f0c7c85d803503821ac49438355009e0ca400382fa87671054a5c43798a3615320b5c0110b1504f6001816b027a0dec01a811900364eec37583b302a20de424a43b3800605ac8c1868b06f6164c01a813d02324f8401681c107660bfc12e90330cde1d141db43b382d6000c01a81c123061a2c24382fc82d7000c0b5813c8613130425b8c8482d700d408c81c105a606d418f8673090e05ac19e813b0412075c0ea808d0241026e01a83090776030c04d4397a3ae4ca42f842a1806a1c1c38f858a83030604268428f8c521c3209ec13d00060dec1d983ca827b0a841d986b3027a030c22484df09a20e5c0c0c7450cd504f615086b30006060418f847326de0a3c4dc86b309be116c09d914302ae075c09e830514190a3e1d982a10d66137c2398003063e00d47db839d051e134434584870b160dfc17582f888e7000c2c6868b27e645641d980350382410c24382f288b7116c5b784c7144d116e2609448851f00d40e0828e86e70dec26983728853159412d80108843164c2c6837f057d0fe63668c4085430ecc00183cb06f61ae4359800303020ecc1e5837f057e163417591430756068c113835b006a0c7c1fc868d0542112433586f50c1a043421584ff0d5610845f4882b10e219ec5bd44218842477423e8c970fa21f4c79d856919650a8600183b307960dfc15f858d05d60eac18f80350542021406b43ab86521b72150c3f90d1a000c1d983cb06fe0afc2c681f90d660604175903b2286089c1b6835b006a1aac1ee9043086a121c1d683ab05f2064c0a984f103d6309429682a108522a545bd44298842477423e92a3192d1086343846508c6178458343f98766000c1e5837f057e1634175823506b600d40e0831f0d66060414782fb062e121c193910b0cd618a47b884610d560fe49028cb323ba2dea1fcc7d3067e2fa441542bf806a0afc0a8871e87970c7c01a81c10b16164c348868b0aca0afc75582f3090e0c9c885866b085e0eda1d9c00306aa00d40e0831f009e0ca4919837f250e1ac411a861505f50e9e61d84bb18790966358863104b216f21d2c3a3206649921ccccd7097633221c7cc9709822fa21c3d35d15f506068cb818122da1a2c3488377089a1c2c99e80350382078c1c384df1d560ef21c3c3790c410e168b6868b0d220ddc881844d0e164cf433590431d5610bc98b4181a2da158c345869106ee1134385803503020ef48198643079106068b6870b267a00d415f916d0aca158c226933d06ee05440c08031009b4c5c0268381934610021bcc10f026e01441bc437386e600d42c586910aca175a15fc693057d0de601a85930b1a0e1438f42f385f60b3e12d9329059e19b2177c381233247d2175c61504690afe345828e85433b5c78b8efd0e9e3c2a147c2ff05fa18549fe4283879a14b2117c6af0666147c3744223988e12fc52e421d8eee4f7465f420b803e1d12101ca1714d2025c52341e9a456010c1de41c38386330425f8a7a8387131425b8a8a833342941ba817793464f6c203414f898e12ec545413989761304660411589a645f43b1914e8213118c28386c70d3a165c16e81eb0a7a1fec3fe88450fbe16648e74103953e130453c40fb86ce45f204dc9a3071d017e8be92c1022a13c488d8190803b13045b94003803a04e42fb8139003a000c02f803504150086102945e803b04e400e809b05a619cc01a8486803b007401081390006026c169833d0ce63e0407f820901a207540ed81d724720be4a56808d0c9e093427c94830a5203ec24a80cd232e)) (q (ReplayFast.packedGroup 6 0x174c7b483392615066e1b8858a82e30ccc4e440e781ce001401b80030d5e094c2af8035078a50dc0064037800a0cac01b819b02e2001435780351f6e08d4388821305f505c602a8171000a000c0b5d1030d5e4b7439b82bb02d500de01a8005033600dc02a800306da1c443578023a286008a0cdc0050656000c0b880e7000a164c1bf803506da1c448ac86af25ba1cdc15d82fa82e30014001819b037e01540b8402380460bea0b8c0350382078c31982eb02e106fe002800303c618cc005803503961abc2c586932842097c1998755037e19ca12fc4290b15078e01a866b0d8a19b20cdc005006a000c0e5858d0d261594167940702e3002c357831f065648e406b81e50605058621f82fc82731a4c0f140f98e521174339400b866218d40cd400786f6132c0034005860a0012003c0350b2604e4247400581f2172c002800b000e000c1bd910301360f2c1a68393015e2a2c55d85cb06f6440c55a861102c229ac08494dd154221c426593e5229e2a620b0c5cb05de37142598161154103e600180f922060dec002414781de062207cc30501f104f68ca8593027311bc238800c81f3000c0058005000e116c07c4109a012102207cc0af156e2af42ae839f05ed02be1bd808109a642f42b1858a800b0c14002409f84ea0c5492385e2800b027c00285cb0016000c0579103021229ec6738cc117ce1b1c1bb860501f104268ac82332776158488180350d62094c93283a1069204f4388872106a6175408d8a73150628fc53a92bd0c0a4d52057c09f000a172c22d800b19ce0d341c980ae81f331ec07c876d199d03e609c8507243102be2e58a7b0b9633043b68ccf0272058204fc0050b96027c07c8393015e1b1c3668c68815f000c881835b0b960ddc35c8147015e04220a3c6050c062f5a084cbf70c0a45540978b0a81f3000c005856122061ac4129926506920f1409e409f800a172c001845b07260d3404f8d191aee17e4057409f800a172c22d834d0016027c07c84b708c6172c3b68ab50bf24d9450c40f98b961db4545409f800a116c2e5809f027212dc680409f800a116c00583930b960d3404f8003079602ba04fc5cb00062a2c6898d010bf21844415883b10e21b6418b80f919120ddc04f40f9886e468c9fb8664813f00d42c5811902a252b204dd3e90d62094c932842f1d4e1122002c3050006027c881835b00161584003803501f200146788a7f17d61b1c08c83770102054463f860b021213640c881fd01360fec58041098d8e331479c8cd30a0e4d8c42a81eb062e52bc19e40058d72042404f80f90006002c8ac8007028e001456241478006440c1ad800b000e51ac3638377028e1b1c8ac80af000a29343058a6c800b15843a88f8d0009042604f80032206001ca3581091a4630b41bb8cb70c1602bc3668c728213000c04f910301f204240038f3906b651ac3638377028e02bc93887d11e7605c428384090b363e6a0b8cc0d0c1632620a3cbfb1916182c8aa812f161904260038f3928d6000c6bd8d15183e35440a3860b074903e600191030016456411993bb0ac2001c01a86b104a64fa4932860d07120e841a487110baa0d4c54d8a8f14fe2b1428584b70529027e182800708b6002c04f80f90eda29fa07cc007001603e43b68ac481f3001c00580f9096e1db454740f981f205c40018007001604245ec417181f2001c15f946b00161db45478abd08c6157417241098e160d441bb844b077e268c2c583b70102097c55e839f00220c5c7e440f9800e002c3b68ab6815f118c25b82e523ba154c99d409f88b6001c04f8ce919e24cac6698cc5081221c415f8ecb1055027e0038f3908b651ac057809f151e2a941cf8146815f0afca358d231af63604231855d27ae0b9204fc0071e72116c07c809f0016001c15f946b000602bc119823117b2217c79d84010aba4e9c0848cf9284a05c2084c0350ba60422200cd1b028e355a084c85f10423cec9d393790a021082057c00b0102001c15f800317b2217c79d882102124e9c2009425015e142c68241099a36355c0848c6a8803185c9d39379237614041df83170b1a1a44a5684f109fd0bfe01a869305c21c1c2c7409f8016020400180350e160ddc9dd843f023208cc2c581510d160bfc128825d013e2524387409f876e268ca1084010186027a07cc0071e7251ac68a8d5101f2051a22dc00b000e000c358825327d249942178ea70016000c3588253089300d49304421877e13da1e5c5f90c0a30721cfcabd0bfe29321a6c6c70d9235da17bc2bf05ee0c145628abd149a185c8b0827514bd0afe36386c91b010af6a118cd3098e29fa110c00d0e460d34110413d806a01c6943800da77608cc018400b8006003409e800b1b7e0dec26591950b2601c434a846f217a40cc2e182fe800b001426a413d800e002c239800b001a000c26c82bd027a158c2c490bd00f20afa09ec0030b1600341cf84d9040a04f21cfc1f9057b002c2108002827b26fc0c94065864e0be200ec2050325002e0738003246601540058235006a48cc1b680550e22157c3588615252d002e073800d0006001c01a923306da0154388933d0abe1ac411a861500ca04f400e926505f639441cf911300160f6c2779122803b1ac412b80650cba0af417d400d8892116c00e800d00061224023837b079505e60bc835888b7) (q (ReplayFast.packedGroup 6 0x1bfe303843c8dd312fc58443e1992635141f08d48831b08140c646e79a063342372cd1d1ab212d467546df8d9a2d4a35ac6b5168e182c5b346dd8dba131c25d8a408dbb291425f8bf288d711ac5bf84bf14591b662e78b9f171212d45bc46d58d961b345e146c5967e2cf459d89e5166918b6542862d14e918be3178bdd0c0630aa35ac6050c062cda354ccd506be326a2f8c5d10be11a6636586cd14b11a2697e85fb261d166e8bb82690d0e166a0b8c6af02e119ee68b8c4b02ca34720fec4d90b9a07f2332d27707ba5024069814109f1126624c8596841b153c06a820c8a3b147465a465d9a2e339425a8d528bdf17d42f7863f1f1918ee35782fd20821ba231cc4bd1f5918d634687be8c671b343648c6c8c63309c91d8c1883bf3d3c11f86e6834f069c0ef81e10dd118be3058605196918ae11787128bcb23542f24629853a3f320a5c1b7029600c20fec0d703fa194a198c6af0662408a312c97d096e266a310c69f0d3a342a1ffc7470b790c0618083fe8c2b18043048c1e884310841ff45f38be618043048bc88be72f1c3028c5e874f0e9c25b84c1188917c66a48605180d13de36586cd14b212fc62144af895e13da2f3c6070c122f4a2f2cca70c16306a2f1c6c70d96350a15fc44d057d178603a8cea820b0d7c9a281048bb729c45418347155102d602580b48baf0e6c29742ff85fe44fa20cc4191856180460c4121834204822e8c6090c0230322e6c4d925f1172e1db91c904dd12be2578601148d170e300860915cd16fe2e984f888e733ac2398c3e8b7716ec995932e88f3212c8aa91dd101611e21e9c56d0297052c1e942d585aa0eda2ddccf1263e33b22dcc6c7281914de29b90288b6316c43038609179d16de3008607196916c65f2860b18f1166e625924317f914de36391db0b350d361a685368b3f182446f459b8d86337a22dc6c308b516666be8d530a0e345a20fc41f0c06181c5574597a90617ba1ecc02d07b230922cad3b122ed163e2e38c208b130e741da45818d961b3462645799ab2141c68e41cb8d8e072a2bac3d11b7a00c2009c3e7002515be9f693310ad7353c2608ce08ad332642608c7e869b0d342e585cd1acd1596396898713a612d44d2454f84fe179a2a0c4c5069d14d626384c1111d0f4e1e985f48a530ebc1364521a1fe13e228fcab919ca130c6a9443b88762b0a28ec35f19dd144636682a28a0b1b3463145038a061814301860117a9140e2818c170c16328a281c6070c122f6a27bc4af1499106630286091ad9053667d814d0832140c69244dd985a306c26e8bcc895f18143048aae895b289430593108957035406182d881333c4c76c8f0d1e323a6c04c8e42841b1c34106449989320f6a24fc481067912262f885f3012a06da243c2070e25120606080d1041111f679a8f0f0bb63cb223bca911a0e07c4587447384ea2fb2238c2b10c9104f61bd813c885708bc35785190daa091421583dd0dca00b40d1435786ea0d5a205c46d08160d2c27e445d87a21c4222dc0f52051112634f84bb2051016602c8aa8887f04cc09a871e82c72144429880702c510a62608540881b12dc206442589b24cf41bb8351089602d44d1874b076910864d183b4861b030c18643a18d920e820c6c4d90319102e236948f258110062ff85fd14790fee50884b714250fde50a84bb14250f2e2fe8b36850f17e4308828726324fb438b8660874b07143394357889646541ff835722bd0e862ff882a868f13041a34115a3da04521cfc6010b01066e2b1819a854f1b3415343998d924582190c40b0fd509ee170827a83bb17f40ee42ad855a0c821c5d47311dd070e0e18ffc8713182c1fb4387870e130425d8af686e70dcc25b84c514ad0dce52a84bf18750dc609583dd01a6050408e4353a8a23d021a7ca63097e31da1a6cd6f0b9235ea1a4c4690a160a9a119c4d922f103f611980fc862b081484c42ff8b3e33142628a8e85ef134c8c442ef825e04c2175c46326c90b960c9810f03210b56212864a857f0dd4203405186fa014424b42b38dd60a8409b803106d602ca150c4d30922134c1598414823f33d408f4295898212ec661425f87321304a25422185aa4db20f4c6cd0d922d520f1d37d0e5d0666226819883971b24a3084c11ab5040e40b810282d710d483b416189a6453a073c2d3244d00de0e2866e802f17fc5b24007a59e07a2002c67f08f9000e0018017230a000c002801701ce00d401b800702c208c4119816b0abe50dc25441618006005c1bd8037000e00140738c7d02d503e6109825a81cf005c1b98002802f00143578003006a00dc00b856122b2440c9dd80e705c21a5c08d84aa81cf15841104017806e0014001801703c608bc07c80e704621abc38e832b25ba058415581ca81cf001401b81e301f2039c19586af0dd21b9c39b851d05560e2a0f1c01701ce00dc0b580048397004403141618d5e00d40b041bf82aa0bf20b5c6af006a0cac91c816b0e6e0b4c054c0a90ce505ae06080d10412148207cc22f0d5e00d400588b501f2035a00bc03701ce00140018017046608c40df86af006a1c7419592dd02d60aac3218706837f1abc01a81c10542054432182fd23a21d543394017806e00143578003002e06fc0a8832b295906fe01a8118802f0204135824d05fe489c01a858f0d2e0dfc00b834f011a) (ReplayFast.packedGroup 6 0x28ac51281dd1419111e01e85f700061d6c1c28447293e1b1c22b8a01099616d41038459060a28c45108555045a4d6222cc4cb129a115c35881110bae1342223c541085f52dc25b84c514510cc619586af247210ac96e863f04a20cc4398442b84a60f5ca3d90408093151c024914a87eb0b4c75d43d9845a025c71642b58cfe0412089d17d229e0d9c1ad82b5022500b6017802d003e1c221e5c2dd08390ec623683d880cf11bc033409f8bfe027a1a1c2e107610c862e494ce819f12e406741f786860c8206ac0d503ed0e3e399917c870b0c1413241d583aa4b021bccb99175a05145b143039a8a358c0a28c9e85e7181c3008cb6857b2e1448f8b74854b48ac96780f124e6028c8a58776853b30445ef834717dd0a3e28082a480fb116403e85ac832b1d540ca428b81e64b3c339426591c6167c46940e983a603a212dccf124e2348a11fc69f0d3a266a10fcc89097632520efd1e112c905be2b085f5051e13520b3c6c70d92347a002c00510a21aec33a9402800b1f4c00241398d161a4c17d813902a2087a05ec4cb0e2500f694383c302ce0cd40b3832906560c9c01e91590006077c322823f04b604ec05e816f0579096e913803d0b9e08fa09cc691027108fe0b3832706560ca40ef915900060cac2a241df87ea19cc3a281c482cf0f0c94381df007a4564359816704b602b20e5c73708e2127a0b3c1df007a45640018167027602f411f83f5057a19140b7c16f1dee0b9c750416f8b76184c307875e82cf00f48ac81df0396000c0b3823f244e0b041c7816f10e2097c79c8795128215bc29986e6847f00f42e781dfa50e077c01e9159000608fc96e871d053a0994169828a853b11c424f864884cb1c7491c86af0b1a0c7c9f9800b0d260b3c18181e5248108fe0ef803d22b2000c13283f5047e0a2e392828a84cb077c8ac800304c9077e8ac81df250e096e96e86af053a4fcc12d8385244d0a7677d80c70576004417d86430b220b7c383425b8b1a4fcc17941dfa50e077a11fc2c10d562f640b79029262220ec3c241df82ce4564001854482df2f6441541678b1a4fcc1fa82f2807b0f0c943816f066a00f206cc9fd05b2194c06c403da2b2077c259816f064e0cac194825b02760f2c3228317000615cc11f837904ce001c00482f107da395475080011d0239ec7438167053a00f43a486f914a10de65ec86ab0d6e52dca4f882b098a21c451a81b92641096e10291790a961c4c22380910a5e21d42c6416f8ed24a1c0ef91590d66096c0b7878b03be12cc1bc91590d66096c5ec842e82df077c8ac86b3052205bc96e9239085618342808a7d1976070c1a783730aba370c275819708c905be148813b03be12cc8ac80030ac609bc00382670dda16342c98009295a0eb41f684f100023a1c7408e971cc639ec74580e102dd158e0ef82910d66456412d8bd90d5652dc42f84c510421d62217c6b314fa51bc0e1820f06e6185c2ae8dac84b712cc2c690bb063e0b4c2b1837904b5077e3b481df066a077c8ac842f0f264b7438e82b1250e19223c9d15900064a1c2a2cbd907261e4a217c1df250e16349f982d305e71a4c34582f287974a1c1fa831f08ae4ddc217904286f308148bc8593075a0f2c00e41df83be0de419592390a8a0cf21bcd0bb22b2077c26c800306f21c963db826e86f32f642a041dfa2b20de485d928706560a4409d842b25ba1abc369873703be069c06082bb014638a41f68e7f1d1239844358e7c86f345643cc86ab047e42ec5ec8003250e1c9471483788f3342ec148800322b21e64145c267000e1bb41454799a2b22f6400185408f2f09840c84371a4f245f48a7834b06e11e56308883e871711b41c547858d3a1e149dc47938d5640a23c5c6af25ba0ac439b47898f121632132c2650a811e26156801084cb1dc413243dd8a5a0f748b8428b82763c347788e431d360a2c1f647859aaa13346bd438586561abc96e82b11df60b4c99483848eef515c2a64775819a452a3b8c5ff264110062679381008a49e483e4265860a10020b9c17304c918b6a3d904105f10de6988837920510cc6345869306560cc439b4189840a0994576818882e705cc19e438b87161482301c1e525811506988949e869f0d3c2a084b714c912163058603185910c6a5b949f246e21443e992a5090a04b4316442f88ae10bc21884d1040a4e521e5c2e50f81086e301860517a5005e00b83cb1689005e367821b002d079e2a5833d03ce14ba243c1ff090d1dbe33885510b6a1db6103810c8ed30deca4b9194819b03341b847638d9a2d6a074c29b01d10016002882a8ebf1314560475d96f612dc5c54759946628845188a3502ca288a200c40114951d563038609166d1d4625e8cae84b712cc05684570301087e10f871f018e096a3a2c0930e891d3e34e8b828e8f1abc9334745806a023c00488e08e5f1abc06883330e6d1ca636e8f028e4b03c496785508e4711ac51b8b89097a2e7a38ccb37168e051459f4131967604c459c46ff98ae30fc25a8c4a8c7b18fc31e80d6881b2d0459b8b39081a2cea21ec6ff087a2e9a38bcad315a22b341a38aca887b180c21e446588ca2bdc2348af887432cd41d08b548e2b2e5c2248b808dd3155442141dd8aae065c23481dc87ef0fdc26386e88e271bbc2a8446588ca118c583465f86be197a386c46909c1))))) (q (q (q (ReplayFast.packedGroup 6 0x3442004c03d00ee00240218c930d8e040c2818449190d040e021803d00ee0024649816305a600f4263922714d10026004869b0d8e010c01e80770206140c814827b06a5040e1fa800980121a6c3638043007a01dc0818503105640a441d8871034a12ec686843727c6342a0d2c6c70d3640a40d28d451a92184c98a9331107e0c5c1608173049a045408f41a5a8a6131c5558aaf086e4f8a004c2d3007a01dc073828b04ce3d3400480e9860a291a03bc1a50d720694021807701d2327425d8c8e81d303a403b8043034a09ec259849d098e09f2074c22500ee0bcc0748cad0aaa2f7c11693590d9a30e2074c1a501d212ec112807705e612cc08181dd0d9608ec5ff821f19f908ee575822d1b25087e1168097229e48ac6c441dd9a32212440488d1045a2ffa074c22500ee0bcc02181a50966040c6aa8555163e3044116809726b23624365922b229e34ba03bc225007a140c02181a5060a01dc25d80e914ca09ec25d86c7037a08b45e841bda6b2155410f40e981d209ec0748225007a140c363884910123e5c43287ff034a01dc25d84b3020602040de8bf70d8e20ac41d845517f506f6363822d24f64d64468835b0d0a453c17481230326345467b81eb086e3d8a074c043034a12cc35980070e520f641fb4077844a010c03b8c9917a607741168c85107a09ec64a4077808601dc112803d0a060c14363884910120ac411d8c0d01d209ec60440e98d8e20ac41d88650e72217c79d861327c64ccc1909315266220fc1f880e9037908ee116825504750ac61828aa5148a08b48d7823b08b22a8212ac2c1244d089602181a5044a09541698c9d098e489c5384255844a010c0d282d309660954263922704fb294450f822d012e001c716425585a60c149138aa8844b1b1c0d2803d044a095426380e7147a0994425822d101623441fa8a6a84ab08941698043244e0772112c2d3034a010c3598225244e1ca2112c6c70c0e212c40586d10ef606942598103045a49ec9ac835b0d0a0ba40918496834b000c112803d0bca06945ef81ed845a23220d2c225007a17940218255119208b46168c1115d624c449981a503da13743fd883b099a05144c4862884ab0b4c464822d060a489c528422582c600f4281931082c7058c98841dd860a299a0b1c2d3007a489c1c241618d76058c1ad8160834b07cc2ee86751f1d040e001803d034a040c02181e2834b040c0d2803d0a064c445948cdf025e116a081c0030205069e2aa865f025e0ad2081c1a70086097c0218103034e069401e850304aa089416081dd0ad20c2441f861318f609ee12982a483bb212c37d880b03ba09f42668beb04f62c0213ec07717c609ee116823a84ab1b1c12f4225a44e040a0eec4c106be12dc93d8bf2834f010c0d2803d0a062324988822d053906960738103808600f400181a5034e040c1828ab3083e4c420d3c6b300860694001803d060a176c20f80ad262106960018043007a1acc0d381a5060a2acc1329310834f0b4c133828b10063d3400441a58006010c01e83050bb606261c29310808707740c481a500860cac96e82910562173416c4043834a06240ee8205008601149c084cf0846069c0f380bf0a5d069e267846d23da48b48a783710a360ec41d983b904f615c4389825504fa0892021c1a50312000c01e843d00862e045d58b71096e4c42021c189007a069421e800305e21d740c4800303ba00f435b840d045a13640d2843d040a1b1c0d3884926b23e5c34282e9024611ec0c68193159a13c402181ac85e34c44a1488c8834f0654363869b27aa10320d2c02103b906260ee8003007a17dc2818189034a0cac3579239045e14640d392dd0e3a0a44232860d05820b2c06b8d9f05e220fc4f142f19b3e00f4281883f125625944a388d70d4226da0d2c1dd034a0a8e102808109b206441728193027e006415182f1054906260798188834b08140229381099e0694211808103220ea41728153026a100429780950bb2171487382a2854b020413542a389b20814040819102a60a441658712831349cc021818883bb00f40ee82a50a060a8c91c85190a020c145068a29144628ac23482a68547140c3ad8003293e1b1c1828a21144a28d411682a31ef23e5c404835f09d652da152c1dd007a0a94195822f0e3a11941f183051136111e19880d687c70c1491c85190d5e1a64195846508561c741178003088e0cc406b92411142220c442808d0aaa0b741f144478a06111a232c2070e690a960ee803d0a06000c23282a5060a126c5288a1f14e22acc11680971b1221247cb880909d5126e182846503ba00f428186c709362a2450b8aaf10be212c79d86fb0a662aac358811114ba15061a48a968a674f8c99884350a02457a24dc6c7060a11940ee803d0a06000c988885f109212cc79d88111f2e20242758a0f1482126c358811314760d24521449b893e29242aa9331093616a2275c22d24f64d641ad868527520d0224fcab704f22932232c1dd007a140c0018305093e1194268c21d2621119600181dd007a140c1828465093f129c541820f08b5119601e850300061b1c988834f28de0fec116823b088e11661608eba888f21244048459088e28f45358a0714d9116653f8a3f140e29ea223c35f0cbe49ec52441dd807a111c91c851925ba05d430685f70eb60c149908a291446) (ReplayFast.packedGroup 6 0x44a1eccc1d181650545fc43b380064c42089c11307660f4696e832b0e3a48e47b38527067a0eac0a9817105a6093412e82ab028e0b84021813502950ece0898003189e0ea4608844917fd044e2b98113030b1abc195871d2472086429180430e7e0f440c28173049a0fca089c003075230445ff844911921b241138c290226010a1d4c00306650e263048601168d0e1691b88590ffe213c79d869b0db6141c2048319269e14ec4c4827686f3232419982e717fe2fbc361826886bf1b3422441cd900e07349db927a868f18249ea43338c1207b2184d0291eee12cca1c43038186113c2c442f3a706010a0c2c33d030a05fc04685df05f90b9656c8b8705de2dda128c37504a20ef412b8179891e05e424b42b5a6b608ea158c30511650a9635d869f29a90a8612986b1067a0f5ca3d9110852b0344069864e850711b41e88391082a1caa13ed02911920b9c3614279864e035a138c58711a2160c0fa85590ab611ec01f812512ee0d8a0dec8c904be1b1c0de93591eee15541af8ccf08923302133c02b05be093487742559f5e14248cf42518dd60a820dfc0d7066606fa11dc2950dcd089642493c926b1087e46892890ad5076605f833c834f11340d341d187aa49e2081c2d308a219c43b7860d020612cc9fc88348227459c2658112834f0dd417b41a587aa1134201401588ce00520cac82b23b208b436a41619c9e4d3a089c3d508da0dd48b8898503c20a0a081c1ff0ed902e61728f9881571b1c2824073838a462201dc03b00e501de2368391022901662b38720808701dc01e8059008602ac21e80838dbe020a055c059007a01dc47b875b0086065404186c70d962eac1878b8e8107000c38a4077817202ac02c804300ee00f40898083166e2d9c11681a51219020e01e804300b201dc05580b90226020c08192dd0c6e07a2081c03d0086016403b80ab0172044c0d3800301061b340b081031191020e00186b110561124041883b0ff62324178822d0d7e2d1a0d3c0030d8e4c44224808389662cec43287c3105620ec42488091f2e11241a3822d273649ec9ac835b0aa61a141748123170e051430684970e2e2dd41c4924b0105044e00193cb16be2e74568890d26b612cc5cd811324da2e82089c6c71eee0d6c1af8b6f229e2d445c6834916fd02e603b8311015601640218003007a02e408982f1034b12ec5ae4113807a010c02c807700060c4405c80ab02260bc40b0c4bb1715044e001803d0086016403b8311017202ac3639311089212cc0038b3b07b22b3a05cd3cb167e2d7c5d08ad10d8e020c9ad827120aa2e6a055c059007a0652050c871107607649f1407780b2010c01e80a100064b74306819500ee02ac05c86cd1b26040e1168b3481732124415880910761c6413c837881574b7431381e91092112440480aa80ef01dc0b08b5081430164021803d0006065417880a1097602ac405884b0d8e2e2a055cb3b04f22e0a050c0771742202c9714077a79623445cc4059801202840e8803d00b20c4403b800304a60cac96e871d075605cc281860d0c6e0b0416880ab107e278c06b40a1808600f402c800900ee02840738503022612ec081803d0a064b74306871d24720cac00188491056205441d83030d3a02e416086631a1902e63068173067a09041288f4d055608042d580b91c95044e96e860d0656000c6a489c3180e351462886cd25c220fc41382c102ca252419e873b1a8d028696e860d0006044c28181a5034e1b3433a8c5f1866028435d41a7a05220ac34e883b060506961f086cd18a1044e91c850106560b4c0ba871b067a328405589c303d6485a081c6cd188d01de021803d00b20d4c00492390a02010c01e80590206514c03b8305155e069452e4103801248e4280832b008600f402c82d302ea0cf465080ab03d6485ca294077860a29a202cc00900b2094c152832b24721ab42154059800601dc0048043007a040c28180590976044c5e8822d1b2606f2089d2dd0c1a140c089822d17824b8437d814517f5044e8ec883b028a312436693590aaa345202cc03d0206140c021805917a6325410f8c3080b3010c03b8103007a016428184b3022630245718bc5181a1a7436682dd09c2069c7638461230e2f8a089c00925ba183491c8501065601dc2598043045a1adc8ec81130d9a4d647bb86830aaa0d6c1af8b17199e453c1538d28822720ec4098c5518a6198c2aa85ab058209040b94059807a040c28180770966002435792dd0c1a016426084c7022629ac51e8a53043f15540eec22d03b9044e10f8437028a47a441d86cd0d32201c0898a54843f127c52f816190164b8202cc03d0086002408185030da6187c116830500b2058452d41dd8d9a4d620b0c6cd272d040e1699227020501de001807704f6087c03b8009007a077428188c9045a05845ed8bd7267e21440c38bbc82c3140c464822d068e48e428082250d9a19d436a8161177d089681482ed0d3a307a10fc07704f6010c0ee821f17a63264116890c843f077402185e703da303460485a117890776073807682c70cac215923880ef0024021803d0206140c03b92390a02058c464822d060a293451d81a58d9a0bb20b1c8c9060a08b451e410385a60024021832b24720cf40ed88e9041101de464822d0c3d0026001804300ee002401e85e5007a353463186cd0892)) (q (ReplayFast.packedGroup 6 0x9c081c23d02b9016e2b980530032009c11e805b0c021824073892a80b7014c02d872d00a6032e04880c5012a009400c80270006032c199891a819715cc11e804300061a7c35d8851109e1f740ca84fd048a15d4280832b05e9016e02980c9018a000c8f68d9f0a4e016c91c84b3016a0f8448d40b59b3e12ec49f89ad119a0d244eb405ba3da367c06480c50006149c91c931113ae11244d5405380b6014c30481cd00a618242fd80cb00b6000c2b980f527d60c1413284af0206292a029c05b00a6044c217830500a6044c02d80cb01ea02d4363884b101612cc00186b328de0fec1168347044a4d64468803f08f604942ac855b0386223444486f106c6094c3a683e5012e001c1238e2e816b014c02d813b00064fac253822d1b1e0892029c05b0006044c25980b500a612cc0e684f707c1014e0658573046e010c02d924d08da25e48a7917d24f20744a4f835b07fa0d9c1df93210aa20e5410383370686014a05ac05b0196044c2b984b3037a0dd412a80b5233d06f6259804300a208f40158267026e18d20a9c46d22fa0ee40de41138006044c178805b039a08b406592dd06561c74117890d0b821bdc243833c8227000c988805b019603d40a993ea81eb4b74195871d045e119431584468197016c0658609039a15cc1828265232e12ba065c05b0196044c065805b000603d20f3c6cd27a503d61828333147e0fb407a827c82271acc05640cb80b6000c06581130dba12cc182869907c1044e08980cb2472140402d8003060a1a641999029141e290c51d8679054d044e089805b0d661ca418284b3000608b41c686c7068e08949ac835b02460c842a984930d1a1a5494b81e71542094c23541e78976053c1298a288227016c001833326224faa065c05b0ae611b408986af25ba0cac91c85230432010c311906724ee0bf417c845d013a032a0e6c3051441044e236811309660ee48be805b0ae606f61b3802b047a459c021417184a64e3a089c0032622016c00193eb054a214423681cc80b715cc02d8113046e057618a80428227016c2b98113062a0084281411380b605c40ae84b3037a08142a591790846044a0aec05b037a05720ecc2d107fd06f6195871d045e1cfc148417180b6036c10281710966152c8bc85170a361cfc148832708a6230c0d5c043017200720b8c05b249a0576001931100b6036c0ae4153800607b206dc205008a4e04267842301b6044c117873c822708140f3852f0756054c3cb40dba7020114211851b0e7e0a4419381fc80b7016c06d81130c120e240d38b4b0b9e000c91b88510fa61824098c1710261069e18781608227016c06d85cf022505c659c812f15910586195871d24723d9c293817103b1044e1d4805b01b6000c2b988c92796191c59a86cd2052112433c936517c1036e02d80db0c1206f402d80db071218240ac800302c205c45a59237022621443f486c482e31c7491c81710622149c16f82cf0755036e2b9805b046e010c00180db09661adc1f982df02c205c40d386c7035606f659f84bb167506ae1168309024608920d3c1a707e105c638e923902e2149a0d3c00309ca048c62780e3845a089206dc05b02c2069c02d81610ae608dc021800305e24b7438e92390e3605d47b385270cd2038c0a98fe301b5069e00182f106561c7491c8f6703b2149a0b0c57300b608dc0d5405b80b618240d385ed034e016c304860102b2000c121824102c206f2120c6090c021b3c00192dd06561c7491c860d1ece149c19e83ab02e20b4c120825305b62fec60186150d3e11a43744243834e016c30386090c0205640018573043e06f491b88510fa6090c089919717a215cc17785b08487182430085c317f60bbc5f5421f8d5e0c3c96e832b182a18fc0b98242837b0a748cb8c2c834f016c3038609037a087c13881a70bcd09c625d81a717a1087e30486010ba212ec5fd41bd80b6056400181bd07a2087c0b0d23710a21fa4304811304e20b4c0b08c0117e62f1428594c082c31a6c853816110d909c630486010ae617442f98bfb13ca300a10fc6090c0223540d38c2c837b15cc0c2819189a60e2a089cae315ba22e457088b70709016e02d811303221b4c36384b3000617b41c383a7010208b442f86d1109608949ac82b50f0e1dec40581230aa64bac0c7819302a608040ce827107ca06f20cec6b104a60ffa0c8c1910966000c2f6825f074e08b438e923901021b341128f6712b9064600185ed04be0e1c1d3822d25ba0cac38e92390a461cfc19e82010c7a190411d82b7043d044e0019311022505ce10087348227016c089800302ba4b74195871d247218347b385010a4e0cf41d5815302e20b04169825304ba051c1708043110e1f042038435032a1fec41d88510a764cd491e8d5082bb000c1bc411380b6000c1bc830f25ba0cac38e92390a461cfc19e82010c7a0aac0b982271191016e089819107660f8c36985250d8e20ac42f88710fce016ca668c01178a0d245f9405b8966056425d90a715c22f045f8819d24fe02040cb82a722fe0c6418d815d1b8e118420b805b1f5e0bcc70f43e38d8e12cc00183e087671b4c259838a8357138c02141918ae6000c1d983d107c60fc20aec1ab032205740c743f1982212ec5ff43e3989e12cc1f0c22d068e510411243b3896606141c5c115049a0eac1c541138766) (q (ReplayFast.packedGroup 6 0x1a3a0cbc14d00b2065a03fc07f08fe332c17c90670929065e2db858100fe11fc66582f902ae419c015820d092901fe4158871109220242b986910aa652b4833849506b607b42c2834d28ba4cc4a334059833a01fc1688da0809300ec02c8049076204860d1832901a611b41ce819705f206f449c80ef05a6472412e85cb07760df42468711024209020dec2c503a9068e291923880b301641958573037a05040d1917d229600ac1d783350487254c13740598076016210cc1291571016602c80ff85a60cf433980ff041101662b9804900b21abc96e871d043218f439f807f04dd01660cb824305f1012623686b104a6159c1c883b100b24ed4024826a848752b423f423984a64e3c1f583d6841726e429041dd84a61ac41eb842b199626e427c41d98e6e1cbc19840c381860f3c2228530836f14940a68f3282bf219490b87e102be12c20cbc9b90c0606f20b6c601020904ae12986b1003601ec1be90ef04d61a549d9410f85c2043c0b8403b807600d404a808f004a0064013809100a615cc0b684db040a252c46d8ea9047a24bc0d682dd0c12048c09f812b04c60ba49c089bb0d061dcc2808197282d05b64bd8053007600642b9816d00ba28120b6c03b00a6252c0db816d13ed06de01d8019004e15cc11e827a82db269435286010aaa1b3416e80a7137647b44c3856502d9029e352870c807700ec053819f840a020426c80b9854602e40c94127890639c4231942c814f00ec2b9831301ca029c09382d30e3505ee69085a528ba2cbc1e58c70824f014c0a58573083205ec2aa81271aba303c58e8c570b8e1b02093c1270d9a1a045e58c4b0dfe2bc4116841c824f15542b98419024e171c69085a505d62cba0bdcd1702f619741758b2a829715cc20c8ce519de2fb461f85550b8e0772053c57301ca020401d80a705a6039c8cb8949059a071402e89712782082c33740a7807615cc072831300a60564183877f00a6029a093c84926b21f5403940a78ae610642d388491012029c6ae8c0f140e354a053c5730832169c42487d50da21dec0b9807302960d741b080a70aee0d341f3939f113e07d462540a790922024112858311a2049c2ad80a713e61bc20b9c573083233cc6728cef198e33545f685550b8e505411690070b05039604086b104a6368413d817307560b4c16882cb0e7e06741cd824f01ca254c16a41918d8e0fe20b9c25307564b7419581730c81052e0a584b50cba34942aa86c7215d063e363832c82f71b346334073845a0b9c039416d88c64e84134414b88f219f433f880d0b0904562aa805319de169469084630d4a49c43e8850d18e1041636386130211029611682e717da04145ee40579096212440587d5014a0e7c02b40a5a69233ba039c89f17f9015e9a48ce48077036c02b803b026a15cc02ec2d30102039c0cf823c8077015c09a805302b20c1c3c1870500e6017401d86af25ba0cac38e9239014a0aac17d872f08ba149a01dd21d02b2045432282490102138c1ba814d0a4a3c7c01d8df2822b04d412983ab014a0c9c38784d304a1029612983d7199605ec11c848e80bb01cc02e86af25ba0cac38e923905560bec1d582df022a149a02ec057026a0294039921d00a6056418387830e0a01743228249010204cc0a68525048504ce269837080bb04cc09a86b104a61c9c1d5808104f650dc6d0861b0b7a017417b407380ae04cc09a805300e6063c1e9814b0e2205b20c7d21d0ae610640998135031e134c0408faf06ea0acc210868d0d2a0934221844f05f60eac13c418f826604d490e82390506169c1e981e1029a217c3888059077e3cec3f3902108c2139c18b8d4328fa34b2039c057026604d403982b305be05b6126874680e7015c90e80530ae201cc2698081032205340c7816d08fe09b20b6c571026604d490e816c831f11bc24590bc82db178c04084d30566123c017835b0482089c8d9816c80e715c43588253075602040ec8da080af015c16989490ae6134c04080e704da0b34126895300e5015e2728057243a014c0ac83070f061c140db84d3010245f40c9818f0a4a053407882010c8a0924121cdf30946391a100cda105960ce41f4839b052d06de35792dd06561c7491c82ab05f6332c1ef83ab22ba13f4293405780ae0b4c4a4920309a60204186810d0369015e272921d00a6134c040819303f6080407880570c7a4b7202bc19d09a645f42c08081031e05442b9814d00ae089c121823d036e00bc10a943902db16dc425880b0ae607b42c2834d0cee05b490385b88487134c028405780ae125c120c36b09e600c20cec567033908e609a836f09161c44209817083c30c04202406ba31a49f403589850a8607842ce41fd991a326c61b8af513ca3242089c573022618c20b6cf5502da4e720f6c3471d8e30820e8c8e51dd906f62368520832b0c4c295415d8af2360a089c633068d016e26983e080a7014c02d85730032009c11e920f0085032e15883051b3e224c44a8885069221f202dc05300b642243048113019614d444c411380a6016c84486090ae60064013823d01920314012800323da04dc021811326221a3c15841138966467a02dc0530032009c2b9805b0472057402d811300a6238430485cf0195044e02d805323da014c470860901920314001852711da48e405a82f080b7016c2b980530032) (ReplayFast.packedGroup 6 0x166265805789660122025c5251de90126189801100a62e7c5db8601146e012491c850116b2079c56d4049862600440298b49173e2edc5c48909146e2eec35185070d8e18040b6920b20ee4d8c7fb815f0b7223ac21c81ef055201841a3404785ba1b8a020cb3b16962d1ca0a8b42807743bc7dd80f905fa03440ab402d8d8e1d8a015c02b05be18ea008c0530ae600ec0088019004a0c4c457894b11b604dc094808f0032024c01380911d5224bc11e81ad1ce6396429c830b067239da008c02d0bee0042017c02f180900b618980530ae600ec00880f5005a128401880b70942048c2b984190b4e0d041ad81ed26660864a0f402d8626014c2b98419002200ec07a80470b4e21247cb8041005a21247cb88650fb2049c2bf81f514c22bc40678c4a805b014c2b9841910923e5c020803b01c613b401640478ae600ec018803b00220c4c07a80530ae610642d388491f2e011c024822d03ea31c42e38c668093163c61540478b4e21244048f97099607b4275835b005e453c602402f8b4e2ba46178bcb06922ff2016c269039d00560fa8c3e802300ec01682d30ae6004435883f51b42011c133823c8023004401d8053005a0c4c169802f232e15cc250813b0a2618cc328828b109200047cb8049008200542618803045a07d453040158ae6144c4248f97002a45dc8aa86870afe0ba2020cc3f0e822fb200ac0870ae6144c7438057044a037c2bd8041051a0b24052822917da24b43b58345002900b601780110076014c02586b102c60c4c250813b0ae602b426f86330d621a24133802d050a39fc0ee8473062e166a016c5250059012e01d80590076014c18984a10ae61a2409d864528160924424880900963a7421d851f140e200a025c05300760c4c124940b0c8a15cc09d84a10d1212cc0a5804b1d41015e8aa923b1d8e3382025c8491f2e21943ec80570afe4cda017c02f009601ec03482d3067a24e419383a480f74b7419581a30e6a18f2034c0530076004418984df094204ec056804b1cde01cc23b8d8d00d216dc1344073950233540f88b0280d300ec008831300a6137c250813b015a012c73784771b1a00bc034854300e60ca419a806f0dfa529c7429157079a3a7474a865b06b604546bc4073862602b42b981dd083209a40b9406987aa463427d868d0d2a26e432c82fc809700ec0088313015a137c09d8053094200bc240807b05a605d41628e9900d2012c01d831309be014c250813b015a0b4c74286511b1a15cc744819501e2074c14d800101be0b1c3b3879106ca0c8c18e8865109220ac3ec8f9710e201240fa840900e6331a034d18d00d20cdc0eb808c80f700ec7c0848103d6004418980ad09be04ec02984a11b1a00bc03d86af25ba48e40d1832f04ce18dc280814b0e0209fc0bd828924ea303a03dc03b1f0212040f58011062602b426f813b00a6128401782c51d3201fc04e86b104a6159ca1b92970e2201ec6d0820106720f5a04ec5b71b1a015c32685990a3a1aa474e81f30c2632e203fc65706760cdc150864c805f004401d80530626137c0568573027612846c6802d0a4a4b740ba84190c6e16540a5402da472053474c40118626004401d802d232e0b4c2b9802f00fe0cac38e92391ece0cf203fc2d3007201b6193804b86520e9201cc2d305420cf42408f810c9e19b2017c2d306e21dd429483af049a090a016c0110076014c016802f0076014c01c86af0656076201cc5730d1218cc1248865109220ac3ff880910e200e4236862324ee0efc9248d59157e34740ae8639165900be01686b104ce0dd409582b3021e02ca016c633005a012c01780598d5e4b74195871d039500be2b98689105621c4017404b8ae600c6a1b86b104ce094c09586eb006208f4087826b09220ebc24a402d8ae611b43ba840b09e208e401686af03461102016c775081613c411c80cd06e215cc3448633049220ac1b583af10e204841ee8f8100da00b45538409152100e612485730026360c6c28d251a8635f41a6928905c6029a017c249029a10b40098ac71b0a349465c84bd05d900b66178d831b0a0f046be40118076014c0169197005e0ca40d485810ae60044357923907a6106428081e5011a0bf4388838302020ee402581230966101c21a884920ee3e5c02440118072034c06885810c9a0534958839d00720ca42b9841906ea21247cb801108fe1a44a5684950246012424781d71d6a12cc0b583b68093303c11685b2802303440088ccb05f2153c24a8155037500e619486b104a6332ca3d812b269900be8cb81a90b0200bc18b832b00720124438887710561ffc3008d5d158636146908751165d01260a681971abe2ccc5638d851a4a12f43a140398ace1ac412992970d2a0f149a6809d033900be0d481bd005e06a41ba8573083216040a6807e805f1ac42b3806307ad00b601d804900b20ca401782d31272075c04682f9295a09347a68597005a1262017c32901a6034407f802f0d5e4b7491c8267259207940ed827f295a24e407785f504ba3d541ed834b0b9500be06980d10c9a00e41ed802f0ada153a07fc3290d62094c2b38ccb05f60e4415094810f1a3d542fa405980a600ec024858100b206f40a680ff062e0c9c0ea82d3074907562db882b10e2065c6af8b33158e349425e93d2832f0f9c7b940ff837a03fc0cb41bd8e3a)))) (q (q (ReplayFast.packedGroup 6 0x1c03083530d361aec4278f3b0d361b1c0018007060a01a45578a89282a0524555803114f1002e01c80a700720c4c005800700ee352a01cc313000e002c6a5801b00160c4c6838c0f1aba357c0038d4b00720564183877d0f2201946ac86110d461814363884b23c616e441383170a1e01b46a993f1204101b60b2807504e60c72032d1030ac201941bf836d0e4201c408d8f448073303c55380d11ab2315c13a8d5f1aba184468386a30c0a1b1c2dc938b0ec214040a682b919a9002e04d80390d5e002c03681c104420464a0381be80db026c18980071832002c00380a524720b4c69b8523074900e604d80ef0037046400d93bb063e06d41699197016601b419e80fd00720824162910302de06842df40fd85a602044a482cd074901b6169806c81df026c18980071a1e35c43639197032a0fbc084409b813601dc07740f988e6178203bc6af25ba0cac38e811900ee07049dd801b28f617542b082aa81df026c18980071ada343c20c8007065648e438e850118c22c9c366818710be1fec3f389e51a6e068c39f833d03d614f429f84bd096a10dc07c8ab0801b05c417d800d0236439a05bc54f08fe528c13640a98d624fc4129855f252d026e0778313013602a4358827b286e094c321800c8153004c032d10322b215841b68231001a054423f80650a9d027605783c3286e03f42af82310951026e04e80ad09be034405486b101fa4fc404d855f04ce17540db40a9a8164f644258827105621c412480b70152102433d8bfc81a3440c8ac856106fe0ddc118811901a21ac412983c481a311fc106854f0ba60344193820b05f102761bd910327c2004ea0593d910be1e1c4258827105621c412480b707ce102436b801317fa347404e8c4a816f360ca4280b71af903be18980071ada10640038d0f1ae203bc07281051ac903e665284e319b903be0038d711a1e141c3638ab1097a4f4c59340e396de2dfc1778ad081bf0c1451640d38006001c6868c5f164a1a7c18286cd0d7640a45578851043e1fa44f28d34805b00b481440cf8fa604c406985ff019d034e3e98131074217fc16e8b75170a107456b40cf85ce0af2066c771039902de2ae839881673d3c2f48325231d02a66bc8c2b27b235fc125855d1b5a31c2053c00b05a60cac0549238814b001c96e831102ea31843068b271aca0f1c6b540778e3a48e419580770379027e1828aa0813b140404f408b904e0592043d3111aaa316434e926e80ff1a7c34e8d0080ef3d9c0f294af127101ae28080030cc2199c30682c1067a0c9c41586ab189e135432b8f8d007901a620c8305095d018655983051ae1016e5e88bf9033615848ac806b08ea003202cc6c70d9634e2029c213072d011e6668b1519fe17c4175403f999613bc20d4011853e18142fc8b44800f0c4c00880531216011c003804b007d015e9398192809708bc102873d046500fe02380070042001c0238205062600442b98049007e3ab415784d90e2500fe00880470626014c2b9841928ca169c0ac822526b23ddc2ac855b007e01a2024c0bf1291001e003804b008e0c4c00880530ae64b740d38ead16b218dc366816100ee0122017c10d0cd5001e00380530626169c0238011005e01262b9851328ca1b4442487650ef61e3c3ea8adb009230fc5f6808b19d50126097933703ea1bfa017c05300220c4c02c84e30265001e0258047062600440298573046e2e7ca3285a70ae6001c0248bbb07ce2b6c01780570a5601ea02bc44d034a42d43358525029a0b5c306810d0dae16e40fd88710c1215f40e887d305022fb2017c5a70ae60664269852b05161b4442488650ef620243f7802f229e45f41ad812313b100be0178525029a015c0fe4007a8ca169c2b98ead16b2106456d86d110ca1dec3f781f5024604bc5bc84d300ee13940178525029a07f40038057812e38aa025c057008e0c4c0088053009501662d38adb16b22eec5c48bb5172a17ec1a4404b834e012c6af8c0f0d8e01643048b1d19aa04bc0714059981e18246af86c700b5012e0d3804b0b4e519402c860915d22f2c5fe8bed05ba018202cd465044a4d6403f8555009233940978b2a8097069ca328573046e134c0258c2f0c120162025d46526b6169c2b982370096144c0898c6d165a3474112835b0692048c8a58d3c809751942b9804b0a56113415f84c906ea1d2c210404b844a048c8be8cfb009501fe9ac935b0d062cb4372936519d501ee56d8b790db20bac5c44069860e24144848adb29961dfa02bc04700a60c4c008815900ad018625a841c80b3364c071834702460d6c8a58525029a3bd202bd4650ae61064183890512122d245ac8adb0efe1b341a3822526b200fc09285590ab61bc2024c6b10531011e0088313008e014c51b8b4915b608b4304812900922eec96e81750c1a2ed45ac855704ea3b9c0fa40498d8e1b443bd81f516b1011e189801100a628dc0238573046e2d24116804916f204b409d8e7909722e22024c01100a60c4c0238049146e2b6c0948b49045a2e2402b924d24722e542808b5908d213a202bcb8915b62d242b98bb70c022eec36380571d5a1ac40888b9506922d6202bcbbb0d8e2edc30083e080930c4c00887230091011e02b80110626014c02c8b79176e180451b84b3169208b45c48061249a2e540238b5880c32eec36380cf15b5) (q (ReplayFast.packedGroup 6 0x2e8200bc00d0016003c00280110b9e069c0ac8003000e00b4011804d00b6050c0179237002e2142011cbab16e22e0447a88f30d364f7c283891f10da3e449a7812f0552104413b401189a600ec11b8043089a0dd415f874b07790016006800b000a2e7400880e3167e2d443ea85108023002c0028047001e01243798023037a1ad46278b7f16a22e34568834917410016023800f001a002c01b804102c2001435a8377007e0042002c5cf0006015402b800506b648cc881804e80af2db41af8b4c80ab4cf41bb803f03d211243a790288083002c00680370b9e011c00180550d6a4cf41c986bb10a2213c3e98f3b267a010430282e480ab002c0068037005b173c001931117161a7c0164037801a011c007800b0092000c379802327c206f462786b508922e1c5c580371705011e0058007174e001c005800d16821814041400f801a000c0058313000e1d6c06f846b008e527c91b885110b21f4c3ff80550b82070418f804d001e00f4a5b84df1f6e450c8168e9b067e3fbc0c0843511f23e442148e430a0e05a40d98a1280ab11ac001949f0d361b1c9ff81cc80a729bc09d84a1014617ac50e404d889a4cf41bb870b22da066c8a186910d161c7c1e4804c807f158408b83d50bdd00ce3a580f100ad008e269837b09ea139499e80672286014481a81e100aa05e49ab8420801b00340058313004600cc0d3803f00b600bc658805280b70c7c1aa92872466157c8a182590e0e035c12b83aa80a700ec0d3802f281601ea017c31f22b21584029808507560714017403f889a4cf41bb870b22da42d4335903922061a443459005052a3aac1c0403ba30610fc30e403380160c4c0038ba8804700340058313000e2ea45c48b9f0382011c5dd8507001e02b49c387d309be02b409d84a11d32227c16280731cdd003e9f083c32306450c345803a801b003c0058313001a05840198023173d00ce20c862f084e4f62011c00d00161abc1958313000e00cc5d49233250e07040114033801a003c00581610d5e48e41958313000e2ea4019804f0ac200fc0e08696809f1abc38e923906564b7439b84710576013c19e947b19960be40be8c2502fe268c4c683b4806748e428092dd0d5e1c741958377006618cc39b847110560aec19e87fb05f207ac0be817f0a7e10d4210400d80160c4c5cf8313001a106431783770832440c9ec405589a6139424783f3026a05e46658359042a1224181903708410036189800b000e2ea40068bbb0626002c99e93e10d8e2edc5c486d916d2141c176400d8626002c006400f80160c4c0038ba90072011c0078b9e808f1abc96e832b247200ac316932924664a1c8a1870680732edc3028b48801f2eec007801b97761b1c43287d90035007e6408a6f2716323200dcb89146e47c45bc400d801a2eea007c00717524f84006cbb7171204145d7400b801a007c0058007014e006c18280fd153d003600f803900ee002c0068313008e0274040815900ee003403f800300aa097c2d285ed0d8e1814425885f104e3cec02d86450ade08ec308879522de06e48f48df501da0a6c0e9840f001d016e0408561277602da02ac07f00061aec428884f0fa63cec02d93e700ba341466980551aad0176302821b182208441ec405b8006021a023c003093a027c363804710be4c4479d84b3015a12941bd9331229e03da023c305148a18145524039803e001c0058305153e35242f8803900b631440f186cd008d00e600380e51a8a3534309869d0102000c98885b90966078c280805f023d007e00f80a7003e01dc00f86af0016001c195923900721884072842a8073007c91c850125ba183438e832b0016000c18980070072016c0f186bb01a64d3c428885703d61f4c37d833d05821cfc33181e50c0a051c5fa84d717c9016e0c283d080730c141a98a5d00d249ba00fc01f003600e202ac433220500e60058305003e00341c98039000601545ff8d231526181404e8cc904be00140a4835b2206059a02ac305001a0e4c00184bb0d7621443e98055158a027412d835b00b901560068393000612ec35d88590ffe215c37d885100aa121421b85dd25ca07ac0354055801a0e4c00184bb0d7621443e9830500aa027402d805da2064f5c00186ab0891016e1ad837724e2320a02ac00314a229c430283770892440c35540398016007c01c800d8d6250dc99e93f104a6157c006803c8073002c182801f06261a6c36380030072015402d8a8f013a1694814860b0bfe322c1088d1a80b71a6c3638605262220ac0a480a1198202bc0a740558d361b1c00184bb0a0e11244368f3d269e3e44302860b062e0aa40f581c701d6104408c833d295e054445488a520e500e634d800300722fec5208919122e2fdc04e861328763cf435d90a710ae213c37d8f3b050e051402d40398d36000c25d850710da3cf49a78f91062e07ac19e93110caa0464a578151149900de988882b0141007e0038039232e0b4c00580030626019402e808101ce252400f8055059a09b40e280370f020eda032c06106a6062201cc00b0006001c01c80e500ca001c0368d6f1a22181400180ab089101b600380030c4201b4302860b0b4627844ef8d0d1ac612ec4368f3d269e3e441548619038e50f2036c6c70c4240a441584491a1a02846854065982e306c5fa92fb182500e600580030626) (ReplayFast.packedGroup 6 0x43844168035115647b400886a7001a23b411f80b5205100364d28a05141604144e940078006000400388f680070034001855f0002003c01280190102136400e9183027d003e006800304a6000404890e127d2032406380c5012a02046d082d30c960cac0de8ccb09f90036001822b0001000e000800d001e438400180c9018e4b74195864905a60a42001c001001e438400682050626032406380c5012a193c20081b5000600560128019027e0324063864f011e024450589870496037446d400f801a00041898019004e001c08189e6801b000400690e10626024401a80c9018e031404a808f004a0064049800f25ba0cac0de864923da0b4c2b2813f067a02640bf802d09f9003e870882d006a0324063864f036a477c0578565001e004e11f9028801f004c4e9400d8626000400389db13ce000400389c3006a03144ca84bb247a214442787d31e7600344f481bd119e47b41778974801b009400c80930812185c306848913b9001600080050626003c000800d04a61ac493293e90abe438406480c7018a02ec92083d70656192c16981af0ce5001600080050626003a008d1e103be17f44ff400f91020c144854005800a000400690e10192031c06280bb25ba0cac91c864905a619cc876833c800b00040128019026e000400690e10192031c32781b523be003c34a831301220254002400f8002009400c8011026e003a008c001004a0cac31d400f801a0c4c000809121c2032406380950c9e06d48ef800f0d1a00160028dbf09fa032c00a4005818e02ec06480c5248200d404a8093012214b427f80051d863a7c23e815b1145003e006800101924384063864f036a00a41ce80bb018a49041898035012a009404890ef05fa003c6df91f31d423a3c7318e551d2609242dd810b03920ac448f8368801f031c05d80c9018a490401a809500de003c2b284df1d363c8c7958ec1020e3cca007c035019202ec04a808f012622ac8f6837b08be00141db8e451e6a3cb47988f0f1e3a098407080b103ed0036003800111360c1435e40098c26063c14785b8800b03dc0a64001801200040068005062a010c01082370096008c0fc80370465002e1c986bb10a24c4441586cd032206c43614009800a003c0004003840a0c5426c8081035500060028001045e003400380f525ba0cac91c802b0eb5000600b800d000200240219143293e073400180110015005e0068001000a527c34d86c7000e1d6c0018dc5085e10c4814835b22060332004c007001a00043ad82930011004625980fb085d0026000800d0022010c8a181cd0b821814a4f869b0d8e001c3ad8003000a40a42598043085e36fc0288136800300142fb800d0022006c00280170002000c35980a90726002435580308013002411880030d661584881847f0a9e02dc1ad80d5075e0eb41d183bf0a92140400f820f09da0d3c3638089060a0fea00fc13b1d363c8c77f84a7127a062a00dc005001a004400b813d000300249c1822700061acc00380610a061a6c00d877902762bf40008537098a080a00bc00d0022002400b823100061acc627801f01520e4c017803197b240a442582ff09da0dcc0e1808b14f900be2b0820d2205007e002800d002204f400bc0030d66001c03080590a064c440038757044612fc2a08a16802300140088007001a1acc03086c70ea603a430280170ef22bf410e8305003d005e0068017000a006e2658152802f005c0088004802f003400280070ea6001c07486050d66018400184d10896132c8af83570b6a030c297400d800a005c006801b045e4b741959239009600ae357802b0c5a4ca42d780630b1a085c17e401b800a005c006801b005e081426c805b055e0124389402f80361ac400b800d250e48cc8a181c129321c1a016c3370119006e00d80050042001400d8205002e00340248023005a1364019802f006212ac7ac82d920361c0c1938ccb09aa08cc4d8852f006e0b0c332403789b2063400e815100f21c7c1d6858a806313641028291064e1c4a017c4d90182036403e402d800a005c212801a80470124022938108461bcc297401b801a008c0028017005a006c01790bb05ae115c9bb82ad0a9a1bf4a3b86f4805f00340118005005a209400dc039003500b6002802d140200b4002800d002e00bc1938329017900be19e80bf067a1e241569143292100b6002820703fe005c006802d064e035c1bd8dbf09961bbc0c18141023a457c7d983b4805b07fc1bd8dbf232a419c04640239ebe001200fc2691511005e002800d000e3d7c5d4400d801a0b4c85d800480234cf4008400d800a003409e819f027a03d40548015862600443178313094204ec0088015185e2ccc65c809700021d2c079938304dd005600883130d8e0f9c00a8249002e34845618d7919de31c46bf846323e20b74370401787ce1b1c250813b1096007c8f18827062e11940518001002e008c9c58bfd012e2c3a011c053149d005e07c8ce4802b1b1c189910322b20d6c11388650fb21b443bd84a11ce20052008c44b06a20ddc0bb400d862600140038d6d08320034007c20509b2020406d80b8801b0c4c0038d0f000a03d40308ab10d8e4e2c42f8cdd1e76132c0188d6526621404285838f1a6d002e18284ac800b002c006800f000a00442e781a70006001c00b8b97009a016c0178c972622))) (q (ReplayFast.packedGroup 2 0x8d41e1831321c2159401a890b047e243c35d9311019e2142004c001000a001c8708003006a032406380c5012a192496e800d09b60814200801511da08fc48791df0016189425b8009130500360008005000e438406380c90c924b740018313001e43842b2800d0a2a0042006c82d006a004c00689f6801f) (q (ReplayFast.packedGroup 1 0x1c6cb8001000a001c0018019004e00241898235001647e401e890a8017000400c8027000608d4003800b065604e42c6400b8006001c0008019004e) (ReplayFast.packedGroup 0 0x80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37466 : (runProg 6 (evenMask 217) (s37466,get4 s37466 0) p37466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 36] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h46 h64 h91 h94 h96 h100 h107 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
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
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37466 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z801 96),Z4716,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R Z1973 u118 118),(R Z5285 u86 86),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2783 62),Z6889,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u100 Z187 100),(R Z3980 u20 20),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1072 u86 86),Z4866,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2160 u58 58),Z5715,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z2944 57),(R Z7116 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4179 u20 20),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u91 Z1392 91) u92 92),(R Z5018 u78 78),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2401,(R Z5797 u107 107),Z2401,Z2401⟩,⟨Z3352,Z7637,Z3352,Z3352⟩⟩,⟨⟨Z581,Z4578,Z581,Z581⟩,⟨Z1755,(R (R Z5159 u20 20) u107 107),Z1755,Z1755⟩,⟨(R Z2581 u58 58),Z5870,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R (R Z4751 u20 20) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2010 71),(R Z5305 u86 86),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2850,Z6932,Z2850,Z2850⟩⟩,⟨⟨(R Z295 u78 78),Z4032,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1143 7),Z4884,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2200,Z5739,Z2200,Z2200⟩,⟨(R u57 Z3029 57),(R Z7172 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,(R Z4228 u86 86),Z436,Z436⟩,⟨(R Z1577 u32 32),(R Z5042 u78 78),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2441,(R Z5814 u107 107),Z2441,Z2441⟩,⟨Z3425,Z7827,Z3425,Z3425⟩⟩,⟨⟨Z638,(R Z4612 u107 107),Z638,Z638⟩,⟨(R u100 Z1846 100),(R Z5177 u20 20),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2623,Z6728,Z2623,Z2623⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R (R Z4775 u86 86) u107 107),Z917,Z917⟩,⟨(R Z2056 u36 36),(R Z5550 u93 93),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2868,Z7031,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z321 71),(R Z4084 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z4900,Z1182,Z1182⟩,⟨Z2254,(R Z5756 u107 107),Z2254,Z2254⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z7288 u116 116),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4403 u93 93),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u1 Z1663 1),(R (R Z5067 u20 20) u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5836,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3472⟩,⟨⟨(R u7 Z707 7),Z4648,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1879,(R (R (R Z5226 u86 86) u93 93) u107 107),Z1879,Z1879⟩,⟨(R Z2663 u116 116),Z6767,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1002,(R Z4824 u93 93),Z1002,Z1002⟩,⟨Z2083,(R Z5575 u93 93),Z2083,Z2083⟩,⟨(R Z2899 u64 64),Z7064,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4124 u20 20) u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z4928 u78 78) u86 86) u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2295,Z5779,Z2295,Z2295⟩,⟨Z3255,Z7508,Z3255,Z3255⟩⟩,⟨⟨Z553,Z4540,Z553,Z553⟩,⟨Z1732,(R Z5142 u20 20),Z1732,Z1732⟩,⟨(R u121 Z2538 121),Z5853,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3527⟩,⟨⟨(R u71 Z746 71),Z4683,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1922,(R (R Z5268 u86 86) u107 107),Z1922,Z1922⟩,⟨Z2741,Z6833,Z2741,Z2741⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z806 u78 78),Z4730,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1977,(R Z5293 u86 86),Z1977,Z1977⟩,⟨(R u62 Z2790 62),Z6894,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4009,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z4870 u107 107),Z1079,Z1079⟩,⟨Z2166,(R Z5720 u107 107),Z2166,Z2166⟩,⟨(R (R u57 Z2948 57) u58 58),Z7141,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4183 u20 20),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1459,(R (R Z5022 u78 78) u107 107),Z1459,Z1459⟩,⟨Z2411,(R Z5801 u107 107),Z2411,Z2411⟩,⟨Z3359,Z7672,Z3359,Z3359⟩⟩,⟨⟨(R Z593 u92 92),Z4586,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1765,(R (R Z5163 u20 20) u107 107),Z1765,Z1765⟩,⟨Z2596,Z6047,Z2596,Z2596⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3809,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z873 26),(R (R Z4759 u20 20) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u71 Z2018 71),(R Z5309 u86 86),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2854,Z6955,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z304 7),Z4039,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z4888,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2210,Z5744,Z2210,Z2210⟩,⟨(R u121 Z3046 121),Z7208,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4240 u86 86),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u96 (R u91 Z1585 91) 96),(R Z5046 u78 78),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R Z2450 u107 107),Z5818,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3441,Z7837,Z3441,Z3441⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4619 u107 107),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u100 Z1853 100),(R Z5181 u20 20),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2634,Z6740,Z2634,Z2634⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3839,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z4779 u86 86),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u100 Z2062 100),(R (R Z5556 u93 93) u107 107),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2874,Z7038,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z326 71),(R Z4093 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R (R Z4904 u20 20) u78 78) u86 86),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2267 u36 36),(R Z5760 u107 107),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7301,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z515,(R Z4414 u93 93),Z515,Z515⟩,⟨(R u65 Z1689 65),(R (R Z5071 u20 20) u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5840,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3491⟩,⟨⟨(R u7 Z716 7),Z4656,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1897,(R (R Z5232 u86 86) u93 93),Z1897,Z1897⟩,⟨Z2668,Z6778,Z2668,Z2668⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1019 u116 116),Z4853,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u57 Z2095 57),(R Z5580 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2914,Z7070,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z342 7),(R Z4152 u20 20),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R Z4935 u78 78) u86 86),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R Z2318 u46 46),Z5783,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7520 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u28 Z558 28),Z4548,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1738 u36 36),(R Z5146 u20 20),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2547 121),Z5857,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3546⟩,⟨⟨Z754,Z4692,Z754,Z754⟩,⟨Z1927,(R Z5273 u86 86),Z1927,Z1927⟩,⟨Z2758,Z6866,Z2758,Z2758⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z4741 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),(R Z5297 u86 86),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2827,Z6898,Z2827,Z2827⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4014 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u30 30),(R Z4874 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5730,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z2961 121),Z7158,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4210 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),(R Z5029 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2425,(R Z5806 u107 107),Z2425,Z2425⟩,⟨Z3382,Z7724,Z3382,Z3382⟩⟩,⟨⟨(R Z597 u92 92),(R Z4594 u107 107),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1789 u36 36),(R Z5167 u20 20),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6183,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3822,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z894,(R Z4763 u20 20),Z894,Z894⟩,⟨(R u71 Z2023 71),(R Z5535 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2858,Z6976,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z310 7),Z4046,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1165 71),Z4892,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2214,Z5748,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7223,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4249 u86 86),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u91 Z1597 91),(R Z5055 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2454,Z5823,Z2454,Z2454⟩,⟨Z3447,(R Z7846 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z657,Z4631,Z657,Z657⟩,⟨(R u100 Z1862 100),(R Z5186 u20 20),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2655,Z6751,Z2655,Z2655⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z948 91),(R Z4783 u86 86),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z2070,(R Z5566 u93 93),Z2070,Z2070⟩,⟨Z2878,Z7049,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z330 71),(R Z4103 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1225 96),(R (R Z4914 u20 20) u78 78),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u100 Z2282 100),Z5770,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7337,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u91 Z522 91),Z4516,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u65 Z1698 65),(R (R Z5108 u20 20) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5844,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3503⟩,⟨⟨(R u7 Z723 7),Z4666,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1902,(R (R Z5259 u86 86) u107 107),Z1902,Z1902⟩,⟨(R (R Z2690 u20 20) u36 36),Z6812,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3707⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3882,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1023,Z4858,Z1023,Z1023⟩,⟨(R u121 Z2119 121),(R Z5584 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7081,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4162 u20 20),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1384 91),(R (R Z4977 u78 78) u93 93),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2334,Z5787,Z2334,Z2334⟩,⟨Z3319,(R Z7562 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z564,Z4562,Z564,Z564⟩,⟨Z1744,(R Z5151 u20 20),Z1744,Z1744⟩,⟨Z2556,Z5862,Z2556,Z2556⟩,Z3551⟩,⟨⟨Z771,Z4700,Z771,Z771⟩,⟨Z1937,(R (R Z5277 u86 86) u107 107),Z1937,Z1937⟩,⟨(R (R Z2767 u118 118) u125 125),Z6878,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z4746 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),(R Z5301 u86 86),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2842,Z6920,Z2842,Z2842⟩⟩,⟨⟨Z268,Z4024,Z268,Z268⟩,⟨(R u7 Z1135 7),Z4878,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2191,Z5735,Z2191,Z2191⟩,⟨Z3018,Z7167,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4219 u86 86) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1568,(R Z5038 u78 78),Z1568,Z1568⟩,⟨Z2430,(R Z5810 u107 107),Z2430,Z2430⟩,⟨Z3388,(R Z7792 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z615,(R Z4603 u107 107),Z615,Z615⟩,⟨(R u100 Z1794 100),(R Z5173 u20 20),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2616,Z6715,Z2616,Z2616⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z913 u86 86),(R Z4767 u20 20),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2050,(R Z5541 u93 93),Z2050,Z2050⟩,⟨Z2863,Z6981,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4055 u78 78) u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z4896,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2246,Z5752,Z2246,Z2246⟩,⟨(R u28 Z3091 28),Z7231,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4386 u93 93) u107 107),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 Z1640 96),(R (R Z5063 u20 20) u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2472,Z5827,Z2472,Z2472⟩,Z3456⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4642,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5191 u20 20),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2659,Z6758,Z2659,Z2659⟩,Z3666⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨(R u91 Z961 91),(R Z4818 u93 93),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u100 Z2074 100),(R Z5571 u93 93),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2885,Z7054,Z2885,Z2885⟩⟩,⟨⟨Z334,(R Z4114 u78 78),Z334,Z334⟩,⟨(R Z1231 u86 86),(R (R Z4918 u20 20) u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u100 Z2286 100),Z5775,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3233 u64 64),(R Z7393 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z546,Z4528,Z546,Z546⟩,⟨(R u65 Z1704 65),(R (R Z5113 u20 20) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2515 57),Z5848,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3519⟩,⟨⟨(R u71 Z739 71),Z4675,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1914,(R Z5264 u86 86),Z1914,Z1914⟩,⟨Z2729,Z6822,Z2729,Z2729⟩,Z3713⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3947,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1046,Z4862,Z1046,Z1046⟩,⟨Z2145,Z5711,Z2145,Z2145⟩,⟨(R u57 Z2940 57),Z7091,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4171 u20 20),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u91 Z1388 91) u92 92),(R Z5013 u78 78),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5793 u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3328,Z7577,Z3328,Z3328⟩⟩,⟨⟨Z574,Z4570,Z574,Z574⟩,⟨(R u100 Z1751 100),(R Z5155 u20 20),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2564,Z5866,Z2564,Z2564⟩,Z3568⟩,⟨⟨(R Z784 u32 32),Z4706,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1949 u46 46),(R (R Z5281 u86 86) u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2774 62),Z6885,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z802,Z4720,Z802,Z802⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5289 u86 86),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 Z2786 62),Z6890,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z188,(R Z3984 u86 86),Z188,Z188⟩,⟨(R (R Z1073 u86 86) u93 93),Z4867,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5716,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),Z7117,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z386,(R Z4180 u20 20),Z386,Z386⟩,⟨(R u91 Z1393 91),(R Z5019 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2402,(R Z5798 u107 107),Z2402,Z2402⟩,⟨Z3353,Z7639,Z3353,Z3353⟩⟩,⟨⟨Z583,Z4580,Z583,Z583⟩,⟨Z1756,(R (R Z5160 u20 20) u107 107),Z1756,Z1756⟩,⟨(R Z2582 u58 58),Z5871,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R Z4754 u20 20) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2012 71),(R Z5306 u86 86),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2851,Z6934,Z2851,Z2851⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4036,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u7 Z1145 7),Z4885,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2204,Z5740,Z2204,Z2204⟩,⟨(R u57 Z3030 57),Z7185,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z440,(R Z4232 u86 86),Z440,Z440⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z5043 u78 78),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2443,(R Z5815 u107 107),Z2443,Z2443⟩,⟨Z3427,(R Z7828 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4614 u107 107),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u100 Z1848 100),(R Z5178 u20 20),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2629,Z6731,Z2629,Z2629⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z4776 u86 86),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u100 Z2057 100),(R (R Z5551 u93 93) u107 107),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2869,(R Z7032 u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4086 u78 78) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4901,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2255,(R Z5757 u107 107),Z2255,Z2255⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z7290 u116 116),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z493,(R Z4404 u93 93),Z493,Z493⟩,⟨(R u1 Z1666 1),(R (R Z5068 u20 20) u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,Z5837,Z2485,Z2485⟩,Z3473⟩,⟨⟨(R u7 Z710 7),Z4652,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1893,(R (R Z5227 u86 86) u93 93),Z1893,Z1893⟩,⟨(R Z2664 u116 116),Z6772,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1008,Z4849,Z1008,Z1008⟩,⟨(R u57 Z2086 57),(R Z5576 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2900 u64 64),(R Z7066 u116 116),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4136 u20 20) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 (R u26 Z1290 26) 28),(R (R Z4930 u78 78) u86 86),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2310,Z5780,Z2310,Z2310⟩,⟨Z3257,(R Z7510 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u28 Z554 28),Z4541,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1734 u36 36),(R Z5143 u20 20),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2541 121),Z5854,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3531⟩,⟨⟨(R u71 Z748 71),Z4684,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1923,(R Z5270 u86 86),Z1923,Z1923⟩,⟨Z2743,Z6849,Z2743,Z2743⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,Z4732,Z811,Z811⟩,⟨(R u7 Z1981 7),(R Z5294 u86 86),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2792 62),Z6895,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4010,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z4871 u107 107),Z1082,Z1082⟩,⟨Z2171,(R Z5722 u107 107),Z2171,Z2171⟩,⟨(R u121 Z2955 121),(R Z7143 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4184 u20 20),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R (R Z5024 u78 78) u107 107),Z1461,Z1461⟩,⟨Z2413,(R Z5802 u107 107),Z2413,Z2413⟩,⟨Z3375,Z7682,Z3375,Z3375⟩⟩,⟨⟨Z594,Z4588,Z594,Z594⟩,⟨Z1779,(R (R Z5164 u20 20) u107 107),Z1779,Z1779⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6147,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z881 26),(R Z4760 u20 20),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u71 Z2019 71),(R Z5310 u86 86),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2855,Z6956,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z305 7),Z4040,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),Z4889,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2211,Z5745,Z2211,Z2211⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7219,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z453,(R Z4244 u86 86),Z453,Z453⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5049 u78 78),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2451,Z5820,Z2451,Z2451⟩,⟨Z3443,(R Z7838 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z651 u93 93),(R Z4620 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u100 Z1855 100),(R Z5182 u20 20),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2635,Z6744,Z2635,Z2635⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z943 u27 27),(R Z4780 u86 86),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u100 Z2067 100),(R (R Z5557 u93 93) u107 107),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2875,Z7040,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z327 71),(R Z4095 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 Z1213 96),(R (R Z4910 u20 20) u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u100 Z2279 100),Z5761,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7303,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4416 u93 93),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u65 Z1692 65),(R (R Z5072 u20 20) u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5841,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3498⟩,⟨⟨(R u7 Z719 7),Z4660,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1898,(R (R Z5233 u86 86) u93 93),Z1898,Z1898⟩,⟨Z2671,Z6781,Z2671,Z2671⟩,Z3692⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨(R (R Z1020 u92 92) u116 116),Z4854,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u57 Z2099 57),(R Z5581 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7076,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4154 u20 20) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1378 91),(R (R Z4936 u78 78) u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2319 u46 46),Z5784,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3263 u125 125),Z7535,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4554 u107 107),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u100 Z1740 100),(R Z5147 u20 20),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2548 121),Z5858,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3547⟩,⟨⟨Z758,Z4695,Z758,Z758⟩,⟨Z1928,(R Z5274 u86 86),Z1928,Z1928⟩,⟨Z2761,Z6868,Z2761,Z2761⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z4742 u78 78) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),(R Z5298 u86 86),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2830,(R Z6899 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4016 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1102 u30 30),(R Z4875 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2186 u122 122),Z5732,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2962 121),(R Z7161 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4212 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),(R Z5031 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2426,(R Z5807 u107 107),Z2426,Z2426⟩,⟨Z3384,(R Z7728 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z598 u92 92),(R Z4596 u107 107),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1790 u36 36),(R Z5169 u20 20),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6395 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3608⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨Z906,(R Z4764 u20 20),Z906,Z906⟩,⟨Z2024,(R Z5536 u93 93),Z2024,Z2024⟩,⟨Z2859,Z6977,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z314 7),Z4048,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z4893,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,Z5749,Z2242,Z2242⟩,⟨Z3071,Z7224,Z3071,Z3071⟩⟩,⟨⟨Z470,(R Z4251 u86 86),Z470,Z470⟩,⟨(R u91 Z1598 91),(R Z5056 u78 78),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2459,Z5824,Z2459,Z2459⟩,⟨Z3451,(R Z7849 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z663,Z4632,Z663,Z663⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5187 u20 20),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2656,Z6752,Z2656,Z2656⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z952 91),(R Z4815 u93 93),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2071,(R Z5567 u93 93),Z2071,Z2071⟩,⟨Z2879,Z7050,Z2879,Z2879⟩⟩,⟨⟨(R u71 Z331 71),(R Z4104 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1226 96),(R (R Z4915 u20 20) u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u100 Z2283 100),Z5771,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3211,Z7342,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z525 91),(R Z4518 u107 107),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u65 Z1700 65),(R (R Z5109 u20 20) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z5845,Z2507,Z2507⟩,Z3505⟩,⟨⟨(R u7 Z725 7),Z4668,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1903,(R Z5261 u86 86),Z1903,Z1903⟩,⟨(R (R Z2691 u20 20) u36 36),Z6815,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3883,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1027,(R Z4859 u107 107),Z1027,Z1027⟩,⟨(R u121 Z2126 121),(R Z5585 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7083,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4165 u20 20),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1385 91),(R (R Z4978 u78 78) u93 93),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2336,Z5788,Z2336,Z2336⟩,⟨Z3321,Z7563,Z3321,Z3321⟩⟩,⟨⟨(R u28 Z565 28),Z4564,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1746,(R Z5152 u20 20),Z1746,Z1746⟩,⟨Z2560,Z5863,Z2560,Z2560⟩,Z3563⟩,⟨⟨Z773,Z4701,Z773,Z773⟩,⟨(R Z1945 u46 46),(R (R Z5278 u86 86) u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6882,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4748 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),(R Z5302 u86 86),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2846,Z6926,Z2846,Z2846⟩⟩,⟨⟨Z270,Z4028,Z270,Z270⟩,⟨(R u7 Z1137 7),Z4880,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z5736,Z2194,Z2194⟩,⟨(R u57 Z3019 57),(R Z7168 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4220 u86 86) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1569,(R Z5039 u78 78),Z1569,Z1569⟩,⟨Z2431,(R Z5811 u107 107),Z2431,Z2431⟩,⟨Z3390,Z7812,Z3390,Z3390⟩⟩,⟨⟨Z620,(R Z4604 u107 107),Z620,Z620⟩,⟨(R u100 Z1797 100),(R Z5174 u20 20),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2619,Z6719,Z2619,Z2619⟩,Z3612⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z914 u90 90),(R (R Z4770 u86 86) u93 93),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2052 u36 36),(R (R Z5542 u93 93) u107 107),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2864,Z6988,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4056 u78 78) u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z4897,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2248,(R Z5753 u107 107),Z2248,Z2248⟩,⟨(R (R Z3092 u58 58) u64 64),Z7241,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4392 u93 93),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R (R Z5064 u20 20) u86 86) u107 107),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5831,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3458⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4644,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5192 u20 20),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R Z2660 u116 116),Z6760,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z966,(R Z4819 u93 93),Z966,Z966⟩,⟨(R u100 Z2075 100),(R Z5572 u93 93),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2888,Z7056,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z335 7),(R Z4116 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z4919 u20 20) u78 78),Z1235,Z1235⟩,⟨Z2287,Z5776,Z2287,Z2287⟩,⟨(R Z3234 u64 64),Z7408,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u28 Z549 28),Z4532,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1712,(R (R Z5114 u20 20) u93 93),Z1712,Z1712⟩,⟨(R u57 Z2516 57),Z5849,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3521⟩,⟨⟨(R u71 Z740 71),Z4676,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1919,(R Z5265 u86 86),Z1919,Z1919⟩,⟨Z2735,Z6823,Z2735,Z2735⟩,Z3715⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3966,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1049,Z4863,Z1049,Z1049⟩,⟨Z2151,Z5712,Z2151,Z2151⟩,⟨(R u57 Z2941 57),(R Z7093 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4172 u20 20),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u91 Z1389 91) u92 92),(R Z5014 u78 78),(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5794 u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3335,Z7615,Z3335,Z3335⟩⟩,⟨⟨Z576,Z4571,Z576,Z576⟩,⟨(R u100 Z1752 100),(R Z5156 u20 20),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2570,Z5867,Z2570,Z2570⟩,Z3570⟩,⟨⟨(R u96 Z790 96),Z4707,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1950 u46 46),(R (R Z5282 u86 86) u107 107),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2777 62),Z6886,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z803 96),Z4724,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5290 u86 86),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 Z2787 62),Z6892,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z194,(R Z3996 u93 93),Z194,Z194⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z4868 u107 107),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5718 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),Z7124,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,(R Z4181 u20 20),Z387,Z387⟩,⟨(R u28 (R u26 Z1410 26) 28),(R Z5020 u78 78),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2404,(R Z5799 u107 107),Z2404,Z2404⟩,⟨Z3355,(R Z7641 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z585,Z4582,Z585,Z585⟩,⟨Z1758,(R (R Z5161 u20 20) u107 107),Z1758,Z1758⟩,⟨(R Z2585 u58 58),Z5872,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,(R Z4757 u20 20),Z859,Z859⟩,⟨(R u71 Z2013 71),(R Z5307 u86 86),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2852,Z6940,Z2852,Z2852⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4037,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u7 Z1146 7),Z4886,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,Z5741,Z2207,Z2207⟩,⟨(R u57 Z3032 57),Z7189,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4235 u86 86),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z1579 u27 27),(R Z5044 u78 78),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2448 u107 107),(R Z5816 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3428,Z7831,Z3428,Z3428⟩⟩,⟨⟨(R Z647 u78 78),(R Z4616 u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u100 Z1849 100),(R Z5179 u20 20),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2632,Z6733,Z2632,Z2632⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R Z4777 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2058,(R (R Z5552 u93 93) u107 107),Z2058,Z2058⟩,⟨Z2872,(R Z7034 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4088 u78 78) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u20 20),Z4902,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2258,(R Z5758 u107 107),Z2258,Z2258⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z7293,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z500,(R Z4408 u93 93),Z500,Z500⟩,⟨(R u1 Z1668 1),(R (R Z5069 u20 20) u86 86),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2487,Z5838,Z2487,Z2487⟩,Z3475⟩,⟨⟨(R u7 Z713 7),Z4654,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1894,(R (R Z5228 u86 86) u93 93),Z1894,Z1894⟩,⟨Z2665,Z6773,Z2665,Z2665⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1017 u92 92),(R Z4850 u107 107),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2089 57),(R Z5578 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2902 u64 64),Z7067,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4148 u20 20),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R (R Z4931 u78 78) u86 86),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2313,Z5781,Z2313,Z2313⟩,⟨(R (R Z3258 u125 125) u128 128),Z7511,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z555,Z4544,Z555,Z555⟩,⟨(R Z1735 u36 36),(R Z5144 u20 20),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2542 121),Z5855,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3534⟩,⟨⟨(R u71 Z749 71),Z4686,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1924,(R Z5271 u86 86),Z1924,Z1924⟩,⟨Z2744,Z6856,Z2744,Z2744⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R Z4733 u20 20) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),(R Z5295 u86 86),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,Z6896,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4011,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z4872 u107 107),Z1088,Z1088⟩,⟨Z2177,(R Z5723 u107 107),Z2177,Z2177⟩,⟨(R u121 Z2956 121),Z7155,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4186 u20 20),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1464,(R (R Z5026 u78 78) u107 107),Z1464,Z1464⟩,⟨Z2418,(R Z5804 u107 107),Z2418,Z2418⟩,⟨Z3376,(R Z7683 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z595 u92 92),(R Z4590 u107 107),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1787 u36 36),(R Z5165 u20 20),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6155,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z882 26),(R Z4761 u20 20),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2021 71),(R Z5311 u86 86),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2856,(R Z6957 u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z306 7),Z4042,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z4890,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,Z5746,Z2212,Z2212⟩,⟨(R u121 Z3055 121),Z7220,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4245 u86 86),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u96 Z1588 96),(R Z5052 u78 78),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2452 u107 107),Z5821,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3445,(R Z7840 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z653,Z4624,Z653,Z653⟩,⟨(R u100 Z1857 100),(R Z5184 u20 20),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2651,Z6748,Z2651,Z2651⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z945 91),(R Z4781 u86 86),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u100 Z2068 100),(R Z5564 u93 93),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2876,Z7041,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z328 71),(R Z4096 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1215,(R (R Z4911 u20 20) u78 78),Z1215,Z1215⟩,⟨Z2280,Z5768,Z2280,Z2280⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7308,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4418 u93 93),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u65 Z1694 65),(R (R Z5105 u20 20) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5842,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3500⟩,⟨⟨(R u7 Z720 7),Z4662,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1899,(R (R Z5234 u86 86) u93 93),Z1899,Z1899⟩,⟨Z2677,Z6802,Z2677,Z2677⟩,Z3694⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3880,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1021 u92 92) u116 116),Z4856,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u121 Z2115 121),(R Z5582 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7077,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4156 u20 20) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1379 91),(R (R Z4972 u78 78) u93 93),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2320 u46 46),Z5785,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3317,Z7558,Z3317,Z3317⟩⟩,⟨⟨(R u28 Z562 28),(R Z4556 u107 107),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u100 Z1741 100),(R (R Z5148 u20 20) u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2550 121),Z5860,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3548⟩,⟨⟨Z762,Z4696,Z762,Z762⟩,⟨Z1931,(R Z5275 u86 86),Z1931,Z1931⟩,⟨Z2764,Z6869,Z2764,Z2764⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4744 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),(R Z5299 u86 86),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2833,Z6900,Z2833,Z2833⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4020,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z4876,Z1129,Z1129⟩,⟨(R (R Z2187 u110 110) u122 122),Z5733,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z2963 121),Z7163,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4216 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),(R Z5036 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2427,(R Z5808 u107 107),Z2427,Z2427⟩,⟨Z3385,(R Z7730 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z599,(R Z4600 u107 107),Z599,Z599⟩,⟨Z1791,(R Z5170 u20 20),Z1791,Z1791⟩,⟨Z2613,Z6713,Z2613,Z2613⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4765 u20 20),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2030,(R Z5539 u93 93),Z2030,Z2030⟩,⟨Z2860,Z6978,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4052 u20 20) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z4894,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,Z5750,Z2243,Z2243⟩,⟨(R u28 Z3080 28),(R Z7225 u116 116),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z481,(R Z4380 u93 93),Z481,Z481⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z5059 u20 20) u86 86) u93 93),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2461,Z5825,Z2461,Z2461⟩,⟨Z3452,(R Z7852 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R Z674 u46 46),Z4636,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u100 Z1866 100),(R Z5188 u20 20),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2657,Z6756,Z2657,Z2657⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z954 91),(R Z4816 u93 93),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2072,(R Z5569 u93 93),Z2072,Z2072⟩,⟨Z2881,(R Z7051 u116 116),Z2881,Z2881⟩⟩,⟨⟨(R u71 Z332 71),(R Z4108 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1227,(R (R Z4916 u20 20) u78 78),Z1227,Z1227⟩,⟨Z2284,Z5772,Z2284,Z2284⟩,⟨Z3231,Z7389,Z3231,Z3231⟩⟩,⟨⟨(R u91 Z531 91),(R Z4520 u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u65 Z1701 65),(R (R Z5111 u20 20) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),Z5846,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3506⟩,⟨⟨(R u71 Z733 71),Z4670,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1905,(R Z5262 u86 86),Z1905,Z1905⟩,⟨(R (R Z2692 u20 20) u36 36),Z6818,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3884,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1032,Z4860,Z1032,Z1032⟩,⟨(R u121 Z2128 121),(R Z5586 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2938 57),Z7084,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4167 u20 20),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1386 91),(R Z5010 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2339,(R Z5790 u107 107),Z2339,Z2339⟩,⟨Z3322,(R Z7564 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u28 Z566 28),Z4568,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1749 100),(R Z5153 u20 20),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2561,Z5864,Z2561,Z2561⟩,Z3564⟩,⟨⟨(R Z779 u32 32),Z4703,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1946 u46 46),(R (R Z5279 u86 86) u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6883 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4749 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),(R Z5303 u86 86),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2848,Z6928,Z2848,Z2848⟩⟩,⟨⟨Z286,Z4030,Z286,Z286⟩,⟨(R u7 Z1139 7),Z4882,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z5737,Z2196,Z2196⟩,⟨(R u57 Z3020 57),Z7169,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4224 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5040 u78 78),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2435,(R Z5812 u107 107),Z2435,Z2435⟩,⟨Z3422,(R Z7815 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z621,(R Z4608 u107 107),Z621,Z621⟩,⟨(R Z1817 u107 107),(R Z5175 u20 20),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2620,Z6724,Z2620,Z2620⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4773 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2053 u36 36),(R Z5544 u93 93),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2865,(R Z6990 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4068 u78 78) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z4898,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2249,(R Z5754 u107 107),Z2249,Z2249⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7275,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4394 u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z5065 u20 20) u86 86),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5833,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3469⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4645,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u100 Z1870 100) u116 116),(R (R Z5224 u86 86) u93 93),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R Z2661 u116 116),Z6761,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z997,(R Z4820 u93 93),Z997,Z997⟩,⟨Z2076,(R Z5573 u93 93),Z2076,Z2076⟩,⟨Z2890,Z7062,Z2890,Z2890⟩⟩,⟨⟨(R u7 Z336 7),(R Z4118 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z4923 u78 78) u86 86) u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u100 Z2288 100),Z5777,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R Z3235 u64 64),Z7433,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z551,Z4535,Z551,Z551⟩,⟨Z1720,(R (R Z5139 u20 20) u107 107),Z1720,Z1720⟩,⟨(R u57 Z2518 57),Z5850,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3522⟩,⟨⟨(R u71 Z742 71),Z4680,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1920,(R Z5266 u86 86),Z1920,Z1920⟩,⟨Z2738,Z6826,Z2738,Z2738⟩,Z3716⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z3976 u78 78),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1062,Z4864,Z1062,Z1062⟩,⟨(R (R Z2157 u46 46) u58 58),Z5713,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2942 57),Z7103,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4176 u20 20),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u91 Z1390 91) u92 92),(R Z5015 u78 78),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5795 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3337,Z7627,Z3337,Z3337⟩⟩,⟨⟨Z577,Z4572,Z577,Z577⟩,⟨(R u100 Z1753 100),(R (R Z5157 u20 20) u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2572,Z5868,Z2572,Z2572⟩,Z3581⟩,⟨⟨Z791,Z4708,Z791,Z791⟩,⟨Z1951,(R (R Z5283 u86 86) u107 107),Z1951,Z1951⟩,⟨(R u62 Z2780 62),Z6887,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z804 96),Z4726,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5292 u86 86),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 Z2789 62),Z6893,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4008,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z4869 u107 107),Z1077,Z1077⟩,⟨Z2164,(R Z5719 u107 107),Z2164,Z2164⟩,⟨(R u57 Z2947 57),(R Z7126 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4182 u20 20),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R Z5021 u78 78) u107 107),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,⟨Z2407,(R Z5800 u107 107),Z2407,Z2407⟩,⟨Z3357,Z7642,Z3357,Z3357⟩⟩,⟨⟨Z590,Z4584,Z590,Z590⟩,⟨Z1763,(R (R Z5162 u20 20) u107 107),Z1763,Z1763⟩,⟨(R Z2586 u58 58),Z6031,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R Z4758 u20 20),Z864,Z864⟩,⟨(R u71 Z2016 71),(R Z5308 u86 86),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2853,Z6942,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z302 7),Z4038,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),Z4887,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2209,Z5742,Z2209,Z2209⟩,⟨(R u121 Z3045 121),Z7195,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4236 u86 86),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5045 u78 78),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R Z2449 u107 107),Z5817,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3430,Z7834,Z3430,Z3430⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4618 u107 107),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u100 Z1851 100),(R Z5180 u20 20),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2633,Z6736,Z2633,Z2633⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4778 u86 86),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u100 Z2061 100),(R (R Z5553 u93 93) u107 107),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2873,Z7035,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z325 71),(R Z4092 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z4903,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2261,(R Z5759 u107 107),Z2261,Z2261⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7295,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4412 u93 93),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u1 Z1672 1),(R (R Z5070 u20 20) u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z5839,Z2489,Z2489⟩,Z3489⟩,⟨⟨(R u7 Z714 7),Z4655,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1895,(R (R Z5229 u86 86) u93 93),Z1895,Z1895⟩,⟨Z2667,Z6776,Z2667,Z2667⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1018 u92 92) u116 116),Z4852,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u57 Z2093 57),(R Z5579 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2904 u64 64),Z7068,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4150 u20 20),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R (R Z4934 u78 78) u86 86),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R Z2316 u46 46),Z5782,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7518,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u28 Z556 28),Z4546,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1736 u36 36),(R Z5145 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2544 121),Z5856,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3545⟩,⟨⟨(R u71 Z751 71),Z4688,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1925,(R Z5272 u86 86),Z1925,Z1925⟩,⟨Z2757,Z6863,Z2757,Z2757⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R Z4734 u78 78) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),(R Z5296 u86 86),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2826,Z6897,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4012,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u30 30),(R Z4873 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5724 u107 107),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z2957 121),(R Z7156 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4188 u20 20),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),(R (R Z5027 u78 78) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2420,(R Z5805 u107 107),Z2420,Z2420⟩,⟨Z3378,(R Z7685 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z596 u92 92),(R Z4592 u107 107),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1788 u36 36),(R Z5166 u20 20),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6163 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),(R Z4762 u20 20),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2022 71),(R Z5312 u86 86),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2857,(R Z6969 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z309 7),Z4044,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),Z4891,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2213,Z5747,Z2213,Z2213⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7222,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4248 u86 86),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u96 Z1589 96),(R Z5054 u78 78),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2453 u107 107),Z5822,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3446,Z7843,Z3446,Z3446⟩⟩,⟨⟨Z654,Z4628,Z654,Z654⟩,⟨(R u100 Z1859 100),(R Z5185 u20 20),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2652,Z6749,Z2652,Z2652⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z947,(R Z4782 u86 86),Z947,Z947⟩,⟨(R u100 Z2069 100),(R Z5565 u93 93),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2877,Z7046,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z329 71),(R Z4100 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 Z1217 96),(R (R (R Z4912 u20 20) u78 78) u107 107),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2281,Z5769,Z2281,Z2281⟩,⟨(R u62 Z3181 62),Z7316,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4420 u93 93),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u65 Z1695 65),(R (R (R Z5106 u20 20) u93 93) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2505 u128 128),Z5843,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3501⟩,⟨⟨(R u7 Z722 7),Z4664,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1900,(R Z5258 u86 86),Z1900,Z1900⟩,⟨(R (R Z2689 u20 20) u36 36),Z6806,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3696⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3881,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1022 u92 92) u116 116),Z4857,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u121 Z2117 121),(R Z5583 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7078,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4160 u20 20),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1381 91),(R (R Z4973 u78 78) u93 93),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2332,Z5786,Z2332,Z2332⟩,⟨Z3318,Z7561,Z3318,Z3318⟩⟩,⟨⟨(R u28 Z563 28),Z4560,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1743,(R Z5150 u20 20),Z1743,Z1743⟩,⟨(R u121 Z2551 121),Z5861,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3550⟩,⟨⟨Z765,Z4699,Z765,Z765⟩,⟨Z1936,(R Z5276 u86 86),Z1936,Z1936⟩,⟨(R (R Z2766 u118 118) u125 125),Z6871,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4745 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),(R Z5300 u86 86),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2836,Z6918,Z2836,Z2836⟩⟩,⟨⟨Z267,Z4022,Z267,Z267⟩,⟨(R u7 Z1132 7),Z4877,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5734,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7165 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4217 u86 86) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z5037 u78 78),Z1553,Z1553⟩,⟨Z2429,(R Z5809 u107 107),Z2429,Z2429⟩,⟨Z3386,Z7791,Z3386,Z3386⟩⟩,⟨⟨Z609,(R Z4602 u107 107),Z609,Z609⟩,⟨(R u100 Z1792 100),(R Z5172 u20 20),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2614,Z6714,Z2614,Z2614⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4766 u20 20),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z2044,(R Z5540 u93 93),Z2044,Z2044⟩,⟨Z2862,(R Z6980 u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4053 u78 78) u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z4895,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2245,Z5751,Z2245,Z2245⟩,⟨(R u28 Z3081 28),Z7226,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4384 u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5062 u20 20) u86 86),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2463,Z5826,Z2463,Z2463⟩,Z3454⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4640,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5190 u20 20),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2658,Z6757,Z2658,Z2658⟩,Z3665⟩⟩,⟨⟨⟨Z87,Z3862,Z87,Z87⟩,⟨(R u91 Z958 91),(R (R Z4817 u93 93) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u100 Z2073 100),(R Z5570 u93 93),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2884,Z7053,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z333 71),(R Z4112 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u96 Z1228 96),(R (R Z4917 u20 20) u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u100 Z2285 100),Z5773,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3232 u64 64),Z7392,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z541 u107 107),Z4524,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u65 Z1703 65),(R (R Z5112 u20 20) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z5847,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3517⟩,⟨⟨(R u71 Z736 71),Z4672,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1911,(R Z5263 u86 86),Z1911,Z1911⟩,⟨Z2719,Z6820,Z2719,Z2719⟩,Z3712⟩⟩,⟨⟨⟨Z181,Z3885,Z181,Z181⟩,⟨Z1044,Z4861,Z1044,Z1044⟩,⟨(R Z2131 u107 107),(R Z5708 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2939 57),Z7086,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4168 u20 20),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1387 91),(R (R Z5012 u78 78) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5791 u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3326,(R Z7566 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z573,Z4569,Z573,Z573⟩,⟨(R u100 Z1750 100),(R Z5154 u20 20),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2563,Z5865,Z2563,Z2563⟩,Z3566⟩,⟨⟨(R Z783 u32 32),Z4704,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1948 u46 46),(R (R Z5280 u86 86) u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2771 u125 125),Z6884,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z4750 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2007 71),(R Z5304 u86 86),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2849,Z6929,Z2849,Z2849⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4031,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1141 7),Z4883,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z5738,Z2198,Z2198⟩,⟨(R u57 Z3021 57),(R Z7170 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4226 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1576 u27 27) u32 32),(R Z5041 u78 78),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2437,(R Z5813 u107 107),Z2437,Z2437⟩,⟨Z3424,Z7816,Z3424,Z3424⟩⟩,⟨⟨Z625,(R Z4610 u107 107),Z625,Z625⟩,⟨(R u100 Z1845 100),(R Z5176 u20 20),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2621,Z6725,Z2621,Z2621⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z4774 u86 86),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R Z2055 u36 36),(R Z5549 u93 93),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2866,Z7028,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z320 71),(R Z4080 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1177,Z4899,Z1177,Z1177⟩,⟨Z2252,(R Z5755 u107 107),Z2252,Z2252⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z7287,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4396 u93 93),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1659,(R (R Z5066 u20 20) u86 86),Z1659,Z1659⟩,⟨(R (R Z2478 u46 46) u64 64),Z5834,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3471⟩,⟨⟨Z705,Z4646,Z705,Z705⟩,⟨Z1871,(R (R Z5225 u86 86) u93 93),Z1871,Z1871⟩,⟨(R Z2662 u116 116),Z6766,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,(R Z4823 u93 93),Z999,Z999⟩,⟨Z2080,(R Z5574 u93 93),Z2080,Z2080⟩,⟨Z2897,Z7063,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z337 7),(R Z4120 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4927 u78 78) u86 86),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2291 u107 107),Z5778,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3254,Z7506,Z3254,Z3254⟩⟩,⟨⟨(R u28 Z552 28),Z4536,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1729,(R Z5141 u20 20),Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z5852,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3524⟩,⟨⟨(R u71 Z745 71),Z4681,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1921,(R Z5267 u86 86),Z1921,Z1921⟩,⟨Z2740,Z6828,Z2740,Z2740⟩,Z3719⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z3978 u20 20),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4865,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5714,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2943 57),Z7114,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4177 u20 20),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R u91 Z1391 91) u92 92),(R Z5016 u78 78),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R Z2347 u125 125),(R Z5796 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3351,(R Z7628 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z579,Z4576,Z579,Z579⟩,⟨(R u100 Z1754 100),(R (R Z5158 u20 20) u107 107),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2576,Z5869,Z2576,Z2576⟩,Z3582⟩,⟨⟨(R u96 Z794 96),Z4712,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5284 u86 86) u107 107),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 Z2781 62),Z6888,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37466 ok37466)
