import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s30505 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119856096428122) (lf 155653) (lf 155653)) (node (lf 102266125508746) (lf 8412616119798322495546) (lf 102266125508746) (lf 102266125508746)) (node (lf 122610110881991) (lf 882780299124572168) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 999910174259494968) (lf 3178761) (lf 3178761))) (node (node (lf 80999653353768227677749252) (lf 7896107269240841109532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 172627285393434) (lf 9150620998433449492552) (lf 172627285393434) (lf 172627285393434)) (node (lf 14698504347) (lf 738667310071709708) (lf 14698504347) (lf 14698504347)) (lf 3342661)) (node (node (lf 117110136283269) (lf 8265096202707324796972) (lf 117110136283269) (lf 117110136283269)) (node (lf 127008023109831) (lf 8486511197877514797142) (lf 127008023109831) (lf 127008023109831)) (node (lf 1603338648727093284) (lf 7305658333195195957270) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3482023)) (node (node (lf 1826975) (lf 8486511179185817124916) (lf 1826975) (lf 1826975)) (node (lf 1695823) (lf 131949851967594) (lf 1695823) (lf 1695823)) (node (lf 16040902862) (lf 972867685371543588) (lf 16040902862) (lf 16040902862)) (lf 100064618856502))) (node (node (node (lf 1597579) (lf 123153758814219) (lf 1597579) (lf 1597579)) (node (lf 1417361) (lf 981886981804605498) (lf 1417361) (lf 1417361)) (node (lf 9076798001593970114710) (lf 1071931485487497224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 1071964470836527172) (lf 3195157) (lf 3195157))) (node (node (lf 1695889) (lf 8855401011470265925660) (lf 1695889) (lf 1695889)) (node (lf 15235326147) (lf 981896877409255500) (lf 15235326147) (lf 15235326147)) (node (lf 53332690034775) (lf 999876089398886412) (lf 53332690034775) (lf 53332690034775)) (lf 3539277)) (node (node (lf 7896026205551422750854) (lf 9150620983040286703660) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57729259986953) (lf 8486511200076538052698) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118569510) (lf 1071939182069088278) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3359103)) (node (node (lf 12013887651) (lf 1116991672091082804) (lf 12013887651) (lf 12013887651)) (node (lf 1071978770998051014) (lf 675614713043927048) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1859763) (lf 882796790993584166) (lf 1859763) (lf 1859763)) (lf 1008916276754251848))) (node (node (node (lf 13221568645) (lf 136347495776267) (lf 13221568645) (lf 13221568645)) (node (lf 12282388643) (lf 9150503904843137646664) (lf 12282388643) (lf 12282388643)) (node (lf 119311441764553) (lf 7969660049559096819724) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244321) (lf 118754235842640) (lf 3244321) (lf 3244321))) (node (node (lf 1187977) (lf 8855473069064303984668) (lf 1187977) (lf 1187977)) (node (lf 97926681115943860034904068) (lf 9150548947436481200212) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1008928926708908190) (lf 693635710233821204) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211609)) (node (node (lf 85232590831888008332066826) (lf 8264979113515059462196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 119310502109321) (lf 1117012562812010586) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161895) (lf 765696602806763546) (lf 7584161895) (lf 7584161895)) (lf 85771236130844)) (node (node (lf 810742502000967812) (lf 954863185017077814) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14295916739) (lf 74773770272776) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 8191246172719034187814) (lf 16712130743) (lf 16712130743)) (lf 1026932874287022156))) (node (node (node (lf 1122313) (lf 8412490002516081475612) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 8265123239698251857992) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 693631313797922828) (lf 15101272265) (lf 15101272265)) (lf 3522869)) (node (node (lf 7748434236364146507923) (lf 8412535047308448284716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8412634141899923931268) (lf 8855473099850629562452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181475939) (lf 1071938082556870676) (lf 7181475939) (lf 7181475939)) (lf 3391845)) (node (node (lf 1279039888305586188) (lf 8043735278220454035508) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 981896882577490058) (lf 1035953265735155812) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1630363545429098538) (lf 91266444738592) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1026919680415924276)) (node (node (lf 2617548809) (lf 9150593966940080570422) (lf 2617548809) (lf 2617548809)) (node (lf 14295916693) (lf 747672311913824264) (lf 14295916693) (lf 14295916693)) (node (lf 8523800671) (lf 999892582073303082) (lf 8523800671) (lf 8523800671)) (lf 116557293273172)))) (node (node (node (node (lf 548883) (lf 119855828156506) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 7896125300132025040954) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609976631495) (lf 8781532959386884407304) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326217) (lf 118754235842616) (lf 3326217) (lf 3326217))) (node (node (lf 6346382602072256233604) (lf 9150485866255372320796) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102816283967642) (lf 109959619362888) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843419) (lf 8781388846397831544844) (lf 1843419) (lf 1843419)) (lf 3260743)) (node (node (lf 10256777031044682629126) (lf 8412679162496524402732) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8486466157489772093574) (lf 1008923972731666518) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 125909249589412) (lf 82470351863830) (lf 125909249589412) (lf 125909249589412)) (lf 3506547)) (node (node (lf 1297089471455674384) (lf 1008905281033994292) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 7449747535) (lf 5682227753418909384712) (lf 7449747535) (lf 7449747535)) (node (lf 1974510) (lf 882795692287361060) (lf 1974510) (lf 1974510)) (lf 954865384912748602))) (node (node (node (lf 7158066364012550996100) (lf 1117018060974129252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 9150611983537613340730) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 1071931485487693832) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 8781560015069509140550) (lf 3211543) (lf 3211543))) (node (node (lf 1695879) (lf 9150566931048665137180) (lf 1695879) (lf 1695879)) (node (lf 14161633475) (lf 9150593979034708475980) (lf 14161633475) (lf 14161633475)) (node (lf 105785658228184424664186958) (lf 7969876222341210996748) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3260753)) (node (node (lf 14563844233) (lf 1080958477025542188) (lf 14563844233) (lf 14563844233)) (node (lf 57730333745221) (lf 1008926171754922074) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143297191) (lf 84666153697306) (lf 131407143297191) (lf 131407143297191)) (lf 918820095219302428)) (node (node (lf 55528894275619) (lf 8043681236124437119030) (lf 55528894275619) (lf 55528894275619)) (node (lf 62128917192777) (lf 7305586267904576503816) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523817079) (lf 972868784883171366) (lf 8523817079) (lf 8523817079)) (lf 1026930675532202056))) (node (node (node (lf 11074183301) (lf 1117024658043895920) (lf 11074183301) (lf 11074183301)) (node (lf 6863008549520194945170) (lf 8412670170690432434248) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136904298930391) (lf 7231799293808627335180) (lf 136904298930391) (lf 136904298930391)) (lf 3457321)) (node (node (lf 3422724115) (lf 85770363551772) (lf 3422724115) (lf 3422724115)) (node (lf 125907840311491) (lf 981901275455766612) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018385) (lf 693635711844433940) (lf 53332690018385) (lf 53332690018385)) (lf 3359067)) (node (node (lf 120409073868947) (lf 7527172400960118521908) (lf 120409073868947) (lf 120409073868947)) (node (lf 972888033719779464) (lf 9150612004428334268512) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66528037642341) (lf 999883785980280858) (lf 66528037642341) (lf 66528037642341)) (lf 1035922479140667403)) (node (node (lf 8412526040113556504708) (lf 9150548930943806783542) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430134419) (lf 7305649318299359805448) (lf 14430134419) (lf 14430134419)) (node (lf 1117028512710705334) (lf 972868784883367974) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 112159515197516))) (node (node (node (lf 900799099506311300) (lf 8412526031313100505116) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12282388631) (lf 8486511190180933402696) (lf 12282388631) (lf 12282388631)) (node (lf 1794139) (lf 765688905285763084) (lf 1794139) (lf 1794139)) (lf 3277113)) (node (node (lf 10182981046450943836164) (lf 9150422824656682041388) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1630279) (lf 1117009263874359380) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 765693304271880212) (lf 15504023779) (lf 15504023779)) (lf 3539301)) (node (node (lf 1302559) (lf 954862085505450036) (lf 1302559) (lf 1302559)) (node (lf 44535388921869) (lf 1080989262411546724) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 108858631045152) (lf 1957999) (lf 1957999)) (lf 1116991672695062580)) (node (node (lf 7046750217) (lf 9150611981338590085174) (lf 7046750217) (lf 7046750217)) (node (lf 14295802005) (lf 765686708812726280) (lf 14295802005) (lf 14295802005)) (node (lf 1040497) (lf 8191327239711350259754) (lf 1040497) (lf 1040497)) (lf 1008923973335646294)))) (node (node (node (node (lf 1204357) (lf 1026943867054456843) (lf 1204357) (lf 1204357)) (node (lf 164929764360204) (lf 8043735281518988918842) (lf 164929764360204) (lf 164929764360204)) (node (lf 122609976533143) (lf 8191246156226359771144) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260685) (lf 130849266532408) (lf 3260685) (lf 3260685))) (node (node (lf 7527046286980775231620) (lf 918820094346887196) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12483739806) (lf 8265096220299510841420) (lf 12483739806) (lf 12483739806)) (node (lf 1843413) (lf 747674510937079820) (lf 1843413) (lf 1843413)) (lf 3162443)) (node (node (lf 12282159251) (lf 9150566939844758159404) (lf 12282159251) (lf 12282159251)) (node (lf 48933166964805) (lf 9150621006130030886998) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616135) (lf 891795194960723990) (lf 61029942616135) (lf 61029942616135)) (lf 3408249)) (node (node (lf 2886000675) (lf 8855473082258443518004) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 7231754255613330292744) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 8191264186018032074788) (lf 811091) (lf 811091)) (lf 102263910383674))) (node (node (node (lf 2483101701) (lf 125353654730852) (lf 2483101701) (lf 2483101701)) (node (lf 3959873587) (lf 1116994970223198266) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 6051198665889813790732) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162395) (lf 972886378143219782) (lf 3162395) (lf 3162395))) (node (node (lf 1140957193) (lf 1008892085552283676) (lf 1140957193) (lf 1140957193)) (node (lf 55531042021443) (lf 9150621000632472748108) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025195727) (lf 8191264172823892541452) (lf 123710025195727) (lf 123710025195727)) (lf 3424597)) (node (node (lf 118757323341960) (lf 7896026217641687826484) (lf 118757323341960) (lf 118757323341960)) (node (lf 48933703852041) (lf 1026940570264436826) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108012517094375590) (lf 84667764310042) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1026906486276390940)) (node (node (lf 55528894341157) (lf 900819989488533558) (lf 55528894341157) (lf 55528894341157)) (node (lf 101553901350691461298487312) (lf 6125012661583527231496) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523800679) (lf 7305793449980110340134) (lf 8523800679) (lf 8523800679)) (lf 1117002668079775816))) (node (node (node (lf 73735) (lf 131949851967499) (lf 73735) (lf 73735)) (node (lf 11363446580124630417428) (lf 8043744296414825070664) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16711885015) (lf 675616916899020812) (lf 16711885015) (lf 16711885015)) (lf 3457325)) (node (node (lf 10403094675) (lf 6862999537914772619308) (lf 10403094675) (lf 10403094675)) (node (lf 125908377215173) (lf 8855446078252865290324) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338081) (lf 747678904554356756) (lf 6510338081) (lf 6510338081)) (lf 3490139)) (node (node (lf 8043618171440365453450) (lf 8265042163909842763828) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 58829979623499) (lf 9150621011627589025888) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121032805) (lf 972862187813601306) (lf 8121032805) (lf 8121032805)) (lf 94567060717612)) (node (node (lf 6912663591) (lf 8486484158687564480566) (lf 6912663591) (lf 6912663591)) (node (lf 1744981) (lf 8781388844198808289288) (lf 1744981) (lf 1744981)) (node (lf 8121032761) (lf 972868785957175334) (lf 8121032761) (lf 8121032761)) (lf 1008922874092453972))) (node (node (node (lf 352267) (lf 8486322014807327686684) (lf 352267) (lf 352267)) (node (lf 1107986125593821334) (lf 1008916276150272072) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558297154224209946) (lf 909804095509102604) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3473723)) (node (node (lf 117110136283283) (lf 8265042159511796252716) (lf 117110136283283) (lf 117110136283283)) (node (lf 98531217821735768226848774) (lf 1117009264277127252) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007331) (lf 1071938082557460500) (lf 15504007331) (lf 15504007331)) (lf 3457383)) (node (node (lf 2080595991) (lf 963869284760207412) (lf 2080595991) (lf 2080595991)) (node (lf 1495239061920104460) (lf 1080989263351119972) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574823) (lf 130849266532384) (lf 69826572574823) (lf 69826572574823)) (lf 98965375664180)) (node (node (lf 7046897673) (lf 1035927978309894198) (lf 7046897673) (lf 7046897673)) (node (lf 52232775720983) (lf 891787497708126216) (lf 52232775720983) (lf 52232775720983)) (node (lf 925793) (lf 107757508788280) (lf 925793) (lf 925793)) (lf 1117010364661170262)))) (node (node (node (node (lf 1204359) (lf 1117015861950873696) (lf 1204359) (lf 1204359)) (node (lf 95119165653132) (lf 8855401027962940342330) (lf 95119165653132) (lf 95119165653132)) (node (lf 8191327264458147414166) (lf 909801898499457032) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244303) (lf 7969903274725300846660) (lf 3244303) (lf 3244303))) (node (node (lf 647215) (lf 9150539909450900865052) (lf 647215) (lf 647215)) (node (lf 5033746499) (lf 9150548943038434689100) (lf 5033746499) (lf 5033746499)) (node (lf 1745053) (lf 8191120057635816423436) (lf 1745053) (lf 1745053)) (lf 3375437)) (node (node (lf 14429905047) (lf 9150593961442522431532) (lf 14429905047) (lf 14429905047)) (node (lf 57729796874311) (lf 9150666042126304673878) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 909809595080851478) (lf 61029808136231) (lf 61029808136231)) (lf 3539321)) (node (node (lf 15235063971) (lf 1116991671688314932) (lf 15235063971) (lf 15235063971)) (node (lf 16040714443) (lf 630578721601978376) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 999889284209819684) (lf 2023651) (lf 2023651)) (lf 918844284206678088))) (node (node (node (lf 4630683653) (lf 1117019160754192486) (lf 4630683653) (lf 4630683653)) (node (lf 12550840499) (lf 7896125307828606435400) (lf 12550840499) (lf 12550840499)) (node (lf 12691792317210438565960) (lf 7231790286609372577804) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3490077) (lf 111057654382666) (lf 3490077) (lf 3490077))) (node (node (lf 5435957257) (lf 8486529180390187106332) (lf 5435957257) (lf 5435957257)) (node (lf 55531042086981) (lf 1080976069211586636) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099679) (lf 1071933684510949388) (lf 122610245099679) (lf 122610245099679)) (lf 3359063)) (node (node (lf 32437673631771) (lf 8486322028001467220020) (lf 32437673631771) (lf 32437673631771)) (node (lf 99135754527523827993837576) (lf 1117012562409242714) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500755045) (lf 738675005042491418) (lf 66527500755045) (lf 66527500755045)) (lf 1116978478555529244)) (node (node (lf 99517413499013) (lf 8043735279319965663286) (lf 99517413499013) (lf 99517413499013)) (node (lf 6107603027) (lf 74770549047304) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 882796793409601574) (lf 7986798647) (lf 7986798647)) (lf 954875280248963148))) (node (node (node (lf 1122439) (lf 136348771008632) (lf 1122439) (lf 1122439)) (node (lf 12148162724) (lf 963880278534307912) (lf 12148162724) (lf 12148162724)) (node (lf 136903762026697) (lf 693631312187310092) (lf 136903762026697) (lf 136903762026697)) (lf 3391797)) (node (node (lf 12013723795) (lf 8486313016404165951532) (lf 12013723795) (lf 12013723795)) (node (lf 125907840311429) (lf 8855464092651374805076) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101321433) (lf 891794094777696276) (lf 15101321433) (lf 15101321433)) (lf 3277151)) (node (node (lf 18143888236557) (lf 7822338320538517733428) (lf 18143888236557) (lf 18143888236557)) (node (lf 99740291233317385788735498) (lf 123153758896224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161865) (lf 90163711868960) (lf 7584161865) (lf 7584161865)) (lf 954862082686615563)) (node (node (lf 126455045701766) (lf 8412724203990356328502) (lf 126455045701766) (lf 126455045701766)) (node (lf 1531272257522516036) (lf 7305658325498614562824) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2040054) (lf 882798990016839722) (lf 2040054) (lf 2040054)) (lf 1080980468130512980))) (node (node (node (lf 1400971) (lf 8855274910680699322396) (lf 1400971) (lf 1400971)) (node (lf 8120639541) (lf 9150611991234194735176) (lf 8120639541) (lf 8120639541)) (node (lf 14967070923) (lf 6272631652368769122316) (lf 14967070923) (lf 14967070923)) (lf 3547567)) (node (node (lf 12147925125) (lf 900814491930394668) (lf 12147925125) (lf 12147925125)) (node (lf 118211393167559) (lf 8855419057754612645974) (lf 118211393167559) (lf 118211393167559)) (node (lf 1603338648727339076) (lf 1071939182068498454) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457387)) (node (node (lf 1302683) (lf 8855419039062914973748) (lf 1302683) (lf 1302683)) (node (lf 112713566560397) (lf 9150666050922397696102) (lf 112713566560397) (lf 112713566560397)) (node (lf 16108085478) (lf 8781397866791225835556) (lf 16108085478) (lf 16108085478)) (lf 1008906381149601846)) (node (node (lf 58827831877675) (lf 1080963974583681078) (lf 58827831877675) (lf 58827831877675)) (node (lf 65426780905495) (lf 74773770469384) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 999907975236206648) (lf 3227907) (lf 3227907)) (lf 1008926172627337306))))) (node (node (node (node (node (lf 548869) (lf 1080983766665396314) (lf 548869) (lf 548869)) (node (lf 837764100167843978) (lf 9150485882748046737466) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 122610110881943) (lf 7969876220142187741192) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211529) (lf 111057654333496) (lf 3211529) (lf 3211529))) (node (node (lf 81000833945388945089052676) (lf 8412616103305648078876) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1414162721943142426) (lf 1035937873914544200) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066955) (lf 7969732107153134878732) (lf 122610245066955) (lf 122610245066955)) (lf 3162439)) (node (node (lf 7822230220957683957892) (lf 8412670155297269645356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7896134315035445444742) (lf 1008923971389489238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 125909316706469) (lf 7969741119849947774998) (lf 125909316706469) (lf 125909316706469)) (lf 3359091)) (node (node (lf 1297054836638056464) (lf 1008905279691817012) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 5436465227) (lf 136347898544234) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 999889283538419748) (lf 1974385) (lf 1974385)) (lf 900822189115768890))) (node (node (node (lf 1335443) (lf 123154631475296) (lf 1335443) (lf 1335443)) (node (lf 1974445) (lf 8486511182484352008250) (lf 1974445) (lf 1974445)) (node (lf 1777753) (lf 8191327221019652587528) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 909835981749305414) (lf 3227925) (lf 3227925))) (node (node (lf 1302667) (lf 9150548916650155622428) (lf 1302667) (lf 1302667)) (node (lf 13624729795) (lf 8412724216084984234060) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701915) (lf 76972793724940) (lf 69825498701915) (lf 69825498701915)) (lf 3178833)) (node (node (lf 10134659209) (lf 1116987273641803820) (lf 10134659209) (lf 10134659209)) (node (lf 48933703852101) (lf 1008926170412744794) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526599) (lf 738675003700281370) (lf 131407143526599) (lf 131407143526599)) (lf 3383707)) (node (node (lf 15235113123) (lf 8264979114614571089974) (lf 15235113123) (lf 15235113123)) (node (lf 53331750395977) (lf 6124994647185017716744) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 891803990382542886) (lf 1728691) (lf 1728691)) (lf 1008916274136809483))) (node (node (node (lf 10000375941) (lf 136348770959466) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 918844283602698312) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043093) (lf 8191020978444014092300) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277089) (lf 122052770775120) (lf 3277089) (lf 3277089))) (node (node (lf 1204243) (lf 9150620974244193681436) (lf 1204243) (lf 1204243)) (node (lf 112713432342723) (lf 963886876946251860) (lf 112713432342723) (lf 112713432342723)) (node (lf 1008928926440472734) (lf 7231817312605183361044) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3227993)) (node (node (lf 85232590957989897410068490) (lf 8855274923874838855732) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 118760746303684) (lf 8486529217773582450784) (lf 118760746303684) (lf 118760746303684)) (node (lf 66527500755017) (lf 7453250302382673575962) (lf 66527500755017) (lf 66527500755017)) (lf 900814492802809900)) (node (node (lf 1026919682631049378) (lf 8043744286519220420662) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14295916691) (lf 6125057697579801018376) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 891803992664358950) (lf 16577781975) (lf 16577781975)) (lf 1117004866834595916))) (node (node (node (lf 9740205138888510980100) (lf 9150359765465805717532) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339772698647) (lf 9150566955237920948296) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711950553) (lf 7969687071156861091852) (lf 16711950553) (lf 16711950553)) (lf 3359031)) (node (node (lf 1220629) (lf 9150404810258172526636) (lf 1220629) (lf 1220629)) (node (lf 8412670170696942895236) (lf 9150621005030519259220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181492323) (lf 738671706507608084) (lf 7181492323) (lf 7181492323)) (lf 3424613)) (node (node (lf 86322065875085) (lf 8265096207105371308084) (lf 86322065875085) (lf 86322065875085)) (node (lf 981897982089117834) (lf 8855473108646722584676) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1630363545428901930) (lf 122052099375136) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1035926877187244043)) (node (node (lf 7046750245) (lf 1008906380545622070) (lf 7046750245) (lf 7046750245)) (node (lf 14564368581) (lf 8781397851398063046664) (lf 14564368581) (lf 14564368581)) (node (lf 8523735135) (lf 93465468141610) (lf 8523735135) (lf 8523735135)) (lf 116556688949259)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119855223881739) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 164929764409380) (lf 9150503897146556252218) (lf 164929764409380) (lf 164929764409380)) (node (lf 122609976631447) (lf 7453376393276635529224) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178765) (lf 1071975465952673848) (lf 3178765) (lf 3178765))) (node (node (lf 7526974222789667537028) (lf 900805695837372444) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1532087) (lf 9150666034429723279432) (lf 1532087) (lf 1532087)) (node (lf 1794261) (lf 747674507715854348) (lf 1794261) (lf 1794261)) (lf 3408201)) (node (node (lf 10256777044238822162438) (lf 9150548925446248644652) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8486466157489704943750) (lf 8855464093750886432854) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909249589412) (lf 7305793441184017317910) (lf 125909249589412) (lf 125909249589412)) (lf 3539315)) (node (node (lf 1297089471455658000) (lf 8855464075059188760628) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 5302214727) (lf 630578716770140168) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 7969876235535350530084) (lf 974947) (lf 974947)) (lf 963872584167505978))) (node (node (node (lf 1089541) (lf 1117018059967332363) (lf 1089541) (lf 1089541)) (node (lf 3691421747) (lf 1026922978078392378) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 5534689831825006821388) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 972886377069412422) (lf 3227927) (lf 3227927))) (node (node (lf 1695903) (lf 981870489130188828) (lf 1695903) (lf 1695903)) (node (lf 15235375299) (lf 1008918475173527628) (lf 15235375299) (lf 15235375299)) (node (lf 105784551419033653416149022) (lf 891789699013197836) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342673)) (node (node (lf 10067542152) (lf 1116987274044571692) (lf 10067542152) (lf 10067542152)) (node (lf 48933166948361) (lf 8486529214475047567450) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720846534) (lf 882790193923620890) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 963856087935844363)) (node (node (lf 3557138469) (lf 8265042165009354391606) (lf 3557138469) (lf 3557138469)) (node (lf 101553901350691461298487368) (lf 675614716265152520) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8121147495) (lf 999890383050047526) (lf 8121147495) (lf 8121147495)) (lf 1035937874786959432))) (node (node (node (lf 13221666949) (lf 1117024657037197323) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 954873079279550536) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 7453160222693544607756) (lf 15101272279) (lf 15101272279)) (lf 3375405)) (node (node (lf 5570207763) (lf 9150666010240467468316) (lf 5570207763) (lf 5570207763)) (node (lf 125908377182403) (lf 8412724220483030745172) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018337) (lf 7969687075554907602964) (lf 53332690018337) (lf 53332690018337)) (lf 3391835)) (node (node (lf 6862900449933387776138) (lf 7822320306140008218676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 118760746303624) (lf 1026943868799320160) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129454227529) (lf 84669375119386) (lf 62129454227529) (lf 62129454227529)) (lf 1035922481624170540)) (node (node (lf 1026919682631049348) (lf 963870384271835190) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14698569923) (lf 738665111048454152) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 999890383050244134) (lf 2039929) (lf 2039929)) (lf 963886874261880843))) (node (node (node (lf 1138699) (lf 8486313007608072929308) (lf 1138699) (lf 1138699)) (node (lf 12282290327) (lf 1008916274808094792) (lf 12282290327) (lf 12282290327)) (node (lf 52232909840411) (lf 76969572302860) (lf 52232909840411) (lf 52232909840411)) (lf 3359035)) (node (node (lf 12147925139) (lf 837764097147093036) (lf 12147925139) (lf 12147925139)) (node (lf 56630687899719) (lf 116556689129556) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789635) (lf 81370840236052) (lf 15369789635) (lf 15369789635)) (lf 3359079)) (node (node (lf 2214846491) (lf 8043744285419708792884) (lf 2214846491) (lf 2214846491)) (node (lf 42336231399437) (lf 1117018059967381604) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929895) (lf 111057654333472) (lf 62129856929895) (lf 62129856929895)) (lf 1116991672963498036)) (node (node (lf 3825508361) (lf 1026920779055136822) (lf 3825508361) (lf 3825508361)) (node (lf 972894631594852500) (lf 765686710423339016) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1040481) (lf 999892582744703018) (lf 1040481) (lf 1040481)) (lf 1008923970718318603)))) (node (node (node (node (lf 1335429) (lf 1035951068658057312) (lf 1335429) (lf 1335429)) (node (lf 11611234469) (lf 8855392020763685584954) (lf 11611234469) (lf 11611234469)) (node (lf 135804653068439) (lf 891787499989942280) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326221) (lf 891820483728162884) (lf 3326221) (lf 3326221))) (node (node (lf 385041) (lf 7896161312436369653788) (lf 385041) (lf 385041)) (node (lf 1597507) (lf 9150539935839179931724) (lf 1597507) (lf 1597507)) (node (lf 1843405) (lf 8781397853597086302220) (lf 1843405) (lf 1843405)) (lf 3195211)) (node (node (lf 14429642899) (lf 981879285223211052) (lf 14429642899) (lf 14429642899)) (node (lf 57729259987013) (lf 1035945570495938646) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616103) (lf 8191246163922941165590) (lf 61029942616103) (lf 61029942616103)) (lf 3424633)) (node (node (lf 11208532131) (lf 9150620987438333214772) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 7305541231908302716936) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 909817291662245924) (lf 811059) (lf 811059)) (lf 1116994971229945914))) (node (node (node (lf 4630585349) (lf 126453166194790) (lf 4630585349) (lf 4630585349)) (node (lf 3691405347) (lf 9150666026733141884986) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769429) (lf 6124985642184786214924) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 999907975907491910) (lf 3195163) (lf 3195163))) (node (node (lf 2214731789) (lf 8855446047466539712540) (lf 2214731789) (lf 2214731789)) (node (lf 46734412161093) (lf 1117004865827848268) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025162959) (lf 909804097522712588) (lf 123710025162959) (lf 123710025162959)) (lf 3473749)) (node (node (lf 14496743560) (lf 8043600170231632674868) (lf 14496743560) (lf 14496743560)) (node (lf 57729796874249) (lf 8855473103149164445786) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720617126) (lf 972862187813208090) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1035913683047514123)) (node (node (lf 99517413499043) (lf 8265060179407863906358) (lf 99517413499043) (lf 99517413499043)) (node (lf 101553901350691461298454544) (lf 7305604282303086018568) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800663) (lf 882796791798988838) (lf 8523800663) (lf 8523800663)) (lf 109960223506504))) (node (node (node (lf 188423) (lf 131950724497520) (lf 188423) (lf 188423)) (node (lf 1387137825643986964) (lf 8265105225299742343240) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622493385) (lf 6051225687487578062860) (lf 123709622493385) (lf 123709622493385)) (lf 3506477)) (node (node (lf 12013707411) (lf 7379508371979579588652) (lf 12013707411) (lf 12013707411)) (node (lf 117111478853765) (lf 9150593983432754987092) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510288977) (lf 765693303332274196) (lf 6510288977) (lf 6510288977)) (lf 3539291)) (node (node (lf 8043618172539877081226) (lf 8412616116499787612212) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 99739700883462732043010058) (lf 1035951068054077536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047258185) (lf 84669375315994) (lf 7047258185) (lf 7047258185)) (lf 94567329153068)) (node (node (lf 88859811120685952352403462) (lf 8855419040162426601526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933972369477) (lf 6272640657369000624136) (lf 48933972369477) (lf 48933972369477)) (node (lf 8120901689) (lf 999890383721447462) (lf 8120901689) (lf 8120901689)) (lf 1026937272333533268))) (node (node (node (lf 614411) (lf 8855256896282189807644) (lf 614411) (lf 614411)) (node (lf 3825655861) (lf 8486529204579442917448) (lf 3825655861) (lf 3825655861)) (node (lf 1558295504352788506) (lf 76971182915596) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506491)) (node (node (lf 10537312389) (lf 8412616112101741101100) (lf 10537312389) (lf 10537312389)) (node (lf 113812943986883) (lf 8265123247394833252438) (lf 113812943986883) (lf 113812943986883)) (node (lf 1035953273856082082) (lf 693636812966674454) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359083)) (node (node (lf 6375596059) (lf 8265123228703135580212) (lf 6375596059) (lf 6375596059)) (node (lf 1495237412451287052) (lf 1117018060370149476) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856897071) (lf 747687701855387684) (lf 62129856897071) (lf 62129856897071)) (lf 837769595309211702)) (node (node (lf 1333122668064718884) (lf 1116992771199942710) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 48934106488855) (lf 74772159856648) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 107759119401016) (lf 3162371) (lf 3162371)) (lf 117656804900950)))) (node (node (node (node (lf 1597575) (lf 1117015860944044043) (lf 1597575) (lf 1597575)) (node (lf 3154468903) (lf 9150548933142830039098) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 972852292208951304) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260687) (lf 972885277557784644) (lf 3260687) (lf 3260687))) (node (node (lf 81605370723245044590002182) (lf 954848891365916700) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 13356277955) (lf 963882478899740748) (lf 13356277955) (lf 13356277955)) (node (lf 1679517) (lf 882782497342423052) (lf 1679517) (lf 1679517)) (lf 3440973)) (node (node (lf 118208171532435) (lf 1008900882987483180) (lf 118208171532435) (lf 118208171532435)) (node (lf 44535120453641) (lf 1080981566769725526) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798918) (lf 82470352060438) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3187075)) (node (node (lf 11476983971) (lf 98964503085108) (lf 11476983971) (lf 11476983971)) (node (lf 14966972615) (lf 5682263782215928414216) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 1071946878650482724) (lf 2023635) (lf 2023635)) (lf 918844284475113544))) (node (node (node (lf 9463472261) (lf 126452897923174) (lf 9463472261) (lf 9463472261)) (node (lf 12148170915) (lf 8265060189303468556360) (lf 12148170915) (lf 12148170915)) (node (lf 12691900403601495457864) (lf 7305577262904345001996) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3522845) (lf 972888577166475338) (lf 3522845) (lf 3522845))) (node (node (lf 5436088337) (lf 8855464061865049227292) (lf 5436088337) (lf 5436088337)) (node (lf 55531042021381) (lf 1117004866230616140) (lf 55531042021381) (lf 55531042021381)) (node (lf 1008928926708973774) (lf 6051225691885624573972) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3424599)) (node (node (lf 32437539397651) (lf 8855256909476329340980) (lf 32437539397651) (lf 32437539397651)) (node (lf 119310502125765) (lf 119855224012890) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273498697) (lf 747682204297248794) (lf 57731273498697) (lf 57731273498697)) (lf 1116978478823964700)) (node (node (lf 125906229502117) (lf 8265096208204882935862) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107619411) (lf 882780298318970888) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 7453376409769309945894) (lf 7986667575) (lf 7986667575)) (lf 963882476215304203))) (node (node (node (lf 1237127) (lf 6641602571436743295004) (lf 1237127) (lf 1237127)) (node (lf 12148162708) (lf 8855401035659521736776) (lf 12148162708) (lf 12148162708)) (node (lf 14564368585) (lf 7231817308207136849932) (lf 14564368585) (lf 14564368585)) (lf 3424565)) (node (node (lf 14161207443) (lf 9150395803058917769260) (lf 14161207443) (lf 14161207443)) (node (lf 125908377182341) (lf 9150611997831264501844) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101313240) (lf 909808493555613716) (lf 15101313240) (lf 15101313240)) (lf 3342687)) (node (node (lf 15944730714125) (lf 8265060178308352278580) (lf 15944730714125) (lf 15944730714125)) (node (lf 8043708269824413548682) (lf 9150666047623862812768) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121032777) (lf 882795691481792544) (lf 8121032777) (lf 8121032777)) (lf 963869285364187188)) (node (node (lf 1035927981061849222) (lf 8486511180285328752694) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1531272257522515988) (lf 7453232278088559411208) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712122584) (lf 909820588183715882) (lf 16712122584) (lf 16712122584)) (lf 1117009264881107028))) (node (node (node (lf 1663115) (lf 9150422815860589019164) (lf 1663115) (lf 1663115)) (node (lf 1405189058262908980) (lf 1026930674659786824) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 14967070875) (lf 738667308461096972) (lf 14967070875) (lf 14967070875)) (lf 3178821)) (node (node (lf 14295408773) (lf 8265060173910305767468) (lf 14295408773) (lf 14295408773)) (node (lf 127007486189767) (lf 9150566962934502342742) (lf 127007486189767) (lf 127007486189767)) (node (lf 1603338648727339044) (lf 738672806019235862) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3506539)) (node (node (lf 14966579355) (lf 9150566944242804670516) (lf 14966579355) (lf 14966579355)) (node (lf 13758980237) (lf 1080990362862747750) (lf 13758980237) (lf 13758980237)) (node (lf 131957436235982) (lf 765702100364902436) (lf 131957436235982) (lf 131957436235982)) (lf 1008906378532012043)) (node (node (lf 58827831894059) (lf 1116992771602710582) (lf 58827831894059) (lf 58827831894059)) (node (lf 103367511432038939215151174) (lf 1071931485487300616) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 108858631045176) (lf 3260675) (lf 3260675)) (lf 1026940571136852058))))) (node (node (node (node (node (lf 155659) (lf 1117012562409111563) (lf 155659) (lf 155659)) (node (lf 102266058326154) (lf 900822188511789114) (lf 102266058326154) (lf 102266058326154)) (node (lf 135804250415303) (lf 8191237149027105013768) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227913) (lf 6979977272) (lf 3227913) (lf 3227913))) (node (node (lf 81000834017446539126980612) (lf 900805694495195164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824091) (lf 1080973869248757832) (lf 12550824091) (lf 12550824091)) (node (lf 122610245001371) (lf 8191093036038052151308) (lf 122610245001371) (lf 122610245001371)) (lf 3211591)) (node (node (lf 1237015) (lf 9150539918246993887276) (lf 1237015) (lf 1237015)) (node (lf 8486430125394151096454) (lf 8855446079352376918102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369781444) (lf 747680008495218710) (lf 15369781444) (lf 15369781444)) (lf 3391859)) (node (node (lf 10625756950164884652048) (lf 8855446060660679245876) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5436465223) (lf 1117024657439916144) (lf 5436465223) (lf 5436465223)) (node (lf 62129856913489) (lf 90166933258276) (lf 62129856913489) (lf 62129856913489)) (lf 900822189384204346))) (node (node (node (lf 1597587) (lf 1035953267949748324) (lf 1597587) (lf 1597587)) (node (lf 1974417) (lf 9150593969139103825978) (lf 1974417) (lf 1974417)) (node (lf 53332287348821) (lf 972852293282758664) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326229) (lf 8191264204709729747014) (lf 3326229) (lf 3326229))) (node (node (lf 1695883) (lf 963856090620674076) (lf 1695883) (lf 1695883)) (node (lf 14161600707) (lf 1008918473831350348) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701911) (lf 1071933684510556172) (lf 69825498701911) (lf 69825498701911)) (lf 3211601)) (node (node (lf 14563860629) (lf 94566456573996) (lf 14563860629) (lf 14563860629)) (node (lf 57729796874309) (lf 8855446081551400173658) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526567) (lf 747682203089240090) (lf 131407143526567) (lf 131407143526567)) (lf 837755301926486044)) (node (node (lf 1351717) (lf 9150422830154240180278) (lf 1351717) (lf 1351717)) (node (lf 62127843418185) (lf 675614714654539784) (lf 62127843418185) (lf 62127843418185)) (node (lf 135255098540210) (lf 909818389160460326) (lf 135255098540210) (lf 135255098540210)) (lf 1008916277022687304))) (node (node (node (lf 11074117765) (lf 8456585227) (lf 11074117765) (lf 11074117765)) (node (lf 12550824099) (lf 7896161336625625464904) (lf 12550824099) (lf 12550824099)) (node (lf 14564384981) (lf 666609717644263436) (lf 14564384981) (lf 14564384981)) (node (lf 3326241) (lf 130849266532432) (lf 3326241) (lf 3326241))) (node (node (lf 1543675923) (lf 1035913684658733084) (lf 1543675923) (lf 1543675923)) (node (lf 117111478853827) (lf 8265123246295321624660) (lf 117111478853827) (lf 117111478853827)) (node (lf 1004422578034032798) (lf 7305604288900155785236) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3277145)) (node (node (lf 87421711769747) (lf 9150422829054728552500) (lf 87421711769747) (lf 87421711769747)) (node (lf 972888033719779464) (lf 1026943867457142880) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121032807) (lf 882790193923817498) (lf 8121032807) (lf 8121032807)) (lf 981879286095626284)) (node (node (lf 1026915284114751620) (lf 8265105215404137693238) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698602707) (lf 738665109437841416) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 909818391173873702) (lf 16577781943) (lf 16577781943)) (lf 1117004867103031372))) (node (node (node (lf 13490004101) (lf 774704906270769180) (lf 13490004101) (lf 13490004101)) (node (lf 11437512781245968695334) (lf 981894678385999944) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16711885001) (lf 738667307118886924) (lf 16711885001) (lf 16711885001)) (lf 3178809)) (node (node (lf 46732801187861) (lf 819749698637578284) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412670172895966150788) (lf 1035944470984310868) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913024035) (lf 747678905762365460) (lf 6913024035) (lf 6913024035)) (lf 3457381)) (node (node (lf 10537361557) (lf 8412670159695316156468) (lf 10537361557) (lf 10537361557)) (node (lf 1679437) (lf 9150621013826612281444) (lf 1679437) (lf 1679437)) (node (lf 1630361895557480490) (lf 6979780640) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1035926879670681652)) (node (node (lf 3825524745) (lf 8486529194683838267446) (lf 3825524745) (lf 3825524745)) (node (lf 14564368533) (lf 765686707202113544) (lf 14564368533) (lf 14564368533)) (node (lf 1720444884563640414) (lf 1071950177184972842) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 116557561708628)))) (node (node (node (node (lf 1106053) (lf 119856096591962) (lf 1106053) (lf 1106053)) (node (lf 164929764409356) (lf 918836587021303866) (lf 164929764409356) (lf 164929764409356)) (node (lf 118211661586583) (lf 891787498379329544) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 122052770775096) (lf 3195149) (lf 3195149))) (node (node (lf 7527046280383705464964) (lf 8265060165114212745244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1532063) (lf 1080973870188331080) (lf 1532063) (lf 1532063)) (node (lf 1794253) (lf 7969741114352389636108) (lf 1794253) (lf 1794253)) (lf 3457353)) (node (node (lf 10256777044239291965446) (lf 963864886713696300) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1646665) (lf 9150611998930776129622) (lf 1646665) (lf 1646665)) (node (lf 15369535652) (lf 7453367393773962166294) (lf 15369535652) (lf 15369535652)) (lf 3252619)) (node (node (lf 1335331) (lf 9150611980239078457396) (lf 1335331) (lf 1335331)) (node (lf 6375989323) (lf 6124949611188743929864) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 8191237164420267802660) (lf 974931) (lf 974931)) (lf 981886982677020730))) (node (node (node (lf 872488965) (lf 1117018061242564708) (lf 872488965) (lf 872488965)) (node (lf 3959857203) (lf 9150620990736868098106) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 5682263784414951669772) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 108858631127110) (lf 3277079) (lf 3277079))) (node (node (lf 927828394321723526) (lf 8412724189696705167388) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1613893) (lf 9150611993433217990732) (lf 1613893) (lf 1613893)) (node (lf 105785658228184424664121374) (lf 8781541968785162420236) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375445)) (node (node (lf 118757323341960) (lf 7379517383576880857140) (lf 118757323341960) (lf 118757323341960)) (node (lf 57729259970569) (lf 8855464095949909688410) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846502) (lf 891797393312579610) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 981870490002604060)) (node (node (lf 6778363941) (lf 8412616117599299239990) (lf 6778363941) (lf 6778363941)) (node (lf 101553310987325458780586000) (lf 675614717875765256) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147479) (lf 91266444886054) (lf 8121147479) (lf 8121147479)) (lf 109960491778120))) (node (node (node (lf 13221798021) (lf 1117024658312331376) (lf 13221798021) (lf 13221798021)) (node (lf 1387139475112869924) (lf 9150539933640156676168) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 136903762043081) (lf 675616915288408076) (lf 136903762043081) (lf 136903762043081)) (lf 3391789)) (node (node (lf 1812127763) (lf 1080949680932519964) (lf 1812127763) (lf 1812127763)) (node (lf 117111747322053) (lf 8486511196778003169364) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338129) (lf 8781343814799604269076) (lf 6510338129) (lf 6510338129)) (lf 3440987)) (node (node (lf 8043492070650799079562) (lf 7896107282434980642868) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 118760746287240) (lf 1035951066711900256) (lf 118760746287240) (lf 118760746287240)) (node (lf 7584161893) (lf 891797393983979546) (lf 7584161893) (lf 7584161893)) (lf 1116987274648551468)) (node (node (lf 1368103) (lf 8265123229802647207990) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 8191093033839028895752) (lf 14698569875) (lf 14698569875)) (node (lf 8121147481) (lf 91266445082662) (lf 8121147481) (lf 8121147481)) (lf 963886877818667092))) (node (node (node (lf 106507) (lf 9150395794262824747036) (lf 106507) (lf 106507)) (node (lf 16577388711) (lf 8855446071655795523656) (lf 16577388711) (lf 16577388711)) (node (lf 1558297154224275530) (lf 882782497342226444) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391803)) (node (node (lf 14295408787) (lf 7822320301741961707564) (lf 14295408787) (lf 14295408787)) (node (lf 98530627489893313900199942) (lf 9150666041026793046100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789603) (lf 909808493958610964) (lf 15369789603) (lf 15369789603)) (lf 3408231)) (node (node (lf 2214846487) (lf 8265105214304626065460) (lf 2214846487) (lf 2214846487)) (node (lf 44535388872717) (lf 125352782151780) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574827) (lf 6979977248) (lf 69826572574827) (lf 69826572574827)) (lf 98965107228724)) (node (node (lf 7046897701) (lf 8855473083357955145782) (lf 7046897701) (lf 7046897701)) (node (lf 1761367) (lf 8781415865796572561416) (lf 1761367) (lf 1761367)) (node (lf 991345) (lf 891820483057057848) (lf 991345) (lf 991345)) (lf 1008923973604081750)))) (node (node (node (node (lf 1597573) (lf 1035951066443415563) (lf 1597573) (lf 1597573)) (node (lf 11611234445) (lf 9150539925943575281722) (lf 11611234445) (lf 11611234445)) (node (lf 135804116066455) (lf 8781541966586139164680) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 7969885260326791331908) (lf 3162383) (lf 3162383))) (node (node (lf 647185) (lf 8265096193911231774748) (lf 647185) (lf 647185)) (node (lf 4765294659) (lf 954875279644983372) (lf 4765294659) (lf 4765294659)) (node (lf 1843357) (lf 765688906225369100) (lf 1843357) (lf 1843357)) (lf 3244363)) (node (node (lf 12282224791) (lf 8412724198492798189612) (lf 12282224791) (lf 12282224791)) (node (lf 40136939708425) (lf 1117010363385987158) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273252903) (lf 891795196571336726) (lf 57731273252903) (lf 57731273252903)) (lf 3449251)) (node (node (lf 11476967587) (lf 1035926878798266420) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 7453115184498247565320) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 90166933454884) (lf 679987) (lf 679987)) (lf 1116994971498381370))) (node (node (node (lf 1409392645) (lf 1080990361923141643) (lf 1409392645) (lf 1409392645)) (node (lf 3959840787) (lf 1080966173606936634) (lf 3959840787) (lf 3959840787)) (node (lf 66526426865737) (lf 6272559594774731063308) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440925) (lf 1071965570348154950) (lf 3440925) (lf 3440925))) (node (node (lf 5435957261) (lf 9150593952646429409308) (lf 5435957261) (lf 5435957261)) (node (lf 55530505183301) (lf 112158642618444) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025162911) (lf 999876089399083020) (lf 123710025162911) (lf 123710025162911)) (lf 3490133)) (node (node (lf 14496727176) (lf 8264961099116549947444) (lf 14496727176) (lf 14496727176)) (node (lf 57730333745161) (lf 9150621008329054142554) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870067985174806694) (lf 84669374922778) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1035913685531148316)) (node (node (lf 125905692565667) (lf 9150503894947532996662) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728595) (lf 693629116385280008) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 7969876236634862157862) (lf 8523800631) (lf 8523800631)) (lf 109959619084299))) (node (node (node (lf 319495) (lf 136348502573176) (lf 319495) (lf 319495)) (node (lf 1387139475112755220) (lf 8412679177889687191624) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 136904298930389) (lf 6125012663782550487052) (lf 136904298930389) (lf 136904298930389)) (lf 3522861)) (node (node (lf 14161191059) (lf 8043591158634331406380) (lf 14161191059) (lf 14161191059)) (node (lf 125907571875973) (lf 1008922873220038740) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332287299617) (lf 81367618813972) (lf 53332287299617) (lf 53332287299617)) (lf 3162463)) (node (node (lf 1286173) (lf 9150485879449511854132) (lf 1286173) (lf 1286173)) (node (lf 99740291179273090748661770) (lf 1080987063388291168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642313) (lf 972862188887408666) (lf 66528037642313) (lf 66528037642313)) (lf 837768496066019380)) (node (node (lf 127005875298467) (lf 9150566945342316298294) (lf 127005875298467) (lf 127005875298467)) (node (lf 46734814781461) (lf 747672308692598792) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872496543862660726840) (lf 8781650069469870669862) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 1035944469373550603))) (node (node (node (lf 1155211) (lf 9150404801462079504412) (lf 1155211) (lf 1155211)) (node (lf 66524279136309) (lf 1026930673317609544) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765570287405265141786) (lf 972854491231813644) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522875)) (node (node (lf 12147990677) (lf 900814490588217388) (lf 12147990677) (lf 12147990677)) (node (lf 118210990497987) (lf 8412697199984778100822) (lf 118210990497987) (lf 118210990497987)) (node (lf 1876069) (lf 8781343815899115896854) (lf 1876069) (lf 1876069)) (lf 3391851)) (node (node (lf 6375596055) (lf 8412697181293080428596) (lf 6375596055) (lf 6375596055)) (node (lf 1495239061920055308) (lf 1117019159479009382) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826438324327) (lf 8191102056431446442020) (lf 69826438324327) (lf 69826438324327)) (lf 963870384875814966)) (node (node (lf 10920940896786177097736) (lf 100064014712886) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 47834326425623) (lf 972852292208754696) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 108857020432440) (lf 3195139) (lf 3195139)) (lf 117657073336406)))) (node (node (node (node (lf 1204363) (lf 1117015862219309152) (lf 1204363) (lf 1204363)) (node (lf 7449468971) (lf 963872583295090746) (lf 7449468971) (lf 7449468971)) (node (lf 9076770979996205891734) (lf 999873890375827464) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326223) (lf 107759119499332) (lf 3326223) (lf 3326223))) (node (node (lf 1187979) (lf 8043744272225569259548) (lf 1187979) (lf 1187979)) (node (lf 13624713411) (lf 8265123241897275113548) (lf 13624713411) (lf 13624713411)) (node (lf 1008926177527169180) (lf 909804095509299212) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3457357)) (node (node (lf 118209782145171) (lf 9150611975841031946284) (lf 118209782145171) (lf 118209782145171)) (node (lf 57730333745223) (lf 1117010363788755030) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118798886) (lf 972859989864153110) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3219847)) (node (node (lf 12013854883) (lf 9150666023434607001652) (lf 12013854883) (lf 12013854883)) (node (lf 16040714439) (lf 666607513789169672) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 765703199876530214) (lf 2023603) (lf 2023603)) (lf 963880280480464968))) (node (node (node (lf 10000343173) (lf 126452293746699) (lf 10000343173) (lf 10000343173)) (node (lf 12148170899) (lf 8412634141893413404744) (lf 12148170899) (lf 12148170899)) (node (lf 12691900407449987498056) (lf 7453151215494289850380) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178785) (lf 999910174930747466) (lf 3178785) (lf 3178785))) (node (node (lf 9731940489) (lf 9150611967044938924060) (lf 9731940489) (lf 9731940489)) (node (lf 97926090784102505085681668) (lf 8265105231896812109908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8265145767599913156766) (lf 6125012668180596998164) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490135)) (node (node (lf 50031738724379) (lf 9150404814656219037748) (lf 50031738724379) (lf 50031738724379)) (node (lf 110514274869385) (lf 9150666044325327929434) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274597) (lf 8191102050933888303130) (lf 7047274597) (lf 7047274597)) (lf 85770967695388)) (node (node (lf 125905692565637) (lf 8855392018564662329398) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839151123) (lf 891787497707929608) (lf 5839151123) (lf 5839151123)) (node (lf 16712130791) (lf 891803991053746214) (lf 16712130791) (lf 16712130791)) (lf 981896878281670732))) (node (node (node (lf 1368199) (lf 6715389547731715719196) (lf 1368199) (lf 1368199)) (node (lf 99517749035156) (lf 9150548940839411433544) (lf 99517749035156) (lf 99517749035156)) (node (lf 16711885013) (lf 7305604284502109274124) (lf 16711885013) (lf 16711885013)) (lf 3473717)) (node (node (lf 12013756563) (lf 810742499382820908) (lf 12013756563) (lf 12013756563)) (node (lf 8412670172896167502018) (lf 1026937271729553492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859683) (lf 81369229426708) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 18143888187405) (lf 9150503893848021368884) (lf 18143888187405) (lf 18143888187405)) (node (lf 927853687049044106) (lf 1080987064327864416) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076604459) (lf 91263223513120) (lf 61030076604459) (lf 61030076604459)) (lf 963869282075574283)) (node (node (lf 126456052375686) (lf 1008906379203444790) (lf 126456052375686) (lf 126456052375686)) (node (lf 1531270608053633044) (lf 747672310303211528) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712122584) (lf 93463857528874) (lf 16712122584) (lf 16712122584)) (lf 1117009263874179083))) (node (node (node (lf 1155085) (lf 837755301054070812) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 1035937872572366920) (lf 1531963) (lf 1531963)) (node (lf 14698569931) (lf 7231862344203410636812) (lf 14698569931) (lf 14698569931)) (lf 3195205)) (node (node (lf 14295670933) (lf 9150503889449974857772) (lf 14295670933) (lf 14295670933)) (node (lf 127008023060679) (lf 981902374967394390) (lf 127008023060679) (lf 127008023060679)) (node (lf 13134550210374361710628) (lf 738672809240461334) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3539307)) (node (node (lf 1302679) (lf 981883683269722164) (lf 1302679) (lf 1302679)) (node (lf 13758931085) (lf 1117019159881777254) (lf 13758931085) (lf 13758931085)) (node (lf 16108085454) (lf 882795691481956388) (lf 16108085454) (lf 16108085454)) (lf 1116992772206690358)) (node (node (lf 58827831861283) (lf 7822320309438543102010) (lf 58827831861283) (lf 58827831861283)) (node (lf 103367511432038939215151126) (lf 7305793433487435923464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3285391) (lf 1071965570347876408) (lf 3285391) (lf 3285391)) (lf 1035947767908483083))))) (node (node (node (node (node (lf 548875) (lf 1117012563684425818) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 7822338323837052616762) (lf 1417261) (lf 1417261)) (node (lf 119311441649815) (lf 882780300735184904) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260681) (lf 130849266335800) (lf 3260681) (lf 3260681))) (node (node (lf 81000834017453136398098442) (lf 8855337961075482624028) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12550758555) (lf 1117002666804592712) (lf 12550758555) (lf 12550758555)) (node (lf 999919527894007962) (lf 738667311682322444) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227975)) (node (node (lf 10256632915856606773254) (lf 954857687458938924) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8486466154191170060422) (lf 9150593984532266614870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369781412) (lf 882787994900561942) (lf 15369781412) (lf 15369781412)) (lf 3424627)) (node (node (lf 10625756950164884652048) (lf 9150593965840568942644) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6376005711) (lf 5460866824533992112136) (lf 6376005711) (lf 6376005711)) (node (lf 7584211025) (lf 7453367401470543560740) (lf 7584211025) (lf 7584211025)) (lf 918836587893719098))) (node (node (node (lf 1597603) (lf 1080989264223535204) (lf 1597603) (lf 1597603)) (node (lf 16107536528) (lf 1008908579568877626) (lf 16107536528) (lf 16107536528)) (node (lf 48934106603593) (lf 999873891047030792) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 909835983359918150) (lf 3162391) (lf 3162391))) (node (node (lf 1302663) (lf 8265123215508996046876) (lf 1302663) (lf 1302663)) (node (lf 15235342531) (lf 8855446073854818779212) (lf 15235342531) (lf 15235342531)) (node (lf 69825364451415) (lf 7305793435686459179020) (lf 69825364451415) (lf 69825364451415)) (lf 3244369)) (node (node (lf 14563860617) (lf 9150666019036560490540) (lf 14563860617) (lf 14563860617)) (node (lf 44535120437257) (lf 9150593986731289870426) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941383) (lf 765696601867157530) (lf 135805726941383) (lf 135805726941383)) (lf 900805696709787676)) (node (node (lf 6778298403) (lf 7896107283534492270646) (lf 6778298403) (lf 6778298403)) (node (lf 62128917192781) (lf 7231799291609604079624) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 91264834273318) (lf 2023543) (lf 2023543)) (lf 1026930675263766600))) (node (node (node (lf 13221601413) (lf 9329164394) (lf 13221601413) (lf 13221601413)) (node (lf 12550824083) (lf 8265096218100487585864) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509769) (lf 8781316788803793485836) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162407) (lf 999917871512141912) (lf 3162407) (lf 3162407))) (node (node (lf 1812111379) (lf 1116978477548781596) (lf 1812111379) (lf 1812111379)) (node (lf 125907571876035) (lf 9150566961834990714964) (lf 125907571876035) (lf 125907571876035)) (node (lf 1843297) (lf 7453178241490100633620) (lf 1843297) (lf 1843297)) (lf 3342681)) (node (node (lf 120409073885339) (lf 837768495193604148) (lf 120409073885339) (lf 120409073885339)) (node (lf 110514207752328) (lf 8855464099248444571744) (lf 110514207752328) (lf 110514207752328)) (node (lf 7047274569) (lf 84667764506650) (lf 7047274569) (lf 7047274569)) (lf 1026915282369413164)) (node (node (lf 1026919682161262724) (lf 8855401025763917086774) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430134467) (lf 7231862342004387381256) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 8781559997477323096102) (lf 16577650871) (lf 16577650871)) (lf 112159246762060))) (node (node (node (lf 13490069641) (lf 8264952078723155656732) (lf 13490069641) (lf 13490069641)) (node (lf 12282388647) (lf 8412724213885960978504) (lf 12282388647) (lf 12282388647)) (node (lf 9150593986187843240136) (lf 747674506507845644) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3227961)) (node (node (lf 10182836931262867980292) (lf 8412553061706957799468) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8412670172896167501956) (lf 1080980466318524500) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7181459491) (lf 747678908983590932) (lf 7181459491) (lf 7181459491)) (lf 3506533)) (node (node (lf 86321998758028) (lf 9150539922645040398388) (lf 86321998758028) (lf 86321998758028)) (node (lf 44535388921925) (lf 1035953267077333092) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164155175485482) (lf 130849266139168) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1080962875944468532)) (node (node (lf 7046897703) (lf 8855464076158700388406) (lf 7046897703) (lf 7046897703)) (node (lf 119311307415701) (lf 7231889363602151653384) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040505) (lf 7453367404769078444074) (lf 1040505) (lf 1040505)) (lf 981902375571374166)))) (node (node (node (node (lf 1138821) (lf 1026943869403299936) (lf 1138821) (lf 1138821)) (node (lf 1351104630041640972) (lf 7896161328929044070458) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135804653068487) (lf 7969885227341442498568) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244301) (lf 1071978764487606328) (lf 3244301) (lf 3244301))) (node (node (lf 7527046286980976582794) (lf 9150503880653881835548) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499295) (lf 1117002667207360584) (lf 1499295) (lf 1499295)) (node (lf 1794205) (lf 8191102043237306908684) (lf 1794205) (lf 1794205)) (lf 3490121)) (node (node (lf 84023517546408279781031942) (lf 8265123224305089069100) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 44535120453701) (lf 1026938371241181270) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 882787995705966614) (lf 1892455) (lf 1892455)) (lf 3375481)) (node (node (lf 2617548835) (lf 1026919679543509044) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 630578718380752904) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 882795693897973796) (lf 974899) (lf 974899)) (lf 1035930178205564986))) (node (node (node (lf 1409359877) (lf 125352782102539) (lf 1409359877) (lf 1409359877)) (node (lf 3557187619) (lf 1035930177333149754) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882121) (lf 666609712812425228) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326231) (lf 1071965570347958342) (lf 3326231) (lf 3326231))) (node (node (lf 1187857) (lf 8486511165991677591580) (lf 1187857) (lf 1187857)) (node (lf 46734412128323) (lf 1026932873683042380) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025195735) (lf 7969903243938975268876) (lf 123710025195735) (lf 123710025195735)) (lf 3391829)) (node (node (lf 14496743572) (lf 7822239241346715402292) (lf 14496743572) (lf 14496743572)) (node (lf 57730333810761) (lf 9150612001129799385178) (lf 57730333810761) (lf 57730333810761)) (node (lf 1071983720075411622) (lf 909811792090497050) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1008892084880637963)) (node (node (lf 6778429477) (lf 9150485880549023481910) (lf 6778429477) (lf 6778429477)) (node (lf 101553901283135817486237712) (lf 693629111553441800) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147447) (lf 1071947978161717286) (lf 8121147447) (lf 8121147447)) (lf 1117002667811340360))) (node (node (node (lf 7231862348606289805445) (lf 131950456062064) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1387139475112869908) (lf 954873080621727816) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14564384969) (lf 8191029985643268849676) (lf 14564384969) (lf 14564384969)) (lf 3440941)) (node (node (lf 10134659219) (lf 1116978477951549468) (lf 10134659219) (lf 10134659219)) (node (lf 125907840344261) (lf 1008922871877861460) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332689952801) (lf 738671705165398036) (lf 53332689952801) (lf 53332689952801)) (lf 3473755)) (node (node (lf 8043618172539944263818) (lf 8043681235024925491252) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1663051) (lf 8855473106447699329120) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 891797395594592282) (lf 66527500738633) (lf 66527500738633)) (lf 1116987274916986924)) (node (node (lf 3691372583) (lf 8412697182392592056374) (lf 3691372583) (lf 3691372583)) (node (lf 8043744303020015894674) (lf 738665112659066888) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121032793) (lf 1071947978161913894) (lf 8121032793) (lf 8121032793)) (lf 981901276328181844))) (node (node (node (lf 221195) (lf 810733703289798684) (lf 221195) (lf 221195)) (node (lf 16577388695) (lf 9150593976835685220424) (lf 16577388695) (lf 16577388695)) (node (lf 1558297154224275482) (lf 891789696731185164) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440955)) (node (node (lf 99516339626131) (lf 7896107278036934131756) (lf 99516339626131) (lf 99516339626131)) (node (lf 98531217785703672605851654) (lf 1080980467258097748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 8191327227616722354196) (lf 15504007363) (lf 15504007363)) (lf 3424615)) (node (node (lf 6375612447) (lf 9150548929844295155764) (lf 6375612447) (lf 6375612447)) (node (lf 1495239061920104516) (lf 9150666049822886068324) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856929839) (lf 118754235842592) (lf 62129856929839) (lf 62129856929839)) (lf 98964502642699)) (node (node (lf 7046733833) (lf 9150620988537844842550) (lf 7046733833) (lf 7046733833)) (node (lf 52232775721031) (lf 882780298319167496) (lf 52232775721031) (lf 52232775721031)) (node (lf 991329) (lf 909834881834975288) (lf 991329) (lf 991329)) (lf 1117010364392734806)))) (node (node (node (node (lf 1138823) (lf 1080987065200279648) (lf 1138823) (lf 1138823)) (node (lf 11611185293) (lf 954865384040333370) (lf 11611185293) (lf 11611185293)) (node (lf 9076798002144061571270) (lf 909801896888844296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211535) (lf 891820485338775620) (lf 3211535) (lf 3211535))) (node (node (lf 647199) (lf 8855392004271011168284) (lf 647199) (lf 647199)) (node (lf 5033730115) (lf 8265105227498765598796) (lf 5033730115) (lf 5033730115)) (node (lf 1745101) (lf 7453250294686092181516) (lf 1745101) (lf 1745101)) (lf 3342667)) (node (node (lf 14429708439) (lf 1008900881645305900) (lf 14429708439) (lf 14429708439)) (node (lf 48933703852103) (lf 117656200757334) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808365639) (lf 909809593470238742) (lf 61029808365639) (lf 61029808365639)) (lf 3473785)) (node (node (lf 12013838499) (lf 1080962874132480052) (lf 12013838499) (lf 12013838499)) (node (lf 14966972619) (lf 630578719991365640) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 8191327236412815376420) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 102263910547514))) (node (node (node (lf 4630618117) (lf 1117019159478976523) (lf 4630618117) (lf 4630618117)) (node (lf 12282405043) (lf 1116994970625966138) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769417) (lf 666609714423037964) (lf 66526963769417) (lf 66526963769417)) (node (lf 3473693) (lf 999910174259544138) (lf 3473693) (lf 3473693))) (node (node (lf 2214731785) (lf 1008892086894460956) (lf 2214731785) (lf 2214731785)) (node (lf 55531042054213) (lf 9150666036628746534988) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245099727) (lf 972854492306014220) (lf 122610245099727) (lf 122610245099727)) (lf 3539285)) (node (node (lf 1269787) (lf 8412535051706494795828) (lf 1269787) (lf 1269787)) (node (lf 99135754527527676485877828) (lf 1035947769519194202) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129454243941) (lf 1071941381091754010) (lf 62129454243941) (lf 62129454243941)) (lf 1080949681804935196)) (node (node (lf 125906229436579) (lf 918834387998048310) (lf 125906229436579) (lf 125906229436579)) (node (lf 5839167571) (lf 747672307484590088) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 8191237165519779430438) (lf 7986798679) (lf 7986798679)) (lf 109960491941960))) (node (node (node (lf 581639) (lf 136347898544139) (lf 581639) (lf 581639)) (node (lf 99517816152213) (lf 8486466154184659615816) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 6272586616372495335436) (lf 15101272277) (lf 15101272277)) (lf 3375413)) (node (node (lf 10403111059) (lf 8264952087519248678956) (lf 10403111059) (lf 10403111059)) (node (lf 125908377247941) (lf 8486529211176512684116) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510223393) (lf 882786895388737556) (lf 6510223393) (lf 6510223393)) (lf 3244383)) (node (node (lf 18143888236565) (lf 900818889976905780) (lf 18143888236565) (lf 18143888236565)) (node (lf 99740291233317385855918090) (lf 1117015860944126048) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121098345) (lf 1071941381092343834) (lf 8121098345) (lf 8121098345)) (lf 900818886352863243)) (node (node (lf 100066766635142) (lf 981884782781349942) (lf 100066766635142) (lf 100066766635142)) (node (lf 48933972254741) (lf 7231871349203642138632) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712122584) (lf 1071947978162110502) (lf 16712122584) (lf 16712122584)) (lf 1035944471856726100))) (node (node (node (lf 1269899) (lf 819740902544556060) (lf 1269899) (lf 1269899)) (node (lf 8120639543) (lf 8855464086054305038408) (lf 8120639543) (lf 8120639543)) (node (lf 14967070931) (lf 6125057699778824273932) (lf 14967070931) (lf 14967070931)) (lf 3350935)) (node (node (lf 14295474325) (lf 9150485875051465343020) (lf 14295474325) (lf 14295474325)) (node (lf 127007083520195) (lf 8486484176279750525014) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731139018789) (lf 82470351667222) (lf 57731139018789) (lf 57731139018789)) (lf 3441003)) (node (node (lf 10671579287) (lf 8486484157588052852788) (lf 10671579287) (lf 10671579287)) (node (lf 13758980293) (lf 126452293779558) (lf 13758980293) (lf 13758980293)) (node (lf 132507192058063) (lf 747687705076613156) (lf 132507192058063) (lf 132507192058063)) (lf 981884783653765174)) (node (node (lf 1400875) (lf 9150666024534118629430) (lf 1400875) (lf 1400875)) (node (lf 52232641372183) (lf 999873890375630856) (lf 52232641372183) (lf 52232641372183)) (node (lf 3219847) (lf 972886377069330488) (lf 3219847) (lf 3219847)) (lf 1008926169741606923)))) (node (node (node (node (lf 1335435) (lf 123154363039840) (lf 1335435) (lf 1335435)) (node (lf 7449468967) (lf 9150566947541339553850) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061472918) (lf 74773770665992) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178773) (lf 972885278631592004) (lf 3178773) (lf 3178773))) (node (node (lf 1302673) (lf 8265105201110486532124) (lf 1302673) (lf 1302673)) (node (lf 14161584323) (lf 9150566957436944203852) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 76971183112204) (lf 1826911) (lf 1826911)) (lf 3490125)) (node (node (lf 118209782210711) (lf 1026915281496997932) (lf 118209782210711) (lf 118209782210711)) (node (lf 48933166964745) (lf 8412724223781565628506) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214755541699262988326) (lf 999881587628425238) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3416479)) (node (node (lf 15235080355) (lf 1080962875072053300) (lf 15235080355) (lf 15235080355)) (node (lf 16040845519) (lf 666607518621007880) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 765703203097755686) (lf 1859795) (lf 1859795)) (lf 981894679258415176))) (node (node (node (lf 11074084997) (lf 131950724382826) (lf 11074084997) (lf 11074084997)) (node (lf 12550856883) (lf 918844282260521032) (lf 12550856883) (lf 12550856883)) (node (lf 12691900407449987481672) (lf 666609716033650700) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3211553) (lf 1071967769371410506) (lf 3211553) (lf 3211553))) (node (node (lf 1187981) (lf 1026906485403975708) (lf 1187981) (lf 1187981)) (node (lf 97926681079912863791333380) (lf 963886875604074580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1008928926708973726) (lf 6272586620770541846548) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3178841)) (node (node (lf 85231410240267290920763402) (lf 819754096684089396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 119310502125705) (lf 1080983765792981082) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129454243913) (lf 747682207518474266) (lf 62129454243913) (lf 62129454243913)) (lf 85770362912779)) (node (node (lf 125906229436549) (lf 9150539923744552026166) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430150867) (lf 74772159660040) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 7969885243834116915238) (lf 16712130775) (lf 16712130775)) (lf 1008918473160097803))) (node (node (node (lf 1630343) (lf 8264916049926136627228) (lf 1630343) (lf 1630343)) (node (lf 12148048020) (lf 963880279876485192) (lf 12148048020) (lf 12148048020)) (node (lf 136904298930377) (lf 7453178237092054122508) (lf 136904298930377) (lf 136904298930377)) (lf 3506485)) (node (node (lf 14161240211) (lf 8264961094718503436332) (lf 14161240211) (lf 14161240211)) (node (lf 7822338331541218279556) (lf 1035944469642133588) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040483) (lf 972858889278324756) (lf 6913040483) (lf 6913040483)) (lf 3375461)) (node (node (lf 1279038238836817932) (lf 918833288486420532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 981897982156300426) (lf 1117015861346893920) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1630363545429098570) (lf 91264834125856) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 981883684142137396)) (node (node (lf 3825524773) (lf 8855446061760190873654) (lf 3825524773) (lf 3825524773)) (node (lf 1531272257522401300) (lf 8191102041038283653128) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2040024) (lf 972870983906426922) (lf 2040024) (lf 2040024)) (lf 1117009265149542484))) (node (node (node (lf 42334217805837) (lf 7527172387765978988572) (lf 42334217805837) (lf 42334217805837)) (node (lf 172627285393450) (lf 8855473093253559795784) (lf 172627285393450) (lf 172627285393450)) (node (lf 14698569883) (lf 7453223273088327909388) (lf 14698569883) (lf 14698569883)) (lf 3227973)) (node (node (lf 99516339626117) (lf 918828890439909420) (lf 99516339626117) (lf 99516339626117)) (node (lf 127008023044291) (lf 8412724221582542372950) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603336999258325028) (lf 747680005273993238) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3285391)) (node (node (lf 14966579351) (lf 8412724202890844700724) (lf 14966579351) (lf 14966579351)) (node (lf 112713499443340) (lf 1117024657037197418) (lf 112713499443340) (lf 112713499443340)) (node (lf 131957436235982) (lf 90165322645540) (lf 131957436235982) (lf 131957436235982)) (lf 1116992772475125814)) (node (node (lf 94569476931722) (lf 7896107285733515526202) (lf 94569476931722) (lf 94569476931722)) (node (lf 119311441748167) (lf 7453367386077380771848) (lf 119311441748167) (lf 119311441748167)) (node (lf 3383707) (lf 111056043720760) (lf 3383707) (lf 3383707)) (lf 1035947770391609434))))))
set_option maxRecDepth 524288 in
private def p30505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19d42cb4f0587ae03a2768ce7b038139be1ce829b06091c8e2fd86568e3f0a54177471d873a02b235ec6bd0e051c6e78580628e2b05ac2fb470d85360b8a150c2a1053e1692385c24d04ca198c32b44bf81f212fa384c0b91e2d1c1e1c38ed08c43031c310470180da3c1237fc16d1e211be60368f148ddf0cc4737406380a2018a042c06d010905060378140828701bc0a142ef80ae0bba040c06d01010d56039835485db015c17642f180ae0bc20e9c05503a5043e029810e8213014c084410b80a6042a086c05302190d4e039835286af01cc1ab408380da020a043c06d010d0d6603983588dc71c5438346dd8e2a1bba35dc7150d751b0e38a86e28c9b1c7c32645f98e1a17e2348c70d0d85199e38686668c471c3431146158e3618522f9c71b0be519e638d86908ceb19e433a46618cf2198232ac6790ca918ee33c863a8da31b7436846bd8dba1af235ac6dd0d691a7e36e869e8d1f1b7434746398dba18e2379c7010df11bc638086f08d3b1c0434e468d8e021a32372c7010dc917ee39185fa8dd71c8c37946db8e461baa33bc6770db51b1e33b86c68d5719dc35546818cee1a0236cc6ff0db11b1637f86c48cd31bfc33446438dfe190a33ec71d0cf9165e38585968e071c242cb45fb8e06165a005c5fb001517e62fc800a8be717cc0054f3b819a3b4e0298ed2827f05ac09f435b80f60d6a048c0750121023603a808c83af01740eb435d80f60d721b0c07b06c1076e02e81da83b301740ec41dd80ba0772102c079040907fe03c81fe840301e4100420380f2080a182c05f0609048602d8120811701d4045408980ea0222047c075011d01a602c8068829b01dc0a6414b80ee052a0a8c07702a10c1e02f83068613017c184430380be0c0a731c2a31cc53ce601f8e56827f01bc0638157027d3cde1078f358cba194638086509e67113466dc5bf0bad31c6638815902ae30f2638cc7102b6336a185c05f06153cc62f689d28d2f19dc34b4f2f8c1618c638d86309e5b00941724f2b936a179c4db4f2983260712793c2fd08393c9602c803f00d13c8e2f68b3e8e0b1a0c300451b8a361c143764f219df6062278fc6850d271c743494f1d80f202b21afc07b06bd186e0288f1c8137026c30d81089e3b018c00182ec9e3709ac148436380f60d8a78cc05d01593c5e19383ac9e2b00b4042461d8c3a026a789c63d03113c4602881089e1f181435346158c2a026a382c71f0e0a165a768c4cf07653b1604d8ec5031117d6005809b1da217d233fc70d0cfd3ab67568eec9e1b06540e046178c2e026a310c02f00a202dc0ab80630c42039a785cee503053c262f38b709e0f064c0e04f0580a202c404080631e0718143074f018bde29c277fc3bb094211ba77ec4a1169519b638f866c9df718ac3204ef98bce2c5a77bc6ab0cee184a76dc075017e085c76d4ee99332179c4cd46498e021922766cee91705061e76681869deb17ac4c146cb8e3e1b2a389c7150e251abe38f86ae9de708b41274ef1845a0a02777c5ed17013bb6116824c9dd705e41484ee98bde2d62773c23105011886310871d0c053b6605e8ed89dc308b47704ee58c82181638686049dc7014c04d861b021d3b861268e9f050119ae391866a9dbf02ac148460d8e3a183276ec4fb1cc3165c73086de9db701140444ed980ea00ec0444ed78ada231230cc61901351a1e38686868bfb014c2fe410780a6041a76ac61b013517f62fe809a8c571c34315461b8c561c3430c45fd8bfa186a313c71b0c4d18b6341863c8bfb17f431681069da705c408346478e36191a319c71d0c6517de30685f70c7e060a341c71b0d053b4638e86169d9f18f40c24ecd81363b16762863c829f01dc0a74ecb8306039c764c63f1d8f1c743104e618e461c0a37ac07b1cc1072e38f86f48387070c00981ca82a701dc06b81529d8b1c6c30a4ec3813e0a42760c05d0326075a75fc05d0326076275ec0151d77009c0e04eb9925617a44934eb78182089a75ac07702a53a7e74f866a9d6706740cf85a49d6311642eb4eaf823209c2756c7110cb31c7c32c4eab8b6e0bac1fd4ea9846e096a753c5c10bb53a9673280289d4703d475046638e46198a750c23904b53a7e39186569d3b08e474dc0fd04b53a661dc83da9d2f08ac74ac1d104c91c1e38385968d9318d4358c7150d6117fe2ff86c908d93a4e02481c49d2311bc14086738da21b743394e8f8d5a3a3639186c89d1704f41414e898b2e1b3438a87069d0f0fec35686b98e461ae232dc7150cb53a1611280ac9d070eec2374e81884e39fe1db83d89cfb004401282de9cf7065c0ca82889cf30a2473bc079032a07fa20fc2a3083d39d603d839505460d8a739ce7318360c646074e739cde307c18e8c0c9ce30e6c0bf8411097939be1978317182539b63448e6b8dfe18b2734c23904b1399e05280a9005139960cb81990b49398e02f8395060539861cb83629cbf16fc25d4e5d8b12396e1cf80ac9cb316642cf841a8bbb16f42ee46d58e361b5272bc059018201a225fc0eb036600a220fc07b072a0d6a20cc41f0b36106225dc4bf015612ea72ac3c70792168c12c8e53837e06dc01446e18e3e1b82728c35108e51c8639187208787167c2cd81d70a610f061e083c30051393e2508e4d877611b2724c42b07463922725c42d085e26aa724c2eb066d) (ReplayFast.packedGroup 6 0x5740ab8b88a0db06c42804f4581063d1407448139bda2fc23bcc8130ef241b2846c65b0499344e6899080a11700cc03182bf0cfa180a844c3b71d5537b618d83271bd9421e02d805902553e467c88082a10b0eb42f883aea1070c6c18c8c26a0df1704837508180b601640994f8d852a3e3283fc723049941f67e28814a0f719f415e47798ef207444094d138e66344c3bc85eb0f01344e05380a908a2130c68985d90b7a41f483f82eb20f541fe2329078a0fb1fcc2f587e8a0f720ec2f58812a0f31ecc2f587a09a27017c02e805b1bf2344c1318dc0a0ef401c779507584460702839c1bb20e33f0c12c506f80ba016c11b8270a0db017c02e854705d6370a835c4e90a61417e2db86bd1d55186e30386890636186a797c5c7054905ce05a817302b611ac79f8f2f20bd41a614a831105d9419e7338304a0cb0e74182506386f2418614e835aa0bf031c0ad8140a0bb3acc0eb410f82e20334087505b890a107a0e9c21b03a5416605e8068a0af1bcc367505580b60164096505380ba076400f80aca0a30efc827c5c70b49413615b904b89c213e22c6c58d0b1e402a824c4e90a09411e1b790458d3e1b9a821c23d01e20972820c56b09c6157a81fc2c705aa00a2796c0111e5940f60238090a07736746d2855d1b5d40e613b81d11b5940de2a08838a06b1384819c4fb1f8b3f14374503188ca177a817c07500f206ec10c502d88ba176a815c48b0f1931360d68500989340ac6268367189140ae1b4836b1a1d40a62de85d8989f32846278263191d409e00f81d68893112466d502588c6176a811c2b919351c0e38190218d6a0f6266ac6b50e05330666a8cc102b230da7fccff90cbd1d4e2f38752a03f13ec80ec6e50cb9406e115824ea033170c7934c7f80fe0d4463f5017999e056461848038bda200a669c1ad197f138427d4c6980f232fc634815902b6334a634ccbf00ea01e461a815718d140562f785e71045404e1a8855ea02307e42b0500f86a211b2806c4952009402e1ed9009849e401e33086b6a00b20742f58858a0071bcc3384f6f9ede2072800c6e509f1349e0d68814997f01d403c807718ae349c0ae8cbe9fff088c429c5ed0bce214a7fec09d044d205e2f785ed102d3fee2f387409ff31ad41ed4ff78bde1fe27fac4a308dd3c0e01680631e061be27f9c07500ee059a630c15d02ae31827f8c0a305213fbe2f3879698eb056c63a4fed8b7e3fae22885da9fd3066c0ec4fe7808e02320d0c1a1034616927f2c0cd01353f8e1ae848d06c5085605f821501193f861ce83089fbf084c7eec19504053f6e651803519d53f662f385ed16f53f5e2f687c18bce2a323d3c4e109fd1e663d38799056e1f023d3c2b905661e9a7eac36906ce30e27c5cf8b05d93f4e016836901053c1601c8f049fa303140668c2c8137014c04d4fcf809a00a27e6c4ef1f9717142d24fa9872614441774fa18142076400980689f3b05dc06b81209dbb10041cd83089dab0e547e6498b82da3b54086483d817e023241bc8370aae15344c64837933a15444c5483588c6177a40ac4df09f51ff61db842507b51f5636d86de8ec7137c76e474981ea096a399c5c10bb1194e068814a88e3194c41e84710e923f2a238c6d108e23ea440a44718c7201bc368883d00e61ccc23887d509161ff23a4cfa108c620da329c83d0ca617a441a806d00e2088c3a447339f3a1ccc037806d02be038c0728fcf0ec6167412d4f9d9f3a125440a4fcf9f42175c41b4fcd85460c127e5c5eb10293f2636186f685cf13b40da850685bb0b7400a82e69f8f011c1bc829d05bd3f16330824c9f8716842854fc18d3a0dca7dfc23905113ef635786e109f216441ec4475894e11d27ddc2d11f730efc1f5429f8b3e141c282804d053e0b7a16bc2d70a153a7e74f8ef28ac715b42b14fb78b8e0464222841a9f6b0b442824fb389da00a2238c4a308e13ec636686b107b53ebe15f867d0d493eb627684eb00511d2610687489f5703940af4fa980de01cc24484910ffa3e6c3ea4fa78d3a1b3a7d2c22d05053e8e03980711f3d3e862f3883c9f3f13842b24f9d8bd620f27cdc3b908e53bae1438eea8c6f0dc434e86369f3300440e04f9785360cec1814f95808e022a7c9c49306bd3e4630686849f1f189c3054f8d80660c541778f8b8e0a018a7c4c48909260534008808a9f0f00ec0454f8582ee035c0a54f83814215f27c0c46109b53d4e0408f5303093dfe06e823902953df60908403026938de0e181c50476096a712c29b08223d0a042c0b5006e0db40424e239c4a0e1c1c88e229c4b38dc1c28e249ef7148c29385a4854f13cc2d242a5854e0a942d24f0b9e1609fa7bcc2a105bd3dde366846c9eeb19542cb4f73846e09627b8c3870c293dbe2f8884c9edb016c0be80ac9ed700b4193836d00c63da678180829ecf10442614ecf8c4e3b3a7b2c21d0c313d8e14680ac9ec317dc0404f5f8076030476d82170936023272dc1811cb53d7626a83ac9eb70a541764f59819e04827abc04d05bd3d560c280831ea7183431f4f5185420b8a7a7c69d06dd3d361318f3a9e970e7c2bf4f4984de09a42d24f478102039c7a2c6230c1d3d0e1cd83029e8308b413f4f3f86da020a79ec4d50309002e0848e6b00153c5e14d82de9e2b009c1704f119cca071277dc4cb07e2061477d81089e17)) (q (ReplayFast.packedGroup 6 0x223442d8c74911b22442f5888ca1cb22fc2f588ac90cf21bc24485eb10cd1a862f790f089a3088c8c1918121ce43a487281f7069e0554081918901ca466424484d105162a9415c8fc10bd6245c0d8807f0d413f06492919100fe3f0432e4aa5954a17ac55a5191924a46444fa519b8cc2094a8ccc0e503ee0d3c244828b09a23e7c37b865b0d8646548cbc1af18e946568c985eb1366464447d519391fe26dc8c8c1b1101f08ac1294637955217ac55d44d180f60d3c8c684d10bd6203c48a807f1886178c623828d073202b2268d185123e01fc62184d1099a18dc0b0518f96e617ac5a4518d954617ac5575189a3123bd64cd84891de946261a7848923123e7c37d869f23160ae41b9807f11ba17ac46b518b92be17ac4ad5189931e17ac4bf5187836231d28c2c4891695460e01181fea303439c8c08027216f0aac14e90b6a3030d740d18e66a2ff1b9c37486610d6a094c2ca83dca2fb15a42c4517b98ea41141b950f5a1ea45e62f585ef15e145de2f58b56a2eb0f7c269836ea2e713e42e783dea2e3233c2f588b499c326842f58986999b33346708159188d45be0d78814a2db0e8c1b7516b857239fa8b4c5c30a55459e151839506b94596214889ea2c710a458151618d861e9a57ac4a515e9457e2a4854b150d45763398282a2b7456c2f485e715d9456e57785ed15e145668ac85e90bd62b428accaef0be22b528aad15522ae17a42f38b5aa2af45545ae85ed16bd45562f585f10bde2e12886d10d0bd617c45c0514fa29e454e4c291518bd226228a7c5eb0be2267a8a6c015038d02a600d80a8a297046486f40a981520d8a2b3c4e30b62159a8a4c6b50dcd451e0d18204a28b0aac14e85048347068c0ca8506a2870f2401451418b3e166420b513f859e412289ec17701ae053289dc7110cb21abc127859507b52b9e0d282ad0a152b7e56f8ae6889b16fc226841695bf15c456f4a7f8ada15d453f5139835e2db289bc56d0aea2d3a89ac56d0aea2b82899c42d086e2912739c3c90b491bbe73986ee9d1f0ee47478f9aa14342841ee4e8f9d1e0f62898c4a7160144be21983dea25b435c099512b8bd617bc51b4567a23a159a894c56b15c9159e27185750acd449e15b8e8094fb29f454251258bd6266a891c2cf0a15448613a901aa23f0b6485dc1bd0a153bbe46580e515d9213e42785e90bce2dfa427ceef1705212685d884f0bce212288ec6e30ded446e2f385ed133d44664d091178bd2267288ad0fd222717a42f689a0a2232d2c2f38b48a21f289c2f38a24a21b2d642f48b549317014c4c5510b825e0d040955109a1420f7a883c5eb12d144164b485e712cd440e46591018bce233287fc5f121fb267c2f3899ca1f7034408150f9886210cc2128a5ca1ef226c2f38898a1eb2b4c2f38ad4a1e722d4878c5e7116d43be2f38988a0fb14dc83e4f5381663d4a7bec17f1ef93bee0b78efaa14b02cc852461b8172186a81cc5452071427e05b81849a5b0c846964e31a13e38c279fc0b51e7d3e2624a8f8888eb0eec23a4f6b816a3daa383c0bb0e0d1c060168700a1830e0c860486182f62182876c17b2171429e01a90a69e3705f478d46f981621be2875c0f51d51416601d9058a1d3439404690e7802607fa7d2c06f00e23e92872c0a103fe009c1ae50e3873610047cb46a1841e0dcc32a86a0a1c306c410750df889e1062693c53d1a4d43760118011038d436e2d08530a1b3168c1384f07807e3c1a86bcf59026943561cf81d3830213020c8c19103a5434e0248102a1a3380c708855d1bc531d615c87a698c7318c63a8d32a19f16dc2d685b316f9433618d8e16a19729f4541856b151129f62b8856d14f9424e2e284e90a5539ce8498e72a13b0a241098e788ddf424c60f86ef1849424e84e9092a19315642ab8a78a18f2b8c15c8ab09f0f02f47c350c5832a0712861c4f10051430614b836706a521a6144829090c30e5c24284c090b721a442d81af10c121a60d581ad10d142fe0c981da983b0c3c60e50bd87720f62852c035214942ee2f685e910a942e6242814ca16f070428550b582ba3d860598f60a1670c5470e50b1879e1692631c15d02ae318a700ce0f1c0215746f050af82ea0fdc08450ad89160b7a70bce17064e0cb47164e179c260ccc70b50ab87a20b7a0c5c6070c86062a854c01b001a12341f182dea0bf0edc82f50a782ba02cc0414173807205ca852c15d1ea931be01a80b318dd2efe38b85d497772eec5df830f1779428e02f805921462ff460683251825428e6968c07061e307a5d5c30f175534b618c8d2c8f330c343cc50a18d6e198412a4e319c62385419a8e169c630cac1968e30a13f0c6c18a831f1c35427618f831b0642390284dc1b12133095484bd01d0a011f4e0b681888f73305c1b58b968f331e643dc82b50fa542562f3881ea127424c19883331c61424e71583351c5918663218188800b1a243438e6b0c3200140844d2d862630025cecb9d1a5a01645f9509189d2141a847c59f0b321072299c5eb10a914be29985990a5d3f9618f8dfa9e8b0c546f84d2d973a34b41908e049a5b017c6fa4b9d80be01645ce8bf1066637ea637c15d1e89317662e8d2d02b631ba62ec15d02ae31725cec31b063201645fc4b9b85320d4a5c5c1711fc92e265c48b9d170e05645cd4b8997122e2c0ad8bae9713) (ReplayFast.packedGroup 6 0x46bc1a8828b13c608ac2d7827521ca0ab48f785cf1c0545b62e1916ca1cb4394282813709ba3a2472851e785fa0d2a8e4c4e90a1145a617e9168a2db0bf4298511d99c2126c8f5911d0bde32048e483b90bd617bc7668a8f08620acc8b691e707b147262f78636a23b47ac24d828b093247b44f091d3164e2d5c1158aa906a229bc1598b5f0b6a47c487c86dd209242442e1804d053e47240e046dd96a2447436e51f186a20f6474786b3026e1bcc36e90492122013476851ed8bce47b459451efa17a3a3c35b81370cc2475412681a50a0d47b61dc85e71d9a278c53891e1045616bc13a8435217a1ab435b85fb0cc2138c12681cd16a547ae24c90f4a3d30ee41a8843105660e8c1ec836f23cf1a743594ae789ba2b9a8f2caa923a62c9c7288b569feb3fd47cd8abb06a22e0a8f1c013004e0b7a7e5c4e91f953fd61dc8ff4a3c32aac1598a70a3bf0b2428551dd95aa10dc52751db845616bc13251d58b4213b48d051d3964e0ee45695133872e130a87cd1d521f244cc8e941a3834607fa8ecce411ade133c72351d5a3b647648ea51db957a2b4c2178a46a3b310a421a8a52a3af0c0c29751d594de109c58351d3958210ac52651d1a3a225f42508970a3a31294251896a848b09141238028a39f0284113511d89c644728e6c0e91d9206128e5c29d06b9472612284ed0b4945b655d8a8f06a245b28e3c229049947160d5824ca1cb1414872850ca38714c429691c1873a0c0a5b4ce65038129d614e83608aab1aec366454996d215242aa8a7496d32da42a78a849913010c04440a98152124464451b78b963b32644c0a9191245de22e85de99133b3429ac535015246dc24b835f06c202ac01380250932053411191a10b3a40b2642c9e30942272a57ac4a315e914d6054849119c2088c05484990a69320659385eb168114d68db91c106c2005485b802703920d7c050808d073214d48c7863710be11f403f81b1190a32248bb8c80a383125c05451bf808602fc04451bd894e128c58345358a6a02a48ddc49119c146860ff82888a6b46dc05484910932125c8d7835f0732088c1b0802703fe0aac01280ab1cea053414582890452167429a85e70bde46845a9891b13c6138429c81b104ea40ca8dcc4a715fd46de24580a8a36b116c54751b38bce21ba8d6c5c30b4943a687487a68def407c12a46dd96be46245a841618dee1b7428e40a982c202a403d8589073246b28d8c3990b0146be1b08223216d46b61128f62a0434084825504d856e4134810d0210dcd46ae24a814d051146a61dc91a7876e2bea8d2c2b300fe30e229ac1d70a69468e73087a6a3432dcc8cfc5ef16954676139824c901f203c4375197951e46562f58a6ea2ef13342f18b5e99c346046704fbd85723ef2766cecd0bce45da8c9c1d11af107de0fb8f9ea01340241ef518d88c617728c2c01303ad45ee4af85e712b93fe61db8ff8a2eb06941569108a2e707446bb5171931a14ec4c94fb38a1a141c16c8fb2a1e308ac12650e9a03a09520b0c48d02c143962d08e789f8b17141384fc19ff2406a42fc6a122e113462e182fd082d05860b084d110be120414488b18b3a1762446c0450121219e23285d690bf122487a4161891e05844588223233a088c247816110ce0d3c42f888d1f8213840d88c7521d21b7a7e0c48921c92236244888c9deb178c2af485f90ca17ac244885e93bb3f1463a48fb845609d4126480f8bce21b20b0c223233a088c0b08ef501ca0d3c7e090f100fe23ec2f5828b22e606c415c837309121a6c4ee865b101d45ce2448b4491f7039447d50f1924a17ac24489169f8312245524a97876e0f6a47dcb6d05160ae47e04161844646740b0463983a2324a23ec92b0bd62462226d0910a5e424c76041cd834a42420b0d0f101ca13448b38223069e45cc47d81610bd6122423e8481051208a42ce85a1047e113403f917b13b216d4139824f0cba195c3798663231209945a181cd0a6111362f58aa9231a26cc8ca84e1036216d432e86570bf61b941db87a7152e0adc2268a3a82c323ec1a7822309a243c48b980e522ce122423e8481051208a411f917500fe45ec5a589eb04e6093c32e865f0d3a18e41b884d702c145d655d8aaf1556464c0d8865d0cbe1b9435a87a70ffa0adc54d844d148523ee1a7822309a243c407288fb091212041448229047e45d42f5891511be09cc127865d0dca465a8bac91f1236239415c8273049e197432f869d0d6a45d247dc8ff0bd6122447d517381ca17bc2f39173233e01fc8c2917b83620ae48bd519f955e0a2c27081b123261974372855109f545ce2f380e5123e23fc14584e105722394890865d0cbe1b9435a9172a1e3088c878919da16e46661ae91918732162285bc027002a42da8c4c4e30aea157a878c4d121e2122424082890b3a1764670518380fe0dca8c0c5ef21dd43c6111834f0dfa13842f388dd12be01fc15c83730d3243a6375917d0abd1bf62f3898e89a3134437e848f113617ac24488948dfb13441119183230243a437e8aeb091217ac56746fd83ee0d3c8788f9f0dfa195424491890362083c03f8a950bd62a428c4c9070bd62402878cadd0bd6122456550e989a225a42f5848912c5439e2f3896889a3088c8c1918103ee0d3c268848f21ce22c646484890bd622c2873c48f091243947cf86f70d86))) (q (q (ReplayFast.packedGroup 6 0x90c2d251dda46e48d48ee4eaf8b8e3aba91cc0f504bd48de5478af108622d7a91ac435086629c2919c43513fd284650784a7142148c606980d50b4948be4c98541133941fe2d4907ea45b3ad40b3522b83a22d42542ca850bd22a22914d229086a10a452c5229949610bc55f52278b8614b284bca5b0bd2297a687d0970499342e2f689f8974f343c5d3831b1a1548962d485ad163548862d485af13f12c462d88b10a43f24840d88992a43b0a6c183521b973a1eba90cc5cb109d485e38885d4a42b0ee459f5211888e2b128fcc5c50a59468e24a81369ca30ae4728519da00e42f28c3c5e912ad454e49381b1133944e654785e9151544465a0910d8bd22cf2861c461069941fe2d985b51391415e34986a49feb16f47fa5021856e152c8104ff588be175a7e6c0a10989394615b8a4095830adc5604b23856a2b062a98c4c91bf0ee41dd8ac08347415c7284137826e068c59188df222127762ca91c4826f237c09b8ecc83ef487c126413789323f3409b8b2303ee08fc11488df0bce43d448d89e3093606c413a89dd15553f360fb823911be33820fbc49903ed36262e185a50b9b13bc86141f791be3b3409b8d891646237c27081f7091e179c87a91f70b9a246c1dc81b112b63dde14589e283ef04dc591848f0bce126c0fb4e1988522c226c4cd890bce2c8c6c6c7491311362659188df0e92261a6c3c02703892c8e2f78499026d051e1a7846c826f237c0d1918f11be04dc48c8ea3130e06c45ab84e116be123c8e98147051627820a3c22b0b6a051c2cb413791be04dc23e4a91845616d4371413795223a8c46f8137045208fc6708ecd0bd606c44fd849b0c6e31d437481478cc2467209bcea311be33842f581b1026e0a2c4fd413791be051c6408ea319c22a441158b23026e09cc126865709363a347fa4b2391be051c6408ecd1522068c73c91a10026009c24d863706c20b9490c414791be2a440d181471cf246840098027093618dc17282b91b12135c6ad4ac585fa0d0a55ec3c709de46b2553c5eb151d2a961e38fcc9523237c87a49d99dee0eb24adc22b04ea41fa46fcfed0932237c14581a312b62d144ec8aff16962b2c1db849b15463a8c4bf848f163e0d44253846d0d9a485c27190291685256e46f81a30bd62db456e849b155e123c59891e9206229ea46fc49911bd245e4f185e913bd237e7f688de921f401c1ee47238e46094a46fd1390516068c24d8ea3091e12ec70c88df154a245c5678b0313062c8c15c81b1094e40c416e81c31b19237e145913909363a8c2478e19121e256c4d988df126a27144dd8351057206c425383bb0bfe1e9a4adc28b2272126c751848f121e138470c84bb154e02a40d185b52062070c4ad822b035e2a441dc921b23452a465488abd06a248824adc2dd11ae256c4b181ad1b0d243e270890f15e62b144e68973230e16ec1db92109c332c245ac8b2913122b541dd91f8954f454c88691591c3213841dc91f90bd22a9c58289df06a23dda8fcc4e11612246c4f18aab0b7606c41158e619cc231d20fbc1f716b144e624c9138a31706c490951399fda17ac14581a31d46126c24792272062462c89c84e1243a47e41159214a43b17ac4e0822b244944e62f58a89154a2bac58b91390856487290ac5eb09c2489490a8a9b23d2297a90ac3b909c217ac2dd8425242a1c0c1a882b71485462e2f5918b12d1489e550897d15fa275c59d8ac9057208ac2dd8425076e138438152258bd62b0c54a83512429488e8a48c749b0f0ee415c83510f4e1b7c746846d093e02a415c83510386361a910c4a71b21487e80e87a69eef129c7bb521b8572486a90ec55323fd486e15b8a3a9f4f3e9c1b752158b760eec90a45ff8bfe1b7a90cc2b906a2361a8c3c973230e2a727bbd2171eed07de5948aab03ee2b5289bc2b70e05439689b90e516b9485e11585bb0dc51a3e34786e6848f091c8d052159d12393a909c1af11b948461158e6095f3128c2528af8a41f3cd412a520d8caa1ba2905c1d10a3948261cb84bca40f415c2af471d80be1c72902c027079d412e1ee91492095480e29d8814a40306c48784949856e25220fbc351057242f474786b3026e1bcc0fb8288a09b10c482651ff857242f48fed1490a01455e15c90208347455c75181a2a3ef2ca42f38c80a2af455c818828b23ed455e818849b0932455a8fdc41b083a0e6c26051579162455a70ccb290bd22c92654c2b31c3638641b48ca8a01708ac1dc900aa3ef05947f691f6a3f326dc8f489b0a31717ac8c5899b23d2255a8fbcf9d0bb204ac2cc91f59e72141a8f9c505009a07028f8c0a1098547be1e38e52a3db0e7c25e45558aaa393a8f5c39706bd47961e385a4a3ab3b1c3425169845606ac8ce5157a3aa468473c8013004e0b7c284511da07e1412820c351208143962b58b52a11b064c29841a3891e068a7a7c39706b91b761598e808347068c67046cf89d245a20d1c1a31902179c2f78b288347126c88e9157093243d4766863707720d4436e85eb10aa216414589fb0456423415682d5058e068c1228289026e3fd474786cf09a63d3a846d04921ca16e45be46dd9d9a18dc1a8849921ea0ee440e881916be0a2c4f0822b0b6a1b74872909105aa0b1c0d281a3048a0a2409b91e504e6423436651578bde179c24c849b21ea3b348ab8aab0772) (ReplayFast.packedGroup 6 0x4bbe1df92858b8e046420e51cd818a05b48e64fb7891212540a648e780764a12468c8e7035e23422ffc3bf1f6d13e61dc84e1057213e41a885fe9d0f39fc1db8e869c5308c413f4dbb8776403a694c39f0af931ae6dd8c6b02b634a26ddc15d18d531560ae815718a934ae0c9826b03ad337e15a84f898db31b46e28e270a3238fa636cc6d1b7614446e34c6d8a2a144c7144c5b98b6056c0ab8c6c98b7316c0ae8d2a998b331461d4cbd997a30ca3c4c00f00d11d563c480e50ea9332e6208ccb02b2337a668ccc302b2335a662ccd902b2331265eccbd02b23342635cc6b02ae3162976d2ef25d94bc60d581ad13194bbe2a285510aae2d8a5b4c03f16d14bb69768b6f0a822d92976c53d0a9a2de2975c55316dd4ba64fb82731339409e81380ac806300c403152e780420b82972c5e70bda2332971c0cd02114b860668140a5bf0e5c2429060981730442358c0aa5bb0e5c83052db88d2053296cc3f308714b5e14c838b05dd4b5601680628f331e640c452cd80224b32969c04d00520b2c95a52d180e201bc62b52cf8a064ad2966c02505c14b2e0b68f21020d4b262f692c78bd2233a340c6810c254b1601f8505038d3cf605d8f3ca5870e54151830aa583070c79492bf846e012412d4f5d862e3d7295ec29d1e9d4aee072901aa573046409952b787060eba95ac04d03914ace22185d6a56307540e052afa49200a4075825aa5534aa447e52ad89de0bfc2985275846e49d493052ab81fa116c1f552a98bce23fa93fc39706b549b61e4841ca3a701348e946738ce611ba854c46b1a75428e28c85131bf5427e01780c702ae02dc0a0927f00c5421e0ba83f124d941a61c89068a0fb0e141f990689dff0e2c14c82ec9b7f031c0b581409a07132c0b7909e903f0a5418887e787ae0af2345c6af0d15029e0538ef28a67406c053d0070ff900660d7907c801b1de42f787790a66029c8438779003200343f392ab08ba1e862478102814f1e8405387790bde175c42a47a18bd61de21dec0c5077a0ff2053c7790bde029a3adc13d1dfd029e9548779014e1da43ad8d13094a1db238dc0b70e351e667728062814f1e8484a92a91a26029c23287e70ef21e742cc805f00b242a4246850521461e6470b90cd1a5a38723f3c779103e129425187e6814f1704053805922591e86954877900be017402d92ad173a425468985c10b7a1dd43ce8459255e12946df883b03a21e8468152af8fe6128c24587e69b7f017c02e84a507ee0fc441d81d11b7d1e763ce84a50f654ab695487790a664aac2e082730ee94aae42a84a50fdd14ce68985328eeb1dd42528780a55316fc680cd01212b14cc3bc4d018bde1de240cc5a10b3209c23f4c22d0bf51f563ea851e8f430fbc6804779a12a206495490311fda1e843f492ab0b7a1de2955d0950bb22062954d0950e662062953c3f71f154a961689048a5473aa40e3461b870a186a935c49f24d540962e09024800b014c00252a182da49b294fc3270066018a7c5c61b063639ac37f800900023e2a5c5c06f17154a7601f8ea4a5370bf494cc44f06954a5e11080aca52b0eec09e846ea527012c16f52918b021622947c205043138c6055857c862738c4601831318494a3608e841d24be106a945c11d04e14a26921924ea50f04441385285817a0232941c4eb05961412933d2670a194a060b38f9d025549fe3198602962316a4588527d87720f7293dc5c50a612bee8de8afb164d49e62768506a3cb171c8f240ef837e03ba93bc1c124eb064c757527183f2082a104cd85194608246f152638092070291ec2eb16391c6633087190ba948b62e18e72a44f01dc03c8288a3a701ec8e951f38a5e489c73151d7a44e475a8f0c1f904fd3aee0268ebb05bd03ce24a849901e53cfe01b8f3e9bcf16840cb91f281e7088c938848f24c603cc3a480f5047a059c2b3c1791d6903ce938849b091e48b493a80f303823c34013836105be41242b391e90bde289c56a891b247a2d648f081f91bcd49d6247849b24e248b493181671f323ad404f80ab1e4a05dc0bd812d08ce0a7c2c485812092170c02682df053610827ccc0231f3149ce0268504a3a70a7401445678bd6179c5ab8a251232261c8e98aa916a22c9c0fc822d0acd48b693192710b12424424d848f0a0e14342758e7d05be1604055804b245949c61118136a4df0744566526d818a0422935c38d1c4547a65788b5f17062a3c55d91e91681159e1a88566a4c71264931849b24d31434023926785be13ac28349999332236a931c49b0446498a932c2a906b5498e022883ca09f413c8f7d24f23dd3f3604f8fcc9623433c588505f89c6417a930c1d91d5d497e1cd8304a107420c495504f846e413a189c313181d469e46f91a7158d03be729924901dd49762e292430b4903be077825aa4b700bc03152598a8a2a0a92bc29b249149560d58eeca4a709c406d85a4933325140fc8998a1072e0c0fc8a369c6738cc8418e42a4a30c641998bf0a49f171c739524d8a0e168412c524b81de00a2476c8f1086623b2924c23b047a00a2921c2412485491e47b891908622412922c17f0265490e1218028a4832eb41fb8c129acf381c2678d6695f7129457d523fa086097411d8028a47b2d6491dcaab06a22ca291bca310aea28b240fc81f101212843f94145828a059a91ac5c70792)) (q (ReplayFast.packedGroup 6 0x1d9a39bc75f0e5a038c00b87370fa21cdc39887cf002e1974372878d0ff620047fb8c7509261ef23c6c01721221d162a287fe8e6f1d7c007801d0e5a1cc40818cc50e8a1f3c071801703621cdc3fd865f0a1a1ad43b3c2ad225e12543fc47378e621d7c007801d0e5a040c0718017198a468c3c685d11de51cc600b848b0ece1cc4007801f20ea1cda3e8d1210fa21dda39bc48b002e424428687ff05a21cda3e8c253045a0a2c3c6473189161cc23e6c7cd085210cc3f647cd8f9a10b43e847319006005a396c0170e62200c39880170e5a1d9e2a887fa8e5b01d403b81670e621cb43af80170042003c2e785ef18c61fe4111849308c2115c3a287bd0f3e0b7c3e7876723491cde2a1879e8e63005c39b87310fca179c3b847e580ea01dc0b380171ff6122c6918831002e179c2e88767107e333c3f2483f80ee01d46348c5f0aba1f5c66648318fb2005a3b3c223001e007c0728c650ecd1f5e05285808ecf005c2a287d68e6b005c2a287348e6301d403b8167002e1d9c39847d98bce211a3b3c01700ea01dc2f385cf0bde318c418882308c231c23a5c3b708520f6a39bc48b00ea01dc0b380a50e961d9c41f87370fb231a462f80e50aba15f46664d2f81ca3332665c00f003e22c40e28f72998f07e462bc07b00ea01e403b807f192e315c1a8813d0f21318e6318cca98e3005c2a787b698bf01ec03a807718e2331c697815d18bd1cc62a887309a47173c00b4cc780f601d403b8c71198d333e824917521211d2e2f680168e8f005c2a885450e8e42443a54cc580ea01e410c4cbb801e007c0e34c65838242425dec5e71061209e413801691632ecc7f84827844640bc4588557104d22c62a880168f57179c3db470b86a2481c23645f580f601d4167837e802f17d48028017014a008400e800f003e1c2c8338f3306151c2e0528021002e1c2c18185bd1fd51c2e23285dc8beb005c05280210bea11241818ff5061517d624987c508a61d3c03c884300f601d424a873b00fe12244038351192e07e43ca8bb309221dac39d807b00ea007400787df0206039461e4453844633121f0c07f06e904e61908e16802f04e400b41fda02e32ea0fdcc651a46056c667413981461ccc03c8077116221a200bd00d002e07c40f781e902721e545d9876b05161dfc42c822b0b6a1c2a09cc843002e07c40f781e9003e04e40ec81d703f6424c2b481fd0e9e07e4938864b0cd61bac2b0859304fd07f605282230af907ee00f81d71086005c0f881ef105a15344268223177a1d3c3b5813ba4aa3cd493841398e76005c028807b00ea01ac03c80771b4a322c69d8da31b3a02c4016813902760e2c14c81fb03fa17d200bc01707c21eac2294c6782b6319a3d5c3e1014a4a42229c7331e810f8600b845321261eac2298017001e007c8249091055a069411181c10e660a2c11b88430e9e1e5412d927101c6193c7e586b107c20ed41ee87de8f5702942be4017802e1eaa813c1c1104b168428347ab904a01e403b8ff105121eac2ce9336904b209404e800f00d2088c8188f41a06e2132412c09d001e01a44128ff0998b21342f4885890cf31746624825803e2ecc00781c103b6029481885810efe210c3b5874f10b220e40d5857523251eae0528581003e076c41285152669114e22987ab10ce20b429e8839002f02940518017013a01e403b902710d2167486d4c0b986213dc61c4867813a003c81880688f57114c3d585c1013a003c43380688f5720b4007801f0a9a2134421828b04461e540e2874f1ee606b40fc876b0ce33d04338865124e1114e3d58c0b08a61ccc41c44538f564ccc29d873308a62162999c73310591eae60587ab26664cd428a93378bb220e299ac0a50b02007c0ed807b17b601e45e98be30a2220ca999c59d25fd2f4e5e9855d17c5302e051807900ee302c2ce85c510d1302e2ec8c0a9f7f05640c24c1589121312605c859105a154c229c7b108a617ac40e4bbd801e3dcc1118f28976701e403b8fbe8f571eac8148077176601d45c98c0b092a1cec0ac8bbc8f571eac60a853d1059114e010800f09260d2c22983469817216441680a501460084007881d18161304246848b0f8a0b943ef82b917f9302e03b8bb300f6304460584a5100e1fc4998c3c5090d30562ec80a5003e17042c081db104b30542898bd88f5720e42ef88250aa611943d5532f81da044c2228130a1770b6c85d532d84324cae05f808aa653179c4ab5327899e05bc0c4520d8422483427f5321a642259a992c5ef1269267e2f3899ea64703140ba8108a6430ae44ae531f84f209dc49a531d85f2107298dca930bce2a5298cc97f035a235a98bc9710bce25ba48ac1af03562452822c375208a140298ac5eb13f54c4e2c9824c8317062c031531193c2179c4f1530f816e018a986c15d10b54c2e34186be8e0b1c1477f53098bce293a983c5e915e119ee341867a9f2302d477f83691f214a7e05c929ea60b22d40728ad2a6070e7c29553018bd22dca97fd2271fe1207e01c881e850708b40fc8282a41716e490552fda28a0d7297dc1af04e608ac81a419d9d82075c0ce82588907100473142a98552120c1b14f1580263c5297cc04301214bde11d8258a5eb06ec8485289a51200a2932c3c524c909960e8823104c9114e172845305c14bce028805300ae2ea2457c5eb115d) (ReplayFast.packedGroup 6 0x275c2d68afd1012169c95692431981348e2d4897d166209e42c78551035e40d2660c5a90b5a2bf42d78eaf13ad325617e906a988f08dc274904f212131162d485ab166e16bc4eb880d0b5a2bf440482370232112c75781d50a4a04bc8f280eb01f200a2621c4a116352bde57b84a5164131065928af9167d1d960728764987f05ec904452185d614820b0d18909c60582607cbd1064e303a61ec3511f4e36ea0cdc05d03350a0e11681b1050607e4870815b04a530ee0db92ae9873039483b83de986f0b2c16d83e9247d30d616883eb0b3e1412619c62301d130c60fc8e28985f10a48b54b4f8bce123c5a74c2b8aa21752605c18122652d3e2e18b090b8a278c2d38b290776302c3878c2b131208ac2fd8b4f209230bc5a54b4f9652170c58483bb0b4e302c38785c513c630ac4c4822b0bf62d3c38886af0b7a0ab485e8ad522aa16f46178b4b05a203ca617c4e116b130ae2ce8748981716746c685c316122d3c2e289e30b4e09d42ea85bd0b8a278c13a822b0b862c245a78551169642448248499034a0ab487a919d04992e1e2a88b4a969f10a424c8ad494eb06042614a3d8372040412e408d817e0114046849b1db520fe1bc8a74904f05e40b347fb81763dc230cc37f091a39d21c9c0b7254d001e0038b8683c708e412e419b8326332a086c47b0299026e75981d8800f026c28780c1000d026e6228017033630cc04d80a1107d026e04d8c3b188a066c6198515000f026c61d8007188e311400b8c2f00b204347e78c3f015a30f470b838506320e7c14c8c4305de05bc26786190d11066e6228017185e016408681dd03b2348c00980c1015a01a4186819b03c6160c11341e3985e001c6238c3f073e310c2678e17070233041d9409b986e001e0608c45000e143c2888c3b187e144c6198fe9186a005c617810d01360c3419e833f1872310426a87fb072a3c6204dc0691f42209a003cc3f188a001c79c8c94800f078c62080071876311418c85851c2e30bc1a08c390e3e3a443438c430d4e3f4404d41e3800e30ec62283190b0a385c1c98017185e20c4353868705de0bc414c83ef187a310c1cb8c2a81371fb461e4007988a30c40508395187e30f400382fb1e721cb461c837f1faa472460583251479001e6188c45187e1614617839b1886133c8be8b4f09b60cfc0f18fa1186500161c2816d062e0fcc00280070135001618b80049f9f0e64667400582da0fcc002471f870a0c3c38f47898f12333a61bcc37188d33b62f484ac907f04340f48cec8ff70e2461e883f1f9e157414b87fa9d2330ec748851118893a4661d8295070a0c3417786870d4e3a443834fd180f60e5c0868ccf068d3f3e70b8c3d107e0e0c1d64c37873a30c2002c00505d930c662280171857043466741e383c63ce4618410d987e385c617817d1856060462184cf02f23f440868c33186e098c9654f418d560eb270bc0bb185d07fe0ca821303fd30b61878f5a822b19040c4410d985a043408a8c2a821b30b40868b86985b3d040eb410d985a0754082810c985b3afc70b4b87988a30b45c34fb18426089a7a0c1931c2f30c470b8c369e0705f40904c2d83e230da086cc2b185e348c0608c45002e098402e81d90a1e17147818069061a04bc885833f187230fc61d8295070a0bbc3448e6b1e7604340838c2d07ee030c621802902f613bc9818cce9e6b02ec41988310d5618ba781cc45007e3252779c0b9264d3a7e1c1829706a93a462c28c448c5b18b43e94e1783da31126bdc29905dd325664a8c309a4705b41358c2a99db2e1c667c059018202b2666c5e72379332e1508fce99831864354419b8336064c10c4c9583da30da63ac6c7087931c68c2806885530e5c1544c69867a1cb262fce9f1de12f465e88c030636386a5e8c30f062a306a5e2cce101ca217a202cc6b19810ffe20283ff0b492f0e23e8bbd8bce256e2f7891a823f047c2e3841a908f0eec385483f907e33b41b58c3e907f0db41b38c3c906705b41f9810c90630e1426a83170765209e00a830490070134172480181623c0a3ffc04302051fee352869306a91fe602581028fdb0d9c95b47e581720cc41d987d99e1e018a3e8cef7075d026e04d80050f9f002417647c98f9236146d681e117f11f263e481e903c62f123e4cd7303de2f523dbc7b71aee07c45e147b783d607b45f047a582f611ec0a747a19bce070a3c7c1e303d22f423b2c3b91f6211b23a9c0dd02951d1e09e8e908e8b1e942f587b68e6b0c6c1878c068e630304396c04100d117d6231845109750dde1bb92bc802f1cc400b82230ea61cc411187450f7a005c4188fef002e156c0fc85d10e62088c3a287bd1fe21d1c87585f500f601e403b8ddb1a820d4409e872d0e691d1e39882230e8a1ef43d08017001e01e400f81c121221d1c41987650f1e06ac13c81f91af51ef6007801f1766409c91347a18a8a005a3c6c4e320251d9e1df91ac8e8b005c2a887448ebf16bc4ad4745977a005a396c727227e1ca22fac73104461cb445890eb0bea005c3ec875f0e8a1d4a3afcbb31fdd1d1600b807500f207e42f385d10e821f2439bc07f19291cc642980168beb1cb44138ccb091a005c2fa855b0f3d1cb639687310e6e003c00e87a08e6f003c00e872d0e62040c07180170ebe1cdc0d287d10cbe1ad43b38cbb20921d123b3c7cf01c6)))) (q (q (q (ReplayFast.packedGroup 6 0x4afc6b684c923b14afe26591d8a42706b490952b792e210a44b452b3919e17a446552ad8bd22c727a3c0c702b63d1a81bc16d018a00d40ae80b31d95054e0a981668acf059c247856682a7123c0a94f1f8b4a096c06a8cca9737411c81b468b97363c7c77f41a3877604f40d14337884e3a043458336a54f0e648304cdf8a76137c66f529da00e3a6288ec44f023204bc88e80230792034c7939260a4ef003c9735257916e10cc44d5253913610d4445524f804a0054081511d823204bc95c803d02053b8e92f908e9cfb0a6c8c44d0785ce4472339c13d077219cc7734c7598ea18ba43ec94710fa039450b4cfb9cfa1fe21c7c38f1dc513de6848cfb09ee341a91fc5a10135482615b8c389287284c43c80e51285481e089908ea3df401c12951db926a10dc49640d981b23c0a2d4c5af0b52272a8dec5ef236b179c58451ada0fe16ec4fd4c3d89420e8c61e51ab95f62d028d2c0ed01f600a27dfc16b1f7d14762d8851c83e712640f94f278b863c9a84fc16b213d3ace0198eb2800b02ec0024831817620c239ac3190e692e6e1c58b9a9d3f0d9c74f42d388b60b4a616c385185931c60608c70a33b00fc7944fcf80f63f3a8c9c199259d462e05892d4a313111497751858b864ab2834c3ef20d136fe0ab8dbe9f7711047dd517d80da4b420a9c17702a545d602c929ca2d7090c92951338496462a897c4892355436613a91da94a3294453284a514c130fe2428c3e9d4b01247524fbf81663efa82bc3791f8e12647c34e1582e24b8a046c217011905961c68367099e430482b8708821b05ec06881650219384e24286f4981f166c86c444d8aee0bec2264bd1981e2f4418f831706223002607cc0f1c260cac1918c0c9c27384c1988bfc981f303c70a4813902637d2724c5990b421552347c68f1c9144962df92b2932f154c2dd82eb09be074428f42658b7209924c1c997224a260a890c1d91d7e49e2870c5bd20d6436e7609090a003194410842d381f60b4c1f54ee9a002449a4cdc2fd0b860efc20b49979dd2265c2f4899a9dd33ba486d846309b5436e86d8ee8a003400435950db88c6177483350778a8e07446e150678b120e7c9484e2b8d661b945914c0f981e38aa827c0e507bd411e8238b790aea2dfa823c56d0ae22dd281bcb7d170a15ac5c15033901a4aba28ec4e30aea1472813c2cf0a09405e7cc90d2a02713a48d645db845a094a04dc09b04e1157e12c859d0bb5068e1a881a30abd403611b904ea00703d409a4e9182323af4748924324ed3fee93a8f729fef0e141d74681806e0af434080829feb06c437086591fdf4c4c27d4bcf82fe130a3e4c7c9179d3fae7f691549fd3172c8aa4f8b870a3e2a7eac16d0309343e1168d0e9fa30b3c2864fc380be495a7d3cc0106d22ffa686cc491a193b96152830292970ae44a5436381ca442204bc48d06c60dfa04ac4390d7e1a44341864105da025c04a81849d930e4426583ef05da4c2c21c4eb386562efe6818ee5261d232679e8ec91e091bde15c904a8dd712cc26d45618ac2400c13f469985ea171c1df82d3067a490c9978eaf1d6600a22b2cfad0376142a2a7c0d10299110e021808a83e707cc221845d088a2c72221c1f3092e110c22e8aba888707cc221845d2369110e22181f3091612442b2854e8aab0a94183454f8846153c22e8b4116fa0d4425083bb0aaa3aaa2b2c44303e60f8c24584910a9e11741d18b41094230f415a904916e5153e22e8b5e888707cc22e8b8283e712442e58ecd0916125c24881f30bde48ea0f9c443092207cc2f7845b14e1150e0d785510ded0dce2a88a7a83e7125c24881f306e317bc55541f387c60f9421185ef09220dc41d28b5d03e62d2c270854f056a337c373869f06e601fc2b241f389220dc41d28b5d20922d4c2a181f30acb088c48d41f38b56124441187790aca26247548c3713c6069413b81f3177d15962d582790356175438887170cb207cc92a89e308b30a2c51343718b9612448aa8fa7169641245a982230b56150c271891b00fe0dc434d86990e261bac2ea856503f2289c75082791311110e464849110be125c448848b11560d4424888b707c6108c22c8443111622941d183bb0942393c61e86cd056a1aec45f90491d5623127d3c54f056a13848238cde986f30dc7e1825c9f4349242d24f27889e3c9a6cdcafb16bd1f263e481e70f6d2f3e3e487b703ca077c5e74d79804600440e2480985560d823c7c5ef101217520f9c64903a207ca0f7c1ef1bae366c0f08c2883df1e3c5f181ef1af13dc65e084cf184d31162328ea69877492412e480da57e3dca404cc450b52163c2c58b2918762cc4404897d0aa206bc13c90329013169c2d485ad15fa16bc4eb85ab166e30ec404880d1e3304642258e1703aa3dcc78c83c705fe107278ccd8d1d23012401f81309b1b00a407592a2987716a440685ab166e16bc4eb85ad15fa20242d384e91b1a25f408c844b1d220bfc28381bf18753a4611b841d23de3dca6c6c5a90b5a2bf422582790b562cdc27485a70a560bf4532855b1c1216a42d68afd0b562cdc17e8d8d14c9385e11b8eae9b1b10d4691c491159131162d48c45165133062498f78988b16a462285ab166e2cec691909120920134274880d0b5e275c2d68afd1012169c66081d504ce493c6654cc18b5220342d58b370b5e) (ReplayFast.packedGroup 6 0x41e43d78d3388c6420265ac45721012e7669987788f3b1e7465a85ef0ef234cc3ce8cb50bce2e743d9479d9fda1e7402d805908ca04ca3cec05b00b21e7423181328f3b2e743bc879d1a2532d665a921b08c2425265accb5243535361c282ec9a67118465ac05f00b20d2a61ec16f0309304e36f86e90cd61954330828293bf3e141458f9c8e8f0eec3a341f38bce07ca419c83316ca154c54048338a8e14f453c46c38d86307c8598e2c8f0703f412f82c508b63aa474d844501b21cd679c812a86eb367c0f28bea86df16842ce85a320ba14c2162c0fd1d523a7482a8ff101fa097c74d85a307d6013424b8e9d093208f4245815109220dd42ce902d1d52450c162802905960dbc39a85ef0ee61a7c2f68b251166277c09e82771a951dce0268e368e6b013411181c486df097c11e804d1f8605440d28735009a06940e2836f153e29044478aad027a154c1118ab70752354a1b7c2ad0ee629e44448a63027a1a7c1b784d709a634ca3b9c3a30ee622f4597813d1aa2353418e8d528ee70e8c156869f06de17c41118b3c8d3f088c6bd436f8a021b9c34f836f06a23b3239ac2ad1d5222d453789e116922c9c09e85530a021b7c3358ee686eb124474d85a301fa0dd424583eb088a125c24c92ab10663a742ce902d04be1cd40df9073012217bc5018a0b10f6286c50f88e90746128403f84bb19691cd674d85a301fa0dd424583eb088a125c95588330b3a40b474e85ef1452280c5058a1b143e0ad461e8a308d87433439a8c1286eb20cc74e8e9b0b3a40b41ba86c3044617c451946c38bde20ca1bac0fd04be01344198e9d1d523fc474d859d205a08f42d1914306ea1b0c01487830ee61e4c13b8b9c8d873a6c2ce902d1d3a0b2c2f78a2886eb03f412f82ad10663a747548ff11d36167481681a50b46450c2f788e90f260b1450184970932282c43d83a300fe0dd434d86c30f4e28c23c1c02922ea016c3c1845b026120ce74e8e9b0b3a40b488742d38bce289a162c2d3255e0b14419514384763a6a27ec4df0aa613f2864c5991f6938e622d8c349ad713b40c985068df30da437c4d199c1a37ec1c890c8872749ac60c8e391c4e35ac1c98d18a19337ec6b28e051a120e4c5fc4f3b807a01a266ec5e7233d31ce200812e98a7314c79d41fd922a4c620fdc1fb03f9056e639815b02b23372639c00702ae31ca7a3c8a7113e129c45b4c538a5216225bfc4931f0d15262a48b6b22be2dfa0fdc1fb02ba055c6294f3b9a56416463881d50182089c79ac28b251d25ce8e891b912e53c7e08c812e9e0f122424883ce9dc7328c0ae8d649d6b19549384d7b9af61544864855b14ed35ee6bd92eb151535ee2a690c89adf179c4324d6d89b645526b4c167026e3ad26b1c9191a6b179c48d42e19a6a125c84882e09a6b42441714d2b800a3ce268dd04f01ca47ba68bc49308cd17f62f38a5e812718f43e940879f9a136a002c19303b200fc68d8f29044600fc0438193000a17f40758d17012601646958d350bd2353e429884c9a6b214c42c4ca19ac632840ac8d489a5700a417b83429a3700148244d178252021a655c5c7083a423c2d18caa810f064c04381d89a1b46d458345a98b5a16a2679c07100da01cc64b4caba3ca4a22625c5e916dd021e0028193010e17f2624d1a507d531162f38c158bda2ae2419c3c125550f362d283cb879a0f2a394cf27078e450a1e5c3cb00511c5601a8f468bfb00fc0e384e9258914966248d0d18960db468b42f1806a05747c840058326076402c803f03263b04002801705e20b1c921903f1a560d0406ac0d5025d0bc602c803f067a001400b8ec105e214942e28193038e4a8c12b8f1e85e317140c990930a56071c277903282172c6c2f38b18813330547c040938bba311485f40879d52075a002c0051a56442a002c0051d82090c01f819301aa0762002c0590326474c6798ec104c2042c1a0833d061a00fc68d8d3525ce01dc75f850f000a38b471c838b05e10016049807500d601dc6798ec104c2042c1a0833d017617f40028207010d024e75f850f00ea01dc6798ec104c2042c1a0833d061a024c04c82f11c5a1c5410385fc85e30bc43448e6b10663cec6aa42f185e235ec1f98e3a8e2b024c043ccab1c4e353c1b481590e2a021a2fecebf00ee33cc760826102160d0419e919d1e0e089c89f80f50b0617f479a84d51a9e033496545fd80ea01dc65b8e3b1aaa0da40ac8728800b05b41c280050bfa03346aa4d3584da3b0268dc03f0326016404e8d3525cd33ce760810b06820cf4186803f032601640918d1b1a2a3b8c1c281d904da099c7af850f18a203548e98ccb1a3201dc6bd8cf30d12190c7df40d581aa03ac7e581c69a6b171475f410b9d820d046b7833d1ad2048c67b83f31ada0e1401f819300b20764130830d0a1e171417886891cd6043c0858d35018601dc973cccb207e095c0e352e39ae235a428c8d608a3f434c3fc850a89fb1b9434686f109fa0ce40f0851e8b831704816524186fa3e5269bc9870bb628925a3cb47161612945b84cf9a482309a67acd3719f205ac67a4d3782e205b469b52d587e238523a9c179050a1d4a968c9ab13b60bac4e251b99312129c4b64b4ba3722d2a967c4a30942297a756cead0ba93b8e68e84d51a3539667718e5891e310d421988f0a57f05bc0ba8cf6a3b3)) (q (ReplayFast.packedGroup 6 0x222c5028a651d0a290a739c0d506e642447609049009a13a400b85c3230a47bc73987ae9873156c1b9909109d23af47ab8c390866124c2f38a7098730dcc27490911d7a3d5c82482ad0b9603cc2498c38a513172c87a5287845a354a61cc5cb0bce17bc2e88ce10d4230e4513525d8bce49662f789e2a3f30a343e351ef802e0dbc17f883aa3cf0b242824f198a8a2b82780c4e920d60a6c8e14e9b879247ba5b3c5cb22b514ae11b8e9a81ab14ac06a85570f8315147d940d581aa2d9c2748507037e06dc2e291e70a0a1f04230924922ca03ac78c40d58a56155c2a28fb316ce424406a87c18aae14ac2ad87c081ab479c230801716ce4124163804d105213a42958f0105ce03546834f01a09201342748f01038147c6135812a9e03075478051e78a563fa28cac09f044d14268f88346800b00142844fad888e479a0d1c4e3034514ae5b391f90a56465494880ab1f59492e14787c6a493005c921c7ef2437340428251f9a3f2485e2f385ef0a8a2d4a8e9c2d108b6474a902c44f263947e6295919516cd459619e8d2b20d52b5656a842d1585035608880d4826348c40984895a2ca22528cac44d232947c6961837ea3df171c9464f578a0a3d5c28351e59e9e02a28e9d283002e14142cf84ed1891467e2d0919ea36b16848da51d1802e34046658504a33f16648cf51b9812e46441bf51b59bce141a8d2c0eb0f5d36ce0db8db2a33f44841384e5989d639628cecd6b1d5d14ae29590718bce156c92c452b96ce4124848804d09d2171400b852b233a4a0c8e181d520e146768ce9049212201342e282df053e0a6c83582671f9546768249091009a13a42e280170592470c0ea802924623aa483a452b8b8a13a42959195851e43328b0c4e30e15457e81e88e7069945766958348a287009c00a81c49f5b43347c0839f0b112d9e7d685510bce2d9a5a5cb4b163d2d9e2a28b669bff15442ad8dfe9f5b3eb414790cd227315dc2c4452b8aee0c0429550cd802e1f1a859c8bf123e01fc5575095813e47c21b9c5e706e541e62f39078a10307cc1f550798bde2e1a838c3c11a2500160028346a0df3db413850558aa2247a81fc29b238140ce2cf84090a550dce2ad8372a05b15dc17d852ea01b15dc7b64fbd830202b27d9c5e716f53eb62a88f089f4f03440a84fa1873e02b27cfcfcd1f013d8e12192869e1317b47844f1d83aa49ea78cc11102613c062e2852d24f60bec2be4ee7851e02b26a9c3b701ca47bc1ed4d45846e3aa425f825898570f1c6a9466d8cda2a3c4d78c2b232a280c5478a79092222245268d450912298a6a2c2310b6a04f41dc8ee70cde1b8c2708a86985719b45478495232919b678e85e71d3a3a947f88f19140a19b42488f008cdb3c04527888b14f619b4211842914be124c16e8a4305723d8c37587c702f23512336c88b0b5e19b43888c2a8cdb19b47738f63827a12245324f1d8bce09dc4d84f19892a3c2e2f38f009dd3294425184a714a53ad62f58a6694db17ac5364ea59fae44e274ec5e713613a462f38a7a9d0b08c40fc8dee9bff15145394def86a20eec09e915d08e5327e6558e78993b0efc6a94c9b83f23e7a5cac1ab035a254a3dccc9f0f720da41b38c9a8f7337bc1b68c9c8e7b1cf43dc836706da2e5264fcc9f1bfe0dac6f84e5da2c219ba72dc82904e132ae0a6854f1af2078a006c00d19550f3600683cc879700341e54c49801a3122394c00d0e5139560068ea49ca700348d24d07801a341a728c00d1d2136ce00690328d33003434c4d8d801a3c62623c00d188d30ee0068c3a8acb00342b24d89801a36322e6c00d0b99354e0068d88986f003461b4d51801a3e82665c00d199534ce00691d29a27003492e4d01801a3eb265ac00d25a52fde0069296973b003495740ef801a03ba42ac00d201921260068f62907700349244829801a490a122c00d04891fce0068fb28fdf003481f47e1801a3c723edc00d1cb51f1e0068e848f87003472e44bf801a12fa3d7c00d1ca51e760068e54815b00340564029801a00a21e0c00d07810f0e00683c28f2702fc04747819f7a485a3bec2371dc91de60fc8f0a8eeb32fc75a86e88edb008c902415f827a01fc0af4769949a394453c441587ee133c529430b882a17141854751801a03fc925474d83aa47e239ecfa717211ce618a8db2899b0a5415e41eb8376493202fc36706da32ca02ec0e50a65016e0f581e51ae9006e5dc8bf7099e2fca006c00d2062006c00688550bd62e7200dc00d0bde2e72006c05b0036003483787791a2613342f587af1fda1764689877900be01742de877510761fcc0e882eb1b7900367f6800c80b7006c6804059856e137c774401b9a6621243ce9081084632d4699873d0fb6016402d812b01c6112c3f783b707b61acc32886e50f5e006c111874d0ea21df4139876901ea124c39c87c325262c8c03f88290422069483847519a66088c3a69081084632d43ed805900b604ac071844b0fde0edc1ed86b70cc20a2c3c987510ed206ac2ed47519a66088c3a69081084632d43ed805900b604ac071844b0fde0edc1ed86b30ca203d47b984930e7206943d987c28e7b016402d879d0256038c840844b1a6632d42f3884904461fcc3f087510e9609e413b86b30eda1e0432880f51ee6124c39e81a50f8e1ece03f82108f5f1ebc2f387b28f5f) (ReplayFast.packedGroup 6 0x49048f18e69251d218615b88610f4e08a40d2825890e74094231855f1e7222ea1d4c3a922a9218627091368753177c399902910f20ea4459856b8bd222da1d4c57910f20ea475082391cd204a4092909d1dd642fc430856b17f636bc0f48e108753108c78c88730ad6383c70383a911021294445456b8ad63b5a439c8a110e612944664879a05221e252dcb0516ba129c620489795f2310c62048798af221e487285d91c22167412c825b02522fec76081e91b5d21e644b8ea1047239a40948125213a3bac2f8886190f248442bc8a5b1cc621845b04a5ba1a2296c7008b470a7632862f58b7a94b73b741904897912e3c642bc8d6b1dbe0c242ec859d04b2096c09481251db6346465083212196359a44bcf190bb2167412c825b025204946b58edf1db60c2468c8ca106422a342528a5a910f37b41878bee90f317ac546487390e6221c45088c110f2225c118905ea48f01d403d837ea42f37f46d785151c212d16750825f1ad63b6c20242c5968a11741624b459fda40a42ef85d908c6167412d8129024a2d545358b45242307ac11380a1212a0c245b0c3211a3129ae54485eb14d52d162ef846320523fb4581cb030a9614fc5b04b038be22c0c5678b4d00b22d12905c2b723fa449a5aacb550bd62e02817ce0517e60cb46f84a7d94fa2a227c5d195052132be1b3836d195d03b607680fb1a0130ee61d902f037641cc12c80f91f1547be0728254a3cf119c6d451df8b220f7261dc1bb04ba30ec2d091de987706ec817825d1876168488f4b879efe2e1a8d6c4e30aea482a898c90708522432507cadd08522c3a4fec9fd085e283a86dc1bb205e41cc12c82c705aa20ea866cf81208712247e65033834a40d2804c2891f670a342a74f8b859220ea3f9c8f10f5e1fca07fc1bb05a203fa51ec1af21e11d9e126858f0ba91bd6274876681531bd405440ffa08603fc28585a1147939662748e589bff170c81948339bfe20ca7aec5ad2359225605d88949b1b02dc7c547f391e21fca6c4ccdd231d1d36278874c91e313ac8f340d984d20362476c5c31b19071e6c481c68a8709e42a141618aea05823fdc16f0ff522561c28f5c912708dc93045659126491a07fd02f0ac903be07780fe912723b44788437120110b644a8433085a224a633c04b05c91f062e585e722b610a458d45398bce14e452f8429149d14e6217843515850dce2f68372895f13a41af8005073214ba223c447095d13460eb8c94897f03d43a4825f06de151417e803f008a4a021b9d13109a2179c1b98c67092a12fc29c437381aa0dcc6338b0b0f8113467d9849509a13ece7d98c670b96125425f92ec9f670dcc63380d508c222ec0f58eb69e330604148483d842e20f24cdc441133512fe06a837318ce134425f91309617436c64a44bf88c212fc7d688ba897f005c032854504b609646958b0b00ce0bdc25f8226961714bc6948f80917704cc70c8f028a8b005c1b782f7107513462688c672235134689884910bda13448988c671e32151413c8fb301ca4aec32f86b518ce179c2e78e9909122cfa268c5ed0b9e22ec633827909a2172c2f3915b119a08ac6fb8ad9855a412245dc0d518ce2ff23b2c3510ec913462f685cf18ce47bc13c913106e615441158ad91176039495d90090cbe0ab435a92110e962c2a257c3c5095e13422a2c54511813ece06a90cc8a733ecc29c8b70a3df03542a889e6a263172c6339154a19b15144f64e19826a033c0994d2588823ee265ec2d10a192d2e74c874b15f92bd657a8b4a957f10cc2168abe95ab2b542198e1898cf088c0a24c55997a31546338d24a0f306dc9244af795ee128c898500f8b4208ec11e87ef0a09379e1dc900e828b0dcc0a28de720cf419c7c042478292091a64fce690472327a6f3c145242d35ae3a98179170f194c12d414586c612540a28373254a41e25a7c17d030210820a2c363092a051207fc25904be03fc41d4751830205f420c414581aa0dcc83c9091002e0d8c09b8ec3089a433482482c7170e3f9c0a28de71f32123c16a81c11ad632541e784e90bde2d3c2d24145836e1ebc3a88144970f0dcc89f907886c70d8c5c383732122412416a82c7036e005c5ce4b8786e6179c2f78b8701aa005c8f78ec1205a1f1c928c1811f0147be1b9836301aa423600b825920ab097c1b782f71eaf03e441d43c3a11a0f0a74ec59109fd35be2f3893e8ba3179c43b436386e63d5c952913f2092424415682d5034a07040c98c9501aa0d8c2e882771ade179c46e4d6f9ade179c4834d6f9ade08ac74e45d18bce23921b1c5d104ee179c2e7836310de257c4b4897100fe39fc80086b286c745a432e865f0ca21ad41b1889b1cfe22921b1c3630f662a522e8c0d50bce17442e789c110ee0d8c49f4c958b8632527abcf570bce4152838c07f18f53d5e0e18f570bce15444c785510b9e179c1b981ab19ba1184859915f19053d5e2f385ef09262e1a74ec5cf1bed3a2e0898e589bef0394804437386e641c26fac23103f23a2a1b9c3730922156c7854d2d86a232ba5fec5e713f104e609c8d2d17fa0c946064321a4a22fcc1908df497eb37dc1908bf4992f07e403f8c969ce70acc1b1437386e6156c7eb43738ab6088c984801706e630e62c4857723f10dce06a83731872156c2e580f31ce63a7478584930912179c52f88f91512))) (q (q (ReplayFast.packedGroup 6 0x2fb2042c08517de3ce40424309a4522c545748427150d0b1639c8bd683ff07fc6124085810a0b1475388ba810b021442742c58aba108c04281a506120ab45d0854906b206dc16288850f5a296452588f5173a39fc47886b3147e0e4e32887b2858b0214162884e86b3361c17142c58a920c245d080850496172c16284630e6640a42ec8ec1243a167412d80eb024a2f9c7c58e771db6089c1468e7916aa33cc0579095029a11a424682df052615649798e33072649ac95f83590d2a1a5c333861d04f6073c5f98be08a930c2404281bb05ba345c54281bb010a118c814866486130c240429218861302142a4884f010a118c814822714d6028418481388a93069404281bb0cd22a1c58a8ae916d61524905466983760214231902914d619965818b548af73aa411b92c1024a09c22afc5ed0bce24a21bacf3917dd02160428bef1e720216042855c841b097c07c8259047639a47b98bd283ff38241358668810b07fc04281bb041a136c8218226841b3fa410641ff810a06ec10685cb08ce089c5cb8e7704ae03ac0ff809f225e3e2a0ffc085037608345cb80eb044e02740df87af014239dc0db8373182e15e40ec830906ea04e40ff83a918510dd614e831386ea43420ffc57902720ea45e48e10810b08340ff8133026a386412b8049010a22ec1378f51062607140138f071cc90c4e45d81a50366124c3be84890a720c4c2bd408583fe04d4024820d06e6172c87c8e09184a02147948668810b04d4103820d06e6172c87c8c2500923b6c65b808505c60b7414d83650dde2002042d0f9196e302470f86030c1a021472041ff841a172c76d8b9704ae01240758bff0b96119c2118373040e06cc24982dd091207fc5fc8df31946381453f836d100107fe0ff81a50abe3afc16e85790af604e473183748af70dcc2f38be88abf0b742af8fd71d8204e47318bcb0a4e0dd22afc2dd0b9617143be8b5c841b083412f80f91cae08342aecf7308ef096411d81d70f9108362af820d0aba07ac0db81bf1842131c79c8b971cee089c12b80eb013a027c05080af1a0230ec75f857b0cca049486b84db1e9211dc7e64665972e2e6c33288690b922f6a332c24b04c20a2c5a3827b170e19943338cf50c4e19040c481f1168930ee106855d03d6089c04e8f39172e03ac0df8d011cee06dc60b8ec11f0647cc1ba4c218abe455260bc1eb0b8a1df41138f83212515762af8d7b041a3ce42ae8ebf173615e46eb81e518512ffe0e28227004e0284171830316bb04e47524b4784960984145827b173615e46b5866719ea35c461486410d8519a60f28dd08abb157c6bd820d0cd23b045ff88bb172e07fc12b804901d62d1c24982dd0ab92d1e0e28227004e06640508f8323ad157621181a50366124c2448b47182e04e473185270aba2d725a3cbcb0a6204e43d885cc8cd335ec12582611d52203411b85c504f603ac7a886690516181c6048c2102662d1c78d874d0efa14ba610c237101a17147a88ea901d60694211812504e207543be8493091204e460bca4d14f2298c8ff8a40981343e42338e1f184a4a7c7204bff88ce22ea5f7c25f17c700f472b4bd38a1a0b247f88b9c97970a947338ee48efb08dc3be82a51ccd2d865208e8514c50dd61ba8bd28abf08342af85d90b3a096412d80490e6640a485f857901d62f2c5f18b6117ce07fc5e94be797fe34ca5e9cb5d03ce2f4a5b0c1391cc60c240508fb116ba2d841928be697c715e41d48c2903ce2f8a5e5c0490af22f2c5f78e770aba48745f94bff853a06dc1714bf383e207946e1831b1b992fbe0dd82130aba0b8c14e83748abb04e4731837583e207941ba8dd70aba37125e5c579075207c45e4c1e51bad157e79c855e978f2f245e5830f178d2f5e5eb8bdc94a33ba452892cf14e12fa65278a7b148647fc5324bdb879a153a5ebcbd7061e2f625cbc25b01b204aa5c9c1e50e731ce4193831b1b611ce639c8dbc97232e445cb830f17250ea686583a897a72f4c5ed46c3816e062209cc1390d852f9e5f38c090aba2ffa5d7c327062a34425d0c04b009a097a2afc55f0252097a5b0cc21182e15745f44b5d98322fac2ae8c28968b2e845db8f4d175d166e7f28bf88787167c2cd83c2960b17a455d4a7fa05e29fc199832517dd29fe5fc83271be5296e5868b2f094e2dca443cb19167a129c5c243218642296a409c813110e3d145f94a5b97f2381418d8dfa912f225c52d48a18bd227ea43cc5e9136121860d68774875329fc546420d875221cc4508ea5168e21cc4308b05041a4c1c2138b1d114615b45a280f909264cac54c8ca510f201fc485420d90e621845828b471c16124c2b69307119e2c745a280e310f20832582d15b160a109c956486190e6232c58c8aed170a2d141db84270b66038c07583db0d661ab437286510cd621825a3cd2909b522861d488731d4a0ea4450842310e62c14963842310e62d140718493260e21e4956820d876e0f6c3598651041a39a40d285e915761ecc495420d87b61acc32885e9157624ac841807f04192c168ad8b0520424c02582c3b725592be60fc89049143108c4398a8b11962c645768b45076e038c07583db0d661ab437286510cd62e142d9886190c22dbc43c8927114227dc6188a33047239a445bce79051a3eda450cf73051606949388a3290f341cc0dd8c3b0442) (ReplayFast.packedGroup 6 0x514751814500361e0c07a90030256126c203841481df051475188b1028a07fc0778015004a1fcc07a9239025620f40a9426d8bd617bc55d41ff828a1d24180801b047207fc7f6866c83ff095c3b9859d047207fc2ec826c860348e40a2c301028a006c22592b886030c044588225028a006c22581330dd63db2180c01b028a112423b8301037606e42498213092212241ac8ea10cda112c3c2435984ae051400d844b0266045c89e88688603051400d8301089604d2180c4771162051400d82570092089c04f83010f3a112c075813309b6104c34a4301a18a35e42258a3f10d1071e0fc887a828b006c7f683011ee60d640dd81b3028a006c2e38237101a1e0c7a8924724ea08dc55281c686b3006c1808f7324ea0c0400d880d1ee605148aa848d051e0c8462380a5002e105c2c484c11c2e14a47199015100e2164251881c86433ca470b43018642051445883011daa0e8412f825b1db60d621d0c30122aa088c0a28321237e3b5453c837e86b32a141bf4301a2aa22c4190801b06021f1c0be854922aa088c458832100360c043e3817d0b8605148df83590092095c21081c511ea04ca1acc01b05fe0c044588259150a025a0ffc3a103fd0c86458915500360c84750825b0b46167476f8b4f0f8d0c863c19155028a22c4075848d0446089419080491db61fcc1ac442184ae1e74075869486b30d642c4813906fe19b41cc88488643006c734825f04b2168c2ce8321169e3b7c260436386c6101220bc7ab0f61051600d8fed02890c8619084208743006c203812a86c72e240f28c54828b05148aa4321824a105a18cd2830f5d051600d8fed0036088c0a28f731d52203411b85c706323de419085c71ee64ae47fd8c470af50c8600f81c52092224a18cc5c7046e0efc0788e650d2a071405286f5252105161b18145073a16220a2c01b06c602ac1488ea1065a08e425b822306c602ac1488ea1065a12040ce8793074215dc73b8319024a1bbc1908735028a2a9a39ad1d90ab90c865378a69207226aa18cccf306321ce43a18145148222244d788f7150201fc0e88b8c863333cc18c832089030d8c05582911d420cb411c873510d212042a74735844639da1b1c8b1044a02b40be83630a931cd412f436386c6089445880ad0f06006c0c0817922ce15221b1c225116202b43c1801b030205e41b18549a662127220ac4150cd90d8e00d8223116208940569265169e167412c80490b8607740be879307da21240c081791fbe45f40758be70b021a5c16288130e8a07941318bbb06c615245c880b30f5a262a25bc0ab096e153c84e4a8597423f0a345c3690d1529f62af8eb894f30a6c737830514d716248e74a4b818e3b2a51fc4db096a3eda494c4b509661f1a3bec77d171123d60cc83fe910b11ac60c47858dde3c5c0ffc78503fe0cd4194832f180121ce73c879f851a32aa18ac86717120c5462d80070f3e05646614801a45a30ac01447ad87220e1c606479f99ae0c5466c478583fe1e141958323183d1e1660383311c39006e00d87851e72097a00dc0f500350cb67b98e6905210c964fd85eb13c107fe0ff832d064a0c9c612432d98360cb472047858f0a006a3cdce9114f11e1607a8b9680371e0c00d477d83f6078462a459b8b36382218dc31b17a91d165d38baf17562ea2393cb93178d0ea61d48a7c810b021452145118a22144c28a8dfc8a23368c2888dae8ccb38146f9836d194515767068c2703ca374a18dcda30636369a26cc1df17bd105616e813886c7301460e8c1084db04e433641ff9c3e386c1998c02834717642ce8258810b179c520401b86ea15745cb825701d6012404282230036177c09988bb0516068c0ff90f90b1216041cf84da83ff09bc2ef81ff106606dc8e841a384de09ac112826d0926068c2bb877d1eda1bbc244866884db09bc13581a30aee1df47b686ef0e89068e297874d1795006e0428edb044639dc12b80eb024a006c439826d06c61c9c2b48fe10cca39e48be8415236202144398223092613642448739028a280c5408a8714ba222452081a314c510560428edb044639dc00d887301d60494393866522fa0d8c7f0826d00921052393c58901090d8e04280eb0446006c1368873024a3b6c73b82570b1215dc3328e7922fa1df4393849309b212243348f930f8e0a3c39c8363135e280c5438a5d11122d8447b47398e7249ac71183831c851df68e0852705491c9e0428edb044639dc00d887301d60494024826d0cca45f420ac32102722f9c26c8319882a2fcc18c44159c6649ac39c426d84ae01247608ebf1e5209b46609048803704940428edb044a088c73b846720523afc39387450b123f843ed858107324bcc1c08cf30e721d0c20a81e717722e945f28b8f003605b410d861c882b2edc5ec8ba317ba10545ef474383d207c46d18d5d19fe36ac3a18da68e73346439c81e51b9a370c6e98d611a0a1d0e1fb8d8c8e4f02148148ebf1db608941118e7701d60124393807702f202b41c087431fc216223a1c32102722f9c2c48cf30fb62fcc39c831983ce2f6418c8bdc8e732f845f58bc117322eb467c821b0166098c4c54727810a40a4399822304ae39e476f92908d2f3c2c8cb4695809239942d28e5509d60712334c7ad0f361e143a18727198e1e7a332c13308ce05e47db461d81663b122a4c21b043e)) (q (ReplayFast.packedGroup 6 0x14e408c82d1133e142a4eec043170d14e62228538904b0efc2228c488867424441284950b9645544128433092a141c11182250a1a49e424781d90e8216647f3828f1ec635a409187c8904b42440278cbd0866013c106911d104a0a2c1478fe90a0e143493c81d90e82167c2cc84eb05aa3d8c7c2849d1cce130c25b499f8b3e48fa44dc5e715a920962488433009e20944cf820d223a1f062f687c09117433411348258922013c1068373133e052c10045398bfe462408c925f1cb20b2c285404f809e2094219853913ba0a3c3b24825892214e602784230866172c29c90f9023239642834539809e10cc04285388ecb122c412404f8b96013c0798315892a4552027d091009d08062f385cb1725052e2e582792229021608c8ab908962f8c099404f809e12442e59155009e1434112872d07c60fa409a404f8866013c93482190516451a027cb81009e08043c984330b9649e428581d90b42166440c92610aaa3e1423386a118c6048c5e88f0a809f08041068b810f2610cc93c850b03b216842cc84eb062a0a3c7b18271060e052c2448361010a0494093804e810b172c26d849f0bce222c631812317a202145278a6515121d944ab488b91162244654889a84032e8c5c08201041a1e4c1b985cb222a157c13c82089747478c112872d03b21f225c9c5ed222a456c2c688cc97030a2c2194b7b89224552412c3bf088a171c08c91fa8e83467c2834669a4f2209493043158232112c72c404f809e00a433485e7062a1d0255cc44b1e3d27762f3885d8bde3c2c2178b088e1f09e467045978b96163e11191548867163c2198fe889bb3a342f385ed15722bbc5c08de7167d10ce111858f0866083424791af09ba0dcc8db85ef1a6a179c0d5923b1b25163e24a843289bb08342198495230110ce26e8433041a2e4a26ec27708672e8c21984dd0bce270226ec597044610cc5d184dd212249e40ed85e70f262a5444d890717722b9226ec20d1746439c219c5970446163c219843508462dec5d184dd0b2e0dcc2f389b1133e457c38792568b1f165c111858e8b1b03942c6458f96f6137484883730b1e0ab4286458d8b1a44ec2ea458f90ba1c442ea858f0b5637dc438485d8cb21abc82783d913ba21725bdc20d1ade137626e820d2302083426e8b7b23652ef621a932896f70dcc106859709ba49e45bd899f2122076c11185af0baa1c4435787930bce257c46e8957132a1b7403f81d112e2112c6464b7b841a10d44cf932889bb13742d7859706e62dec2ea87110cb24aec3504b7b88660dcc112850d1f2a088c350870f8bce246c555807f0356321a26ec59721222e8c1b984dd0bce16bc2ea87110cb24aec3878663118a074486c44dd89ba267c2f39252933f424483344dd8852108c11585af2576195c2f390910a0e162426e85fb07724a441ce839f0912450457e45978bda2ff45d18b67041a17b44cf85ed0bce2e042f68fe92202179c2d792bb0cc208ac5de848916f62cfc27183b90b2d2ef68e482ad121e122490a4bbb8bda09e413b893a921f039448792ba977307440d5807f18ed2ebe2f38d0a974732f45d18bab84462e825d4c5ef263d2e9e800865c8e3316bc38c9168974b09e413b91da974712445d18279041a09dc9924ba3892217bc2f3891b09223c2c24885e70bde2aac5d28ba306e612442f385ef0b9649740d591690cba192434e885f21222e9c0fa81d116a52e9e195833107c12e962488bbd212212441b98ba30bde2e942ea87110cb245a492e4ba58b5616bc4ed4ba3892208348c04ba189223fa25cbc277172709e46b74b91835631fa5c7c0e510ed2e1e102932c841b07ac91c820c96c33eb48aa420d9ee639a445885cb041a2d762f38b5d04ee2d825aecb5d0bce17bc5c38b5515552e1e2f38b870bde097c5aa92f910be246c0d69070970f2d546c44b6196aa49625aec259201e006a5aac01b169f3c647c047818bda2bbc3c08c44968f2c345978b6b1b762ab20cfc19f03b113ce00f802109e52d162a688ca962f11147dc4b039606150455b807f124d2c0e558807f12412bee5568b2f06a22daa3cfc2390f3e0a22153ce65054d28565128a15084a286a57ccb510a822d6a11ec74901ea097c11e8567107b011441e47d58b72074429e87d51a4d205e40b8f6e95ef28cc2a68a2895bf2414485842512312a9e1db842522ad2a960ed90bf25ed262e4df898b13912a4e8b18ace950b03ac53c4a81962a2d5c2128ae894f306dc921498b884a278247ac2eb20ed224e45a8899084a228a40ec1d103f2367a409d23d151d1f368d483dc8ed319ac6fa457b8af61da23d8c07f20890d661ac8ab68e6b1cd45b547ab920a2a4c03f88988f3b316c66880068f0b0a848584745962e10a457547439f66468239cd24522591cd651481f912391bae91b8a368d2b2ba457c8a1486030c0489a8ade86032bbc8948aea854b0c04152457b8af62b6c15982b7155915ee15a82b7152515263a781f90f2912de24391911fc5120677e8b3088ef405480244218f9a1f7c40e84250fe10d2617a8348882f18dc20ac5e706e10e862f58b5086eb0bdc150915d0a610d6615c8aec86032bdc59b84a116250a9657b8b5283ff2bec6cd91ab09422c720a2cb5b0bd62e1200dc375003503be152841c8037006c875814480370514077801b037648e200dc01b1fda) (q (ReplayFast.packedGroup 6 0x11547534abf897607fc7234aab8dc2480a549c2b7120d293e911886e8d1f0ad43478cde91ff06c447f4907886216c417584a51d0d1dc655d82b915e10e861d08b7c8e97204c5be45d38bce1dc226ec4dd01aa13d45498ea91ee61e0c07181a525820a2c70b874b092612242e985e71556293c4834aab96961acc372850105722c8a527ca170eea2baa3a5ca931ee63aa43c1874b0ba603540d280e30b9617bc8fb90f51d321acc3728a4e8e972a4c26e84f51ee64b0470b8ea901aa12340d280e30f06179c2e585ef21ea2c24555874b057247f2549ca9309ea13744b481c309260cb2549c49512d11ca608c8f270e52075460744dd9ffe165c24980d515263dcc5d58597034a088c00d8461051e088424480ad1f020e6c24f8343055a140426e86de86eb17141ba4a938446052a513c11905fa3c9c8a583c521aa37fa4fac5ff23120e6c0e9495f9a564ae24adcf630051003622581191e4e0bf460781d5001a019409948e58156160244ec49b047921ce2d7837110e608f243bcabf152521ce24d85ae86e30dcc5cb83709007200c72a43718b5e126c1b84803804e45321b8c5af0932200c2f3837112bd200e24a85af86e616ba3c0c49322a916be2d785cb0f02163a3b4c2591eae097a2d7c5cb10e6179c20a84f50f02200c2f786a124ba246c24685af19a647dc51387690dbd21ce401878110e64bec92e48738f024602401d1b70f03124c20a45af891a08e42a8c87304b1105627a85510b5e10522a8c5510b5e179c13b92588aa316bc2e5855122a91b9e252889c8aa3088c2a885e70f060cb48a1888d0b5e256c40185cb10be27d487a45af8b5e311411188e48b5f0dcc43b82770b5e1e0c2a845af8bce17b443b85af0aa2006c2e5832d034a23940d981b90446214c466915b0f02118415c842909122e7476d850116362cfc01282f50dce0ee43a886b510de053463549f580fe408a472c32d0aa22d5473b84890f3d21de43b8bae90e708e44394877865a179c11181a513ea32fc374865510ee1ecc47245518aa20cb462289b78446070a47fcc13197d154647f832d0aa2070a47fcb970bce26dc47f85cb24ba4bec76648ff892223fa4eecf15256923fe19681a516e223fc4e049b7865a26dc0e1498993ba4a3a423c4a7108d21be15c83dc865b0cb411185cb10de4552196c32d10de2d747b9896984f246024afc5ef131121be1968b811ee6052c196849104f22e047b984330dfa2e047b980850446257c2308f8109123f342f3808f11ba4adc909886f1905257e2f3897111ba257c4b489571c5630ba042d11d01092f1e32a8210977b3e1c7ca834497030cb45c08bbb003639a45a74b8f84f22e3a5d3c1b100fe321a5c7c277126d2e061118b5d865a2e5c2e588b11cd22d723b8c2790ee11dce3b981c28973045c25c423d9d4608f23eac4df0fa928f61398a3c8a8b08dc2a24ab5804a3a6a54ac3ed1eb928368648eb08d331a648c444bfa1d612fa3b9c2570ee525665d991f88a9713a474540598a9601620b0c5b102c1224621a858c88b316b42ea432d8866116419685518bce15421b8c95906e10cb644885e7065a10cc5068cdd035e172c5d3822d206a3b32506c43319ba25662e585ef1d9a4bec7bb4891892a124450685e7065a06bc4488a9512b22dc4116903515d52a565c0889191222a5455a80e509c2150a5c0c1af16e22bac97d828b13812dc612582b90a021ba433090f117022e3c12a4a0d88b2179c21985ed04462dc21b8c371141a2e9e2f78a26941b172c0d78d0f057243d24acc24b10fa285c0d782b921310cb619685cb22aa088c22c432d865a28322a8c2230aa22562196c01b08c20cb40c084da941b11644dbc5cb10cb088c88a45a9a11a006a22cca0d136e16a406a85e7226621942f78ba70dd219847768458974f172c8998a4f997e3b32506c5a91ee6172c67088658b523dcc4db85e709220354527913310ca2c8c37486611dda0a2c5064b23997e2ad2432ca4f2266035443292890bde0ae4687845890cb125452780d510ca2a54448858d086a10a4521911d1535219606a913310ca2e0432e86e516452e067768255051621f2591cc4d19a60ae45754865920e219415c80e52131293e06a896911ba257c90982b90bde31344c486e70d6a30bc4b8849501aa25a44af85ef131212244be91ff223a2ef24dbc5e7086616a47b9891f131e06ac06a8d848b530dcc2d449598aae2dc22d4cb81086616a466e85e70bde26244f192fb16b125262d789e28e33407483645a9892212545c085e70b5210cc4ac871912920ae44db895f25f62ad24a4c9c112d223fe97d8aea8e3310cc4ac88ff2426140437486610e3226dc8b4895e8e3311847c0848922be363c6ca92dd190e0da46c945a98bce10cc4ac88ff242625243888719149e2c8c211844b0b52175238cc9b712be2a5452184350e31293e15c82b5149d2c8e21982dd11fe484c6c58d5b24a61e4c63e886f02ba426a4a4c6e11fea252428048ff90ca239447f88dd120e039415c85430b22243a4acc98f13d6247c859894b83562e9c8b44949929625244ac494b9646252a5dcc2b90a0121be437807f12bd2e8e67192f918f512e625c90de972710d48ad4b87a266255a5c0c8b10b96097c12c80f504722d724fec9fd085248ca55cc5991ec63402544c8e702cd047608e809a8a73) (ReplayFast.packedGroup 6 0x2dac39a867089bb409404d447d960a2ada237ca8b124e2c644ce88cb16f23bbc55b8aed05d601fc159800719f6329a1e5cb9b170a2a3c4d08b1d16fa2bc451b8b830e96433c29f83b7045a138c28d41118bce075204dc09b041617bc04dcb810222171c04d8119089e3944333844d133e141a184ced90bc904465c0809b0e66199c11280ed079611342c4856906122b4c5548b5116ae261c48c8b0716be138c4238b27091e22d404780e500fe001c80b850d0e8204443fc4309889a16242b483cb01da0c2424781ff234e17ac31b8ecd190245845be430981da0c22226c225089a3b9a1e5d13f059e3f44813859f0b3202345b485088613338423e85eb10be43d40d58b1d084a354c116828b146d03b67da80ed1c710b260d592868137026c16485ef06110cde13c8956861309e44a842c981361ccc8cb420b84f243ba04dc09b0e661c3a0eac279131d026e399800d01362d2426e8b5b1232261c1868b5f01e622d40ea830916a2082c24581ab15a60b2414580e5144a34dc32e865f0de61ad41ed8b570b2215d480843098e6600345a49049212201343d0886284171ccc59385c7001a2d2407988b51232261c14581ab05b22b4c16480e51d32401c69b41d581361ccc26e8b5b001a2d2418680f3116a24644c38b0703aa06ac2458ad321f2354c116828b1449075604d8733160e2c9c1dd81ff09ba2d6c0068b49061a03cc45a89870516289409e846f0da619d4778409b8e66026c67041478b8a41248488f01009a4ac204dc667028e07541e2809b21221e847e5409b8e662e04186866701e6051c0ea848b078a171c08c828b013608a418481ab0bd6233c8418af101ca094c32e865104150c26399847c83ab199c0a3830d0612171482484e9212201347808ebd1a2607541e543098e660c240a3848d061a17ac58e8abb16fa2bc41d182b30a8e204c19b43098916051a16cc539088a39420a3c733028e3382164c4231ca204648488e59156a147c09741478e6623b40a3830d0bd647a20a3c30d1702199c4768309059241240a3909085930c242e3873301e604643348ebd1ca2405c75f82c90255051e16c814710c746740e043098e6603cc14590f908ce12ec0ff894510c6365c18490171fba2bac6f481f90bd621f24a2c1ed157d23b64fa8b810e660c3433380f30516125c42f8c810bd63b3431b8b1d146e420c1168dee90c724144858863250e23a2333c733001a362226ec73309b3160c8aa433983ca0ce2229ce49243a1412164c03f024e396a162c1fb03be315213dc1df0589016e5a5805b09b1051e16482d91051003600684f5028e007c00784dd0e663dcc22981c4828f003427a814704f613be7b988ed24e909ee006814704f6199c1bacd4509de3dcc11b801b08c20dd2333c27b028e003427a8f73101a450c6bc85cd1e0e344a13dc00d21d6051c26387330496137427a82611ee6006c13d828b1db635ac33384890c823e7c7c087db128a088c9768b9b1ae232e47df8d56928b006c47fc75b11150b0e161837e828f003413f84f5001a3dcc00d8b810e52203439984dd028e088c14781c503322f4c93d82fb0f8d1ca611192c089f30714794874d1f8a089480641479702088c00690eb09ba1ccc7b98ea91db61e0c07181a510be11f487a8147091a18dc03f82b90a022f1c3744147a1ea07fc8d38c81028e18dc27c8ecc828f3b34669904b0dbe0ab4746814706fd09fe00d880d0e523fea006c73309ba13d40068077001e007403a876b197606bc13f84950e7607ec24881028bcb4be409a400d84fe17943ad8733001a44522f2c5e509ba1ccc00689a10446445a2f2c00d09ba1ccc46d81ad12aa154c14589450eea260a006c27f05161ccc26e800d04461244591915b035e0a0c24a92b2850703942ed86570cd63bc409e84892221003613f873309ba12542f2800d0eb61c84141475b9f0216243a3c2250fb50a0e0d7828b09ea124418484e1092615ec27f86e90aa60a0a006c73309ea4bb46bd800d111517962f28721892202122f2c75b0bca16242bb924a86130c2451888c7162a4a1c57445e5835e13d40e1828b0922289c7c08489093e469c47f8b110e8e138465f86df0e421fa437585e48e8f28c44638b15167208b43a34a2789261dc62bd82dd1b1d1d6e0d7828b16463ae4959849122b603942ed865d0dca313424983590bd21dc213fc73304fe3382325c3511b2109fe14584dd0e662f2c325827f09ba1ccc8aa8223093206bc23e90f51d9a13843ad8a37210619c23adc5eb144a2c1c11692710b660edc7ba427f851613743998bcb04fe192e32585eb0eb50a0e33a86610caa222447b8a870506280a3adc53d0aa62d445138a6e8c972f342a98a27151d09fe399858f09ba1ccc0d7885f08fa3b343ad8a25045a07e4938864b0cd609fa3adc47d035e17ac51b8b1d2106082c327864b0cb63a342ed875b01ca2d0424590f497a72f342f5853d16a12f3629e8b7c97971ccc6708b810e661374111828b035e11f45e68bcb14492f3623e85eb146e2f2e3ba8ecc9793231c0728ae8975f2b8c07288c2975712ec6cc4b818e6645525b8c90501ca218a469c1af035a234a5aec465003513f689384fd0d6523560d781ad11a92d2e02d8bcc964728dc2f48a3295d712ec5754b1b84864a2a575c1ff19dd23fe4958b83119e268447f8a3688ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ebc431864f03560842431c3b90456196c3588a9104a62b9c93e485585022d5411c884d9d42096473c828d01a23eda41cc49507410a061458a2d050243ac4c9800d108e088c490856916e90a061458a2d118620e44c9822d109a195c3358281027a2cd45be85eb09122d42426c84d12420a2c5168839132608b400691c4909b088c423483996fa17ac5a88b7d003620e42f4875b16f1211e5bc85e916f9062e05b818a902f44fc97e4813861a006a3f8cf8100351f3e302918a8f5321d407289be8edb0fbc3b6479d805a00d45cf479584f224c23c9c27304ee25ba3b6c31120d21a24362843c8b3f121493f40e18b3e1684070476580e23d923b0c585075d1d2e4fb837113cd1d0631f86330c8218ac0668e1502820fb439ac46909751c9e0918a888e430da4651470f96e2236a36dc1af0db51b9e36d92f1035e236a36dd2f1123914fe00682790a7d199e00d8667230e17f2334c00d04e626aa333c5fd04e6003443c45fd9d4a17962ef8a8d08c629b22e9c4e90b7a3b048e14575837608322b0c561003625322b0c57511de06ac2b088810cce297c1258a570bfa297439989a703ba07442e986690db6124c2f246db91de220451c879300fe001c80b8c768cd323bc440848b092e124451c879314a212ec03f8c8e8ba703948bb8a448aeb088c84b4561a12e088c2e98a55212e03cc39989a70456297c3338a5711de29648d184e30aea27fc0fc85608ba706bc2e9866913fe199c52b84df1dda19c632e86e50a7a13ea334c66714be295c26f8a59035e14f427d86df0db646b414589a68ccf297c2f385eb14ba463452945e58bd6294a2e9c00d04e6269a2b4c1ab02751556006853e8a93255c7768a048a7f26bc13989548a7306f40da8028885b10b4449451fa28a466227cc3670fda0a5c7d744dd81760622240c90303562592237c04d008e4a3a171c2e315ea2c3a210d0650b11104e1db8762881f17a44fb440b8816104c7324409881e102473243eb87060d9c38443cf861e3fda1e5c6270d060fdc1c887cf215d0dd60198063253e02dc6af43138eda3992171caf509010b2653b85e914f50a7e2ac85470aa62d8a13dc28d029a46820eac3c107d5044624992f881d7125c2194099a5ca4aca042d21d14fd0036006823704b2006c0758461010a257c70b408581d6003400d8085014a028c04c40eb8e6611dc042405b8a92210a006c085001a016c08880eb092a124439985d3014a15f400e800f020601d403b876b1086213439d88590fbe15b46974111801e007c1118c6481d71ccc40b808480b70034042800f003e016c08c851b02223fac11181c10a0d016e042800d051601d40078079003e075411187330382016c24a849308661f143ca876b10861cec3a7807f03f206ac63c405b801a021405280a3013a414c007801f0446070402d87330516160413d8ff30a0e126c2cc899f0866048c075427b8842174c3ca876b0fe21cec3ef82c90e9d016e3998085014a028c04e800f092e122c65e8433098a01a40ff805a83ab02145c09025092a12440a581d4801b021405280a3013a0084007800d0ec232ec13c882d1d4e3fb42e0846505c61ea403483032052414c13d428390a6075600e800f020602942c0807500ee1dac42c87df208e34bc39d414f81461d92075c01700f601e41898842810b03ac13f8084823b3aa402481b7023a2152075c14f010a08dc7b9880d00363aa407581d5044629e427c41d5810a20340a78ea901d6173400d8f730b8a07540db87ef0f5e0bdc002906a83ab02140a79029001a362400d83751115053e04290eb053e07540428283029e06fc542429f80360212141cf73010907567548084829f02140068f73101a006c39987830cce124c2308ebf26560a3c1458d6b09123f7c7cf8f81015a0e6c3ed8397029e088c0ea85e721662db45988aaf141e34b20eac8bd14522cbc57d8735027a350a0a7cf0916ca2bec63641118b32267a042c4dd204a0214248822307960a2c1108111029e1184249849509b60e6c5de82e7251e06940a5911525662c8c141915a829f137424a808502221374248851b029e171427484932122141479c8f0119f647c20a7c221092244841e781d5157201a4249829f19f6053a088c4dd010a088c812800d0221075617381d908dd04460ea8111189511be28284eb08dd056e0ad8d3102b6318466445098f3a318c188886689bb02141118b80823b167c275811c88df14142868599037a256a226c4a30dcd0f3e17381bd0a1a011c79a427b84f61c9a08ec5c71052047401443cb851e2fda19bc59f21760f020eac1d516e5026e2e38b1a810b026c28d809b11fe0cdc2f38084866f0f2c042851f0866026c24a8491202e051c75e83071f320cdc79c812b09120f3c7a4850302710f2e042800d02210b667cc8d00810b026c24a809b0a12021439082d9089a222a16cc509028e02120a7cf4902550216284809b029e171c16c8084829f026c1e5875b0136142428f8491029e405c67d850c829f026c284846f0a3e023c26e814f1e4a1cb4286414f85161244890828f0912053c095826f04d2155414f8f490f920d8c8c98139111111be11283cb8136222c04d85090922137428f853905160f2c229846e8a73223481e850c879717a41e5451f8926026a28dc4950e41142600684dd131a24740d5828b1452) (ReplayFast.packedGroup 6 0xc1492f8e6f1b4a0fb41c08dab1c2a11ac31486330d26050c1ab827d040a40ea41dc01b0ff11336166804b0e1a0a6c16f80d1099a126c08144cd80ee0a6c41d87af04b110ee166804b0536126c16f42cd899a10ec166813291270fb41f88303073636aa401c4091b511f3e94f86090d56181c362843907d60fb440142cd859a1b0e04e8f3a887713346d48da708760cc40918bd4887713346d48da7059a10ec6d188931b56132407b81230f9e2f543618e629127122c73847cf9b4a36ac2458a61227a42a2361c4cd1b52369c198843b1b460f441f684111b56132421c86911aba19040b786c2887713346d48da7087610243e7443b88760efc2668da91b4e0c5c17482cd083a16fc34b47cf88760fb42668da91b4e0c5c1e8843902461b1430d8bd4887713346d48da7062e0b342b083ef1b56105624584ba881313546ae42cd861a13346d48da707a202746d6801701ee0b3424b8cdb0886322c3e782f51ca61024362860723162f5419e848b1aba13548e9841488130fb421c843b09920cb42048daa8f9f369c04e80f7092e110c64580b519b60efc6d6830d1b520f446d1834306960e1416881231aba33fc79384d525da4b642c1869111250b3607b8dad061a13346d48da707a202743e78da306860d2c1c282cd05a23e540918c8b1aba33fc05a84d507e64b6457f86910a9a224e35383b28f9f13342ef8dad002e03b407b8dad099a36a46d383e9069a122c6ae84d5092e10567c3841f0f722aa455180d50829133622d84cd06ca11143e744cd9b4e0f9c6d0832707a211140948bd500664a7c301867d099a0af46d182971007398c6d24327864e04a45ea47d18c86135c0c247cf87ce36846d383d10fa2368c0948e6317aa36941938033253e0d9c14b87ce8fa30f9c6d08da707a20274187829501ee04a42218bd5191600cc94f836d0f9f41ec301470580d22f52340c31f0e0a462a2a7ccbb100508ee05a87d1010503761b68680817b0da41d6409d91fe02746d58d5d02de369c2678387112602bc06e83ad0d52190c0c2823b19ca357405e809f02aa05642a740dd9b4e0db406e8da08477369c04e8dab1aba133c1c38893015e00d40ae82691b4203744ec808281bb02f46d380a106ca0da48308da4817b11a405e80dd1a7608ec64582a982b2357211dc2a908d20374246848b1a7602f40aa8d5d02ae339406992f90ffe095c11c823b13111c6e32186c281bb0aa405e81550ea502f66ae80bf1916369c04e8dab070e0aa444980af099e05bc06e8cff04d2368405e809d1b5602841f683f707e223bc6d1426986da276479f40dd82de03641f680bd895619dc3228184813b0aa4449809d1aba0a141348da1017a2f54019871b11fe09a46d08893017a2f541ba86010cf222d46ae82a91b4e027c0ac87cf1a76369406e814d0bef11a486040bd916a3574154809f017a322c2fb815902ba34ec67280dd1efe053401e848b020522d6060815504d23684154809d1aba0a14449888197aa00cc38d45f784d23684154809d1aba0a146d380af017a322c2fb8f3e84d309a4440428582da036467f426980c209a414281328f9f05744c946ffa13e34ea142cd5d00c2438c6d180bf0f9d09a604e80d9055102766d383ed013a36840608bd5253e18043418627185a368c20084111b521bfc67f409d9b4e02746d480c117aa22d46ae409d850a108c154859d0b4602740208269083a0a6c12288291d8509a66ae80bd191601041f682a91126369c04e82690822368c0918ce502ba00d47c88da5053a0914761428587da0aa46d38bd51aba230c67f82690822368c30d8643128a05ac69d82851d85251626a80af0311230e6d38d5d09aa02bc0b68f210dff35740b683ed1126369c05786ff00021e6245ac401128a368a3ccc4d50f310aa615488fe8daf0e0c6d242a99aba03045ea802d055236a436b88931b4e135498786030c0e182430686430d563efc69d88c31b4222d41b2836912c922d64498da7015e027c8538083075a33941c188b4918703045ea82a91b5200b4449930f0c121aac301860d1b4e135436b809f06da3cfc1f590a71185264e42a8ce492bf0fcc0918cfe8a9f153c69d42a981821b5c1548da3017e35743e7cc8b17aa369c1c28893015e1f3c32086a712b636844af83ad1f7e0d941b4896f9a76259696f8da492bf135c6d3495b870a0db4842494587da100c6c68cfe855323fc05086d71b5a438c6d084011126369c057836d01822f544a287611b5e0aa49618da50fda160c2bf476187121d82154cda11b4e0db436b8893015e3dec1548da507060eb426390948daf369c6d586d7129b133c6ae46d79b5602fc6458d5d110205bc6d38387112602bc05087cf0d4e1b5c1d683b306ca0da41b68da51b4241842348cec928b1a9c3e7c8930f9d2486300918a8007000c98748ff817e322a477cf971b5123b61978dac9187339445ac8551b49224e6d38dad066622060608bd490f3057476792a08c2f185c0b68867824e33fa42ac15502b234ec06890b8908f0f1472a4371801a0dc45c7483983621dd2327c42721110e861dc904c8503211c11183a110720a044f78855132608ac3278b65243e124443384931561219e1b28ae3175e431c129917f0cbe218e27f86b523bd193e2448b3509262ac45be89211072230c03f885513260a044f7849115c6)) (q (ReplayFast.packedGroup 6 0xe1c58107013a4904645918b0c121aac0018da682871ebc08140038002131c05c82a900060eb205ec3cb1b520cc48c586090d56181c32180b1020e000426383ad070e0e0c6d58da521da02f469d410985360f2c6d4809d0186033c0688cff1a7605c40a18c8b0466224c084862f0d560aa43968bd48553041c6d3809d08860f2c6d48001098e02e4198826884670cf41194143819e33fc0688d3b0536000426383e7067a2f546d68da70552050a1f3c0cf19fe034469d817101860f2c6d48001098e224c084862b0c8202f21e5c00108120f2c2418da107ce0a6c24992928907369c1e5840902522f541a58387070636ac2418da48877124c2214409800204a45ea84c71b460f2c6d3831b070a02e41a58da107ce10241b283ad059a1a9a204c34b1b4202e40838001098e02747ca929319160a748c58da50c120da47a043cb88c200021a5c1070002131c069929f1e1e1c22134c36506f21b5c1d641638162462c0b186071b56190c61e41759b4e2f54198831b080e36a20a1c171005a02c4199809323160d941b486010c12369431886ab25c211a483092a7070236bc2c283b2820f125400040bd9f7e3572049d18b01623da2000cda7028636a4204800080070da4645400184d236840a18da91b4e000c1868d5d0176000419e81231b4633fc1f9838502da024c018c6830c4e0bb400481088003369c6ae80bb020e36ac1348da10286000c1868bd5000200c4645918b02c604cc304817f0d5621546d28383017900c605d809d08860d941bc8da507060eb4353860500623b6c6b9400197aa369c6ae81071b5609a46d0814300060c340aa8163191600040994163817600b48c586030c0e183432180831fa63efc1b2896e800305545ea81071b56050c6d48da700060c340b18d3b02d63cf4320863f0c0a18cc9878001028211a4738834a820f050c6d48da700060c342648387079605540838cff02462f5405c8d5d1a06190432286050d56462c01883ad191635cc1b2883c820f0f2c0aa8da7028636a4001830d02ea0fc40838bd50876189c0848d5d00022efa083c3cb02aa369c1348da100060c3419e8da3020e35721e5c3cb1ab910ee1f8830d1b5a02e41c384c90d461afc1d9855708790f2e6d3814304d23684001843b1b5233fc1f884c9061a04cc19e8da31b5a0f2c35f843d0d46155c383443b82de369c05d8387028636a426482691b42000c186809d02462f5417483ad06ca3e54645802d0f310ba60b7871b0d5109a60a18da91b4e000c18682e91b5613241c38d5d04d233fc0918bd5253e3acc30481550d56034c384426982de02ec1c384c907e210ec255846904d234ec06692d51df618bc0aa86ab01a60eb2134c0d104d205e40a6426982aa058c1348c8a887702ec36c86770d5219141d6843b1fa90ba66ae82ad0286000c1748cff02fe048c1a2839b1ecd0ba61748da7028636a426a80bb0fa50ba66d382e901a6000c0a18da909aa02ec186809d0c8a1aac1d68389070636bc6d2807b0fb50ba60b68da7028636a40aa8f3d0c7e183479f8c8b02c61d0469d41439b4e000c09481251aba2f5467f81431b460cec6d082e91b5910ee0aa80d286af0e6c61f817b1b4a17dc25e42e9802e0ba46d143278fb636ba174d29f0c0e190c0b6809d09ba133c6d5816587363ef20a1cd5d024a33fc0b6812917aa369c05d8003089e0c346c683f71b56050c02581651a760b3432082e91916135c7df42e9825208ca166cbd50c0a462c6458233811a1f220b2cdad17aa0144001830d187e05ec6d281650c0a462c64587c902c63b6a0b2c017070a027435380ad073e36bc3b0876506ca0da46ce82151915050e09482e9068e000a083c0bb099e0f2c31e8fd481a702741b2836d0886322a001cd5d0036034c1668165024a33fc0b6814308a2493c04e812917aa000c6d0803300a2108c0718da7064e4a7c2b086010c06189c33e83570086110c3ff90fb06ca030c69d810700de16ec119837b1b4908ce33c82971d3e430415f82bd0be613841dc8e99046633521abcda11b4e4a7c30486ab0c0219e405b8c8b06da256c6d18e63238236941bf8daf0fda3a7c2b68a4282cb034c0948bd5000636840aa8da702ca3dac6454165864e05540b18d3b02d604a444041438d2e034c0018da1064e369a069c0031b4236a43618bd506561a5c0018da1013a034c66d8da71e7612ec2348bd5253e180433c90c11b4a0e5c92284c281a736ac66d85cb1b5235740018da109961db46d18e631b4a034c5ea832b14a211a40b28da681a7000c6d0812319fe369c1f883230ac1000e04e804b01a6368c00183571b5210ec6d583ef028510ee1ab82cd000636a487c80d31b46369c18b856112be3a9c39c435782522f5416680031aba049467f846701a6368c6d3831b1b1a0fdc6d5827d0bca36b42c28d291b5d09f62c4839f20524a42001c0d31b460fb4001812917aa04946ae827d19fd000e1f680d31b4636a41ab8bd508760d946d38d5d070a0c7c44a86a70d0e181400182ec8877034c6d1831f059a0274949829d1b4a1a0477f8c8b0d123e540b186431aba055469d816b1e7a369a1abc04b013a01a213ecd8d1b4d050e2b0831f0e09034e02582cd0e1a0a6c16f8365099a34ec21d883b0046030c06980cf19fe050c274922d246216f487c91e6828705c414d8ed5060e) (ReplayFast.packedGroup 6 0xfbc2648438830f0a740008ce50b3e0f9a0b1c08306ca368c06e80311b52014c14e816307de3d3c6d541639b4e00c402980dd053a020c1b2804107a20b7c4018dad02c616146d792a71f9e12e4244848f113d058e6d38da3070a03740188da900a6039c05a83b30d4e1a442e7843c8107369c6d180311b5202d40008ce5006a020c30986ab112a3572073c317030e368a029c0311b5203746d380b50002339401a809d1b4a0da4041860f0c4603a40298bd501ce0c3439640e781ba000467280351b4e36a46d2836900a62f5405a80830c261aac1c1809d075a10947c88c691b45014e19880928063369c0008ce5006a014c5ea80311b4a0da419980928063014c5ea80dd00620ddc18d8d5d1b4e037426b816280a7108c06e82ad1b4e02d40008ce500820d046ae812719fe06a46d180531b4a0a74073816d006a42948e683652155039e03d8da7099e36ac1cb809d1f79014e1c28053016a00d403683690532020c637860f0c16188c31585f90cf2039c950822f06aa0fd41fc84e70e0506a606e8d5d024e33fc0b68da70002339487183cb1b560ddc2678da506d2429206ecda7016a36847b58f3f17aa184432180dd064636a40938d5d19fe135c7ea40dd9b4e368479f860b0cf2183c3118f6b17aa0db40008ce5006a01f41d88da901ba0f441ea83f301ce06a46d1833f0796000c73185611b4a0dfc8608a3b10fe12840b383571b5506a679f860f0cfe1a1c305836d00da015c1f58295185a1c7c15f85f30b6e06a429b822f0ec50fce0008ce5018a219a06ecf3f0c1e188c05a803501ba002407443b19e7e183c31180b507ae3c1400480dc8697369c05a800119ca00d41a58da90762368419183d71e7e0374307800918650ec61a58da90b06369c0008ce5006a0ec46d28369070623b411d43b1830e0d2c6d485831b4e000467280351b460c5c1c2823b06d2369414e8d5d070a00046728035062e08ec1b48da506ca02d426a88310d52190c0c28fbf02de34ec2cf8daa8697160c6d380b50002339401a834b07620fb41e58da307d636840188d5d024e369467f836925423e3c04143eb870a0faa1e5c0b50002339401a833f0802101c6d58cff05da0314314860d1d8e3cfc04180e91b420d941e880411e2d0ec61a585831b4e02d40008ce5006a0f2c6d1833f1cc636941b483830106182c30986790d560ec41fb90e307e50fde263833f1cc636946d38da1218211a425d83f3929a36aa1e5c5831b4e00046728035070a0f2c6d083eb86da0c3c11d43cb869602741a0872c8697160c6d380b50002339401a8bd51ed636841a5918b01261804304836506d218c43558da500620ddc6d183850766131c1e58dab187e0f9e96e8d3b08d236fc6ae43cb8e0e35721bbc33b1cc50d2e6d38bd506670ccc6d642ed800233941f68407264633fa154c09d06f23e54247883e80630fb4018830d06760d046d18bd505da369a018c1871b4e0aa45ea844500610aa61548da307da0bb61768cff080636ac6ae800119ca0574267816285db36346ae40319f8e322c154829d1b460e141f6800119ca010416f8365006236a46ae90a71dee2252018c00119ca049c6ae8cff214e05b4018860a85530a741f68da3000233941868317063636a40209057088a0b7c6458d5d024e0d948538cff0c1e18ac9504187853a0e547f14143a0d247547824109818a42ba069c3ef07ee219c6d44003813a000c63480030536131c6d3800119ca2f5401780b901a60c0c05583811b5a0ccc3ec810681a7369c5ea80b90002339401784c7013a0c3419d80631b5a181c30480170c861aac0698107070202b2083c017013a0ecc2c2871d1b5d034e26384db017b0004672817f02f633fc6ae8d3b02ae3f52001c4c71b4e00046728da1000602f40b480d317aa4a7c05c86070c86041c1c38dab02f6357469d81570309041e6d38bd5253e182435584c70096369438483650912107a069c1691b42131c6d3800119ca0cfc7318da500e60e0c1b38d5d024e02ec8528cff1916014c5bf81551faa061c31f86450d261aac74f83b10ade160c7188dae817b000c6d084c71b4e357405e8bd5009636942308e62817b0cfc73188671b42369c6d28367070601cc05d84c70002339404e805302da4294645807516fe05547ea81870c7e191434986ab015a3a7c1d8839d0ade36ba025d29f1e1e0faa001c00119ca36846d3809d1b52000c67f80c51aba136c0b688c902ba055c6458d3b02f63e22001c49509b635746d08da9000233941eb80031b5a177c1b98898800705fc0008ce5013a05740ab8c8b1f1234ea000c09d0002041c1e580031b42012c6d1810919fe033c6d380d30922048c5ea80bd0696322c1c3838300ea32243ff8dab1b4a10441518d450e7104260848d3b02e235740018da1020e0004263809d1b4e034c05d843b191600dc0ac8f54821304241e584db0001042603b804b1b4602741cd817b0159012e02584930001012e04e81070886322c6d383cb1b52000c6d08311020e0004263838501a602d41a583ad17aa1a9c091868720fa33fa001c3cb0002012c6d18109000636941bb84da8213012c6d183cb1b520c5c6d3404b8002124c1f4804b020e0a6c08482e50ff249346d680170285000e083809d2482322c00083cb1b52131c1c5829900062f540918cff07e6357417680b30c59))) (q (q (ReplayFast.packedGroup 6 0x1d40b2402f9b5200041868323062e36846d18e25025d000e6d58003006200bc029831b20b2322a017c00119ca36ac0418bd5005e02dc03186090d56180430280350006368c6d380531916011c01d8cff02da060403e403b9b5600d40298c8b008e01d46d38031007615840018da3001236941c58299000233940418bd5005e02dc03186010d060bbc2db86090d56181402b842300e602740bf807d02d60a1469d80d71f3a1f6c1378daf0542145c014818d0be6032406586bd077901f603a80091b4a0e2c14c868305de015c039809d0c2a02b41cf8daf0eca15cc6ce807d075d020e01a8031013a1cb2040d05917a900d60048da50006368c1c582990076368404180350d4a180c04082ef00ae01cc6d3837501761fb45ea86170b06143c2b98f4b1b5d020e6d080091b4a000c6d1838b000233942638da701760d9c02583ad17aa1a94354860d0c86429c6458b7f02aa049c7ea8cfe810300ec0048da50006368c1c586850d0e1a9c01a84c71b4e02ec1b383ac806b00246d28da70d2600d201dc0031b4600246d2800101023392018c0031b4600246d2800119ca0c3401d8461006202061f684031dfe025467f403b861a00246d280031b460a641c5800119ca02741a08da717aa36b405d802f00c6005c300868305de1f6c2884031800600c201ac735218100c66d080091b4a369c1b380bb061a368c6d680311a7605ec01a83cf0d4e1a9434386930e3e4304288846923d900d600b809d0b0a3e846d74031802e00246d28da706ce02ec0008ce5013a00c43b083268063055c0b580bb0fa21aa2001c0091b4a438c6d082971b4e02ec1b38003061a0cfc5ea8dad253e422c30486ab0a9a1fb2001c40100621244001403188020e6c1818015000202740348bcf025500260008ce51aba00c40048c8a80630dec6ae80351b420004672809d1b4e02ec01880ab07020e541cb83991b4636ac01d8daf061e05bc267818502aa055c7c3808b1a762f54008929f1f1a0ba40a686010e0e11a436a8571095900c66d38d5d006a3684018800119ca020c04083ed0802100c6d18cff070a0c3c7ad80959cda4a82040c0831b4e3574018800119ca020404a8da3083e398c82d8469067e34ec84f8bd4812b02545ea8f87091e0d7a04acda7070a00d46d0829500ae0204041849f1aba02ec0008ce500720d3c94f8f8d0c021a0c3188c2d0b6e02542638c3f1a7601bc063816b02ae18840a0813f0be639341dd822d09ca3a2204acda7006a368494f86070c86020c6ae80bb00f6027405e80ac810735746d380bb1b5605bc2678189007700d46d080310c8218f4302803b253e2f540418da3067e398a041c0351b421904302929f17aa1a1c6d580d31859020601a8da1061a0c3c7318da280fb0d9410a403b87da00d46d080310d06189c6168da308020bb46d5403580023394154807d191500c60408c8b006200ec07380351b420de419e8162806b020c0738081191600c401d80951b5600d469d8da90002339404e808b06f2125c6d38da1064613241eb8107087210fc1f685cb0006037421641078002339406386c11d8e037478240e78102322c018803b012a36ac6d4800119ca02746d183ef01ce022c1b283791b4e3684616867b103d039e04a8dab1b52368c0008ce5006a34ec0638081191605540a182a91b4100c604a8dab069e00c46d340dd82ae357204ac09501020dec64540958002339495e8da1072e00d469d8081191636a404a801500760d6c5ea84690656427c6ae4095a57a36840408c8b013a022c041c1551aba00046728da9006a34ec063816b1192369a01ac081191600d46d58d5d090a0e5c8318da11b4e36a404183651c260c8c0008ce507ae00e414982a3057a368c33f86a71129020e01a8dab090a47aa01acda70102322c6d4834f0002339426480951aba05bc04180bb030a1904322862b0d56421c67f817701ba36841bc80e70e0e00d41ae40dd817613240b781850c8a1aac03d834f013a0c8c3838035015902560408c8b069e369c018803b1b5213241c3807b0002339404e81551f0e0d941bc8da100720f5c1918095075a1a9c343862b0cfe1a448349087057a0b0421f8da319fe0a4c2d78395061620a483740959b4e02ec6ae403197aa02e40184083899600046728293053a0a8c6d08da307ae0c441f7809481030004672807d80123572029c00119ca00260ae8008806336a46d2800119ca2f540178da7066213241c380630fca18043418035006236841eb90691b460d343e740359b4a0e642c38dae806336a46d384c917aa0cc41c3800119ca00bc03186090d560eb41b2906108d22f546d48da706620004672802f00c61804313908719fe00c430486ab0daa13241c387e5006a368c1f785e9095100d60838dac8063000467281770dfe3572004c34b013a002410382268013369c05a800119ca00d4040860f0d0e36b406e8053008200c40638d3b00ee002404e8069061a0d0419e8d5d1b52368c26a8f53070a0bbc0b785110fb636aa029c34b030e2f540008ce50062031467f80c71a7601f438081751f3a0a2c0a989de806303741a58da7006236a402980e701062f543808187840e0274113408381ba0274634808282c70a74856841e8107369c06e80311b52014c073800119ca00d46d1808306ca058c074861f0c4a18c436381871b56) (ReplayFast.packedGroup 6 0x4fc22b92930896050421984e91c922024276812b227a07643be88c71152223c44480b10a8e020a0a1d2730a0d013e02784da828304fc24981410a0e14342d08599008212447bc41419e7204fe0278f80823f118439c411d823a0294262404f8b12013c3a3411d9f9a1f0a027c49323d60474224811f01e6088c027411f8b1200747d687d6809f01d4007801f0036070402788070f8a210c3b5873b17221d3a08ec0a50146131208dc01b20e9045613989f2821f1ea449e41078b5a3ab2073c4eb0a15010e021804503c50376011824681a7484c48f81ab131d032e3738d84818f0034063893c8193003419240c7801a27ec207800d13f617ac4f0801b001a1dfc3ad40bd807206dc00e87ef06921eba05dc5f113f102c645182eb111101f643b8a80803343d4399807d1202088c00c409783ba35da00cc9bb0176258c139822b012e2b340588acb00322b4205dc08121e902c603e890121ea02c44b181bb034502c64dd82731376025c937807d1202000417381da813b412484890e1009a3c5a04dc33b21c1025e81490f4812b15e4708408386a2389a03ed0f500fa1ccc4dd407d80fa2b2c8188a470aa602044b192fb159d01f687a807d12c60206818801a80fb092c87a820700f643d439989bb04e649bc0ee800080f71ccc2de85dd09d2424403d90e11d7a1e841ff85d280f7175c824833b0e664382035c493092a0cb2031c11900c6007464a803900d6047404d85c7103209c4683824103820124095406b80c600340008261003a0fb403b807900d601d403d801719462fe46f18e031a9602c410d811900fa34247088171019a0e3a03ec0a500c632542c0406380720fb4186819300c6143c17e84d104c2003403e807700f6005c7018dfb1a964b5c3448e6b021e09ac684407d80c613a401c819309a2007491a82fd0fde0d1a031cebf007300e400e909125220be494c403980723ccc00e8b6080a7344c82e40399fa210cc7998b9b007200748e7857f224207ba01ccf331fa20074173850709d207642198b9b0af207ba017cb0300f9007600e850d0a0e0cf416a8341211e00bc0898d00805f007428683410a0e0cf484790911fa210cc799807700f201d400b8219033e048c3a7872704120b1439d401d9a56325401c87d7007200bc00e8d2b192a00fc799830d1a02341c53c8505204e3ed419e83411ca21d6c47383ed11ca3f3c14891a3093a11a4029800100c60dcc7028e031bf61a2c6514063850207441924053975201446708273262901464c3827313c100e62c4802f9a56325401f8f33089e014419e82d1005e02040dd8039250a046460740399fe2489c2d1859d083a048c7f98282805f014416382d1059e00746958c951e6614e43d78083061a113c033833d005e3f6401c804b801a2e5a01ccd2b006100be7f38b9b050200fc695802f0246040c7288419257a12546368053007100be5cd828107da00bc63692bd1ad900be031802f00960da465685151925020e6958c950af10146041805081170e741a14083807e34ac00f808103764b142d08eaf25fd020600f81c11766385c7f84051807e007490d40399c7e00e4708401d80a2007203ec5411195018e97180631c6a33c41788cb880a30d0419e83c902264a1486f926d0b3a0144068909d1e3100c6018800080c7373472285191c59014e57c802f00960e9c1b4863913ed01460898341025d012e6e785151c5d00e66eb8d211c8a32e41318369136900c68519216803b044c0128023003a20942278d2b01360f2464a803f1e660fb401a8f99258a088c2cc908f240a00c41b98bbb0af200047088e091c0a34246f9821f06020e241eb8ceb01a235946a580bb171500c601f80351f32088c2bc80251a56026c1408b9b006200e404b916700961504974404b9bae388465c8e3f03a20dac4da4039806a085c7cc40319f32085c0184035804a00740118b9c80630a047cc86190446459c5cd85790f723844017c541156d00060008d5c80130fb425d4003850e0812000c053191600bc0008051010100060018da7099e02ec0048da502de01cc00087fb1e2500060298c8b00723684023802f00ea000c24f809d009633fc03e80010106018c6d740019b4e368c000831b062e00c2000c0091b4a0a6430286871b4e02ec0008ce51a9a00d492d8bd481070a6c737839d2382170c29180ad080e10346a885a5023e046c1708245032e092203ec0031b4e133c05d816f0229012e0018da7099e02ec0b780631b5e3c840008ce5018a00e46d0802f0096000a031c053191600e46d08047043a36741be821480974a8485783ed207e368a01cc02f00a6322c0018da7099e00246d2804b010100be0018da7099e02ec0048da5071a0004672830d005e368c0318da100720a5c1b3804b075a2f54353833f0cfe1f9c6d44063805e368c0298233191500be18680531916000c6d384cf017605bc0048da5013a0a6403e8da100c636a41f78d4d0d121a1c32186a7005e3cf203ec0091b4a0a640018da7099e02ec1c6836700960eb45ea86a7006a1a1c6a64063861a014c64580031b4e133c05d816f013a0d0416686410d4e00bc0c2403b86d6429201ac0d3000500c60938da8805f05541348f948007000c6d48da7013a36ac0298c8b00ea1f6c6d7802f0062368c0048da5053236b42c28fa90d0e1a9c4184031813a)) (q (ReplayFast.packedGroup 6 0xa9c169829b0bbe2d7402785eb1015013e2ef845d08ca3fb4211806f00e601b417c86d30c760bfc18587cb1d1e3eac027849b0e550c2e25083bb1fda177c232845d05f21b3435d8423205211c475585eb0f690bfe17c86cd0d761d743ab87590942193c814847085f301bc0398f9b1c9e1f2a169c2a710361fdc7f687eb077601bc039808108e6067c36986751f4a054c410828b0ef60b4c7f687ea85a716d42ef842300de01cc1dd84a708ea1b3435886bb08ca11741fd87a300320bac740912708e20ab48248810854f01bc036829b0bbe0204153819f1fda119422e87eb0f460064247848d0e5e1efc7d586c90db90a9e04082a7091e17ac39f42a78916123415382d30bd61f8a169c5df084601bc03680e51f5618d435883df0ffa1194027cfed009e1eea153c5eb0edd0a6e42b85eb10350a4e25d82a51c1909061dc8a4e834300344394107820e068435041078932179c439828b04822b54149887301aa00342e585ef19c20b4c58481b1020d0a4e43981a121d61a82120c20709ea21cc12082439ee62034190424190e60a2c06a85cb230217bc16988391d9906862f785e702aa16bc06a800d10462d6466986e50e2e068413f829308b22c220d0c5ef0bce05545ac84e10b96081c27a819f0386150c19680e5092e43d20a7c0d5001a17543b3858b203d016602c89ca823317ac4d040fb888212442ef858e81df12442c74041808208fc0a7852b01de03ec8c482ff0b8e0efc7328cbb21ba332c41240fb8bfe46241cd8f2f060903be8c48119008208fc0a785c7077e3c9c17a82a6808303bc1df811900823c9c2e3814f047e090434c40ef892e111424c8119029e171c1df8fb901f6331499680ef0342394a020c4972312111408c823f1e2a4b3493b829b1ca600a4020812c848313cc2d2423f829e414427683bf05f1053e2d0814f0a0a12640a78243048208fc11b85c7077e125c58b854f1311053e11b851b06160904121814f1cfa00a2185c241047e11ba180d12522a90be6809926085e341fc54a8b1c850b0fb47a384a50509029e0d581af122a2344053890285df1c6490042ed9b6a32bc6e44251835e0ae4128865d0cbe1b9443142a1835e0a8202cc05913810ba62138a9685cf2c4c4f88ae515060edc21382731f810b2e09781351f3a0b2a170c8c501ca2b9216bc5eb16010b362f588b28597416463142c9856e13f2162c5eb033d0b062f58018857b195c7468b46855317b487e40f781ee124407640f781ee03b415e887305161254249832d034a0aa421483730bce285c3e08775044644c215ec2bd05810aa615e82c101da0aa42498495065a06944398ea901c63be42f38ac31536293c24483b915f90aa677c82bd05520b062f38a0e855303b41b98873001a0a2c2f38495143a4adc116849305510af607680450f8103de2f3874481db226c07b887319ba405407691bd085e086207bc5e710ba125c2e58ecd051617bc149819f001a0af407180f7065a069412a865d0dca0dcc65f848b02a60b0480a80ec858322b40bb8b1e857b125c24c85970526179c196885d1c72070a154d03306590a860d5890885271e0c44d4287808a213a142c4a111550a0e2f889c6813b074404e404d809a3c42137c98306e632fa135d0e51699007e00687951391003e00f800f038109a62f5815284cb137c51e81af0ce1027655280008137412404d809c843744fc10d40a981524792049c02d012509269138848816b02d47e94247849614fa122c53b0d1d08ce0678f02845f0984439421f89e23c7210ec06d0c3903be1e380ee843739d42574185837e29e20b1c4bf003500de01b83ea813b061482481630596027210ccfd7008a3c2a10ac0450d2d08160068667008a09cc33485eb136107be0f7800d135a006c139895283df081450081ef11e6006c4a9828b135a45a43cd8a7b0bd6299c231820514021e6c53d801b12a6195c331828b135a08ac2da85dd1d2a29ca102c2050036254a102ca7b040a17ac24a8a66840b220c3cd82051dda195c1168215135a198c814826514e5085653d8eb51d4e108c22a84491492354c2b04205849607bc5ca88f283df088c16441e38bd217f20edd22b13c106a644880188347179c5a9419fa2a22614111807a830b424447885d280f701ec00689352302261c46b902913023fb4818896d12a20bac3ea897f03ba114c83b407b830a26040cf897f230201ec4c3419fa302261c0c289810bba235c0d684651fda11744a8896d003206262a9920a830f0ad42a98c87207a363a0c2c50f2302261c399893503ba04fa0bbc13d18bd05d611681b11dda195c33591e082e3179c4f54165801a09cc4fb4153a21e054c2ef41638ba642420abc1af1555054e232801b128240a45118733134605360ee814184e604fe0e88000820309542ed800d134903c6078810114f232f209cc2d7086504561b2832c8153123405440b1851621ca041c00d022a260a022c4890089013e1598560808b124c09f804f08ae0114282814323c6020a022c13f009e13b4022808388ae124c08d9266808f1d543924045809e118c2d084ed0022011c28681bd0092011404180b109d213b40ec813f009e112c72484931012050409c812b1e060d8c00687b910fd02c613d8150810704fc0794047809e118c09f80f3009e118c2748493009a10cc140804709d6) (ReplayFast.packedGroup 6 0x88c37381c30076007c2508baa80af00ec0068fed00ad0166064800d0cce04547f6845d08c640a42fa815705c625cc44b82a504e617a402c4157801a077401541158cce35ec1b88165022a0dc400689e9018e06bc2f880510233115c22589bf0213482c00f40c9801a0324228844b12d201440848273001a4c52084c0c908a2112c4b4800d0231032608480c904f225a402282a88193055c084800d13f60324022840e82af0424006827304ee055c08cc11900a1055e0848045022b09cc88a4111801a082c4f041098076003402bc463205217d402b802b054a25cc0a08c850946129c4e2402b8212079c0ef802b1b3104266e981ed03e235d479c8bde80af40a400681dc807700ec139827700ae0a6c2ef8463033e03d62f5800a816317c44bc4057807609dc02b801b2062201c59780b1089e02f401ac011006902c600d90db0162011444540b1803640c4640405789ea00ec13b827300ae40c44bd80b1018a2cf407a825f026a01941118e3681eb13d407a80f9021208e4734900904464312084d031001600342f58b4f164d03a62d1859d083a045c14840c58bd2002a058c057206200ec13b84611901015e01d827704e6006c14d894f0bbe3fb4074845d08c625ac4b0819f056e241c81489768077003402b89d5007600342ef89d308c617c44e64057801a3cc401dc00d0eee00ec4ea827910e624cc4e782d3003500ee006803b139e002c81489d10bb220d48bb85bf206227344dc89c3152626a201dc00b001a40a44e880450bb245dc4e685990b7e40c44dc8505138626a4156890680573ce42ae401392ea273c0a08b2a8017002c5a0802b20622992005c01312fa17b42f7800b167e2ca45988873001a3dcc754880d0516288401d8223122500ee24a88ab040e43140888b3b092607e439b8aa0802709e401d8913002622ac0058b310b5e041c0d880d500ae095432e86e5197e2cea02bc0e51a45004e009803b12261254083403b8bda088c59f402b805600ec5a0855b00ae1e3c3888659018a2cc4409897d035e3bb40588a2081d30314598803b045e2d02062c03b1682156c01580570f1e1c4432c80c501d2069440988fb12f903a601d8b410ab600ac02b820d086625f424d8108818b015c01d8b410ab600ac409897d018a10cc07481099156163424b8ac881d300ec5a0830d01e63c8a062c81312fa275c01d8b410ab600ac02b878f0e2219640d28eed0516288202bc03b1682003413b89d6807740a459b803b1662015c4eb902516523fb457e82451542125c042c2eb0b6e00ac1648ac880af00ec5988b37102625f40ab86ed132e3fb457e403b966e0c343998fed03ba275c57e845311e900ae0158b41086a10dc5648491165100ae21185de80272cc4005c5ef1652011479140038182416465180690e5a00f46f98ceb00ae38340018dfb010a19040058e09024e4afc6b28ee30166060a005c29507ae0c447648d648007015c7068069007a00ac3968f2520b2000c00981550015004e6f98ceb1c120f5c6518d651dc605bc26590a51ea600ec1b28115040e380c20f85df09161eaa001c0571c1a01a401e8ceb0e5a37cc00a801320b2328c0938d09257e359477180c50606398c0018e031c0a05cc6a540c581660fb443c84cf1c09002e02780571c1a01a401e8ceb0e5a37cc7928d850056005482c8ca302120c141818c5307da000402a818f02ce38240938d09257e359406292a1001618a43068ec7214e0abc0744167994638342118d65025e05bc26581171ea61f84104405780d200f400a80571bf63d0c2088c7280af4164034803d00ae3b8c675410980d200f482c816702aa01a4396801320b2000c6fd805780ae3812042c6870c5641a470481270212342202bc04f0e5a37cc14a805700d200f46758f251b0a00ac82c8ca306da3cfc187860f076219fc70482bf024e13dc0d380c50bf1000e1c08df319460e541ce8e031c0a199414b8f3f0c1619e41aa800321a100c611185d9205216640188221010a40c47928507053e17f42a681ee810b40a439981dd0062088c8188835000207a42bc8bfb0752144c2ac8ca104d500c62ec859d0b7e1ccc2ef902900623e7409381dd02fa0a4484e87c8806340c400d9177106a17642df85df2052088c1038d091aca05b4042812b00620a4c04a848d091e0ea467d8a7e810b41640948ca31fb642d46754031a0521ccc0ee90310bb216fc1118579012a00c404283a886172ce44638a31252a2c5217fd12308650be670685151bf10a9e2158554853700344ea827312f50756006895d04e626d20b2c16521f903fe13b8273245d007e3c9801e815317a487e405b81fe1264054848b1766125c3a7873b100e1f1402d8c56815303f41688c37036e06fc22d81d4812314f48b7404380860242039c95d10da01fc46d406f92ce42f44bd404f809e0a6c039804f06e602a403785e7108902a614d804f0152069402785e71ee60a9c0d7876e854f013c2f3882f05370a6c15342d3841a06dc0df803524850a6e022804f0bce0a6a153c04f0bce17b4428429b8bde2082054c87300e7179c4174071a16e02a2037ccbf1f923e8a036c1ab1e6d013e0278835009e01bc027829b10560114425884100e601c437d806c853721040278fa30df601be03784910fb901be027806f00e61b447cd8489100901b62b18856809f)))) (q (q (q (ReplayFast.packedGroup 6 0x5645a2918e805f003404382770f6e017c01a801b002e00dc7508ea301f23b6c5c6802f0b9a45b445d8461028a153403ed079231d00be00b92ed050207ac3f9802e80bf00dc03790292062199c00d85470ab2264201bc097003640c404b800d033a022c0068ff11dbe3b0c7b6808b001a3b7c01b8fe3006e022c0068097010e09dc054801b113a1e0c0848ff11d86088c3b48111173a066471b80e30b120a4404481a511ca45b48c7805f091a0dfc0ff82ad00fa1f3435986ad0dca3a343d3830a80fb0b04578405f812e021c13b80a900362274006808b1fe23b0c11180370ed2044471b80e30f0604245ce81991e3235ac2c4829111ca45b48c78089034a127417284b7076a017c09486370a4a098c176807d149e43d202fc08704ee025c05481090c6e021c292873d04c607c46e6805f1b71044600d80f900ca04aa01bc097003602a444e800d01163b0c1118d6b02121e0c00a80372286022412c85a31e32121c161849c806f022c04b80a9010e09dc44e8d6b001a3b7c08487830036160c151829d022200ec0e9849d21be0dec0ff8c4f006e0a04111836f2286096201bc50f03a216046e08dd51b6e34f46e586eb027a00da088c2a305560d3c00d8783091a11e486f8223228609642ce918f0a620a0476681d10a7a18dc0b08b5f15e22a9c58e408b812e02a4111801b12b23a8407c8e6904721e0c44e800d228607148628e7b0332402423f848d0b4a319c045844f0252172417d83468117022c2c44109913a006c00682231f0212240c08c9f1e31025e043806f015209dc04b9029131a088c0e186e7021215540048553091a07543b8849900e6061a084c097205201bc04382770ed61d6c04b9029018f01bc6704097810e01bc0548277001a031c818898d0502088c29e81d103861b9c04b40c7801a0774043806f015209dc11180090386031c2aa86e7050245c48b940c78446070c3e4822500d200f482c8835091e067c08481d1018e14f42a381ee818f070c6bb8c9119ce4c346b040a98152006c00480c722ee02ea063c0a90036021c13b806f134202a400d806f008a0b12054c04500de40c4670800d006a22c40c2924c810f01bc0548059818e0164043800d008a4972043c00d00de02a4063887302e1016603780a9018e003402c88731e1101660888087047a01bc05480c700b200342e84111810e003445880350fe501660549155010e003403780a9018e05542d780590cce04544f5806f0152044208ac461006a22c42ba80bd111502a6818801b010f0164037800d125a012c818893c80df09e4043405980de20d440980a9001a01642f3893c8223179c06340a9861a006c006893f0096021a037c00d00de172c04380a9102624fa054c06f0b96021c088830d001a006c2ef819f1276114422e80a9205224c449780bb12722a4c49b406f80b2031c186801b00dd04461868115003617c4088405984f2016208ac5cb010e0c342f881058036067a043c059206209cc125800d010e3fb48bb80a9017604144f589c11362272c0d781888177176411185990a0e14140a18ebd091a0b7a043c08704e6003405d81058bd6021e1258087015340c400440878bbe09cc0068fed206245dc231801913c609cc00689ab138a177c211902913b64b44043848d1365021e2a385b305661b7474386b30bc61a3437883390a41016600682730496055c244824b04e6003402c89f70efe00247c089290302047202cc273001a228202bc1ab0f65002602b85df001209cc67080570bbe02a400f800904e6016413b816712ce109c01d811510da16ec1dd800d0596038c74c86ad0d72268425383fd020a04cc01e808700d1045600480570bbe02a413b8273092a01640cf814b131a154c2f8811521f902a602b85df001209cc13b80a910da126424a819f0232052e07990fe8233177c24a819f12ce016401d898d0aa60e844c140a98152124c02b85df001209cc13b8119134102a602b85df001209dc13989a1001209dc02b85df03aa09cc02c816712ce0acc0aa814b00560b740b68223015105b6039830903861b9c63e416780ae177c004827704e62684248814b8012046613982c48013015c2ef800d023200240ab411980ae177c004806f8bde0442004c05709b6015c2ef8009003e00ac1b8800d13f6031c24a887513d206bc2aa8553023204d40979059227a1044037850903f6124c11189dc823300ac1b885df001a27ec063849510ea27a4037849304464be44da81c3174e238a037c00d0bd21d2a015c495008a199c26d84b5096600ac09a81331c32104424887f917a100ae06087888013015c00484db00de0024022805702320fb400684950bbe052c43a82cb0e7200f47e68068801300ec02b85df022201bc08c8009094200340b38c2318e200aa0b3c1f11c8d04662ef800d0232392c15380508233177c00680450cce10bc2138491137d01be02b85df06e2031c0068119137e124402b85df00dd046602b85df06e2031c00689e9035e06242aa41098bd62652064c463229d01be13c816680b3003449682770aa9015e21180c906e2016411180570aaa1b9c08c898d11b6154c0848115088a259c15b8ac1229201ba084c457089604244b3411981920dc402c822300ae1b9c2aa800d04e627a42a9811901920dc402b8167801a09cc0abd31500a10456006837100a2) (ReplayFast.packedGroup 6 0xfe111807500ee112c03b8075008a124c95c8495065a34ac01f8e171d5e065c0e4407580ee17bc2f385cb1046088c48d81071b1201d4211807900c6477203cc27f1ca203aa03ac5cb0bde035400685e70446246c0838d89051601d42ea85ab16a642447ee8ecd03f2378a03bc5ef01aa00342f38077161216b407685d480ef088c00680d500ee179c07b85d50b5a24343fa807912e21d6c00d40798362053a03bc0450bce2c3c2d685d50922283a03ac5ef0bda035400685e702a61e5c51a804500ea251c7b98ea9101a006c11b872900ee17542d385ad0b5609c450e8a2f019e17348b640778f2e09fc03c40758bce17bc0a985ed146a0114515807500ee01e650e84290922285a03bc24b0bde146c0a94075835e053a029c5ef02a5013e2f388ea8067013c2fc4017956623f40fc8a0a800b13a428282c7000a005c16a88290b8a13a4029821f1f9600cc924405385f6001400b85c509d20cec8489165058e0b544148fcb00ee1fbc3a6819b1f8a05f405682250af900ce06d92312215001684884e9000a49ec695800d1bf6087c019807d068d0016006913f22ce380c702830d09ea001419d833f1be62fe414b83670172422a002c00d000a00cc89f91671c0638142e284e90a5245ac2ee80531a0e01d439087c480a74124006850f067a2fe418680330a52000413081e11b0a39dc6f1808d0322328c32389208067001400685c521261d3417b913f22ce412419d833d09d214b42ee834d05aa00cc02987ef00ef036c098403380f243444214005800a1b3c03b4005806613a417f800d043e49ec6fd800500fb00346958bf91c0a01f47018399102d01f61c28063061a143c96b82990d0a1a24349860d1cd6099c168800d09d217147e5807d0fde1e1403a846919460d4c37c807f016901f600682610186036c06f8d091da6352a019c063001a44fc17d82f71c0a03dc18684f5001a382419d833f1be62fe41ae80330172380c2f684f880ef13a4006909301ee382419d850480df200427481c480c30ae40d7805f801209442c9859509fe4524437403d801a2554102866c805b039494e8252801300b4004800d033900ee2ef8463058900de8aa802f9116006a016c03b00de020401b801d8192177a004c037003a079c043802d005e098c0e881e504ee00348ca91cf1ffa089c66780af017e2eb45cc803d019e04947ac85df05024a6c2e191850036211c004403d803a07940f38bc100de2e7c3ce815d007a2ed40b58a4a807b00740f381e5183e2f040438263175a073c02a800d1f3a035c7be81350aba3dc4203816f0f5a0872017ceb70f9100b6043801d04c6077c0f3803704ee01bc01687c919fa048c12f81270bbe4462016c213005a00bc0be801b010e00740e88277001a0a44750812304663fb494d8280805f06cc0dc8087003a098c0f3800d042e088462888b1010e00740e8827703ce07941318bad01020a0467b801b039e01540068b9d05ee34541b7852f04b61f6c0948d1f1a3a05bc1c884cb043900b6043801d04c607940f3803700de00b45d68f3920624452016c17d001a00b42ec8fed052216747ce8288805b003410b808700de00740e881e503ce09dc140876b005a2e645e0802f092a031a017c76b10da05640ae8bb5173e1d4c7ce80d700923274081402d82fa003401f8f3900be3e7406c8868803b007403087b703e200dc037800d005a176401e8dcd098e16fc2ce8d61005e133c0508edf1ba63ec4144847b1cbd00f68188835020900be26384cf14ea374a016c01d03e2358405b8037010e09dc006803b003600d4186802f1f16089c75180bf192237348c586070c12190c3558ef31ba629f401688cb02b201fc69f83af21da0e0c6e2402d806e00740f880611ac200ec00d830d005e003411380bf192237348c586070c863bcc6e98035005a056469f915508c228fc08f402d805a062c1d38092805f00ec01a801d03e201846b080b70f6e00dc037800d040e085c1098c91113a00b401e802f04ae0a448979154805f05a40bc8f6102b234fa00ec01d17c2021c13b800d005e006c1868d6100ee097c12c8e692472048c0948d051ba21d4c78c8d3f1ba60fc42658c7525a901de017801b003a2f840438277010201940338035006e01bc0068d611f623d7c1138c91040e06cc44e80b3007a095c09181291a0a374403e807702f23edc086802917ee374c17983f109961064583407d816634fc43480cd02b2060477d8dd2807b096c67387530e2a34fa017c01d17c201bc0179059192200f42ef8127025234146b0903719cd00f600e8be1018200745f0802f20b23244043806f001209dc034803d1ac2123c673815d10d9017e227916d05fa481c2e6402fa06200ea00ec02f00be007401dc03700de445200ec05f006e006c01d92ed03d600744459154807701f4043827700be006c0328067006a005c01b800d0b52058c2a285cd22da051444581bb04b6021c13b803711961e0c57684891f6200ec80488870ce62bda03ec08704ee017c00d8065006a005c01b800d0a9a150414085a90b9a45b403e81bb260101f601a801b111601f2017c037010e09dc037800d00be00bc87e80ff106e1564274895522da44fc45d81d508c2067c1d38bdc805f003404382770f6e017c5db8037003600bc7c5829121b6085c0be8179113a2e340998bb108c2)) (q (ReplayFast.packedGroup 6 0x2404e82808053037c070882d051627a406482391d4600d47508259201203e40048ec1032a000401481d101b503264c680d90191038606c80e1234622f2070c0cb01c2263406f8a5b15b603946c4828b0012124c4f482bd2035038606f80d904723a8c2a840df8912362206dcabd050103665b985e904462dba065c4911b11032614589e9049624746c484930db62ab48b4865d0ca212543d988bc818f039462f40c581c23402061c1b104a902ee5e88345007902ce11b880d1ee63ca47e2402b80062e8200fc5cb17260802001c02b0036007c2e5803d008a000c07983730163172c2f78ce103521a82025c48d0015004e2f385d50bde2522001c01f0446006c8da800309d24244824800f1f3232d40c991f50dea3c042c48527007a0f8c3774003803e4a0c01e80eb084208940018f250a0607cc5e84003803e4a0c21083730a0a00ac00183e31c11000e015803d0846000c009402b8036012a00fc8730b96362424a801f10e600f42f38493065a069424889eb117e2b745578275086a39ca00fc01b10e61bf2001c3730846000c01e842f0b96006c0068371003e00ac5d240138b362fd418e833517e1002e00480bb0162002c8bb80f50031002e00580bb018603d44e6400b801602cc01e82b307a20d9400d80b10186031416e80c7044640a40e181dd002623546be40c78176002c059803d1be20e8c1d28b24818b02ec05880c3002a40a40ee800103a22c842f88b328017002c24a800b093603d454e40c38e6602c2059d031016302cc05840bb892a002a058c00b092a3202042c2b70079002e00580b30175002e00580c3206245dc7f6803d016202140cf40b1818645dc818803d0162177c211828b001a031407a88a700322c940a9801524122c7a061d025016102ee06180c5167a2444005897b016200341458a1f190201145978175167102c606280b10176031c59e85af1659031e05d80c90162032c0598b2f190202c44ea822b018d034e2a9803c818f22a456380e5044624440d882530cba197c37286b5018e033615c8e9d10dd032e05984910162320205dc0b101662cf405880ba8193002c05880b312f502c62ef8463019102164b580b112c20054814897512ee0adc4838084819303d48bb8fed206200f4005819f114e273400c8af30456039417486b70cc20024127400b803640c40598c810166002c061c2232221002e05988a900162cbc48881ad1672138406180c789262a7a061c07f241a0ae42488ac6801702cc00580c301024432061c0b3002a02ee0228c80816b3f4416788f11db646e2059c5e70015026e02d801a8123006c824909104463aea03dc0750dcd00f601e8835007a40a403d80bb150501ee01e807b002a02d42fe407b803600f42ef80b3013617ac048846300f502460f780b3013617ac00488d30122099437486611dda00f42ef846302a60a2c4d5409b8012255c0f7809104ca1ba44d886610516026a059c03d0bbe088c05985fc8183143c0a640b38be217a405940bf8012495432b866b186102ee2f58a68817300246c240b58bd202d205bc07f129502d601e85df0be202ce2318a7081372e1c2a4403d807a3f5c04d81ef007a21cc04d803d0166179c11188f8816700fc38880d5003600340f78ff52651026e10c803d951e078c01e828b01361a5c10a81ef035e26bc11580b5151e16d40598a63092229341dc8a8709c217ec36f869f197d02d610a81ef11ee26bc54785b50166298c00d8955045606c454380b5148202dc52684910d2d02de27083b91cc102d610a81ef11ee2a1c270801b12aa06c44d7822b151e16d401e80b314c6125c8d18a4d11120ee40728722807b00f411188f6807b280c00d8955007a085405b81ee8167026c2478215111202cc006822311ee07bc05a8a03016f05d454340b5851602ce11188f703de06c44d7848d1482091c87880af8726197204dc01b12a9024e02281c2811b070c065408b9c76391c2358d5480f3067c7768152802b09f400485df00f21ccc7f68f9d22ee088c818801b0bb216642838f990a0a050c00a82df09361fe404681a50176026c18381dd084601140008405015e0be404b886b0116024c4384079a2ee088c818801b0bb216642838f990a0a050c00a82df09361fe403c812a815f0a147a3844d1149026e04d85dc802b005475e928311e2499a051c0a3014a130a054d25d0649025e58982d7106a0a042f38b12812708ac1608d53115d022e17082e68113002474b4087833e2d5c48c813b02a501f67718369047501e679c87310a1901de276926280eb179c0694047851603dc023849b00f201dc01f87110d5e19640068433034a3bb403a8a0714122b6473f407580ee003401f87110cb210cc0d28eed008e01e400286af0b9603cc2f68a1314321b742fe4047839a01f484881b509d201d403c800500ee003401f87110cb23bb44fe824b0b8a1abc06a85cb049a09542ca8229008e0f342f68943008a412443e846709760ab472383d9142101f603b824b000a051a03cc00500ee092c0a38077001a00fc388865909d204e40d28eed00f217140da8337238e169203cc03f0e221b2c24b878b0f2240ac3c38dbb094e1e5a03bc079230201dc03cc005003501de022911a80eb06f488f8432807f172c01f9155007e214c2f680d5001a124403a92250f82175203ac27f0a35) (ReplayFast.packedGroup 6 0x5ce2f580ec827f09b424b91788197122c09f40038006032a0b8c00326090276001809c8053000c014409b8006026a043c003010d05be0018ade82db000c4c5408d8006023200bc003002d01ce001807280b7000c02d416b80060752087c003021d0596001816482d3000c1784101800604020b3c00303b50146001805082c7000c387416180060a020aec00308f9055e0018b2282ab000c8a9414f80063bba0a6c0032641052e0018a14828f000c1ac4145800615ea09fc00303fd04ee00186948273000c5cd41318006420a095c00311bd049e001876a824b000c3ef41238006216208fc0030879047600189c88233000c50d411580062a62088c003156d0436001888e8213000c4df410780062412082c003124d040e001892a81ff000c5c240f980062aea07bc003146d03d60018b1c81e3000c5af40ed800627ea06fc00315e103760018a0a8163000c47440a3800628ca041c003134101f600188e280eb000c4fb4071800621ea035c003119d014e001890a809f000c46d40478006228a015c02b0446213a015cecd005600fe244800a8057000c01f89831246011c01481b1005628c4029804f118e04f47704053800600fc041404f892a3b3201fc01b005600fc0018053009e1e0c5c188431ee620342e2827f038a17ac189848916ad014e001804f0052227400d802b1246210c140809d1a4e27cc76686df09de3e047468489093e0c2a027c003006a006c421804f013a27cc0c28f72809f006c0158005007f2d3c766402b800600fc11c802b109a2d5a023c00300560a1c5ab403f800600ac5ab82870006468c014898300562d5c2498ab30922000c5748bc900c100ae00185eb170500960228ce0804300940c29142803f1204072885a800700ac023801f004200fc388865900d600240018433034a01d2001c4970005011e3c1800280570a2c010c01f0b96163c001849900d6000c0158497086600847f8804703e630d2023c2d10a0a012407882d88043000c245806b000600ac24b843305a2008428291b5004d008603580030056125c21982d101be06dc458823907821d0c840401389a2064c64a40038bce007c2e5915500d6011c010801f000641241568b0b06e600242e580f700261c442f790f50d5e39fc5844047808e008400f806b0b96455424d80ec808f011c010801f00d610cc85f8fe904463f742f7815303460dcc2e58d3524ba20747664047803e172c2c7801f0b96455400f8137004201ac1b980090b06000c076830d044a10cc446849d0f7a03740c290d3109201c41c08ca319d63f6c701807d1c09008600f85cb22aa007c03583730012011c00d820d046e3aa400280631d7e0a2c07b828f1c121d2401a8653024a02d40c28c0f093a008405184b6808f00fc3888659003e0024023804f24aa0a2c029404f808e01ac00f83730012013c07a80b5016103d601f87110cb2002421981a5051601d62f78078809f088c01f87110cb20024145849b08660694776804e808f007c8c040279f3213b4245827a803f124c244806b0866069402285cb0016009c2ba81b5008e124403a82a900d612542ba85e700d601141b980090b9617b4427915b003e27e41dc803d0ebe13442718fd880eb1244004837301ee12542ba80450401011e03580270aea002c21981a50bce01142e5803f0e22072c07a8047182a01d487e89832082265203ac03f0e2219640048eed0bda01d207ac06b0866009c0d2806b047e00fc38886590aea179c02280090b9612542f6911522b647bc4664027892a179c0358433034a01142e58027007e1c442f68c450abe213c32688cd00fe083c0fc8075851628d2013c5e700d610cc02280090bda27e40138fd9217e04fa013c5e700d601141b984330abe002c2f688cd188a01fc2e5884f06a2223403a802706c232ca03ac00b0bce01ac02283730012172c2f68c45109e23344fc835100fe01d434d9183055a03d401e801b0056007a07ac21b196501d6910806b06e600242e5865b0e2645a42ea90fd01ee134400d406b820601d407c80ff0bce22fc48f8b6d01ea1224005849300d62abc44691431cee0d441b0879f192e28aa081c0ff01ea070c03540ff80ea088c78440f9892a03d62e580751b1103b605a800281c3011401740df837e083206ad017000d01d60d080750f0621cc06a803f0e221b8407080ed065a069406f40ed893201d206fc65901bd03ae245800a80eb21cc0758075007e1c4437080d501c2172c0768bb9034a0c5419640ed80ea038462240eb80ea2d9a070c0e100eb088c03a40e18b961e02059c447001501d62f38075124a01d4439803f0e221b8406a84f5020e038400d8f731d52069440a8501055a2ddc059812321850386439807501aa003401f87111fea260a03ac873007e1c4437080d509ea32fc0d28f7300e9037e7f7826e816302c401e40db856600f2065c70f0d2a266407281c71791031606285068193117c2ef40c79cba4782014cd89092a03240148a29117a032c56d80df001604f400480c6819300a4416898d0036032413f89e9013a036617e801b089e1d4414840c9931a03244f48ea901c6037c52d8b0d001600240148a290f0643ac56d88bd1f4e04f46a48e8309763f34366849308861ac45568c590f9a0db46a340c981be296c005898d005228a43c18adb0ce6227445e409d84c2))) (q (q (ReplayFast.packedGroup 6 0xab42fd84e309c20584014849302ba036c00991c880870a2c00885e90206160c2f480ed013245542c1894b0926019a020c04701bd004602082390086004489c8225049100460218041047202848aa803f232a39a473c802300de004496d40438082013c8aa80990012124c0338043027215e4652404f808208e4050801b009e016c032ce691af222da02dc23904b205840148bc31a4e1ba432a80c910be08e46bc8e79051a4b6c02587b3082d013e11c803d008a02d40e280391cf205240c24041807a013c4079105222a33840018493007e45ec0a6927d0d661a740209182807b449401e802900b6034c89280ef007a01943c181c280cb44943c1803d0052124403280b88117060c988818f0306067c1778d6280ef2f0c20b806510be063c3d8406599c245540d8804984462f0a020c351005500f68928b7b00822c5c22282db007a170c02d8491250603ac02483bf1cca046a01ec04100b6124494182db01d6012428191f5025a016c248928305b603ac89284970092044c08b8065252203ac07992db250610840b0850323ea069416d83d1014a399c18c85391cf600240e680870a3e00ac09f808b03ce061c01e8e2680cb102c73381bc80934244283842109da152c72c91411cce045c0de404180820fa4024850b01ce168427680651fe2394a032d2271049012603280cf07d2010402485050b424bfc680406580b60f9472c83e90a09008e0118e7b051a4b6a02dc0fb00ca016c7dd8fb500ee32f2032c06508820efc04f9019133605fc24880eb227206f2064c1ad1785027e3c1912502c2010401491bb0922026e04f85eb04ca4c42032c491060101360048254808317042ff91890736010404d851b01d60a3c0de4041808203f402640419fda01040e1806501d612642e383bf05161e940a88f85083603441f18b1680cb125c020849900ca40f497c8b1680cb1264248885f09220324014806503623382064c0411785019624b804101d60324145800d00ca31ea064c00d027a34e2026c5c700820efc11b801b1a4a013412e40c583923a1a05dc00302ee00fa05bc4e302c102c601c80f2815b0d4400b407180e204da050cbb3024d027e13280ec812b468c038c4950b1d001e80b8071000d024e1108095198a027c05692510125025604781bb10ca0694049849300063e04248803f014202c404a810081630694115809504a5028624f803f0926027c2bc81610516077401581b9027205748b083510772371c0e88108812b04e401581610cba1bcc04a409f81263e040b0802b09c61244249849f096606cc09581390e16057204ac78d02b9024e0b081cd011e124c24a8003027215e4248803f012607ac432409399e200ac125924f036a38fc1a8815c811f4bb400481390129020e081802f0926020c05b80f880e30264033ca7d00fe0572032c0b100fe0372023c08301ca01aa001c047028a124c23084910192000c004849521ee038c09781351f0e101406b8fb6808f12440a280c90006027c24a90f701c605f4249804703da01c404781fb0126456a023c00309220514064822322b5000e24a814503de032424881f300060a2c023880f02c6124c086810f22d200fc32b8e8d1f02127c0f84047828a032424a81f303de039409380bb008e05fc050811f00ce02b2023c495028a07bc0f980c90006039405d8127008e1184071812d00ce019408f80ad02f63b44062807b03f5047e1cf8a6a817703240ed40a183e605140f78003008e0a2c071817f014204847ce80231f32075c3be40a182fe118407184c707da10440898fb718c62e240ad8c5d023e1b1430d40478926118424a80e31db2023c81e812d1f02027c050803f017610440df4003828a0024249846103de011c001407182f63e02023c49501c604bc1848f850809000e2488495028a03240f98009092611840f78163101e043403881ab0332195c74680030a36011c04c8309076e01147c081c3093e35fc01f8c7b06d211b2001c495028a03240f7849103e6043c0b1880f00e2066432b866b000638a20f9c14501c605f20f7c1450192038c0f7886502fb3aa47508461052205f409741f19bce00aa0f7c0e5028a03241118491092a4b240a74145892220d40f781f101ca05148ad41f1803620d40a2911483df125441a8099028b006c02288350446070c248807b0012124c16e81451af907b688281ab020d079e61388851769079601481af10ca01ea0f1c1cd01a627920f0cccd01e2128407a41df81b643d20a6c045005212440a641db90ca013c407849322f64454022802909b600fc2488423220a053485e86b30d3a460c1a8898283ab0c341d5411f861a047a01ec31f0079074e195803c839f0cbc01e41cd8a8e00f20e5c32900790726175803c838f10c401e41c588d212720dfc469098906f623484c0837311a41af41b588d20d820a8c46902a1002e243800a836712c400541498292002a0d4c48f0015069e1e2800a80f3003403c41a380120942044c5b9011101460068050834300242b4419d801207d20cdc00923890666004925480b7283402d41979b663dca0cac1a51ee601ea0b5d17b02d6406a0c9c01b047209641128ec1205a21220c8c06b23ba346a0c7c2b50079062e7f38566831345fc93e84ff0d6e164c8cd418786a203aa0c1c3a3007905d607c808300c2037a0b8c5eb02e1) (ReplayFast.packedGroup 6 0xa2c05480c11872058200bc0010016001c1118017202e011487a8bc500122f0c0158fdd00a633a200bc0130002069400580070446070c02291a300562f0c00481a12256021a009c00700160094003800b136e0006005801319c2004c0038223000206ac5e140018002126c003800100260024005822321ea217c5e28ce3237e31ec00b8d5902b234e40bc8652802f004402581e10e6a360a000c0130012002c003822300022f0c87a841710be2f1403f8ba28003005c0048013082e00848489279035205846c281d9005604ac0f091610a260002010c0070026105c87a80710012088c01480610572038c01740178012004c00382230022005c6718021016200a487a8417057200be6be82251e5a062a010c00b008d005e004822301c62f0c87a841700c200a405892f920e2217a009c00b000e088c02280030052004c00b8011092a008428d806109263cac01592a9017e0372010c0170016001c02281e50012088c2258493061201cc63d40178056004c0058007008a07940018017262e0edc0148a4f092645ea00bc02b0016001c02281e50012000c12a86570052018424984e102ea0454017822d045603741458f2a8027002c003804503ca002400182230052441408380c30cba1944015849321d24c6c6bf836d0421002e00380130016006c1118f731162096480780290452005c0b4905502c2027429e8109023a01f40d684128017001c00982231786013c7608009000200cc00b804f1d82006c8168a750012000402882231162008444e89591ad63f740158fe30016014e09881f904d1002e0048ddf1a82378c6f08ddb08d607a40058be5067e0f0a028c01b0446013c45880211d82005c0b481a502da05bc01a809d0f5e40b40148959029608c401580c723c2138487a866f07a61b8a027c1a5002e006c1118ea908ee0084027816f234a00a4960822505163b9c0a5902d0056058429e8774809f005c75480e308ee006c11180530032358c686804f076e00a4960805107b5014e8bc80171d52038c23b801b044617ac08180f5009e1ff401492c100a31acc14786e51a4e058481687c6809f006c11184770042065a019c167013a05ca00bc2230022006c01a844f002e02f40318ff0802f006c22782230022090c7f8801704b21da417a80e8802f088c00882431fe2006c22780352286005c2d1859d0ee645d41a640178036227412d8edb01c6113c00b80ab022e04cc3a8817903020cf4019804b034e459c00540338446450c0d2802900563f8c1bf90f50482105a00bc2230486004414840138036001c1118045002e004c1218b4e8027001c00b801b002609845a74017808a088c11c80648027092c02c801b169e124c0038223008a3dcc8a1880d218a3aa4749802b2582000402a818d0fe20654009802905ca005c0298119022a07e415c8dd8802f00ac00380450052000c1db8a4f076e001c02280290056138400d84c704460b947a780f92552005c06e8dd91bb616cc6ee82bb05620e0c0ea86a7006608d43bc40138036011411181250012004c084828b1ee6203401090c50fe204ec6ee849326360b947a78dd906ce376a009c1250036098404e8193169d001e8aa849322aa004c003804f01c245540098007009e006c6a7801104fe2d3a027d2f50125001e00991550006456c87e80070126059401fc03f0772424482481a5055a4282003c04f0b26164408290fd00264554001915b0336197c35a83dd055a125400391c9016e00aa003c88d000d013e08290fd035643f4027822d0456028c1458074809f04448ad90fd22aa000c07f82530cae3a34017810b002200fc05183b90fd217840f8402f876e16cc2fd4013a2aa000c8ad81110052051c009802f21fa055402f402f80264554047801b009e02cc017404f8052004c088915b22aa000c047801b009e21bc35b863b005e04140018011092a028c0af9102802745540478029000603fc088915b00c243f400d804f10de1acc35686f31d1a004c01584e106a23bd46f3404f876e0ee4059810a808701b40cc404183920fea01cc223005b024c8aa4013807e163a008c095005a124c009802d008a00a41458011049600f4001803f00723cac98d80f902d608ac1dc85b50cae016c2fd403980060114014803d007201840834039800600a401e81b1007208ac08482b9031100e601481b1000600f401c8253015e43da01cc2b904a645fc32f86b5019900b6016803d0022010c02081710022092c016803d038a010c87a8039005201ec026865d0cbe1b9435a80cd082d00e60d38011051602a412591b50072404c0d28161009a195c33180888083092c01e810300d6010407c817500fe00a4227803922be0352021c03d21ea00b4008803d0516004c054822b1786217c20b80e5001206ac8b481df03461974884819100521a7437881c701220f840b08167039e1474015402d802200f41458013015208ac025804f008600b48bc81c70012402a016c24b007a02d4014807b21ea217c04d8189005a058415684231589010e115824b01e243cc00c80510b6a0ee480d900b121e197432b86490bf6010c05a802900b71384015404f8496011e0b8804080870ab40428565038e072c0e9802903560674824816680270a2c021807522aa03fc2da803d22b600fc1dc80110456440c0a7824b0056059480d890f0cae)) (q (ReplayFast.packedGroup 5 0x23742528012802f02140698c4c802700042ef8423000a237446c85b3018900460008005002220d40cf4011800e0014883400fa0620002006c001000a0072005cfed0001001e8bb8000800b020400040038bd625c2000c0010922455400084970002088c002803d000601ec0e180070056032c20b800b082a192c075400b981614d2003c00704460014001807b0052012420b8ce10012002c0154007800a000c11181c300f6001c006800e8017002c8958199045a07e432e81f700861bcc1b58c9a801f000424c8417000600a4002822301a601ec007818f0a021ba403b866103060a2c03c400f800a088c0018029000e0024069800f082d001e24c80008007000c000822321224a9401e8e77000a03cc824903d09d2050c0e08589004215dc8e580eb03c21cd4003400f811601da001c0390005001e003802b193202b46584003800a000c00780168007001400180110002004c00d82d105b6141c276822503b201a43e440178022000c00080050026006c16880f305b63e6465a8f0d004200440018013002d008601180ea802f000424b9283008a03ac0158001007a005a00dc001092e46d49418045007a143428280eb1cee1264013802b002f06d40f087351c7a02b46f5401382c200048e981cc80232dec0004003811e00a40098011000a0004111807b02c200a426f84fb0dd219848dd804d0006026a006c00108b6125c006822309220c240038c7a8023003400280010446070c03d816100520044248845b0026360401484df000a088c03d84fb0dd2198400681c3051635fc2698078802714f40b0401190660232002c783000300040108013004a048c002854d0052005c00d803501c2118405e40058026009400280ed0042006c04e802d00220362016c013004200042c18036800b00940108103005e00b4009801b0002160c0028138805f004c7b980250012006c01080010b06473c0178005036e0a2c2bf820302623792017c021004a040c016c029051603dc430802a8027004c8898000804300042f48001005a00842c1915501be03e4009886525ea00a4000854d0036000c01786f7005500be1dc83b7016603d2016c0010b0600b2012c5e90001008600085830f01004e009801789b20002009c0010bd2004c24980f8802700042c185e90042005c0ab801100260264012800d010603b2012c0010b06008453e80130132000c0d5920f00ad008600085e90006092c2c18093092605d48ad8029001200fa00bc0090002160c8aa801301760262009c0010b060c52005d311017e054a003cbc310be01fc20b40018016001c11180010386005c00382230016000400780450026) (q (ReplayFast.packedGroup 4 0x4001800d000a005441a800b122d000e00080170022002400388351fda004c00185df0846050404b800b00323fe480d4017801a004c0ee400f80023fb400a8282801717c40008011000a005441a80070016197c35a87fd22b1002e000800d0022001400a801303ba006c00090311fda004c00580030bbe108c3fe83b70d5a1ae400b89f913da003c2528040802f002495d801c8023000400b8005106a002c008856b000a005c2f880118002005441a8010803b050446040178002001400a8007106a005c001401b8026001c5708003018226f200bc0e522b1004600582cd002100160008009106a40c47f680130016000c003801b0e6600c40028017039a078c04b88b915ae01745a140058002000c00488351fda001400381ab03fa0a84240801d0a66029c14588e0803b000c0028007003d006e00080092062000c06981af002f0004002803103863612009d029000100460058003000e2bbc07288cc801f16c42d980968017000400580090061002e000800b001b1ccc000400b801620d409b8f8a801700043998223002a40a40ee800503861f2400087330446003c2ef90590252209c8d18290800700040018005001a005401d898e800700040028835033e0034814800f0022088c00080850016177c2118005000639fc35986e5002e) (ReplayFast.packedGroup 0 0x1106a3fb4002800d0006001c00789c4800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30505 : (runProg 6 (evenMask 217) (s30505,get4 s30505 0) p30505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h92 h96 h104 h110 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u95 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96) u128 128)
  have u87 := (R u95 (R u88 (R u71 Z1163 71) 88) 95)
  have u24 := (R u88 Z1182 88)
  have u31 := (R u95 Z1553 95)
  have good : Claims4 f s30505 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4636 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5526,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2220,(R Z6858 u104 104),Z2220,Z2220⟩,⟨Z3351,(R Z7756 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z268,Z4993,Z268,Z268⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5700,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u110 Z2330 110),(R Z6954 u104 104),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3641⟩,⟨⟨Z486,Z5270,Z486,Z486⟩,⟨Z1808,Z5797,Z1808,Z1808⟩,⟨(R (R Z2586 u54 54) u58 58),Z7220,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3830⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z5398,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1977,(R (R Z5870 u117 117) u127 127),Z1977,Z1977⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7527 u92 92),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4671 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z5565 u127 127),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z2241,(R Z6877 u104 104),Z2241,Z2241⟩,⟨Z3413,(R Z7817 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z322 71),Z5026,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1695 65),(R Z5731 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2402,(R Z6998 u92 92),Z2402,Z2402⟩,Z3679⟩,⟨⟨Z545,Z5305,Z545,Z545⟩,⟨Z1828,Z5818,Z1828,Z1828⟩,⟨Z2638,(R Z7292 u116 116),Z2638,Z2638⟩,Z3880⟩,⟨⟨(R u65 Z854 65),(R Z5417 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2024 u104 104),(R Z6749 u80 80),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2962 121),(R Z7589 u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4486⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4715 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1276 121),Z5661,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2270,Z6897,Z2270,Z2270⟩,⟨Z3471,(R (R Z7844 u104 104) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z5048,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1738,Z5759,Z1738,Z1738⟩,⟨(R Z2451 u127 127),(R Z7058 u92 92),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3726⟩,⟨⟨Z621,Z5333,Z621,Z621⟩,⟨Z1859,(R Z5837 u127 127),Z1859,Z1859⟩,⟨(R u20 Z2673 20),(R Z7333 u92 92),(R u20 Z2673 20),(R u20 Z2673 20)⟩,(R Z4120 u127 127)⟩,⟨⟨(R Z911 u84 84),(R Z5472 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u121 Z2117 121),(R (R Z6791 u80 80) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z7615,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4530⟩⟩,⟨⟨⟨Z141,Z4931,Z141,Z141⟩,⟨Z1341,Z5680,Z1341,Z1341⟩,⟨(R u76 Z2286 76),(R Z6927 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3570⟩,⟨⟨Z436,Z5216,Z436,Z436⟩,⟨Z1761,Z5780,Z1761,Z1761⟩,⟨(R u57 Z2512 57),(R Z7081 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3776⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5374,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1922 u117 117),(R Z5853 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7421 u80 80) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4292⟩,⟨⟨(R u20 Z973 20),Z5492,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u110 Z2169 110),(R Z6816 u116 116),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u64 Z3217 64),(R Z7649 u92 92),(R u64 Z3217 64),(R u64 Z3217 64)⟩,(R Z4586 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4646 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,Z5533,Z1082,Z1082⟩,⟨Z2226,Z6862,Z2226,Z2226⟩,⟨Z3359,(R (R Z7764 u92 92) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z294,Z5000,Z294,Z294⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5704 u117 117) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6958,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3647⟩,⟨⟨(R Z515 u12 12),Z5279,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1816,(R Z5801 u127 127),Z1816,Z1816⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7255 u92 92) u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3840⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5402 u127 127),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u7 Z1987 7),Z6715,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z7541 u104 104),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,Z4384⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4686,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1235,Z5575,Z1235,Z1235⟩,⟨Z2245,(R Z6883 u116 116),Z2245,Z2245⟩,⟨Z3424,Z7822,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z329 71),Z5034,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1703 65),Z5736,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2422,Z7012,Z2422,Z2422⟩,Z3692⟩,⟨⟨(R u76 Z587 76),(R Z5311 u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1832,(R Z5822 u127 127),Z1832,Z1832⟩,⟨Z2658,(R (R Z7297 u80 80) u92 92),Z2658,Z2658⟩,Z4080⟩,⟨⟨Z873,Z5446,Z873,Z873⟩,⟨Z2047,Z6757,Z2047,Z2047⟩,⟨(R u57 Z3019 57),(R Z7593 u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1282,Z5666,Z1282,Z1282⟩,⟨Z2274,Z6909,Z2274,Z2274⟩,Z3512⟩,⟨⟨(R u1 Z395 1),(R (R Z5053 u117 117) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1744,(R Z5767 u127 127),Z1744,Z1744⟩,⟨Z2459,(R Z7063 u104 104),Z2459,Z2459⟩,Z3733⟩,⟨⟨Z644,Z5352,Z644,Z644⟩,⟨(R Z1868 u116 116),Z5841,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2677,(R Z7359 u92 92),Z2677,Z2677⟩,Z4235⟩,⟨⟨Z915,Z5479,Z915,Z915⟩,⟨(R u121 Z2125 121),Z6799,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3069 u127 127),(R Z7623 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4946,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u95 Z1379 95),Z5688,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2295,(R Z6934 u80 80),Z2295,Z2295⟩,Z3585⟩,⟨⟨(R Z462 u12 12),Z5233,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1765,(R Z5784 u117 117),Z1765,Z1765⟩,⟨(R u121 Z2535 121),(R Z7108 u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3783⟩,⟨⟨Z705,(R Z5381 u127 127),Z705,Z705⟩,⟨Z1928,(R Z5857 u117 117),Z1928,Z1928⟩,⟨Z2825,(R (R Z7472 u80 80) u116 116),Z2825,Z2825⟩,Z4306⟩,⟨⟨(R u20 Z980 20),Z5497,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u110 Z2180 110),(R Z6824 u104 104),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7682,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5543,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2233,Z6866,Z2233,Z2233⟩,⟨Z3376,(R (R Z7768 u92 92) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z298,(R Z5011 u127 127),Z298,Z298⟩,⟨(R (R u95 (R Z1605 u87 87) 95) u127 127),Z5710,(R (R u95 (R Z1605 u87 87) 95) u127 127),(R (R u95 (R Z1605 u87 87) 95) u127 127)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z6969 u116 116),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3661⟩,⟨⟨(R u76 Z522 76),Z5290,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1820,Z5809,Z1820,Z1820⟩,⟨Z2619,(R Z7273 u104 104),Z2619,Z2619⟩,Z3859⟩,⟨⟨(R u1 Z823 1),Z5409,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),Z6723,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z7554,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4692 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1248 57),(R Z5582 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,Z6887,Z2253,Z2253⟩,⟨Z3441,(R Z7828 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z335 7),(R Z5038 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1720,Z5745,Z1720,Z1720⟩,⟨Z2429,Z7024,Z2429,Z2429⟩,Z3710⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5318,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1836,(R Z5827 u127 127),Z1836,Z1836⟩,⟨(R Z2663 u116 116),(R (R Z7302 u80 80) u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4100⟩,⟨⟨Z882,(R Z5453 u127 127),Z882,Z882⟩,⟨Z2054,Z6766,Z2054,Z2054⟩,⟨(R u57 Z3029 57),Z7605,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4508⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4727 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1312 u58 58),Z5672,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u76 Z2278 76),(R Z6915 u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3531⟩,⟨⟨(R u65 Z418 65),Z5194,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1752,Z5771,Z1752,Z1752⟩,⟨(R u64 Z2464 64),(R Z7069 u80 80),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3739⟩,⟨⟨Z650,Z5356,Z650,Z650⟩,⟨Z1879,Z5845,Z1879,Z1879⟩,⟨(R u20 Z2681 20),(R Z7388 u104 104),(R u20 Z2681 20),(R u20 Z2681 20)⟩,(R Z4250 u127 127)⟩,⟨⟨(R u20 Z926 20),Z5483,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2136,Z6805,Z2136,Z2136⟩,⟨(R u64 Z3089 64),(R Z7628 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩,Z4564⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4961,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1391 u92 92),(R Z5692 u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6940 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3594⟩,⟨⟨Z476,Z5251,Z476,Z476⟩,⟨Z1790,(R Z5788 u127 127),Z1790,Z1790⟩,⟨(R u121 Z2548 121),(R Z7172 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3789⟩,⟨⟨(R u7 Z716 7),(R Z5389 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5861 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2830,(R (R Z7488 u80 80) u116 116),Z2830,Z2830⟩,(R Z4312 u127 127)⟩,⟨⟨(R u20 Z990 20),(R Z5502 u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2196,(R Z6841 u92 92),Z2196,Z2196⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z7743 u92 92) u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4666,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5556,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2237,(R Z6872 u116 116),Z2237,Z2237⟩,⟨Z3385,Z7804,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z316 7),Z5019,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u1 Z1672 1),Z5723,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6979,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3671⟩,⟨⟨(R u76 Z529 76),Z5296,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1824,Z5814,Z1824,Z1824⟩,⟨Z2632,(R Z7281 u116 116),Z2632,Z2632⟩,Z3864⟩,⟨⟨(R u65 Z847 65),(R Z5413 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2019 71),(R Z6729 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R Z7564 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4704,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1268 121),Z5654,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2264 u12 12),Z6893,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3456,(R (R Z7835 u104 104) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z341 7),Z5042,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1729,(R Z5751 u127 127),Z1729,Z1729⟩,⟨Z2440,(R Z7036 u116 116),Z2440,Z2440⟩,Z3716⟩,⟨⟨Z602,Z5322,Z602,Z602⟩,⟨Z1842,(R Z5833 u117 117),Z1842,Z1842⟩,⟨Z2668,(R Z7310 u92 92),Z2668,Z2668⟩,Z4114⟩,⟨⟨Z907,Z5465,Z907,Z907⟩,⟨(R u57 Z2089 57),(R (R Z6783 u80 80) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z7610 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4514⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4732 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5676 u117 117),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2282,(R Z6922 u92 92),Z2282,Z2282⟩,Z3564⟩,⟨⟨(R u65 Z427 65),Z5203,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1757,Z5776,Z1757,Z1757⟩,⟨(R u110 Z2481 110),(R Z7075 u80 80),(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3754⟩,⟨⟨Z654,Z5363,Z654,Z654⟩,⟨Z1897,(R (R Z5849 u117 117) u127 127),Z1897,Z1897⟩,⟨(R u20 Z2685 20),(R (R Z7401 u80 80) u92 92),(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z4275⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5488,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6811,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R Z7644 u92 92),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,Z4580⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4976,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1409 20),Z5696,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u110 Z2323 110),Z6947,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3620⟩,⟨⟨(R u76 Z480 76),(R Z5257 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1796,Z5793,Z1796,Z1796⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7201 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5394,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1957,Z5866,Z1957,Z1957⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7500,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4342⟩,⟨⟨Z1032,(R Z5507 u127 127),Z1032,Z1032⟩,⟨Z2209,(R (R Z6846 u92 92) u116 116),Z2209,Z2209⟩,⟨Z3321,(R Z7751 u92 92),Z3321,Z3321⟩,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4640,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1074 u117 117),Z5530,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2222,Z6859,Z2222,Z2222⟩,⟨Z3352,(R (R Z7757 u92 92) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z269,Z4996,Z269,Z269⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5701 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2332,Z6955,Z2332,Z2332⟩,Z3642⟩,⟨⟨Z491,Z5271,Z491,Z491⟩,⟨Z1813,(R Z5798 u117 117),Z1813,Z1813⟩,⟨Z2596,Z7223,Z2596,Z2596⟩,Z3833⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5399 u117 117),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u7 Z1981 7),(R (R Z5871 u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,(R Z7528 u92 92),Z2878,Z2878⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4672 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 (R u88 Z1223 88) 96),Z5567,(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2242,Z6878,Z2242,Z2242⟩,⟨Z3415,(R Z7818 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z324 71),Z5027,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1698 65),Z5732,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2404,(R (R Z6999 u92 92) u116 116),Z2404,Z2404⟩,Z3689⟩,⟨⟨(R u76 Z574 76),(R Z5308 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1829,(R Z5819 u117 117),Z1829,Z1829⟩,⟨Z2651,(R Z7293 u80 80),Z2651,Z2651⟩,Z3881⟩,⟨⟨(R u65 Z856 65),Z5424,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2041,Z6751,Z2041,Z2041⟩,⟨(R u121 Z2963 121),(R Z7590 u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4487⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4716 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1277 121),(R Z5662 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2271,Z6898,Z2271,Z2271⟩,⟨Z3472,(R (R Z7846 u104 104) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z387,Z5049,Z387,Z387⟩,⟨Z1739,(R Z5760 u127 127),Z1739,Z1739⟩,⟨(R Z2452 u127 127),Z7060,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3727⟩,⟨⟨Z625,Z5337,Z625,Z625⟩,⟨(R (R Z1865 u104 104) u116 116),Z5838,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2674,Z7337,Z2674,Z2674⟩,Z4208⟩,⟨⟨(R Z912 u84 84),Z5473,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u121 Z2119 121),Z6793,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),(R Z7616 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4546⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4935,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1349,Z5685,Z1349,Z1349⟩,⟨(R u76 Z2287 76),Z6928,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3572⟩,⟨⟨Z440,Z5220,Z440,Z440⟩,⟨Z1762,Z5781,Z1762,Z1762⟩,⟨(R u57 Z2518 57),(R Z7085 u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3778⟩,⟨⟨Z683,Z5375,Z683,Z683⟩,⟨(R Z1923 u117 117),Z5854,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7450 u80 80) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4295⟩,⟨⟨(R u20 Z974 20),(R Z5493 u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u110 Z2173 110),Z6817,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u64 Z3219 64),(R (R Z7650 u92 92) u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩,(R Z4587 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4647 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5540,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2228,Z6863,Z2228,Z2228⟩,⟨Z3372,(R Z7765 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z295,(R Z5001 u127 127),Z295,Z295⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5705,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z6961 u92 92),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3653⟩,⟨⟨(R Z517 u12 12),Z5283,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1817,Z5804,Z1817,Z1817⟩,⟨(R (R Z2611 u118 118) u122 122),Z7265,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3841⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5405,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u7 Z1990 7),(R Z6716 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z7542,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4388⟩⟩,⟨⟨⟨Z35,Z4687,Z35,Z35⟩,⟨(R u57 Z1239 57),(R Z5576 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2247,Z6884,Z2247,Z2247⟩,⟨Z3425,(R Z7823 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z331 71),(R Z5035 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1704 65),(R Z5737 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2423,(R Z7020 u116 116),Z2423,Z2423⟩,Z3696⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5312 u127 127),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1833,Z5823,Z1833,Z1833⟩,⟨(R Z2660 u116 116),(R Z7299 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4087⟩,⟨⟨(R u20 Z875 20),Z5447,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2051,(R Z6759 u104 104),Z2051,Z2051⟩,⟨(R u57 Z3020 57),(R Z7594 u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4723,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1288,(R Z5668 u117 117),Z1288,Z1288⟩,⟨(R u76 Z2275 76),Z6911,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3527⟩,⟨⟨(R u1 Z396 1),Z5054,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1746,Z5768,Z1746,Z1746⟩,⟨Z2461,Z7064,Z2461,Z2461⟩,Z3735⟩,⟨⟨Z646,Z5353,Z646,Z646⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5842 u127 127),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2678,(R (R Z7360 u92 92) u116 116),Z2678,Z2678⟩,Z4236⟩,⟨⟨(R Z916 u84 84),(R Z5480 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u121 Z2126 121),(R Z6801 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,(R Z7624 u104 104),Z3071,Z3071⟩,Z4555⟩⟩,⟨⟨⟨Z194,Z4947,Z194,Z194⟩,⟨(R u95 Z1384 95),(R Z5689 u117 117),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2310,(R (R Z6936 u80 80) u92 92),Z2310,Z2310⟩,Z3589⟩,⟨⟨(R u76 Z469 76),(R Z5234 u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1773,(R (R Z5785 u117 117) u127 127),Z1773,Z1773⟩,⟨(R u121 Z2541 121),(R (R Z7135 u92 92) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3784⟩,⟨⟨(R u7 Z707 7),Z5382,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1931,(R Z5858 u117 117),Z1931,Z1931⟩,⟨Z2826,(R (R Z7477 u80 80) u116 116),Z2826,Z2826⟩,Z4308⟩,⟨⟨(R u20 Z984 20),(R Z5498 u127 127),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z2186 u122 122),(R Z6827 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7685 u116 116),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,Z4595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4654,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1103 88),Z5548,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2234,(R Z6867 u116 116),Z2234,Z2234⟩,⟨Z3380,(R Z7798 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z305 7),Z5012,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1659,Z5715,Z1659,Z1659⟩,⟨(R u126 (R u110 Z2388 110) 126),Z6970,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3663⟩,⟨⟨(R u76 Z523 76),(R Z5291 u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1821,(R Z5810 u127 127),Z1821,Z1821⟩,⟨Z2620,Z7275,Z2620,Z2620⟩,Z3860⟩,⟨⟨(R u65 Z840 65),Z5410,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),Z6724,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),(R Z7555 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4414⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4696 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1250 57),Z5584,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2254,Z6888,Z2254,Z2254⟩,⟨Z3443,(R Z7830 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z336 7),Z5039,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1723,(R Z5748 u117 117),Z1723,Z1723⟩,⟨Z2432,(R Z7025 u116 116),Z2432,Z2432⟩,Z3712⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z5319,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1837,Z5829,Z1837,Z1837⟩,⟨(R Z2664 u116 116),(R Z7303 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4103⟩,⟨⟨Z895,Z5457,Z895,Z895⟩,⟨Z2055,Z6772,Z2055,Z2055⟩,⟨(R u57 Z3030 57),(R Z7607 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4728 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5673,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2279,Z6918,Z2279,Z2279⟩,Z3533⟩,⟨⟨(R u65 Z421 65),Z5196,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1753,Z5772,Z1753,Z1753⟩,⟨(R u64 Z2471 64),(R Z7070 u80 80),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3741⟩,⟨⟨Z651,Z5357,Z651,Z651⟩,⟨Z1893,(R Z5846 u127 127),Z1893,Z1893⟩,⟨(R u20 Z2682 20),(R (R Z7390 u104 104) u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R Z4252 u127 127)⟩,⟨⟨Z943,Z5485,Z943,Z943⟩,⟨Z2138,Z6806,Z2138,Z2138⟩,⟨(R u64 Z3090 64),(R Z7630 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩,Z4566⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4963,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1396 20),Z5693,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6941 u80 80) u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3595⟩,⟨⟨(R u76 Z477 76),Z5252,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1792,Z5789,Z1792,Z1792⟩,⟨(R Z2556 u117 117),(R Z7186 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3801⟩,⟨⟨(R u7 Z720 7),Z5390,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5862 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2832,(R Z7491 u92 92),Z2832,Z2832⟩,Z4314⟩,⟨⟨(R (R u20 Z992 20) u24 24),(R Z5504 u117 117),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2198,(R (R Z6843 u92 92) u104 104),Z2198,Z2198⟩,⟨Z3317,(R (R Z7746 u92 92) u116 116),Z3317,Z3317⟩,(R Z4618 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4667,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1141 7),Z5557,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2238,(R Z6874 u104 104),Z2238,Z2238⟩,⟨Z3386,(R Z7808 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z317 7),(R Z5020 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1689 65),(R Z5724 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z6993 u92 92),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3674⟩,⟨⟨Z532,(R Z5297 u127 127),Z532,Z532⟩,⟨Z1825,(R Z5815 u127 127),Z1825,Z1825⟩,⟨Z2634,(R (R Z7285 u104 104) u116 116),Z2634,Z2634⟩,Z3866⟩,⟨⟨(R u65 Z849 65),(R (R Z5414 u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2021 71),Z6732,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),(R Z7566 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4472⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4706 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1270 121),Z5656,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2266 u12 12),Z6894,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3458,(R Z7838 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z343 7),Z5044,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1732,(R Z5752 u127 127),Z1732,Z1732⟩,⟨(R Z2448 u127 127),Z7054,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3719⟩,⟨⟨Z605,Z5324,Z605,Z605⟩,⟨Z1846,(R (R Z5834 u117 117) u127 127),Z1846,Z1846⟩,⟨Z2669,(R Z7322 u92 92),Z2669,Z2669⟩,Z4116⟩,⟨⟨Z908,Z5466,Z908,Z908⟩,⟨(R u57 Z2095 57),(R Z6785 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),Z7612,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4519⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4921,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5677,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u76 Z2283 76),Z6924,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3566⟩,⟨⟨(R u65 Z428 65),Z5206,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1758,Z5777,Z1758,Z1758⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z7076 u80 80),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3757⟩,⟨⟨Z657,Z5366,Z657,Z657⟩,⟨Z1919,Z5850,Z1919,Z1919⟩,⟨(R u20 Z2686 20),(R Z7403 u80 80),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z4278⟩,⟨⟨(R Z967 u84 84),Z5489,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6812,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z7646 u92 92),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4977,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1417 u12 12) u32 32),(R Z5697 u127 127),(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨(R u110 Z2325 110),(R Z6949 u92 92),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3632⟩,⟨⟨(R u76 Z481 76),Z5261,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1797,Z5794,Z1797,Z1797⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7205 u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3808⟩,⟨⟨(R u71 Z746 71),Z5395,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u110 Z1959 110),(R Z5867 u127 127),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z7502 u92 92),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,Z4343⟩,⟨⟨Z1038,(R Z5508 u127 127),Z1038,Z1038⟩,⟨Z2210,(R Z6847 u92 92),Z2210,Z2210⟩,⟨Z3323,(R (R Z7752 u92 92) u116 116),Z3323,Z3323⟩,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4643,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5531 u127 127),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2223,Z6860,Z2223,Z2223⟩,⟨Z3353,(R (R (R Z7761 u92 92) u104 104) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z270,(R Z4998 u117 117),Z270,Z270⟩,⟨(R u95 Z1485 95),(R Z5702 u117 117),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2336,Z6956,Z2336,Z2336⟩,Z3644⟩,⟨⟨Z493,Z5275,Z493,Z493⟩,⟨Z1814,Z5799,Z1814,Z1814⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7225 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3835⟩,⟨⟨(R Z780 u12 12),Z5400,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1984 7),(R Z5872 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2884,(R (R Z7529 u92 92) u116 116),Z2884,Z2884⟩,Z4376⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4676,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5570,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2243,(R Z6879 u116 116),Z2243,Z2243⟩,⟨Z3420,Z7820,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z326 71),(R Z5028 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1700 65),(R Z5734 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2407,(R Z7000 u92 92),Z2407,Z2407⟩,Z3690⟩,⟨⟨(R u76 Z576 76),(R (R Z5309 u117 117) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1830,Z5820,Z1830,Z1830⟩,⟨Z2652,(R Z7294 u80 80),Z2652,Z2652⟩,Z4068⟩,⟨⟨Z864,Z5429,Z864,Z864⟩,⟨Z2042,(R Z6754 u92 92),Z2042,Z2042⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7591 u92 92),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4488⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4719 u117 117) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1279 121),Z5663,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2272 76),(R Z6899 u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3475,(R (R Z7848 u104 104) u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z389 1),(R Z5050 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1740,Z5761,Z1740,Z1740⟩,⟨(R Z2453 u127 127),Z7061,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3729⟩,⟨⟨Z626,Z5338,Z626,Z626⟩,⟨(R Z1866 u104 104),(R Z5839 u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u20 Z2675 20),(R Z7354 u92 92),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z4224⟩,⟨⟨(R Z913 u84 84),Z5474,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2121 121),(R Z6796 u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),(R Z7621 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4548⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4936 u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1363 u31 31),(R Z5686 u127 127),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u76 Z2288 76),(R Z6932 u80 80),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3581⟩,⟨⟨Z459,(R Z5221 u127 127),Z459,Z459⟩,⟨Z1763,(R Z5782 u127 127),Z1763,Z1763⟩,⟨(R u57 Z2522 57),(R Z7097 u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3780⟩,⟨⟨(R u110 Z685 110),Z5376,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1924,Z5855,Z1924,Z1924⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z7451 u80 80) u92 92) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4296⟩,⟨⟨(R u20 Z978 20),Z5494,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u110 Z2175 110),(R Z6819 u92 92),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R (R Z3237 u31 31) u61 61),(R Z7651 u92 92),(R (R Z3237 u31 31) u61 61),(R (R Z3237 u31 31) u61 61)⟩,(R Z4588 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4648 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5541 u127 127),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2230,(R Z6864 u104 104),Z2230,Z2230⟩,⟨Z3373,(R (R Z7766 u92 92) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z296,Z5005,Z296,Z296⟩,⟨(R u96 (R u95 Z1582 95) 96),(R Z5706 u127 127),(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6967,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3656⟩,⟨⟨(R Z518 u12 12),(R Z5284 u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1818,Z5805,Z1818,Z1818⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7266,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3854⟩,⟨⟨Z811,Z5406,Z811,Z811⟩,⟨(R u7 Z1992 7),Z6718,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z7543,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4392⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1242 57),Z5579,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,Z6885,Z2248,Z2248⟩,⟨Z3427,(R (R Z7825 u104 104) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5036,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1712,Z5741,Z1712,Z1712⟩,⟨Z2425,Z7021,Z2425,Z2425⟩,Z3707⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5315,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1834,Z5825,Z1834,Z1834⟩,⟨(R Z2661 u116 116),(R Z7300 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4092⟩,⟨⟨(R u20 Z877 20),Z5448,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2052,(R Z6762 u116 116),Z2052,Z2052⟩,⟨(R u57 Z3021 57),(R (R Z7595 u92 92) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4724,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5670,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2276,(R Z6912 u104 104),Z2276,Z2276⟩,Z3528⟩,⟨⟨(R u1 Z398 1),(R Z5055 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1749,Z5769,Z1749,Z1749⟩,⟨(R u64 Z2462 64),Z7067,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3737⟩,⟨⟨Z647,Z5354,Z647,Z647⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5843 u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u20 Z2679 20),(R Z7378 u104 104),(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z4246⟩,⟨⟨Z917,Z5481,Z917,Z917⟩,⟨(R u121 Z2128 121),Z6803,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3077 64),(R (R Z7625 u104 104) u116 116),(R u64 Z3077 64),(R u64 Z3077 64)⟩,Z4556⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4950,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u95 Z1385 95),Z5690,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6938 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3591⟩,⟨⟨(R u76 Z470 76),Z5248,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1787,Z5786,Z1787,Z1787⟩,⟨(R u121 Z2542 121),(R Z7158 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3786⟩,⟨⟨(R u7 Z710 7),Z5383,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1937,(R (R Z5859 u117 117) u127 127),Z1937,Z1937⟩,⟨Z2827,(R (R (R Z7481 u80 80) u104 104) u116 116),Z2827,Z2827⟩,(R Z4310 u127 127)⟩,⟨⟨(R u20 Z985 20),Z5500,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2189,Z6828,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7741 u92 92),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4655,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1105 88),Z5549,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2235,Z6868,Z2235,Z2235⟩,⟨Z3382,Z7799,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z306 7),Z5014,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u1 Z1663 1),(R Z5716 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z6972 u92 92),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3665⟩,⟨⟨(R u76 Z525 76),Z5292,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1822,(R Z5812 u117 117),Z1822,Z1822⟩,⟨Z2623,(R Z7276 u116 116),Z2623,Z2623⟩,Z3861⟩,⟨⟨(R u65 Z843 65),(R Z5411 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),Z6725,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),(R (R Z7559 u104 104) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4416⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4699,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1254 57),(R Z5585 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2256,Z6889,Z2256,Z2256⟩,⟨Z3454,(R Z7832 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z338 7),Z5040,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1724,(R (R Z5749 u117 117) u127 127),Z1724,Z1724⟩,⟨Z2434,(R Z7028 u104 104),Z2434,Z2434⟩,Z3713⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z5320,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1838,Z5830,Z1838,Z1838⟩,⟨Z2665,(R (R Z7305 u80 80) u116 116),Z2665,Z2665⟩,Z4104⟩,⟨⟨Z897,Z5462,Z897,Z897⟩,⟨Z2083,(R Z6777 u116 116),Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z7608,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4511 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4730 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5674,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2280,Z6919,Z2280,Z2280⟩,Z3534⟩,⟨⟨(R u65 Z422 65),Z5200,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1754,(R Z5773 u127 127),Z1754,Z1754⟩,⟨Z2472,(R (R Z7072 u80 80) u92 92),Z2472,Z2472⟩,Z3750⟩,⟨⟨Z652,Z5361,Z652,Z652⟩,⟨Z1894,(R Z5847 u117 117),Z1894,Z1894⟩,⟨Z2683,(R Z7393 u116 116),Z2683,Z2683⟩,Z4260⟩,⟨⟨Z958,Z5486,Z958,Z958⟩,⟨Z2145,(R Z6808 u92 92),Z2145,Z2145⟩,⟨(R Z3095 u58 58),Z7631,(R Z3095 u58 58),(R Z3095 u58 58)⟩,Z4571⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4964,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1398,(R Z5694 u117 117),Z1398,Z1398⟩,⟨(R Z2321 u61 61),(R Z6942 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3596⟩,⟨⟨(R u76 Z478 76),(R Z5254 u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1793,Z5790,Z1793,Z1793⟩,⟨Z2560,Z7187,Z2560,Z2560⟩,Z3803⟩,⟨⟨(R u7 Z723 7),Z5391,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5864 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2836,Z7498,Z2836,Z2836⟩,Z4334⟩,⟨⟨(R u20 Z994 20),(R (R Z5505 u117 117) u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z2204,(R Z6844 u92 92),Z2204,Z2204⟩,⟨Z3319,(R (R Z7749 u92 92) u104 104),Z3319,Z3319⟩,(R Z4620 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4668,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1145 7),(R Z5558 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2239,(R Z6875 u104 104),Z2239,Z2239⟩,⟨Z3390,(R (R Z7810 u104 104) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z318 71),Z5021,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u65 Z1692 65),Z5725,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u110 Z2396 110),(R Z6995 u92 92),(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3675⟩,⟨⟨Z535,Z5301,Z535,Z535⟩,⟨Z1826,(R Z5816 u127 127),Z1826,Z1826⟩,⟨Z2635,(R Z7288 u116 116),Z2635,Z2635⟩,Z3868⟩,⟨⟨(R u65 Z851 65),Z5415,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2022 71),(R Z6733 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),(R Z7568 u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4478⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4707 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1271 121),Z5657,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2267 u12 12),Z6895,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3469,(R Z7840 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z361 71),Z5045,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1734,Z5754,Z1734,Z1734⟩,⟨Z2449,Z7055,Z2449,Z2449⟩,Z3722⟩,⟨⟨Z609,Z5325,Z609,Z609⟩,⟨Z1848,Z5835,Z1848,Z1848⟩,⟨(R u20 Z2670 20),Z7329,(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R Z4118 u127 127)⟩,⟨⟨Z909,Z5470,Z909,Z909⟩,⟨(R u57 Z2099 57),(R Z6786 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3046 121),(R Z7613 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4524⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4922,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5678,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u76 Z2284 76),Z6925,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3568⟩,⟨⟨(R u65 Z430 65),(R Z5207 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1759,(R Z5778 u127 127),Z1759,Z1759⟩,⟨Z2507,(R (R Z7077 u80 80) u104 104),Z2507,Z2507⟩,Z3763⟩,⟨⟨Z663,Z5371,Z663,Z663⟩,⟨(R Z1920 u117 117),(R Z5851 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2735,(R (R Z7413 u80 80) u92 92),Z2735,Z2735⟩,Z4279⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5490 u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6813 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R Z7647 u92 92) u104 104),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,Z4583⟩⟩,⟨⟨⟨Z247,(R Z4978 u127 127),Z247,Z247⟩,⟨Z1447,(R Z5698 u117 117),Z1447,Z1447⟩,⟨(R u110 Z2326 110),Z6951,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3633⟩,⟨⟨(R u76 Z482 76),Z5266,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1799,(R Z5795 u127 127),Z1799,Z1799⟩,⟨(R Z2584 u58 58),(R Z7213 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3809⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5396 u127 127),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u110 Z1968 110),(R Z5868 u127 127),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z7523 u92 92),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z4362⟩,⟨⟨Z1041,Z5522,Z1041,Z1041⟩,⟨Z2212,Z6856,Z2212,Z2212⟩,⟨Z3324,(R Z7753 u92 92),Z3324,Z3324⟩,Z4631⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4644,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,Z5532,Z1076,Z1076⟩,⟨Z2224,(R Z6861 u116 116),Z2224,Z2224⟩,⟨Z3355,(R (R Z7762 u92 92) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z271,Z4999,Z271,Z271⟩,⟨(R u95 Z1487 95),(R Z5703 u117 117),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R Z2347 u125 125),(R Z6957 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3645⟩,⟨⟨(R Z514 u12 12),(R Z5276 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1815,Z5800,Z1815,Z1815⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7249 u92 92),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3837⟩,⟨⟨(R Z782 u32 32),Z5401,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u7 Z1986 7),Z6713,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z2886 64),Z7540,(R u64 Z2886 64),(R u64 Z2886 64)⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4684,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u87 87) 88),(R Z5571 u127 127),(R u88 (R (R Z1231 u84 84) u87 87) 88),(R u88 (R (R Z1231 u84 84) u87 87) 88)⟩,⟨Z2244,(R Z6881 u116 116),Z2244,Z2244⟩,⟨Z3422,(R Z7821 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z327 71),Z5029,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1701 65),Z5735,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2413,Z7009,Z2413,Z2413⟩,Z3691⟩,⟨⟨(R u76 Z581 76),Z5310,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1831,Z5821,Z1831,Z1831⟩,⟨Z2656,(R Z7295 u80 80),Z2656,Z2656⟩,Z4076⟩,⟨⟨(R u20 Z868 20),Z5445,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z2044,Z6756,Z2044,Z2044⟩,⟨Z3018,(R (R Z7592 u92 92) u104 104),Z3018,Z3018⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4720 u117 117) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1280 121),Z5665,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2273,Z6900,Z2273,Z2273⟩,⟨Z3498,(R Z7849 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z392 1),(R Z5052 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1741,Z5766,Z1741,Z1741⟩,⟨Z2454,Z7062,Z2454,Z2454⟩,Z3732⟩,⟨⟨Z635,(R Z5339 u127 127),Z635,Z635⟩,⟨(R (R Z1867 u104 104) u116 116),Z5840,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u20 Z2676 20),(R (R Z7357 u92 92) u104 104),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z4232⟩,⟨⟨(R Z914 u84 84),Z5478,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u121 Z2123 121),Z6798,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z7622,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4550 u127 127)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4945,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u95 Z1378 95),Z5687,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2289,(R Z6933 u80 80),Z2289,Z2289⟩,Z3583⟩,⟨⟨(R Z461 u12 12),Z5229,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1764,(R Z5783 u117 117),Z1764,Z1764⟩,⟨(R u57 Z2525 57),(R Z7105 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3782⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5380,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1925,(R Z5856 u127 127),Z1925,Z1925⟩,⟨(R Z2745 u61 61),(R (R Z7452 u80 80) u92 92),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4304⟩,⟨⟨(R u20 Z979 20),Z5496,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2177,Z6821,Z2177,Z2177⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7661,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,Z4590⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4650,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5542,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2232,Z6865,Z2232,Z2232⟩,⟨Z3375,(R Z7767 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z297,Z5010,Z297,Z297⟩,⟨(R u96 (R u95 Z1585 95) 96),(R Z5707 u127 127),(R u96 (R u95 Z1585 95) 96),(R u96 (R u95 Z1585 95) 96)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6968,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3658⟩,⟨⟨Z519,Z5285,Z519,Z519⟩,⟨Z1819,(R Z5806 u127 127),Z1819,Z1819⟩,⟨Z2613,(R Z7267 u104 104),Z2613,Z2613⟩,Z3858⟩,⟨⟨(R u1 Z814 1),(R Z5407 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),(R Z6721 u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z7544 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4404⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4691 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1244 57),(R Z5580 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2250,(R Z6886 u80 80),Z2250,Z2250⟩,⟨Z3430,(R Z7826 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z334,Z5037,Z334,Z334⟩,⟨Z1717,(R Z5742 u127 127),Z1717,Z1717⟩,⟨Z2428,Z7023,Z2428,Z2428⟩,Z3708⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z5317,(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1835,Z5826,Z1835,Z1835⟩,⟨(R Z2662 u116 116),(R Z7301 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4095⟩,⟨⟨(R u20 Z879 20),Z5452,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2053,(R Z6764 u80 80),Z2053,Z2053⟩,⟨(R u57 Z3022 57),(R Z7596 u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4506⟩⟩,⟨⟨⟨Z87,(R Z4726 u127 127),Z87,Z87⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5671 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u76 Z2277 76),Z6914,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3530⟩,⟨⟨(R u65 Z415 65),(R Z5056 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1750,(R Z5770 u117 117),Z1750,Z1750⟩,⟨Z2463,(R Z7068 u80 80),Z2463,Z2463⟩,Z3738⟩,⟨⟨Z649,Z5355,Z649,Z649⟩,⟨Z1871,Z5844,Z1871,Z1871⟩,⟨Z2680,(R Z7381 u116 116),Z2680,Z2680⟩,Z4248⟩,⟨⟨(R u20 Z922 20),Z5482,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2131,(R Z6804 u116 116),Z2131,Z2131⟩,⟨(R u64 Z3088 64),(R Z7626 u104 104),(R u64 Z3088 64),(R u64 Z3088 64)⟩,Z4560⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4951 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u95 Z1386 95),Z5691,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6939 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3593⟩,⟨⟨Z472,Z5249,Z472,Z472⟩,⟨Z1788,(R Z5787 u127 127),Z1788,Z1788⟩,⟨(R u121 Z2547 121),Z7167,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3787⟩,⟨⟨(R u7 Z714 7),Z5388,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5860,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2829,(R (R Z7484 u80 80) u116 116),Z2829,Z2829⟩,(R Z4311 u127 127)⟩,⟨⟨(R u20 Z986 20),Z5501,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2194,(R Z6840 u92 92),Z2194,Z2194⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7742 u92 92),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4664,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1114 88),(R Z5550 u127 127),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2236,(R Z6869 u104 104),Z2236,Z2236⟩,⟨Z3384,(R Z7801 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z315 7),Z5018,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u1 Z1666 1),Z5718,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z6976,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3670⟩,⟨⟨(R u76 Z526 76),(R Z5294 u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1823,(R (R Z5813 u117 117) u127 127),Z1823,Z1823⟩,⟨Z2625,(R Z7278 u104 104),Z2625,Z2625⟩,Z3862⟩,⟨⟨(R u65 Z845 65),(R Z5412 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2018 71),(R Z6726 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7561,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4703,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1265 121),(R Z5586 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2259,(R Z6891 u92 92),Z2259,Z2259⟩,⟨Z3455,(R Z7834 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z339 7),(R Z5041 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1726,Z5750,Z1726,Z1726⟩,⟨Z2438,(R Z7032 u116 116),Z2438,Z2438⟩,Z3715⟩,⟨⟨Z599,Z5321,Z599,Z599⟩,⟨Z1839,(R Z5831 u127 127),Z1839,Z1839⟩,⟨Z2667,(R Z7306 u80 80),Z2667,Z2667⟩,Z4112⟩,⟨⟨Z899,(R Z5463 u127 127),Z899,Z899⟩,⟨(R u57 Z2086 57),(R Z6780 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z7609,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4512 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4731 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1322,Z5675,Z1322,Z1322⟩,⟨(R u76 Z2281 76),Z6920,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3563⟩,⟨⟨(R u65 Z424 65),Z5201,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1755,Z5774,Z1755,Z1755⟩,⟨(R u64 Z2474 64),(R Z7074 u80 80),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3753⟩,⟨⟨Z653,(R Z5362 u127 127),Z653,Z653⟩,⟨Z1895,(R Z5848 u117 117),Z1895,Z1895⟩,⟨(R u20 Z2684 20),(R Z7397 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z4267⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5487 u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2151,Z6810,Z2151,Z2151⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7632 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,Z4572⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4965 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1403 20),Z5695,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u110 Z2322 110),Z6946,(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3613⟩,⟨⟨(R u76 Z479 76),Z5256,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1794,Z5791,Z1794,Z1794⟩,⟨Z2576,(R (R Z7200 u80 80) u116 116),Z2576,Z2576⟩,Z3805⟩,⟨⟨(R u71 Z742 71),Z5392,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u110 Z1955 110),(R (R Z5865 u117 117) u127 127),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2857,(R Z7499 u116 116),Z2857,Z2857⟩,Z4340⟩,⟨⟨Z1023,Z5506,Z1023,Z1023⟩,⟨Z2207,(R Z6845 u92 92),Z2207,Z2207⟩,⟨Z3320,(R Z7750 u92 92),Z3320,Z3320⟩,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4670 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1148 7),Z5564,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2240,(R (R Z6876 u104 104) u116 116),Z2240,Z2240⟩,⟨Z3412,(R Z7813 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z320 71),Z5022,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1694 65),Z5730,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,(R (R Z6996 u92 92) u104 104),Z2401,Z2401⟩,Z3677⟩,⟨⟨Z538,(R Z5302 u127 127),Z538,Z538⟩,⟨Z1827,Z5817,Z1827,Z1827⟩,⟨Z2637,(R Z7290 u116 116),Z2637,Z2637⟩,Z3875⟩,⟨⟨(R u65 Z853 65),(R Z5416 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2023 71),(R Z6746 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R Z7576 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4484⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4712 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1274 121),(R Z5659 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2268 u12 12),(R Z6896 u104 104),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3470,(R Z7842 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5046 u127 127),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1735,(R Z5757 u117 117),Z1735,Z1735⟩,⟨(R Z2450 u127 127),Z7056,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3725⟩,⟨⟨Z620,(R Z5326 u127 127),Z620,Z620⟩,⟨Z1853,(R Z5836 u127 127),Z1853,Z1853⟩,⟨Z2672,(R Z7330 u116 116),Z2672,Z2672⟩,(R Z4119 u127 127)⟩,⟨⟨Z910,Z5471,Z910,Z910⟩,⟨(R u121 Z2112 121),(R (R Z6788 u80 80) u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),Z7614,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4527⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4930,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5679 u127 127),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2285,Z6926,Z2285,Z2285⟩,Z3569⟩,⟨⟨(R u65 Z431 65),Z5215,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1760,(R Z5779 u117 117),Z1760,Z1760⟩,⟨(R u57 Z2509 57),(R Z7078 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3775⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5372 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1921 u117 117),(R Z5852 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7418 u80 80) u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4284⟩,⟨⟨(R u20 Z972 20),Z5491,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6815,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R Z7648 u92 92),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,Z4584⟩⟩,⟨⟨⟨Z267,Z4991,Z267,Z267⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5699,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u110 Z2328 110),Z6953,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3635⟩,⟨⟨Z483,(R Z5267 u127 127),Z483,Z483⟩,⟨Z1805,Z5796,Z1805,Z1805⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7217 u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R u71 Z749 71),Z5397,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5869 u117 117),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R Z2876 u87 87) u127 127),(R (R Z7526 u92 92) u104 104),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4364⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z5523,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2217,Z6857,Z2217,Z2217⟩,⟨Z3341,(R (R Z7754 u92 92) u104 104),Z3341,Z3341⟩,Z4632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30505 ok30505)
