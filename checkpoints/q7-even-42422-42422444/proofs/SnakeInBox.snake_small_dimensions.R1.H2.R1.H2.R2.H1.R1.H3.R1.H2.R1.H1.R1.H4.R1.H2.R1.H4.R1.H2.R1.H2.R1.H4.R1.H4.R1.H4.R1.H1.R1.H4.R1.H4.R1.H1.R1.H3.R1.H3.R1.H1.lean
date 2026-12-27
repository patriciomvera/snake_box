import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s32480 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 786439) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 128658296356966) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 1130511271360757822) (lf 129206375243971) (lf 129206375243971)) (node (lf 974899) (lf 7305739412282139934768) (lf 974899) (lf 974899))) (node (node (lf 112711552966797) (lf 8633895967397272535068) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 1103466580228128776) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 693629116385280008) (lf 14698569923) (lf 14698569923)) (lf 1148555359906676926)) (node (node (lf 7822122132367603810436) (lf 119858847760436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916399648939) (lf 1130514567077117972) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690034775) (lf 7674674273965792755724) (lf 53332690034775) (lf 53332690034775)) (lf 3326247)) (node (node (lf 15944730714125) (lf 126456320278586) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377215173) (lf 138002265882660) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941383) (lf 909809595080851478) (lf 135805726941383) (lf 135805726941383)) (lf 3375445))) (node (node (node (lf 1597603) (lf 702645112806801432) (lf 1597603) (lf 1597603)) (node (lf 1053944578930204834) (lf 1053954470105055308) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724082885) (lf 1103503967650562116) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056371) (lf 882809987549134910) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 139648446742556) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 1130512367248523272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641470535) (lf 7674728314962298044424) (lf 52232641470535) (lf 52232641470535)) (lf 3449251)) (node (node (lf 12282159251) (lf 98964100350004) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 1130500273559961622) (lf 1564735) (lf 1564735)) (node (lf 139652943790294) (lf 6789149498030877360148) (lf 139652943790294) (lf 139652943790294)) (lf 3473717)) (node (node (lf 1564823) (lf 981886981401952314) (lf 1564823) (lf 1564823)) (node (lf 56630687883331) (lf 1130514568285077542) (lf 56630687883331) (lf 56630687883331)) (node (lf 1621361843598311496) (lf 936833391868379162) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3162463))) (node (node (node (lf 10000375941) (lf 125354526933016) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877965025450) (lf 1144031961552781398) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 5436465227) (lf 134703731245130) (lf 5436465227) (lf 5436465227)) (node (lf 17114783959) (lf 8781650087062056714310) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013707411) (lf 810742498980167724) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 134699569938444) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430150857) (lf 7305577262904345001996) (lf 14430150857) (lf 14430150857)) (lf 3244303)) (node (node (lf 101715094462613) (lf 116560447045686) (lf 101715094462613) (lf 101715094462613)) (node (lf 5033730115) (lf 1103512760656707606) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 792716001010810902) (lf 15504007363) (lf 15504007363)) (lf 3244351)) (node (node (lf 15235080355) (lf 125358016593996) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 1130517867088445482) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941739) (lf 936856480001851428) (lf 1941739) (lf 1941739)) (lf 3359083))) (node (node (node (lf 13490004101) (lf 1026904284635856920) (lf 13490004101) (lf 13490004101)) (node (lf 1369121227842879504) (lf 125352379449440) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632502292496) (lf 5682227753418909384712) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2007229)) (node (node (lf 86321931657363) (lf 954857687056285740) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772813337) (lf 134699570495500) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610245066955) (lf 8781325796003048243212) (lf 122610245066955) (lf 122610245066955)) (lf 3277083)) (node (node (lf 10404369013426366930954) (lf 981884782378696758) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 55531042054213) (lf 1130525562596212762) (lf 55531042054213) (lf 55531042054213)) (node (lf 134155788370116) (lf 8781442895090918227990) (lf 134155788370116) (lf 134155788370116)) (lf 3490121)) (node (node (lf 10847144912193109417990) (lf 128657222615126) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027399365) (lf 1130534360165761072) (lf 14027399365) (lf 14027399365)) (node (lf 13503584176538181550126) (lf 828753597881057318) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 983051) (lf 155659) (lf 155659)) (node (lf 58827831877675) (lf 17046683768) (lf 58827831877675) (lf 58827831877675)) (node (lf 128656552321218) (lf 1103496270666399806) (lf 128656552321218) (lf 128656552321218)) (node (lf 1666396739890462770) (lf 7674728341350577111096) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112161730035853) (lf 7527109337371195686940) (lf 112161730035853) (lf 112161730035853)) (node (lf 6863008549520194945170) (lf 1103473177297993736) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 46734814781461) (lf 7305658325498614562824) (lf 46734814781461) (lf 46734814781461)) (lf 991329)) (node (node (lf 7822230220957885309060) (lf 128654940913716) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9224227824150620029098) (lf 1130525562193559572) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938767) (lf 891789699013197836) (lf 52232909938767) (lf 52232909938767)) (lf 3375405)) (node (node (lf 103914386186381) (lf 8412616119798322495546) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111747289221) (lf 16442523684) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846534) (lf 1071939182069088278) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490133))) (node (node (node (lf 1409359877) (lf 7379508360984463310872) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 9371999943915899535436) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 1103492972668338246) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224480056518695862450) (lf 936853183077679166) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 401425) (lf 8412670146501176623132) (lf 401425) (lf 401425)) (node (lf 1499191) (lf 1130517864806744072) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 8781541966586139164680) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227913)) (node (node (lf 963870386017198226) (lf 8634112153373526245428) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1432179320012849198) (lf 1130507970141470742) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 794705) (lf 8191183112428646236180) (lf 794705) (lf 794705)) (lf 3178809)) (node (node (lf 1946361873) (lf 1026922977675739194) (lf 1946361873) (lf 1946361873)) (node (lf 98531217821732469624815622) (lf 134701315325990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630363545429098570) (lf 792726996127137828) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3514795))) (node (node (node (lf 73735) (lf 139648178307096) (lf 73735) (lf 73735)) (node (lf 1062952877965025420) (lf 1053959968602800214) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5302214727) (lf 1103503968455868496) (lf 5302214727) (lf 5302214727)) (node (lf 16577650871) (lf 8781587038866296668234) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 102266124582956) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 1130496974353940492) (lf 135802102669463) (lf 135802102669463)) (node (lf 14363033800) (lf 666609717644263436) (lf 14363033800) (lf 14363033800)) (lf 3195157)) (node (node (lf 12416393367) (lf 125356540198966) (lf 12416393367) (lf 12416393367)) (node (lf 14161584323) (lf 1130494776270176282) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 936831191234150422) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3547567)) (node (node (lf 29140078338083) (lf 117661971955796) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729796874309) (lf 1103483075587145776) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941733) (lf 108858631045156) (lf 1941733) (lf 1941733)) (lf 3506539))) (node (node (node (lf 221195) (lf 6715425576528734748700) (lf 221195) (lf 221195)) (node (lf 167129056116752) (lf 139646433427552) (lf 167129056116752) (lf 167129056116752)) (node (lf 1728595) (lf 5534689829625983565832) (lf 1728595) (lf 1728595)) (lf 1126034063100707004)) (node (node (lf 117108525670547) (lf 94566053838892) (lf 117108525670547) (lf 117108525670547)) (node (lf 1405154423445291032) (lf 1130488178797658132) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 9224371956933029675162) (lf 693631315408535564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522845)) (node (node (lf 14698127515) (lf 8634112154473037873206) (lf 14698127515) (lf 14698127515)) (node (lf 97926681079912863791333380) (lf 137999849668644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273482311) (lf 828744801788035094) (lf 57731273482311) (lf 57731273482311)) (lf 3260747)) (node (node (lf 15503646887) (lf 128657491050586) (lf 15503646887) (lf 15503646887)) (node (lf 936859236700815496) (lf 1103490772705525816) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203773485287) (lf 7453376409769309945894) (lf 140203773485287) (lf 140203773485287)) (lf 3473785)))) (node (node (node (node (lf 548883) (lf 6346382606463792283672) (lf 548883) (lf 548883)) (node (lf 90068884532267570048622602) (lf 981894677983346760) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 134702925938750) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 891813888269008952) (lf 2007251) (lf 2007251))) (node (node (lf 385035) (lf 112160655638556) (lf 385035) (lf 385035)) (node (lf 1387139475112869924) (lf 1130500272620437512) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 186922681532436) (lf 7231952413996934955016) (lf 186922681532436) (lf 186922681532436)) (lf 3219847)) (node (node (lf 10256632912558071889926) (lf 8633995059783214399540) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9224227823600260169882) (lf 1130488178931875862) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913153249393756520526) (lf 1071933684510949388) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3178801)) (node (node (lf 990878240020267148) (lf 954865383637680186) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7822338331541218279556) (lf 1130500274633703462) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720617126) (lf 765696606027989018) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424599))) (node (node (node (lf 2483134469) (lf 9371756720948718764056) (lf 2483134469) (lf 2483134469)) (node (lf 1351104630041640972) (lf 1144030862041153620) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121510062301325) (lf 1103503967784779846) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023543) (lf 7674755369545411149892) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 8486484144393913319452) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 137997836943368) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134471) (lf 5682263784414951669772) (lf 14430134471) (lf 14430134471)) (lf 3178765)) (node (node (lf 31337759301653) (lf 8043618185729653817398) (lf 31337759301653) (lf 31337759301653)) (node (lf 11732696719070832541742) (lf 1130512368188047382) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 6778806339) (lf 7674737328758622568468) (lf 6778806339) (lf 6778806339)) (lf 3359035)) (node (node (lf 158336117047312) (lf 9371999934020294885434) (lf 158336117047312) (lf 158336117047312)) (node (lf 127008023060679) (lf 1130500274902138922) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407411962059) (lf 891806189405683748) (lf 131407411962059) (lf 131407411962059)) (lf 3457381))) (node (node (node (lf 1122313) (lf 8412634115505134338072) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 1144034160576036954) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 1103512764549021776) (lf 7449731143) (lf 7449731143)) (lf 2056427)) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 1130507969470382092) (lf 135801968320663) (lf 135801968320663)) (node (lf 14362935448) (lf 6272568601973985820684) (lf 14362935448) (lf 14362935448)) (lf 3227927)) (node (node (lf 828746454143238280) (lf 139650191573046) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15235342531) (lf 1103486372645683226) (lf 15235342531) (lf 15235342531)) (node (lf 55531981545509) (lf 747680008495218710) (lf 55531981545509) (lf 55531981545509)) (lf 3342661)) (node (node (lf 55528894341157) (lf 126458065109076) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101532530700077023300) (lf 1130511270421233712) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906676909) (lf 6789167522324991524902) (lf 15906676909) (lf 15906676909)) (lf 3309935))) (node (node (node (lf 42334217805837) (lf 8412526031313100505116) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 9371999957110039068772) (lf 3959857203) (lf 3959857203)) (node (lf 5839151171) (lf 6272568599774962565128) (lf 5839151171) (lf 5839151171)) (lf 8523604031)) (node (node (lf 99516071190661) (lf 819754094670823476) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 1103478675661520916) (lf 12416639129) (lf 12416639129)) (node (lf 14832853205) (lf 76972793561100) (lf 14832853205) (lf 14832853205)) (lf 3277089)) (node (node (lf 12550627475) (lf 1144014369366933558) (lf 12550627475) (lf 12550627475)) (node (lf 117111478853827) (lf 138000520839204) (lf 117111478853827) (lf 117111478853827)) (node (lf 56631493189671) (lf 7674728322658879438870) (lf 56631493189671) (lf 56631493189671)) (lf 3457357)) (node (node (lf 12416508041) (lf 15435874400) (lf 12416508041) (lf 12416508041)) (node (lf 58829979623499) (lf 1130517868027969592) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906513073) (lf 8781559997477323096102) (lf 15906513073) (lf 15906513073)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 7379400274593406222360) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 9371981927318366765128) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 1130512371275055172) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 936849884542795832) (lf 2023635) (lf 2023635))) (node (node (lf 9961593105863934033926) (lf 10469769244) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 101716973740181) (lf 1130507969201946632) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832803989) (lf 7453340364479616499720) (lf 14832803989) (lf 14832803989)) (lf 3293443)) (node (node (lf 10256777044238822162438) (lf 963869284357554228) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685058221) (lf 1130494776001740822) (lf 12685058221) (lf 12685058221)) (node (lf 140202699612375) (lf 7674521155976508391444) (lf 140202699612375) (lf 140202699612375)) (lf 3309873)) (node (node (lf 990895282651824268) (lf 981886979791339578) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8412670172896167501956) (lf 1130507971215212582) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755017) (lf 7453376403172240179226) (lf 66527500755017) (lf 66527500755017)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 109961363914776) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059277) (lf 981902374564741206) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 1130534361642156102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986798679) (lf 909835983359918150) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570224147) (lf 9371981903129110954012) (lf 5570224147) (lf 5570224147)) (node (lf 65425170161687) (lf 1130484879725854732) (lf 65425170161687) (lf 65425170161687)) (node (lf 16577650887) (lf 6493920523659648335884) (lf 16577650887) (lf 16577650887)) (lf 3293453)) (node (node (lf 3825410069) (lf 837769594302578742) (lf 3825410069) (lf 3825410069)) (node (lf 17114325175) (lf 1103503964563554326) (lf 17114325175) (lf 17114325175)) (node (lf 15772459235) (lf 7453178242589612261398) (lf 15772459235) (lf 15772459235)) (lf 3506491)) (node (node (lf 2886000675) (lf 128656283091016) (lf 2886000675) (lf 2886000675)) (node (lf 126458200121538) (lf 1130511270018580522) (lf 126458200121538) (lf 126458200121538)) (node (lf 9224444023324234498250) (lf 891809487940616228) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3408231))) (node (node (node (lf 9740205143286557491204) (lf 8412670144302153367576) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228243495) (lf 9371981937213971415130) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 1130534363252768862) (lf 53331750395977) (lf 53331750395977)) (lf 2056413)) (node (node (lf 46732801155093) (lf 128654404042796) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 1130514566540247052) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 7305586270103599759372) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408153)) (node (node (lf 50031738724379) (lf 8486466144289054965814) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 1130512368456482842) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 7453250300183650320406) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3260743)) (node (node (lf 56628540203047) (lf 119861129461846) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 1103503966308384816) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076833871) (lf 7305739406784581795878) (lf 61030076833871) (lf 61030076833871)) (lf 3424627))) (node (node (node (lf 81000834017453136196747268) (lf 100066027552796) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12550840499) (lf 1103463281693196296) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 7674521149379438624776) (lf 14295916691) (lf 14295916691)) (lf 140204310257855)) (node (node (lf 117108525670533) (lf 837768494790950964) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 1130507970007253012) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 7231889365801174908940) (lf 14832803997) (lf 14832803997)) (lf 3211559)) (node (node (lf 981886983818403986) (lf 117660227125306) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125908377182403) (lf 138001460477988) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214755541699262988326) (lf 8191246163922941165590) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3211601)) (node (node (lf 11812520072) (lf 126459138850916) (lf 11812520072) (lf 11812520072)) (node (lf 99740291179273090748661770) (lf 138001058168888) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15973613744) (lf 7674674290458467172394) (lf 15973613744) (lf 15973613744)) (lf 10200743947))))) (node (node (node (node (node (lf 155653) (lf 786443) (lf 155653) (lf 155653)) (node (lf 32438747504683) (lf 15436021862) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314784459) (lf 1103490773108179006) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 7453376415266868084784) (lf 811091) (lf 811091))) (node (node (lf 94568470126724) (lf 819740902141902876) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282388627) (lf 1130488177992351752) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 765686706262540296) (lf 14698569875) (lf 14698569875)) (lf 9408965512754617893054)) (node (node (lf 7822230220957885309074) (lf 12080382004) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916399648923) (lf 1103496267847827476) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701915) (lf 7453367388276404027404) (lf 69825498701915) (lf 69825498701915)) (lf 3195179)) (node (node (lf 1946329101) (lf 128655343566906) (lf 1946329101) (lf 1946329101)) (node (lf 117111478853765) (lf 138002668584996) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941351) (lf 8781559988681230073878) (lf 135805726941351) (lf 135805726941351)) (lf 3391829))) (node (node (node (lf 106663500726404) (lf 94568200896536) (lf 106663500726404) (lf 106663500726404)) (node (lf 128655344099490) (lf 112158239883340) (lf 128655344099490) (lf 128655344099490)) (node (lf 121510062301387) (lf 1130525565414785092) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859795) (lf 7453376422963449479230) (lf 1859795) (lf 1859795))) (node (node (lf 139273) (lf 8412616103305648078876) (lf 139273) (lf 139273)) (node (lf 1098979476296319124) (lf 1103492968507588616) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 47834326425623) (lf 882780300735184904) (lf 47834326425623) (lf 47834326425623)) (lf 3514795)) (node (node (lf 14429642899) (lf 1144013269855109172) (lf 14429642899) (lf 14429642899)) (node (lf 34638576148527) (lf 1103483073842315286) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338129) (lf 7231952420594004721684) (lf 6510338129) (lf 6510338129)) (lf 3506485)) (node (node (lf 1826967) (lf 9371927876426256826426) (lf 1826967) (lf 1826967)) (node (lf 56630687948871) (lf 1130517866820010022) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621361843598295112) (lf 8781587012478017601562) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3277151))) (node (node (node (lf 13221601413) (lf 126454038577176) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907596) (lf 1026938370838528086) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465223) (lf 138002266128458) (lf 5436465223) (lf 5436465223)) (node (lf 17114783927) (lf 1071965570348154950) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 6863008545114027376684) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 137998104821772) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430150809) (lf 7453151215494289850380) (lf 14430150809) (lf 14430150809)) (lf 3260687)) (node (node (lf 10268893333) (lf 117659958689846) (lf 10268893333) (lf 10268893333)) (node (lf 5033746499) (lf 1130534358420930582) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 828744798566645782) (lf 15504007331) (lf 15504007331)) (lf 3277119)) (node (node (lf 12013887651) (lf 128656551526476) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 1130525563669954602) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726117) (lf 999906875724562468) (lf 15906726117) (lf 15906726117)) (lf 3391851))) (node (node (node (lf 13490135177) (lf 1026904285978066968) (lf 13490135177) (lf 13490135177)) (node (lf 1369121227842879504) (lf 1144039658134208608) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632502259728) (lf 6789032397843495747592) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1941725)) (node (node (lf 99516071190675) (lf 963864884700430380) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279136309) (lf 137998105378828) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245001371) (lf 6789095450437302304780) (lf 122610245001371) (lf 122610245001371)) (lf 3326235)) (node (node (lf 10404369013426299748362) (lf 9371927874227233570870) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 55531042086981) (lf 137999044902938) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260036) (lf 7231952421693516349462) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3162443)) (node (node (lf 88859811120685952352403462) (lf 14362280022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 1103486374658949176) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943847) (lf 8781478932684030279718) (lf 16040943847) (lf 16040943847)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 17046683659) (lf 286731) (lf 286731)) (node (lf 58827831894059) (lf 8043699260418551283784) (lf 58827831894059) (lf 58827831894059)) (node (lf 128657491853515) (lf 1130517868430622782) (lf 128657491853515) (lf 128657491853515)) (node (lf 2023669) (lf 882806689014251576) (lf 2023669) (lf 2023669))) (node (node (lf 918828892453707908) (lf 8043618171436002656284) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 1130494775062216712) (lf 1482805) (lf 1482805)) (node (lf 186922681647172) (lf 747672311913824264) (lf 186922681647172) (lf 186922681647172)) (lf 3162371)) (node (node (lf 1237015) (lf 12080578612) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 134700107366420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 8781541968785162420236) (lf 69825364451415) (lf 69825364451415)) (lf 3440941)) (node (node (lf 103914386137229) (lf 8043699252721969889338) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311429) (lf 16845176868) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846502) (lf 882790193923653658) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539285))) (node (node (node (lf 2483101701) (lf 7527082313574408159256) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 963886876543598676) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 1130514570432561222) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007269) (lf 7674737355146901635140) (lf 2007269) (lf 2007269))) (node (node (lf 663569) (lf 954848890963263516) (lf 663569) (lf 663569)) (node (lf 31339772796951) (lf 1103503963624030216) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104422856248672278) (lf 936823496263729160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260681)) (node (node (lf 1253401) (lf 1053941276905127988) (lf 1253401) (lf 1253401)) (node (lf 1432213954964701238) (lf 1103489670912180246) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1859683) (lf 7453367392674450538516) (lf 1859683) (lf 1859683)) (lf 3227961)) (node (node (lf 6509797401) (lf 9371972912422530613306) (lf 6509797401) (lf 6509797401)) (node (lf 98531217821735768226848774) (lf 137999850209318) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098538) (lf 828755793682972708) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3375461))) (node (node (node (lf 188423) (lf 900803494800850968) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 1144031961552978006) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 1130525566220091472) (lf 6375989323) (lf 6375989323)) (node (lf 8121147449) (lf 1071967769371410506) (lf 8121147449) (lf 8121147449))) (node (node (lf 12013756563) (lf 837764096744439852) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 1103478675124649996) (lf 105015642841239) (lf 105015642841239)) (node (lf 117661972889752) (lf 8781316788803793485836) (lf 117661972889752) (lf 117661972889752)) (lf 3227925)) (node (node (lf 10268876937) (lf 126456051843126) (lf 10268876937) (lf 10268876937)) (node (lf 15235326147) (lf 1130496975293464602) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1071939182068531222) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 55528357404707) (lf 119860995244116) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120437257) (lf 1130504673351368752) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941709) (lf 1071965570347876388) (lf 1941709) (lf 1941709)) (lf 3539307))) (node (node (node (lf 352267) (lf 6862999529118679597084) (lf 352267) (lf 352267)) (node (lf 1450157) (lf 1035953266674679908) (lf 1450157) (lf 1450157)) (node (lf 5839167571) (lf 6789068426640514777096) (lf 5839167571) (lf 5839167571)) (lf 2089087)) (node (node (lf 117110136283283) (lf 1026915281094344748) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405189058262908952) (lf 137998641692692) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 9224371956933029609626) (lf 765688905285795852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178785)) (node (node (lf 102814874558611) (lf 1035927977907241014) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926681115941660810297348) (lf 134701583253540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616135) (lf 8781478923887937257494) (lf 61029942616135) (lf 61029942616135)) (lf 3342667)) (node (node (lf 126456052375714) (lf 14630715482) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663051) (lf 1103492971728814136) (lf 1663051) (lf 1663051)) (node (lf 139654017663206) (lf 7674737338654227218470) (lf 139654017663206) (lf 139654017663206)) (lf 3506553)))) (node (node (node (node (lf 548899) (lf 6641530511643681980440) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 109959216627784) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 138001460822078) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 8781541992974418231352) (lf 2007219) (lf 2007219))) (node (node (lf 647179) (lf 116558702215196) (lf 647179) (lf 647179)) (node (lf 1387139475112869908) (lf 1103483072902791176) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916693) (lf 7453313342881852227592) (lf 14295916693) (lf 14295916693)) (lf 3227907)) (node (node (lf 10256777027746147745798) (lf 918833288083767348) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12685107381) (lf 134700241027094) (lf 12685107381) (lf 12685107381)) (node (lf 12913288357932669026382) (lf 675621310382129172) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3211569)) (node (node (lf 990895282651873428) (lf 8043744288718243676218) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8412634141899923931268) (lf 1103483074916057126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 7453313352777456877594) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490135))) (node (node (node (lf 4630618117) (lf 100065759117336) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510409228) (lf 1026937271326900308) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130306155323533) (lf 1130525565549002822) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147495) (lf 936856481612562500) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 981870488727535644) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680279) (lf 1103512759717183496) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430134423) (lf 666609713080860684) (lf 14430134423) (lf 14430134423)) (lf 3195149)) (node (node (lf 1677910025) (lf 837769592691966006) (lf 1677910025) (lf 1677910025)) (node (lf 12819325111) (lf 1130514567211335702) (lf 12819325111) (lf 12819325111)) (node (lf 7181492323) (lf 8781541973183208931348) (lf 7181492323) (lf 7181492323)) (lf 3391803)) (node (node (lf 1335331) (lf 117661166649416) (lf 1335331) (lf 1335331)) (node (lf 117661167575234) (lf 1103483075184492586) (lf 117661167575234) (lf 117661167575234)) (node (lf 131407411962027) (lf 909820588183601188) (lf 131407411962027) (lf 131407411962027)) (lf 3506533))) (node (node (node (lf 9739988966106397196292) (lf 8486421091800106762264) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154468903) (lf 1026940569861783642) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 1130534362313244752) (lf 7449862223) (lf 7449862223)) (lf 2056411)) (node (node (lf 46732801122323) (lf 119858310889516) (lf 46732801122323) (lf 46732801122323)) (node (lf 7010591510958326464662) (lf 1130511268005314572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14228717720) (lf 6493929530858903093260) (lf 14228717720) (lf 14228717720)) (lf 3277079)) (node (node (lf 1269787) (lf 918834387595395126) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 1130507970409906202) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 6494019608349008805910) (lf 57731139018789) (lf 57731139018789)) (lf 3162439)) (node (node (lf 10773348923200854310916) (lf 128657088397396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532526851584983048) (lf 1103490772168654896) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15906480301) (lf 6789194543922755797030) (lf 15906480301) (lf 15906480301)) (lf 3482023))) (node (node (node (lf 80999653353768227677749252) (lf 810733702887145500) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 1144039658134372452) (lf 3959873587) (lf 3959873587)) (node (lf 14430150867) (lf 6789077433839769534472) (lf 14430150867) (lf 14430150867)) (lf 69826438225983)) (node (node (lf 117108257235077) (lf 819754096281436212) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416622745) (lf 1130500273425743892) (lf 12416622745) (lf 12416622745)) (node (lf 14832853197) (lf 6789149493632830849036) (lf 14832853197) (lf 14832853197)) (lf 3195173)) (node (node (lf 14698111123) (lf 109963645616186) (lf 14698111123) (lf 14698111123)) (node (lf 125907571876035) (lf 134702522892324) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 8781532967083465801750) (lf 61029808136231) (lf 61029808136231)) (lf 3490125)) (node (node (lf 12416589961) (lf 15704342624) (lf 12416589961) (lf 12416589961)) (node (lf 58829979639883) (lf 1103503966845255736) (lf 58829979639883) (lf 58829979639883)) (node (lf 15973843152) (lf 936839988938145830) (lf 15973843152) (lf 15973843152)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 702645111196188696) (lf 1597573) (lf 1597573)) (node (lf 102266125508770) (lf 1053952272021405768) (lf 102266125508770) (lf 102266125508770)) (node (lf 1495239061920104516) (lf 1130514570298343492) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023603) (lf 8781587028970692018232) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 125354795368476) (lf 1140957193) (lf 1140957193)) (node (lf 103915996995733) (lf 1103489669972656136) (lf 103915996995733) (lf 103915996995733)) (node (lf 14295802005) (lf 855758702970912776) (lf 14295802005) (lf 14295802005)) (lf 3318163)) (node (node (lf 12282175639) (lf 981883682867068980) (lf 12282175639) (lf 12282175639)) (node (lf 12685058205) (lf 1103475377260806166) (lf 12685058205) (lf 12685058205)) (node (lf 14967070935) (lf 6789095454835348815892) (lf 14967070935) (lf 14967070935)) (lf 3375413)) (node (node (lf 1269911) (lf 8412697184591615311930) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 1103489671985922086) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 7674737332057157451802) (lf 66527500738633) (lf 66527500738633)) (lf 3473755))) (node (node (node (lf 9463472261) (lf 112160387203096) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 9371927891819419615318) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 1103496271471706186) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986798647) (lf 8781560015069509140550) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422773267) (lf 1053928082765594652) (lf 3422773267) (lf 3422773267)) (node (lf 65424633159703) (lf 1103464381473275916) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430036119) (lf 6789068428839538032652) (lf 14430036119) (lf 14430036119)) (lf 3326221)) (node (node (lf 3825410057) (lf 9371783759039157452854) (lf 3825410057) (lf 3825410057)) (node (lf 139650796044470) (lf 1130525562327777302) (lf 139650796044470) (lf 139650796044470)) (node (lf 15369789635) (lf 7674539171474529533974) (lf 15369789635) (lf 15369789635)) (lf 3522875)) (node (node (lf 6644097059) (lf 13422755912) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 1103490771766001706) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234498218) (lf 909823886718533668) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3457383))) (node (node (node (lf 9740205143287027277830) (lf 954846691940007960) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449468967) (lf 9371999951612480929882) (lf 7449468967) (lf 7449468967)) (node (lf 44535388905489) (lf 138004682096744) (lf 44535388905489) (lf 44535388905489)) (lf 2056381)) (node (node (lf 46732801187861) (lf 11543707692) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 1103496267310956556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 7453160222693544607756) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162395)) (node (node (lf 50031738707987) (lf 963870383869182006) (lf 50031738707987) (lf 50031738707987)) (node (lf 55530505150531) (lf 1130514567479771162) (lf 55530505150531) (lf 55530505150531)) (node (lf 1603338648727093284) (lf 7674611229068567592982) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3293511)) (node (node (lf 10846928735012479320070) (lf 14362083414) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027399367) (lf 1130525564072607792) (lf 14027399367) (lf 14027399367)) (node (lf 61030076833839) (lf 7453313359374526644262) (lf 61030076833839) (lf 61030076833839)) (lf 3473779))) (node (node (node (lf 95118293049477) (lf 7527091322972686172188) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170915) (lf 1130484879457419272) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 6789095448238279049224) (lf 14698602707) (lf 14698602707)) (lf 1148555360443678942)) (node (node (lf 117110136348821) (lf 112162266251316) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414164371814629418) (lf 1103489670777962516) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832738461) (lf 7453250294686092181516) (lf 14832738461) (lf 14832738461)) (lf 3227943)) (node (node (lf 1286173) (lf 119859250413626) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 138001863180324) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526599) (lf 8781541974282720559126) (lf 131407143526599) (lf 131407143526599)) (lf 3244369)) (node (node (lf 12349390984) (lf 128658162139236) (lf 12349390984) (lf 12349390984)) (node (lf 99740291233317385855918090) (lf 1103512762938409016) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15839396016) (lf 828755796904312874) (lf 15839396016) (lf 15839396016)) (lf 12214255627))))) (node (node (node (node (node (lf 286725) (lf 15704342535) (lf 286725) (lf 286725)) (node (lf 58827026571307) (lf 15704457322) (lf 58827026571307) (lf 58827026571307)) (node (lf 129207314768067) (lf 1130512370872401982) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 855785091249979448) (lf 811059) (lf 811059))) (node (node (lf 112160656171140) (lf 102265050841116) (lf 112160656171140) (lf 112160656171140)) (node (lf 12550824099) (lf 134699301502984) (lf 12550824099) (lf 12550824099)) (node (lf 8043744303020015894674) (lf 828737101985251336) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1040505)) (node (node (lf 7822230218758660702340) (lf 125356405981236) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916399583387) (lf 1130517865612050452) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701911) (lf 7453376395475658784780) (lf 69825498701911) (lf 69825498701911)) (lf 3244331)) (node (node (lf 1279038238836817932) (lf 12483231802) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907571875973) (lf 134705073340452) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 936831192845123606) (lf 131407143297191) (lf 131407143297191)) (lf 3424597))) (node (node (node (lf 1089541) (lf 7527046284777389129752) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 8486529206778466173004) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 134703328591940) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 7674737351848366751806) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 900805695434719260) (lf 3288473609) (lf 3288473609)) (node (lf 1098981675319574676) (lf 1130514566271811592) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 52232641372183) (lf 7674737322161552801800) (lf 52232641372183) (lf 52232641372183)) (lf 3178761)) (node (node (lf 118209782145171) (lf 8634103146174271488052) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216705591) (lf 1130504671606538262) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338129) (lf 7453313349478921994260) (lf 6510338129) (lf 6510338129)) (lf 3522869)) (node (node (lf 1827007) (lf 102262635233338) (lf 1827007) (lf 1827007)) (node (lf 98530627489893313900199942) (lf 1103503965637296166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 828753594659684388) (lf 1925227) (lf 1925227)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 128653061865496) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 9371972927815693402198) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376005711) (lf 1103512764146368586) (lf 6376005711) (lf 6376005711)) (node (lf 16577781975) (lf 8191291228506517274698) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 100067101294636) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 1130494775330652172) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430052505) (lf 7674512144379207122956) (lf 14430052505) (lf 14430052505)) (lf 3293455)) (node (node (lf 101715094462601) (lf 119858981978166) (lf 101715094462601) (lf 101715094462601)) (node (lf 13356277955) (lf 137999044345882) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 891795194289356822) (lf 15772442819) (lf 15772442819)) (lf 3309887)) (node (node (lf 15235113123) (lf 13691191372) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 138000118644778) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726093) (lf 909835981346619428) (lf 15906726093) (lf 15906726093)) (lf 3441003))) (node (node (node (lf 109961364447364) (lf 94568469331996) (lf 109961364447364) (lf 109961364447364)) (node (lf 1369121227842879504) (lf 126451891093600) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027432137) (lf 7231754255613330292744) (lf 14027432137) (lf 14027432137)) (lf 1941693)) (node (node (lf 117108257235091) (lf 963864886311043116) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279136281) (lf 1130534357749841932) (lf 66524279136281) (lf 66524279136281)) (node (lf 120410684874907) (lf 7010456379322219577356) (lf 120410684874907) (lf 120410684874907)) (lf 3375389)) (node (node (lf 10537361555) (lf 100063611977782) (lf 10537361555) (lf 10537361555)) (node (lf 46734412128261) (lf 1130534358689366042) (lf 46734412128261) (lf 46734412128261)) (node (lf 134156258156740) (lf 7453313350578433622038) (lf 134156258156740) (lf 134156258156740)) (lf 3195211)) (node (node (lf 12282290339) (lf 14630518874) (lf 12282290339) (lf 12282290339)) (node (lf 13490495625) (lf 1130507972423172152) (lf 13490495625) (lf 13490495625)) (node (lf 17114718443) (lf 855775195645329446) (lf 17114718443) (lf 17114718443)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 1026930672914726923) (lf 548875) (lf 548875)) (node (lf 90067113590792198824411146) (lf 918844283200045128) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173263995074) (lf 1103503967247908926) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2056437) (lf 7453376419664914595896) (lf 2056437) (lf 2056437))) (node (node (lf 385041) (lf 8633913981795782049820) (lf 385041) (lf 385041)) (node (lf 31339638579237) (lf 1130496974085505032) (lf 31339638579237) (lf 31339638579237)) (node (lf 186922681647124) (lf 8781397851398063046664) (lf 186922681647124) (lf 186922681647124)) (lf 3187075)) (node (node (lf 47832447000599) (lf 139650057355316) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227824150619963546) (lf 137998642249748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451407) (lf 909804097522712588) (lf 69825364451407) (lf 69825364451407)) (lf 3457325)) (node (node (lf 121506572181645) (lf 8633995063081749282874) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182341) (lf 138004682096676) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071983720075411622) (lf 6789149501329412243482) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359063))) (node (node (node (lf 4630585349) (lf 8412526029114077249560) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 9371909876321398472788) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 1103496271203270726) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007253) (lf 891820485338775620) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 9371900838335818137628) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930791) (lf 1130525561388253192) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419007622332438) (lf 1071931485487693832) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3293449)) (node (node (lf 1677910037) (lf 102266795671606) (lf 1677910037) (lf 1677910037)) (node (lf 1432213954964701230) (lf 1130511268676403222) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 6913040483) (lf 7674728321559367811092) (lf 6913040483) (lf 6913040483)) (lf 3277113)) (node (node (lf 158331553644560) (lf 8634112156672061128762) (lf 158331553644560) (lf 158331553644560)) (node (lf 98531217821735768159698950) (lf 1130534359494672422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545428901930) (lf 855777391849848868) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3391845))) (node (node (node (lf 319495) (lf 8043699234030272217112) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 1026940568519573594) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 134704133898320) (lf 7449731147) (lf 7449731147)) (lf 1693419988264484920)) (node (node (lf 14161240211) (lf 109962706092076) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 1130500272888872972) (lf 100617327796375) (lf 100617327796375)) (node (lf 14363033752) (lf 675616912335618060) (lf 14363033752) (lf 14363033752)) (lf 3162391)) (node (node (lf 12416393365) (lf 128655075131446) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 1130500273828397082) (lf 13624729795) (lf 13624729795)) (node (lf 57731139264581) (lf 6789149499130388987926) (lf 57731139264581) (lf 57731139264581)) (lf 3195205)) (node (node (lf 55528894275619) (lf 14227865684) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259970569) (lf 1130507971886301232) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941677) (lf 936859778536783908) (lf 1941677) (lf 1941677)) (lf 3162479))) (node (node (node (lf 614411) (lf 98966515908636) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 9371981942711529554020) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 7674512142180183867400) (lf 6107603027) (lf 6107603027)) (lf 8523735135)) (node (node (lf 99516339658901) (lf 1053936878858616876) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639157) (lf 1130494775867523092) (lf 12416639157) (lf 12416639157)) (node (lf 9224362949183415074970) (lf 891789696731217932) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211553)) (node (node (lf 120407060603027) (lf 9371981917422762115126) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926681115943860034904068) (lf 138000118136868) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616103) (lf 855766399552307222) (lf 61029942616103) (lf 61029942616103)) (lf 3375437)) (node (node (lf 12416589991) (lf 139652607492186) (lf 12416589991) (lf 12416589991)) (node (lf 50033081294923) (lf 1130514569493037112) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960177) (lf 7674755353052736733222) (lf 16040960177) (lf 16040960177)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6862891440528599253016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 1026930674257133640) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 1130534361105285182) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056439) (lf 7674755362948341383224) (lf 2056439) (lf 2056439))) (node (node (lf 385031) (lf 117658213859356) (lf 385031) (lf 385031)) (node (lf 1387137825643986964) (lf 1130504670667014152) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 117112149942421) (lf 7231979435594699227144) (lf 117112149942421) (lf 117112149942421)) (lf 3252619)) (node (node (lf 10256777044238889312274) (lf 8412670159695316156468) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 12685107373) (lf 137998775910422) (lf 12685107373) (lf 12685107373)) (node (lf 12913288357932668993614) (lf 6493929535256949604372) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3244337)) (node (node (lf 990895282651873420) (lf 963872581281824826) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8412670170696942895236) (lf 1130504672680280102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755045) (lf 855768598575562778) (lf 66527500755045) (lf 66527500755045)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 102264782405656) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511147) (lf 8412697199984778100822) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132676) (lf 134703462809670) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147479) (lf 7674755370644922777670) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 9371927859933582409756) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 1130534357481406472) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967038151) (lf 6124985642184786214924) (lf 14967038151) (lf 14967038151)) (lf 3244301)) (node (node (lf 3825410071) (lf 8486340043499488362550) (lf 3825410071) (lf 3825410071)) (node (lf 140200551866551) (lf 1103496267982045206) (lf 140200551866551) (lf 140200551866551)) (node (lf 6913024035) (lf 7674755343157132083220) (lf 6913024035) (lf 6913024035)) (lf 3440955)) (node (node (lf 2617548835) (lf 13422559304) (lf 2617548835) (lf 2617548835)) (node (lf 126457260597442) (lf 1130504672948715562) (lf 126457260597442) (lf 126457260597442)) (node (lf 131407411765419) (lf 93465468026916) (lf 131407411765419) (lf 131407411765419)) (lf 3539301))) (node (node (node (lf 79791760533807327459983364) (lf 8633995044390051610648) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 9371972930014716657754) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 134705073422430) (lf 1712209) (lf 1712209)) (lf 2056379)) (node (node (lf 29139004497941) (lf 11543511084) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 1103490769752735756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 6789077436038792790028) (lf 1794139) (lf 1794139)) (lf 3293463)) (node (node (lf 32437539397651) (lf 954863184614424630) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235375299) (lf 1130511268944838682) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339076) (lf 6789167513528898502678) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3211591)) (node (node (lf 10773348927598900822020) (lf 14228062292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455614661) (lf 1130512369932877872) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 7010591501604692099110) (lf 1957999) (lf 1957999)) (lf 3359091))) (node (node (node (lf 81000833945388945089052676) (lf 9371756723147742019612) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691405347) (lf 1103458883646619656) (lf 3691405347) (lf 3691405347)) (node (lf 14698586323) (lf 7231799291609604079624) (lf 14698586323) (lf 14698586323)) (lf 140204310388959)) (node (node (lf 117110136316053) (lf 102266661453876) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717040857240) (lf 1103483073708097556) (lf 101717040857240) (lf 101717040857240)) (node (lf 14832853149) (lf 7453232280287582666764) (lf 14832853149) (lf 14832853149)) (lf 3309861)) (node (node (lf 14698373275) (lf 112162668904506) (lf 14698373275) (lf 14698373275)) (node (lf 117111747289283) (lf 138001057775652) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 7453376400973216923670) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539277)) (node (node (lf 101166882275464) (lf 983136) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979607107) (lf 1130525564609478712) (lf 58829979607107) (lf 58829979607107)) (node (lf 15973843120) (lf 999890383721447462) (lf 15973843120) (lf 15973843120)) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 8412417942723020161048) (lf 1335443) (lf 1335443)) (node (lf 128654404575394) (lf 954875279242330188) (lf 128654404575394) (lf 128654404575394)) (node (lf 1495239061920104460) (lf 1103496271069052996) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056419) (lf 1071957873766760504) (lf 2056419) (lf 2056419))) (node (node (lf 139277) (lf 128653330300956) (lf 139277) (lf 139277)) (node (lf 103916265447573) (lf 1130511267736879112) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 7305793433487435923464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326211)) (node (node (lf 14429659287) (lf 1026919677798645812) (lf 14429659287) (lf 14429659287)) (node (lf 12684992669) (lf 1130496975025029142) (lf 12684992669) (lf 12684992669)) (node (lf 17114587355) (lf 7010456383720266088468) (lf 17114587355) (lf 17114587355)) (lf 3391797)) (node (node (lf 1564827) (lf 8486484160886587736122) (lf 1564827) (lf 1564827)) (node (lf 56630151028807) (lf 1130511269750145062) (lf 56630151028807) (lf 56630151028807)) (node (lf 1621353597059760200) (lf 8781541976481743814682) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 117657945423896) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 1026938369496318038) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 1130517869235929162) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986667575) (lf 936857581124190278) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 98967589650476) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1130485979237498892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650839) (lf 7010429357724455305228) (lf 16577650839) (lf 16577650839)) (lf 3162383)) (node (node (lf 10330428896601853558792) (lf 109963377180726) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1597507) (lf 134700241584150) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 693636812966674454) (lf 15369789603) (lf 15369789603)) (lf 3162431)) (node (node (lf 11476983971) (lf 116561923440716) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 1130512369530224682) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234301610) (lf 891813885987192868) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309929))) (node (node (node (lf 10268778629) (lf 9371900836136794882072) (lf 10268778629) (lf 10268778629)) (node (lf 7449600047) (lf 1144034160576233562) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 5460866824533992112136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2007277)) (node (node (lf 83417800140907063963435012) (lf 139649520484396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 1103503963892465676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 7674521151578461880332) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195163)) (node (node (lf 10404224881745549475850) (lf 981884780768084022) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 46734412161093) (lf 1130517866014703642) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008066820260036) (lf 7305703369191469744150) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342663)) (node (node (lf 10847144907794593103878) (lf 125358687682646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614601) (lf 134701986414640) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324303) (lf 7674674288259443916838) (lf 69826438324303) (lf 69826438324303)) (lf 3506547))) (node (node (node (lf 112710479093893) (lf 8043600157037493141532) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 1103464381204840456) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 7231817306008113594376) (lf 14430134467) (lf 14430134467)) (lf 1148555360443678910)) (node (node (lf 117110136283269) (lf 116560312827956) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814629402) (lf 1103490770289606676) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 995415378645057692) (lf 765688909446594572) (lf 995415378645057692) (lf 995415378645057692)) (lf 3260711)) (node (node (lf 1946378261) (lf 12483035194) (lf 1946378261) (lf 1946378261)) (node (lf 125907840344261) (lf 134703462531108) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 7674755344256643710998) (lf 131407143526567) (lf 131407143526567)) (lf 3260753)) (node (node (lf 101166882275464) (lf 15301804132) (lf 101166882275464) (lf 101166882275464)) (node (lf 99740291233317385788735498) (lf 1130534360702631992) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 7453376411968333201450) (lf 974947) (lf 974947)) (lf 12482723847))))) (node (node (node (node (node (lf 548869) (lf 983047) (lf 548869) (lf 548869)) (node (lf 58826892337187) (lf 139653681234026) (lf 58826892337187) (lf 58826892337187)) (node (lf 119860459299010) (lf 1130514569895690302) (lf 119860459299010) (lf 119860459299010)) (node (lf 679987) (lf 7453367412465659838520) (lf 679987) (lf 679987))) (node (node (lf 112161729912964) (lf 7379535384781250838556) (lf 112161729912964) (lf 112161729912964)) (node (lf 12550824083) (lf 137997836386312) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 6789149491433807593480) (lf 1744981) (lf 1744981)) (lf 1040481)) (node (node (lf 7822230220957683957892) (lf 126455917625396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911211163) (lf 1103503964429336596) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701903) (lf 7674737324360576057356) (lf 69825498701903) (lf 69825498701903)) (lf 3309867)) (node (node (lf 86322065875085) (lf 139650460008506) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377247941) (lf 138003608223780) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805189808295) (lf 8781587010278994346006) (lf 135805189808295) (lf 135805189808295)) (lf 3473749))) (node (node (node (lf 872488965) (lf 98966247473176) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 1026932873280389196) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1130534361507938372) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 891817186803892286) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 918820093944234012) (lf 5435957257) (lf 5435957257)) (node (lf 1098981675520925844) (lf 1103496267042521096) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 65426780905495) (lf 891787499989942280) (lf 65426780905495) (lf 65426780905495)) (lf 3211529)) (node (node (lf 14429905047) (lf 1026919679140855860) (lf 14429905047) (lf 14429905047)) (node (lf 69823216705583) (lf 1103486372377247766) (lf 69823216705583) (lf 69823216705583)) (node (lf 794719) (lf 7674674278363839266836) (lf 794719) (lf 794719)) (lf 3408183)) (node (node (lf 122058542629014) (lf 1144016568389992506) (lf 122058542629014) (lf 122058542629014)) (node (lf 98531217785703672605851654) (lf 1130525563401519142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 936839987327189028) (lf 61030076604459) (lf 61030076604459)) (lf 3342687))) (node (node (node (lf 882786900221427845) (lf 10201530392) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1062952877763674252) (lf 1035945570093285462) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449747535) (lf 1130534361910591562) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 936859780147445834) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 819749698234925100) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1103475376589717516) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295834777) (lf 8191020978444014092300) (lf 14295834777) (lf 14295834777)) (lf 3326223)) (node (node (lf 10268893321) (lf 12214599734) (lf 10268893321) (lf 10268893321)) (node (lf 13624713411) (lf 1103473178505953306) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 909809593067274262) (lf 15772442787) (lf 15772442787)) (lf 3350935)) (node (node (lf 1017911383730471075) (lf 139651667968076) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 57729259986953) (lf 1130534359763107882) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726061) (lf 936857579513495588) (lf 15906726061) (lf 15906726061)) (lf 3457387))) (node (node (node (lf 106507) (lf 7379472334386467536924) (lf 106507) (lf 106507)) (node (lf 167129056133136) (lf 128650914381920) (lf 167129056133136) (lf 167129056133136)) (node (lf 14027423944) (lf 7453115184498247565320) (lf 14027423944) (lf 14027423944)) (lf 1810621)) (node (node (lf 99516339626131) (lf 9371909854331165917228) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279119897) (lf 1130485979774369812) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675210) (lf 7231817308207136849932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490077)) (node (node (lf 12550643867) (lf 1026920778652483638) (lf 12550643867) (lf 12550643867)) (node (lf 97926090784102505085681668) (lf 134701314785316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 7674674279463350894614) (lf 1892455) (lf 1892455)) (lf 3244363)) (node (node (lf 15503515811) (lf 125358956118106) (lf 15503515811) (lf 15503515811)) (node (lf 14027399305) (lf 1103489673193881656) (lf 14027399305) (lf 14027399305)) (node (lf 17114718439) (lf 7674728331454972461094) (lf 17114718439) (lf 17114718439)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 117654187327499) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 954873080219074632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128657491845314) (lf 1130525565012131902) (lf 128657491845314) (lf 128657491845314)) (node (lf 2007267) (lf 7674737348549831868472) (lf 2007267) (lf 2007267))) (node (node (lf 647185) (lf 837755300651417628) (lf 647185) (lf 647185)) (node (lf 31339638464533) (lf 1103478674856214536) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531270608053633044) (lf 6789167505832317108232) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195139)) (node (node (lf 47832446984211) (lf 900818887963639860) (lf 47832446984211) (lf 47832446984211)) (node (lf 9224218816401005428890) (lf 1130534358286712852) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364418639) (lf 936825695286984716) (lf 69825364418639) (lf 69825364418639)) (lf 3522861)) (node (node (lf 846763051944411276) (lf 918836586618650682) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412670172896167502018) (lf 1130496976098770982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108012517094375590) (lf 7231889373497756303386) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408215))) (node (node (node (lf 1409392645) (lf 810731503863889944) (lf 1409392645) (lf 1409392645)) (node (lf 1351106279510458404) (lf 981901275053113428) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724033677) (lf 1130517868967493702) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007221) (lf 8781541999571487998020) (lf 2007221) (lf 2007221))) (node (node (lf 1204243) (lf 963856090218020892) (lf 1204243) (lf 1204243)) (node (lf 34638441930775) (lf 134699302060040) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104422856248573974) (lf 5534689831825006821388) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3326217)) (node (node (lf 13745439023113) (lf 7527109351664846848054) (lf 13745439023113) (lf 13745439023113)) (node (lf 1432213954964668462) (lf 1103490770423824406) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 7181475939) (lf 7453376399873705295892) (lf 7181475939) (lf 7181475939)) (lf 3309881)) (node (node (lf 1297089471120080912) (lf 9371981919621785370682) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 118210990497987) (lf 1103478677137915946) (lf 118210990497987) (lf 118210990497987)) (node (lf 1630361895557480490) (lf 882798990016725028) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424613))) (node (node (node (lf 581639) (lf 918817893310365720) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 119854821277786) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 138002668781648) (lf 6375989319) (lf 6375989319)) (lf 2089211)) (node (node (lf 7748434236364146507923) (lf 112161729380396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 1103483073171226636) (lf 105015642742935) (lf 105015642742935)) (node (lf 117661972889752) (lf 6124994649384040972300) (lf 117661972889752) (lf 117661972889752)) (lf 3211543)) (node (node (lf 12416393353) (lf 12214796342) (lf 12416393353) (lf 12416393353)) (node (lf 14161600707) (lf 1103483074110750746) (lf 14161600707) (lf 14161600707)) (node (lf 57731139264549) (lf 7674593214670058078230) (lf 57731139264549) (lf 57731139264549)) (lf 3227973)) (node (node (lf 29140078338053) (lf 125358553464916) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874249) (lf 1103489672657010736) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676941) (lf 114356189265956) (lf 15906676941) (lf 15906676941)) (lf 3285391))) (node (node (node (lf 1155085) (lf 7379508363183486566428) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 1053967665184194660) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 675614713312362504) (lf 6107619411) (lf 6107619411)) (lf 8523735103)) (node (node (lf 117108525703317) (lf 100067638165556) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107974297) (lf 1130496974890811412) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956382669815962) (lf 909804095509135372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244321)) (node (node (lf 120409073885339) (lf 1053942376416755766) (lf 120409073885339) (lf 120409073885339)) (node (lf 112713432342723) (lf 134701985955876) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273252903) (lf 7453367393773962166294) (lf 57731273252903) (lf 57731273252903)) (lf 3440973)) (node (node (lf 11879637129) (lf 15301640288) (lf 11879637129) (lf 11879637129)) (node (lf 58829174317131) (lf 1103496270263746616) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040730801) (lf 909818391173873702) (lf 16040730801) (lf 16040730801)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 85772107743256) (lf 1204357) (lf 1204357)) (node (lf 129204227498147) (lf 9371972920119112007752) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 1103490773510832196) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 8781560007372927746104) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 119857237147676) (lf 647215) (lf 647215)) (node (lf 1387139475112755220) (lf 1103486371437723656) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14832804037) (lf 7305766411889671651336) (lf 14832804037) (lf 14832804037)) (lf 3260675)) (node (node (lf 10256777044238889312262) (lf 954862085102796852) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12685107357) (lf 1103473178237517846) (lf 12685107357) (lf 12685107357)) (node (lf 12913288357382577635406) (lf 6789077440436839301140) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3260721)) (node (node (lf 8117414155484147122316) (lf 963872582892437562) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670172895966150788) (lf 1103486373450989606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498697) (lf 7674728324857902694426) (lf 57731273498697) (lf 57731273498697)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 7527109335172172431384) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 8634058128869695373398) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 138001997692998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147447) (lf 8191264204709729747014) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422740499) (lf 85769960816668) (lf 3422740499) (lf 3422740499)) (node (lf 34638307581975) (lf 1103463281961631756) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038103) (lf 6272559594774731063308) (lf 14967038103) (lf 14967038103)) (lf 3260685)) (node (node (lf 1677893641) (lf 8633913996089433210934) (lf 1677893641) (lf 1677893641)) (node (lf 17114325179) (lf 1130517865746268182) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 8781587009179482718228) (lf 15504023779) (lf 15504023779)) (lf 3473723)) (node (node (lf 2885984291) (lf 125357748158536) (lf 2885984291) (lf 2885984291)) (node (lf 126458200129735) (lf 1130507971483648042) (lf 126458200129735) (lf 126458200129735)) (node (lf 129207851638955) (lf 855780690384781348) (lf 129207851638955) (lf 129207851638955)) (lf 3359079))) (node (node (node (lf 9740205138888510980100) (lf 918817894920978456) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 8634112174264247173210) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 138003608305758) (lf 53331750412361) (lf 53331750412361)) (lf 2056429)) (node (node (lf 46731190542357) (lf 126455380754476) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 1130512367516958732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 7231799293808627335180) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)) (node (node (lf 50029725442067) (lf 963870382258569270) (lf 50029725442067) (lf 50029725442067)) (node (lf 8338874188302428700867) (lf 1103490770692259866) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603338648727339044) (lf 7305676347593705472022) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3227975)) (node (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1130514568956166192) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324327) (lf 7231952430489609371686) (lf 69826438324327) (lf 69826438324327)) (lf 3391859))) (node (node (node (lf 81000834017446539126980612) (lf 6863008536317934354460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 1130480481410842632) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 7453160220494521352200) (lf 14295916739) (lf 14295916739)) (lf 140204310388927)) (node (node (lf 99516339626117) (lf 837768493180338228) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 1130504671472320532) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 747674510937079820) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 120409073868947) (lf 116560715481146) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311491) (lf 134702925594660) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 7674737329858134196246) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178833)) (node (node (lf 12349472934) (lf 17046683744) (lf 12349472934) (lf 12349472934)) (node (lf 99739700883462732043010058) (lf 134702523285560) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857723101360) (lf 7305739408983605051434) (lf 130857723101360) (lf 130857723101360)) (lf 10200743943)))) (node (node (node (node (lf 1597587) (lf 8633778871607937433624) (lf 1597587) (lf 1597587)) (node (lf 128655344107691) (lf 963882478497087564) (lf 128655344107691) (lf 128655344107691)) (node (lf 1495237412451287052) (lf 1130517868833275972) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056403) (lf 7305793463174249873470) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 10469965852) (lf 3288473613) (lf 3288473613)) (node (lf 1098981675520925874) (lf 1103490769484300296) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1761367) (lf 7453367386077380771848) (lf 1761367) (lf 1761367)) (lf 3350935)) (node (node (lf 118209782161559) (lf 1053941275965521972) (lf 118209782161559) (lf 118209782161559)) (node (lf 851282596235411612) (lf 1103478675795738646) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 17114587351) (lf 693635713455046676) (lf 17114587351) (lf 17114587351)) (lf 3424565)) (node (node (lf 1826971) (lf 8634058113476532584506) (lf 1826971) (lf 1826971)) (node (lf 56630687899719) (lf 1130512369261789222) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196222757368004680) (lf 909811794104107034) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539291))) (node (node (node (lf 13221568645) (lf 10201333784) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580123788) (lf 117655798022230) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8707854109071898083468) (lf 1130525565817438282) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114783975) (lf 8781587036667273412678) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 8633886968994110799916) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 1130488178260787212) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 7231790286609372577804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211535)) (node (node (lf 84122774184073) (lf 112162400469046) (lf 84122774184073) (lf 84122774184073)) (node (lf 4765294659) (lf 137998776467478) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 765694402843934742) (lf 15772475619) (lf 15772475619)) (lf 3211583)) (node (node (lf 12013854883) (lf 13690994764) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 1130514568553513002) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224435015574619766954) (lf 909834881834975268) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3342697))) (node (node (node (lf 110511187370117) (lf 9371927857734559154200) (lf 110511187370117) (lf 110511187370117)) (node (lf 1450033) (lf 1053967664244621408) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 5534653800828964536328) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2007261)) (node (node (lf 83418980732527781374738436) (lf 918828890037256236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 1130525561656688652) (lf 1515577) (lf 1515577)) (node (lf 1558295504352788506) (lf 675616916899020812) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244315)) (node (node (lf 10404368996933625331722) (lf 8486484158687564480566) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 55530505183301) (lf 1103503964831989786) (lf 55530505183301) (lf 55530505183301)) (node (lf 134156258156770) (lf 7453277321781414592534) (lf 134156258156770) (lf 134156258156770)) (lf 3457353)) (node (node (lf 10847144912192639614982) (lf 126458199326806) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512009) (lf 138000521297968) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324271) (lf 8191183122324250886182) (lf 69826438324271) (lf 69826438324271)) (lf 3539315))) (node (node (node (lf 112711552835717) (lf 8486322014807327686684) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550856883) (lf 1130485978969063432) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 7453178234893030866952) (lf 14430134419) (lf 14430134419)) (lf 1148555360443547838)) (node (node (lf 6641530511650192507012) (lf 117659824472116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1414162721943142426) (lf 1130512368053829652) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 7305739392490930634764) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 1946378253) (lf 125356808634426) (lf 1946378253) (lf 1946378253)) (node (lf 112713432342661) (lf 138001997414436) (lf 112713432342661) (lf 112713432342661)) (node (lf 127008828350631) (lf 8191264178321450680342) (lf 127008828350631) (lf 127008828350631)) (lf 3342673)) (node (node (lf 12349472904) (lf 139653278580836) (lf 12349472904) (lf 12349472904)) (node (lf 120410282221763) (lf 1103489673596534846) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 7674737340853250474026) (lf 974931) (lf 974931)) (lf 12482723851))))))
set_option maxRecDepth 524288 in
private def p32480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a427bac111016a02c45744f579eea3d5c5644f7f8266014a7bec6530ca22efc7448bbc9ef7194c328840b1eb610447bcc02700e93dde3f086fa9eeb08b41148b6c9ee71bbc7b8c7e10d513d7e0348f5e9edf2e847448b9e9edb012c04c8f1502313dae05a8f5e9ed3026435e868d8d1a3d9e38882669ecb094413347318fea1cc27b1c56d0ae630da7b0ced7177d3d7e0ce8b489ebb0ac44b44f5b8ca61944744840b15ae10946174f598caa193c178833a9e3b083c3818f1d04c53d5e1138ac29eab2e842b98c2a9ea71fc43594f518ca619445a48b5b0ae63a245ac4f4f973e15ac5d54f4d8d7a026276cc6091db21eaa52dc66d14b53c4e78986fa9e9701347984f4982fe3d1e04c80751e8b1af43f786b09e8700ec041413f8cb619647a08065027e064a7a0c65b0cb200ec01e81969e7f11342288c2a8d3f1d7404c869f0d8d1a6e37b86ff0d1a1a6c352875b1e193cf636080988d2b026435e86c10d1a1a5435287571e1b3c3402b4f3b81320e9c3608f398fc21d5a79bc04d009e2e7a79ac1dd1e6706cc1114f3183720772769c6530ca23b4a797c6550c9e188430a82d906753cb61a184a507593cae32a864f1df13ca63298651089a11445eb8e8917a93c9e2d3834309ae0ff2792ce8918653c8e36881109e432d647448b5a9e3f014c00181109e3b1fc43894f1b9e2a0262788cf1101313c663f086d09e2f02a47634f158da23c4e3f086c09e231b0c73f81109e1f1a6c38c4f0d800e0e9a785c5a716653c26034806b16951ca6025828f02620ba408887291e0f1fbc3664f0582f605f4041804115d53b8e0258ee29de3012c01580a302663b1602980991d8a1a92370c7cf0dc12dee5bd8a8707822dfa5fec6550ca23bf2101c65b0cae195432882031de22ff4781c2411dfb06f41114bfd8caa193c19d8ef11df62ff45c682a9059e2d0c02581351dfa0444366868d0d4a07bc55a802b0146014a780c1b700d610bc2128c27188e00e41a080149dff159c1d64efd816a06745b24efb8caa193c161833a9de32eb477e8be11dfe080c7788237178e094c035804d0caa193c0d28c591d7e026436086950df63bea77fcefd17c2195432780a3156a068419d86210c2a07cc16c4efd971a2eb40da819d16ca01a477f80a91df93bfe75f81a518b13bf6126804d0caa193c04c86c10d2a0cec37d82a903b53bee7648ef985520cea77bc13517f9239e47386f69deb1fbc37b4ef18406196c32b8ef1048d3bce3f886dc9de32b94101809d00ce089432a86530ca2088c5c68021006206745b2817f00e61ac434686db034a06842078c591686311c05a84d702bd3bbe3f787529ddb110c02780990d7a1b0434686950eee1d5c22e850107493b9636e88d38fe21afa348c6570be9080e7728bfd11a63b5c5e3806b034a06840ce8c5916862d9475f81351d8602d4101809d014602ac5728ab518a600ec0438411084a10bc6238c2709ae0d040af83f70dc21f3c3b44203816a012c03586550ca6194432786910132080c10289b102ba267c36d85030d1a1bac0d74691816a012c3484eeb9d8a1baa774c6550c9e0cea772ced7178e19543278ee517c20cec15482c505862d0c5d6804b0372094c0f981db171a2ad437b802b014604cc773c68d0d4a014a772ced7178e234c1138b8c9dc702d404c86918d7a1afc360868d0d221a5437586dd0da206bc0af850102253b860ed8edf8da61f3c37e4edd8222014c76dc6cd11cf1fbc35248e38fe21b22469c65311a6238c4734ed98fea1f52473c6530ca2193c30f8615034a06840ce8c5916862d9426b8c471d1230e425f84a511cd3b5e32a8651043d3b560558c529da710942054ed18d361bfa471c6530ca2187c30a81a50342067462c8b650a16140c26b8c471d1212fc47147c38fe61f0a767c6ff1d9b026434d86c49d97195432782c506753b260dc81da9d8f098404c87111d8b1fbc35e4ec382f605f40bf8b0f15ca3b0602080829d7f194c328844f08963af661c8e89188d3aee328864f0bd53ae62f3867c9d633ac439847eb837e070431446a38d461faa75bc11f05b11c763f9871c9d6718bc7594eb58c720e7c2544eb384ee0a82758c7f50e353abe316827901ea0a82756c46d09190af608682bc8fb31f6430447858fce1e12755c4db05fa3aa63ce87a90e713a9e3c087958fea1e52752c15905fd1a863c884d90d421e62751c4db1d4318243cc87e70fb13a7e25487810f1b1fd43c6430d8caa0c2c186828504393a7614987230d461e24246471f8fce1c7a74dc63d09553a6623784da9d2f007400f85489d2b071410e4e938c7a3a4608684aa9d1f11ac2454e8d802e007c1c84e8b869a101a744c34d081d3a1e13186f70fde1c42187c655062a0c3a742c655061d1cf63f7873c9d070ed432283b29d031d6473fc7cf0da539f61898279053d39ee1f380649cf3030c24247a18882118228ac44508c214543bb87ef0f4139de46d8315130939d63f787769ce72a9426b8aac9ce318bc2b24e67868e399a737c3d51cdb0d141da4e6b87ba0ed2695c34d068a34aa734c3e300c9399e21084069ccb0f741d94e638ba6187c3088e6189f60c743344e5f89f619a272ec1bd0435396e3f287ad8fe61eb272cc3f109bd395e2c28e5488f311dc23c80229cab06f40f54e538a02394623784d89c9f1164726c39f07a1) (ReplayFast.packedGroup 6 0x5e4207817b174201b47f787f10d6601cc5628fcf1722093c7634fef8dda06b27efc7ff1efe3bfc7868133033a2e64051804900d609547624f7f804e00a45628f9115d93dbe024802d079a015277fc6530ca23dba049cf0d0ca6193c328865517fa3bfc049844b08a611142278ebf1efa17ac2c28c2b186e30bc205840f1eb604cc21085ef003e009c60c8bd502f20f34114817b1f8d3bfe7ef802b1dfe1d4c3f786a51e1a01240518f7e9fdb09745e34fdf9dfe1d5c3f086c1033a01247ef8b7900d609540518098976b2edc1578bb49e5b301c1578bec9dff3c347968eff16f7012402886530ca22e04744840f16fe0cf41a384a516f60e927efcbfd16d93bfe7868049033a0aa47968eff17fa194c3288fdf177e3df420784a5178a0cf47f64eff8ca619446038e89081e3014010833d094a3bfc0f54fdf80d63f7c7864fed878e0e92796cbfd1e1a3e640ce806d1e5a169c5db825d1fcf3bc45b64f2d9e1a01247f38fed0ace3cb45c6858516fd3fb632786510bd62e327f3c06d17fa3c340ce864f0ca23f9c2f5806d17fa01242b38f2d0b0a30147ef8bbc9fcf30545e38fdf84aa3bc2786c7ff1f32067c0ce819b00922c645948b3b17fa028c7ed8b1d00d6095404c86bd0d821fbc3f086a50eae3f7c1548fe71666169c7868b429fcf012432986511d12103c5988021067a0d1c0f58b2d0ace3f8e1e083a69fbf066c0cf8b3b1fb6067459487ff16322ff458e82550146012403580990d861f3c3a186c10fc21d5c35e87ef0d4a3c345a18673065d3c36024864f0ca217ac2c2856716622cfc1e38f0c9f27149423147ff833e06740cd80490ffe3e4c5948b3b014609647ed8fe31fbe026436087e10df63cce32886551d92076c7998b1c9fc7066c0ce8f931652096405187ff0c4218540eb82dd00922c843fd8fe29dbb012478f87a50dfe076c00780051db93e4e3ff819f0092194432a8f9304b2028c7f381331e3e1e9437f8ec903b63fae7998bc29e3f012435686d51e3d3f9e7c982590ffe012432786511fce1f3c36186fd03b607840058567013217ac7f4c4531d7d3f9e3ff8fe91fcd3c4e78981e09fcf1ffc0cd819d0c4218540eb82dd0ca625127c9c7ff03360674310861503ae0b740cf80490ca6193c32a8f93181e028c09980530d4a1aa435587ef0fc21f3c36686ef1fd2044408b8963015e14147f34fe98de21b4c02486530caa04cc0888117015e14047f3c17902f606ba7f0c6c31fb31f3c3a14fd78092194c32a8133022206b40578fd88fff3f5c3ff4eeb81323bac0d847ff833a066c024864f0caa2ca405182591fc23f547f187ff064a202a7f1c19b033e2cec7ed8f689fc3066c0cf8b3b1fb60674594825901463e6402486530ca219547ef80990d7a1fbc3588fe1157a009c7f1813715ce02fc0bc817b00ea01cc208822508163b5c5998b1d082a169c7f2cb370bde2d0a7f1c19b1fc22af4013819f16763f6c0ce8b2904b2028c0248fdf1d893b9e77386bc9fc3066c0cf8b3b1fb606745948259014601247ef80990d7a1fbc3528f9115ce00a409b80529fbf01ac0338b1d1fbb3f3c55e4fdb8ca61944225844f16663a245984fd7833a012432986510caa0adc7c980a30266014c35286a70fde1fc435e86cd0d663f5c048824d04a62f345db8ed71f9e088c1128ad1003a01cc7ecc17b02f13f5e0ce81330146067c60780490ca619447eb8af90162044c2528c051d12301c036844b01313f5e0ce80a3033e303c02486530caa3e4405f8ad102f2019c0bd8099089611142278f7b180d3f565e682b71641234e00a809911a61a3a383c7a50e0d3f4e5b282f9178d3f462078bd68e9f1f843a7475d8e8e1d727e7c6510caa08dc10f4f459e8a0262772c6bf013139d617c80991dca0572364c09908c639d435e40dd80520124051817d00aa1b2406e4fcd816602c45a4819b16313dd632986551eea044405781789f973dcc0d64fc985f205727e3c049013601cc02a8fc59ee21ad27e1c0b502213f0617c820c9f7f11bc28084da9f7b140453147338fe61cca7ddc049014606b40888fb99e321bba7dbc77f0e8e1aea7dac7070f4a1ae27d9c017007606640bc46a38d461e223cbc7f30f2d3ec636280989f5f2d4c0cd8b288f071fcc3c14fad84e20a4a7d5c27105f93ea62078c069f3b088c5db4f9b8ca219544c1864f0ca23e6c7ce4fa78fc21bec7644fa58ca219544c14fa384e20a427d0cc07089a3052346c68d0ded3e7e2ca892a9f3b19444a64f9b864a281a7cccf990ca21a145024f998c9e19445034f97844e2d127cac0ab01313e4632986551f213e4e3298655004e00a45688af91f2302fc0c381789f1f10bc04346c98d921fc43534f8d9696169c5ad4e739ce62a0a7c5c1a105b13e2630e86150c9e19447c3c58f0bd53e0e79b8b8f177a07842b78bc49d771a443278655067607a475d4f819dae097c32786510caa3e0434881a1033a06942f58f091f0607a419d4f8580962a345e28bbd02660f1c02d4f838ca6187430a865116322e3c5d3858f0096092c0548e891d8e112c5d04f6f889e112c7b74ae995d22ae40be8abe95d3060c0bf8ae895d72bac0968b149f033e0476b80a9049a075c026861d0c2a193c32881a50bd606742c78f0907363e0c7638f7d08962f0a7c1c24d009a193c32885eb0ace3a1c7984f8184be)) (q (ReplayFast.packedGroup 6 0x2c842f78b369fcb1ffc58c82530d722cec7ed80931622194c32786511fca2ccc52dc4d70b4e296a7f2cf330092194c3288e89081e2cc419e83470ae62cb41e083a70eb61e9437f81dc9fc3110404c4f9b8ada2cfa35cc7ff03462c647998093162201a40d28b2904b2028c310861505ba0124329864f0ca21ae40ee85671f3617ac5908b430ae62cc47448b33089a026435e86bf0fde1fc435887031fc22c7417c85a704253e6e7998093162201a40518b2900923e6c7b58b430bb23dfa799c6510caa06cc0dc822316391ae602487ff03460694594809316222c640518f3304b21bdc3f787110d72099c7ea46b983461ffc0518093162201a458c81a51652096402486ff0f4a1b1404c86fb0fc21d0438286b90ca6187430a864f0ca23f8458e81b905f20cb410985dd168617ac2f7858f166e3a242208b329fc3024c0d18b1100d2028c3288655043e3f3c112832715793cce03482590ca6194432a8f330dfe1bdc37d87a50fde1f8436287110e82026419482f9163a088c10f8021044a103c1308b33164211342208fe49f773f8404c468d8c9e19442f585670d1a07827bfc25b009202947b44f6b849a193c32885eb0ace1a340ee47f3876a0eec02b47d78fe61f5c3044f5f849a094c5e68bb71eb309ac10f4f2f84d63b5a795c2250419217e329864f0caa25144f6832512f51ffe32786551efe3be442f8f7f0ffe06945d38eff1ed63d7c0498b490266028c0248fc31f761b34369817f0fde1f3c56286eb0d863f3c0d88099171e149412b8ba30bde2eb242fcf7f034a1ffc5d38f6b0266028c08580490c3a185432786570ca23cbc34885eb175617ec2c7885f00b6014c7b783bb004a009c0148b9d158a2bb4217834509360e4242fc6a50d521fbc3f086cd0dde044c0d886530c9e14042828f5910bd1ffe79587fe9ff701244074f7f8266028c04980491efe3ffc5a980b51f863eec366817b0fde3de43528ffb00a93ffe7bf8fff0266028c12c8edc9fff3dfc0858093034e04cc051804916922e6405a8fc31ffe3eec3688ac502f605f43f08aed0e823b048028b8f04aa400617c83289eff042c04981a70266028c7bf8b4917323ffc562900102f605f45768ec1200a024c5a48b99171e0be432a864f130e1a144c25005844a01247e78b9116d2093c015826100a6400e7b88714a0033ffc5628093169204cc05180490ca219540d68ffd0de20c8c17c87cf171e1c5c10f8fcf044a09845c84fff81262d24034813301460124328865502fe06b47fe86f105f21f3c5c786b7043e089401380729ffb02d40348ee702b93dfe7bf82b71f3a3de47fb8ffb80562de27fbc09316a602d4034813301460124329865100aa1a943f7868b0d9a0054089833d093e103c6038341068630046028ff587ae0eca7cec6510caa06cc0dc8f9c9ef3042c04981a70ca6193c1dd8ff518163de460083c1180a12d42904ff5878a3fd425a8c049ef3024c5a980b500d2042c0d38133014601247fb81130d9a1fbc3588ffb08ce10442178f7915a13fee0be817f15f22b440208ff9885e02127fbc6530c9e29027fac3bb078a0f2c6028c011fbf0d141d94f7f8cb6196404981950caa193c154833b056e2d4c05a810b034e04cc02486530a42127c08986cd0fde1a947bf83bb096a30141e083c51802302c7ebc42f08cd3dfe0998f2381463c36024805a9dcf194c32786df0fc21b445a2c1131483127c290480f8056014a193c027064d1ffe049880f168a04cc05180930092193c32881b51dba3c7c12d87a516ca1bfc3ff480f809204cc7e186d30f9e1bf436687ef0d4a028c32786511dba014c12d800500562e343ffc1df0753159c2f5432782fe01ca087c5eb17c1024e32986510caa067c3ff8f0d0126043c5d38fdf171e3b5c1118225003a00840bc840f02f62e8403681331efe028c0d68fbb0de23f343e78aed0d6e3e440398ac4821f3c340cf819b0cb6194c32786570ca22ff408783a9064e112c2298445089e3afc7be85eb0b0a30dc6178c2b0bde102c7ad8ed3084209145ea8465183208a41e688cc8753194c30a86510c3e01ac033806d15922efc7be8e891da6129425f8bc10a4a203a193c10f17fa024c786819f033a066c02483a9176e028c099832701321b0477387e100063c8a193cbfd0c2a193c32886550c3e09741278bc7176217ac2f78585178212fc5de8525094a290419389949dcf3c3409980a300923b9a1d4c0a3033a3f5c7f98049075202627f9c25504962f327ebc10f1e1a3e640cf819d0336012430a864f0ca2195430f80a30752026412a8257041630542f585ef0b0a302c25f8c050a4a12944ca43a981260ea4786410f97fa024c786819f033a01246078bc3014601ac12a810f01320ea635e86c10fde1f8437586d11fad043e5fe819f178601ac78681330ca6194432a8ff1187e3a242078c33003e0d1c221845102f2308c6258c5902f600b41e08ed315be17bc7e3822917b5024e78687ff033e067402486530ca20aa40498ba7181e2ff40518133178601ac12a8b87005606dc77880530d4a1fbc3a9868b1fe230fc744840f1866008419e834703d600546118567021e0f041d44ff18c9e1944224844d186631647f7c5850bd51ace2d38c3e81273c343ff819d0092194c32886550126028c5cc81331dfe3dfc7ef8b8f1dae088c112801d0042) (ReplayFast.packedGroup 6 0x99a75dc13316293066024805b1ede014c1e38c19004a3e3c56b4c23864e193c32885eb0b0a1ffc5fe8051178606940d1880b163a099c8018f8484cb195c19385fb0c9e19442f585850ffe024c5fe8f090092196c75d82451da609945e18bbd177e0694224880b1d8d099632b83270bf6196c5fe8ebb048a3b4c32786510bd616143ff80931e1201241258ebf034a09945ac8c2316b53afe193864f0ca217ac2c2809317fa3c240248c33187e308e2248ec684cb092c32b83270bf6196c5fe8ebb048a3b4c32786510bd616143ff80931e120124329865518460be4763826512f6260c38a871307e61f843f88c4318561aa438183c7041a001402b4ebb864e193c32885eb0ffe2ff432a8f811016308c46488dd064a07a44624c23864e193c32885eb0b0a01246078c13180a068c1e38b2904c604cc38c805b0f4a1ab2433c2f911911ffe1938bfd0126196c32c86530c9e195c32887ff088a114c225844f18463afc7be85eb0b0a17ec6158c3708163b4c7338f5b08ca06541228c1902fe08a41e688668fff024c1938bfd1e1201243ff8f6910173fcc1278bb68fff3aec19346b997fa2f141258f68864f024c02486b910161ffc5a48ba71dfe01a405180990d7a1fbc388832704ce2e42193c7ff0146024c5a480691016012435c8ba71dfe026435e87ef0eee0c9c2f78bab17463bb629283cf08c51ffe405864f0ca20c9c2f585670d72024c02486550ffe2d8403480a31e423c945ed8f6b036606e47764f258ca2193c2f586530c3a18542f7858f18963a242208c3e9e43026436087e10df6194432a90051e623faa776c22317851ffe405864f0ca20c9c2f585670126012432986550ffe028c6118c27044600840d9840f200a01b45ad4c279e122d2c0dc90049847194c328844b089e3c823ffc0690ffe202c3278651064e17ac2b380490ca6187430a86550146163c1cd8e89184606cc00780050372088c7be844b09ae026435e86bf0d821b0c3f787f10fc21f3c35286dd0df61e8c029816302be078419281ab0a25308e80281dd088a112c37b8c3d0fde17bc388826717ad1ffe405864f0ca20c9c2f585671f36068435c87ff00923ebc7ce8c0f00d2028c8028b9d8ca61944225844f180e3a24602480b8ca23e6c0d08655101609647af480b8ca23e6c0d08655173209541278b8f1eb22e42193cf9b03420c9c28bc51704b609745cc4517975a096460a432781463e6c0d086b90126012432986510caa0c9c5d68b65182a316475f806901321b043f086fb0a2e2f1c11180210366103c62384d703b60aa442f451781262d9403480491d7e026435f87f10e061b74329865105f206e410682251d8605740b080110006135c6238e890816103c61c8411068e3d246138ae507823b4c7768c52864f028c7cd81a10d72024c3298651064e2e9c6078b610a2e2f0c17c880b089a114452dcf25187d202e28b8bc30372024c5b080690092194c32880990d7e1b043f887e10e061d5c10985a7187e3a242078c33067a0d1c2b987f39fc6308a28bc09316c201a402486530ca2195411180210366103c5c38c3f0056113480280990ace15cc35e8c330fde145a193c0a31f36068402486530c9e114c19387f3101601a404c86c10fc21d5c5ce8a5b17322e8479ac67309ae27b252dc453009201a404c86bd0fde1c440d08a5b0ca219545db8bcd043e08941314a5b8ce601a422986530c9e27b47bf84d717ad202e7cd81a108a6024c3278b4916a62d34339880b1efd1fce1938453012601ac52d8b491efe2d32193c4530146024c02486530ca20c9c7cc8b490fe63c245a58f8d0132169c744840f0d823d445ac833d068e1f845aa87571fc51fce04980490ca219541118fcf004206cc55f8067004e026480286bd0ace15cc3f78b590a2f1a943f9432788a6028c024806901321b043f0875714b62e7436187cf0f461af43f786a50d623e6c0d086510caa3cd47ee86730a2e135c5df821f1f9e08941938ad89fbb01a43288655176e087c7e78225064e2b4228bc0a30c3a185428b8513093e14947ee8bbd17820f6c7f2c58b076d3f76049865b0cb2194c3278fcf032a22d40d5817f1ff62b0a79ac4530146012403480990d821f843ab8a5b173a1b0c3e787a31f36068430e86150736164c79a8b9917423dee33984d70a4e144a79ac453009201a404c86c10fc21bec32886550ae63cd4329864f176e2efc33984d714b12e7602486530ca219541f5840f00420cf41a3822317722e3c7f28f7c94b7114c051804900d2026436187cf0e861b043f086fb0d7a1fbc3588f9b0342194c3288a5b1d12102c20784111fba0d1c22a8ed3173a3ffc56b817f1ef52e760348b9d158a00b40bf80749fff01242b98f309fcb15cc7f14fdd9f36194432981a108a6012403480990d861f3c3a18a5b0816104474486bd0fde1ddc7ee8c0b180a14941e2845c94b7194c32786511fba296c6034fdd8ce60be41964fdb8b4e267a7cdc6b90ffe024c0248b1116322cec0348f331fb63f9458e8fff1686096c7cd9005014a026c7ee8b209fff1ffc0498b110d722cec32886551fca2c7458c821f1fb63ccc03480490c9e17ac2b38fff200a09341358b20a00b3b3c0ee4fe58ffe1ae459d8fdb16323ccc0498b1100d20124327865104a63f945a185eb0ace077437f87a50d8a02647ffc0a5014e))) (q (q (ReplayFast.packedGroup 6 0x1af435f87ef0fe21a9436e815f000602d45948efb164a04ec02a83c7167d3c9e60087f30ea6082c049832717fa3c24024815b1e4e02645dc8f2b834a3ca65db825718292ee61938bfd012601243298651034e080c12b8b1d1786129426b8995177e1b4c20787cf067a0d1c3ac83a507822ee2793c7f30ca6193c36087e10da2262427f81a51e431ae4782ca411329262636087e10da2300404980490c9e19540d389891df304cc596cef91f85262660086530ca22cec26b8b33081e26241a38b2c98031fcc3a9820b01260c9c5fe8f090092042c0d086b9176e305412b80990d7e1fc43b28a3b1e4e301a51dc093064e2ff4784875300921fcc1058c15176e095c04c86530ca2103c4c48347180128de0ac8155041e0694105820f040606841cd832717fa194c30a864f0ca2187c25f8c570bbf095c58e8bc3094a28dc2ef8a3a98af083c0d083271df61d4c0498bfd1e12012404c86bd0d821fbc3f086a50da2203c4ca84a51de22e1a407c049164a04ec4078b14841f05ec3f987530416024c1938bfd1e1201245db8c1504ae05f40bf809915f22b4435f8ec10fe22de4112868f0e06083a627c6590ca6195c32880830112006c021840f08692dee049832717fa3c241068211036e2e345c385a716f51fce10587f3183f195c2f94b8b81321af43f786a500ad2d5610580930ca619445f0840f13120d1c5aa4b638936050c2694b61963a2af458a8ec1158706dc7954995809204cc08947f381260c9c5fe8f090ea601241058ad301321b0c3e787a30d7a1fbc375899517c22b0c5e38bbf16c22d8c35e87ef0d4a0c9c5fe804902f605f45778b6d008200ac7fc87f317712b0e105899517c2024c1938bfd1e121d4c0248ad301321afc3f8870305f22e2c106822515852e2e1058093064e2ff4784875300922b4c04c86bd0fde1a94087800515c60f1c02b4ac3841626545f082f901260c9c5fe8f090ea6012456980990d7a1fbc352810f15860f1c571c04903da2e2c5718bf89587024c1938bfd1e121d4c024820b15a6026435f87f10dba1af43f786a500ae000c013802b02ba3c145614be1864e2ff40498bd59f323e345b24b838b4e0ff25b1cb451ef62f0a5a2c32717fa2d125b0c32717fa024c5a5865b0cb22b240ca817f116a2f0c5a2c1a3163a04cc0d648b58ca6193c33984d711692b4e12a8fec932b1d4c1058093064e2ff478480490ca6194420584211da610444ca8bc7177209744c48098932b1d4c049832717fa3c240248255013226245aa8ad3004e3d224c4c6bd0fde1a94024802d0fe70f0402b475384160e6c1938bfd01260124228844f08861ffc5b28bc7040631646298ed3182a068c57282f9168605fc2aec1331ff9082e1cd810f064e2ff404980510c1a194c30e86570ca219542f7820b089e11242218c4b17822d746278c3d034a0f1c2078c0b068e0be41f4855d183e26242a98b828417043c328864f0bde17ac2b3832701262ff478480490ca6082c3f98bc5189e09541e280990ea61b0422f87e108221d5c20583a70686310a3f9c049064e2ff40498f090c9e19442f5856704160f1c32989950fe61d5c3ac87e10f9e1b04369809904aa2d2c5e181a30a422c7424f8133016a044a3f9c0490ca6193c1d583a7093e0d0c29087f2932b01241938bfd01263c2432786510bd6159c10583c70ea6043c2f78f931782095434a47538ca619443bd877f0fc21d1c3ab86c7074e026419e834304aa103c5df42658a4a1b22105c10f0ca2193c2f785eb0ace0c9c1cd809317fa3c2430a86550c3e09947cc8b5316962d8c5ae81a1034a0f1c25f8b1116c21494252869504162652132c10f0ca2193c2f785eb0ace1d4c6098c4f034206941e28b3f04ca315a3a9c3c70ca2193c2f585670092194c3a984ff034a1ae409980b517aa0e9c3ac87cf0da62d125eac00700263fda3a9c3c70c9e19442f58567064e01245ea8c0f1df62fd409d805b0d4a1fbc3a983a706861fca5eac3c7021e194432785ef0bd6159c0248be103422f54132c0b504c92f86329865118161494231877b0fc21d5c1d3833d06863ea25eac10f0bde0c9c0498049034e3bec59b8b250a4a04ec231805b110f3dc43bd4265809204cc443410f864e024c024864f0ca209945a6810f179a06840d2869116422f6c2f58eff026602d42b38bdf17aa0f1c2278887894a044c74083aa821f0c9c5fe82651762024c5a6865b0cb2194c32b86510caa0be40878f2917c23bfc2fd8bdf17aa0f1c2248bd708163b4c2328195159a05fc443410f864e2ff41328bb101262d3417c86530c9e194432a810f17aa3a245eb8eff17c226c62d3866f13613bfe32786511fdd3aee12a82f90022004c0b183f50425043e049832717fa3c241328bb104aa012404c86c10fc21d5c329865117be0f1c08783a7067a0d0c7e8410f8c9e19442b3856b021d1a5602486949847089c13047f38092194c3288c3f1d12103c619833d068e1fca60cce89187d083e1938bfd176e024c78480490ca6194401581b7002a083c19e85a71f512b8e09d880e84cb195c13285f48fff3cfc61c8449188d1ae660781a3165109963ff82651846089c35c8ebb03462e1a35cc265184608a41128657064e17ec32786510bd616140498bfd1e12012477f8c19186e1ae457184491da6310a77fcc2304963afe35487e10e2a) (ReplayFast.packedGroup 6 0x19541fd85130d9a3a244ce8fa1016a0be44d1899f02c6177436f87f30fc205fc22083ef0d262b94629898b1e022e32366cc390ffe111c0bf8f5a8a2705ec1fd805b064e082c08781a50d52068c0ab809317fa3c2402486530ca2026435e86bf0fde1fc435286dd0e061d944d885131d121b3405a816305f2301c7bc81331706001c02a46cd96522ccc75d8b828a27301417c8a3687f7016c193820b021e069435481a317fa28ec4d5405b864e082c08781a50d52068c5fe8eff177a084460282f900b5043e1938bfd021e1d4c10586a90406095c0d08b1d02660124327865516da00ac02986a50fde1b34596410f8ea60c9c087820b0e86055c0498bfd1e12012404c83fb1df606841018093064e2ff4784804901321afc3f8876502ae194c32889ab0a263a243d18011016a2e0c59947a38a2626ac32886531d12024c1938bfd1e12012404c86c10fc21b4435f87f10eca1af43f786a502ae203c4ca8133093e1e8c5c18ef117011e8e024833d000e0ecc1dd80548a27082c049832717fa3c244c48b3087f71afc3f887650e061b7478486530ca20fec0b0815f0022144c17c8c05182a3a245c18c068a271b0c3e787a30d7e1fc43b28bb7177a3df45e18bc707ee19cc20885130a4a2f04359c3db08cd0fee329865102f61f444d886b3180a3a240be817f180e2be456885a700820fec20880848d67194c32786510caa0be451b89a3133e3a2433986b29363305476182f9044a058c007820c8fa3194c3278bb717862f1c33989ec8ea70c9c087820b0e86024c5fe8f0900921d4c3e8877f03421d1c35486c78d8e02624c6c2f90c9e194432a89b0865b2cec26b8b3282b7316426b87f282af082c19386530ca20cb40d281a302ae1aa40ad898d04223a2477f855d9f420be42ae899d96861134599455d80921572108c1a3034a082c049832717fa3c240248b31042202d40998ee6931b2ff45de8eff14751aa6354825504ae301477f8c148d532ff45db8bbd1dfe2b4a0adc157065a068c0d2820b01260c9c5fe8f090092194c32880990d7e1fc436e870304223a2477f83ed02b6057400780b504263c2c5a1415b865a055c1f686c10fc21b440d284ff0ca6193c0ad82f91e410fb635e87ef0dd62d12108cb31177a301405a8fc882af0cb40d18159133a025c02d832717fa082c51d809702ae05640bd80931e1201240be817f0422111c2268f5b16662c0456c8c2b02663b045c08225005606dc10687050fc21a4c35486d1002a01544ca833d0776127c1d9421182fe025c0ab81590ca219543f98ec315ca11041f983ed044a314c4c68211171a3c043828ac38fc21a4a51dcf7d089a2f1a02dc20b021e024c1938bfd1e12012477f85ef186e2cc45de8c2f079e04cc51b87050fc2016a4cec32d034606941938bfd133a28ec5698f2894770cb4049832717fa3c2402480990d7e1b043f887e10e061b440ab815902f6068c049832717fa3c24329864f02fa05fc7828b6115cd28de0bd817d02fe2bfc56b8ec115862dfa4d5c093064e2ff47848fe7163926761058093064e2ff47848eff16622ef4602825513133bc45bf432d8416043c049832717fa3c24024864f0caa083c3a1832d034e1f44101825701321b043f086d113123be459d498993120c9c5fe820b041e024c19681a70fa2080c12b810f0e863c24329865109ae26ac744899d166526ae1058093064e2ff47848b31133b04cc771498981260c9c5fe8f09021e082c3a18049041e0cb40d387d10406095c04c86bf0fe21c0c329865102f605644ce8989186526760ac817b01260c9c5fe8f09021e082c3a18049041e0cb40d387d10406095c04c86c10fc21b443ab86bf0fe21c0c329865109ae26747448b3302fa05fc5808ad91d8208945bd499d82ae0564327865516622654280850b134d1f46087832704161d0c0248eff0ea617bc5988c370ef630bc09987e1079e016e354805a865b0c9c087820b0e862ff410780931e12012432986510342177c17c825501320cb435e86bf0fde1fc43bb86dd0e061d4c0ae8003001e084c3e88c3318b23a2435947d181260c9c5fe8f090092026436287a50fa21af43f786a50416043c306861d0c9e195c32a84d70fe619cc57180570abe17842cb89aa8e87194c32887431fd230cc7f88c188e873bfc2f78c33088a30ba196c17b064e2ff4105820f0342177c12a82f901263c2402486530ca2026435e86bf0d861fbc3f887cf0eee1c0c3a18753065a30cc62c89899d1205f40bf8c3f16122b7c2d38ec1044a0842196c5df04aa0be426b87f30ce60cb23f9c6530ca23af23a9c20b021e0c9c77f85ef186630dc7768c2e8bbf194c3288c05181e3a2426b8c06841f3df426b8bc28417024c1938bfd1e1201241058753041e2d945a58b5504ae0262107c7f304160c9c5fe86530ca219542ef820f133e26240d28bb7182a28ec2d38c069313194c2ef86510caa083c4cf864f13463004105839b0126187430a81a70406175c2c4899c841f177c60087f30092083c4c481a50aba2ca24c4cc010ea6082c049832717fa3c2402481a70406262404c8257177202d458e420f98021d4c1058157041e06945dc8c568bbf28dc60087f30ea6082c049832717fa3c240248f27167e0264795839b0ca6185432786510c3e12fc0d385df04052cfe60087f301260c9c5fe8f090092)) (q (ReplayFast.packedGroup 6 0x135c0ad8adf0b4e05fc44647d18ca6194432a89371262169c0ad46b9978e2b2445a8bc287b3016c32d8659156a39cc55689a3151a3f3c0ca88b514ed083e0d1810f0a260e6c32d86590cae1ae43a0820f1f9e10ec0ca8b7f07b1083e107898d09ae268c61747418c42185460046b980b6194c3278ab51ce62ab455486730a4a2942087c51300d2193c32885ef0bd6159c0878ba11886013412c86b916660adc3bb81b903c61bec3f0874120011dde32886551eb22efa35ccc3d0736068c5dc8c3f133e026435e87ef0eee3e4c1dd83c9183619be1a2859389760eca087c6510caa3d6408743d990be164c0ac8878821f188430a810f05ba193c32885eb0ace17bc289806915c619bc35c82f907b22c645d1804b016a110405580990d7e1fc436e815d02f609ac62743d980b60f6415b82ad14fe07cc59243d98372013432786510bd6159c2f786590c1a194c30e86570caa164c49b893103c610d41f986ff068a010c3d286c501322e0c1ec80650766130c2af83948d7301a45e08b8f163a11040558693809a0adc4d7466f8cb6196432b86550876065434982f90b261ae415b8ba30cde2b1235cc655166e19bc55e469397822e3c5648b1d082a05fc15b887a821f194432a8f59034617bc289839b00d22b8c087820f16c22e9c0dc804d0346193c32885eb0ace17bc7928be11895083e329864f0caa2f041078bc30a4a25745288325133119be0bf84151111177602d86530caa39cc5568c191551164e32986510caa24dc49883f1125d043e0d186210c2a049c16a81f300b639cc5568a8d05f2043a289c0691e6e3e243ff85170a26301c5cc8203180a3e741a185dd165202d42c985a710ce2de401880150d1e1fc435f809d0131164e2ee8b290c42185416e8b991f12080c602857300b62a6430e85930ca225a22eecb991f12080c60285730c2a18742c9865b0cb2194c08586b909ae2b4c2d38bb710ce3f3c0bf81951161144e30a8f890c3a164c31085dd1742311c7aa896d1f12311c7aa86150c3a164c32d86590ca6193c0d18c3f0ce6144c52c82f902b22efc45c8fcf032917767c485170c2a18742c987ff1e6e01a432d86590c42194432a866f05ba28ec2ee82011f9e087c1118195044a06cc34987d1173e2c644c58b69068602d40bf8031013a005456180728fa30adc5988abd0ae6027480246938d263d3c7b186938ca6195449a895f02b221fa2eec6150c3a164c32886550fa217745cf8b8f17560be42d386929477185430e85930cb619643298655175a2d0c61c82b718b615bc49a895f1fa605647e7819510fd19be30a8f890c3a164c31081a3147607cc16a885f09ae2e9c5fa82ad0cdd25b616e8b33056e252a2eec2b70bba0be458e47d18ca219544b682f90fa11fce02d8a8d05f21fca62cc05b156a1134545804d1d7519be32784d718b23d8c3374a3b8c2a18742c9805b0ca6193c5458ab5154239cc51d8aac95872b0c35a4ebb80b62a2c5548a8714ee09640188415014201de7a280769867217c26b832d056e2e9a4b4cc3312d117763288655056e2cc45a18aff0bb91fce02d86510caa2a2c53f87f31569315e5b681b503b530de329864f1786083c57cc67312c525b65e3861d0c2a193c5de859315f219be337896c98670ac40f98be495cb05fc5724c2f98b230bc629498d931a3162617c6530caa0be460cc525133130567d38740980307cc16a4be1815640125dcc0ab18792e360558c0a9707016c0558aa895c72b8c12a825317312b8e5718bb696ff0aa402d885f1ce607cc5bd84d7174e0ab45fa4b7b97420ab45f64b6189ae217a106c20d001e06e40b18ba109ae2e9a5aac0491d892d162248eff18092bfe57f8b42967f0f6c2fd480b9fe6202c5d84b2d8dfa3b22573c6150c3a0e6c2c98bc315f22b9a584c4550be52bfe2d38b1c95f32f1c2b98b8e95cf193c5e38b8f163a19cc15b896c95c709645c74ad79dde1a921fdc09907f61af2569cb990406194c30e86150ca2164c602857314ad2b4616a885e94b71f5c3dc4a3b8ce615cc52c4a378cae17ea4d1c6530c9e195417c8673134527b632986510caa30cc5e18c591d120be47ed8c3e93633ee40d8410f8ca6193c32a810f134526be7898098935b094c76448b582fe22d24d5c7550ecb1fc43b2499f8ca61944222844114b5267602480990d7a1fbc3528057000a40124c5cb8f1f9e2b124c4c41108bd219e5688fcf176d203e04c8f1502251d4e04c86bd0d821fbc3f086a50eae1d4c1d247f3856e1f462d389368f470f2c22e4753800e015a3a1c49f1ed91b3615b8edc82af1b340ab8bbc8d9b0e6c2248157177d1aa6127825917211a4e2b589ac8bbb15cc4d64203840630522aec02700ed144e623861d0c2a193c32a85931eaa26ba1fdc7ef0eee117a1f7cad9048a0fb61148866864f3c7c108c7a50e32099a105c6550ca2088c0108653081d055e30e86150c9e19445fe8f86821f264c282899881272f0c5648bc109ae3b4c5df405b81460c9c04986530ca2082c02d8b591d123bfc5f0405b82ae082c049832717fa3c2402486530ca2043c0d281a30d52016c1f782111d120fb41fd86dd0fe21afc2ae809887f7057c0b080b505f22ca21f6c32704160694354809317fa3c240248a3b07da02621f7c05b021e068c0d281570416024c1938bfd1e120124329864f0ca2) (q (ReplayFast.packedGroup 6 0xec5fe865b0cae28dc1208512822b043c08a8690827f11042268c52822b024c087865b022a2ff44058f090c9e195c3288eff027e17ac0ab82f907b207a442f82410bba177c28983ef0d1b02a404e8acc8a27021c232851300c9177e1f98fa48bbb19543fe45138cb619647a1814b03250fbe04c86bd0fde1ac41f68b71159a05fc018822b00e50fb67ab8ec687b3196432986570ca2195401e803b1e8200fc574843d111622341f8888882af2ec40ab8bbd0152084e0278f68827f043c51b411597fa016c32986510caa2a3409f82f9022a3bfc4c1897b146e2a841f88975156211942178973077e2a72087c09300b60f64049805b0426043c04981ef17fa0452087c09300b60f64049864f0ca2043c2f585671dfe17bc5fe8f090ca60fb45df8c3d177230ac6218255009e110c1e180990d821f843ab8a4107550fb6049864f0ca217ac2b38eff0bde2ff478481ef07bb016c5468b8315522a8455882550882013c1a183c31e75043e049805b021e0f660f78a98821f024c02d810f042707bc552410f8126043c0f783d8821f024c5fe85ef03de016c54682f90bb9024e0498b49009a2d6c036810f16a61aa45a680a904262d942268f68842702a45a98b49009a3e6410983f310be0aa4346421380da02a40268f68841f00fc73440938126043c3488bcd17323e741074093821e024c34841dd809a07720d3c65b0cae194432a8249043d056e34388a0822b016c3288655156a2a342d382f91305024e04986550ca2088c0d9810f022a056c5d04115821e195c32880930caa087c11181b30042089430e86150c9e17ac0d381a3022a084c2fd858f096a3992109c05b1516083e054804d1ed504562b381b300420064354805b0c3a185432b8a9117222c847ea804d016a078c2fd858f0dfe0f7473287a500ca127c36a812b0229069e01080190d5201a430e86150cae069c109820f0bf6163c1ee8e65023a0192107c05b155a112c10742138042016c30e86150cae2a445ed84d70bf6163c42f81271cc9083e02d8a8b015201347634093821e024c5d08bbf0372056e0268bd701523daa049c6510c9e17ac2b3810f0d5201a4310861d0c2a195c32a809303460b7442f820f02b60be41f6803b0bf6163c1ee806502560fbc10980a91632099c02589830e320fcc766421385f201a410943ef8d522e445908fd5009a3cc476f8fc287db016c32a8a8b14fe0adc496415b8346056a107c65b021e188430a864f0ca217ac04981a305ba217c2b386a900d2196432b8655048a06540ad82f9041e084c1f68ac48427013479881b9009a1bfc37d87a50fc21b14382821307e602a404c420f8c42185416e865517223f541078acc82b71aa45d88b8f163a013405482b70d1904fe32d8657048a016c546815b1521024e0878657027e0be42fd8093174e135c3a0413f971e024c09f420d977e2f5c32d86570caa0fba0adc05b0caa0fb453b41458d860262049c04d021e1aa403486510caa144c2ef809305f205143a084d70152260c1f980990d7e1fc436e8703041a089c5c341458076183432986210c3a185432b865517b6135c0ad885f05ba05147348bd10ac62dc45ef85531335024e01d806f08aa1aa403486210c2a2ec45e180930152217c225815b01320aa416e86c1028a1f8403286fb07ba3e0a2efc65b0cb2195c32a8245032a177c17c86b90e82135c1f68ade8e83194c32a897a8d73194c32a8acd17b605fc26b888a8bbf194c5648bc302fe135c44b451380b6194c32a8a8d1ce60be44bd415b8c421854568413f8ca62f0c5e084d70a4a2792087c6510caa043c5a9813f1eb22f5209fcb4904b201345ad806d0c9e194432a85ef0bd62d742b38441027e3f3c1118abf0366056a09fcb5b0bde2d74220864f0ca217ac2b38b49015609640268c26821f016c30e86150ca219540348513021e2a645cc804d1f3a04fc28b82031f42177c5db8867044600842c58c131cd615b40ad8c0a8bbf043c09f82031732301c02d8a990a26188430e86150ca2169c2ef82dd1652162c60981f30ada3d745f245df84062e641cd86530c3a185432881a30bbe162c609856d14ad056e0509004827f043c60385ef18161104328864f0bd6159c0348655171a3d645cc8f9d009a2b8c802410f8c421854087813f1742056c16e8b33056e1ddc623861d0c2a193c328865505f224ec49b85d70b1624d20adc10f027e311c02d8aa50cb619640d18741187e19cc0ad82f9177e3f3c56c819503e605fc5bd887882b7016c552864f0caa24ec0f98b7a827f043c28b85130cb61964310861d0c2a194432a813f05ba056c7e78223032a00843ff86b900d2016c3298651151629fc55a8a8714ee013415b844d006205fc04e88811e920fc443e47ff8caa19440ad82230042087c1128fcf0c2a043c28980690c3a31642c587f387be0ed20adc15b0c42185409f82dd021e144c30e87f3183e0f742c587d1896a0eda107c17f10ed056e3108615027e0b74087851307361874328865502b6088c0108c1f041e1ae62c58e6a841f016c329864f151629fc55a8e73155a0adc57c415b82b60be461987d082b72f1c5c78b1d056e30da09fc10f0a260e6c32886550346083c1ec83dd027e1ae400c803b0446056a35cc61d0c2a019408e8fe482b7194c32a86b905f2056c4f689a315ca222a0adc6510caa) (ReplayFast.packedGroup 6 0x158e3158562893b18b424e45bd8ca216f22dcc6510b710a8631782a0854f18bc153429f8c5e0a7a188c65506210c2632a830889df194c277409387d6024a360c62f1cf91afe1a683b28d7b016c55246b980b62a72354c05b15291a4602d8a908d1b016c546467180b62a2a30ac05b150d183602d8a7e8bbf016c54145dd80b62ac22d3cfcb00a5057603480b302fa057228bc5450045144e2e286688a1b1c841f7c7d30e1906461278266831f0644333818e87db05fc0be8cc287bb02a4127826287b33ee40d643a9809a0adc7e1432d8a1614247dd8330841b179434042039e3e069e3d28744827f09640268c152001024e03b819d00ee024c77441158e8e1daa049c0770c2a18847c581f301250266232843481270aa40498077034a016c32986511ce627a2049c09300ee069403680991f9e3b5c11281f300b62a0c7398a8714ee02d4018817f013a01cc0af86b1021f1fbc36d409983e6016c5458a8d04a6169c0878ab4812701dc0d28ecb041a194c3288b1916223ccc59d832d0896026404989e8813301dc76581a516220cb432d86590ca63f3c0ca8abd02fe225a049c06d0c9e194458e8aff04a617bc2f58b370ace02ac76781e280ef196c31086150cae1954049819b027e0ea416b8f9900ee2ccc796892d01322ff45df82090482231204cc077027e2f5c1d48ba10c421854049819b05ae193c5998f2d180e254432a892d0ff6012c127885f1f3202a404c8bbf1dae089478b850d033e30fa04ccec904123a1a03bc06d0126054c310861503360ea416b8f99027e01dc7d78be5179a012c04c8b9917fa202c5db8b790b4e089c1018b451e2d02660a98faf009601b47cc86530caa0ac41268945125a0fcc78b822504123b5c5db4077812604fc1d4806d0c4218540cd82d71f32196c32b885f07e60fc40d38bfd101609041ec81150096202c310861503360b5c7cc80771f22026208ac65517962ec415783ee8133012c05480991d8e0abc08a8bb487b301b40cd83d907b9069e049813f034d026632a80a91d8e026449686c104121f8457786d104250ea6049813f0752016c55281f117422e040da8c070d52066c599804b056e076c37b87ef0e22188430a82dd17ae3e6432a80a9125a098410482251ec10ea61d481f103360834036864f0ca2069c5cc8bcd18262de412680a9036a067c6078b9d200a159c2b685eb0405069e0cd820d0c42185416e83a900da3e64354885f07e60fc41ee86a90336083403b8f910a2602a404c8ec70d7a08943f78ed71e861bac0bd851680ef1a340d383ed159a2dc45d8822b006201da28bc1ad025a2bac1138aee8a2708345c88af316e23f540da8ee104250f760cd8b21162a02a47638225044e3b5c58e43a980da3e640cd805b0c42185454c8a9114fe093c02580a907523b5c5fe822505ba3b1c1f9885e87b32ff4328804f100a2cc477f8afe875301b40cd805b152202a453f804b075229ec058812d033e2ab422580990d7a1b043f787e10dd61b440d8811102260aa4280885e8753016c5468a910cb6193c32b8f9114ee0914114819f11ba19c45564213816204b4088413f80b604fc7cc81ef153204fc5fe805b154a2a3410985a71569084e0368bfd0c9e194477f85ef07520f720abc6510caa088a09fc093033608340a98f9900b604fc7d78a99180e2e640f98be505623cbc0368b9915c62edc76485a70dfe080c3d285ef0d8a302c5c68fe0827f3cbc30680930336188430a82dd02ae07cc30e85dd0b16196c14f8517027e1ae41ec812b00c6084c5d08c4717da2e045808c43051e15b44834213833608347cc865b0cb2183430f8aff0d22084c2ef8513033210bc24e84c9093e045c36987cf0dfa3b2462b46b98d86052c73d451383360834329865502f23dd40cf801f0da639ac3e78b2d0d7d0f663618e7a827f196c28b80930336188430a82dd1f32195c28982471f2204fc5f68b8116662dec58080b10e5104fe0368aff027e1ae41ec85a71ded1b0e01e865b0cb2194c32a8fb28d7f2b9c5de469190be2bfc1f88691127d1ae6106806d15fe04fc35f85a7161e3b5405886b88d7f2e3c5e38bc1178a0adc055856d135d1ae6106806d15fe04fc04c86c10fc21b440888691856e2e3c2d38bac8bbb024c0cd86210c2a0b740ab85ef03e609ac76b85138126066c310861505ba3e6432a8ae30a262efc5bd83ee8a27217c0cd820d1f32196432b806d07e60fc41ec8513042624fc21d8f910bbe3b2437f87a50d8a17747ca813517e1177e1098aed172a2da47e687288bbb1b1436a8099022202c40558b048a27195458c8b25055a0fbe496820911890f6630e860d0cae157c1068b8f163a2f045b68bc5056e02ac0da9005129e16544a44213855e0adc5ca420d8096013458c41579f32066c02d86530c9e2a2c5528a7f009a096403682b7021e2ad422685a7151a3b5c7e78225150e29dc04e803100ee0fc40cf89630ce62ab2087c06d009a016c32886550bde2aa45c1844101321b043f086fb021e078c0d981b904462a32087c64f0ca20ea2049c09317fa043c5ad8bd51dfe2d642248157169a3bfc5ac804f16a62ff45a582551e1202a47cb8ec682af043c049805b03de2a0a08ac22716e9043e0498bfd1e12043c08a8c070d222f340548bfd10163bfc5a2821318090456087809317fa016c08a8aa5041a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f861f885a897bf17545edc52f041216aa5ebc3f109b10af631e82bc97ab1dc45ac4bd18a5e08241f885ae979b11b406c8e9c97970a4c3c5c7250f152f1e27f867e978b082417f85ab17871d7c39b4bc18e8e15525dfc20902b23642558c44915612ef62368b010e692ed623d851909dd2ec65d88bb49773105c2474bb788f613b25dacd1d030633925d8c17d02fe32f234fc69f07492eb6320867e97573dbc76d8110974f010c0434ba3838607143144ba18c52071474249ab88920d0c1d689ab07f92e7e02681b50d152e7605a880e9733102420784f302112e46036844b0efd2e3e12c8f3c971b01045c3c237010d2e0e23d8b0e970314bc2ac4b7f882a104c65f4a8d951a0e925bdc4d707ed2de62c281ea96eb02c405a8cb0886710cc2e6808696e31a3c353480f8096203a5b6c5410c8e18a25b4c4510ad60e9a5b2cf1b022d2d8613b831b054108f611e808696bb14b42ab4b5988d612325a9c7410f55042623d84e88207042400b8102969b0d341da4b498aaa2d163c487c4873317242fd438f871e006c1cc4b438086109c1a3839096771c941484b378c0a1552301c7830f5a1554301848a966711d424e4b318c9212fa596c78509212ca613b82a28e131d143844b25870e158a590ceb11f592c76324811f05ad2c6629c85b8962b13cc20184e6962313d4587c16f09d12c1629e802296031e142464aff81f212723dec53d0f792be623a84e695e70c543344aef82d213a2576c64115d7067433f4ae981f60a92573c0db03092b9617f87310dc92b8e10c85ba95bf1cc417f4ad984320c22569c7510f352b4613882fe959b14bc2d74ac988da137a562c04d0eb63ce47688f3d00160772561c06d089a1dfa55fc4f309d92af61a28ff494b7296c2bb4ab580860212198c2f906612ac61a183c7155b0e9c554cad700ad2a9678386b09543093c1944a9d805a02941e68056953314fc2dc4a95849e3ec40d38328952300b41e083a7151b2b5c02a498b8146262a545c03b01092a1e23d84e69507174c21e4a7f855e044253dc2b7022129de352805694b300ac02b4a57804e05fc03a45178a8e145a528ca51088a113c71a4a519c8a110c71b4a418af616043144a3b8bda19a251bc4f90cd127b625d83db02520ecc4d7c2c1059226b61a8834f0c51268e03582551ce91bd618d829e8d331bd434c499f878e15bc02c899b91ce07721d4c2b707523b7c0ed46098c120bea4ccc349072108ee11d818b1e8526363c9879909b1262e04e8c6692f714040d74973897604a24b6c1b51ff6239c0ed496984ee0a7a4b1c3df00c9257e01383cb083201544aecfc500e924ee2e285be926f170433449358a72158a2dec5c10bca16f2498c2ad027d24be2f88668925b14b42ac49078136009c029416389aa058a43ec87d0d6d22e619f83a4916b172c33448b1835e01d47a986ec912f0ac4369488d8d961ad2445c5c10b7d22267b981ae910309c417d487f883201d243ec6f1035921ee0898e7f0d2d21de0c5866890cf0634218808490bf12d41d9480b868a0e42402c0210725182639d86088fff00ec73d47fd868a0ee23fdc4f70cd11fd602b86db91ce1b6a3f8cf7100ad1fbe31782f48fcf1a7438d47e18ade1f7e19f83a68487190433d423f8486199411f47dd88ca17ea3edc2b10db63b7c36947d98ee61bea3eacf711e191f4e75f80528f9f0d141ca47cd82fa04dc01485a68f6301ac11381b70f61098e13186ac8f8f3b6c02942639e1e098a1a4c34b069218a23e0c0531db61b4a3dfc13b0b4d1ef629d80228f7704cc36947b789760eda16dc24d04cd0b4e169861b05b51ec61258f1c8f5f013480247a9809a26ba34dc04f0d351e9e0358fc08f47029c3d147a5888a3e4a06ec0b301b91e760338fc68abb019c2ae40578092015a029c04900a50166024805880ab012402a41db809a076a03cc06700f1057e034815e82c701a40b143a7809e0e9a039c06700e50fe603683f8874b013c1d243ad809e0eb21d5c04f07550586034816083bf01340ef41e3809a078a0f0c04d03c1046602581188227012c08941178096045a1fbc06d07ed01d6033807487fb01b41fe420d8c9e08323c9c7e70fb11e463f387908f131f9c3d7472b8fc21caa365c7e10d951dfe3f78f4c8d171fbc34547638fde1f323a4c7ef0ec51cee3a4873a8e4b1d24392470f8e921c3a374c7490dd11dde3d4879c8ee71ea43c947718f521e223b5c7a90ee51d863d487608dcf1ea4373475f8fa61f1a3abc7d30f751d463e987708e9b1f4c3af47478fa61ec234ec7f50d391d163fa87c08e831fd43db472f8e8e1efa396c7470f4d1ca63a3877e8e331d1c3a8470d8f4a1ef2382c7a50e5d1bd63d286f48e071f3c39646f18f9e1bc2347c7f10d1d1bfe3f8874c8de71fc437946098fbe182237dc7dd0c111bde3ed86088d3b1f5430440158d3a005234cc69900291a5e34b80148d1f1a3c00a468b8d1600522d3c0a30092169a36ec049014a04dc014817d0b4d1b6e02689ac8da702d4088c04b02211b460218ff88d8b193c75c46c386263aba2afc62b0abd0a8e31782a2854b18bc15245bb8ca216ea341c64f0d051a0632786808cfb193c33e430b8caa0c2a33dc64f0cf519fe327867e89d3194c27445bf8ca216fa275c65309d513b632984ec89cf194c27345658c5615922b0c62b0ac1) (ReplayFast.packedGroup 6 0x23ba304c079160613cc27481090c12248a5b2c5fb0842158a491c92313e5182648486230c3211a4100867f0cf60c842f3855f130627844fd8a0104e218e4296860881a710fc3ee80d307292c0e27989a789d218443298af292471a1c503491d85c62fb2478c38b0ac501e603c84f30ca605d4478862b0cd208d42fd84210ac923c60ce83eb123a08040a9819b1dfa23c44f9892314c61a1453049238a5e16bc3e5873b15a2269c34289a4923f09ac3ee491d833a13cc329867f0c16190433482350bf623de23284c891e323dc48e891f0a5e16bc3e5873b05fe09b413988f105ba190c4914add80962d9256dc361170122b60d5884090eb349c2928d2889cb1a244ea407982ea034c03c8f5f09e6119427284c90c821a1c3448a0890d71a1c48644e583361394329886b0cc221a2435c4c90ca619a43078efd189e09242f7858a90d32e8c11140d38032088a03cc4f30ca601e43158669046a17ea03ccf5f09e610fc0ba83ff0ca6104403c823507fe1f741ca4079833a19a4305867f10d201e4111801d020e2b6c56e8183115a1a144554079872a0eec0cd8225044600740838adb15ba00bc06c80db01a61e7403c86b51e320f5c1f28a9f15563cc453e4869833a19a4305867f0c16184c0ce819b044600740de810705ba2b7456d818310ea21ac4348325181214946064add960e14945814adb95b6149456e4f5f884a3d7a491c9210d0a248a7afc2370bf52b961388ae503093a8e32a8ea293db05244f648b1813a22c2003c0a7000d30fe1af8c3e971f01345c7426181520982198c25506610ea612c83a89eb318d47b04f2b88aa3d7a650c3c7194133963168ce490ff028443f47dd8b961f724afc0a112bd1e9e12a87a68f4b02ac3d24f018152064206ec13701b91e76013879c9d2b11047ac4b83805e3caa5adc4fb1e012d2e27a8b828427012c109455d81361572105c06900da2d6c035820b16952c662e18b1898a703b462948678082219a2d9c5b31d293e4e205840908ea0d1c24e4b0f881610240108353161e08827c6c21d004210227c4c6ab0de2149c0d74f85810e006c2044f838cca198c7c0c16f09d2189c7424f7f896a2af27bec61b061108c60e882309ef70c847574f798c4a163a7bac5390b86157a7b7c1330b213dae76d80549ed309e4189830a955b089c1ee469b955a1a6a7b3c51902113d8e1b18b809ec311ac2564f5f878a38aa3ffc1470ffd0f6609a80b502fe02741ec4f5d836a09640ed4f5b88ea13a22a1c54300453d661a0841307ed3d5e2da8b989e5b04ec7964f5580720f242a9836887b30f6453f4f518b8a151420085b88d93093c05686c89e9f010c0414f4d8c5a134a7a5c4f709393d26308860b097d3d06236848a916300bc4584f3f897e132279dc0a9101d33d6033806d19e938ce1e08e329e6f12143144f3388220e42798c4a5022538ae71583cb079a38f2797c3cd182d3cb605180529e57060c04e80749e53192416e46cb81be1b2c36f48b1830622c2446c02f013a2232793c62309393c9627b8473093932861e18ca09c5b1a940294e2b9c560f3c7164c438b92310a790c5110e5a1b5a78fc1d1052e156e5fa855a9e3b094c7a54f1b8146009c3e047138de61c4a35ec5cd0cd1024e04986bc9e2b1c745f64f138d3a1f8a351c6a30c9932861df8ca09cbf14dc2af46cd8c5e397a2c8c2590d9916362c886170b193b160138ec49ac704cc6b1488d83062232785c6070c0212a2605c62b18151f1e01480b10f8e2652784c4030b713c1615b825916c93c062e98081087d3b260da8ec89df7053424d84d298c3060c0be8c60911b01d444680de9df314b47664aad802600145564ef7805a01541b48ef18dfe1a9a776c52d0aa93ba62e8866895230cfc54847e78fce0a42773cb3b16b93b8e37f836698d304d46344c73825a31ca63cc13b026604dc68b411983c63b7c08c4c6d98f204b46364ee1893219a276ec71d05253b5e09981371a313b5618986689cbf0c6c72f4ed389ea19a2767c78b1f593b3631c87d91d693b2e06c8b58800f1aac3ac83c5074a001c02a45b78b6a16dc2c44ec9849a1eba34dc69b03b93b0e18a830a8fe31fc43bd4ebf807601923b3c74f0ecd3af62138ebb868e101a75cc0b30302057a757c6430cf93a8e04180871d3b0c5c72f4e87816a046273ec04b1f6104c6058813114fd39ee23e8e7586aa18a2739c4e31d1539a60de821c9c8b0e342b14e358b6224561aa840891531d7c3cd48718e8a1c6a416c3eb0b5120764168859103a0364454485981aa036c42c482d905a21c406b89149b2309cc0ac8ea2944b14bc2998a249a3b179c68dc63f0cf533962398cd78c9218a262dc36118b314bc2aa4c578bfe180474e4c5385de2d82627c47b09ce2d3425f4c4b86be166c2aa4c478082021a621c5370ac530fe2cb852d0aaa106c61ec76b0f652cde38f8789166e0a4a5a4c52f169216a261cc52f0f561d142d4438586e60e140114c37990e375c1e08dd8986714bc617c55716772cec3da499b9336015a615c06303fd309e06b8b588d8b18fc3624c1f864219f260dcc1b19ba104c66b4c1b882a105c6b84c198686234a60ac36318271bec607c7710915302e2e48668980f13ec21d4c059a3605fc65d4c018aae2fd63a3872097e309bc06a829297db09bc1494ac395863d9a5f2c52f0aad)) (q (ReplayFast.packedGroup 6 0x34e0698fe4960b11b452f4925924a3162538c46b14bf0d8462d8925981e1eca48ec363160124562358a3881a7056c069886b8b9221aa20ec5c91229034e7dc80d30c823eba069cfa902b63ee420e8fdb1a3a0fac59685d501a6297c29785a90f921ddc538891d115e22dc72988b2923b036c492891d140529c67f88ff494bf288452f8a6b0c76259a069c5cb062e13ec06940798b9601e252fcea714431a244f749bd88da0d84245494b8caa3a72301c3630c0521ae7cb840e883b102c0adc41d0b9a17240ad886b1fb6347447e89d511b323444e789d1128207442ca826f05c63b9a435c15b0b5918262528cc682b7056c20e86631251123e1008acc82b710742e585cd07d6252c0ad889d0b96198c484860910d6123c510486b8b9229c43438a5e8c13173446c415b883a17342e5894b10d626f4582860903a20d8c580815a8c1310742e4860896131c343ad4b05883a2c1434385cb137d2c162e589c69603036c7f68b80937b10744de86870b9a23524dec41d0b9a23724d3cfeb0f65252e3318b0f1f05107620e84f31f7224a60ba833709d2186433f42338a5e07442d48b450465247613780db0a6618ec2d487c50e3e1e4c48e846b13c524964a589430a6611ac58085a8924714cc488c26f0c761a721c5c5650abe0e2c58248bf84de0a4245ec38b0ac922461be856482b7056c44c481981b22062119c52f17020d6421f85f30bf601bc2ea825f0b521c24119487997963b2a3b7c62706211d462cd8c5a8cdb11942f9441d934e22f448a876f1126269c33689150ede21e44e98fdb07d6273c46889bd12820744038826f083a1c8414882e313a9107629787510ebe244420e4879922a23f43b7c9a70cda22f43b788bf113a22f47ed889f11362194448892310f122fe43688bd89ea2c3c3c2476f8cda34744d383eb0ede22f44e188d913f628041b181d100e214b420f8c3d0ab1123e1b18071091d22f64d3866d0ede036c7ed83eb117a22fc4e28363124a1e1c24849258a5e1d443af841b12232c242d448bf87d6269c3368fdb0ede27f445ecd1d1fe11dbe68e83eb117a244445f892512520d8c038852d083e1dbc3c48f9f0aa922f61f589050a5e23ec1b188bd00e2107c3b687450b521754596c3370d012b9e33d85d50b511ba622a85d50bed19b62d68b2d0f0a1ba444e8915134e2cb43c286e910da21941f588911142226c29781d106c63d8c20487ab068e1d146e1866d0b51248e0e8826f05c62cec7b1478589ea0c5c7c046e98dd2248a3bac3531ce91ba648a89a710d61ba41f58f8d138a01c47f386088dd3269c43583eb1f1a269c46d448f81b6107c3b787750f0a1ba42478ae708d2054c2744f8d8d0a3e344e3807113fe3f9e0e883631fcd3e3634288dc945318443344a2194421a1c5144a7394e61a1c5304b2d9f1a269e18a8079134e2cb4204801b048b02141224ff7913e3fd634488989fe72fd414a4ff181b61a244a389f104de18dc48e85330e421c6c3af869d0b5211ac2ea824313b53fb63d987b50e4a1dc47f682949fdf09ac1204fed8c0e123a584c5d516113fae3b884909fcf3d8c61e841e965b2cb47e14fe186aa1522596cfe5165a01e47f089a707d608047dc8fa91fb639547f3889f01b6280c4a785330b5e1f1438f8bed05be3fa613581f69fcf1a244f88899128e14cc06d891d10e216ba596c20100f2269c1f58fb91a3a3f6c5968fe5940a2cde34489f2965b3ea459b89c5165a036c44f4b378d123ea44f78899128e27c44df8acd06c6036c1718595166e1f12596c9fd159a0d8c59687c4922b24542af4fe3951609227f0c5370ac63f761a384089fb70cd47eac6430cfd3f4e13585fa9fa30d8c7474fcf8c8a16227e6c34d0811269e27a816f134d3f262f585f280f301e47e48fcb866e3ee27e4c3150612184c579842904893df67be867e848b09ac1224af38caa2bca7e3c64f0c8218a27d9ce5313c53e1e0748022915b22b444d4a358a0a28d257fc4f707122bfa03cc0791f0d3aa675482fe9f0f3e1c7d98fc389ca27327d9cfa91f663ee67dc8fc18d123eee34289f69f73282434389f49f6708041f58d1d1f5e18c432086431f661a244a389db13e627c4137846b0a6608d27d9ca051d4f27ac50189f513c6253c2368ea69f5f0cdc33f4fa992163e9e34489029f4b0b8c4a44fa181a20a4a7cec47d00453e6e1aa840e9f331dc43d94f9786aa0d1c2b14f95844607142af4f87844600842074f5f86b2158a758c19b05ad3a9e729826f0a663a82731c7e50e3a1e0c149860709192c0658087c496cb0ccc16b4b0388fe18a24bcc46d15923a9c245416988fe049459840d38caa0cdc33f860b0cd101e603c816909e6034a304c9ff0d0e27ba11ccad11d623e8a069ce6309d101e6279807909d2186458180d307d608e42d6c9cd0d0e275a11cc2010cfe19ec19085d513a623f42d687cb0e7622044bb40d380f22c0c27984e90c46186430881090c1225e406942358f261f142d740d389e6194c0698669046a2d92069c65309e63bf41ff8669046a08e4069846507663e1c2fa486b90d6240a4bccb031ebe0fac279810909d21864100867f0cf60c842ea85ad0f8a1f2c3c2873b110225e444280db16b13d7e1f584f309d218645818f5e9ec30d847474f5f8cfe19ec2ea82010b5a1f2c39d8321040223d417d82730672) (ReplayFast.packedGroup 6 0x1f9e1b187e68ef31d943bc47e786c228320b3c167209d1d1e236846f14550a5e14b8fcf0e8e28845304799915239623a3c68912ae0a5e14b8fe4891f2b4c14842979fe61e6461e848f0a5e3efc14b827f0c2609b47c688d5129607444df82910fce1c843a38c4b098226d27f9cfbf13e930f661e848e9f7f3efc7f24b8183a23fcc5c04fbf8d123efa26ec5a9115213727dfc48f1f7e130c14b827f0c2609b43cc8fe720ba0a443908747170213044dd894b06be27127dfc48f0a5e0a5c13f861304da278c4a7894b138a30f482989ea8f330a5c13c8fa8852f3f942478c3d1f7e1e6427c862d062e14bc8038fb911aa27944a581d1137e0fc43f384730c823ff45d08f8d052d1f9e4f28ff913b611bc3f350078f3227d214bc153052d150e2a085428133172c1bd80989f7f123c7df8fa895cf0dd424e47998d12123c82d84730c5a0c5c3cc864902ce2e823ccc48f20b611cc261903709f218b480383171f523f9c7f28fb90a5e19044a588db174227140e8815307e20a5e14b87990f8a2b9c26e501589fe405214bc7890e3e0a5c14880d10c0a411424e505b9ff2401c81b905b1fc941760e888daa0b73ea4247862d0a5e252c4f1894f138a09bc8295037891e27ac61ec4751879401e2478fbf862e2ba2247c48f1f713a762e5843e979b0d8c4d38f62891f123c7e78a21091e255e7e789fc891f123c46a848f206e3efc5e68957200e0c5c7f28fa90a5e27940e8846d0fce3a7425b8fda8fcf251c7c686370fcd41067db845c9f7f123c4e64bcd93ea123e344848e89cb172c82e448f891e255c2728bcd08da401c3208fcf062e281433e867f0d8a175427f830d02a6136c7df879b0c261d7c184820120812f3680389ea891f255c80384e5091e27ac2368335121628144a78bcd108e417c52f905aa0bf4144501859720b713144dd5051834a3472247c689091d40f63a486b09f7f14bc4f5894b0cfa27142ea903c891f09e43179007062e123a4abd0371f7e3f944e68fa90a5e3ff47c689f512ae23544ed894703a211ac3f34fbfa06e13947f286891f5214bc4f1846b20b627ac7fe894f04de4134828879907e23efc4e2815320bd416e235831702de416c58789c5129e0d8c137863d1825417e4a58613209d41762f3866ca0b7252c309816f209f0c5c19b830aa06f0c5c3178279206e416c4a589cd209e27ca823c783208e123282dd03704f218bc18b84e50d12123e4a589eb140a123c4e2494b8b96252a82cc3eb1599415e81a8b80a03b407438d50558c7a09bc37d505387e24142569cbf51701106e569841aa0a318f4824c46f209140f61f8903ca09f279424789be9697146c5a5429381b20a4a826c26f0c7a1e4a825c7610f6541267508e52a08f0344152504586b2156273ac52f0b552e8632a8ba11ce9410e30387d69867074461950418b5627e6297853313f140fe3ba840ea07b2b2481dc8a90b5112160108484979b09bc1708bcca073165c5ae4f4187e2106a4bcc1d1117d123e1f883631e8225e43c381530ebe123c742503782de0cdc7b450358f2a1eaa819c9ad077140c61b18924a05f0e142b2502d80820412815c639205311ac6094fcf862e059c7e75027819204a2812c47d1f8d1e463c88e52a04711f41d78356a04317242af501f88fa18a280ec79509b5406e07b82a4a017402c02181969d2711bc2808e928b3f1c342cf5019870a158a43cc0d910f130f618b816f187a2c4280bc35d1d1d2b9e27f8ae6a02b175433d500193d61a244f24fcf8b9240021d8c3b11f9d404e2e48e5ea02317242b2500f8fca1932806c46d09b5402e0438196a013006401083909ff30c5c7fc8fb8a00340042af50078a322d2a802c3770ac5400e29e856286fb0df42b150018c4a14f473a4feb9fce209a7c6cf8d13e93f9e7f38fea9f033e0424e4ff19fe20c2a7ffc4731f8d3ff618b8ff982ce2c3a7f8c285050e008a7f6c6370c6a250a7f5c94f05c2211a7f3c2e305ce20ca7d9c40f0879255e31a863712ad3a7613f83350c863a7416e4fa18b6618a27cfc3871fb93e5e3158655050a14f4314460788d2181c7d0849c9f1b0b8c4a34f838766163a61ec1a5061930be0a984de961f09fc19a830a94d73d0c1f44a3586aa158a3c8c7910f3101e603c8fe491b317542fa486b8b9a2bca3e4c6551879140e2818a3480f32c3c03c840a846714cc53540799f522c3c03c823308ee103a119cb0f185e01e47dc85cb0c5a195427b866910d627ac1f58fdb13fa14bc17b87c913ea253c73b826f03a208cc46c85d50f3219ec7298b2d8c82278a3e4cb0f185e01e47dc85cb0c5a252c27b886b07d627f42978e67081e2cb424e801f0036175407f85a909861f243bb89eb1f6627d27c0c0ef09a13a9e2858503147d30be6178fa89d3b39a41844e75843a3a1272dc06307d130f613f8ce4985f2c3c205807909ee172c61e852f0c5a3ee468e8fdb15e61a244f888d5128e16540e8826f05c630ba61ecb0f187928f62858a3c9b8718941844c3d90d6288246cc71f0f120a5446c8558981f396c3264bcb8a7a157a587c07908ea13c40ba84e88c8b191431448d986b2034424e45ad84da0a4a0adc5c91f2d034e2e485f280f3034c0ad8b0f0b5a275443580d31fb634740ad840b00f223622d6c0d30b592d1613f8310967709ac1244b0f81a623f23f3c26f0fcd))) (q (q (ReplayFast.packedGroup 6 0x19b62e5866c9cc3174c7305149804e168c71c872f0d5d451e1e38e2a9833112460c450d8a1a08ba0aac15511a532a62b78ca8a28b053c0324f798c363de28a1ccb30aa632fa8a0c49b072944fe23d84ee8717173c1c548918cca224289ec5cf1121413623783f1209a1f142d44f2789ee0e1c7938b24a21f1204887513b833a3a1289cc219062a091289bc319048144d628c8242a2671a244ed51318d12251a897c36318b144a65579129189944b611b8f429f8b14940d8455d9f8a1572891d123122d44ae32e85faa2530f1461a51278d4a2cf4892cf0720d9250e1718942a2470d8c4895121836a077a4b8c68712e118163028290a23f2b5c85b511d9db2155288dc1b5049a077288ccad700b1445e2968910951b029c54648a99152275288ac03f0f9d22ae45580d910e513761f884dc9c0b12fc26083b49ad337846b482b71c09444e29f85e90b7528de316831d146d444625a86bea21f2afc886c19f09cd442e5d1821c983f175460f480580322012884c5d10abd25464a88022a20f190428f867ea20b07dc0fc806305e9440e31f85e90b15260646b8a0104122602880c2631ff51d9e316865309e219a21b4c34107f21d9c1b450ff8076021a74fce8f08d63a7a87ec32504e60bea87dc46f17ad36ce29f8db2a1f3173c2b24c47884a311a87bc4f9093925a617689689533178c54c50f58cc2197c0c94ce38306338a879c685109143c642388430b2a15844204ffd8c323ff2877c22505ee086a876c5b50439392e1158417119d38e604d80569be30d7c2aa4def9be237bc71c85731c9537c68768de90ad637c2876c56f0ada38ea875c17d0306339a874c01f0765338e0be8ce2a1cf013c1ce877ea1cb02d408950e382663dca870cba304351a6e2b7869a87ab0f547ef4c79804e0152634c01721c104e609c8c7918d231ca3d8ccb919661ec465b50e1803e0e4a86fc9b10221437609681351975436e035824b044e3b1a86cc24b04cd204e38c86ba851f0a3c09c81831025435e01e8104a1ab04a400b8064958b0d341dc4013958a0e9c00680130f5d27764db89dd098a2102869c5950af1434675f81f4a19f100c55f41418282433605e81289dbb036476e48fb927e0b8c47d50cb81b62fb243cc26f05c621e2864c44108bd0d2e179834aa18f0c4c152434b8b922f2c738855f05460d2c02280e30045431607d8b60a18713dc21f50c18c8e42fe29f858a8a1f143c0a2509f8ebe427a7f5c5191fd53926225844508a6392285ec4d71b1942ee2b9856d1c212e2e0248b8aa0f700a4059817d0146057c83d8054a173104c7aa50b788920d0c1d250b58166057a859c21f043607142dc50b187ce119a857c425010a006c20350ad8bca17d2855c5e50b753d6e2788f5a978f0c845e342138146084c0148f6a8aef07642bb50a9862e0c2a853c5b50811429643582969ee7028c0d68f7300a9428e1c08560973f09c434e4a7780562e7c53b50a184da1a725b8cb7100ad427e73a820104812c662f28b18a13b02141244ad9862a2b62571c5c715c5001e2218006a13704b48364a5189fe29426d9c5c11b652a0e0408a8281db0c6c076409989ee0262605c64f181523c62e988f0a13317442b24b258b9e2c92837c5d117953c46189906e9e0b0134782443980963c4221bc4390cc610da84bc2ad1eb906461278fb11e1e0642546c3cb005a0152001c133000e0f1473f89950022000c5464b9d80d22e7284ac26b03fd424e0228e8d020115062a083b2a12300f4032508f86320a7a828d0510d89423606d8faca1170c64334501b808a0e42581c31b0abe189480d906292a3416c581494592a20b8c486490192020b8c4a248bd8b9222f2844c53b06f2158a7fcc6851ff1421e7c689029fcf15942af853b072130f661e8fbf9fce3efa842c5c921070e342b250818c4a185c16b507f83ca071a83ec06503f541ee77986a6a0f3160c314504f8c8e163a753c0450209293e753904f149d41de30e8668a0eb14f4810416b804605ac7f8447d88fa0d5a80fc649203d36ee1118246845f08241174c7398f231cc635487190e216aa3f6c7250fda19326d9c5e30b7533be6778dbb045236ca839c19f034a0c2a66bc47b19ad41c610482fa90ff00cc43f506f84f20a82836c0b1022529462258a50925724ac460435386a6101a835c46d18250b6609382d8922b12945ce416d89ea120c0b68e908e8f1d1c48a8a2ea0d3191c82d8628940f00a402a4987930e0824503492b91f208244954b038c922c0a833c55f0c4a0a7a832c21b0b7d418e2af86250a7614f4152906181ce008a82fc27b04fa008a82dc28120b53e3e0218f8ea0bb12f425986289fd711ec7f5505b8506008a829c985064a253a827c50514713e2e7c582d4a08b06740c9503781f60a9a070c16501c2063a794c1a50a42068c7944eb78c923ada803c11f05a503b607682a69ffb189c16a4ff990922824173890c9357135c4d54b31824e2cc2060c0c1018618a27f9c5c70ca219a2541c4fb15053fae27a84e6926709c413789329283120c27448a992820b8c47e455b8ab60a42350c63d08de0fc428586a111513f3e4a68845021a2782625c52f18953efe7f582e511dd39661008e589d2310242764e5987d616ba61ecfe712152b4e29785a89153142c45449d984de30ca4abc46d08d62762454c46f1d21) (ReplayFast.packedGroup 6 0x32ca101cc5d01462334658819f04ae32f410188d7855e235a101ccbd198e19cc10148d783da32ea101c0a304060cba466ccbd04ae3174659802b0f82014c15786ad19763c3c462c1ed04ce32e22cec915118a330212bcc5d011a095c12e8cb7197a06f40d0819d034a32bc6588b75198e04cc659802b00a61f0435286ad05523c1c38681eb132a3cc42b3849f19822af465f9143079a1672462c069173a2d5424f802d157a32fa002c04904b615b43d7877f000a38b2372c0a71715182637285850c111b9624f8021077218263048cc08d2b16141dc400d878e15ac12e8b69001a1a52231c7290dad0ea6053813b1f890e7665f833f1315078e1958cbd026a32d40f18443118a1df40d28cc7199214941e18462826b28940da813503be1bf473f8609022d0cae1ce8cc5009e04d422180ab075232d415788c5119a1b5478c81a70e0a1bbc5d882eb05d206b41958069028a093c0f1432b830a1b943988ad10d0a0caa466c117022212943958b74918b02ac09a86f10a5206c21d4c2af036a09640ed86fd1eee39fc79e800902210e76157813507ce0e7465a81b504b2076c1d486fd196239fc08b84a50e57067c663439d855e0c8408582df03de32e438b839d0c4a070484082a3118a23bc11381d1196e25247ba821c8e2f02a412782af026a089411f83dd04021c5438887171e321cac39e86f10da60ba41948ae503590e7666482af026a40841ce8949127a166c78082eb0e061c5a1cec0a9055e07a41ce8cb71cba0bdc5508fd90e2e3c021cec04f044e436c466839d11ad1c4e208846683c707bc65c41b98372094c65f8cb3228600e41138c230e26074a08cc3412171002e02582b700163cf47b68f77001e078a005c00900160462602c1e31dbe3a1a5f0c8e700ad09962228264979b093c3bf4bb180d6095479e4b4591ce078259fccc316430f6c35f4b0987863322577c147195d28962b78cc8933700ac4cd4609834a18224cdc0a700ad118e0568462931715ac65f9143077e2da4584859c92ff051c107490b82360b5a445c4211fb921d62b68fb70002002c4cd481f8976399228acb211f5504c62c281310a2a0ee4562881e8a2b14540988585169a0ed440fc02106a207ac44583390bd51456098851506723ee228ac3af026206940d085851216190428a881b88e6381228acb79038206fc77f85150c5e20ea40ac689107d20462e6826b226d145626285148cd728844fe451587be2de400e8019020a04c448582f5075e06740d285e517320cdc33581c1037e068477f81ff0bda17bc1358bcb0a2a43d441d451585ea04e461e83af093e020c40883970822206c6718d271a5221d4055851490230eec635883b103e204440a82091765242e098819d16f206fc0e08eff06763a14330883a90ab338c602481b8272206a428c949064a25fa41dc4b9096218a241bd053141120ae4a3832512f9209629690d282631614098915315890fb61f6822b044e334a1f6cccd045235021ecc9d5113e036c48542bf89ea2bba098c58522a60ee41a8888b22a616141dc802103d60edc3fe83510ac2006c2ea85eb0c8619fc27f81a30a3a0afc098806305e20b5c0a8827701a20f6c26385fb04d60f6421b83ed1fc91fc623784d887db3ea47e183ed0fe228844df87bf11a91fc64e289fd11d21efe0e88bcc87db1a244ab8a03138a27f44f5852d09b104c68a9858507720afc00d83b70ffa04c459f83d98bde09ac0438083051f13ec21a4131a2a616142f583b9004207ac321867f057e0edc59f858522a60ee401081eb033e2d142f5851d0346190c15483b70ffa0d442b0801b003e0eec2ea85ef03da09ac0f7843705ae09b413b813101a203fc0bd828f07b20fb409d81331aaa33546a18e4b1ac90fb60cf81a30f7e04d464983ed18f51efe6388c7718de392c62f43d98f7e1fc44128c9118ca31d41ec8c94904b04ec6b147bf9c0e04ec64f428f886e067c0d183bb051e20944158e071b7e327c01587be90571fc460d80b50da61b3c779815f07e23f92412c85510a220ac5c088248fe3363c6c58c7d1b2e339c015822b22950a3e21b819f03460a3c41d841321e22f821f6c3ed190a323c7258c6287db068c01687f11a02343c6b3428f93160fb41478c931aca00b43e0428f851e319c63b83d919310fb663f8d93051f00b43df4131886e063c09c881b176231ac41b828f21d6318401b80590d4a3c1c0988c1b07da34e2147c84d051e2dfc696484d909a34d420b8cc4909b10642098cc2906f21545128837109a45344124c6b99c631ac6938d231a4a00b43f8481b90361a2441042bf8b0a0ee401081eb0bd6190c1db8eff0cba17b481982bf07be07fa147c01f003603fc7038d031b7e0a3c6954db7a20e17aa6d6cdb71b52093c6d64db7849609546db47f1814e1fc485f5153a20e3ee28a8c133022d453e01081c120420e5a8a5c0a1082a11047558072a1930cfc5b450bf882643227dbc25b133925ee73f86e10de2044c4bd815e9e3706d41d44eab9f6e117a714c5e3217d368600883a498e705647554139827231ca687c1331e35328e1e283bd19452f866d08e291c3236141ec8d0e8d971b2c0af45898a662f82069c5d508aa034a29bc5370bce347431f914b0b1119162398644a29b05645e2503b88da035c2464b7180922dc226cc3f1207613628a5cf7f1885)) (q (ReplayFast.packedGroup 6 0x32f20b1c25f000a317400681f7037233248a181628373053c1074163801a32d465981b504be07dc0028c5d015209346648cbf037200e41df8cb71982053c0328019003639ac2b381dd0df23ddc379871503a607547808225051632f410d833305e9004e7ae8cb2800b33240518163001a32d40028cc10ade0f1c0098259197a08440f3813b9db63c32002c00d196a058c55c8ab703e2330c03683db000a084465e8b8f1eee094465784bb076604ec00f89ed1975094612c82b70f52076c2b3800f0e860eda108c1a10b3900160f88cc300da003465a81bd198e058c0028ccb119a003465a804d0d4a2e4412685ef197107c61ed81f08407096c43a41f1869a003465a81bd15722adc5a686bf1d06159c0aa8cbf005a0f3402b86a51dea3c7465b81f11d122e6423d817510d107c629f85b50b15058e04781bd198e112c661816307760f340f8416388a2332c04781bd198e113c66081630d4a112c6618057005a0f6c0f8c155197d06f60068cb5034606946578f6f1979069e04b800d196a15bc22781e1198e068c0d28caf056e32f20b1cef5021e3c1c04b800d196a069c2b38f1d03ba078465b81b3001e058c65782b7197a069466389950896127c59f41638336068c6588cc70896330c1a685b50446103c17b8162834f3c1c047800d196a06f465e81a7198e068c7b78cae837b06840ce81a5195e2dd466389950896127c5628cc2834f112c661819187b62d32006c00d034e31740f881ef21ba32e465780a90342066c0d18cbd1962331c03481bd198a11142928801032106f600681a718ba07c486e8caf199204ac10783e700ca006c0de8ccb073a207c66041bd834e317400681f121ba32bc0cd8cb100d2068c66381ef034232f465c80a903c63304027844f0321069e006813304ae04ec0518caf199632ec0d0819b034607b465e8cb1198e33246598cb9049e01a401581a7037a33140f18cc1078e113c5c541e38b0a0f6c3db41bd80920f3c22286c8834f00340998caf027632ec659802b03da32e40d08cbd049e33240d18cc7014614946628f0100921c543888f7117222a7402b8cc3197e0eec0aac42108cd00360d38cb903de07b46648c5d001a32ec133804902aa331c3558f710de2028c10183a9195e33140cd8cb100d217bc665832708a63cf20d3c0a9034e078c65d81f118ba3324659804902aa099c3568cc71e1e003465e824f1722330c55683dd1eca32dc1128ccb037a43b2006c1a71e0e00340d0819d03ce32bc5ba8cc10422044c665860916f1078e0d38f0703c61c547b8815518ba32cc1308251198109860f38cbd05a2098466342d18346067c6578b7514fd0986027844f03221fe41958aee84a3069c3b1800d04c2159c2c28ccb042232bc0d081a3197a331c339845304a21782130c1eb00421fca0f1c1a71e0e00346598f651996078c65b81bd1cae330402781e7197a0f74112821d0b6a330c03684491799079e0d0819d034a32bc5ba8f31198d069e00686a50e22055462e81ef197232cc0d38e55196e078e125822704c1069e0f78cb901523d94665856703ce16142c18cc11e0209a486c8cbd044a32dc0d0819d034a08742db8caf1962331c2d28cc3094a26aa0aac155197207b46598cbb00563cb20aac0a5119900360aa8c5d03d20aa4659802b1992069c3528f07039200320d3c05300b2029c1e683c7198a32fc7378cc0801b32f40aa8cb3034e32e46648267198e07b465d8c5d005607a455c8ab71dde028c1018f2d195e1aac16682d1024e1bc481983a919823314227800d039f17bc66541a782aa317401582a9014a014c352873d1e0e07240d38cbc839306840ce87bb195d069e052824f22020ca4112822703c505560f482a903e207bc0aa8cbb196632bc0e48063034e1b5436981171962127c0ce83b7197a0cac66041a78422332c65c80a9196607a40f282a9034e3c3c0e78cbd0e2e2a8455681e3996e0bdc72e41cf99720ce419985eb0b4a09a43d882250435072665d8cc90392127c08b86d50e0a0bac42185990b2a20e44ee83e52021072665d8cb309a20f7c1f38cc103c633120aac1f1165207a415481ef197202a46598ab9156e06840cd82cd05a2049c08d8cbd1962063c3fb8827107a205c81987f91086093c66083a307423c5c54a81c9039e0552395c19f0cfd099e0d181a5040632ba12bc4511992095c65a82670b3b04cc657426784b6028c133887484af0124028821104ae32bc0cd8cb100d2028c09d877f19761c44462445188a2114c223844d1982331c6628cc307b64442133c3bb078e0f34660866f197d0846133819d034a32c4663859d00d204cc1088c5c84cf32f412e88d703de07c465c8cbb21ba02a415782670e2a1c4478c873d0da60cbc65886730e55235e62e8133040633222cec19d034a32c466380690b3a084622981ef1972094405482111cf916760d28cc708a60674658806918ba028c2ce832784ae3322101c327197a235c1018ccb18ba028c659802b0f82014c65886a50d4e067c78386ff198e4544088849f094a00446608585076e2af456283db197e330c85c8cc48f771eec65843278406332c62e80a3197a32e412788ef05520c9a477cc5d197a093c0518cb3005644041128227196e06f472b8e55043a33042b385b51562330a101cc5d014632f41018cb91e021c547b888cd9ff6) (q (ReplayFast.packedGroup 6 0x74010900907160e523d8c43f09e6103c21b47af8aa60164778836a8f53112c5bd477f80da3062061c0c31f391d8e2d58bc305f51d0e3de82ea8e7b0104042472d8a0211bc3c88eb48e2f293c53447158b8a3c22382c02104351c0e20185bc8dfb052c84846f985e603b2379c521034a1b12369c7bd0ac11a4e07b81de8ce7173459d46098bca19f22f0c651126d16de5e5902e8b3b046c13f8b648b0f0c6482f82a48aff15842b286250cca0a922bec3630aa914461c48f4a85df09dc17780f10545115e13b82ef1639114618e8192887309dc1778eb688370c6415243dd863225a21d5c43f08760ea61a3840e8743147c598439d803e006c07f432b8c563ba2194c3f1083643ea193c31904fa039c15243258ca613cc17bc62f21150bae2e8856285d30bcc84a42db86362ba2168c20921f90b3e27c8f80859b054c56842678b8e08642df4261880624ea12bc5d11cbd094e4198849064a20d2128c03d12c508462128f84840712cc25e87ea83e3109404441e7884e2e9a0efc279218d076e154912100562f820eac3c9217d073e22183bd0fbd07260df82cd03d506f62da822282c716c409ac40f081213cc274409184463b0c10e40138afe161c314400d850603141678008801715f483c40099d8639a418840058cf6185c2dc4001801a32d40028cc5015600040058cc7034606940cf8caf197a32c45ba8259056e01a4004843908ae437a004c00b198e002462e80010776004c660812b00ca006c42f400b8012317400083bb000a3314005812b00ca00fc65f83c91991002e0028cc50a4a1114055800d196a01340058caf0342066c65e8cb104b201a4775400b800a3314222800918ba00041dd80ab002633040068cb50122067465e8259056e002c2b383b7169a127c661806d15b902460048c5d001a32d4048824d1972079c0068cb500020eec65981b5196200146628525088a004c66082b1112e1b5436b8ed10e5a077c2b383b7169a127c66184d70a210246658806916ea001466284450012317400083bb0156004c660800d196a2e7421c849f05620ecc65d801b228900260008005198a0f3c6644001800a33140558001088a331c00481bd18b900260028cc5000211046618445198e004c66083df222100060028cc5015604d40008c5d012232f40d08caf039e06946638525033a2dd40068cb50012053c65d82b121bd00260008c5d002633041ef8005198a024465e81a5198e149405581350012003465a80651966006c01f81b5076632fc3d7825b199633240e48162839f00240028cc50156003465a90dd03e632cc7648cb88123001466280ab026a000462e8009002633040068cb5009a09640a286f1001632bc0d18cc70a4a06c409583df09760ecc00d80648017003465a8005198a02ac00482590d2500260028cc50156004c660800d196a01b40348091198632c41a6819b033a32bc65e800b093e0f7c1d94001800a3314055800d196a073c0348001001232c40cd819d195e32f40998f6b14f5073e0028cc5015604d40068cb5037a26746638259197a0844786813b8d5e1ca43d241358ace004c660813518ba0f7c09d41c9802633041a6800d196a09641298cbd196e06740d28f5682c700146628cc3109a0d0422e877b0e9e42e4659413b802633040028cc5001a32d41da83b7169a006c1a2834f093e330c21b806500da2dfc095811d195e3c1465e819d034a32c42778cc709ae282a09ac5670026330409d8163076a2d341a28cc3197e01b409a413b801a32d412c81d9197a084409d81c882c7159c0098cc1001a32d41eb8cc9197e080c0168ccb171601ac0368069196e330c6588ac50b6a06746db4135805a2e2a009c005198a04d465780ab033632c4034800d196a01340d08cbd04b2068c663801318ba0f141324013801a32d40268005198a04d465780ab0886066c6588069034232f412c8f3d1eee3ce40b1814700260194154803f21aa32fc24f81b9877a22e20b1c005198a110c09a8caf033632c4034800d196a013405581a1197a096479e8f3902c504d60028cc50886003465a804d015604d42528cc7034a067c65e8cb104b20adc0348f3d1eee004a0b1c3bb07ca33243f08cbe802700340098cb4826b001466280ab0886003465a804d02c632f40ce8cb100d206e409a8f3d1e722c241d54135801a32d41268cb902c632f40028cc5088602ac0018c5d001a32d40f98cb319760ac409a41b9801a289465a4163800a331422180ab001a32d412c8a25001500160dc81631972001462e800d196a07cc65d8cb3212e06d465e81a1195e0ac40ed825b039d06e60b18cb9000a31740068cb515722adc37e8e7f0e063f640ea81f1195e07cc65d90dd0372225c1588cc71962044408b819d015e127c2528cbd05a6330412c8329076e399419782e905ee00841a7867305160a245208cca83e3003465a81a1197a09640cd8cb1000a31740b18cb903aa32cc0da86fd1fb21be43798cc903e6051c65d820f00ca0ab44989143003200941948cb721de074a0f3c1f31975075600283e718b9058e0028c5d07ce058a0d3c2b71eb9058e0028c5d0152003465a824d199201346598163036a075410780652286404400d880d03ce1c543888f770efe07740d385671cd633020f3c0a9001a0b6c65a41d5801a001462e825f029e07da0dcc1a505a2) (ReplayFast.packedGroup 6 0xc3c0cf867a997f17942f9482981b6035c4144cbd8a8a409265dc27905e6423a65cc19d09de3f3465bc1a1097d1a0e2f284030d051c0e2e585e5080642cc3814cb59f9a13ba659c5e5041a19ec30c819d09d132c632183390cfd3216222845c8c07180c80742ff990a1cd417f4caf8c4a09ec655c21b1561328e1358c66993f179463e8608985f0c740408a83032e0fac6174c999376324e34489b4884717942e58c7f084617ca06cc0d905c220ba648c5d30102091a647c1e915c90d4e32790b306a6438263cc5bd18f22ac2642c2730c6e1e4a640c3f1169131fe2e085e5000a16e40d286170c1131f60d2867a890b00742424c7b834a2c5250ac2191b86099a507c3171da51f9e50787e714291e1628b86288d271a4c3c24c798a8a101a588c5c12159042632081088f0b1e145888215090131de2f48d1a806300c411581b700e63ed43d34c7581ee4182639c33f06cd31c62e587fa85b703ec16d862721ed31be2f08296966713c45994c6b88860e92633c31d010231962e9824898c703ec18d90f70c4e0a82630c0d116b10bde2e682f698bf0abc1568d5096f72dec6f24c5d86c240a2611c381103d306e2378c7295f32be46558e331c7916fe87085be98330fac7294af99e562be46534be182ee0c7a5e1c339220d2f0613887d70a5640825dec3350c112ee60d28d1b067527fe34289fe89c313841a94b9d88f212724a8d01f12a12e663aa86ff06d52e465c88d75089635e25c8c44f089235fa198c33105f21cfc7798160939711bc4e54b8f8ca618a4240c4830902008a531c3d71699075605681d484c702941318a9c947b28f453149258b2a24923fdc62d0ff52e2e03c8aac96f70ac46b64b658a7e20ea5b0ce8121c92c7601480a3026e014a564c3c11591092e18c82a680d701ac1258f3c959322e40169118936317442b2906f0709245e1768b60919b189c16d489186c6269c2be485b8c3618942c547ed88763d3c21a472388de056441946e98dce14b476c46e78b2e14b46f84217842e151c83f45ff86723aba293c6190cf5136e23785011d990eae2cb839f0c7219943d587b30e821d8446686e91c99071e18e889e82f3151c0e340cb819627d45b280cb02f227aa0c2c26b1eea06120bcc0cb063a05e444f89d5098606ac4234179963a032c18e8225113e036c75687810f2a39dc0ac8527201903360bc819b019a007c1da84be85fb199c33283aa830b0c743328565073241bc42d40cb863a3fd4344818516f62c7448b8b65063a0c544f28159019616642cd89f104ae27ba065c9e51f76032c32082fd05be0b9c7c6883f03d2401c19084c31f562ef44e642fd84e23eb4373871b0bfe1e5439884db178e0bf2065c9f10c66032c17386e6819727c4319849f107e1b9c16f82e31f1a032c08f8d3d1a3e052c64080a313624542373c7ed1f5906163448b8b136a2d944f284c1139a11b45bd831d1132056458e8917112226fc5c78fad0e361c8c3ca86e70ee22b245dc8184971f2c7417384c5107d2e2e5108665063a2d945bd8b8b1f723fd44da89e502b209ac48f85f5137e1794883819d1fca102c1f88d9e971716544f88b7fa0a23ee25bdc31516eb1a244be4b1d86323ea2065c0cb033a2c7248bc31d0632245c7fa80db1f51245e18e83190d123f0c7d48ff50986035441f48ab84d640448378f750732216e368885e824b0494067482f9d9e3ab2410c8211156035c06a89169043216c41080db105d2d965988fb8967f028c2c84b3b8c4a0a0c80c4b318cce2bb2587cc6915fd23ee47d89c49093096412a8dd08f1712443c5884895db14645768f668213313c25b819b0211214642889fe9613179489a48698c36184c310862710d12bfe3ef84ec8197032c0bc43298a0211641944a5d949e2972072c0e501e6008a57cc3c319451916316864495df0ffc88748258c662092574c0a51e19266e1e7899a8373110c0dc43258ba60c92128c14b04a12b9e27b8ae695cb14fc8814add813631e255cc0271c712ade0be90b4956317048554aad89e22be237ec3e70df92a662e08a989543069403b4a958636418a0b5c31702d529fe2e0906494f717346dd4a419f4a27f2512c65319ad24a628e8928941717447f749dd868a0d3c24e49ab9e4241b2480c90113d5267675f84c31685262e3ae86af00a51de622584130a4a3a543bc87a292c70efc86448d78a5a165446b4949a096393a4a2c4f5214924f62e68a36926f173c1c390890ac2188c29e90f715fe3e1a15ec3210579235e46b8e8e926b09b43eb493184fe0cd416a82d70336002248ac643161e09fc19a8eb091df174c57948d797821e1a466c52d0b2e15d2462c94514112286033804901363b1244bc9d701b62282341c51d112e13ac273819d0c321a0a44bc6630009146e28d82be90eb190c19c82d490bf092411f8315044521368478319054e0924310886705ed1eee022914087db1eec1f68cd0909309c414a48359a9a04cc643483387e21e642d4481f8b8624d2409c2730fad1816221845e806700cc1b3881300e90a260e887ad0e3a18142ab426184c2188c867400b83d2160c00587eb0511205e1f2838e8007110c001480d826e41ea3fcc3cd0aa645223fbc62505060a043f9c3850ac1156e138855a8fc3165477347dfa21a05e23ddc06f07da34fc1168d528f6f006400e81008717)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27844fd852d184e11ac44e8813052e260a349c2e5108912ae2e88b7f12b20e8c086807b0c9a1f8c3c687e50f0625644e98fcf140221144f089fb0a5a309c235889d102612ac4c184ff03be1a4c0688ead13d117461d1810d129a24247df807b0c6e09bc3268e110fc915de2e88b02861f20a4187886e87471a244a381cb16fe1a241d189da852709bc14943a380f63fb432687e3021a0e8c7e187e50f063a3c1ac88270aee2052413c5c91ce115de4fc87e30fca1e0c613846b102615dc7108a208aef0c6c189888487473f0c23583a310f23ea21d1c8431246209a1adc8ab064e26c2086cfe50d1204344a381cb85ca2052069c39f1c9a034c2ba410d821a362c268410d8d12251c03d8b7f09a2256432687e90eae1f943e1871d0f5a1a244ac8a21107e276c401880113e22f942978c59021a0e8c2bb8039105a0d644df835b1c663fd45738fa91c5a23540e580710112337c0d48129015e234a719c4f905b6181c4814e2d905a35e21d1c5330bb20e8c2ba45778a66176c2bb4d3f83d641f2696c64f1279340e12082491caa4342303c7e50e3a1f8c303891099c72c9469f8f26915b22b44f7471984f21c625f8c33319c52bbe1768d02941f195450741638c46058a001c0a300052b9e1708bf0942b0c5450a465789e62bba0b6c01f02d911de29d8d2c848f11dc57341578cb6195c0ab82468ea7013c3a947af80561eba3bfc04f0efd25ee05a897a8d370f1c34d438b80320e2a5e6c0a917990d5600c914e82c70d540b14e198b8e44e2708c9d31dba21122fcc26b0b9a427c2ea81ff07ce17e2541cae31cb22a0a705ce0b1c220ef470c4e218a5e11ac85090469937389c64d83c11c41381e2048d249c0b088c40849cb95ce272a466c8cd15ce31d24e5c9cb05452ee62f38bb90d8925d64ba88ce9bcb01f40234d43863640da637c62715ce272e13d858d0a22417a4e4c9cb13912a56179905f053d1efe3f982f305460a7c0718d428e330bcc189829e8b33036c3df4015802a1c641b540d98caa31ba03dcb7f0b3203646f285cd00f62a545eb4a198b9a3f4a281c5031431033e31186250c2e033c6dfc1a3034219fa121c51f0485166606c8de5063a16645368dbf04d6173412b8df1a20a19ce72a824080f70c7403d86729af309ac2e683191af220426f2c0d9115636fa6bcce551af1370e0ba84ec89073c0c0fc42878032427206cc0d90b32362c6df41238a3a2ab206cc5991b7e172409185b7002e44f404380d901c2133206ccdbf0b92048c2cc85b7002e2a5453684c5227a007c0b682970d123f0c40a8fa912fa251c06c89e482473f042cc8dbf0b9244f42db801f08122f2c10e8a6d02e2120c27e8c0b063e39c481086230c2e048c3448ff51fca276c4be89bf128e235466689e48247048c28f83d7097d05c6143833702e20c42241c4830a3a05cc27747b184f2059a21bc4650b9610dc3d883e907fe3a226dfcb7f17ad34f619b910697af1a24510859513e12566319895880bf006c1dc837f00be0fa21c0c5c921460e0484186231a7a1ef23f9c62504f609f43f94a6b88da2f5a1c1c5cb08ca130427b837b14d602621b8c38306e2417a4c3c98711b931d618d86f5054e03dc82f49c398ea0a924bac97505a2270a11ac273046935d618c85cd102209ac72a824903f207dc1798ebe92b318d431b8958992701c46ba4c67863a174463348ab8b9a22aa633cc67049201ec7f34a4d98163ee22cccc9316fe16645264db784e608247524d9f85e61b0a652c5d30ff5328675f81f8993b451c6508c9d079232926cbc6d1029a12726c9c2f51d7e07fa67dc3f1041201c467d4d8f85ca21026bac0d70001358e7d2890494db29b46ba8d631b170e048084d7f834619fa6b1cd631aa213426bccfe303f1282e0c28a0a9aeb35446b184cc9adb1a2446a4d6586720b5a6b1cfc114da0bc432190210c4a242e19c890a9aab03040804c4f8a3213c46274d539d823eca6a8cbc31f812a1e28c8a869a8719942db4d418a563d7a69fc53b0a7a163269ec0e921ed34e603182f103fd0b4e08d82d29a6b008c3de8d2d86ee1582695c53309b134a674b80c094db29b45104d1b88ca172c27b809906f6247c535cac514d610fa416c66d0132175441645ff8bca17fa536c5951a36293634489f0942f3e642ac459b8b361a1450b4a3d870601841f44a17942e16645364a19947a29322cdc5950b361a1450c451b88f6146a693c705080d349623a84f11a472bfc05f84ec9a1f18b432984750c51085610a82408b1b03f468745418b1a15042c54d1f8cc617d268dcfc106721b12663ccc71f59343e07580229a0707940fd4d01817e0402673c5cd063a3fba366c5cb0d9930be27d8c2e999b09cc1048ccc99c709fc0d1819f00120b721a9c5e50b820d4a66bc609041a186c0cf830a99ab14bc39a87370f120fbc3af85590462105c2d74cc98ebe332211ac20904691e660ac846f0f31334e13787e0999b0fc423781591d52137a637c93d0c5a13e46374ccb8de63472664d05915591e663cc8bd09923190428c867e98df0c5c6374c799922402a1a9c35318f1331e0ac901c998b08245664cc39f262bfa084c5190211330666a8d4304563552575c19f15d532460ce9106922f03ec48b455b83a2156a571c31d192120660cd8192861f20a440c42198bca2b8c10c86250c2e) (ReplayFast.packedGroup 6 0x1d1478889e512fa2f7c89a40ed85ca00d403d8689144226fc29782e91f86224406880ec85d303d407642e580f60b443448a211f52235484389d885c71a2484342d180be032c31b807b0d122884843864d0d261fa2156c2f30545074e34c81d28353255c4e440d38a5e447202fc03501a6017c0d4825700f61a245108c991f860a8653889da8353034c01a81a904af0d2c31290208353095c16f803501a61b0c07a805f0c6e01ec64c86891442276c4be852f16fe092c13989f111aa0e7c10481a90f1e1ee42bc82b1055a12b425782fb08de13fc39b8cc913c906a607a87ad0352312c23489cb137d095e02f80d3006a01ec12b86370c9a1fa43ab86891f7232644ed853713e214cc1cf85790aea0bcc1db90ba84af01ec31b805f0c9a1f943d68257144232643a88fc284af01ec31b805f0c9a1f943d680d3006a03d43448a21193206a462c8c4b08d20d647a589be81db0bcc125405f81a603b401a87bf006a01ec3448a2113b62dfc031825713e2131c7e1846b11ae40c41ac89bf08ca017c041843684af018c17441a98a5e18dc4098d9f12f9034e14881a901da01ec31b864d0fca1c7406980d79f863fd48658fa881a7035c03d86370c9a1fa43ab874d0fca1c743f186891f723ea464c8bed13b614dc06889f10a66244423789e501a62cca06bc07b0c6e19343f282571f5201ec31b82a109ee19343f287ad144214bc62c835901ad0a8632687e50f5a1a245108c99189626fa0d4c1a905230b8c7d441a981da00d403d8291098e18dc32687e50b923ea438e863704de3f0c0d490cb11290a4e03d86370c9a1f9438e8ff521963f0a148c63700f60a4432687e504af095c7d4863704de28843d6852f18b21f5c2448fc284af1e0c78a8256842b09ac2e6831504290a46263803483531e0c2358e8f1a821f5a076c1a90d120b7c01a80ed210d06a60d4863700f619343f2873305220a4c34489cd13b611ac150829711aa25f4168881313ee14cc29b89f08543276c31b864d0fca1e0c4da9017137e13ec18e8a4c85270a440d48689139a276c235807b0c6e19343f287830fc63a3c5ac8fb906b20344828856113e214ac4888813120625f414b83270836189413d838505d50a460d4868900f618dc32687e50f861eb44e689db13de180c235852f18b226fc409835912fa2a0c14b425791fa2d6447f41a989f200d4077807b04ae0b7c34490870636318c0d482a10d86092c466900b06b227bc136897d11aa054c62c820915be1eaa12bc035098e095c03d868913b626d431b864d0fd21d5c3a684f91f722934828831b13e2240c299860701a70d64069428f88ea3a4212bc07b0c6e19343f287c30e3a1eb401a84c70d1226d44f7852f18b2312c1ac89bf05b62a0c3f9420789f62932102c0cb0cd1072e14886010c9906a6631837918e90436094813881af1c741379042806b44c401a8b36815f34a4080403584ae04340e5901106b200d403d86371f863fd440a80d705ca1a8c248403596fe0a3c81085c917964044842868919c6022c6c5853b00f639b47cf8ff5102a087446a89bf00e21ef42c68cf119fa343468480af000200d40d48205040e1dfa147c35b1ae904360e5901300f6072c08685c917960bd47df81eb052618dc32687e50e3a1a241478fc285274214260907c84af072c2e48b0300f618dc7df864d0fca1c7412b8689051f3ea4149883e84af072c2e48b03021a072c12b85c917960a5c110807b1f7e0bd46fd828f210a13047dc8bb91a7d0a3e4bb820911a1095e12b857701960e8a0e5ca21051e1744086807b1f8218dc0e5864d0c061f943c18689107e22644df903b13ca13cc576428f8ba217e441489ff0ba212ac2fc8829051e0b94879428f852e2dfc31b807b0c9a180c3f287ad0e661f0c3a88c5919320d6441685cb08ca0a3c1f58ad3159a261c2eb8980905b25d44e348298d9a28840e5863700f6180c411c689137d1b3632786cc8bf301ec31b8fbf0c9a1f9438e84ab0ba217e403d86370c9a1f9438e86890fe7240c4bc88d48957174403d86370956363c32687e50f0604343f988231136210406b84912076279c41489b706ba0c944e048298956174408687f310462dfc13587dd1af1208e4ff80cb04d620442e682f7049206340ef886905491fce03d86371b1e19343f2871d0bf321041498904895712ac08680cb0c6e01ec13585cd0d2617ec3f4884d05be1932255c10d019601ec7df82f5095618dc32685f90fd10e8e17a826b0b9a37c41d145d18ba23f0a17bc64f05ed1a4e13585cd11b2427a2e8c5d103961a4c5bf810d09821fcc510807b0c6e19343f287330f5a1a2464c8ff51f722354625864f137e13dc6388823062627946db897c90471904627819b1ecd1fce03d86370c9a1f943d682db06b231645104693821a2dfc2608d748ba318dc03d8fbf0c9a1f9438e85d10d26273c468897911f91a4e2e88fbf021a288403d86370c9a1f9438e87ad18b20d643498fa712f22fb441180d510c91a4e239871d21ee03445f68fa88ba33f0c08684c1019612ae13585cd1b2609221d1c26b0b9a340a086c3a3129a0e8c4f085d1095601ec5bf895907461a4c32687e30f1a1f943c1810d13a62dfc7e78a01108a3d64613839f113a26e418d87f318c20a92255cb7f12b20e8c349810d0956274c03d86930c9a1f943c18a01108a)) (q (ReplayFast.packedGroup 6 0x1147f3410189120bb4594810104ee1bd428b89690cca125484983e11f911256177848905da2ca402280eb0a85040617788270912190c17782ed165225a432d82770c5e01141a4810101ea1efc1c84101891209dc17789690cb6190c1768b29008a1bd424a8101017a359224ac62f008a03ac24a87bd0c51145e7ba82ee89130bbc22bcf75006910fe1bc858c887b0d2479b43a98cea101c2dc42ef96fe0bba1c1c64703d238a2177c6030d821224536860305de1e641d484c3218a0e0c27b86490b9609dc3178b2901fa03ac8488083087e0dd421e85dd1cf510fe57780228753122413b86030dea1e641778517091229b430187e909a619242e582770c5e119421f83a90c5e115a21fc46500320dfc03083e90bba0d421d4c7ed04ee18bc041843f16521edc32b83a89123172c23287ec8fd31e64244860308720794594896901c6196c061479985de12243018799218a0e0c268879901ea12243018b288f33133428b848914da1e64150c6891f863f9433582a119311e663cc8fb8886f018c21b4799891229b403185dd15de0bbc232851704ee18bc32190331cb60d641b785490c5211a43448fc31fca19ac49289f085df3f042448bc305dd1b0e3448ff51fca25f446a8bbf13c90bbe301848904ee0bbc28b8b29218a1fa43448ff51fca19ac4df897d13b623543cc89e488af196433380af1d650bbe1778fc086a30ebc36142ef89122f0c08fc6891f8619ac4ed80ed11ae27c2061c64904ee18bc1778457023e06944a880c300460d4425f42ff9fca3f0c17f866a90f3190c13b81431ac912061c184d086af12041ab45178a2e3f02426c5ef03fd17e60ce81a509d1145e2ff8489909a3ee401a85c10bca180c3608caf05460a7c333887901fa03ac24485171cba16e42fc8d270cda41f243cc0350bca090c266486f995e0a8a427c7f3006921367dc80350c06210e36085c10bca210c00c801d04f612241518e5d108b052c0fd48438d8217042f28843054603c4071821b0911210e3128caa8caf195c2a48a24908307947c5482d8ca2145c011877520c9204e33283750eea150604185408fd3190c6878d2510ea07947f045e98bd218fc63b81a50cf9180e17680351f72179430187e90486204c7dc85e505e618bc416866d09a120b62e085e506a620ae30b8ab11a4e16e2409cfb909e217e628e8cb28333066402185f886e30b6c07d831b06e20a92084c4f109820422301c2ed006a3ee416f862f0fd24144409860310531904584835290270bb401a8fb90fd219ac5ba80350e06414416f87f312b206a43448bd7128e27c432682730a5a3c4a3f9c5e504851fa67dc8313066e335a301c9590cd63f0c3448bd70c0626fa3e9c1f30bf514fe41589f68763178c29f83b08613395418441c5861207143dc4645908e191444f47c38b9611941bd90c28f730874184d13b061118de19d88370c6d1d0e7c98b0e8c6f1d0c64d45458546189413d827d0a8a008c02e8636880b2d341da802108091dfe810862505451d5e151827b0c0d1d362328e9d1e86020c00c86068e871d0c64a83c71c3d1d0e1e683bf192d1cde5e58d3e8e2f0f943034705803e04d237cc9a9041223aa361c54910751a8e24084e88bf3021c0cc45578a5a15d45a98556864f189c19345458e0a17e2202c54514fd0d5e20283568d331a64519835d06c2289a34cc35f06c22872349c4b5196913be09a84ee8c8b06ac4fa45138ca2144a31bc21b1b66181e0f581fa8c033ef452a423395a608cc2d445f9880224ea2ebca4f0e2e29742808a4a8ba3213c34488568b0f12d47e68aac8afb126c84945778ca214fc322456b886a2d341a545438f7a4082255c4ab190d150627b843c895b12b42b6856f1c2512b66ec856b1bc50e8e1d18c890ad63232255cdd9078a3772244c5170b75106e2e49066874715b46544385814a1f4a1bbcc3917c90d6e0148027000106c605181b08697327457c43278c4a0d5a17fc361134e316a175ce131bc615bc70e42e588ea0a3c1a384ec85a32db42a190688523173414842938c6618d44ef429184d607a46508248840f190c0f485e70a8103b64df83631399035e0428a7a806b00d4898405f89ee18b44774035966e017c01a825701ad017e1488207006a017c07680d7098618bc1498a2105ca3ee459882d085cb172c17242d18a5e1a247fa8fc311aa25f44f2827304120b42172cfc30d123ee47fa8a2111aa25f4327852f04e6082433484f313ca0b46236815905fd0a4e02f8d3d1f810a4606b80ed0d9a3ee2103c03500be03b406b80cb040e0a4407880e30e860ddc82f814d053d0a462e982a5052218948024291854a161c31288f0840f00d402f80ed01ae081c16f8cbb211e204413d8222840f130c065863700f61a247e18a21064a2794236864d0fca14bc49a904681af017c01a807b0986081c17186370c9a1f9438e80d6840f00d402f82e50986081c14b851b052218dc03d864d0fca1a247e18fa913ca25f42368bc0840f03b402f80cb05a2081c45540ed806a03b412b82eb00be00d43448fa9210e130c14942eb806a1be401a805f098603b431b807b0d123ee47d48fc3210e14dc32689f1083a1f8c29989111fd611b44f242e98ca63b4a076c05f006a0b940768a210c6e01ec29786891f7223544df84c31f8615f4448860320621eac06882df08da) (ReplayFast.packedGroup 6 0x10fe2358b9e886f11bc5cf4423912e243220dc423099a108c030845708362f0c7fc44239f82115c810862508360b7c061441b854e01841eecfa91fea0d447e143af86362cca1b8c62b20ee157a1abc61915d50d4606d832798ae398c326431b873a381a18cc55d120d0c4e333824885ff08b467f42f782923cfa156c31b0c4a14ec29e89c2854f3dd403d42a38ca21e1214fc34b07d2326214dca4314a629bc87d8a2684f712143f542578f7a2e3a125c4f30211077e4c783f1134106666bf82dc8213193c45a40fd938a28141f889ea81f718f43ec8e9281ef03dc4ad863912d503de31d863d148d03d62f285c10b7a16e430b82a481e3207c03d40af808636ea030cb7f015e3ee469e80af0caa0c4c0308c7101e232ec26640f180c202bc189862f0caa31c44a5827901e2077c38c819881e302bc189862f1f72195403085cb084619a2075c47b1f8d02be7dc80610d9a3ee403086030b9602bc18c908f102209ac192862504f6088c1ee8248815f180c07b80ae8187190c48540af80c2172c061862f01e203ac07e87f3015e095c07a40af8c0603c431780610b9603f407d87f301d6190432782ad015d03f632782a681f7180c3bf80eb01e2030c07d82f701eb13143358fc31932280c2cb89eb160a3f92075c0f10c8201842e5864f0c5e13dc638810908e603d407580fd0536204c7e3829f0936354a07ac0610c060a8a078c60300c203d4078870309e6092c06882ff227a19b43a688911f8617541ac83eb0cd612447f287870ebe2b4a179c51d02e62502078c2f300c2092c07882ff0cda119476085e5086e0bf41b78a9485ff03d4264424b81ea0bcc301824b099103d617980610c0603d4151cc6f05450bde2a2806085e713342408060855b01842e5913d117a1cda153c4f3166219a2152cc9f043d0a7e2a3882c81cf006404140619f7201843d88fb900c2039c629891717861332073c2a500c20c6c07380c3054e0a7c6a180d104f60bdc63a82ad05e60ebc38b83270a36102a17bc0c301ce01846a1831b053e09b415689fd129e280c4e289e30f322752156c06101ce0c6c20d42a59f72018407382a5195e1bd2152c7e9211d018607386c100c107161cf855681af1a643f340619f72039c030908f04f638143f980d680c3035c320862f1052018428c847b197219fa030c0d71786018415680d7018618bc41481c50c82193c07382a519321314057c62f015d018606b8bc301ae030c3178829038a102c07382a500c2326213ec51f196e441a030c2a30eae189413d827d00c2008c38b9022815f02bc3db803d0c0d0ab606b82ad018618bc06b8829038a0a96152866a855b130464c42a5938a27ac7f28a0313ea11641f88c3e838b190432780e70c5e1dfc41385c9204201145e58625220e10fc4cc83390e2d035e15280fb038a03c407380d701f60714073887901f6071406880f101ea0a9415682f701f6018c15281c501ea03c407381fb0c0e00841aa8a950cce0ee420483e91a461474426852685ef030c2c642ad81860ab4179cc990cd60bfc176c59714050ab62e48fe6854b039c152908f0c36327a152c0fb01ce210a0e2c0e7165203ec07381c50497018c3ab41c581ce03ec0e2824b054a0ab426442db8df229ba156c4c708ea13c43a18b32854b0ab415386270c4a09f433286670ac63f7457f424b81860714073824b0b190a761ab8022838b039c125886e81f7030c32240f784ee0ce43218d7f05ad035e18c908f04f6035a073cfb901ce09e40b380f681cf039c7dc87e901ee3ee4073831905ee0a9207bc65701cf3ee41b886410c9e0bcc31780e7062609e407b851908f62d2c07d8ba1033612fc2c38fcd09a62a1c0ef83d70cc61edc738835081f70dc407b8b091f7103de073827906260dc47dc82f30c5e03dc07d8167038a3ffc0ccc7b70f7103ee073827906e23ee43178cbd0bed03de0ef80e786e20a7428d82ed01f6039c06189fd129e280c4e289d5130a27ac1b1852d0c7609cc83540e7853a3ee41b8819901ce03dc2a14199863615fc15286250abe198c63c40fb853a0c6c07d84f903320b6a14ec2ed1f720dc4320864f05e6030c3178089112a125441484890d2613f428b829d0f6e02bc33481eb007a07e42f682428d27190428c847b0cfe12fc0ce86928a2f145c42344959f7222541b880c309820424335864115d6022464c8a030b2e125244dc59714c9225617983711f723dd481090110c4614ec44a889b053a01146058d0109fa147c277489b86e20bcc44a8fb90c82408457585c9019e16dc2694895a0421894808849b054a15fc1c68fb90c8219942af8aeb019e1ef217bc26b05ed1fa61358811162221a23dfc9c506c63f0a1b8c60305e60dc426647998c7614b42358c1486e30bcc1b884d08cb73b5c636465785da35e2301c0c305e619122fbc40718fd163646d889f129e27144f1898513d63334502451791b6227c4e28c9313a9125646d889f138a27ac4c2815900e233a217bc2f70b9a063412444898c8236fa21cc805069215221eec5e50bee42bc2dc42ef833a067c34040c381860f747dc803505ee17941358d1e8203147415f40e398fa19f2061cb7f05de0404671913d091225a432d82ed1652125426480e308720794061449585de0404671913d09a50406177882705de12241768b2912d2199408080f50f7e))) (q (q (ReplayFast.packedGroup 6 0xebc18d82e502e6156a08fc35f12921b9a023c389098a0e2416f804704d630aa023c2df008e0e247dc811f0c86018c176820708ca19b416980c30b3a397409883e906de0dfc82d420780c201fc3df8fa91406271429688db13c6074410343898bda011c264434984fe2b62176c0471f8509164c284231409081e50b8fd0808f0b7c103804704d6052c0ff405d97460912023c4c7040e0b7c7dc805d048e011c1c4405d85be081c2df84c300ba3ee432b826b00fe32643218b1106922ccc17643498a9632641ac8c690ab60d2423f83d28ab713c423a8cc2884709fc19a8ad8840f017416f82071f72190c27b862d00c2042418f8293866a1824498420780ba01fc7dc84c70986326410386430c5a0a4c2ab82ed85da0d2464c429380c20a4c32184f1125232644e2835f1f5211d427880d10c9e18b418f84231a46381c7f2877504da2e0446d42939932018410384c305da18b42a58c990526155c3218349938a27ac1a48fe48aaf190c5de835286930d7c62c8c810f561ecc2ea87950ed619ec7a084ff08b243ec51f42938c86193c3168b33100a155c13f833506920a4c6874557966631a423a84f1063e108c661405d80ba12be6968fb888ff278c4dd89c5140a0ca44f5405d80fe01747dc84c71932165c50182078986081a1e9c89b1425017616f8fb907a603bc123805d0713416c061405d81de01741c48de487a701fc46d807f1f720f4c32184c30c5a018406c835313d627147d48fe503a20fc45f283770f5617543ca87450cf62f4427f90fb132d0f4e7dc835188ea0402149c6090a9101fe030807f06a107a6321893080ff354403f411f83d20b4a03fc0611f521a24325847f023e04ac03f8a6d1f863ee46b689db03a2414414989f11932235c336846506b217541e98e5a88ff131c64c812b08fe0a4e344864b00fe29b47d48fb91ada27c44ed81d10c8614b41cf8b5d0aae1eac2ea87310f1a1d04757867b0af20c8419a84ff12fa12bc7858fab0fb60bea08fc2930a963ee4828811e8527018426382930ab601fc07684f90c5a1a244118fa91ada32642f080d913e2276c4f9897d03a20d7c10f839f041236c47368dae88ff081c7dc429380fe0b7c5bf82931f820c7c321859c85270a4c18b868910463ea47dc8c9912fa27c44ed82710dd211a4237810113c910ee497843a80ff018403f412588fe049203fc35100fe0b7c2dfc1e91fd1156e1038fc080ff354403f42a18542008a03fc26b0b7e29b416f855b185601fa2dfcfb904d6173426382df193217ec32b85bf0186011c0ff905b0dfa091a32bc315122916fe14985bf1f51011e02e804685430a0c061407f8a960a82023c07f01e60e2402342d386720b4a2dfc689104627c44ed897d06be14b437383ab04e21eac3b385bf0d3918ce140884082430ce409082d68b7b00146518fb900c241442de42a58c32188c15245bd8b7a35b2303c61320e5180e2a28fb885c714945f74005800a018417142a5854a2ac2002c061000917a667b85731a1117161009112800b00d42f48fc1043203b401a8fc10d0617943f98ccb1f4e1a244ac80ed006a1714499897d128e22644f289f113b60564296846f0df636443bb84ff09be0fac00245e99ada00d47e085e90b7b3ea434481d1128e334c4f84575993215162f2866c84cf100c1338a150c4631ea22dc94704de1f8482889f087a70e6c2ab40ed81da0f460b28a2084b7032c18f40ed904601842de812b01da0b7c2c68a6d0c963ea47fa8d5104b630ac13580890a8a35b212dc68913b616347dc8ff514da0aa464c820706be27c4776852d073e1eac3d987410ec220942ba83d307a2075c12d805108b607d44b6826b01120edc6b6807119d917b65e18fb88b7f11bc4f245bd80c203b41a8c689054f0a9c48140ed904601842c680ed1f82190c7ed8bf10b1a0c9e19a86430c1103b6076858d1f823e9c1938a6d0d122cdc4be8271186635b42e6905104d627c43198351181e31621a8c58d0d1225f47fa852f06b20d7c64c85f51a7217541d784c113ca1c8c4ed40ed9f4e0c9c2c68a6d06a23f943448ff501da3f0c2de8c5886a322141a889768b7b2fd48464327864e156e2c38fc0864f163418f83271f82190c211c62d0b821d9c1a943278b1a29b43428423064e25dc47e88d104e207443f0905113a10c9e2c68a6d06c61a24193855b120629b406d8f1f1ad9156e436855b10c90c9e47a88c9064e2212211c90d11ba275c21183631e3d163603082e3006a15fc3448fb9128e414413789f10fc207446b6858784d62c422bfc0611f4d15764a188fe8a8b07440388cf08a4f13d435142e589e20b92147c4f1051d146e26182ce8a2f18b47ff44958ca216fa005c0610015124603091048913130468d42658156099222bc1d119a9106e1408b3a86e30f343d7432781b63c7a173c34b029e382a153c2e7107d0596810862502ca0b7c22b80611f823ea417380c31029059620d8d8b1f82106c1b88061054e40842e48fc31f5216dc19380d102ca033a1bcc379071a416c0b687bd1a1d106e7e090210c4a115c20d82f10185106e5e184d086e3106c22b8061054e17242448f751f82190c1b88aeb11563e54361437189e20dc2244c4571eea12047dc43718b9222ac18f8370890b22ac18f44818c862fc47ed417789e205da23dcb3301ca13420bbc17705c9) (ReplayFast.packedGroup 6 0x228a05dc037093e12ec6ec8047067e0efc45c830f1731019e1f2803f20f900c60d1812b001e321c03080bd21ae377c7ad80bd0256003c643803d00c2435c03280d1021613040948de107ce29b409e8ddd0bae1b6429288750e3a16b4490400f8256014409b88351a4202f43418ddf0062003c25d897303360b4c6c687fd158a0edc6eb8ddb07b6135c3bc8ddc801f00c402886831bbe04dc6908835017a028c0958dd900ce36340078073090e126c7ad8dd7186e00b419f806101fe0e740208cf302fe156c0198ddb0822101a039c0610205003e03081a1215205ec05e80a300a215046eb8c37001e04a443a82a91ffa0b5415f8631099a376419f802d02f606846ea8d8d008e377c0518049090e126405d8cf3032a070c2ad8033063a01cc6ed84111a4d02ee243817b034237546ec80a3009201440b084a100e61c2419f802d0342375403480a3009206341d380bb0d4e015a05dcda50366008419f8dd500d21bfc3478c7306d602ec20885510aa6101c52d8f351bb506363aa8f390dfe3cf4639824f08222e346e941619bb200b40518160801f014461b8dd71baa36340238dd9017a01245c98b95093e12cc25e81c319e6010400782a3174602420b0caa91171019e028819b106900c602886831bbe04dc6908835017a028c095861b0c4a0634679802705f20aa4165827f050209dc6ea85411bae0cb40188dd9008e019c0cd8d8c80cf009c6ef80a302fe156c6ed81531baa009c6ef804904f2019c039cdd110920582033c067043606f41128de300e609747a240318976066c6c6817f0ab6376c562858b1b4a06f40188dd0865b02f42a08dd7004e01441dd8c3709761afc1d9819b1bb60e746c6817b0ab50be60c68cf300a21a0c09b8d21106a02f4051812b0342066c86689731b1a127c6ec804702fe09e461b80450936018408242799b1a37546ef81c31bae011424d810504f2417c6d2833d068e00c41d28ddb1ba21d5426b88690eca16941fe41c3867e0e943ae86af15710636312861b00a21a0c09b8d21106a02f4051804902562e4c5ca80410342066c6c682f9219a25cc0c68d550936130461b8c98831b011c6ec849f00d237540208b93172a05ec0c6818b001e070c011833d065a0e9479c8f3d049e09746e98a3b1bc50cb61dd84ab1fae30da007cdd900d2374442489a317623ec4008800f1e721c1c3d383a5044a12ac7c78c3685f3066c6c68069034237540208ddf017a0aa413f828104ee416c09380ff020a0cf40bd852709361c246e8884905f205844c984d71bb60d346ec8047186e1a7a0b0c2f900d20cb417c806902c20cc4370850e8e13086c11b81f48df31064820887e8deb057c05a8d4c8dcf20346c6445f896a117c6ec46cd8882376a22fc49f096e000c6a64447888e117a361cabd16ca298a360c3c31bc11a8e0a38d4c8d370f1c6f046999bae1a4e1e68de08d07068c41a42ad855a4082286cb0d161619a2166c50d1f45065e0cb82010599195e23484ed0e8d192e01a8a048c8f187488446338c2e327a302c4f91499180600688a88bdb220c06d89548bc311142258e468b7f00346b1455d801a15744f1459d89c6101a2adc341082e1ea481e80748a83126c753439987320f84808453b8586395228dd07503d5048623781208a0701847d444d996f2008434a44959ad2317c5bd4489841221c47d6447f8b9211fc8108e350be511fe23385c908fe0f8440f42a1889e0a8223fc409111628d223dc3e108cd107620e820d103e147475d447782662a32211c04f00da112479e43d38dfa1f4a1d7c297043d05ce0b9850314890e262f28fb886ff003461e437988ce0e621b7c209045e1c2473a431b92ca1a0c4b842f58ce61242172c1d105c90bb60e8892c85cb018447942a780c20bd2150c0a5049a1a6a14ec44108261e8a147c3bd0c0906167838eef094a113c6d08f3082e7140c30041258c3205ca023cdd9089e377a006c0610636011c884853d2132173413581850492010c29d80231eea0b7c0fb8a0b1dfa003484083351f71048628084d881e70a0c092404785be011c7dc8643063617243fb81210b6d011e64c8fb9178603cc14783bb008e27bc1538fb905be13242e48bcb210a4224150428f8d1203ca0f4c5c9179622f469a417985da14f459240f393ea07a47dc8bc306de2f0c278864307760c6c2e49085181603cc0bc908917960a3c23d802306f22f820bcc4750c56190c2e18539191e05e46878e45076e0a0c13f905b053a0d1c24a40f388ea173c1c384d120062ccc28d847b01e60b920f4cfa913d63ee418d81e917860dbe1dd84c883d317245e590510c56190c3279085211211e482d86290a5614e45e182df1406278c0f484db04e2261218dc0470cd50bb623b80e51e4d0b961ff854085a7191c7c5429384e2306a10bc7310baa3dec440420782b23eaa0f2c39d048d0716140821682f3194414081e5174605e203fc1d100fd05ce3138f8a80ff165c0e24047808e0b7c0b940479f722f0c023407d8fe63ee2023c07f00c2011c4c2807d13aa2dfc501852d13c618e42358fa9173e211c3c08eca80fb0b7c03e81739f72190c149407d8bda01fc0238b7f140614b44fa82df13c63ee431c864f0c8618cc26885ff02e613dc3e1837b18e2122403e818b173905ce0308fa9130a09c40b989eb01fa41220b9c06106a2)) (q (ReplayFast.packedGroup 6 0x3a2c26a8117093e000c690800f088a12ec6a6852513550ab61dd86bf093e10442138cf3055a12ec6a642ad80063484007906d053b1b3c7a98b8284f3000c690818101661a94087815e84a3000c6908183013a003c858841110fa2e0a0e9c0031a42426c3678f531706104420b8dd707c6119a0d6c425047633cc35b86f1013a000c69081830359073e84d8d4c827b04f48588c86827b074c6ec80031a42003c028813d0d4a1aac77786f1039e05ec0c18cf3215e1b442718c371bbe06140de41cf801e11ec6eb8de112c6378c2f781cf1ba5074e0018d21001e3634059817d2162321c01480a304a21bbc3768f711de601540af81d3186d09468588c870146000c6908d8d02fa06b600781ac8477000c6908411084a2e0c67941d389aa399a0e7c0a90359070e25281bd833635320cacd4d01623cc20c6c4a50d45058620884150722010c679412d80063484007819f1b1a05f40d740ef951a221c14e40b78822109c366845c80e7026c007888915b9005656e809b12b9000e6f0800300e633cc00a817b01de375c05b83bb001e0f6c6ec833f0dfa321c56e879d0d4a3bbc5b48de30bde374c1168da480e700540968002802b0584643801500e6018c05b416180a207ea096c0410866219c5c98b9510ed044e01690e281df000c1f080b6817f3bbc78383a50022044a01ec0ab001e1f543bd4003908a000a019cc87001e1f52001cddd016e0eec00a800f0156000c6eb80ef190e094401e8dd900c20cfc86b8033017a36346a680bf16c206e2077c0031bae02ac05b83bb001e2a343578729025a05840778ddf0a4a32120b0c41108321cf467940ef802a03ba096c00f0006375c54686ab0de202ac00a817b035e14946ef80ef88be1332001c003025a3532001c0b707ae37641f28c87002a000c05fc49f099902e60cf8d8c816f326400a84d30296321c34c818d01de376424f80b9190e02dc05f81431a9a000c08bc4671bb902fe00a80b9016e0e3c05f857d055a3a9a05cc14b00cd02de24f80ef1bb2321c0ca8ddd16c63534643800f085e33cc2108ddb02c20f1c2248343013633d420881bd075a241c35290e71e0e1d244ca811707f202dc05c863b0a66176c52d41bd990e026c013800f1315065624f80ef1bb2003c1e2845f0006377c6a685250286212a05fc0bd1a9a02fc6c6800f031a127c87286cf1ea60054746841101de3764269814b190e028c0018ddd085e295c679418d802a13220c3c6ab027b028c0078ffb1b4903be00a80450f9e0d141c885cf1cbe0ed200ac13d1bba121c5c98b95093612646eb80ef002a10440c38c8704a237646f0818d039e12b474e81f7047628ea0c6c33f0eaa1bfc7aa8da4830f061c007802d151a1a9c37f836d1bc205ae2a98da481df04f46ee818d082203bc261816a831b04f46ee849b1bae061c243800f031a130c0a58c87005a2a3435386ff18e60d9c6ec83410d7e376a0c6c13d1bba126c6eb8187090e003c8488c87005a2a3435286a71e0e1bfc63983671bb200441a08ddb0d7e127c25d81131a99061e1de83cb1bb20944643416b8936375c007841919e63afc64383cb1071005600a800f098e130441e4015827a3774007849f01de131c2e8849b1bae127c0b58dd9067e013c26383bb001e106467980410e7a021c0c380e91b1a01a400a8de1136202d46a68da5219a154c536886282ff1bc429481ae82d7131c1dd849b1bae121c00783df190e3784053802d151a1a9435386af021e1bfc394816b0832104c6798ddb0e7a3a2c0bd818709aa36347ad81a30de905ae007885706da111c03d85951bc6178c42940ef8936375c09e8ddd090e003c0778dd904a21afc6438ddb079600b45468413068205aa077c49b1bae04f46ee8487077a0cfc26880ef0286052c39e8d4d190e33cc0168477083205ae77186a6827b126c6eb813d090e003c23386fd07b6321c6f08dd9067e0dc46d24161a23e2b7209ec4110936375c37e8c87090e1a4c051813d005a003c02a86a50d4e3c1c37f8c7306ce376419e80110766127c25d89951a9904f6016800f07760f6c02a8dd90d4e1bfc639412d80c2049605e854081770284755807480630f246f0400f8256003c64380311a9a04b469080670dfa375c6ee812519e6106405d412580623534095812d1a42003c643803d00ce375c37e8ddd04a2376419f83bd00c202ac0198d8d016a01a40258015017700c46a6812b025a34840078c8700ce375c37e8ddd04a2376419f83bd015637842218da51eaa1d3c3bd852908b900566f08411010e08940fb8b87002a36946e8836306ca06dc0e94015970e36946e880390aa606dc00a4033817e03fc082817b030e121c6798419006500c60cd800f190e04ac01881a3008f011c00b806507be376402783e71bba110c05583bb003e00740338dd71b1a3484059817d1bbe149437c8cf30176040e0d08dd4817701a419086c91346374c6e88237225a05ac10d404780ce375c6c68d21016605f403481a31bbe02ec1dd83e707be37746f08dd9008e02ac292804f0df233cc01d8103025206840928dd50d92268c6e98dd1225a369436982bf0aa63f540b941038776127c0dc8f390ef61e9205dc1a31bbe34840338dd7006e36340be8ebf00ca0184679818f003602742ad8ddb1bc236940d18dd70aa602ec09486bf024a376409a83bf103e) (q (ReplayFast.packedGroup 6 0xb4a00ac02f1bb6066c85e8014814f17bc6f14095812a35340508dd30bde378c12e81028143093c0814095812a00bc6ed80751bae0d040018d21006e001c225806d001e02c484d887b0d9e1d940508c8703a633cc0fb803b807606cc0178ddb1b4a06dc6e88237170e087420885a507f1028673f818680eb001c0018d2100ea3534050909b1cfe1aac0538b1d190d028624f84a5014101d603a897f190e37841e38dd909760f52050c3d51bb101d60508d8d0336001c0018d21001e35340538c870052028c02a86a51e0e061403a40a784a233cc21790b08143001c0178ddb0006348400780b309ae203455b8c870dbe083c78c81471a9a3cc403ad09b1bb2127c1ea406982f602dc55a403d882e2232003cddf007a376403480070d823772039cf01179a1c42003c0691bbe00f46ec800700e6375a003cddf000e119c034803d1bb210bc67982510d36321a034c0691bbd019e00180671a4101a664c8007800e0eec1f083e51bba02ac01986ef0a5204b2003c3bb000634846eb800707ce321c0cf81a31b1a35340be8112800f00f46eb83bb1bb2378405c802f1bb6377420980ab0006348401b83430892013c036800f016605f40038cf300d207546e98da5034a04642a98dd50e960da44d1868b0b4a37440d98237043901a60be80ab02fe1df201ec02f1bb6000c0078f7f1bae0d0401e8ddd0156104c03483bb07be321c6f0816b1ded01a603484b507660d3c00d8003007a3dfc26490f7010a067c6798855000d01a625a83b30006091c264403d896a0f6c23383b3017613cc4ee84c8805f00f40178cf3000634840c18007035a04f201ec02f19e6000c6908183000e0f6c59080110d9e3d4c11d8466805f02842128ddd01ba10ac214802f1bae003c5c98b95017e05ec01e80750d4a2a3464382051e8500f605084251bba03746ef8525088a01a46ec80ab0822029c35f845d07be00f464340dd80d237640018d21222212d40cf83bb07be2b146c68c87101a13547448ae50a4102fe055800f1bbe02fc29281ae80d302842128ddd082200bc6eb80df1b1a01a4087815501ba06946ea825d1092093c6f18dd30b6a08dc073821c82ab000c06f8d8d00d2037405084251bba10a4208802f1bae2d6c0c98317021e06946ea825d1092378c08bc5b5043d043e1de8443009e02ac1fd40df833e037605084251bba00bc6eb83bd088602ac20880031a42003c6ef80bf0a4a06bc22e817d0ef6363479c81c3037102860508ddd005e375c0018d2101be037424f84b5096e37646a68443077a22e4740909a81bb037c0508ddd0006348405380dd1bb23a2c35f8e7309aa0f7c6c6880d190d037606e8c8721fe0894545817b007602846ee8443009e037c05580031a42067c6c6845100d202cc27a840b034a37544d18dd10b6a2e1c6f18dd304ba3b1a06ec0a11bba110c0178dd7067e013c05380df09fe02ac0018d21006e0fac0078a8d15221a94777810f037218e40cf8d8d00d202cc0be80dd02be05743458e5108de09c429a8ea081bf02846ee80ab005e375c0078ddf0a4a02fc0d7817b1516321c1e5803d0f4902fe0178dd7001e1bbc3758f7100ea2a3464380bf1bb20f7c35f40bf8dd601d4053800f005e375c3778f71151a321c79c8ddf000606e40e1818d030a011e0238d4c814f00bc6eb83bb077a1afc6ec40a18d6604f203ac49f005e375c7778f07037200446ec4073877e378201fcf31094a1b5c3ae88b8805f000c690802f19e600fc033c183000d00fe1f08154805f010c21380851d7a13d42138ba7008602141a38409063a2e4c7f94015800634840cd86e6800f377405080031a4200bc00a8073093e00fc6ec80a71bae019c00381471bb6353420a909b154a01d2053c443014d00fe05080031a4200bc00783df0976353400880b10d9e3d4c471887f00ea037c6eb8411090e00fc4054073802a377405080031a4200bc0398dd907be1afc6ed8415088201d435886bb0e921ca423081171efe02fa08bc3df0d7e376c6ee8dd71d2a135405d80bf8a4a377a05dc6f30fa101ce6ee80031a4200bc22180731bae029e20c83bd017501ce6ee84430006348401780731bb6105436080ba80e700541f2803f1bba1b041a38ddd0886000c690802f0176104423f8392802b37740018d21005e003c643895f1bae01cc56e80150d5e104420a87291bb61e946ef819f1d76363426a827880e7377464383cf1bc100460018d21001e127c25d906d1a99001e1a3849f001e001c1dd83d707ca0f846ec8c871bba029c56e844300661a943bd8eef074a004415f8d4d096e01cc6ef4007868e127c0018d21001e001c08b84bb1a9a41b43678e7f1ea61aac56e8c87007e019c2618f331705001e00381551bb9001e0038c87017e130c033400781420ab46ec80031a4200bc24f800f000e015437086a71ea60b546c681811d7201d426a84111d7501ce0018d210306149403942d5893e0d1c6ec82ad0142003c0018d21005e0154357872908861a9477783a500220afc0de42d3895a378215fc00f000e39fc22190e51e6236346ef89890b3902fe5a18cf3055a0d1c6ec8443093e00fc03283910822000c690800f028e35345c180bf0d610ab61a38455093e000c69083bb095600fc4ce806709860e44679814708222e0c6a686b51e32426a08bc3bb2222377c1dd86bf055a) (ReplayFast.packedGroup 6 0x3765ed8c1f20e10366455826b0732319a05fc5e91a2102ee61a83c1184902e64108005103902de05b89eb1f720d44263864480d301a446340b7816e27d404c83eb0156130405c89e30f223a4a05ccfb9017217fc4a740b9a0a2280c327809907d61354260862d1fca14cc4f1894f08de140431c8643131a09b481f40b7816e02e405d8fe50982140c7dc84d50c5a17944f1894f0a02155c7578d2d048a0c84149889e8177140c7dc80ab05c2135426080bb1492140474981ab0f1e22ec38e8797070234b445f829b03a223b205dc0ab098202ec23789e2817717942e0826f13c63a4c07d878f0a561e5c60c85b8817302dc26a80ab098228fc533846f1846298405c896500c224841708fb91996299429689110e362b9c4bc88b71a5a23a205cc5ff1f7102de05584c1016e288c51f83f108de02ec05c896500c224847dc80bf0baa179c3f885a914ca13fc3af86391fb61bdc13889a4817f190c757867b06420cd427f89a51ca209c460d879f116e1cec696907111d102e63508a6900c202e449040bb8a5614bc8518a60817309bc170863d08de0fc4826898d0fae175427f8727057a1a0205bc4c113c61a1c05b85a509aa03f4504889f1ca634b41c080d90f36236c4fe89850ebe331205bc1ab0157131c05588468167015420740ab898e2052053c0a70896114c71d40a79c6e113472040a1858204a204ac8bb11660fc4453408d806a03f2036c4a51591019e030848480ab0154036806680eb050c092406d82ea0982033c05509e6019c03681750ede370a036c4f3034a05d4275406985ca259a033c65309e6172c03a806900f101562e584f300aa100c036806680eb18bc76a406d8ca60c1427186690c5e01e2033c5cb00aa100c1ff84f300ce01a628e8fb880cf194c27780790c223b5202ac4f300aa172c0338a0f0ca619a41828bb7157e11d447b87ec80cf13cc3088dc280ab015418a85cb09e6194c33483150c0d015602a84f30ca60c542e58a2909cd0156133832500f1011e095803a807f0c6c4b0403d80c220c201dc06106fd00ce457839f114900c627d831d0102065c571402f8336068c81384e8802b1b6c55c4011800642ec175400f860e088a003c8b90eb239fc83640038006348400780070022377403380ab0a4a33cc0188dd70066104455a817b035e1bbc78c80151bb200f40ca4015802237740338cf30062375c0198411156a010c043831d002a00bc6ed8b95068a05841c984f9065500ce0188dd7002a00cc6a6803b0cde00f600a801100ce33cc6ec803d0956051c75f403d805e376c1a18f711e7200446ee80ab000634840078c6b008e281c643403b8022001c6ee8525015600bc6ed877b0f4100ce0018d21016200c46eb8015000e00446ee8525015600bc6ed844b001e11843bd8f1921363cc424f8fdf1bb100c600a8011000e3774292802f1bb6112c0018d21001e0d04209803100c200dc055845d0ef61df43a786f106ce06bc06d890e802b001c0088ddd0a4a00bc6ed800f0066376400a8dd701de0f7c6434033877600cc00a8dd6806700bc6ed8343000e00446ee85250156112c007841301de1174643877b008e3ce46354015877600440338cf3000e377429280ab001e0f9401986ef0ef601a40d74011805e376c0018d21001e01d46eb8037002a00441dd83e707b6321c6ec80a300aa3dc4211401180ea375c003802f1bb6000c690800f014200f40088cf3082e2e0c04a86b50a023c6484d81bc8023028400a8075000e00bc6ed80031a4200446ec803f0846029c78c808d186d00460508015005e376c03a8dd70682000c6908037000e112c036800f17262e54059849f097600446a686cf1cfe012c0588765028a1a5c79d80a31ba600ec64340a7802a000c69080751bae00dc0178ddb001e00fc2118f391ee202ea01ec0a1007a00540178ddb00ea375c1a080031a4200dc003844b001e02dc67980b91bb200fc21180a71e723dc43b283f706ba02ee02a90b7008e321a05cc02f1bb6112c5c98b950166004436787650e260fda05bc341082e2e0c81e83f681670ecc1a7801b003e10cc23384310cd206243ef8af30105029e00a802f1bb6001c225806d009e00fc77240a1805e376c03a8dd70682001c0018d211b1a135c55b86e3022a028201ec0031a4201d46eb8037000e00bc6ed800f007a3634059817d09ae1b2a04ac417116102363ff81c3039d00fe03a8dd7005e376c003844b00063484007809d014633cc64387ff1a9a378405883bf007d00f603a8dd7005e376c0018d21001e2e4c5ca819b08ce3534058803d19e610c404680a30152321c6e9892f04d606247a1408d80063484058804b082200540178ddb00ea375c1a08007089613fc036800f101e3b9424f84a50eca37641fb83b3076e140428582471a3a28c200ac0151b1a06746ea824f04ba029c6e94015802a321c003809507ce127c0238dd90766006c03281471a9a02340178ddb00ea375c1a080031a42003c0be897b0ed2028638987a8808f001c27f8003038612940c68046802b02340018d2100ea375c01b802f1bb6001c225800f002a0eec02a86a507b602846ec401580ea375c349807500a2025424f80031bae001c05b8dd9076600540a88467048e132a05bc00f0006348401b808d00aa1a940178ddb08960e6c050ca91030a35340508dd30bde))))) (q (q (q (ReplayFast.packedGroup 6 0x2d3441d84c50b6201ec42340158052034422284531b0e113c6bb844b1afa0d346c28051012e13fc30d80150cb600bc5628b4d14c6206c1dd84c51ee6211c0bd8a6d00f60014078819d10c221641068507007900be2b385851a9e2c744738204802b1f3469d401380b6112c22282250026005425d8183076e0ecc7248e15187616042bd89af029206b200ac2250026113c2228453011e13fc7078e3f14a2005411c8e0e804b16d48854015985a016c16382c505820b246f58775002a00940cd81631f0500961548c2d00b60894259816920ba0b442d98e35004a37fc3fa8e2b084e341c1158dc6802b38946f582a9041e37fc0cd813f1b35004e227844509fe004c0178e0f14a2050400a81a1033638946cd813505520b1c1078deb027e37fa09ac19b026a366a00aca510292111422784ff054e30b402d82a9058e0b14160820f1bd641746ff8e35077601441f48427002a341a0a0c149028230b40c6805b0336058c7bc905c831b052416382a6828330b402d819b02c605046f582c70b0606b20a0c1d70336366c827813582821f34698402f80260eec2258445011e025c25d83d7005e3854704834d158a00b434a856703ee000a017c3d709760eec02d844b088a023c04b814903ca159c2c0857b0b0a00bc61d8e311bda06b401682a9168a015a017c4450896016c0f285850ace12ec0a483d70776023c04b81351d123f34279802f031a074c154856703c21c0439781da831b37cc6f38a6d1b4e154c0c681d4826b1114225805b0bc60792009c05b0896113c222845309fe314470d8e491c7e05240f284bb069a066c050823b1b4604d400990c102821f3469b423b8c32188c81382c70b1508e60a482a6846f12ec87489ec837b35ac6c18b411af60f6c5a68d4b037a3e3c44586c319c2216c11681ed1ac106f66c48d4b1ae6310c0de421f8b66351c6b785611b0206f61e681bc842f085c6ab85b5042235141168cd8842f089c6a2409d826e0272109c19b02c5002e005806100f1083e2da820b9faa17aa102c1dd036a35220fbc0570d4a3bd40ee8f1d036643b46fc41e58976052456283b91876007c4d7897283b7159c2f1807b0b41075602b8a59005a37020e9c19b00b6111404784ff0bc231346f98dcf0d7e2b140b183bb0ace16040ed81ac839f0d340e5c3db0b25060e25d86be813b02740c18f891639070e6458ca70ae632b20dbc05d06c21802018c0d1006101c6489887300e223020cac909122621cc48d88f919f623020aeca0d1422286c0908a1282af200c344880881ff109404340df8ed61ce2066c84f1f7102be0498d6c812b018434480ee81273ee4344806112060744077845b00c2240c0e880ef0126190c7fa80950c121704193832112fa3e8c138871b0fc21cc44f885c505f50256400880300c2240c112829713e625f429780e701bd024e0bd80050d12018448181d1001a29b414487e514da003432681cb0bfa300203bc1951205019642a8095114a229c45b84591c2901762df815d124d01063228005115900e63f98023006a34b426186448047130c260802301960a42011c0cb0082329401c84730082144401180cb03a5010601c847300ba127432c8c9908ce010202ec5cd039e03fc01180cb100a017432a80af03850176324862d08723392020c039039e03fc0118649019611cc3168ce5087243dc24e80410cc626b402e404181fe339401c81cf0046192406584730c5a43dc24e834b0cc6019400d805c8073173401c8019019601040ab80cc807300e406580cc8073049c06580650936008c154849f0caa185435c860d0072012c03b8021067a36ec7c8820b0bbe3a1c05a86cf0d1e06d40db867117fa1a3203bc65308e601dc0ea8649103501de306800d0d52194c32482a9093e159c0f284bf1d1201dc161819d0ce2024c2ef81b50d22093460241e58ca607562078aa083a719540e141cf8196191c84c8497065501762a4801900b903fe26084c30c4224f407f41c38b9a09ac032848281ff070c13b8283050209fc01180cb01fe010453d41c383860a0413f8023019611cc261849d0cc636ec75f826b0905070e31686210196125c35e40238386008a066c62d1dc1008e01184730a22130c0ea85c70ca228da011c473004612d41d08fb88047033401182cb0c9203ce33f8fb8804703341408283004618942e3864908e612fc1a683890b71033626081c30aee192406584730c5a074c15180f3039e11cc5998f2521ee386406641d38986070c239851103a643dc0eac0ed0c89074e065862d039f125c7f941c3819618b424c8ff2837b154c4db41af95ea2bdc33441ada04e02843144043871e0e540218c64832f34ac0af41959f5a25f20c6c59f0d5905b60b6831e830f015427b81e51e4e0e1c6a940b3816610220c0c12f0425047e2cb811e82ff0154381416b801a23ea0b0c00d1189057e41189c482bb003452040a1818e02820aac5c1197d03de4ac80f6828b0034480413d85ee134a096c3bb0ad5049631582568233185c1d440cd833e033208ac0db08da05646638bc70a29044e2e48bcb02250366455893d01b1044e1118a0a821f14cc815410386660d22077c00d210d039e0e8852f04e208247d18239091e1c8438d803707de1d7c3988231045e16ac2d78881013e060420b825d089a3d1a06fc209001a3eb424482170e35) (ReplayFast.packedGroup 6 0x273451180fb0a5a14cc53080c114cd03ee1378c1306b20d8c2b08a6081b71904281863f140601843218631022e049409a80db01f627d206dc7471456256c51c8a4304de244437d8c130e361e043bb8359091a034406d88af185e15744bc88e481f718fc5018117024a04d432180fb129d04d6296853314dd03ee281826f024a19043a3863f140641543b880fb09b628bc7b08a5281f7140c320874720aa1dcc3b8826f0c62400464c850101f612a4423839b08ca396c1ac848b1f85049632086170b9e0492094c641099104961be84c8822f19042a284c8821f185c30c87150cea2c5201fc03f12dd0436327827b03d503fe1dc829e80ef0344344807681f30e8c0e140f18256150408640e98c7210fa073c0e502250366884861d01b1039632a80d8818b190c0624079a0e601e2070c241050e088a067c8e5021e23b2064c19f0621031e299883280cf2f0c03285c9099213341788066818b0ce40cc408d9ada236a033c41b0185019603280c920a2172484491070a3e068440d40658b920324032808d0bea428c2d983810b92428c327862b210a16dc078806715d619a424c80ce811b0194073837880cb362c03240898bde038a032c08900ca1724268908920ea0392044c08901f203a42a140898b92039c0468089031d02365d38564811303040328605075e06241ab82cf20420e3407084d080cb018406080e70b924224064840900ca13c423a876709da2ccc062831f06060e347cb812480cb172407384670be6179c06080ff02ca280c03085d5018e0194006808c80cb030407385c921120324204846701120594575806481ff07cc2e4908901ce14dc1da846701fe0d2c64c40ff8182039c268838d092e302c810853d043a2e9c070c7bd00c203c4070831e81e305c43de40e781821724030864f18e224dc0bc8187063d032630b9020811b03bc2ae808d0e5a0512063c9b3143614cc0ae40c582ee05b2060c0c11632056c40f83870bee2c6420e819d034a3d6a060c5e5048614e4264856107c2055205ec6850d1227dc5e1868914da00344ed86350c99029e0ab80e680e7055c03940a182ae1d4a04ec15716a9025e0ab86e4811f055c132407f82ae2dc203ac15714ed016e0ab868e807b055c363402f82ae3cf2014c13902a2211a012c17d12f5007e2918f40802f18e403f4015866a190c1938bf11fa9004e009822b045a2eba009cb6b04522dba005c013002a00942f7844f09fe112c00f81cf0052002c163805103f1002e22784ff0896007c0e780290292016c112802f001616c403a801700a204a425987ef0c52178c0e481f8802f089400b80c7019203fc01e862880eb052416482a68017113c27f844b003e073c01481490016186416484bd03361c14094400b889e13fc225801f039e0894014802f042200f40a4805b00ea066c1638163035a12cc82e80c70016072203ac4ff089e112c00f81cf00ea163c6df85ea80eb13fc227844b0426007a01ecad5177608a45e9402f8b6a045c10e8021081e01548534029844a380401485b504220bfc6de40299c0237dc1138dbc803f014400f8e0d03c607f200fc05b003e00a406280bd007a3662014c05b003e380c6148149044a06847118029005e01d40cd80a10252366415482c7059237a436e813f1a5e37f42d98dc50c5208b473c8d0510ce13aa03ac149024e0a9a01ec7cd1a5d00be02d801f18520524112803d096612f40178dfd0b6643843e482a6807b05240d08e231852016c0cd80a10252366415482c7059237a436e813f1a5e37f42498fa0805305240d0805b003e30a4010801b005211e401e80a102520b2416882a3041500f600f8225098200bc6fe85b308fa0dd423340298042016c00f8c29044a00a40178dfd0b66087410d905d08fa0c041f08467085a144a017c2271b8900a600d802102920684711819b0252366415482c71bd21b7409f8d2f1bfa04147b4821a803f05241ed84bb0396007c4f6862d099d0096229844f0026005427f844b00b6009411280291c26390c0178d33188e342c03080751b9638bc3fc8a6d047100be3e6819b1b3900a6229844f0026005427f844b00b6073c012ce17014e31141ed8236802b004c02d844b089e114c11281bd0026112c11284ff002a2e441ed85ef1abe351c116822719b635647c7821e802b004c2278015004a17bc6ae4025844a085a00ac0130322004c1ed86bf0962089400984ff00b600542c285810ace04dc014805b163a02742d386a502f63bd40f88abb199e3c740128cd0802b160411280151646345c1ed8c470d7e12c40128cc0802b0f6c00a85ef1a2a00bc000842508cd00be1168d12802b0f6c35f84b10b02089462380150c5a17bc01283ec802b0894623814d07b61afc1a680150b6a045c7ab8e89007a087200ac5ef07d9004e02d844b089e1114229808f012e13fc0098d671afa361c6bb834d002a3464060802f004e00b466e8d71084e0f5c24d901a8183053459a8225158a2d3453184b9098203c4060883b05323524816810519ba006411590ed1ab503c66b88d850b6638d42d881631f36356c03d8d4921f2154c7f082db007b05bc3db402f829a361459a805b0ace16042bd85850182353c1028ef50d4a015c1dd83cd0d7e35c441d82990a81005622284531b0e113c6bb844b012e00546be8d85166a016c09b802f158a)) (q (ReplayFast.packedGroup 6 0x2a7c027844f09a60eec1f08a9b117206843ae8a97049e02a401e405980b22aba002c149152600ec006865f0c561984316862f028629e402e819b032600141ec40b5800644aa009c00300262b2c5608227158d026e2c28b7900420ed204bc62d029212ec267407f8006029404d8aca80eb18ac316862f00ba18041b1816a80db2f9c2178ace80a3014405d805980b23cbc54f4059877e0f1c54d404d95c22b541e38a748007000c026802b8c5a1322001c003009a18b42664003809a197c30586130c22000c00682f10236030c5fb82d714da06942fc85d717e5000e031812b0776013432f862d0c22000c16f81ed00b206840d2819d09d200ac036807b2002278c316807b0c5e0cdc32f860b0cc2140448189cd12fa045445b904501a220ba015c1a50cbe18440ce84e907762ce45558c55174a2e145af80a31e4600ac05a86a50d5a1f0403a8f070e1a0ad415d90e508e2043c7dc90010b46153c4c683eb07ea31fc7f24059825618b40828097009a182c3168fb90cfe068c0cf851d0e8e400406b8059150a2c4c59f8b6680b3016453e8a811e362a2202cc04d005601643528ef500fe2cf458b8259036a267c0ee80f3165e159c2a987fd165501fe01580590d4a3bd431781a717522d1c05187c1016a0ae415980f3017201fc0e68fa881e718ac4fe40d7952e30445938b51172e2ddc0518f23016a00ac35680750f821c3415a82bb0b4602e62a7898d07ea02e40aa8fe4812f182c27f80f280db18ac08b400380c604ac1dd804d0c16184c330862d00da02e406b811900f619fc33e81a320e6067c28e815101a204745498bef17c62c8c5a780a31e46164405a86a500063c1c26c811116e62fa40158443012e0c8c4c2411d8c5a1d1c317855d0c0203bc24687810f1a04742948c08823b253c1578e9a823318bc08c811d024b1a1c0b0411d8c56184c3308be317e641cc03441198c26198431780ef17c62fcc839853e81af18ac30586130cc218bc27f867f01ae03bc5f1853f061605d408bc5d70b1a05ca06bc2e30c5e157428281608173182c7dc85ef0cf901b6031812b077606840d2819d02a2034405c83db07c2035c5498b2317e62fa45f3844f00d9035e32f861109d218ac316862f0aba017430080ef028a11ac5ac85010ee22aac62a8b3916be30c461080a3016a129c2a68bab05561bea05cc1a50cbe18440ce84e90c5e02e42ae80ef028a14042948c4881732a4c5f98bef1e46149435586f10361023e3ae803c809b2dfc0264069906e1634428404d81ae02e40f98117009a1634316807b0c5627fa026c0b901ae07cc08b826b0c5618bc501804d06fe017408e80631932165c5c48ba9167a0ac4034404d84d618ac5b9800317ee01342b7856d17d22fec2f78bef00d2076425d8b23056e2f8c0d28bf3011e14942cb8a60822f182c30982d881af02e406b810f108e07ec3f78117155e049c0998b3c822f035c05c810f108e07ec3f781171512049c0998b16822f035c05c81fb0fde049c0878a030ada02e406b81fb0fde2f0c154826b093e182c309865d05ba046408b8ab314fa17bc0d28aa715563f24199819d080a2a041dd87a508c63a1a08cc1a51e91045e05c86130c16035c0878847022e07ec3f782dd02322d042f781a5166a2ce41e7813b1335046606b810f0266211a08bc1fb0fde2a1409381331625043e316810580f63ee206bc0d70bde03ee30580e31f71035e06b81051406043c2628c990b2e03ea087c62b14e5041631584c51932166c07dd129155e313473683cb1849035e316807b0cba197c315860b0c2209f42628e6d193204b406b8a9b184a0f3c60e4045808a1f3a05cc1ef03da02e42628c9901f600345498bf7079a0f3c1e38be717de39bc5f440fb9932183c30586130cc218b432e81eb1caa00841c583b5069617bc07185bb061200d431b40b983da07bc32f862b0c261984316865d0c5e00ec54980fb03d6006400e8105035e02e40878b23025e211c03d83090676094c5f1410f8cbe198440c40fb83da07bc01d8a93024e00ec5fb8a6d108e04cc591407b81b63f9406d83d11f86152c01a80bd0fca1eb403d8751225e3264049891f1045036e01f8c9e8183240c440897c812735b40498a20807f190c01f858d0cd600fc32180c1006900fe7e180db01f600fc279810f0c7e280c09a82f303d100fe01f80db0a060184320811713c60f642358bd520a9045e30c8100807f036c30c80fb09aa140c31f8a030c861904318895512b600fc235853300aa24e45cf878116b204042f640fb81f6190c4a740fb9f862cb431f8a030c2e045c2b080c106b203ec2998a04822f2cb44fe863f140614b43df80fb88d6140c13786311825036e281863f1406190c32086310c2e1d1c06d80fb1456256c1378117182614b42998a430182292208bca1f06b20d8c2b08a4281f7036c32087470c86185c07d895512ca25844a98501022e122c3c087951ca629ac1f58c7f12dd045e1ac83630ac2259a07dd0010c7e280c08b852d01f6140c13780db0c821d1c3188501131a0fac63f80fc822f3f0c800866b0a0609bc3208747022e172430b863f140618c42b18359182614cc7f241178a0603ec280826f01b619043a3863f1406190c31885c30252207c5e5835906e607ac6098e9f023215c42b48df481f7140c06d86410e8e18fc50186310c2e) (q (ReplayFast.packedGroup 6 0x1eb43f18a6d04e23eb406880310a5e316434e835908d23d2c7e1403180ee2cda011c0770afe16f405e87e50f2e1ccc38e87e305521044057900116ea00c4011807308de14bc2988685113a056474c8ad11f56137c2848255065e0fe43b2873e804701b42de80af0046015a036c5bd017a1f9438e857f16ea3eb439980af00621e0c03a8c99200226f403d889301aa1a1442e806d145901de2de85ff1f8101d6005810480e718d421b406d89860412035c46f1d3218e475040698d8a19fc33e8a0309fe1754695405d838e1734022405b8196004a02cc663062500c60188fac80af44cc4f1400180020432029c0010495014600080ea809b0004084404b800210f2024c00106a5011600082e8808700044a2403d8002080a01bc00121c100d60008e60805f0004819402b800221aa013c0011d45009600087ea80270004334400b801602dc009837b103e00d2005c013001602da009c013016e29b427b837b0b96003404c802b004e009448f8ec10f8500ae30f8bf90bba0f4c7a5402586f611945ad89370049009e0008b33093a1864313903e80271194009837b09ee02dc05e87e50e3a01840068027038a040c03b8b9c804f308c012c093016d004e260837b09ee172c21a840107060ee451e400f814e1222005c58d1441001e2f2867a800b00042e6808109f6195418e843b0491000e4a5800181f6000400183e70169000e0018001029e3d32001c62d000e132400080030076051c0028f490c5e03bc0d2910702490016001803b000202540038c990056051c006800501362e6c59582b1129d001e001800b0075000e00080030c5a2f2400383e707be0f945f78be917ce02b403184cd093e06e43ad8f391e1e1dec147841108322b3c87f822504d1002e0318000800f2fdc7a68c990002197c31586610c5a19740038be9077e0f0c5f38bef0dfa13240a38817035e127c591841100da0a7484d40079e9a32640018bc90002197c330862d0cba00145f383c917de1bf400384c9028e06bc5f9849f1646119c01b80a9009602c484d84110d9e1b5478c87651ea63c3c5c18acf084a2fac780834108960fe45f1805b0f5201ac2d281b3169e003c5d94005800218ac3169114800300bc002800b0c1e182c009858f0002300c5cb8c110ade280c53680cc8003184c01286610616001430580130002197c01e8f67096e0b74013403d8c260094330830b0026000401e8f29004d00f68838005804a0014005860f0c16004c2c7800109fe197c309862d0c2202d4232802f1f7201ec304867d007a280c32b85d509da031480081970c9500f60178001000a02d4232860b0c121474205402f834a0002012c19f0001004e3168005016a1194001862b0c1e198432e862f004a3ee403d802f20a207ac72a8a0300322ac412080870026231c47088df11d623041378363019d00be7dc800b0c16184413e40278c5601a2012cfb9178618b400081a50c16184c0d182d705e21332005c00507b602d2002c0050016326402c80050c5a18ac32e838f00162a7c0278003151e00042fd8421154606942248073152d0016002800b8002001e31684b5099100160028c990c5618b41c78050800b32640288411000618b40028bd3016a10bc2698ad502560c641168b7c800b02d43168c99078e134c095800100061084217807f17ba013462081a5004e1124608824f01390006003862d0c56002c01e86110c1602d41c7813d068a10bc2108e6f15321f3c00c80030cc2010c3098efb0f720884009800506b6134c09584c9093e025c03f841100a60c643528abb224a0002005c03d000e18b4269814d1932001400583cd0cbe198432e850d000e18b4269812b0992127c01e86110c1604f404b8c99000a002c1e691271639002e001860b0c5a18445e780a5027a13242698097093e04ac0a68b2b0f8e2bea003c03d000a012405a80030c5a19741dd83db07c217d40038bd9184230c462a80a5005a0cfc54e86a50d4e1ab47b88f071e1e1c340ed800b1e922ce4266814d160e02c40c08f012136016c1548c0d0c7a128c0d9827503d62e940ce824d03762d7c211898d1019002e0018bd903423c04606400780060f841ed83bb05be18b400384cd093e3d2408581a100162f3c5e9802d067e113c1d2875d0d5e028c02b400b80920294005844f004a309460888b9049e023a012c44f004a2ffc45c8ad71539009622780a5049e0282005c0a50092305c61a8c03153a093c7b88263001600ba003c0030cba17d41f083db077604ac0a4814d008a02940038ae90d561ab4787870d03b601745978afd1e02300c0ce802516ad017657486ad1e1e3dc435280a50092113c1508185162e3c040358b270a762c6a003c65f0cc2197461a8c25167a001c286404580062f3c5e98b1f15e2001e22784a5000d00f600181fe805718bc315862d036d0016555800514fa02d4316803d099a04ac01583bb08ca0f6c1f08a9f1536129422788b90eb239fc8368a79029a01d4549403d800a2aac05a8f4907b6127c53e862d09a600f45498c990c5618b431781511f8601741b08045153500f609583db0096000c547814d14f202a483686d51e323b440018a8f0cba17d401e85670b0a2a2488d8a84807b000c32e85f5151e0ed45a6802115460bc45bc844b1512093401740059556000c54780b50c5a0014266849f0976) (ReplayFast.packedGroup 6 0x97c0f781eb003208f4014400180c2017433590511caa02e40f5801903822ac47f2800b0002339c007825f03de021c7d48029811a025c0e88209059a0dbc6758c83008e176c2ec88a0801f414472a800119ce002c02e81eb03822ac47f28021003202e42fa84090baa021c09880290082140c335800f03a20232007c52d001e233c0398031007a1c6a007c04519de013c007807b015e0d8c091807480830174828800b005207ac2fa8e550382000467385d50cd62ac47f280b9011a140c0e882ed0f561ed43a2872517b622fc03b402980c20b7c014837e807b1d1488b858908d204048004001801641440f580191caa00041358085047d0006005905100c2193c01e803f0082000427e825b0025010603090511caa017433581eb03822ac40058019011600f41aa80430c9e00fc012846901c63f940df805101ee0102021c0b7016201c467c4041808201ec03680790b3201d2020c5d520a202e429682710dee1d7c5ed808c807b41440f5800b00c2193c18f8013007a01042f9805b08cd01060e081bf0a2e008434a85ef092e017a01ed0511caa07ac0e08ab100ba19ac0df851700c20c7c3b39001017214b400580190116008420680c31fee3f942fa85d5007a01ec03b904d013900f61388159178a0232014c5fb1856119a005d05103d607040df80610c9e00a46388517007a1864020805d0cd6414405c800b1932165c07b852d03ae0b3c1ac8eed0f561d042bc839f00ad010618f805d20a213dc72a826b047e01042fd86d11b2e3d2c37e81fe807b01743359051017200a40058c990b2e07ac0e081bf0a2e03dc327852d00c2075c01280e308d2175452d80431f5100a68288e5503d607045588fe501720174335864f007e0094234802908ca01a2014c03f20a207ac72a805d007a13ec0268dbf01c604c4651864f004a11a40e08ab11fca007405c866b0a5a01842fd805f03de07b41ac838b00520344753818b098a301c07b83eb1f52025c0468fc30f1608d405a403d807e038c0e08ab11fca06fc00e801900c2193c083806f08ca1f7448f81ef03da0c7c098829f0052014c01e804a80df193c01f802508d219ac82880b900d332642cb8a5f1f85017e2fd81ef053d0176828851a808b36c467682291b71010e1388096807319ac1af83f100720ca422c809900be07446e64039920601fc03481d120ad008e0228c991f7201843208fa90086074404680391f860d843f98fe50a3e2eb468e867b06423f2c05c85d5012e165c7768b490f560fac398803500463eaa021c07d1fca3ee402e8043200201847d48641008a326482880b92072165c3da8725013619f42ea80cd00063fdc067801500dd026e7e5805c80df01bc06a84c3017901be0308fa9052a09bc047405d9f72190406f8097008640047dc80611f52011464c805d01721b1419080350e6a1c7c3c48fa315b60dfc2618fc2806b3ee40308fa9012e09c4327820720e23fdc0468035003d01767dc80611f5209c402190010c82011464c90390f561ecc39887450ee203744de808d00723f0a021cfb900c23ea40228c99161244d428c8c911fca17542f38043064202e404b90390b2e1eac1bb873107d63eac0a98bb4808b01bc7dc80611f52035c05c852d00ba400458491350a3232447f285d50642010c04b82710ec6082404685cd0072032c7e18053008a057c48e8ff680873f940308fa9008601545c5809b1fed01767dc806f0152104406087cb0e1e017469e8096818302a433685d50fba03047f280e7012e2f6c135808c81cf34f47dc40c18c0602a602d8fc301ae02e42968fb90c8201bc0af80a90ab21eac3a280c101bf327c7f240c1818240542c440d79f7201bc1d885e71a3a13947f2913509fe057c80080c100b63f0a060cf63206a29aa037cfb900c23ea40e8808d20a2032c2e68bc304d60bd202ec3bb1f72057c2ba891f0fba3f94046825f045d016631c849f09920eec29681d104e23ee47e1803f08d603a437b87930f561d7c39a855901ba02a42ba8fe4803f05ec0af8fb91a5a029402e803f1f8640042368c9f1fca007c1f880050642016406c866a80b33ee4030864f0b9a004c0af80a904d60164120806f0402107c06f80c0803f3ee46968fc302f60174800846d00c23ea404b827102be3f940569051017214cc06b80e7011e19ac488863b01521db400f898c81af3f940bd805d200211b4696803f06720012067cb051f8503361bb83f102bd026e0548b011f8501a604d90fb137d0016002806880bb001402e40c5800a04d2061c005032901c600280708053001401440bd800a211a05dc0050c8900ce00280328173001450140b7800a24aa05ac00505c902c60029122815f00140ef40ad800a03f2054c0050f7d029e0028232814b00140e340a3800a201a050c00512b5027600289968137001451f4099800a246204bc0051309025600289f48127001450f408f800a253a040c00512a901fe00288e880f700144c74079800a232a03bc005127101d6002899080e70014463406d800a223a02fc00511c9016e05b8005800a0f42018c8bf1f46230a011c153227e4002002c095020a001407684af015d001605785bd14da15fc145807700460c5413f803100f200141ee4031815e017c011c02309e6194c05785d300b6015c5ba85bd017a1f943c1807519323d8431a857f0e3a)))) (q (q (ReplayFast.packedGroup 5 0x1fec19b821901ca34f482885f50baa009c33f861b01723f94185815302be004c06340278baa414427f80b91fca03140af87f100ad009619b8011043200ac18a85cd007e19f433f85ef0a3a41cc27e82850862217a008c025002207e2012c3371a7a41442f780e30d0202e430d819f0a3a0c440128091004202cc1dc8def004e119405640278be217bc07183370d02186c008819f062200940fd8eaf054e3f9428e90011a7a41440488021077202e40598def07e604ac07c8019004e00fc032866b1932165c00b80bf0bb62282012c3370bde1a04071861b20e6199c01f851d0c323abc0088c7f1cce12740fd814d054d004619b8d3d20a2018401285ef01c61a0430c861b007e13fc0cf851d062241cc03290010cce07cc0088c7f1cce1bf424e40118cd602e404880211cd6004401d855d00c611bc64c85971f520e7c77c828d1b9100965888d3d2162172c3ee85f5193217540128017a0a202e433580611f52023400b8056805b0cdc186819f1ef900962e58bcb03d208740b8402387ce07e2009c46f00ad001e327802503d500060008fe50026008c31980070a3a0832003cab10b8217942dc817f0c9e001c33c84e1006d001e003803f09e232ca011c01300023f942f285c1004620ac0244023802600047f285450bca3d442e08f7500c2193c07a87f3193e00fc3fd831f00460bbc0f387bb031d008e00980011fca0a9416780da802700042c38fe4801f07447d187210e361d7c398827101b9000604780970a06003c000905101720234030866b0146004c011805900ad004e33581d100261c7c3c4897920720dfc2638c988027074410482710e161cd43e28231045e41c473a8cc5013e0c8c561400f812e00040308fa900ca023c0469051017218ec138803f0a6608247e180e30baa1d8c2d583210f8a1e4c236846b2002324402b400184d6003c64c80010921003e2d281130cd6008c007905101ee1694089866b0172165c2e6864f002600a404b8273005a1ba4069836102be13dc7e1402d8b9a015c33590510172165c538846f20021d9c7e140298b2e251c050811f14e224fc27b8080801f414407b85a50226000402b8097011e19ac82880b90a6609cc62e80a504d60254139853309b6003c80084751f85003e33385970a6606ac05e8fc3001e0d641d58554801f12740a5814d03e9002e8288e551562151c0f5400180c23ea400085c11fca172c005800f012e057c104827100ba19ac0e890511caa02e4030845720e20c846da8da90b2e32640148dad025630ac03182df1906123c016838480530dfc1538daa801f1734046400b8b823f942e585cd00ba19ac8288e550172) (ReplayFast.packedGroup 4 0xa42f985fb0cee07bc24a4009800a00fc02d80050c82000c82883b7053e001e0028641007e019464c800302aa186c00385f30baa005a003c6650b9620143dc40058006055414b905100c200243128285043a002c2f985d5000a3d0c8108faf005a147480082fd1fca19ac05c80bb00c632647d4808d0b2e074406640058006055414b9051000a3d3c041801b1a7a03fa002d051002a0024313800703f6000c0aa806100160024142821d0c4a00542af8fe5054e3ebc28f8337005a147480082fd0816004426381a9000a057a008c4ff193200e40af400b800605540048285043a004a004c00302aa002410e8faf066e0322004d075002a000c0aa829720a201843278faf0a3e00bc004800b017219ac05d8063193220142cb82e701de157408f816a8017008400e801900c20a7c40283970156131c15380f080133ebc00c800302aa0a5c041805505fa0cdc0108019033e3fc2001c01500064144005801103d60a1419b872b0011004e332802c8023000c005861b002200fc0328641066e00240cf86810baa016c00b8c988023000c82880110c8608540f540118b9a0c540019051193e038c24085ef0ce5000e19b80110006059c233861b0cfa17bc011401180220c5419b8025002617bc04486810c3641ca009c02b09e2400432783150b9a)) (q (ReplayFast.packedGroup 3 0x148008ca31786025c2998271002605647fb401380d6015a003c0110cd6414405c8009000a40040018001000e3f545e1819f0026328c3ee8c99076e165c7138d95073e00cc0ac809c802700242e685f50baa000c0058fe50022001480090510026029c3e5873b0069004e002800b0159004600180110001002600180010012004606c8066801309ac33580030002002c7f280610011002e00185ff00010026321800d012e02340078fa8800f000c19c8000800b14740018cb10001000e002800314310016001815520a2005400286190c8200fc03280b91fca19ac004805b000e32642688597029e051c0a5849d0cc6) (q (ReplayFast.packedGroup 2 0x2c00180010c8600347f280110cd600142818097001e0232002c0611f5200242e685f50baa002c7f29051017214cc00290010006000400383211faa13fc0098bc3002a09c400b80e1014a056403584dd0125005e0018013003d00564be809d024201ea009c0030002001c1908fd509fe002c7f290510172) (ReplayFast.packedGroup 0 0x1f72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32480 : (runProg 6 (evenMask 217) (s32480,get4 s32480 0) p32480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h16 h32 h64 h79 h82 h84 h96 h108 h112 h116 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32480 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R (R Z5643 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1903,Z6572,Z1903,Z1903⟩,⟨(R u57 Z2941 57),Z7690,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z293,Z4962,Z293,Z293⟩,⟨(R u121 Z1276 121),Z5966,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),(R Z6777 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3261 u128 128)⟩,⟨⟨Z488,(R (R Z5344 u32 32) u96 96),Z488,Z488⟩,⟨Z1478,Z6148,Z1478,Z1478⟩,⟨Z2402,Z6996,Z2402,Z2402⟩,Z3506⟩,⟨⟨Z657,(R (R Z5516 u32 32) u96 96),Z657,Z657⟩,⟨Z1752,(R Z6380 u82 82),Z1752,Z1752⟩,⟨Z2656,(R Z7281 u116 116),Z2656,Z2656⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4749 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1074 u69 69),(R Z5734 u112 112),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1951,Z6618,Z1951,Z1951⟩,⟨(R u121 Z2960 121),(R Z7774 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4990 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1337,Z6004,Z1337,Z1337⟩,⟨Z2200,Z6858,Z2200,Z2200⟩,Z3333⟩,⟨⟨(R u79 Z531 79),(R (R Z5401 u112 112) u124 124),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1553,Z6192,Z1553,Z1553⟩,⟨(R (R Z2448 u103 103) u112 112),Z7097,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3568⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5564 u124 124),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1779,Z6428,Z1779,Z1779⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z7390 u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4832 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1124 u82 82),(R Z5801 u112 112),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R u7 Z1981 7),(R Z6666 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3056 121),Z7831,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5206 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,(R Z6046 u82 82),Z1370,Z1370⟩,⟨(R u108 Z2270 108),Z6894,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3385⟩,⟨⟨Z575,(R (R Z5433 u32 32) u96 96),Z575,Z575⟩,⟨(R u1 Z1666 1),Z6230,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z7204 u82 82),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3609⟩,⟨⟨(R u65 Z853 65),(R (R Z5602 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,Z6476,Z1822,Z1822⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7541 u82 82),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3801⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4883 u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5841 u112 112) u124 124),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2054 u56 56),Z6715,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 Z3206 126)⟩,⟨⟨Z467,(R Z5275 u124 124),Z467,Z467⟩,⟨Z1397,(R Z6094 u116 116),Z1397,Z1397⟩,⟨Z2332,Z6916,Z2332,Z2332⟩,Z3446⟩,⟨⟨(R Z623 u15 15),(R Z5486 u124 124),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1726,Z6284,Z1726,Z1726⟩,⟨(R (R Z2610 u82 82) u116 116),Z7247,(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩,Z3658⟩,⟨⟨(R Z942 u20 20),(R (R Z5621 u32 32) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 Z1855 108),Z6532,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2850 u56 56),(R Z7595 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1032,(R (R (R Z5652 u32 32) u96 96) u124 124),Z1032,Z1032⟩,⟨(R (R Z1920 u69 69) u103 103),Z6582,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7743,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4968,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1282,Z5978,Z1282,Z1282⟩,⟨Z2145,Z6811,Z2145,Z2145⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z492,(R (R Z5348 u32 32) u96 96),Z492,Z492⟩,⟨Z1495,Z6160,Z1495,Z1495⟩,⟨Z2412,(R Z7020 u116 116),Z2412,Z2412⟩,Z3527⟩,⟨⟨Z686,Z5526,Z686,Z686⟩,⟨Z1756,(R (R Z6394 u82 82) u116 116),Z1756,Z1756⟩,⟨(R Z2660 u116 116),(R Z7292 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4787,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,Z5749,Z1079,Z1079⟩,⟨Z1959,Z6630,Z1959,Z1959⟩,⟨(R u121 Z2964 121),(R Z7789 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z5015,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1341,Z6012,Z1341,Z1341⟩,⟨(R Z2210 u44 44),Z6868,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3353⟩,⟨⟨(R Z543 u67 67),Z5408,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6200,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u64 (R u16 Z2474 16) 64),Z7134,(R u64 (R u16 Z2474 16) 64),(R u64 (R u16 Z2474 16) 64)⟩,Z3581⟩,⟨⟨(R u16 Z769 16),(R Z5575 u124 124),(R u16 Z769 16),(R u16 Z769 16)⟩,⟨Z1789,(R Z6442 u116 116),Z1789,Z1789⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7501 u82 82),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4837 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u82 82),(R Z5812 u124 124),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R u7 Z1990 7),Z6678,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3060 121),Z7836,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5222 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,Z6056,Z1377,Z1377⟩,⟨(R (R (R u108 Z2289 108) u112 112) u124 124),(R Z6899 u116 116),(R (R (R u108 Z2289 108) u112 112) u124 124),(R (R (R u108 Z2289 108) u112 112) u124 124)⟩,Z3413⟩,⟨⟨(R u108 Z582 108),(R (R Z5437 u32 32) u96 96),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u65 Z1694 65),Z6244,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,(R Z7210 u82 82),Z2556,Z2556⟩,Z3620⟩,⟨⟨Z869,(R (R Z5608 u32 32) u96 96),Z869,Z869⟩,⟨Z1830,Z6494,Z1830,Z1830⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7550 u82 82) u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4937,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R Z5852 u112 112) u124 124),(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨Z2083,Z6731,Z2083,Z2083⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z473,(R (R Z5296 u112 112) u124 124),Z473,Z473⟩,⟨(R (R Z1415 u20 20) u32 32),Z6108,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2344,(R Z6930 u116 116),Z2344,Z2344⟩,Z3458⟩,⟨⟨(R u79 Z629 79),Z5499,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1735,(R Z6352 u82 82),Z1735,Z1735⟩,⟨Z2616,(R Z7255 u116 116),Z2616,Z2616⟩,Z3666⟩,⟨⟨(R u84 Z952 84),(R (R Z5628 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1867 u116 116),Z6542,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2862,Z7612,Z2862,Z2862⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4734,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1047,(R Z5685 u124 124),Z1047,Z1047⟩,⟨Z1924,(R Z6594 u116 116),Z1924,Z1924⟩,⟨(R u121 Z2952 121),(R Z7752 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4980 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5988,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6840,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3320⟩,⟨⟨(R Z514 u15 15),Z5369,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1499,Z6172,Z1499,Z1499⟩,⟨(R Z2423 u15 15),(R Z7036 u116 116),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3545⟩,⟨⟨(R Z700 u80 80),(R Z5549 u124 124),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1760,Z6408,Z1760,Z1760⟩,⟨(R Z2664 u116 116),(R Z7341 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4798,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5773 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1965,Z6642,Z1965,Z1965⟩,⟨Z3018,Z7803,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),Z5031,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,(R Z6024 u116 116),Z1349,Z1349⟩,⟨(R u108 Z2217 108),Z6885,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3372⟩,⟨⟨Z549,Z5423,Z549,Z549⟩,⟨(R Z1579 u15 15),Z6208,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u57 Z2515 57),Z7153,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3589⟩,⟨⟨(R (R u16 (R Z783 u15 15) 16) u32 32),Z5583,(R (R u16 (R Z783 u15 15) 16) u32 32),(R (R u16 (R Z783 u15 15) 16) u32 32)⟩,⟨Z1799,Z6452,Z1799,Z1799⟩,⟨Z2757,(R Z7505 u82 82),Z2757,Z2757⟩,Z3780⟩⟩,⟨⟨⟨Z141,Z4853,Z141,Z141⟩,⟨(R u7 Z1139 7),(R Z5822 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z6686,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z440,(R (R Z5237 u32 32) u96 96),Z440,Z440⟩,⟨Z1387,Z6068,Z1387,Z1387⟩,⟨(R (R (R u108 Z2293 108) u112 112) u124 124),Z6905,(R (R (R u108 Z2293 108) u112 112) u124 124),(R (R (R u108 Z2293 108) u112 112) u124 124)⟩,Z3425⟩,⟨⟨(R Z593 u80 80),(R (R Z5442 u32 32) u96 96),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u65 Z1701 65),Z6258,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2570,(R Z7225 u116 116),Z2570,Z2570⟩,Z3641⟩,⟨⟨Z882,(R (R Z5612 u32 32) u96 96),Z882,Z882⟩,⟨(R Z1839 u44 44),Z6504,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u126 Z2816 126),Z7568,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3824⟩⟩,⟨⟨⟨Z267,Z4946,Z267,Z267⟩,⟨(R u57 Z1242 57),Z5859,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2097 57),Z6752,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u64 Z3221 64)⟩,⟨⟨Z480,(R Z5320 u112 112),Z480,Z480⟩,⟨(R u84 Z1428 84),Z6126,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2380 126),(R (R Z6957 u82 82) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3472⟩,⟨⟨(R u79 Z637 79),(R Z5508 u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1740,(R Z6360 u82 82),Z1740,Z1740⟩,⟨Z2629,Z7267,Z2629,Z2629⟩,Z3675⟩,⟨⟨(R u84 Z1004 84),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1879,Z6552,Z1879,Z1879⟩,⟨(R u120 Z2920 120),Z7622,(R u120 Z2920 120),(R u120 Z2920 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1058,Z5701,Z1058,Z1058⟩,⟨Z1937,Z6604,Z1937,Z1937⟩,⟨(R u121 Z2956 121),(R Z7761 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R (R Z4984 u32 32) u96 96) u112 112),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1317,Z5996,Z1317,Z1317⟩,⟨(R u108 Z2175 108),Z6850,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3325⟩,⟨⟨(R Z519 u15 15),(R Z5388 u124 124),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u126 Z1544 126),Z6184,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2439,Z7048,Z2439,Z2439⟩,Z3550⟩,⟨⟨(R Z704 u80 80),(R Z5559 u112 112),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1764,Z6416,Z1764,Z1764⟩,⟨Z2674,Z7377,Z2674,Z2674⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4826 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1110,(R Z5794 u124 124),Z1110,Z1110⟩,⟨Z1973,Z6652,Z1973,Z1973⟩,⟨(R u57 Z3032 57),(R Z7821 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z402 1),Z5050,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1360,Z6032,Z1360,Z1360⟩,⟨(R u108 Z2223 108),Z6890,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3378⟩,⟨⟨(R u16 Z558 16),(R Z5429 u124 124),(R u16 Z558 16),(R u16 Z558 16)⟩,⟨(R u79 Z1598 79),Z6222,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 Z2538 121),Z7182,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3595⟩,⟨⟨(R u1 Z823 1),(R (R Z5594 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6464,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2766,(R Z7515 u82 82),Z2766,Z2766⟩,Z3786⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4862,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1146 7),Z5831,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z6708,Z2041,Z2041⟩,(R u126 Z3198 126)⟩,⟨⟨Z456,(R (R Z5243 u32 32) u96 96),Z456,Z456⟩,⟨Z1391,Z6080,Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),Z6910,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3433⟩,⟨⟨Z609,Z5476,Z609,Z609⟩,⟨Z1712,Z6268,Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),Z7232,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3647⟩,⟨⟨Z935,(R (R Z5617 u32 32) u96 96),Z935,Z935⟩,⟨Z1848,Z6522,Z1848,Z1848⟩,⟨Z2837,Z7590,Z2837,Z2837⟩,Z3837⟩⟩,⟨⟨⟨Z272,(R (R Z4953 u32 32) u96 96),Z272,Z272⟩,⟨(R u121 Z1268 121),Z5958,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),Z6759,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3256⟩,⟨⟨Z484,(R Z5338 u124 124),Z484,Z484⟩,⟨Z1461,Z6136,Z1461,Z1461⟩,⟨(R u126 Z2393 126),Z6974,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3500⟩,⟨⟨(R Z650 u69 69),(R (R Z5512 u32 32) u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1746,(R Z6368 u82 82),Z1746,Z1746⟩,⟨Z2637,Z7275,Z2637,Z2637⟩,Z3690⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R Z5638 u32 32) u96 96),(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨Z1894,(R Z6564 u116 116),Z1894,Z1894⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7647,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,(R (R Z3999 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,(R (R (R Z5645 u32 32) u96 96) u124 124),Z1025,Z1025⟩,⟨Z1905,Z6574,Z1905,Z1905⟩,⟨(R u57 Z2945 57),Z7712,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4964 u124 124),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1277 121),Z5968,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),(R Z6794 u82 82),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3263⟩,⟨⟨Z489,(R (R (R Z5345 u32 32) u96 96) u112 112),Z489,Z489⟩,⟨Z1479,Z6150,Z1479,Z1479⟩,⟨Z2404,Z7010,Z2404,Z2404⟩,Z3519⟩,⟨⟨(R u16 Z663 16),(R (R Z5517 u32 32) u96 96),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1753,(R Z6384 u82 82),Z1753,Z1753⟩,⟨Z2657,Z7282,Z2657,Z2657⟩,Z3708⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4771 u32 32) u96 96),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5736 u112 112) u124 124),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1952,Z6620,Z1952,Z1952⟩,⟨(R u121 Z2961 121),Z7776,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4996,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1338 u82 82),Z6006,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2204,(R Z6861 u116 116),Z2204,Z2204⟩,Z3337⟩,⟨⟨(R u79 Z532 79),(R Z5402 u112 112),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1564,Z6194,Z1564,Z1564⟩,⟨(R u64 Z2462 64),Z7129,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3569⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5565,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1782,Z6432,Z1782,Z1782⟩,⟨(R (R Z2692 u20 20) u56 56),Z7391,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4833 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1125 u82 82),(R Z5805 u124 124),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨(R u7 Z1984 7),(R Z6668 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3057 121),(R Z7832 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z422 65),Z5208,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,(R Z6048 u82 82),Z1372,Z1372⟩,⟨(R u108 Z2272 108),Z6895,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3386⟩,⟨⟨(R u108 Z576 108),(R (R Z5434 u32 32) u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u1 Z1672 1),Z6232,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z7205 u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3610⟩,⟨⟨(R u65 Z854 65),(R (R Z5604 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,Z6484,Z1824,Z1824⟩,⟨(R u126 Z2803 126),(R Z7543 u82 82),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3803⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4892 u124 124),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5842 u112 112),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2055 u56 56),Z6721,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3207 126)⟩,⟨⟨Z469,(R Z5278 u112 112),Z469,Z469⟩,⟨Z1398,(R Z6096 u116 116),Z1398,Z1398⟩,⟨Z2336,Z6922,Z2336,Z2336⟩,Z3449⟩,⟨⟨(R Z625 u15 15),Z5487,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1729,(R Z6288 u116 116),Z1729,Z1729⟩,⟨(R Z2611 u82 82),Z7249,(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3661⟩,⟨⟨Z943,(R (R (R Z5623 u32 32) u96 96) u124 124),Z943,Z943⟩,⟨Z1857,Z6534,Z1857,Z1857⟩,⟨(R u120 Z2852 120),Z7596,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4467 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1038,Z5655,Z1038,Z1038⟩,⟨(R (R Z1921 u69 69) u103 103),Z6584,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u121 Z2949 121),(R Z7746 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z298 u69 69),Z4971,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1288,Z5980,Z1288,Z1288⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6816 u116 116),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3317⟩,⟨⟨Z493,(R (R (R Z5350 u32 32) u96 96) u124 124),Z493,Z493⟩,⟨Z1496,(R Z6162 u116 116),Z1496,Z1496⟩,⟨Z2413,Z7021,Z2413,Z2413⟩,Z3530⟩,⟨⟨Z695,Z5534,Z695,Z695⟩,⟨Z1757,(R (R Z6396 u82 82) u116 116),Z1757,Z1757⟩,⟨(R Z2661 u116 116),(R Z7312 u82 82),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4788,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R Z5759 u124 124),Z1082,Z1082⟩,⟨Z1960,Z6632,Z1960,Z1960⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7798,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z5019 u124 124),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1344,Z6018,Z1344,Z1344⟩,⟨(R Z2212 u44 44),(R Z6876 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3355⟩,⟨⟨Z546,(R Z5413 u124 124),Z546,Z546⟩,⟨(R (R Z1576 u15 15) u32 32),Z6202,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2507,Z7146,Z2507,Z2507⟩,Z3583⟩,⟨⟨(R u16 Z771 16),Z5576,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1790,(R Z6444 u116 116),Z1790,Z1790⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7502 u82 82),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4842 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5816 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z6680,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z3078 64),(R Z7842 u116 116),(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5233 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,Z6058,Z1379,Z1379⟩,⟨(R (R u108 Z2290 108) u112 112),Z6900,(R (R u108 Z2290 108) u112 112),(R (R u108 Z2290 108) u112 112)⟩,Z3415⟩,⟨⟨(R u108 Z587 108),(R (R Z5438 u32 32) u96 96),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u65 Z1695 65),Z6248,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z7214 u82 82),Z2560,Z2560⟩,Z3632⟩,⟨⟨Z871,(R (R Z5609 u32 32) u96 96),Z871,Z871⟩,⟨Z1831,Z6496,Z1831,Z1831⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7551 u82 82),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4938,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5855 u124 124),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u57 Z2086 57),Z6738,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3211⟩,⟨⟨Z476,(R Z5301 u124 124),Z476,Z476⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z6116 u82 82),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2345,(R Z6947 u82 82),Z2345,Z2345⟩,Z3469⟩,⟨⟨Z631,(R Z5501 u124 124),Z631,Z631⟩,⟨Z1736,(R Z6354 u82 82),Z1736,Z1736⟩,⟨Z2619,Z7256,Z2619,Z2619⟩,Z3670⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R (R Z5630 u32 32) u96 96) u124 124),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1871,Z6546,Z1871,Z1871⟩,⟨(R (R Z2877 u87 87) u103 103),Z7613,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4735,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,(R (R Z5691 u112 112) u124 124),Z1049,Z1049⟩,⟨Z1925,(R Z6596 u116 116),Z1925,Z1925⟩,⟨(R u121 Z2953 121),Z7753,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4981 u32 32) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5990,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2166 108),Z6842,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3321⟩,⟨⟨(R Z515 u15 15),(R Z5371 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u126 Z1533 126),(R Z6178 u82 82),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2425 u15 15),(R Z7039 u82 82),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3546⟩,⟨⟨(R Z701 u80 80),Z5551,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1761,Z6410,Z1761,Z1761⟩,⟨Z2665,Z7356,Z2665,Z2665⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4800 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5777 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1966,Z6644,Z1966,Z1966⟩,⟨(R u57 Z3020 57),(R Z7810 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5034 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1353,Z6026,Z1353,Z1353⟩,⟨(R u108 Z2219 108),(R Z6887 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3373⟩,⟨⟨(R u16 Z551 16),(R Z5424 u112 112),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u79 Z1591 79),Z6212,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u57 Z2518 57),Z7157,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3591⟩,⟨⟨Z811,(R (R Z5589 u32 32) u96 96),Z811,Z811⟩,⟨(R (R Z1813 u67 67) u103 103),Z6454,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2758,(R Z7506 u82 82),Z2758,Z2758⟩,Z3782⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4854,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1141 7),(R Z5826 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z6688,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z450,(R (R Z5239 u32 32) u96 96),Z450,Z450⟩,⟨Z1388,Z6072,Z1388,Z1388⟩,⟨(R (R (R u108 Z2294 108) u112 112) u124 124),Z6906,(R (R (R u108 Z2294 108) u112 112) u124 124),(R (R (R u108 Z2294 108) u112 112) u124 124)⟩,Z3427⟩,⟨⟨Z599,(R Z5462 u124 124),Z599,Z599⟩,⟨(R u65 Z1703 65),Z6260,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z7227,Z2576,Z2576⟩,Z3642⟩,⟨⟨(R Z887 u20 20),(R (R Z5613 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1842 u44 44),Z6506,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u126 Z2818 126),Z7578,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3830⟩⟩,⟨⟨⟨Z268,(R Z4950 u124 124),Z268,Z268⟩,⟨(R u57 Z1248 57),(R Z5862 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2112 121),Z6754,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3231⟩,⟨⟨Z481,(R Z5325 u124 124),Z481,Z481⟩,⟨(R u84 Z1434 84),Z6128,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2382 126),Z6961,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3489⟩,⟨⟨(R u79 Z638 79),(R (R Z5509 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1741,(R Z6362 u82 82),Z1741,Z1741⟩,⟨Z2632,Z7271,Z2632,Z2632⟩,Z3677⟩,⟨⟨(R u84 Z1013 84),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1885,Z6558,Z1885,Z1885⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z7625 u116 116),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4744 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5703 u124 124),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6608,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z7762,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4985 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1320,Z5998,Z1320,Z1320⟩,⟨(R u108 Z2177 108),(R Z6854 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3326⟩,⟨⟨(R u79 Z525 79),(R Z5395 u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u126 Z1545 126),Z6186,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u79 Z2440 79),Z7058,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3563⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5560,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1765,Z6418,Z1765,Z1765⟩,⟨Z2680,Z7378,Z2680,Z2680⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4827 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,Z5795,Z1116,Z1116⟩,⟨Z1974,Z6654,Z1974,Z1974⟩,⟨(R u57 Z3033 57),Z7822,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z5052 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1361,Z6034,Z1361,Z1361⟩,⟨(R u108 Z2224 108),Z6891,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3380⟩,⟨⟨(R u16 Z563 16),Z5430,(R u16 Z563 16),(R u16 Z563 16)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6224,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u121 Z2541 121),Z7183,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3596⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5596 u32 32) u96 96) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,Z6466,Z1818,Z1818⟩,⟨Z2767,(R Z7516 u82 82),Z2767,Z2767⟩,Z3789⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4866 u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1148 7),Z5834,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2043,(R Z6712 u116 116),Z2043,Z2043⟩,(R u126 Z3199 126)⟩,⟨⟨Z459,(R (R (R Z5245 u32 32) u96 96) u124 124),Z459,Z459⟩,⟨Z1392,Z6082,Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),Z6911,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3441⟩,⟨⟨Z618,(R Z5479 u124 124),Z618,Z618⟩,⟨Z1718,Z6272,Z1718,Z1718⟩,⟨(R (R Z2586 u54 54) u58 58),Z7233,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3649⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5618 u32 32) u96 96) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 Z1849 108),Z6524,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2838,Z7591,Z2838,Z2838⟩,Z3839⟩⟩,⟨⟨⟨Z290,Z4955,Z290,Z290⟩,⟨(R u121 Z1270 121),Z5960,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),Z6769,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3258 u128 128)⟩,⟨⟨Z485,(R (R Z5341 u32 32) u96 96),Z485,Z485⟩,⟨(R (R Z1469 u30 30) u61 61),Z6138,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z6976,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3501⟩,⟨⟨Z652,(R (R Z5513 u32 32) u96 96),Z652,Z652⟩,⟨Z1749,(R Z6372 u82 82),Z1749,Z1749⟩,⟨Z2651,Z7277,Z2651,Z2651⟩,Z3691⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R Z5639 u32 32) u96 96),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1895,Z6566,Z1895,Z1895⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z7650 u116 116),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,(R (R Z4319 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4453 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1027,(R (R (R Z5648 u32 32) u96 96) u124 124),Z1027,Z1027⟩,⟨Z1914,Z6576,Z1914,Z1914⟩,⟨(R u57 Z2946 57),(R Z7739 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4966 u32 32) u96 96),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1279 121),(R Z5974 u82 82),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2131,(R Z6796 u82 82),Z2131,Z2131⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z490,(R (R Z5346 u32 32) u96 96),Z490,Z490⟩,⟨Z1481,Z6152,Z1481,Z1481⟩,⟨Z2407,Z7016,Z2407,Z2407⟩,Z3521⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5519 u32 32) u96 96) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1754,(R Z6390 u82 82),Z1754,Z1754⟩,⟨Z2658,(R Z7285 u116 116),Z2658,Z2658⟩,Z3710⟩⟩,⟨⟨⟨Z35,Z4773,Z35,Z35⟩,⟨Z1076,Z5738,Z1076,Z1076⟩,⟨Z1954,(R Z6622 u116 116),Z1954,Z1954⟩,⟨(R u121 Z2962 121),Z7777,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5000 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1339 u82 82),Z6008,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2207,Z6864,Z2207,Z2207⟩,Z3351⟩,⟨⟨Z535,Z5404,Z535,Z535⟩,⟨Z1566,Z6196,Z1566,Z1566⟩,⟨(R u16 Z2463 16),Z7131,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3570⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5570 u112 112) u124 124),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1787,Z6438,Z1787,Z1787⟩,⟨Z2719,(R Z7491 u82 82),Z2719,Z2719⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4834 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1126,Z5806,Z1126,Z1126⟩,⟨(R u7 Z1986 7),Z6670,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3058 121),Z7834,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5209 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z6052,Z1373,Z1373⟩,⟨(R u108 Z2277 108),Z6896,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3388⟩,⟨⟨Z580,(R (R Z5435 u32 32) u96 96),Z580,Z580⟩,⟨(R u65 Z1689 65),(R Z6240 u82 82),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),(R Z7208 u82 82),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3611⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,(R Z6488 u116 116),Z1825,Z1825⟩,⟨(R u126 Z2806 126),(R Z7546 u82 82),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3805⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R Z4924 u32 32) u96 96),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5845 u112 112) u124 124),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u120 Z2068 120),Z6723,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u126 Z3208 126)⟩,⟨⟨Z470,(R Z5283 u124 124),Z470,Z470⟩,⟨Z1404,Z6100,Z1404,Z1404⟩,⟨Z2339,Z6923,Z2339,Z2339⟩,Z3451⟩,⟨⟨(R u79 Z626 79),(R (R Z5492 u112 112) u124 124),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1730,Z6292,Z1730,Z1730⟩,⟨(R (R Z2612 u82 82) u116 116),Z7251,(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩,Z3663⟩,⟨⟨(R u84 Z945 84),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1859 108),Z6536,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2853 120),(R Z7603 u116 116),(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4491,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1044,(R Z5661 u124 124),Z1044,Z1044⟩,⟨(R Z1922 u69 69),Z6590,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2950 121),Z7748,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4975,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1290,Z5984,Z1290,Z1290⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6817,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3318⟩,⟨⟨Z503,(R (R Z5351 u32 32) u96 96),Z503,Z503⟩,⟨Z1497,(R Z6164 u116 116),Z1497,Z1497⟩,⟨Z2415,(R Z7025 u116 116),Z2415,Z2415⟩,Z3531⟩,⟨⟨Z696,Z5538,Z696,Z696⟩,⟨Z1758,(R Z6400 u82 82),Z1758,Z1758⟩,⟨(R Z2662 u116 116),Z7322,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,Z5760,Z1088,Z1088⟩,⟨Z1961,Z6634,Z1961,Z1961⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7801 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z5020,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1346,Z6020,Z1346,Z1346⟩,⟨(R Z2213 u44 44),(R Z6883 u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3357⟩,⟨⟨(R u16 Z547 16),(R (R Z5418 u32 32) u96 96),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R (R Z1577 u15 15) u32 32),Z6204,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u57 Z2509 57),Z7147,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3585⟩,⟨⟨(R (R u16 (R Z779 u15 15) 16) u32 32),Z5577,(R (R u16 (R Z779 u15 15) 16) u32 32),(R (R u16 (R Z779 u15 15) 16) u32 32)⟩,⟨Z1791,Z6448,Z1791,Z1791⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7503 u82 82),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4851,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5817 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R Z6682 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨(R u65 Z431 65),(R (R Z5235 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,Z6060,Z1381,Z1381⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),(R Z6903 u82 82),(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩,Z3422⟩,⟨⟨(R u108 Z588 108),(R (R Z5439 u32 32) u96 96),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1698 65),Z6252,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2563,Z7217,Z2563,Z2563⟩,Z3633⟩,⟨⟨Z873,(R (R (R Z5610 u32 32) u96 96) u112 112),Z873,Z873⟩,⟨Z1834,Z6500,Z1834,Z1834⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7552 u82 82),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4939 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,Z5856,Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6743,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 Z3219 64)⟩,⟨⟨Z478,(R Z5308 u124 124),Z478,Z478⟩,⟨(R u84 Z1422 84),Z6120,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2346,(R Z6952 u82 82),Z2346,Z2346⟩,Z3470⟩,⟨⟨Z632,Z5502,Z632,Z632⟩,⟨Z1738,(R Z6356 u82 82),Z1738,Z1738⟩,⟨Z2620,(R Z7263 u116 116),Z2620,Z2620⟩,Z3671⟩,⟨⟨(R u84 Z1001 84),(R (R Z5631 u32 32) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1873,Z6548,Z1873,Z1873⟩,⟨(R u120 Z2908 120),Z7618,(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1054,(R Z5696 u124 124),Z1054,Z1054⟩,⟨Z1928,Z6600,Z1928,Z1928⟩,⟨(R u121 Z2954 121),Z7754,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4982 u32 32) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5992,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2171,Z6848,Z2171,Z2171⟩,Z3322⟩,⟨⟨(R Z516 u15 15),Z5376,(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R u126 Z1535 126),(R Z6180 u82 82),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2426 u15 15),Z7042,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3547⟩,⟨⟨(R Z702 u80 80),(R Z5552 u112 112),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1762,Z6412,Z1762,Z1762⟩,⟨Z2668,(R Z7368 u116 116),Z2668,Z2668⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4813 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1104,Z5790,Z1104,Z1104⟩,⟨Z1971,(R Z6646 u116 116),Z1971,Z1971⟩,⟨(R u57 Z3021 57),Z7818,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),Z5035,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,Z6028,Z1355,Z1355⟩,⟨(R u108 Z2220 108),Z6888,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3375⟩,⟨⟨(R u16 Z552 16),Z5426,(R u16 Z552 16),(R u16 Z552 16)⟩,⟨Z1592,Z6214,Z1592,Z1592⟩,⟨(R u57 Z2522 57),Z7158,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3593⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6456,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2761,(R (R Z7510 u82 82) u116 116),Z2761,Z2761⟩,Z3783⟩⟩,⟨⟨⟨Z163,Z4855,Z163,Z163⟩,⟨(R u7 Z1143 7),Z5827,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,(R Z6702 u116 116),Z2030,Z2030⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z452,(R (R (R Z5240 u32 32) u96 96) u112 112),Z452,Z452⟩,⟨Z1389,Z6074,Z1389,Z1389⟩,⟨Z2295,Z6907,Z2295,Z2295⟩,Z3428⟩,⟨⟨Z605,(R Z5471 u124 124),Z605,Z605⟩,⟨(R u65 Z1704 65),Z6264,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7228,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3644⟩,⟨⟨(R Z888 u20 20),(R (R (R Z5615 u32 32) u96 96) u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1845,Z6508,Z1845,Z1845⟩,⟨Z2825,Z7588,Z2825,Z2825⟩,Z3833⟩⟩,⟨⟨⟨Z269,Z4951,Z269,Z269⟩,⟨(R u57 Z1250 57),Z5954,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2115 121),Z6756,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3254⟩,⟨⟨Z482,(R (R Z5327 u32 32) u96 96),Z482,Z482⟩,⟨(R (R Z1443 u96 96) u124 124),Z6130,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u126 Z2384 126),Z6965,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3495⟩,⟨⟨(R u79 Z641 79),(R (R Z5510 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1743,(R Z6364 u82 82),Z1743,Z1743⟩,⟨Z2634,Z7272,Z2634,Z2634⟩,Z3679⟩,⟨⟨(R u84 (R Z1017 u82 82) 84),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u124 124),(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1888,Z6560,Z1888,Z1888⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7630 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4745,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5715 u124 124),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6610,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),(R Z7768 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4987 u32 32) u96 96),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1326,Z6000,Z1326,Z1326⟩,⟨Z2187,Z6856,Z2187,Z2187⟩,Z3327⟩,⟨⟨(R u79 Z526 79),(R Z5397 u112 112),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u126 Z1546 126),Z6188,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u79 Z2443 79),Z7059,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3564⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5561,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1771,Z6420,Z1771,Z1771⟩,⟨(R (R Z2689 u20 20) u56 56),Z7382,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4829 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1118,(R Z5796 u112 112),Z1118,Z1118⟩,⟨Z1975,Z6656,Z1975,Z1975⟩,⟨(R u57 Z3034 57),(R Z7825 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5195 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1364,Z6036,Z1364,Z1364⟩,⟨(R u108 Z2225 108),Z6892,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3382⟩,⟨⟨(R Z570 u44 44),(R (R Z5431 u32 32) u96 96),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z1659,(R Z6226 u116 116),Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R Z7186 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3606⟩,⟨⟨(R u65 Z849 65),(R (R Z5598 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,Z6468,Z1819,Z1819⟩,⟨Z2769,(R Z7524 u82 82),Z2769,Z2769⟩,Z3799⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4867,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1149 7),(R Z5837 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,Z6713,Z2052,Z2052⟩,(R u126 Z3204 126)⟩,⟨⟨Z461,(R (R Z5246 u32 32) u96 96),Z461,Z461⟩,⟨Z1393,Z6090,Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),Z6912,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3443⟩,⟨⟨(R Z620 u15 15),(R Z5481 u112 112),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1723,Z6276,Z1723,Z1723⟩,⟨(R Z2607 u116 116),Z7241,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3651⟩,⟨⟨(R Z940 u20 20),(R (R Z5619 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1851,(R Z6526 u116 116),Z1851,Z1851⟩,⟨Z2839,Z7592,Z2839,Z2839⟩,Z3840⟩⟩,⟨⟨⟨Z291,Z4958,Z291,Z291⟩,⟨(R u121 Z1271 121),Z5962,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z6771,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3259 u128 128)⟩,⟨⟨Z486,(R (R Z5342 u32 32) u96 96),Z486,Z486⟩,⟨(R (R Z1470 u30 30) u61 61),Z6142,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2396 u112 112),(R Z6980 u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3503⟩,⟨⟨(R u16 Z653 16),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1750,(R Z6374 u82 82),Z1750,Z1750⟩,⟨Z2652,Z7278,Z2652,Z2652⟩,Z3692⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5641 u32 32) u96 96) u124 124),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1897,Z6568,Z1897,Z1897⟩,⟨(R u57 Z2939 57),Z7667,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4369 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1030,(R (R Z5649 u32 32) u96 96),Z1030,Z1030⟩,⟨(R (R Z1919 u69 69) u103 103),Z6580,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2947 57),Z7742,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4967,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1280 121),(R Z5976 u82 82),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z6808,Z2136,Z2136⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z491,(R (R Z5347 u32 32) u96 96),Z491,Z491⟩,⟨Z1487,Z6158,Z1487,Z1487⟩,⟨Z2409,Z7017,Z2409,Z2409⟩,Z3524⟩,⟨⟨Z683,(R (R Z5520 u32 32) u96 96),Z683,Z683⟩,⟨Z1755,(R Z6392 u82 82),Z1755,Z1755⟩,⟨Z2659,Z7286,Z2659,Z2659⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4786 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z5741 u124 124),Z1077,Z1077⟩,⟨Z1957,Z6628,Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z7780 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5010 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1340 u82 82),Z6010,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2209,(R Z6867 u116 116),Z2209,Z2209⟩,Z3352⟩,⟨⟨(R u79 Z538 79),(R Z5406 u124 124),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1568,Z6198,Z1568,Z1568⟩,⟨(R u64 (R u16 Z2464 16) 64),Z7132,(R u64 (R u16 Z2464 16) 64),(R u64 (R u16 Z2464 16) 64)⟩,Z3574⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z5571 u112 112),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1788,Z6440,Z1788,Z1788⟩,⟨Z2735,(R Z7496 u82 82),Z2735,Z2735⟩,Z3757⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R (R Z4836 u32 32) u96 96) u124 124),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1127 u82 82),(R Z5809 u124 124),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u7 Z1987 7),Z6672,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),(R Z7835 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5220 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z6054,Z1375,Z1375⟩,⟨(R u108 Z2283 108),Z6898,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3390⟩,⟨⟨(R u108 Z581 108),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u65 Z1692 65),Z6242,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),(R Z7209 u82 82),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3613⟩,⟨⟨(R Z859 u82 82),(R (R Z5607 u32 32) u96 96),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1828,Z6492,Z1828,Z1828⟩,⟨(R u126 Z2807 126),(R Z7547 u82 82),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4925,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R Z5848 u112 112) u124 124),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6725,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,(R u126 Z3209 126)⟩,⟨⟨Z472,Z5284,Z472,Z472⟩,⟨Z1410,Z6104,Z1410,Z1410⟩,⟨Z2342,Z6924,Z2342,Z2342⟩,Z3456⟩,⟨⟨(R u79 Z628 79),(R Z5497 u124 124),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1734,(R Z6350 u82 82),Z1734,Z1734⟩,⟨Z2613,Z7252,Z2613,Z2613⟩,Z3665⟩,⟨⟨(R u84 Z947 84),(R (R Z5626 u32 32) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u108 Z1862 108),Z6538,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2856 120),Z7607,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4595 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,(R Z5670 u124 124),Z1046,Z1046⟩,⟨(R (R Z1923 u69 69) u103 103),Z6592,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2951 121),Z7749,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4977 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1302,Z5986,Z1302,Z1302⟩,⟨(R (R Z2161 u46 46) u58 58),Z6819,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3319⟩,⟨⟨Z509,(R Z5356 u112 112),Z509,Z509⟩,⟨Z1498,Z6168,Z1498,Z1498⟩,⟨Z2418,(R Z7029 u116 116),Z2418,Z2418⟩,Z3534⟩,⟨⟨(R Z699 u80 80),(R Z5540 u124 124),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1759,Z6404,Z1759,Z1759⟩,⟨(R Z2663 u116 116),Z7335,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4797 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5766 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1963,Z6636,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7802,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z387,(R Z5027 u124 124),Z387,Z387⟩,⟨Z1347,(R Z6022 u116 116),Z1347,Z1347⟩,⟨(R Z2214 u44 44),Z6884,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3359⟩,⟨⟨Z548,Z5420,Z548,Z548⟩,⟨(R (R Z1578 u15 15) u32 32),Z6206,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u57 Z2512 57),Z7152,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3586⟩,⟨⟨(R u16 (R Z780 u15 15) 16),Z5580,(R u16 (R Z780 u15 15) 16),(R u16 (R Z780 u15 15) 16)⟩,⟨Z1793,Z6450,Z1793,Z1793⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7504 u82 82),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4852 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5821 u112 112) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),(R Z6684 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨Z436,(R (R Z5236 u32 32) u96 96),Z436,Z436⟩,⟨Z1384,Z6062,Z1384,Z1384⟩,⟨(R (R u108 Z2292 108) u124 124),Z6904,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,Z3424⟩,⟨⟨(R u108 Z592 108),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u65 Z1700 65),Z6254,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2564,Z7222,Z2564,Z2564⟩,Z3635⟩,⟨⟨Z881,(R (R Z5611 u32 32) u96 96),Z881,Z881⟩,⟨Z1837,Z6502,Z1837,Z1837⟩,⟨(R u126 Z2815 126),(R (R Z7559 u82 82) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3823⟩⟩,⟨⟨⟨Z247,Z4940,Z247,Z247⟩,⟨(R u57 Z1239 57),(R Z5858 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),(R Z6750 u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 Z3220 64)⟩,⟨⟨Z479,(R (R Z5314 u32 32) u96 96),Z479,Z479⟩,⟨Z1423,Z6124,Z1423,Z1423⟩,⟨Z2347,(R Z6953 u82 82),Z2347,Z2347⟩,Z3471⟩,⟨⟨Z635,(R Z5504 u124 124),Z635,Z635⟩,⟨Z1739,(R Z6358 u82 82),Z1739,Z1739⟩,⟨Z2623,Z7266,Z2623,Z2623⟩,Z3674⟩,⟨⟨(R u84 Z1002 84),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1874,Z6550,Z1874,Z1874⟩,⟨(R u120 Z2914 120),(R Z7621 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4738 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1056,Z5697,Z1056,Z1056⟩,⟨Z1931,Z6602,Z1931,Z1931⟩,⟨(R u121 Z2955 121),Z7758,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4983 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5994,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2173 108),Z6849,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3323⟩,⟨⟨(R Z518 u15 15),(R Z5380 u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u126 Z1536 126),Z6182,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2427 u15 15),Z7043,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3548⟩,⟨⟨Z703,(R Z5557 u124 124),Z703,Z703⟩,⟨Z1763,Z6414,Z1763,Z1763⟩,⟨Z2669,Z7372,Z2669,Z2669⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4815,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,Z5792,Z1105,Z1105⟩,⟨Z1972,(R Z6648 u116 116),Z1972,Z1972⟩,⟨(R u57 Z3022 57),Z7820,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z5040 u112 112) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1358,Z6030,Z1358,Z1358⟩,⟨(R u108 Z2222 108),Z6889,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3376⟩,⟨⟨(R u16 Z557 16),Z5427,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u79 Z1595 79),Z6216,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 Z2535 121),Z7166,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3594⟩,⟨⟨(R u1 Z817 1),(R (R Z5592 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6460,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2764,(R Z7513 u82 82),Z2764,Z2764⟩,Z3784⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4857 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1145 7),Z5828,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,(R Z6704 u116 116),Z2035,Z2035⟩,(R u126 Z3197 126)⟩,⟨⟨Z453,(R (R Z5242 u32 32) u96 96),Z453,Z453⟩,⟨Z1390,Z6076,Z1390,Z1390⟩,⟨Z2310,Z6909,Z2310,Z2310⟩,Z3430⟩,⟨⟨Z606,(R Z5474 u112 112),Z606,Z606⟩,⟨Z1706,Z6266,Z1706,Z1706⟩,⟨(R (R Z2582 u54 54) u58 58),Z7231,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3645⟩,⟨⟨Z917,(R (R Z5616 u32 32) u96 96),Z917,Z917⟩,⟨(R u108 Z1846 108),Z6512,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2836,Z7589,Z2836,Z2836⟩,Z3835⟩⟩,⟨⟨⟨Z270,Z4952,Z270,Z270⟩,⟨(R u121 Z1265 121),Z5956,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),Z6758,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3255⟩,⟨⟨Z483,(R Z5333 u112 112),Z483,Z483⟩,⟨Z1447,Z6132,Z1447,Z1447⟩,⟨(R u126 Z2391 126),(R Z6969 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3498⟩,⟨⟨Z644,(R (R Z5511 u32 32) u96 96),Z644,Z644⟩,⟨Z1744,(R Z6366 u82 82),Z1744,Z1744⟩,⟨Z2635,Z7273,Z2635,Z2635⟩,Z3689⟩,⟨⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R (R Z5637 u32 32) u96 96) u112 112),(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1893,(R Z6562 u116 116),Z1893,Z1893⟩,⟨(R (R u120 Z2928 120) u128 128),Z7645,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R (R Z3997 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4747,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5723 u124 124),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6612,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z7769,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4989 u32 32) u96 96) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1336 u82 82),Z6002,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2189,Z6857,Z2189,Z2189⟩,Z3328⟩,⟨⟨Z529,(R Z5399 u112 112),Z529,Z529⟩,⟨(R Z1547 u96 96),Z6190,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u79 Z2446 79),(R Z7066 u116 116),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3566⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5562,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1773,Z6424,Z1773,Z1773⟩,⟨(R Z2690 u20 20),(R Z7386 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4831 u32 32) u96 96) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1123 u82 82),(R (R Z5800 u112 112) u124 124),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨Z1976,Z6664,Z1976,Z1976⟩,⟨(R u121 Z3055 121),Z7826,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z418 65),Z5204,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,Z6040,Z1369,Z1369⟩,⟨Z2241,Z6893,Z2241,Z2241⟩,Z3384⟩,⟨⟨Z574,(R (R Z5432 u32 32) u96 96),Z574,Z574⟩,⟨(R u1 Z1663 1),(R Z6228 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),(R Z7203 u82 82),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3608⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,Z6472,Z1821,Z1821⟩,⟨Z2770,(R Z7540 u82 82),Z2770,Z2770⟩,Z3800⟩⟩,⟨⟨⟨Z182,Z4882,Z182,Z182⟩,⟨Z1182,(R Z5839 u112 112),Z1182,Z1182⟩,⟨(R Z2053 u56 56),Z6714,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3205 126)⟩,⟨⟨Z462,(R Z5266 u124 124),Z462,Z462⟩,⟨Z1394,Z6092,Z1394,Z1394⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6915 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3445⟩,⟨⟨(R Z621 u15 15),Z5483,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1724,Z6282,Z1724,Z1724⟩,⟨(R (R Z2608 u82 82) u116 116),Z7242,(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩,Z3656⟩,⟨⟨(R Z941 u20 20),(R (R Z5620 u32 32) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z1853 108),(R Z6528 u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2840,Z7594,Z2840,Z2840⟩,Z3841⟩⟩,⟨⟨⟨Z292,Z4961,Z292,Z292⟩,⟨(R u121 Z1274 121),Z5964,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z6773,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3260 u128 128)⟩,⟨⟨Z487,(R (R Z5343 u32 32) u96 96),Z487,Z487⟩,⟨(R (R Z1472 u30 30) u61 61),Z6144,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z6994,Z2401,Z2401⟩,Z3505⟩,⟨⟨(R u16 Z654 16),(R (R Z5515 u32 32) u96 96),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1751,(R Z6376 u82 82),Z1751,Z1751⟩,⟨Z2655,Z7280,Z2655,Z2655⟩,Z3696⟩,⟨⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R Z5642 u32 32) u96 96),(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨Z1902,Z6570,Z1902,Z1902⟩,⟨(R u57 Z2940 57),Z7668,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4371 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32480 ok32480)
