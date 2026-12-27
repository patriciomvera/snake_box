import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s27934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 15772000427) (lf 8855274919476792344620) (lf 15772000427) (lf 15772000427)) (node (lf 121509793849541) (lf 1103503964429336596) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177957) (lf 8191048005539336503318) (lf 16175177957) (lf 16175177957))) (node (node (lf 42334217805837) (lf 12080627764) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387137825643986964) (lf 918834385984782390) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307415701) (lf 138000118644778) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 828753597881057318) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044238822162438) (lf 15704506474) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1432213954964701214) (lf 1080973870188331080) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 120410684874907) (lf 693629116385280008) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 999907975236288582) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 100064014286888) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 126452293746784) (lf 56630687883331) (lf 56630687883331)) (node (lf 1099004218327990436) (lf 6272559594774731063308) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3350935))) (node (node (node (lf 1335443) (lf 327691) (lf 1335443) (lf 1335443)) (node (lf 130303739125901) (lf 1026915279752134700) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 1130496975293464602) (lf 7449747535) (lf 7449747535)) (node (lf 13503521126143666995278) (lf 7969714100451206758426) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1140957193) (lf 112163608428616) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 8486529194683838267446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 1130514569895690302) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056411) (lf 8781650069469870669862) (lf 2056411) (lf 2056411))) (node (node (lf 85232590957989897410068490) (lf 810733701276532764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466222612656) (lf 8855473095452583051340) (lf 104466222612656) (lf 104466222612656)) (node (lf 69825498701911) (lf 7969741112153366380552) (lf 69825498701911) (lf 69825498701911)) (lf 3293467)) (node (node (lf 55528894308389) (lf 112158642372648) (lf 55528894308389) (lf 55528894308389)) (node (lf 40136939708425) (lf 1117019159881777254) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805189808295) (lf 6125057699778824273932) (lf 135805189808295) (lf 135805189808295)) (lf 3342667))) (node (node (node (lf 10000343173) (lf 100066027552796) (lf 10000343173) (lf 10000343173)) (node (lf 1958059) (lf 8412535051706494795828) (lf 1958059) (lf 1958059)) (node (lf 101553310987325458780586000) (lf 1130512368859136032) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507124990128) (lf 6494001601647080685604) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10134659219) (lf 14227865684) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423445291048) (lf 102263037886522) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 48934106603593) (lf 1130522267282505802) (lf 48934106603593) (lf 48934106603593)) (node (lf 1040505) (lf 855785091249979448) (lf 1040505) (lf 1040505))) (node (node (lf 1279038238836817932) (lf 1116978477548699676) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 1117009263874277460) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 8191183105831576469512) (lf 53332689952801) (lf 53332689952801)) (lf 3162411)) (node (node (lf 10846928731713944436742) (lf 131948912312360) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57730333745161) (lf 1130512367248523272) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273269289) (lf 8191327223218675843084) (lf 57731273269289) (lf 57731273269289)) (lf 3539285))) (node (node (node (lf 9740205138888510980100) (lf 15704342568) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3557187619) (lf 1116991671688233012) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 1130507971215212582) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 90166933454884) (lf 2056419) (lf 2056419))) (node (node (lf 117108525670547) (lf 136354072559706) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224218816401005428890) (lf 963880279876485192) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 119311374647496) (lf 7231754255613330292744) (lf 119311374647496) (lf 119311374647496)) (node (lf 3383707) (lf 891817185193279550) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 94564442800168) (lf 2214846491) (lf 2214846491)) (node (lf 117111747322053) (lf 1080983764853325914) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 8781541966586139164680) (lf 15504007331) (lf 15504007331)) (lf 3424565)) (node (node (lf 57727112241161) (lf 6715425585324827770924) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 1130507969470382092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098570) (lf 6494001592850987663380) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3375461)))) (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 15771984035) (lf 8855355984270085161004) (lf 15771984035) (lf 15771984035)) (node (lf 130305886871693) (lf 1130494776001740822) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676909) (lf 8191102048734865047574) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 117659958689846) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517816152213) (lf 954863183003811894) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 1130512369932877872) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781975) (lf 855775195645329446) (lf 16577781975) (lf 16577781975))) (node (node (lf 14362534034) (lf 774704900767809564) (lf 14362534034) (lf 14362534034)) (node (lf 1564859) (lf 963882476886474828) (lf 1564859) (lf 1564859)) (node (lf 9224362949183415074970) (lf 6125057697579801018376) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277077) (lf 999910174259544138) (lf 3277077) (lf 3277077))) (node (node (lf 11208532131) (lf 1053944574500093992) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1117024657037197408) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 7231790286609372577804) (lf 61029942616135) (lf 61029942616135)) (lf 3227973))) (node (node (node (lf 1089541) (lf 94560953106443) (lf 1089541) (lf 1089541)) (node (lf 6936768500368374268044) (lf 94566456492076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 1130511268944838682) (lf 6375989319) (lf 6375989319)) (node (lf 16175194347) (lf 8191210137324945391642) (lf 16175194347) (lf 16175194347))) (node (node (lf 2214731785) (lf 126457259802696) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841239) (lf 8855473083357955145782) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068487) (lf 138001460822078) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056381) (lf 8191183124523274141738) (lf 2056381) (lf 2056381))) (node (node (lf 120409073868947) (lf 7527109337371195686940) (lf 120409073868947) (lf 120409073868947)) (node (lf 103366442483872) (lf 1080976069211586636) (lf 103366442483872) (lf 103366442483872)) (node (lf 105784551419033653416149022) (lf 6494019600652427411464) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178785)) (node (node (lf 125906229436579) (lf 116556688949288) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745223) (lf 1130480481410842632) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108012517094375590) (lf 747674510937079820) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490125))) (node (node (node (lf 11074117765) (lf 125354795368476) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 9150503893848021368884) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 1130534359092019232) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811059) (lf 7305676355290286866468) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 136353669906516) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 8855491099955487916090) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882121) (lf 138003608223824) (lf 66526426882121) (lf 66526426882121)) (node (lf 991329) (lf 8191237175415384080440) (lf 991329) (lf 991329))) (node (node (lf 121506840682651) (lf 1026906485403975708) (lf 121506840682651) (lf 121506840682651)) (node (lf 46734412161093) (lf 1053958869493825620) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510223393) (lf 7969849198544423469064) (lf 6510223393) (lf 6510223393)) (lf 3309867)) (node (node (lf 10847144912192639614982) (lf 1080989262411497512) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502109321) (lf 1130525561388253192) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500738633) (lf 6051252713483388846100) (lf 66527500738633) (lf 66527500738633)) (lf 3227993))) (node (node (node (lf 13422895236) (lf 98967589650476) (lf 13422895236) (lf 13422895236)) (node (lf 12148170915) (lf 8634112153373526245428) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 137999850012710) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 6789167522324991524902) (lf 1859763) (lf 1859763))) (node (node (lf 117110136348821) (lf 15704342624) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685107373) (lf 1080973869248675912) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 6051198663690790535176) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 7969885260326791331908) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 1080958476085461032) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 8855473103149164445786) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 999873890375827464) (lf 1876069) (lf 1876069)) (lf 3359031)) (node (node (lf 57728185999397) (lf 8855247897879028072492) (lf 57728185999397) (lf 57728185999397)) (node (lf 128656552321218) (lf 1130534357749841932) (lf 128656552321218) (lf 128656552321218)) (node (lf 130307900334283) (lf 747678907372978196) (lf 130307900334283) (lf 130307900334283)) (lf 3539301)))) (node (node (node (node (lf 548875) (lf 3252619) (lf 548875) (lf 548875)) (node (lf 26941055131685) (lf 8412670155297269645356) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 1130512368188047382) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856929895) (lf 828744801788035094) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112160656171140) (lf 128655075131446) (lf 112160656171140) (lf 112160656171140)) (node (lf 9002857884217955877012) (lf 981884780768084022) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775721031) (lf 138000521297968) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121032793) (lf 8191237165519779430438) (lf 8121032793) (lf 8121032793))) (node (node (lf 1269787) (lf 1116978477548240924) (lf 1269787) (lf 1269787)) (node (lf 12819341473) (lf 1035940071327137868) (lf 12819341473) (lf 12819341473)) (node (lf 14832853149) (lf 738665112659066888) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 999917871512141912) (lf 3227927) (lf 3227927))) (node (node (lf 12013854883) (lf 954873077803057192) (lf 12013854883) (lf 12013854883)) (node (lf 126457260597442) (lf 9150621013826612281444) (lf 126457260597442) (lf 126457260597442)) (node (lf 61029808136231) (lf 7969660049559096819724) (lf 61029808136231) (lf 61029808136231)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 837764092583575559) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 8855473077860397006892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 1130525562596212762) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 8191327230915257237530) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436088337) (lf 117661435084876) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 1116992771602710582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 138001863278660) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1941693) (lf 855780693203468336) (lf 1941693) (lf 1941693))) (node (node (lf 981886983818403986) (lf 918820094346887196) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5033746499) (lf 963886876946251860) (lf 5033746499) (lf 5033746499)) (node (lf 14967062742) (lf 7010555456314998652936) (lf 14967062742) (lf 14967062742)) (lf 3326241)) (node (node (lf 810742502000967812) (lf 1035947767908483112) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874309) (lf 1130491476527284232) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 8191147079233580695564) (lf 66527500755045) (lf 66527500755045)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 10470015004) (lf 13221798021) (lf 13221798021)) (node (lf 1369155862660448272) (lf 954862085505450036) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 5704933395) (lf 1130511269615927332) (lf 5704933395) (lf 5704933395)) (node (lf 2056437) (lf 792723701350400036) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 125358687682646) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 8486421118188385828936) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769417) (lf 138003608305758) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 8781541992974418231352) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 8855491083462813499420) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 1026938369496318038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 882780299124572168) (lf 7181492323) (lf 7181492323)) (lf 3178801)) (node (node (lf 31338833174565) (lf 1080990361923141672) (lf 31338833174565) (lf 31338833174565)) (node (lf 118760746287240) (lf 1130484879725854732) (lf 118760746287240) (lf 118760746287240)) (node (lf 66528037642281) (lf 6493992585651732906004) (lf 66528037642281) (lf 66528037642281)) (lf 3440987))) (node (node (node (lf 13422895236) (lf 126455380754476) (lf 13422895236) (lf 13422895236)) (node (lf 12282388627) (lf 1116991672091082804) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522515988) (lf 1130500274902138922) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007269) (lf 792724800862027814) (lf 2007269) (lf 2007269))) (node (node (lf 954862087519248530) (lf 126459138850916) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548445) (lf 8855464086054305038408) (lf 1548445) (lf 1548445)) (node (lf 1558297154224209946) (lf 666607518621007880) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195149) (lf 909834883848290372) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 1026919677798285352) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167502018) (lf 1080983765792981082) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134550210374361710628) (lf 999873891047030792) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3359035)) (node (node (lf 57727649128457) (lf 8412535047308448284716) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 1130493676355878932) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234498218) (lf 7010555462912068419604) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3342697)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351104630041640972) (lf 8412679162496524402732) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062970472097415308) (lf 1130534358420930582) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826438324327) (lf 82470352060438) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253969) (lf 12483035194) (lf 253969) (lf 253969)) (node (lf 34638441930775) (lf 1035927976699232310) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151174) (lf 138001058168888) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521802424) (lf 8191264187117543702566) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85231410240267290920763402) (lf 774704904257503260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685090993) (lf 112158642536524) (lf 12685090993) (lf 12685090993)) (node (lf 1826911) (lf 7010510420318724866056) (lf 1826911) (lf 1826911)) (lf 3162395)) (node (node (lf 1351717) (lf 1117002666804314152) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9150666049822886068324) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 693631313797922828) (lf 127008828350631) (lf 127008828350631)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 126450683084811) (lf 2483200005) (lf 2483200005)) (node (lf 1564849) (lf 1053936879261270060) (lf 1564849) (lf 1564849)) (node (lf 62127843418185) (lf 1130494776672829472) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 891800694129475616) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812111379) (lf 131955086458956) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 8486484160886587736122) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 138001997496390) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523735103) (lf 999895881279586352) (lf 8523735103) (lf 8523735103))) (node (node (lf 18143888236557) (lf 8634058096983858167836) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 1026937269984690260) (lf 15235326147) (lf 15235326147)) (node (lf 14967062742) (lf 7231952413996934955016) (lf 14967062742) (lf 14967062742)) (lf 3227943)) (node (node (lf 8412526040113556504708) (lf 119855223881768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 1130500272620437512) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243913) (lf 828739302619283468) (lf 62129454243913) (lf 62129454243913)) (lf 3375445))) (node (node (node (lf 319495) (lf 13422362664) (lf 319495) (lf 319495)) (node (lf 16174686381) (lf 981883683269722164) (lf 16174686381) (lf 16174686381)) (node (lf 14698586323) (lf 1130496976098770982) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 7453367401470543560740) (lf 2056439) (lf 2056439))) (node (node (lf 10182836931262867980292) (lf 136353804124246) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 102816351084699) (lf 954873080621727816) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311441764553) (lf 6051162634893771505672) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260675) (lf 101162049732664) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939732) (lf 810742494416699432) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907571876035) (lf 1026938371241181270) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 891787498379329544) (lf 15369789635) (lf 15369789635)) (lf 3309873)) (node (node (lf 26940786663433) (lf 1117021358502264872) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979607107) (lf 1130493675819008012) (lf 58829979607107) (lf 58829979607107)) (node (lf 108807456308923179341512744) (lf 7305649324896429572116) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277151))) (node (node (node (lf 614411) (lf 125356405981236) (lf 614411) (lf 614411)) (node (lf 1482805) (lf 8633913996089433210934) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 1130514568553513002) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147447) (lf 7453313359374526644262) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 9150620998433449492552) (lf 1564735) (lf 1564735)) (node (lf 121510733439179) (lf 675614717875765256) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211535) (lf 8191327254005001420868) (lf 3211535) (lf 3211535))) (node (node (lf 10625756950164884652048) (lf 837769590141796392) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670172896167501956) (lf 1117018059967332448) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 125909316706469) (lf 5682263784414951669772) (lf 125909316706469) (lf 125909316706469)) (lf 3211583)) (node (node (lf 10994520700901422022666) (lf 7379535393577343860780) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535388872717) (lf 1103486372243030036) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177963) (lf 909808493958610964) (lf 16175177963) (lf 16175177963)) (lf 3506539))))) (node (node (node (node (node (lf 90117) (lf 3309935) (lf 90117) (lf 90117)) (node (lf 129204227498147) (lf 8486403088396713525292) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886871749) (lf 1130534358286712852) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177933) (lf 6125039690877872898070) (lf 16175177933) (lf 16175177933))) (node (node (lf 80999653353768227677749252) (lf 109963377180726) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387139475112755220) (lf 8855355989767643299894) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 121510330671253) (lf 1130534359763107882) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 8781478932684030279718) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256777044239291965446) (lf 136355548954736) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1432213954964668446) (lf 1117002667207360584) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 9224371956933029675210) (lf 7305631303900850290696) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 108858631127110) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 900822184887795752) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 1080992560946430048) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 6493920523659648335884) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567))) (node (node (node (lf 1597587) (lf 786443) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 1035922479141093420) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 1130500273828397082) (lf 5302214727) (lf 5302214727)) (node (lf 13503584177088541573198) (lf 6789149501329412243482) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 2214731789) (lf 116561655005256) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 8855464076158700388406) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 138001460625470) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 1071947978162110502) (lf 2056379) (lf 2056379))) (node (node (lf 102814874558611) (lf 8412526031313100505116) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466222612640) (lf 9150621000632472748108) (lf 104466222612640) (lf 104466222612640)) (node (lf 69825498701855) (lf 8191102041038283653128) (lf 69825498701855) (lf 69825498701855)) (lf 3473693)) (node (node (lf 55528894341157) (lf 963886874261880872) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 1080992561886003306) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365720846534) (lf 7305649320498383061004) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375437))) (node (node (node (lf 11074084997) (lf 109961632350236) (lf 11074084997) (lf 11074084997)) (node (lf 1564839) (lf 900818889976905780) (lf 1564839) (lf 1564839)) (node (lf 101553901283135817486237712) (lf 1130514567882424352) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175186096) (lf 6789149506826970382372) (lf 16175186096) (lf 16175186096))) (node (node (lf 10403094675) (lf 125358553464916) (lf 10403094675) (lf 10403094675)) (node (lf 12416639157) (lf 8634112156672061128762) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882133) (lf 1130525565817438282) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040497) (lf 7305793459875714990136) (lf 1040497) (lf 1040497))) (node (node (lf 1279039888305586188) (lf 85770363469852) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235375299) (lf 116556689047636) (lf 15235375299) (lf 15235375299)) (node (lf 6510338081) (lf 828737105206640648) (lf 6510338081) (lf 6510338081)) (lf 3195179)) (node (node (lf 10847144904496058220550) (lf 136347495694376) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 119310502125765) (lf 1130514566271811592) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642341) (lf 6493947549655459119124) (lf 66528037642341) (lf 66528037642341)) (lf 3424599))) (node (node (node (lf 79791760605864921497911300) (lf 16107044904) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3959873587) (lf 98964503003188) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 1130511269750145062) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 8191327236412815376420) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283283) (lf 14630764634) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227823600260169882) (lf 981894676372734024) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117012018962530504) (lf 7453115184498247565320) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3178761) (lf 7969885257028256448574) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 1026915279751708712) (lf 2214846487) (lf 2214846487)) (node (lf 125907840344261) (lf 1117012562409160794) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442819) (lf 909801896888844296) (lf 15772442819) (lf 15772442819)) (lf 3473717)) (node (node (lf 26940786647049) (lf 7527082324569524437036) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 1130514566540247052) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098538) (lf 6789149498030877360148) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424613)))) (node (node (node (node (lf 155655) (lf 3424627) (lf 155655) (lf 155655)) (node (lf 15772115115) (lf 918828890439909420) (lf 15772115115) (lf 15772115115)) (node (lf 121509793800333) (lf 1130496975025029142) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 747680008495218710) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479093893) (lf 119858981978166) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973625493) (lf 954863185017077814) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 1130514568956166192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 7305793449980110340134) (lf 16577781943) (lf 16577781943))) (node (node (lf 117659959222418) (lf 810733698323644444) (lf 117659959222418) (lf 117659959222418)) (node (lf 1564855) (lf 963882478899740748) (lf 1564855) (lf 1564855)) (node (lf 9224371956382669815962) (lf 6272631650169745866760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326229) (lf 111057654382666) (lf 3326229) (lf 3326229))) (node (node (lf 11476967587) (lf 1116994970222805032) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 131949851967584) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029942616103) (lf 7305577262904345001996) (lf 61029942616103) (lf 61029942616103)) (lf 3260741))) (node (node (node (lf 872488965) (lf 126450682626059) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486564) (lf 8855464070661142249516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731143) (lf 1130512368456482842) (lf 7449731143) (lf 7449731143)) (node (lf 16175194343) (lf 882790194729222170) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473609) (lf 131954818023496) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322647) (lf 1035927978309894198) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976533143) (lf 1130534361105285182) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007277) (lf 972870984980430890) (lf 2007277) (lf 2007277))) (node (node (lf 102265051635858) (lf 8486403079600620503068) (lf 102265051635858) (lf 102265051635858)) (node (lf 1597507) (lf 1117004866230616140) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424664121374) (lf 765686708812726280) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211553)) (node (node (lf 125906229502117) (lf 117654187327528) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 1130484879457419272) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720617126) (lf 7305676342096147333132) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539277))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (node (lf 62125695672361) (lf 918833288486420532) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 1130494776941264932) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 765702103586127908) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 14228111444) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475188) (lf 1053944575842664506) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332287332425) (lf 16845176912) (lf 53332287332425) (lf 53332287332425)) (node (lf 925793) (lf 891813886658396216) (lf 925793) (lf 925793))) (node (node (lf 86322065875085) (lf 8634112140179386712092) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 1080980467258097748) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 855758702970912776) (lf 1859683) (lf 1859683)) (lf 3440941)) (node (node (lf 15503646887) (lf 1117018059967332392) (lf 15503646887) (lf 15503646887)) (node (lf 118760746303684) (lf 137997836943368) (lf 118760746303684) (lf 118760746303684)) (node (lf 66527500738601) (lf 720657309608706068) (lf 66527500738601) (lf 66527500738601)) (lf 3277145))) (node (node (node (lf 13422895236) (lf 116559775957036) (lf 13422895236) (lf 13422895236)) (node (lf 12148170899) (lf 1053941277307781172) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 1130525563401519142) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 8191120071929467584550) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283269) (lf 16107044960) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685107357) (lf 1117002666804510792) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 6124985639985762959368) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 8191246189211708604484) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 1116987273641295912) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 1035947769519194202) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139018789) (lf 74773770665992) (lf 57731139018789) (lf 57731139018789)) (lf 3408183)) (node (node (lf 57727112224777) (lf 9150395803058917769260) (lf 57727112224777) (lf 57727112224777)) (node (lf 128657491853515) (lf 1130485979774369812) (lf 128657491853515) (lf 128657491853515)) (node (lf 131407411962059) (lf 7969741118750436147220) (lf 131407411962059) (lf 131407411962059)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 8855392013067104190508) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 1130514567211335702) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826572574827) (lf 7969849206241004863510) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112161729912964) (lf 131953610063926) (lf 112161729912964) (lf 112161729912964)) (node (lf 9002857885867424645268) (lf 8634058111277509328950) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775720983) (lf 1130534360165761072) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775325369) (lf 891803991053746214) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 32437673631771) (lf 6641602571436743295004) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819308721) (lf 1053954470105055308) (lf 12819308721) (lf 12819308721)) (node (lf 14832804045) (lf 8781388844198808289288) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 1071975465952804952) (lf 3277079) (lf 3277079))) (node (node (lf 15235080355) (lf 1026930672914726952) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575462789314) (lf 1035953267077333092) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 108203214782563847118798886) (lf 8191020978444014092300) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 837769590141796359) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 1035922480751755308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434569) (lf 137999044902938) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913457) (lf 6789149504627947126816) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436219409) (lf 13690994764) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 8486403096093294919738) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 1130525565414785092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1810621) (lf 882802289357127728) (lf 1810621) (lf 1810621))) (node (node (lf 119859250946194) (lf 954848889352650780) (lf 119859250946194) (lf 119859250946194)) (node (lf 13356277955) (lf 981901273442500692) (lf 13356277955) (lf 13356277955)) (node (lf 14967062742) (lf 792708308187611144) (lf 14967062742) (lf 14967062742)) (lf 3195173)) (node (node (lf 1026919682631049378) (lf 1053962166686400552) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120437257) (lf 1130493675550572552) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498697) (lf 792710507210866700) (lf 57731273498697) (lf 57731273498697)) (lf 3260753))) (node (node (node (lf 7231862348606289805445) (lf 11543085096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450157) (lf 981883681256456244) (lf 1450157) (lf 1450157)) (node (lf 6107619411) (lf 1130514568150859812) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 8781442902787499622436) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 126458199326806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 8633995070778330677320) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12691792317210438565960) (lf 1130534363252768862) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195139) (lf 909828285167910968) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682645) (lf 1053928083168247836) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681079912863791333380) (lf 1035945568885276758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913024035) (lf 7969876220142187741192) (lf 6913024035) (lf 6913024035)) (lf 3211569)) (node (node (lf 22542605918217) (lf 1117019159478976552) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1130485979237498892) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 6789140490831622602772) (lf 62129453998121) (lf 62129453998121)) (lf 3473755))) (node (node (node (lf 106507) (lf 11543756844) (lf 106507) (lf 106507)) (node (lf 12550824099) (lf 7379535399074901999670) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 1130507971483648042) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007253) (lf 7010591501604692099110) (lf 2007253) (lf 2007253))) (node (node (lf 954862087049461892) (lf 131956697071716) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058221) (lf 9150611991234194735176) (lf 12685058221) (lf 12685058221)) (node (lf 1558295504352788506) (lf 6124994647185017716744) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244301) (lf 972885277557784644) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 1035926877187244072) (lf 6375858207) (lf 6375858207)) (node (lf 7822338331541218279556) (lf 1117012562812010586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1603336999258325028) (lf 8781650052977196253192) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440955)) (node (node (lf 57728185999369) (lf 8855256905078282829868) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388921925) (lf 1130494775867523092) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234301610) (lf 792714905257377812) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 1351106279510409228) (lf 963864886713696300) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465227) (lf 1130491477735243802) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833871) (lf 972859989864153110) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647185) (lf 126456320278586) (lf 647185) (lf 647185)) (node (lf 31339772698647) (lf 1053942375477149750) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 1130534360702631992) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521802424) (lf 972868784883367974) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85232590831888008332066826) (lf 8412490002516081475612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685090977) (lf 8855464088253328293964) (lf 12685090977) (lf 12685090977)) (node (lf 53332690034775) (lf 7231871349203642138632) (lf 53332690034775) (lf 53332690034775)) (lf 3195163)) (node (node (lf 55528894275619) (lf 954875276826345512) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453701) (lf 1117018060370149476) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941383) (lf 7969687071156861091852) (lf 135805726941383) (lf 135805726941383)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 136347495694347) (lf 4630683653) (lf 4630683653)) (node (lf 1958065) (lf 1080958477025542188) (lf 1958065) (lf 1958065)) (node (lf 62128917192781) (lf 1130496975696117792) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107185) (lf 909815092638990368) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3422724115) (lf 136353133035596) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 8634058113476532584506) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 1130525565549002822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523604031) (lf 1071953475720249392) (lf 8523604031) (lf 8523604031))) (node (node (lf 15944730714125) (lf 8855419025868775440412) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1035944469373648980) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 7305739390291907379208) (lf 53332690018385) (lf 53332690018385)) (lf 3260711)) (node (node (lf 1026919682631049348) (lf 125351037239336) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57730333810761) (lf 1130504670667014152) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454243881) (lf 8191183108030599725068) (lf 62129454243881) (lf 62129454243881)) (lf 3424597))) (node (node (node (lf 581639) (lf 14362001448) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 1026919677798645812) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 1130500274633703462) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 882795693897973796) (lf 2023651) (lf 2023651))) (node (node (lf 10182981046450943836164) (lf 14362329174) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029098) (lf 8043744296414825070664) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043093) (lf 6124949611188743929864) (lf 136903762043093) (lf 136903762043093)) (node (lf 3285391) (lf 972878681561825336) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939724) (lf 819749693805658152) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117111747289283) (lf 1035945570495938646) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 7969885227341442498568) (lf 15369789603) (lf 15369789603)) (lf 3326257)) (node (node (lf 57727649128487) (lf 128651317035048) (lf 57727649128487) (lf 57727649128487)) (node (lf 99739700883462732043010058) (lf 1130494775330652172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751456828358694338600) (lf 738671708118220820) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3318163))) (node (node (node (lf 1155085) (lf 126455917625396) (lf 1155085) (lf 1155085)) (node (lf 1387139475112869924) (lf 837769594705231926) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 117112149942421) (lf 138000118448170) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800631) (lf 828753596270444582) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832447049751) (lf 15436071014) (lf 47832447049751) (lf 47832447049751)) (node (lf 69823216705591) (lf 1035937873914544200) (lf 69823216705591) (lf 69823216705591)) (node (lf 121510733373595) (lf 6789095448238279049224) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 972885278631592004) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164884652048) (lf 100062001020968) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630279) (lf 125352782102624) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 5903624713299868942348) (lf 130307497435301) (lf 130307497435301)) (lf 3244351)) (node (node (lf 10994736873683535806474) (lf 7527109346167288709164) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1495239061920104516) (lf 1130507970007253012) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726117) (lf 1071938082557460500) (lf 15906726117) (lf 15906726117)) (lf 3539307))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (node (lf 129205167038635) (lf 8043699245025388494892) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 1130488178931875862) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177901) (lf 6789149499130388987926) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000833945388945089052676) (lf 112162400469046) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740197) (lf 9150503894947532996662) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 1130507971886301232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130775) (lf 7969849215037097885734) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279781031942) (lf 16107159664) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732696719070832541726) (lf 954875277631717452) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 9224371956933029675162) (lf 720650712538939400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195157) (lf 972886378143219782) (lf 3195157) (lf 3195157))) (node (node (lf 2885984291) (lf 981886979388424232) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1117021358502264928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820014244) (lf 6789068428839538032652) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178821))) (node (node (node (lf 1597603) (lf 1032203) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 1053936877919010860) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 1130504671874973722) (lf 6375989323) (lf 6375989323)) (node (lf 13503584177088541540430) (lf 7231952423892539605018) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 3288473613) (lf 117661166649416) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 1026920779055136822) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631495) (lf 1130522266477199422) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056429) (lf 7305703380186586021930) (lf 2056429) (lf 2056429))) (node (node (lf 120407060603027) (lf 8486313007608072929308) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466222547104) (lf 9150639015030982262860) (lf 104466222547104) (lf 104466222547104)) (node (lf 69825364451415) (lf 747672311913824264) (lf 69825364451415) (lf 69825364451415)) (lf 3490077)) (node (node (lf 88255274414891845003001860) (lf 116554675683368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874311) (lf 1117021358905032810) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720846502) (lf 738667311682322444) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440973))) (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (node (lf 1958055) (lf 918833286473154612) (lf 1958055) (lf 1958055)) (node (lf 101553901350691461298487312) (lf 137999447359520) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175169712) (lf 747687705076613156) (lf 16175169712) (lf 16175169712))) (node (node (lf 12013707411) (lf 126458065109076) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297269) (lf 8855473085556978401338) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287348809) (lf 138002266128458) (lf 53332287348809) (lf 53332287348809)) (node (lf 1040481) (lf 7453367412465659838520) (lf 1040481) (lf 1040481))) (node (node (lf 88521223397525) (lf 8486529180390187106332) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 1026937271729553492) (lf 1613893) (lf 1613893)) (node (lf 6510288977) (lf 7305766411889671651336) (lf 6510288977) (lf 6510288977)) (lf 3244331)) (node (node (lf 88859811120682653817520134) (lf 8456503336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 137997836746760) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454227529) (lf 693635711844433940) (lf 62129454227529) (lf 62129454227529)) (lf 3490135))) (node (node (node (lf 9740205152083120300038) (lf 16643981352) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12282405043) (lf 9150611980239078457396) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 1130512369261789222) (lf 14698569923) (lf 14698569923)) (node (lf 2056371) (lf 972867686445547556) (lf 2056371) (lf 2056371))) (node (node (lf 99516339626117) (lf 15301640288) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548475) (lf 981894678385999944) (lf 1548475) (lf 1548475)) (node (lf 136354006221000) (lf 630578719991365640) (lf 136354006221000) (lf 136354006221000)) (node (lf 3211529) (lf 972881979022901310) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 1035922479140667432) (lf 4228128799) (lf 4228128799)) (node (lf 125908377215173) (lf 119855223930970) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442787) (lf 909801898499457032) (lf 15772442787) (lf 15772442787)) (lf 3506485)) (node (node (lf 57727649128485) (lf 810742497369554988) (lf 57727649128485) (lf 57727649128485)) (node (lf 129207314784459) (lf 137998105182220) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630361895557480490) (lf 7231871355800711905300) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3457381)))) (node (node (node (node (lf 155659) (lf 3473779) (lf 155659) (lf 155659)) (node (lf 1053944578930204834) (lf 7896161321232462676012) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130305886822541) (lf 1130500273559961622) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 7969822184643240591382) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552966797) (lf 12214599734) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759972) (lf 963870382258569270) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 138000521101360) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577650871) (lf 882796791798988838) (lf 16577650871) (lf 16577650871))) (node (node (lf 14362787991) (lf 1026906483658653724) (lf 14362787991) (lf 14362787991)) (node (lf 12819325111) (lf 981896875395989580) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 6493992579054663139336) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 118754235842640) (lf 3162391) (lf 3162391))) (node (node (lf 12013838499) (lf 102263037575208) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 136347898544224) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 7453151215494289850380) (lf 57731273252903) (lf 57731273252903)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 131948911853575) (lf 1409359877) (lf 1409359877)) (node (lf 8707655931444491223180) (lf 9150611975841031946284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449862223) (lf 1130514567479771162) (lf 7449862223) (lf 7449862223)) (node (lf 131957436268774) (lf 882790196339834906) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 5435957257) (lf 136352864600136) (lf 5435957257) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 1053942376819408950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068439) (lf 1130512371275055172) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007229) (lf 8191183127821809025072) (lf 2007229) (lf 2007229))) (node (node (lf 119857237680274) (lf 918820092333621276) (lf 119857237680274) (lf 119857237680274)) (node (lf 4765294659) (lf 963886874932985940) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424395685918) (lf 765686710423339016) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244321)) (node (node (lf 125905692565637) (lf 1117010363385823272) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 1130485978969063432) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870067985174806694) (lf 765688909446594572) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178833))) (node (node (node (lf 11074183301) (lf 128653330300956) (lf 11074183301) (lf 11074183301)) (node (lf 1369121227708629008) (lf 954862083492184116) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 5839167571) (lf 1130496975964553252) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 6789194542823244169252) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 119861129461846) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1080966173606936634) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 138004682096720) (lf 66526963769429) (lf 66526963769429)) (node (lf 1729451534196801632) (lf 8191246182614638837816) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 121506572230805) (lf 8855473069064303984668) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042054213) (lf 1117009264277127252) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 7305793433487435923464) (lf 6913040483) (lf 6913040483)) (lf 3457325)) (node (node (lf 126456052375714) (lf 125352782102568) (lf 126456052375714) (lf 126456052375714)) (node (lf 110514207752328) (lf 1130534357481406472) (lf 110514207752328) (lf 110514207752328)) (node (lf 57731139051561) (lf 7969714097152671875092) (lf 57731139051561) (lf 57731139051561)) (lf 3342681))) (node (node (node (lf 13422895236) (lf 11543511084) (lf 13422895236) (lf 13422895236)) (node (lf 12550856883) (lf 9150666023434607001652) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 137999850209318) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 6789194543922755797030) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 810733704834072708) (lf 16643981408) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548469) (lf 109959619280968) (lf 1548469) (lf 1548469)) (node (lf 1558297154224275530) (lf 6493920521460625080328) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326217) (lf 891820485338775620) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 94566456066088) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 8855491117547673960538) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727339076) (lf 8191327221019652587528) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424567)) (node (node (lf 31339370061833) (lf 810742499382820908) (lf 31339370061833) (lf 31339370061833)) (node (lf 1053962173263995074) (lf 1130488178797658132) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407411765419) (lf 747678908983590932) (lf 131407411765419) (lf 131407411765419)) (lf 3228009)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 954857687458938924) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464460) (lf 137998776270870) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856929871) (lf 8191210135125922136086) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112161730035853) (lf 12214845494) (lf 112161730035853) (lf 112161730035853)) (node (lf 1499191) (lf 981884782781349942) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1130507972423172152) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905708437720) (lf 7969885243834116915238) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 50031738724379) (lf 6862963500321660567580) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819308705) (lf 1080976068271931468) (lf 12819308705) (lf 12819308705)) (node (lf 14832803997) (lf 6494001586253917896712) (lf 14832803997) (lf 14832803997)) (lf 3293463)) (node (node (lf 12013887651) (lf 1035937872303685672) (lf 12013887651) (lf 12013887651)) (node (lf 126458200129735) (lf 9150639028225121796196) (lf 126458200129735) (lf 126458200129735)) (node (lf 131407143526599) (lf 666609717644263436) (lf 131407143526599) (lf 131407143526599)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 1035945568885194763) (lf 2483134469) (lf 2483134469)) (node (lf 1450155) (lf 8855491092258906521644) (lf 1450155) (lf 1450155)) (node (lf 62128917192783) (lf 1130534358689366042) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210993) (lf 747685506053357600) (lf 7584210993) (lf 7584210993))) (node (node (lf 1204243) (lf 125358016593996) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 8043699252721969889338) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 1130534361507938372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1126034063100707004) (lf 7969876242132420296752) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1286173) (lf 954848891365916700) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 8855419056655101018196) (lf 13624713411) (lf 13624713411)) (node (lf 1827034) (lf 8781442887394336833544) (lf 1827034) (lf 1827034)) (lf 3162407)) (node (node (lf 1026915284114751620) (lf 1080983764853276712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 1130494775062216712) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273498665) (lf 7231952416195958210572) (lf 57731273498665) (lf 57731273498665)) (lf 3293521))) (node (node (node (lf 73735) (lf 12080021544) (lf 73735) (lf 73735)) (node (lf 16174686381) (lf 8634058110177997701172) (lf 16174686381) (lf 16174686381)) (node (lf 5839151123) (lf 1130522264732368932) (lf 5839151123) (lf 5839151123)) (node (lf 2007251) (lf 828752498369429540) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 128657222615126) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 918844283602698312) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900407449987498056) (lf 138004682096744) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3219847) (lf 8191264197013148352568) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638221) (lf 1080949680932519964) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926681115943860034904068) (lf 1117010363385905238) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504023779) (lf 8191237149027105013768) (lf 15504023779) (lf 15504023779)) (lf 3244337)) (node (node (lf 57727112241189) (lf 126452293746728) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979623499) (lf 1130488178260787212) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500509225) (lf 7010501419716539875348) (lf 66527500509225) (lf 66527500509225)) (lf 3490139))) (node (node (node (lf 221195) (lf 100067638165556) (lf 221195) (lf 221195)) (node (lf 12550824083) (lf 8043618185729653817398) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522401300) (lf 1130511270018580522) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007221) (lf 7231952430489609371686) (lf 2007221) (lf 2007221))) (node (node (lf 7822230220957683957892) (lf 15301853284) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058205) (lf 1026930674659786824) (lf 12685058205) (lf 12685058205)) (node (lf 122610379350219) (lf 7305586267904576503816) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326221) (lf 999906875724660804) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 1116991671687872552) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 1035953265466703968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603338648727093284) (lf 1071931485487693832) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3473723)) (node (node (lf 1400875) (lf 9150404810258172526636) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 1130496974890811412) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224435015574619766954) (lf 8191210134026410508308) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 981879283209945132) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1130493676758532122) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324303) (lf 6125039693076896153626) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647199) (lf 128655343566906) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 1116992771199860790) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 1130511271360757822) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905573990584) (lf 999890383050244134) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 85232590957989897477251082) (lf 8486276978811053899804) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685025441) (lf 9150611993433217990732) (lf 12685025441) (lf 12685025441)) (node (lf 69825498701915) (lf 7305658325498614562824) (lf 69825498701915) (lf 69825498701915)) (lf 3244315)) (node (node (lf 29140078370853) (lf 1026932871938015272) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 9150666050922397696102) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941351) (lf 720652911562194956) (lf 135805726941351) (lf 135805726941351)) (lf 3195211))) (node (node (node (lf 4630814725) (lf 126452293746699) (lf 4630814725) (lf 4630814725)) (node (lf 1400999) (lf 1116987274044571692) (lf 1400999) (lf 1400999)) (node (lf 62128917192777) (lf 1130500274231050272) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175186156) (lf 87967910199328) (lf 16175186156) (lf 16175186156))) (node (node (lf 5570207763) (lf 13691240524) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 8855419042361449857082) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 1130534361642156102) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 7969849224932702535736) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888187405) (lf 1026906483659112476) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 1053958868151566420) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 7453313342881852227592) (lf 53332690018337) (lf 53332690018337)) (lf 3309863)) (node (node (lf 1368103) (lf 126450683084840) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 1130507969201946632) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755017) (lf 7969876222341210996748) (lf 66527500755017) (lf 66527500755017)) (lf 3473749))) (node (node (node (lf 1122313) (lf 786472) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 1053941275965521972) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 1103483074916057126) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 891802893152731172) (lf 2023635) (lf 2023635))) (node (node (lf 10182981059645083369476) (lf 14630518874) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150620029082) (lf 963880277863219272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136903762043081) (lf 6272523563778688778248) (lf 136903762043081) (lf 136903762043081)) (node (lf 3318163) (lf 8781650079365475319864) (lf 3318163) (lf 3318163))) (node (node (lf 8117414155484147122316) (lf 954857684640038952) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840311491) (lf 1080981566769725526) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772475619) (lf 8191246156226359771144) (lf 15772475619) (lf 15772475619)) (lf 3375413)) (node (node (lf 31338833174537) (lf 1117024657037197352) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291179273090748661770) (lf 1130496974353940492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 8191093040436098662420) (lf 1925227) (lf 1925227)) (lf 3342687))) (node (node (node (lf 24740152582149) (lf 128654940913716) (lf 24740152582149) (lf 24740152582149)) (node (lf 1387139475112869908) (lf 900819987475267638) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510599237829) (lf 1130522265135022122) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798679) (lf 7969822193439333613606) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256632915856606773254) (lf 131957099724906) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216705567) (lf 1053952272424058952) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245066955) (lf 7231817306008113594376) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 999906876395864132) (lf 3260687) (lf 3260687))) (node (node (lf 1297089471455674384) (lf 1026920777309929512) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 47833655337027) (lf 1080990361923141728) (lf 47833655337027) (lf 47833655337027)) (node (lf 1099008066820260036) (lf 6051198665889813790732) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3277119)) (node (node (lf 10994736881380117200906) (lf 8043618180232095678508) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1495239061920104460) (lf 1103490770289606676) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726093) (lf 6125012669280108625942) (lf 15906726093) (lf 15906726093)) (lf 3162479))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 12550758563) (lf 918828888426643500) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 1130491477466808342) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 7969741119849947774998) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 116560447045686) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740181) (lf 918834387998048310) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 1130511270421233712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130743) (lf 8191210143922015158310) (lf 16712130743) (lf 16712130743))) (node (node (lf 12215050386) (lf 16644030584) (lf 12215050386) (lf 12215050386)) (node (lf 12819325111) (lf 954875279644983372) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029609626) (lf 720650714149552136) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227925) (lf 1071965570348154950) (lf 3227925) (lf 3227925))) (node (node (lf 2886000675) (lf 1035930175722176552) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 128651317035104) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 7010429357724455305228) (lf 1892455) (lf 1892455)) (lf 3195205))) (node (node (node (lf 106663500726404) (lf 94560953106439) (lf 106663500726404) (lf 106663500726404)) (node (lf 130303739076749) (lf 1116987273641721900) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 1130507970409906202) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090855) (lf 828746999200677914) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5435957261) (lf 13422559304) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 8634112154473037873206) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631447) (lf 1130525565012131902) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056413) (lf 792726999885283370) (lf 2056413) (lf 2056413))) (node (node (lf 120409073885339) (lf 810733703289798684) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465954111648) (lf 1053954471447314508) (lf 104465954111648) (lf 104465954111648)) (node (lf 69825364451359) (lf 8781397851398063046664) (lf 69825364451359) (lf 69825364451359)) (lf 3522845)) (node (node (lf 99517413499043) (lf 1026937269984591912) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453641) (lf 1117024657439916144) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071983720075411622) (lf 6789149493632830849036) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457357))) (node (node (node (lf 10000375941) (lf 10469769244) (lf 10000375941) (lf 10000375941)) (node (lf 1958079) (lf 8412634130898297126964) (lf 1958079) (lf 1958079)) (node (lf 101553901350691461298454544) (lf 1130525562998865952) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 8781397866791225835556) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 131955623329876) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 1035930177333149754) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769431) (lf 1130534361910591562) (lf 66526963769431) (lf 66526963769431)) (node (lf 991345) (lf 882806687403638840) (lf 991345) (lf 991345))) (node (node (lf 88521223397517) (lf 8855464061865049227292) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412128323) (lf 1035944470984310868) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332287299617) (lf 855758701360300040) (lf 53332287299617) (lf 53332287299617)) (lf 3260715)) (node (node (lf 10847144912192706764806) (lf 1035953265466703912) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 119310502125705) (lf 1130522262853320712) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129454227497) (lf 7969687075554907602964) (lf 62129454227497) (lf 62129454227497)) (lf 3178841))) (node (node (node (lf 1122436) (lf 1032232) (lf 1122436) (lf 1122436)) (node (lf 12550840499) (lf 1026919679543509044) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 1130514568285077542) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 1071946878650482724) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670533) (lf 15435874400) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107381) (lf 1026930672914923592) (lf 12685107381) (lf 12685107381)) (node (lf 136354006204616) (lf 630578721601978376) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227913) (lf 891820483728162884) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 1053936877918584872) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 8634112174264247173210) (lf 125907571875973) (lf 125907571875973)) (node (lf 8634112179769926238370) (lf 972852292208951304) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522869)) (node (node (lf 31338833158153) (lf 8412526040109193527340) (lf 31338833158153) (lf 31338833158153)) (node (lf 119860459299010) (lf 1130525561656688652) (lf 119860459299010) (lf 119860459299010)) (node (lf 131407546245323) (lf 7305658332095684329492) (lf 131407546245323) (lf 131407546245323)) (lf 3506533)))) (node (node (node (node (lf 286731) (lf 3506547) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 954857685445673004) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 1130507970141470742) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 8191183113528157863958) (lf 1957999) (lf 1957999))) (node (node (lf 94568470126724) (lf 126456051843126) (lf 94568470126724) (lf 94568470126724)) (node (lf 9002857885867424759956) (lf 963870384271835190) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 1130525564072607792) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 7969876236634862157862) (lf 2039929) (lf 2039929))) (node (node (lf 117659959222418) (lf 1080949679992406044) (lf 117659959222418) (lf 117659959222418)) (node (lf 12819341497) (lf 1026932871938179148) (lf 12819341497) (lf 12819341497)) (node (lf 14832853197) (lf 6789140484234552836104) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 122052770775120) (lf 3211543) (lf 3211543))) (node (node (lf 15235063971) (lf 918844280247222312) (lf 15235063971) (lf 15235063971)) (node (lf 117661167575234) (lf 8855473108646722584676) (lf 117661167575234) (lf 117661167575234)) (node (lf 61029808365639) (lf 666609716033650700) (lf 61029808365639) (lf 61029808365639)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 131948911853579) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 1026915281496997932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523156041) (lf 137999044706330) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 84669375315994) (lf 1974385) (lf 1974385))) (node (node (lf 3288604689) (lf 13422805064) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 1080963974583681078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 1130514570298343492) (lf 135804116066455) (lf 135804116066455)) (node (lf 1941725) (lf 828759095439196208) (lf 1941725) (lf 1941725))) (node (node (lf 119859250954395) (lf 8633995046589074866204) (lf 119859250954395) (lf 119859250954395)) (node (lf 5033730115) (lf 8855401042256591503444) (lf 5033730115) (lf 5033730115)) (node (lf 105785658223678075989245982) (lf 6789194527430081380360) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277089)) (node (node (lf 125906229436549) (lf 117656200593448) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852101) (lf 1130488177992351752) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454243941) (lf 7305703363693911605260) (lf 62129454243941) (lf 62129454243941)) (lf 3211601))) (node (node (node (lf 13221666949) (lf 131951865233436) (lf 13221666949) (lf 13221666949)) (node (lf 11216124826914660876304) (lf 8412670159695316156468) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107603027) (lf 1130507971080994852) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 7305703376888051138596) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 14362083414) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 918844281589432392) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 1130534362850115672) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 891813888269008952) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186381) (lf 1035913684658733084) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042086981) (lf 981902372954128470) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 7453367386077380771848) (lf 7181475939) (lf 7181475939)) (lf 3522861)) (node (node (lf 26940786663461) (lf 1053968763756265512) (lf 26940786663461) (lf 26940786663461)) (node (lf 118760746303624) (lf 1103463281961631756) (lf 118760746303624) (lf 118760746303624)) (node (lf 66528037642313) (lf 6125057704176870785044) (lf 66528037642313) (lf 66528037642313)) (lf 3359067))) (node (node (node (lf 1638537) (lf 125355869110316) (lf 1638537) (lf 1638537)) (node (lf 12282388643) (lf 1080962875072053300) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522516036) (lf 1130534359494672422) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2040053) (lf 7010555472807673069606) (lf 2040053) (lf 2040053))) (node (node (lf 954848892909928580) (lf 1032288) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548461) (lf 8486529204579442917448) (lf 1548461) (lf 1548461)) (node (lf 1558297154224275482) (lf 7010429355525432049672) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178765) (lf 909834882237677636) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 819754091852234792) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 1053962168028708954) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339044) (lf 972852293282758664) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3277113)) (node (node (lf 57728186064937) (lf 819749696624312364) (lf 57728186064937) (lf 57728186064937)) (node (lf 128657491845314) (lf 1130491477332590612) (lf 128657491845314) (lf 128657491845314)) (node (lf 9224444023324234498250) (lf 6494019607249497178132) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3309929)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 963864884700430380) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1130525562327777302) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574823) (lf 855766399552307222) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918828892453707908) (lf 119859250413626) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 34638441930791) (lf 1026920777310273590) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641372183) (lf 1130525564609478712) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708437688) (lf 8191246172719034187814) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 50031738740763) (lf 7527046286976412385308) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819243169) (lf 1117004865827766348) (lf 12819243169) (lf 12819243169)) (node (lf 14832738461) (lf 6789149491433807593480) (lf 14832738461) (lf 14832738461)) (lf 3326231)) (node (node (lf 15235113123) (lf 1080973869248479272) (lf 15235113123) (lf 15235113123)) (node (lf 126458200121538) (lf 1053967665586847844) (lf 126458200121538) (lf 126458200121538)) (node (lf 131407143526567) (lf 8781316788803793485836) (lf 131407143526567) (lf 131407143526567)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 119855223881735) (lf 4630618117) (lf 4630618117)) (node (lf 1450151) (lf 9150638997438796218412) (lf 1450151) (lf 1450151)) (node (lf 53331750395977) (lf 1130493677161185312) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 891800692518862880) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 126457528238156) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 981886979791339578) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 1130514570432561222) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523735135) (lf 999895880608383024) (lf 8523735135) (lf 8523735135))) (node (node (lf 18143888236565) (lf 963856088607408156) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 981901275455766612) (lf 14161584323) (lf 14161584323)) (node (lf 1827030) (lf 7010591485112017682440) (lf 1827030) (lf 1827030)) (lf 3211559)) (node (node (lf 1026919682161262724) (lf 1117012562409111592) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166948361) (lf 1130496974085505032) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642343) (lf 7453313345080875483148) (lf 66528037642343) (lf 66528037642343)) (lf 3342673))) (node (node (node (lf 188423) (lf 12482723880) (lf 188423) (lf 188423)) (node (lf 1974449) (lf 8855419039062914973748) (lf 1974449) (lf 1974449)) (node (lf 14430150867) (lf 1130534359360454692) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 855774096133701668) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 131955757547606) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 954873078608461896) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987481672) (lf 5460866824533992112136) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3252619) (lf 999900278654894136) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682637) (lf 1116978477951549468) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111478853827) (lf 117656200675414) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772459235) (lf 882780300735184904) (lf 15772459235) (lf 15772459235)) (lf 3260721)) (node (node (lf 31339370061863) (lf 1080992560946429992) (lf 31339370061863) (lf 31339370061863)) (node (lf 58829979639883) (lf 1130491476795719692) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807751488355205487820872) (lf 7231862348601457147924) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162463))) (node (node (node (lf 352267) (lf 12080382004) (lf 352267) (lf 352267)) (node (lf 6863008549520194945170) (lf 8486340043499488362550) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307530437) (lf 1130512369530224682) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 7305739406784581795878) (lf 2023543) (lf 2023543))) (node (node (lf 954862087519248516) (lf 128658296356966) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12684992669) (lf 8634112164368642523208) (lf 12684992669) (lf 12684992669)) (node (lf 122610379350171) (lf 675614716265152520) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162383) (lf 107759119499332) (lf 3162383) (lf 3162383))) (node (node (lf 1297054836638056464) (lf 98964502642728) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 8412670172895966150788) (lf 1053967664244621408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497681093) (lf 5534689831825006821388) (lf 130307497681093) (lf 130307497681093)) (lf 3522875)) (node (node (lf 58827831877675) (lf 819749698637578284) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 1130500273425743892) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444022773874507946) (lf 855765300040679444) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3178881) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 8486484153190006341676) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1130494776270176282) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291535) (lf 720660608143589402) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9961593097067841011718) (lf 12483280954) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 93696104730989123407855654) (lf 100064014630966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653084887) (lf 1130512370872401982) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056427) (lf 972868785957175334) (lf 2056427) (lf 2056427))) (node (node (lf 85232590957988797898440714) (lf 774704906270769180) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416589985) (lf 1026932873683042380) (lf 12416589985) (lf 12416589985)) (node (lf 53332690034719) (lf 747672310303211528) (lf 53332690034719) (lf 53332690034719)) (lf 3277083)) (node (node (lf 55528357437477) (lf 1117004865827602472) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259987013) (lf 1080990362862747750) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 7969714092754625363980) (lf 131407143297191) (lf 131407143297191)) (lf 3260747))) (node (node (node (lf 9463472261) (lf 94568469331996) (lf 9463472261) (lf 9463472261)) (node (lf 1564843) (lf 819754094670823476) (lf 1564843) (lf 1564843)) (node (lf 53331750363153) (lf 1130507970812559392) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507124990128) (lf 8191327234213792120864) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1812127763) (lf 117661971955796) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136297) (lf 981886981804605498) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287348821) (lf 138002265931850) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884494345342271550) (lf 8191210153817619808312) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1279039888305635348) (lf 1053928081825988636) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235342531) (lf 1080980466318442580) (lf 15235342531) (lf 15235342531)) (node (lf 6510338129) (lf 828737103596027912) (lf 6510338129) (lf 6510338129)) (lf 3326247)) (node (node (lf 56628540153895) (lf 128649974775848) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874249) (lf 1130511267736879112) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500754985) (lf 882782499758440460) (lf 66527500754985) (lf 66527500754985)) (lf 3490133))) (node (node (node (lf 9740061023700435124228) (lf 15301640232) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3959857203) (lf 1080962874132398132) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 1130504672680280102) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 8191264186018032074788) (lf 2023603) (lf 2023603))) (node (node (lf 99516339626131) (lf 128657491050586) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227824150619963546) (lf 9150548940839411433544) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762026697) (lf 6493884492663606050824) (lf 136903762026697) (lf 136903762026697)) (node (lf 3350935) (lf 1071957873766760504) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615890572) (lf 981879282806915112) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377182403) (lf 1053962166686449754) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 891787499989942280) (lf 15504007363) (lf 15504007363)) (lf 3391797)) (node (node (lf 57728185999399) (lf 131949851967528) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291233317385855918090) (lf 1130500272888872972) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 738671709728833556) (lf 61030076604459) (lf 61030076604459)) (lf 3514795))) (node (node (node (lf 42333143965709) (lf 131953475846196) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363446580124630417428) (lf 900819989488533558) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 121510599237781) (lf 1130525563669954602) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798647) (lf 8191183122324250886182) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777031044682629126) (lf 136355146301546) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1432179320012849182) (lf 9150666034429723279432) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 122610245001371) (lf 693629114774667272) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 972886377069412422) (lf 3293455) (lf 3293455))) (node (node (lf 1319068) (lf 1035927976698888232) (lf 1319068) (lf 1319068)) (node (lf 56630687899719) (lf 1117019159478976608) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820260004) (lf 6124985642184786214924) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3309887)) (node (node (lf 12550774955) (lf 8633913990591875072044) (lf 12550774955) (lf 12550774955)) (node (lf 1495237412451287052) (lf 1130514567077117972) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726061) (lf 7010456384819777716246) (lf 15906726061) (lf 15906726061)) (lf 3260783))))))
set_option maxRecDepth 524288 in
private def p27934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3fe630b861116dd3fde024808e9feb205c3a14fbf9f7e1ce27f9c0591fad3fc63098b6a9e83319c5e18fd701563d027f7c03f011d3fb6309894e9fd71a8c34f8ac70c262b0a7f4c6a30d422da4562811512993f9e35486a71fcb00fc020815c9f5f109c2158cb68dbf1e6404f86df0e011b7639a873d0da21b7437187971f5d3f8e36b8fe18df6027a7efc09f0dee1bec36886d70dc61e4c7d7cfaf00c53f7604f83850df63f6e40887929fb3016402d8c649faf061c0e14fd58d423cf261ecfbb187928d66458f47191128c634f8a311faa28d247ec8f9120a186447e4fd58c3228ea7e9cf4719753f461fa88b89f7b015c7de4fcf98563d1c6164fcd80be001407e4fcb88422f123a9c8170ea53f2624785329f8f01040334fc580ae03f2034c04100d13ef67de809e9f8720443884fc18e223efe40886fa9f7b1bf47d9cf3301f91d6636e87589f5f00241c24fa78bbe304a7cfc07500ee30827c3c1511ee93df640a870c9eef017c38fc09f1efa1b8a219c8010e3d0c2e35181f7131a18644c3411f8d3e259c4b6861912c9044e7d98113023e1aa43528249047e08aa0ddc0591f05044e121811303760c5462441bb9eee047c1118c93043e320c6378059086601dc1078f870375044e64d8f77023e088c6498fa7179a087c6418c6f030e0164219830b041e044a7cccf9f0e69044e09a8fad186a01dc7d786d10e8207e408981ba88673ddc08f8223192601241218c6f03b23e62185c30b08653eee0a38fac9f5f07b40558fae88673ddc08f822319263e9c5e680ab00aa10cc624821f1906083c18a8243193631bc0f68187049a1d443aa86d10dae1cd437381c10536306408380c118063ee6016805e886710cc7d38bcc88673ddc08f821f1906090c6378223192601dc2194faf8ea209327d3cf770092019a7c4c8150e693dde08f82390da9209e40b871a8dab1aa4352823f045d047e11f8c831f5e0c5c649882704262fa41088c570092023c0a38c35026a209c11f8c831f5e0c5c649821317d2084462b8049011e0544601809300ee02e47c4811f1832015c0b48fa701fa1c3c38886d50dae1c6c37d811b013e3ddc663878f8836333208fcf89104e08fc6418faf062e324c1098be90422315c024808f01260fc403b811f1eee331c2758cd3199a3ee424784a1199e1e3c2558cbc8f1f106c19883a300b60e0c3c786d10f5a110c31c8cd49f731a842994f7787e21a8434f8f47080a32f465a8ccd065a0e6c46f8f769f6f20543c748df883a016c0b6809f0dee1bec36886d70f5a1e4c220851b0705047e649821317d2054460180b900ee1a8434f811f198e3d1c65e8ccd00b610747c68cd302da046c3cfc09f0e361b6e40b86f8823f324c1098be902a2300c05c83f100ee1a8434f8ccd08363edc3cf86db0e3e047c0fb88de9f6f01dc35186a107be07dc44b4f899f5e0c5c7c48c929f4f3e9c64d829b048631ba7dac72902f13ece11c8c929f633df43944faf9f4e3eaa7d6c6a30d4204ba7d5c6a910513ea636886e300bd3e9e413823f190601dc121823918de324c108821318ae2fa4024808f026a0c5462484331f313e960608106886707640578f8700b205dc394872d0e5e1b4436b86db0dee1b9c3ab809f00ca09442198ccc9f471c4c400873a9f4303f402f870d1f3f20543714f9d8e563e6e40b87049f33019c5e64827904e090c11c8c6f192607640e78bcd18ae3e5e02180669f2b206c4044f89816633327bdc6dd0e793de601f8066904f1aa44138f7b105308e41944827904e20a47c48315062631247bc8c929f270a940834f918e7a027c36e86fe9f1f1a8c3508f849f1b1a8429a4f7b904e20a47c48317192606ee7bd8ccc836706cc00e81ba9f0f1a8c350816102c63e1a7c5c18703813e263508f770d461a840b8816d1f0f306461a8f85819204ca7c1c24d1f03027c7bfc7511efb205437b4f7b8d421a7c059824d0ea21b4437b809f083610747b84f798d4202bc12687510da21bdc04f8f731eef14d46694f75808e023a7b9c6a10d3e10a42128f71997a3d1c6634f6f803e00940d84f6d8d461a840994f6b8ce60d842898484832706440c9866c903319bc26f86948ebf20643af4f698d0e19bc16386989ecf063c013476990361da27b2c44f08e1202e405864c8f77204c3dd47cf8cde1a5a370c6e10f9e13b27b1c66f0d061a5c18986429ec31ee47afc81b0f9d3d7633786949eb719343e8881310153d6651086c5145d1d8640987609eaf0bc435a4f558ce215f435784849ea711342374eb58036008c1b94dbd9b7a085c75a418d831a062c1704f5185ba3d3e11f82e09e9b12ac25280d29e970cec1f34f49893a14c27a3c33b07dd3d1606080ec9e873d0c6b383a51ab53d0e79c8d6b075235627a0c24f1e7f1cd440a875085c31a8c1704f3d895614c279dc2ef0d693ce61dd83a31abd3cde1c88689071d00060048005000210741d18495070603fc79ac7951e6720043894f3185ce099c146418f831a063c3364f2f8d0a14ca796c6030c1628aa34dc6830d353cae1e480688faf20543eb4f29818203ba34ec66f0d3912e6220878f102a1eb2259c4b90cba12ca793cbc309d62f22792c1af0352009a791c51705ee1ad2790c2f11e3f145c35a4f1d87aa13ca78dc6670cba16a412285a29e33116c22e80269e2f146c78ac45309d9) (q (ReplayFast.packedGroup 6 0x29a663882cf190929761ac8f2494ab403c0bb49bf80aa0284041806112731b9c37948ff88a6146c27742318d521a94119823504611dce36089008d2f0b4c3b986590ca21a7c48086c10d2d23de3db87810de922761118ff691230c5c611487d8d8229aa3b9c2c70ee51dde7c989008d2f1a5c47f476d982e1af460c413182be04c2169c76d05a61a7c44882fb12011db6351869f11390b4e34f86a3113a1a7c44882d3137e1aa432886a10cca1a8c3bb887d184e32543b6813301860a3a43ecfab062e090c43e8c25184521f618b86a90ca219945eb8f6d1f760a3c010801b0daa06c23bbc9bf0cc2196434f87770626090c1238771037e169447b47778eee0b4c4df8c2710fa321418f881d8d421a8c099812f0d521a9c010801b018620740d8487d8d521a8435286a304920c940998fbb0042006c0d88067045e2ef40ec823d18c12076111815e8eef0b243b9d01b0d3e3e4a3b8c93918b50b4e4df86a90ca21994169828d05221dc45eb8313183a308c0f28c328ee31994354865105222f5c61342d385a61db64df869f057621f235fc6c514b90b4e80d867b04c626fc32886610d4a1a7c36086bf05a61dc43b9881b10261d743b6827b053e06840ea81cf0eee15fc5ca47778ca2196434b8ca90626324235fd01b0cf6098c4df86610cb21a7c16987730eee204c3c1876d103a0a7c0de81bf14aa29a435f860f0b492956350869f14aa147452e501b8d3e24024dfc69f137e276a80bc6ff013d40466138f8f181d26fe36289bea013097c13e50078c6e2b227f4c58704a218bc3164fb384be09ea6dec69f0d4636f27c9c6c111fd36f61068ccb80423db2660c1810419325e35086a3192d326635086a3005600b45f08bfb192f030c0a581308e0b1c1440b86e4823f091c0898243023e406a625cc210bbe30b208fc243023e075c0f78c6c823f090c08f8c5f03b63262612cc1f03ae3092620cf27175d30de64b81d718d5149e08b85271861047e08f824712712fbe214842520392fb60f18c4a97af030c7b64a3194622f5c5e8813717a92f5e09e813917d928c65f78c1b02762f5a410c28b0361047e123830b023e20847b689678036019a415cc4302c6304a410c06700360c547c98a30823f1a7c08f896703b2208208fc30b022608fc18a8861023e20aa518d009180a0584603411f822608fc185831510c2177c0de86a10cc219647c78a3102da05846238bb10a7212ac0ec811e946306f435086610cb21a7c5d78c2d03b23d1c08fc5ad023d218661d816102c630847c78c0a905706f402c86a10cc2196434f85df1056076408f896d0b0e16b43098f471e8120ae350869f175a2f0c0b483ef175e008c7b6430b84920c2a30fcfb300b21bf439d809f0c3e07223a0c1fb013e1b6c3a146d1902a1d02185c1131272016412186610cb220ac057830b186e218403c809f0dee1b4437787ad146216b46208029007e010c02286d5047e315408f81cf17b231441fb808698ab405c8038bdc9883019c1854a3180ce05d449c824302261aa4353801b007e01047b6815f14621a9433086590c7e16948088c2f1996162c7f44a31807e1b540228043015e090c08986a50cc2196431b864100de0e641e38447088616942a383f3146236f462a4861861620ac089893904863104430806f0d3e1a847a386610cb20f1c2d28cc51982076c2c585471379310649c824302261a94350869f0cc219642d6864118820fbc7e5c01f00cd310665f90050c6e27440ed8cc4986f1a842108427085a10ac430853519752186350869f1e8e32fa185c82b022624e41858fcb022624e4415830b015e08fc5db8077037620860ed8bca8617076434f88210616219c30e88608daf1a8434f8c791e8e31da185c1d9015e016434f809f0dee1bec36886d70dc61ce402f886710c2001c30c81c28377016404f86fb0dae1ce437b86d10ea21a7c7eb81bb0b0e0c2c814482b9272016408982430d421a7c3308659186e0c548058bb103b240ac6218f470b5a310421585911056273c4ea823f0c2630ec1859000a057016403c8427013e1bdc37d86d10dae1d4439c902b047e30ea815c0590d3e177c7eb902993b6409e30b8250a04b204439c5021815602945d4501b8cc219642d2811ea02f085c1098c4c986f0c5403386a90d4e006c01f804300823db436a8bd702b630dc5f78c1b0276085c0e78908a01f1cb4373c8110dcd3ee6350869f17863d1c5e04c3980b207647dc49398226090c80782a5062a08fc62c81071f1e307c61c86a90d4e1a8434f802301820fbc5f9815918ce04dc2ef893909d6406a807c2432042405c604900f02c64092810c0772041403e1218c0900ae044c80f809f0dee1bec36886d70e521c4411f8c59201e409618a8c38a01f403c02b86a10d3e03fc247817d0a6631ac24b851b0a4231945b78f472047177c6335021847e316280fc6a10d3e109c215901d98ce3d1c632501b8a6a31aa80cc057013e3f040825017815602945da8f7917b5403e05a80bf201d4056350848f092e14e463550138166027a808c6370c66332a807cf6d183d4036350869f1e8e32e2805c0af01562ec2804c16302d2306a3a9c7430ea6093a803c21117b140166338591196d400e40b86f0a0033e041274fff8d421a7c60f8c2d0b223d1c6154ffd99723f546644ffb8ade3e563268f950fc1) (ReplayFast.packedGroup 6 0x1a8c11c8c8f03b2276c0dd85271311188e656830119a6188c11e905118fd188e656830119a6109c03a816b00aa027c37c88170e8631ac3118c7f0bbe0b3c0c381fc8c470c046358cad19a6109c03a816b00aa08d464781d90c6a3dfa180ccad1886237c63183010c4602b41218ca28c47237c6568c4318c60c044a78f7302da01d402a809f0dee1bec37f881510221f6c3d68793100640dc1218c8520ca328c6558637190e188a81bc23718c5321e02a86a10d3e0e9c6438611206d321e1d380550d421a7c6435037888e110c28d83f107060cac1f6430182da01d41678301015a333435e908086033dcc02a809f0dfa20043be90670601321e84183870656146c82d83ec86033dcc02a809f0dfa20043be86fb10221e4c37b88150f5a1a7c3508f47197a3334655830098c7237c6218cad211242446568c4311be42244a786a10d3e0fbc19a832b1e8e3dcc0b6807500aa027c37b86fb102a20443718793206e08e48468c870b22316c3b88c6318be00c41d081ed00c540de656894f00aa4194630903719394226350869f07de0cd419586591e8e19842d68f7302da01d402a86a3059e422404f80ad201a333435e8ac70b2231a2844c6590cc216b40b686a30dfa20043be90890d7a0c14563898d037e31942c48c6ca1131bf4400877d0df620443c986590cc216b47b9805518de32f465a9089074214941c15091815202ac0568ca3191a423e18b8c44a11b253c6329087191132ae02a83a7195542263518ac7060a06fc4c64cab8d421a7c292851d0706110419583f107d9237e46f8cab047a090c6394cab995a237c4a78c431ee605b403a86a10d3e423411f823507de41946308c85066a164405581d9211232724a7c1131955237e62186a10d3e0fac1f783f10656253c11e88de929f310c350869f07de0094351908d046a08344a780ab015a32324a7ccad0cb21a7c3508c431e8e19842d683ef066a0fac7b9816d00ea015404f86f7102a1b8c84786bd0d4e1a9434f86a308321904046894f022a2b2c56386111599253e34f894ea11f01546378cbd192632d40ec80310742018a846cc430d421a7c1f7832b07d60fc446fd06311be31ea4aac02b010d253e4aa89530c22253a840c6a3113d33162c58cc49967331c33086590d464202621ccad09d6331c7b9816d00ea015465f80ad013e1bf4400877d188631e46598ca1048608e46338c8b210f07640dd50818b5a40145634c439ee601d40b68cbf015a015404f86f7102a1d44663823d046a319c645863703b20942560ccbf0d46310c2a08ac0996713ac66382cf02da419a656c6a10d3e32b48408f4707de32ec19a8cb300620e84664807500aa02b420e823b048a091c6478c6b194e07640b59072a10332b4661807500aa1a7c66480ad083608ec12282470482323c6358ca718fe07640c3816b210141ee83d86f69fc7106c02a83311fc5420e02a8fe3874e0e12643c05508523f8c6435075815602845ef4c8780aa1e4c39c83850742318c643818703b2070a658c0ab085216348264cad848a08ec275816d00ea0154350869f20ea420c7a383eb07de0fc41958335210e161c316862f195a31a46468cb919620764055842900620e84839d073013d32b60b6807500aa02b420f88df013e32b437b83b3102a422e3d68442a10f05b403a908718d2323465c8cb103b202ac214908987423f7a843c16d00ea0154056841f11be31946448187210b07647c8508380aa1a7c65f8c8b18ce02b420f818703b2420604f8f910dee161c83dc8150c5a1d4483d5075848213ac83a507f870641f62478108a0eb41d436b507b8c5e094283cc211023d41d627586a10d3e41d41f583ef07e20cac46f9077848231ea46fc075015a0e9c46f5075848231e2839c6fb0dce018a838ccd3092e3062837cc19195602fc1678120a0db00240304c978d7a325a835c6a118e631fc64186bd11c51c06380809ea0a30b3c34f86a320a141a666984eb1ee1419e35e83009ee31a8434f8f70a0cb1a8434f8c9f194e3d1c2758ca0a0c71b5c2758c7ea0c3125c07f476d9f3e1a843519061157e048405f876ca0c340ac1678c0b18fe1af424b852ea0bf1af4182505d87e20faa82dc3f10881416602a80fe98971a5c6258c3487c3177c1f05057891e415605f80fea0a71b9c3d850518bbe1ae4565504f859e005400b812107b207f2826c1f1075a3f7e02a8fdea0971b7c1c34faf9f5e32f42118cc6a0931bdc04f50478d4a19127bfcf7f013d41167cf8c21030e3e427e7c6a10d3e10942148fce9eff3dfc1285043859e2ada7e9cfd3198540de2c89036a083177c55d4f919f22070a81fcc190d42198432c869f0d4607f456187430b5a205c7a386f91826109c04f4ca98b1632a281ec1d919230784648503b80aa074c017805ea0730b3c17f4c978bbe330a5f9c02b005a2f6c64b8bf297df1a8434f8beea06f0e841c250358a82111a7d0c0551f9a1f6c39e81c10026001c7d04fcd80aa1bac38a8fcc9ee710b47b94fbf9f7e071a819c8010ef940c60f08ca89f63027c7d8817ca05f321414e8c0c8db7006404f86db0da51d2637f81f90fb61d22815d02b186940b62508108a0570b3c641478990221e22814c18b045d1e663c08798a0371f6c3904ff7831606c27d5c6f9013d3e4e11d863c984b00b402a80a9026e01845cac70501b1))) (q (q (ReplayFast.packedGroup 6 0x423411e81bb07021a943209081074e01d402a86a10d3e027c37b86f9102a205c3d6879d2122253c63986372062110c82e8ca0a1230194846823d00ea015404f86f9102e1d0c38d86f7102a1b8c0dd83810d4a190484083a721220b3c84450918d42320c31b8b710d7a14d463f508d87021a94032864106f606ec03a80550cc219642d6908d013e05ac4a79093190942361bd86590cc216b43528641074e1a8437b86fb102a204437187930e721db42478539211a4244849c63720a94246247805518de41c40ec8063000e070414a810ca11b0dec32c86610b5a1a846428c5b1926323c35e859116d5019612382450d420194534c5351f7d01961d3807500aa423404f86f70df2205440b86e30e361d0c534907d059e31840ec8064a0fb0e043528645211129a603a80550702027c37d88110f261be440b871b03ea06ec5348121016a005405f838320fa3032846d08d074e09047f4c07500aa027c37b88150ea21a7c62c81d91fd2420a846c381048231c25b6cca10bbe2db2844c1bb00ea015435086a302422af4002801300c6092c0fc50818d421a7c3518a6919262aec55f90678c262af282dcc8f092e303282ac6a10d3e2dc45b6861916d141061678984870308dc1c0503d8d421a8c16786bd157d40de247805518ee12ac82a8c0a99771a8434f86a3197631fc6698f47059e4104661503186620f827dfc16b02da329a64bc05500c90e0611c8380930f3efc04f43818702261c6514a1f929e318435086610cb21a7c351837b0b2216b45b38ab916d6184c11a8b6918e609540fb8a1e930f3e341c08c69070208ec0dd86a10d3e1a8c4c38f47199a33441678abb192e2afa7f5c6610cb20cac2d28396930f06ec35086610cb21a8c2d69089130e164455c8b6b059e1af481b498783761a843518cd3130e0b3c35d8abe994b1e4464dc8170f390e067c683808edb01541d38fea870306ec03a80550d421a7c1c08c7d0eda329c6308c9f02da3d1c650823b129e027c37b86f90df6205440b88110dc61e743889081065600548188399077a0e3c652848f094603fc6074c7d8d421a7c20f841b1fa51db61c081bb0d421a8c11d90890eda31ac63786bd157e0b3c82d476d8d3e1a847a3807502d6015404f86f9102e1e740dd86a30eda0ef463e8c9b059e2afc81e816b00ea06ec37c88170e360b3c09080b520de333c82bc4a30211326e37e88010fb21be440b879d02d606ec03a9057130d31f61cc807502d6015404f86fb10221ce437c88170e3606ec350832b002a005c1c881210b0e072417d88e28edb1a7c3508f470df2205c3ce871b0dee2054371816b037601d402a86a30eda31f41678abf0242001403181dd193640f61f09066993740f418f8c9a98fb1a8437e88010fb21be440b879d02d606ec03a8987206e1af42958ae50a7608d436b8c7d07b60f0c1f98c74a1131a843518cbb197a1af455f82cf046a31da841c055013e1bdc40a86e300c6001c7c8508187c241b611a8c72a0630154004903100c5419e35e8cc2a0af40dc35e852b086e0f6c11a86d6a06f08d463f452f8d7a14ba3b6c6f7102a1b8c81b4381837601d402a86a10cc2196434f837b083a0e9c11d85ad0702329c630894f02da164404f8b6b16ce1bdc37d8613102a20443d68793088e14847f5438184760e9c20e81bb00ea044402a86a10d3e05ac04f86f90df61bf440b881110021c6c3c987d91fd6123c1c083ef004608d4084876c87031bec40887930df2205c3ce865906f619842d6841d037601d41c0908320ae40142c883e120b708d462c50578df620443c9841d037619641bd86610b5a0e04841904d98de410e2c68cd487031a8419883811986331c35e8b6aa07b06ec35086a319a631244c38541208540de02a906c9fd70dec1c1838706560cc47d09005198d3f7e02a8fde9eff1a9432086610cb21a7c6328c890b5a076431b8f7e9f83027c7e080fe9fbf018400483829f431a8434f83ee9eff27444eb861913bd273e4e789d10c262752562c6a31fd62b120ddcf8d0375334611a8c7a995b10841228f7099570ecc2204c8780ca318e807817c988f3ff460a4c4380aa161c81e8f90860305ac03a8300986f01543508c651faa302482b8538959b0834107824c959301548178103181926261988055013e1bec40887930d4216447e48388930f08d46414527853a3e82180c0bf053a40620ddc6a10cc2196434f86a3195a0c0466981bb1e8e32ec64389891592329c2938161022e311c18b8315191e090c61b8c6b0b5a16444c3452799a6149c215807500aa061c11c859118c63e42564c98900ea05ac1678cd30d3e1a847a38cbb0856310c6478cab19921a9434f86a30c6e19045668619159132ae8268cd098871a7c3508f471886334c65d842b00aa027c37d88110f261ce411b8cd3197610ac02a8c6b030e16440e48387052a0a74247810d182d321e656830119a61a7c35081bb1e8e32ec215807518fe08f46358591195608fc653816b190d32ae1808c7f015608d46474c87847a31ac621869f0d423d1c65d82351fbe318e0ec8c8e98871a7c3508f4719760e9c66441bb860206ec4c4c0ad1991237e6358cd30cc2196434f86a3197616b4311c591158506ee656830119a6330c2138623194e08fc63f85df0376149e1218c6a837732b41808cd3047e31fc03a81110d3e) (ReplayFast.packedGroup 6 0x29ec07e81f70e2627dc40082550e762abc30881c893671a843518133016a3e3c032869700aa01e421385df18b2302c14e80fd0e26200437e809f0152028461d8fbb17b9187e03286df0d421a8c09980b51f1e01546418cd314d201dc7b9871310021bf430f809e8edb08d45b441bb8d4214d432c823b0cc20dec2d6806500aa1a8434f86df03760f4c1f7802306560cd47b68c29186a30c47ff83a108561af41c2883d0f26204437d879d013d06ee32c823b0cc20dec2d680650d2e19943318faf03762b247c782b7097608d44c280770eda177c8028cc318261af455f476d8d421a8c09980b51f1e019436f8c1920e231bc14e90190c3f02a405089b2837708ec1bd8faf00ca1b7c34b80550d42199432c86a3015a06ec7c78133056e02d411a89850c3e01dc04f86fb10221e4c388876d14d2125c7d341bb815a0dec7d78065186a307c616859103752da60328c4a96cf01dc80c4ac980ca30ba55fc49716b5261632c866106f616b463f89b1130929a602a8c19136a31ba51ac16f1832304c4dcc5df181526d614e80fc936731247dd8be88c3f019436f837b0cb219842d6805519a631fc6358c1700ee16440c3829d0c3e2aaa4d8cc830b2231624c2cc8318b2302c35e829d1555225e2c68c328f3b019405480a1015a31145f28fbb185d1dc67db86e28dbf05bc0b98c171f1e30c20ddc05500f21b7c7f1406580ca02ac0568c8d0376019405680a9211d14ae630894f0d42198432c869f0b5a327c2c88b668377019405680ab191a328c66882cf03761a84351889680cb019429543df991610946474065848e01942954381842627f2032c771070201940dd86a10cca196434f86a3194609141678c6907be32e47a38cbf084a311c7fe829d056e29d21efc38100ca10a41ef47718f3a14aa37fc6a10d3e3f4a295c3811ee601941efcf8d19910e061c081bb0ee20f7c37f8113048626d4295805500ba1a8433086590d3e1a8c4c289b9136618640fb85df0c2626c47a08f470b5926d61ef8065047e31ea37fc24707bf019465183df0dfe01941c081bb059e1a8c3508abf0d3e2aec352864120ce33321efc3df047a019463d46ff848a0f7e03289b50ee201d402a83df013e1bdc37c86fb102a205c40887510e361ce451a86ff194606ec03286a10d3e1a8c1678abb201a29a48118c6e94d301944da807503760b3c09080b50d461a8455f805503b23e2c7eb8295204e041c83746ff80ca328c51a8065136a01d402a83df013e1bec4088711070206ec3528a6918de30dc37f8c6a94d301944da807500aa0f7c3b883810376076435086a50d3e31ec3208ccd14d2161c7fc905494d3027c37b88150ea21a7c3518f9103022b3251ac06507be0e040dd86590cc20dec2d686a10d4a1a7c6348641199a16447f88b68936b05ac65143df8f3a1dc403281bb0d421a8c63483df19451e7603290768ee301941c08c8c8dff1af431f86a10d3e2dbc330865916e218442d28b6a80cb019420e8f8d18f90f7e0ec9040823b1a8434f8a3480cb0e040dd86a10d4a047432083df0486044c0328637136a14ae0f681d90ee2317a032c065070204741ef824302263dfc62d852b047e31c2295c69f0d423d1c64581bb0bbe32444d943df87021a9408e864100ca06ec03a80550d421a8c29583df047a2db40b5809f0df6204438886ff0c6e29a455e8cbb059e40dc29c46ff823a0f7c11e807500aa06ec03283810d4a19042958b6d02d6027c37c88170f3a1d0c38d86f7102a1b8c08886a10d462b221efc52b07021a9408e864100ca06ec35086ff196a05ac0b483df1f7d32d608e852b07021a943208065037601d402a869f0d4632d44a78c6116da18dc84981d90b0e40047c8820f198132d608e807500aa027c37d88110e221bdc40a87510a560e04352864100ca06ec65a863714d209440ec8c3718d532d608e807500aa027c37b88150dc606ec03283810d4a190429586ff1ee231bc0ec8fe900c60e641de83b3199e32d4199838f091e128c1808c189fd301d402a809f0df2205c3ce871b037600a4004800500560f6c08d8fe917d20fc409a820f012d2db6350869f129e327c63986371e8e2db27f4c075190301540ec8f8295933dc4641902b209e41f455e843907b529a635086370d7a2dc237fc6610cb232f42d690928a570e04352811d0c8201940dd807500aa1a8434f8c851912324c840816b1e8e08f4645809f18b61bec40887110dfe323c35e8a690a551bfe35085390956123c564452b82d601d402a809f0dfe1f6c40186fd10021f6437c88170f3a04740dd852f0d7a123c295862508763fac1ed4a6996de18445b8411d848e091403286a1023a05ac0b48fbf193e0f7e79e8c0e823b01945348381037601d402a86a10d3e320464f8c611e8e09040ec8ca118e6027c0c386f91886205c316871b0f3a18bc800820f042608445f08c4f0092024c04783f1026a0f7c0fb811c99030e04352864500ea01540328a69013e1be440b879d0e861c6c37b88150dc60e040dd86a10d3e1a8c3168c81059e42240908abd002a004c21c8c4307b64072640ca6904823fa41df8c8094d30e0403a86a50d3e32140b58241048a31c462d8187188619143164065870206ec35086610cb21a9434f837b00ca19045348243022616b4849905518b616447f8cff116cd29a63508a6900ca)) (q (ReplayFast.packedGroup 6 0x1a7c351873505fa047434f86a11e8e03f40328055183e30ac61181d904aa044c2158591047e411217ec0fd048603f417e861504722afa30ac0ab015203f4032889118350bf607e823f05fa047407e80650d2e015402e86a30dee044c1ef842b084e407c30d86150c3a1b5c0ec898d03ee3d0237bc24701f90bf607e823f05fa01dc03c8c7885fb019434b811d01fa06ec11f824707be044c02a809f0dee20543718aaf0bbe421c63341bb81fa08fc1238b68823b08e407ec0650d421a7c351811d184e04cc0118a6900ca047434b80fd18c208f463985df048a253a07ec07900ca04748088c270d421a8c09980c317f63eb409a80fd157e32646428c390dca205c37881bb02c630fc6518fbb17c20fd404241bb81fa047464280652022309c35086a30266030c5fd8abf18721b8c40a870d0dee01e405a8055013e03fc212848f0a72329a08ec0fd00ca1a840dd811d047a09145b5869f0d423d1c03286a30eda1a7c35086a305fa1cd43c748978c6e110a3c7c06500aa1a846118c051f3e30d4055842b013e1bec40887931f420cac19a8c2907420e0c24784970a7230c217ec06500aa3e3c6118f9f186a02ac215809f0df620443c98fa100460cac19a8c29074241fa08ecb6d01fa1a7c35081bb1e8e0f4c03282fd023a30ac63280ab1f1e076460b42fd81fa06ec34f86a10d460bf439ac1330c3f008c1f742fd84aa0f4c0328055186a308c60f8fff085602ac0ec8fa1066a30a41d090830dba003c0e142558d3e1a847a3806500aa09047d08023066a3db46148c231856307c6108031074202ac0ec80630dc6205439a88971fad06ee03286970376095411e8b691f1e28d40dd8255047a2da435086a30266030c05a802301fa2afc7c782fd00aa187c65b8c1317fe31e401680770f1e027c6568cbe8f1f015437b86fb102a204437187111309187e0dd8255047a2da435086a30266030c05a802301fa2afc7c780650d2e0f7c17e805500f2187c3c7809e8c3f019434b823d0da6015437b86fb102a204437187110c3e177c63b8bf5005a261603080ff073220d6247838e8c3f1bdc40a86e300aa300c016805f03e2335212ac2fd037603f435386a50c3e3e3c12a816f02ca303460c8c13180e3eec3208c15082a2f4c31b8fd084ab03f40dd82fd0c3e2afc7c7825516de047212ac1bb01fa0bf430f8255106a1e3e213878e906b36f410780790d421a8c09980b51f5a04d455f8f8f00aa027c37b86fb102a204437786e30e22261441a8bf301062f6c02f821f17d920d603c8834930b015460689b518b5095635086a3026602d47c789b304a9187e0328c3516d2308c6168c2b183e01e4213861f02de1b7c7ea8c048c3f02ac02a809f0dee2054371875103b202ac34f86a30c3e0084566461f80ca015481d805f183a00a4018818b004e0ccc61442fd837603f4032869705fa08f45b48f8f157e28d4350853516d21a843518133016a3e3c1bd8faf00ca1a5c02a861f00f2027c37d88110e221b4c4c285df20e203fa4c2c05520c231fa369c9b91831187e02a8c791826330c03b84971f810f7e6458c710bbe324a17ecb6d0d4214d40dd80fd05fa3e3c55f86a10d4604cc05a837b1f5e0154369809f0df620443888ac9037603f417e8f8f0da61a843518133016a199432c82b7157e0dec7d783df0c3e36f441ac20f19011b4e331865906f612ec33085ad00f2331c6098cc3200a125c41a461f991640bc606905b00f240621efc2fd1f1e2afc1bd8faf00aa1b4c4c2861f191601dc0c3900521090bf61bd86590cc216b47d780650d4a30d46118c2d183e16441ef8641185e2b1431b82fd173d0f7e2c8807900ca308c0ec80ab131230c435e89d4837709145b686a10a6a03f40dd8be5157e090402a83df18b631645f98c6b00ee2fbc04f8c6d0dee07c47d443df81fa06ec5f28f8f157e1a843518133048202d401183df03b22fdc6198beb0a4e304a619c69f208e18b260bc52718212fae0c3807700aa161c6218fd7084a1cf460b87db053a3f321efc0fd191632248178c0d07be01e480c8beb091e0e5a5fbc52718152fae63883df030e310a5f2c0650d42308c6168c2b183e02ac0ec8be50a7212ac602816f0a4d2f9603282411842061c03c8c2303b202ac02a869f0dbe30c47e7809f188641ea0ddc24503763e3c5b680fd157e09043698c8b16df319c60981d90a4d2db603286a116d714d436f4abf815202ac61e90748da70cc421180790d421a8c09980b51f1e015404f86f70df21bec40a881710221b8c36987110e722abc55f8ac99812405407f4abf8d421a8c09980c3016a3e3c02a8187003200b45fb8beb03b20a747c54aaf8d421a8c09980c318e22fd461c8c5883770194616824501fa019461186a10a6a019460f80790dbe30c46588c3281fb019434b86a10d3e1a8c11d80fd184e253c09980230376177c534c3ef194106ee83680fd846e0194350869f0d4606ec07e8f470edb0fbc6158023026503f60dd823b00ca1a5c02a86a10cca1964351876d1f1e04cc15b80b5046a03f429c848f04aa29a42ef8c671826061c14e81010e26200439d8cc5039129a67c78c79181605bc4d9425580aa30646418c6f02de0a74534871310021cec7c581e119a903f611a86a10d4604cc05a8f8f00ca1a5c02a86df0c3e26cc36b86ff18ce304c0c386bd053a) (ReplayFast.packedGroup 6 0x91403e411380ca2ee45e186a5179a190408943d7813e01f411e8065176e31e463886a90d4e1a947cb80670456010401f8fe7008a2fd45ee8c5518ea0e0620b813b07ee245a17ec02506ed09560c481b483770e947ee40fd808a019a04fc23700fb3e3404f8c2d00f201f460f8c270dbe308c02c8c311f9e01945d78f97183a073c0dd8f7917a9027e03e809f19421a8429a8c61194e13ac6428065177a3e5c62781cf01fa321462786a90d421a94639822b0422257a08ec04300d5027e7c6809e8227019434f86a3176e2f1416785df200d03f634f86a31f2e0bf4033409f822601f40b5807500ca027c5e18c671916330c7cb80591ee6314c0e781bb1ef22f8a04fc07d02260194350811d070203f45da8c6b09d61af441b8f79013d03f61c08059013e3de40328c4117921af435088e2813f109c12a816b00ea1aa4352869f0d46027c7cb823301fa08320ddc217014a3e0a04fc06518822f2481086bd013e1bf4400877d0fb20c0c2978295091e04340dd438184aa05ac03a8065179a334c7cb8f7307023de45f4438198ae029410b838084ab019434f86a317723e5c12a82fd803a00fc118820c84ab01940338bb8823b044c332865904aa047415b8f7903750476089807d07ae0bf408e43d780ca0f6212ac07d07ae019412a83d985fa2eda1ebc06505fa2ee21c0cc6f18ae01640e78f8283f30b3c03a874320a207e41098be88227090403e816b00ea01940898bc318ce31e402c8187059e3de463c8c8b00ca2f0c35486a70d4a1a8c1178be3042602940fc8743102e1be404f8cbf082a10744fd8cb7085e0fe44fc83c5195d0956167807d02d601d435486a10d4a1a7c351822f0702095410980a513fa20c44ff84eb07ae31ac04f81870e910e0603286a10d4631041c08ba8822701f40898f8d05f90c0620d901285fb3de435486a70d421a94351822f082a0bf4167825506023234664821309d627f212ac6a90d4a08bc35086a317be2f9c275825513f90c0635086a307ea27ec55a821309d6323a17ec6a90d4a08bc3508c7117ba31fc63d84eb07ea281412acf9718a9044e0b5807500ca2ed45e28bb717720164059841b059e061c04f86f9102e1c6c3a181f9041e084c1088ba9176601240898f871756023c05c81350231044e16786a10a6a044a0ddc0650d422ed45d68bcd18822f2414e81ba822f08d45db411380ca1a843518c4117922f145d88541156d01f611a807c81fb0074033407d8cc2196434f86a300fa08ec625816b02d23efc6508c6118e6253c6078fd50bbe16b464f852b0b22045c561407d9f3e1a84332865901fa0adc11d8c4b0226095403e8ca118c2253c60785df06020a6c64a831f0a6a0dec83282fc860302fc0c3805906f61a8434f8a9320ca14e424781050e26200439d8ca9039101f63328659056e1a8434f86a3059e01f46338c13198e01640c380bf053a29ec53c86bd0c32330c0e485390e7a123c3ed8715020901f63328659056e01f430e829d20a2306203ec2cf0d421a7c351883314ea29e41eb84eb0da6177c1ec80bf18de334c0c38539091e0c0408287130e22200440886d90e8e1c7400c81f9023200a403e820f026a023c5f44255822608ec625865900ca198434f86a30b5a09545de8ca118c2327c4a785910bbe0f7c29542558cb208ec33085ad0226312c33280fd056e1a8c167825518ce304c6639005053a29da12ac1130476312c332865901fa0adc7cf82cf0c36095432c86610b5a188c6048299063e317a311c69f0d460a746088c190da6188a30dc2cf04aa186c30ed05118dd186e7ec8187053a30446038c1518321b4c2c880b1207d095632c86610b5a1a7c3518a7914ee177c63790431979044e11d8c4b0cca196407e82b718e631646058c83053a044c1bd8f8d0d4231fc83181bb8d7a2a52089cc830cc2196463b85ad13621ae455540fd81fa08ec625811d022603f411d8c4b03763f541bd8255194241944a785df05fb329c61f86a10d3e328c2a08b5e84ab3f541bd8c4b059e095482882fd0dfd09567ea837b20d2095466941138cca196408941bb8cb219842d6811d0d3e1a8c0dd8ca118c2327c4a78a1f0b22177c1efcac3022a252c7f3806683771a8416781bb198e32cc35e8535198506ee3508535059e1a7c35181bb0bbe2b2c35e88de8377196433085ad197a334c27581ba84ab095466642fd8d7a2b0212ac6a10d460b3c81e8ab70a8231220ddc6a10d460b3c81e904d1571047603286a10cc2196434f86a3176a2ef45e18bcd059e177c55d8c411faa16b43118bc082270c7c1578967020d03f607e8065176e019c7f3817e81fb31e411d8c83084e316402c8065176e30847cf8c3b01fa027c0518f7917b903f6641842718b2016435086fb10221e4c07e8fd50a7231dc247833113620e2207ecc7f09d641aa038c04500e1019607e82430d421a7c35181bb0e6a03f40328113047e3082089c11d00ca308c60f81d90d3e1a840dd8f4718560f4c12a809d013203f402a86f702263ffc7eb86dd074e30ba0ddc0fd047e1a8435181bb0266006c0108f8f023a03f403286970dee044c1ef82fd1f761b5408f8c55036209e430d85df04262f8a30dc6a10d4604cc05a8fad026a2f5c08e825501322fd4557802d17291856400870885fb0954032869710c2177c415425581fa1e7412182fd0d42)))) (q (q (q (ReplayFast.packedGroup 6 0x18fa5b7c54f0bc913ce22784f28e470ff43d3872296db01643cb8fdb1ef63f8400781c296d701e421387d896d3006c0d84b5f8a1e1422566c33307860e3a565c04b01212b26145804d036d2b16564816915892b265648dff02e238a2564c16f02d605cc7004ac582da05ac70a4ac3a0061e42560c3850ee2018a55fcf7d0ddd2aee2ae85ee957300c41d08385156f1dc40304ab5807e0242557c051036a06cc01280e906ed2a5631885890c412a4e0b7829d1f8929ee0618145025529e60d982f514ef06cc0da8269051d29d619984ab071d14ae2b2852a94d3123c52ac4e90a65031601180c5018e0e5c2cac5950b3619b251ac5150d69287e14e8748940b0cfc19e866c93ff0bd414649fd9f32070a18ec31d0d6927ee132828c93f30f1c03549bf883e1f624dcc3190d6926d601583b307f201844d9c939010926c62fe85f4931b155c2be498989b2115c7b54987865a0e0a4c2c05106e5257e2c3839092ab0424011838e929f1e9c1fd491785560aa433649158b1618cc31048df877a151c64b900f02f108b611687469123027c08d488b87f20212442c54702f1006607f8f33003121862bd86b4906f0ccc1b94833804a0dd2418c66f0d6920ae24b810490431f647da481f8fb2422a40dc46d01b506360c681b0902f1284086481586660e5a409c5130d69204637380628edf18dc12842c1865a0e12116c73b0ede0b02114c22d0d6208a23a9c75303f51f163e2864c901f2954030424d8dd61d64126415582aa055c35a480d86720cdc33642278092089c206809290171da43ae480982120ad634682ae855b0ab432f82b48ac701542b1480780b23e42402c059130d1b7602d86dc83f301640fc4803815a32aa400c41f20690f8603c83e08ffb01e4818452f885a14ba3fbc0b918491fce03989be8fe31a8c7a847ef82c641623f6c07312a901960328c408fd7013441047e5877a3ce23f1c0651e4d018e02a806280bf015402f406180aa018208cc0750231070602c81c0810f01cc04341fb80ee07ea08dc0750235048603a8120870b016c1c2408380e6020a1eec07907b90e0e02d83828713016c1c4438780b60e1a0e2c0590389072602c81c8838701640e141c780b2071a082c057020903fe02b80fe8203015c080410380ae040a1edc07907b50216039808483fb01dc0fe43d98cde0f623efc81310151f0e40987c28fbb204c3f147db90221fb23e4c8110f911c1e40887068fb3205482446cf902a1b3a3cdc8150ff91e0e40a879a8ecf1e0c3b3474f8f061d3a393c7830e4d1f563ef87d48f8b1f7c3e247bf8fbe1efa3d4c7df0f511c963ef87248f9b201c3fb47cb900e1faa3d3c8070f4d1ede40387e48db3206c36c47a190361fca3c0c78110091e763c087f08f271e043ee478f8f021f323c6c7810f6d1e1e3c0878c8eff1f6c401477d8fb61fba3bdc8010fb11de640087ca8edf20043b7472f90021cba3b6c8170f0d1cce40b87328d9b207c366464d901e19323a6c80d0c991b66404864c80331b6400c46cf8d9e00623a4c2cf02d60bfa3a3c0591f15186e0b0861a8e87181c796469b8cde1a6a2bfc6710afd0a4633a82908be31a7c2f842dd8d460b72243c673090d141635085048beb1a7c2fa45078d42141a284c6a10a11140e35085028afb19c42be45858ce216122c0c6710b01160e3388582891b19cc24644898ce61222242c6730909122e339848a8be71a7c2f945f78d3e17da2f7c69f0bdd0a3e33a828e852719d4149428d8cea0a3234cc66f0d310b8e35182e285bf1a8c16f42db8d460b6a285c6a10a15045e1e981168e7b01947dc47398d063d7239ac6751e611c7619d838e8e370114795471980ca2f32389c06517911c460328bc68e1b01945e2470980ca2f0a37fc06517811bf60328bbe8df701945dd46f980ca2ee237bc065176d1bc60328bb48dbf01945d946d780ca2ec2369c06517591a5e0328baa8d2b01945d4465180ca2eba311c065177918760328bca8c3701d405c81370231158e2a383bd190d14ae2b18026885f17f435a4417900e1d321efc6070d690f6626e86850d290f5e1078f8687031ca40be43058a6a14dc22f850886031f6c3bf42cb80b205ac81c81311f150ade80d873c83f305ac1678f8b060a04c639c88110ef5045e11c807c82271e043d0409f902a1c6203ec09f00fa019435086a3022604cc00d806717862ef403c8fad028a04d47dd8f8f00ca2ee45d6902117522eac02b816f0066045c04186f1102e1be41808bc4822f019410782131b7a2eda089c6a9064a027e11b86a10d4601f404f813300363e3c3328659056e019408980671779044e35086a30266006c7dd811105a63e3c03380650d4e1a843528bb517862eb414e888b07aa1054442409f80fa3e3c3328659056e027c35486a70d421a8c0338f7900360104098409f82220b4c0328bc304762f342ef811680fb027c03e823d048a312a04fc09f00fa08dc6428065177a08f46398ca10d521a9c3528f9700ce313c1158041007e3f9c022821117f62f841c08c9c813f044c1eb82cf00fa08f404f816b0d52194433286a50d460c847cb806f00ce08ac00e8041007e3f9c14883d905960a5481c8779102e07e46458bff17c6315409d891483f341446498c57030a07e2165c6510cc2196416581cd0d2a0f1c2d14113813e01f411e811307b3) (ReplayFast.packedGroup 6 0x8d47b94bcd979a17927ccc2bd185506b61b681ad0b053e463ef87f494db29b436186c714e13e363378f3a97072e1c3618b829f17035c4234f87998a11d27bfc68509c13dce120863e94db29bc3608a6c9ee3030c07a4adf8996133425f8ade9ea3132c25f88a49e872d043608b4292871b044a14cc38d82298a46fc0ad11bd158e056856281bb00ec06e4c85815a321261cc5bf18711dbe059876e981b01646064a95815205e2098c16f026114b620f852c810f10ac54a4035806a021a399c1dd0e6532a61d68ca8995f330c6574c6f82da31ba445c0a711153d063018644936b029c4da480181622002726c0af04a11ff621187fc8a5f05cc29747f380561fca151c50d1c9906460c882a29227106c4894c438bfe310a79cc0c920ad2ebe2888bae9c3b099c70e4f318c0a17e43018f2d81263cae00f83e89e4f049c78fc5050cd60b82754c49d15993a1e10c83ff0e9e1eaa726c12718f938a626c84849c43121432e8f5c9c3b0b9c16d4be38b6a2f8a06ec46d01b90a8e15181cc99a706240e64ac18aae17ec2bf46dd95821b7260bc18703912bf61a78c0895f7334c60b8e208b9f17142e74af7874e32ca309c61315f6184457e46138c2e184c57b4cbd995a3d0a3f2ccad1ad61f946b74cad997a32b270ac5cf15e617444c945cf8ba6173c4e5498f869e0d344c7490d80562432703cfa3020538060c581b498fb11642824c038cda203448dc561004d244e19783f307b524360508c0300bd242e27f85348bb70bcc2ed49099212242c48981a11235242e0ce819f12452426484890d0346242a634c01f066a31a41328c7c9bff012c0474dbd8b22070a6cfc5130915366e0a380909b33113c2374d3389fe04b2672c1b10b0533561d08ef699a704f409b8d9a99a33b7476a85df1d51333e0b8849701fd33365e08372996732cc1d983b91e053326287841499530e9465444bb8d1212ea043c217010d32ce6598ee6998f180462347938a521e4c38b4cc58f821d9c1414caf995e3ba41e08eec995f0edc6574cc387420eb41d58efa9983061c4034cbf985a15d265ec3ab075a0e9c7864cb19962356a65dc16302f932e683c86f6996f045c3844cb59ac60fdc6724cb3877e3bb2658cd53073e35ba657c3b91e0932b665683bd077e3c12656ceff07823c0a655c7951fb63ccc7f0800d01fd32a61cf8d50991315542bf45ab99123492187c30f0d69169e2d5865b0b4d329e0b18e1c99470cc41ed4c1182d23042650c1a30ae9327e30185f907d12b0600b8007158132763b0827a993318042be4c95806201841a9876d0dc9324e177825906512b0e561808499231a1c16387ce991f182435a4ab9865a2ae2646c76d06a104160e48fa30209322e178817e9913073c6994c8783b634325e2c2e70d691e466f98ced03c23782399c1d903a639322edc60903562f1414641c58aaa16a20d2c1830f221e5c3998f7b0efa06940e282bd0bb532163748795074e3f7a36ec6dd0385320e17482dc99030cb41ce838298ff060c0e14c7d81e603b428a8484902320443d84c7b807e01aa63cc01f004a3c642444c77880a31d619a83e698e702e409d811a98e30bac78f4c6f89d60482636c17320bd31ae18a831b05b531a623083430cd9319e27f8f4a98cb013c1ba837709020f3a630c5eb18b70d0c1f44c598f9a1f4a5f3c7a10eb9230e1728be6909321e442480d71185315e35182e50d693156346866c989f137c7b54c4b8a9e15b2624c64708d615ca623c5550af931163d487e6979715fc2be80511795310e2ab82010be1310617b860b011a08ba61fc35906ce009a61ec04b012d30ee7348e790bbe3a0a61cc2bf037e3a024fec9fd00c530de176828c986b1a0c3e74c339d7e385414d8e868d9b1f643664c318d0a1f3a617c6010d6930b63db87629857097413e4c2989b6309e3428f5c984b11c4611c27d18431d9c3e047758f9a1dd260fc7b70ad92f8e0cf8be2976f19d45db44ef8a3a13ba3f6c02b00c224e43f64c1b8d0a1a6260cc13d026e366260bc13b1b3d30561dc81eb0ad6264a4cdc04b012526464d3899b069626420cac195032e19b2609c077202d304605f8bf6981f0fa41f7850f17b930360b98fe08a5b14ec2964c0b843a024a0f6c1ed1a66077473841ed83de075c0f68d24975f117c5d74c098a9e15ca55bcab70705301e01583f50109301602680f2823305a405f8118980724e4041481b8076206a5ffcf471e9617f42f84705876e11b4382806097f702dc05f8d788e0b1c1406d4bf780ae3f025fac051004d2fce2af83038d1619b2098c187053a0724098830297df10ac2c4838497db03240874beb893a0e525f4c22501252f9e183826d05b52f9673e82991c0d2f8e2a6856e97c3113425f847097bf15347fd4bdd88be141207bc0c3025503c607b801b01e12f6e22c8f6a97af11642424bd58bf21ad241ec33b072120e641e86c510712f4e32c8f5c979b1f743fa4bb18c0219121bccbb107fd0dc61b8801f06f12f2e19a837297933d745e3c65b0afd2f16334858297871e9c1ff4bc18a1a11642434bbf88b2122a5dec45709112eee333857f0afa014419b83729773115c2434bb785da1ad25dac2ed051d2ece2888bae97631e843d14baf824e14125d6c55b004d2eae2ad8559004d050606b81409753081416d4b9f8f4e1f4a5cac7cf0626)) (q (ReplayFast.packedGroup 6 0x1a8c1e989310e461b1446182e51672153c4a481a3160a0204538883109f62a24170825d0cbe1da43a587f504361784124860f0c811da63b0827b0e4b0ae43e74723919601fe07a84dd00fe24f47d183431f4603d426e807f0d9a0f4c27c89210ff2153c0d18afd0fc21e847a185e08c9f1adc2f044f9923e1b1448c44dd8a220bac793407f9f460d0c7d180f500fe1afc06b83d3146e114404084dd0d8a230c5bb81a3069e0ffc3d28a9b0ec21c8a26ec0d7172e0d3c46187a888a328e43628a2480ff3e8c1a1807e87fb28f43628a2685430664644407f9286035c07a8fe91f460f4c4d0807f05421b141fe86b309f213ec16f82e105f2096c32f866904da114404089e7152e19ec26e827d0ec61d743e6876912ea0a7c5ba81bd0b51137615d89ba88a31b1458b8a4b15022fe42a781a30cf61d8c3ae86d90f6e11346048b09069a137456743fd9f4603d44a182a100fe0f4c4d080d70d460ff404089e705ca20c452d43fd81ea3fa435183d307fa153c0d188c305ca315c418864f0ca62a1412e82810ec61f344ba85e1127e2c8a1fec6a314162c72150c07f07a63e8c07a89431342035c7f482a10d6613e427d82e104b609b4228808113ce2dec552896104fa1d8c3b287a70e4a050e1fe85490285258615d89cc88a32cac58f8b1916f2068c3b187650f6e1efc6048be1069a2c2c26e8ad4854301fc1e98fa301ea250c4d082a10102279c3d58b9a85431eac595407f87a63e8c07a894301ae27ac03f86b309f60b8412d826d05421b1451089ef08a209f43b187b715fa1a460d0896088a30aec4b042a1945e28a44fb834f027e09f43b187650f4e1efc348413f857625b203fcfa301ea250c1e989a113d6035c3518a07142a153c1a7814100e601fc46182e518ae20c44fa8f1f0cae097433d811105b60be44b5827d0ec61d743b287a70f9a1da436c872507f61784150844d08a204fc210816317ed25ae15d896a942b1a8c5168a0b85ca20c2503cfa3147a1eae3378c568283035c1ff87a50f561eec39384730282112c088850493d7282c3628a069343035c36486c10ada26840408b7b13cf068c1a78c4493432c7c461854f03462de43b187b70adf15bc2e589a08adb1b0406b8a2f1416230c2a7834f13ee3e643b187650f6e1efc2b649439f460d0c4a149758aa218642f0494381ea3e8c1e9893512861acc27d82df05c2197c530877312b2153c1a789e501020ffc3d187a10bc2183c5ca4943926a3e8c35183d305ca20c45328a4913d60d3c04083ff0f4a1f7457e819f12e924fe30785a2926b1b24661453f9ff63cac7968ffc8433195435a40f581ea086429f87fb926a1b14499421981ea3e8c1a1893f04321d3e5a486c5167908660fa83d312862dbc3fd874f1292068c10c8081160e1b145824949942a1b145074943968a1b1459c493f81ea24c652886c5149903d67d1834303ea0f4c07a853f126224f64a986c5127d24c629f87f916de1fd43ee8921125b242457e492192621b1449647f992921b1449e46cd924e1b14490453f8a22049c62b86550a090de6364894281eb3e8c7fd83431e563cb40fa8fe907a604d407a837913ce035c36687f909f614fc4f18a37069e1ea43628a250346020474347a994721ea40408bc30ec528de58986c5164d1fe617286a31062315c51b8a4516491ea651c8b0f15591b3606b81f50c5e0f4c36684fb13c614fc5b787f50ff21d843ee87bb0f522fe41a78afd07f611d40d081a30a8a25825fccb790d8a2a045878a0696f3282c5438b0f83461c8e12e82808d772c5c3628b2a8a7f0f4c525853f0d8a28840408d930d760c246c3453f96f628bc0408d930a8614fc391814294b72e6c3628b7894972c3c3628b1e8d9b07d462b8a4b0caa2ff46008bcf16de141402d842900e61fec08882d70e4e04fc5fc85430146059c35d86cc94970b94351883118ae28b458e8a4581022f3a4f3c9e70d7f1afc53549e787a61dcc5b787f90f5225641a783ff010227964f686c513c9256652586c514891dce53386c514b50de60fa83d306f225643b949e385ca09b418382dc92b307d436486c116f62dbc3fa87dd14522c6443ec1a315f90de643e89590d82292c5338081069e0de45b7495993ce278c1a78b6f0fea1f7462585cb12b13ff6175812701e605727fdc02307d10d0e79583e9004a0d0c19a8ce490170a7c4058c2a9ff31f9c3f487670f7e3fc6140864b08e53d0e307863c988b2bf462283fe94e33d0c4abc6c50d922d32348c4750a8a0fea2b6c56d0d2211d24a0c9570d8a2502530ca710d8a2982094c46702521412624cc4908dd3fae21b83fa9ea70d3c7a94bf38d4609b45f94fe986760fa27f1c3cb008a0f3a2dec5d50b7a271a7efc52509d92d2e00f83350916030c0764b3f96961b0c3628b3e96972d2c3658b429fbb3f547ecc6c70d863f5e3608b888d8f3f545c586c717193f5636286cb0d922e9a7e9c6c517471b2c4824b83970629be36286cb1745297e5378a5f0d86298a537c6c50d9629ba7e8c6b709d93f3e3e68b6e9f9b11343ef44b18d0a12c27e0c7bf0fcd065e0cb818b0afd3efe064812c9ec33c5c7b08be09f7715547dc44dd8d0a13742584fb98d06168a7dac0d710a132f6231866c8fcb32f43f24faf889e13cc7b0846e979b2f342b64fa980ce0f327d3c64f0d693e8e12c86449f3f) (ReplayFast.packedGroup 6 0x2cb45a084c915ad258626184cf15b924fe1c785a6914b22bc36088ac90c32bac2608b5485470bac43089650d460bac28a88610ff60a8c52f4861914a145417586710d4624fc13380e910c20a42452c2eb114a25844b2c26701d20b2414749618546145445286a305d61fec52f48a5854622944b080e914d9258628a82eb091619ac22d845d127e3c94148493f854629b4452c5150ce2180462b42dd92620b72263c4c709a2229249ec2eb1262009c09187f0926b229c26488ce926309cc13a802685bf23541ea88b083eb17940fa82de8fcf15447c844b181b63e740bc449f8ce230ba151c2790a2a0bac25884590546049c284853712421f9c242848b093e039c3cb87f10cd224c436382790962116428a81270a120a8c490848b01ce0bac29b8485093e1e5c3f8866912621f9c36186c51fad24c63008ce492430da448fc33507d112c628a82eb0ce21a8c258891f124230bc36349218962247c28a82eb0ce21a8c36186c50d821ad43008b88923f14cc28a87e706de0d7c29984570a2a3cbc26d848701c2009c3cbc6710d4609cc2ad866c89631e5c28a82eb0ce21a8c29f86b50c022e0c49886c7123e0d9449086cb16e22ca458084b107aa10dc5ae851b1e1124861b28920923f1b1c28a87e7126a24843658b7116522d7458083d50a36247a490cb1916ca0f54490493589be3882490cb8b16322bb421c8921138924c633882eb0d46145435a86010d8624b636288ea92472cac58183d51fd524862e98f0a923f10dc784491d9daa3b241fb8dba8ff7180441847f9833a09ea258c36f06ca0d7c28a86710d46115c25884db177203843fc8685004e09cc33647f98aaa0e423f4c74f0af91f9e22b84db09091e861c785a88f2f0fac29fc6710c0e114226ec51109ba14fa393c6a3004e09cc6014723866a0fb2258c457096101fe03f87270e460faa3bec6af0c791dce28d8a8e8e4f01fc28682a308b214145a5872707d11a460d186908963136c258474d96c61b145b9474b8046007c076472780fe1c8e33986030a26315a1d4c3bb076a0ea477346cd8cd20b6a355c7610fba0a0435585728d7f013c1ba46b98ff63022355c34501aa122a327cb8d12ea2dfa0a0c051009a122a03fc14100fe180c31e83ef00460b94184824105b60b7c32b84510259175e0ce89a68adf181431e456d8cbe1f3a27cc2bb04f511463518c7087fb24d453043478f4a0fea1a1c6c5143a27bc510844f04ba19ec2a7874d0fbe1f343e88fd10bc105061f5807f80fe04fe46586c5118104a60fa8b6e80ff01fc301860507a624c4094893d0c061abc35f813f02820d0c51b41418c022e5c3628b76827f1814228412980fe181430189310d9a04a409f814103460d3c57e87e70fd21efc3b38ff11f6a1b147c5414180fe181430189310c0205043fc4143984611d20a0c13f0d9a04a403f86050c0624c47f48f310d5e18bc1e980d7010205041a3834902861b0436283fd128213e42c380f11b16364c6ca8429070a175c280c77d0f2d13e63008a9716ea2b9c12e867b0aa225d41ec87f51f9a2d421fec60114b5050e03f86af0d9a04a409f83d3010205041a480d70c022bd41fe8b9b07b22dec5ac8be10f7a1f043d3872702850ff603f86010d922dea09fc07f0c0a180c49889210d9a04a403f86050c0624c430083d301ae04fc525854f03460ff427c86830e9606cc3b180f10f9a193c6ee44f98d821aea1fec6030c0a0ff44a086c516222fe45f3897487fb1b0430186ba827f035c30186010c0a2c7c0d1813f16560ff41a68ad507b22c645858be10f8225043b38b7887fb035c7fc8c08827f153c1e9856f0fc21fa43d0876716de1c8c5bc412980fe1814301893109f21dcc48f834f0a9e01fc302860312621b3448e83d301ae04a4360813f12c21fd407885e10c1e1adc35c8f631be904fe30283fc8253247c1e9807f0d5e1dcc1a786cd01ae18143018931123a04a430086ab0a0227dc2b68a3d0e7212f409f89431f0d15b606b856d1f3207d47e78762923f248c03f47738ee601fa48ec6010c0a0f4c3b98923127e2474496891e927f18141e980d7127e1b0436283fd12ca1f843d08975144525961a7860515fa06844b087f512ea25924b0c7610f7611d423984bd0c961a7415c827c927f035c30186010c0a0f4c519893f147a25044fb89610fd21d9c09f8c2a92c32bf44a1c1a112d9250613688c3060e1a1c163823d055d24fe1a7854f0ada16c40fa8bcc9247180c30289ea8ee718043028f588d9b01fc302860312621b341e9807f0c0a3cc430086031fd224c449f8773124625041a7854f01020ffc3d287a30fba1e8457e8b6f0bc2067c108860f0b4e25dc35b82371b61248e5238923010206cc4b880f1109235f46ca81e503aa249e6c18925846e35fa3b9c6010c0a1dcc4a08943124e2494496c9750fea1f744964943869e02041ff87a50f461f743d08afd033e25dc4ba89729283180c4ac45018d161a8c4f188c30a023cac0ca8bf3004d24fe03f860513c924c6357853e8ee718043b9436d8b0a15fc1b68bac9233097413d47fb985a0a0a3d4cf930c891376175850f024e1374282866b047e0b723a7c6690fe10de61bc894080ff01fc12b8f408e971c94141472383ea230a1a1c34f0102050207ac19d137501fe07a84dd00fe1fec03f874f1f460d0c03f80f51f46))) (q (q (ReplayFast.packedGroup 6 0x13b428c807f069e0f540d98e588dc306cc72f464f886e0d2c78b8b9f07f5150e34084530a85136e37087e088bf0bac4b2427592820bac35181270a2216045d7845f060a1fc413a810709b5164e529887d161916061758127054619ac3f8454594362a3c0d1825d0ed2197435544db8d0a3fa41f484b7003e136c2a245758d0a152e16487ce8a873d6c78b4499928627b21fec3fd0fa21f743e1854308a6146c24c454396162bf4598453f91b623fc3e887bb17c2232a27cc517060d0b1634382c50f9d13be12e8f9487ff147429088cc860f180c41842a38a6e2eca150c19f10a909ce0df8592832f068c48c412987aa0d3c6cc8faf0f7a04443e6812905c10636502839682930d3c6cc8fc10ae9048e17586a3054614fc0a4818d032e1ddc133854b0f2e1fc408881231fb209cc1508a71060e1b0458b864f15d50c1e58c864f15d90a865b286c10e9906360a4853f054625040c68307024e0a841ff8b3f167a2c145448b331686293427783d504ba2cec4ba89a512d61fd415d8c9c87ff0a841838127031a25040a4853f054613c4277887711ba113c47488b311de2234436885d114e239c1ea867b04ba0aec1a4855107fd0a86183814905460a82183c2eb029211bc18384f0831b25040a4853f054606340888127054213c446088dd11d222cc1ea84f905721a743e784bd0cb63ebc1a28c9889f3113c78e87d10ec221dc446886d09f22172278c8eb057b1b0c47742a1824e044429f82eb0d46099c164828f0d3a1f3c06a814d097a1a0c3fd8b83167e13c422784710f7a1ee43e68f5f05421b0c15e418d85d61d3c23785430d5e1fa42bf83670319150e175846f0b021fc42a1856c8b03007401085448a870bac3a787f104ea30fc2c0818d00921fac0ae44f196ca1b0c5b0446f84ce1fc213ec25d089e30920a4c53f054619c417586c508de065c13e87d3167e252459b8b07169229443008c5707d60c1c1ea894102220524545825d13520aec0ce827b0eba3d7c1fe84f107b2150c56c84ef1c7617045a347d388de14fc13e81970d8a0a8c3e988e30ff3240445e89e7115d1f9e362895914d6279c52147d392821b1429f82eb07b23f4c18381110fa61f9c3e883fd12011f9e36287611102225412e87e70576219a3f3c27b10e6067443347d38d8a238a35dc6c5120911be151846f167e29c413986c688df152c36586c90d8a14fc3e986bb174e1d34139846e8fa7152c13386cb0d8a14fc15182eb0d460b24363828f07b21fc406a814d0ff62ca45ae8b7114de0f547b047a78f4e228a260c4c1114d152e1758267024e1fc213ec2a304fa065c17581270e9e144433886a30a6e1a1422f866d0a1209d42a547a38cba1f3a230c4611e4909ce17582670f2e24f43008273193215fc0918a5c8c9f0f541a489a71f5e1f4c26784c90f9a193c2aa86710d1219b423087a28983130446747a7898a22fa3d1c3731e4a16023cbc0e5035e0a42363c2c90cf31f3c7bf869c8a970fa400f854581e613ca27cc25d0ff113be3008683198e1e5c64444dd84ba067427c44c389e6012c0ae43fd91fe2c2c4d38b30860f1d3c30087e90f4e15fa15ecb61162a2df41ea897485432c644d38b64832f065c7ee851105d61a8c24f427d824e144426e8506832f0ff40cb874d0d821b245b241978a7e0a8413e819684e718043f887e904e609d461f419785460bac3388a710eee1aec22783d5057a1b147ea860118ae0c1c558825d09860d141b38359032e24c4170811109de3ebc3e98545129d130e3008cc7118619fc5d042bd8eee1aec1ea82a314e2113c1758671171a1b0c5c4860118ae0c1c54e825d0cf61f9c4618c8906ce0d640cc819712620b8408889c313ca0aec64e87d084fb1b2436082a30a7e0a84175867114e21ddc3638a291632113c3008c5707aa0c1c54f825d0cf20af4461834506ce0d6413e83ff1262065c261854b0aa20b6c5ab8b8104861a243d148c38fd215f4088854b1eb63c72183c2eb13c60c1c4d088c292af0e2c1e749238c0232223d1c38b0b510a861fe853f12e60a84364874d0bca11be22786c50d921ddc58184cb0692248c4b6846e8bcb1b2435d42a192e614fc4ab82a305422a744b08b63170a09744b843ff8db21f7c3ae87a30fea09ec1ff82150bc925c658b83d515d60d241758b8d0cf61b0c5c4860112e213243f38cc719121a243cbc05117761e5c0d847e796fe1f9c32749718c020f542378faf0f7a04443e6864f198e32243d3c05103190a8636082a116c909f61758d991f5e1ef43e081110f4e1d9c3a783ff04fa09ec03d80d503320574357857e8543113c3608777153e2bb44b886c704ba19e415e84cf1b3218043dc87c10db21d9c2a8827b05422e024f3c44f07aa132c1a4843708de0fec4b6c7a70f79255e29f896d0546255c3bb874d0d76278c1ea811111923ebc1a488ac93cb2c5c4b08b631e3a2e12279c09302b913be27784f316560f545d2495792ae2d024b6c53f13c604444b986c10eee1b245b28971163225b41ea8fae934f113c78e49a1829208d41924973854629c2181c6710aaa0c0a277c44f09dd25c658c834915d924f62ad8559127925b626788a689a32d0c2688ad892d726940ce8a0e92c32d8c2278b40919323b445684cb1191065e0cb893c90c324c416d44c989922b7c26388c8899313244b088608993) (ReplayFast.packedGroup 6 0xca251cc1f1192d28de0178060810700ac04148f58d8223d2519c0bf01fd28b627f8c74945313a463a4a2782c6203a512cfad0ca1288e164869c943b00ac0304a15803628524d3c051004e0d7c4d34a1b9f021dba50bc873010222f250ac02306e9283e012802304ee2032505c07704223e0a503c7870de9253602181b7036218242be492b925617144a64885816222124fdc0c9021127de00d806a93eb0cec1cb479d8b1631fc39f879d0bb106962c681a5070927be0088017100d27ae0f58cea93cf0f945af49e58182042a4f1c0d718550bf602882fd037126a620d8442934f01440dc496d8ada0a34358896c934b157c1c685a89343199c62d850892eb144c20c49738aba16924b8cf19090925b65e387ce85870bb416189fa92d701443d349658b22162c7674961841607fc091495d8166225a4acc05520e51f860c981cc854f00b405c81370152046c3f08060831b06441cb818d004a0a9c0e6494f82e2124c3cb4949883a1254640494388460cc41c149418172058408d493f8a7a059c54a493d819234ca382c02d0e090c4618886b4905705c4415493588da0d4248dc50d18f9246614e8ebc920330845f0449b8dd2018222ac0b708aa126a407c0a9101d23fe28a8f5691d30a6414b8e0891930ba45d44761883a321226dc5f90ec106b628884da814b182c0d64035814a00d23e1c2e70f85230e2868bd6911703040844341868231a20d2c1e90349104e02b8caa8823104c357841090fb058c3cb405f876600c403040078e761ba402f80070385215664283a71e661fbc00a8005156d202603a8c108ff7010c7b347f9809e3ad407747f585e61ad23f5ccaf196118ae31586428fd3197432f80d28fcf15641af857c8fc3209c372459d8b3a19b23efc45908ba04ca3eec3ed00f91f5602780f28fa739946b781d31d3d1b1e43386c510b91a560d786c6823f1be408f86948ec3189c2f846df8df201f43b086de89db13b449f47d1846a08ec2f8411f847e047c10986f68f9b00dc44547c384ce0a3a3ddc7bb11de1b2448347bb8d821b1447647b980422da23d3c335004d1e9607f800d0fb11e5e05b80fe8eef1b0436488ee8ed30964115823f0649132e26586c111911d8611f8cb88ebb177c0fd474f9f4201f23a6c34107cd19de08482b288c319c439986710cee1182363c2f50d8d1cce1328c548dc3202415646d98a22119c09283e90a111b1e792854501be0a3a35cc02d00c11ade1998544839f073c68787331c85131e26389348d5706747d946818566033433646778d1a32f20a7c14f0d691516134826b004d09be1378676839f073c2a2467784e2009a327ceb11a96076474441cf83c6073c68b44d181d20a4a267cd431d5e076474044cd8a2a3c6401380e1090d132e26584cd09a1132e5818b4d09962e32266c4cf099a2bb21ffc3ff11ba1494467464d9ea21e9a2c9c8e30b03146c46d45459cda1ccc69741ed83da07cc0f781df1a29150e2ff869f0d6914fe29f8e6d03c234ba29fc1db03e2345a277c6d10e5113b634485a484f732fc13d44db824e142224cc217121911be199839288bf17242e585c3132d113e0d0895c8897145424343fd98b23c721fdc55f123509d636088ee8247048c360827511dd0d2e2e589c4868f0d6c245434380a20dd401281b484eb1b24091c12311da048c12dc6c5120d04a60fa88e4824704a409188e50252048c0fac6c511e904a60948c2903ea23a4094825b0a660bac4a0845f0a2a07d409186a30a9e13c427c807f11ba21dc13a844b0c96114c50b8b571612068c1ea86ab0fea178435b86e084eb09d454089ef153e2a341ea81a30a4a1b8213ac54f04ba09d432687d5119e22cc47783d51fbd09d633d868116ad04a60fa88e9024604a42ba834704ea07d44a084f107b20dc446e8877118222cc1ea874d03460d0c514412983ea23a44a081f5068e04a413a834b07f60ff454089ef147e2a3454483d5069e068c292845309b630221fec94103ea0d1c094827507f60d2c33d854f10ee0974460844f0db21f7c3f087d107fa285c43e8b0887fb113c29284ed07aa22ca1fdc54f143a2d3c5998a9114a6164c340844d09dd0d2e5ab8b8716ca298c5a184530a9e2d5c5148a9f16321a040d1825d1f2a2bf2094c34703ea0bac13382c908de049c34e84bd11d22374460812911650d1e35182eb0a2e0c1c27881f583ea30a40fa845f0a2a1b144a082eb0d46096c7e984f91102238c1a389010d8a0d2c5438a8f14fe0f54327434b8a9e1b1412e83fd117a09742a786c507aa10dc1a5854307f615143d243fd8d8a2b5429f8ae0868f206426f865d0d3a121424382b9068a035415186b912010a8e0d1849884b7116415141f58d8a250417586a307fa1a142ba81f51fa613e41ec825b11c60d1c36287f8868f1b14545894916922c1c56c825d03460f5421b834b0ed20d1a12dc6c514a21f9c52c41f58aea1a1436586c505d61a8c093851104ea2ebc18383050fe2297c5378a3b07a6096c2a781a30ed20c243fa81f487fb250417586a307fa3f4c27c85810d8a240444a86c511c6153c440825d117a236c29fc3d50a850ff6362812305d61a8c13382c908de0a341478111024e066406a80e50a7e13e455786c70f9e1a747d48677097a0dec47183fd120114fe36586c50a7e2dc23a6c44f069e0f5460487e11ebe)) (q (ReplayFast.packedGroup 6 0x1e025aec0af01562cde6bd803d19ad201e1df80ad0f03107c4ac476f847e090c11c8d811afe360c03b81870f0202ac403876f077e363a595c0ad12b125a60338cd6834b05bc594403d9b2a069401e8f971afa079418f8d82807b069401e8d951b0a07bc3cec2371b0506966ca803d048a365c11b8d830c6608f46c08f971afa08a4108864312d100f66bf8d95007a365c7cb806f00ce35f41cc804503aa2a74587879c807b35fc6ca823b1b06076c01e8d8b048236040378f97078a35f454e82291b1e08440d286390b0a18044b4403d9b2a076c01e8b371b2100f66ca806f1f2e363c1e38d7d1b1600f459b8b2a96b30e641dc8391066636225aac01f071d1e062c58625848e365a296c587047a360411b8d83048a365c02b8c130efe14b431285398c663652296c6bd16990e3611e8d8100ee08dc6c182451b2e015c05984210c6e1c047d58781104e188431285df0d7a36346c9853909d213fc6bc8bfb059e04820e4cd970c6e10840598587091e0e2c1c68d7700ae05bc0098d7f047a16646c08c130efe188431285df0d7a36346c98bff093a2d52009c16f00ae0a740828fe12032409400981c8820b00340078104871b0e342964b57891e161c1cc838b1b16016c8254b559782364439c84ca96a32c646cb4b4f8c72363a5a6c5371b252d2e6c283131b0d2d260838d76968f0e1c1d68d94968b12ac6c94b43947236525a0c3131b092cf62a3817c9677162c6ca47a58f621eb47e187a4965b05943ec4b2980ee3f824b1c80d17e907a62c68d94834b36046be8d83045208440f28962807b0cb4596841d03d200f42b58d830c7206942c68b288a0302b403141a58a020e1201ec1e9166e364438d8d89065a2cb420e8f971afa2a7401e831f1b0a0694594c2451afd07a659b8d910e3636241968d97010e18c46c18f971afa2ca40f48b39863e361259bc37b097a03f41e5806e966702cc31c8446965b0e9c1d1839b19ae2cae6c8871b1b112ca62c48d89153a0e7c5f785018a021762593c331065e362c6c48b25878a01c2591c07719812c7e0ed8d94963b16442158fdb204a0e1400b8dbc8e7f08fc6c08ff30e7e1e0431085dd0bbe363448ac4ff1e8d1dbe04c858b03b63fcc39f8781122a177c3b78d8c922b245458cc4211b1d2c5e2c581db15eb2c5c03b8af4962f201c0c38af5847e36024aec58b13fa2bd23b7c1db0c66162c04e8d8f010e362c19d8b171632361c11f8d811fe61cfc3c6878112ba18841f8876e963305cc0b58d9309fe35e258bc33b0c663d2c1f783f10bba110c48a877f0f692c566bd81651627091c6c349fd8006003c4fe45278a4e35da588c0871b291dbe2ee83e8810f021c3b781e51afa07c47cb8cd68f373f8403b823d1b01021e1d2841d0eaa1d443ad8fdb0f361e345f7808712ba0cac19885dd07e20fa46c647ff9b2a07547cb8d7c8a5b10841c78391091e12ac25185871b26364435e81730c4a14b43bd87fe961f18c46c74b0d961a354c1d38ef2961b0e6c1d08d66961701340774b09894a12a40c9475381661d4a583c0a902ed2b6656c88ca895f12bc336486b90d620fc06b8868960b2c146fc83f71b1d2c161fc83f31b192046056881113512c0e20e85470746111a57ec01f07211fb605087ec95f70fcc4d485df0f5e326c1ee49a987e626a257ac1e121052bae05683bd088e414c03048f791ee110a4b9c6830c4e25ca573cbf708262b7e00a838291d323a472a8e8103a6350a474c8e903c2075468748e99c8607ac68b41e783ce39140f98d0883cf079c0f48d24899f0ae44748c3283db07b429f84ce95b33ed44404a9b83aa078468947918f222a6c67881d91bd92b0e067812a95372b0c0ed8cea8b5716ac56c8aad15352b662d581e503d6075468a4ad7915e1b144534ad5874e0e6c6ab4acf87623bfa27ac40109ea31d24e3cafb138d2b0e0f081f11bc12ade3058f229563197c33485a2955f0eb46594aad83c207c40f58e40954b16346b04a8f951e2a9466c821119bd2a9610982151a192a766be856b1b112a6e6438d08952f04e40bc41bb80b6029c0dd4a919fb60e12547ccdd1a16085c694436d8c0e0db2545c025004609da544c6070af92a163028830910f19c433a8a8490eb21d444380d710812a1e05b817101fd288609a8a708d2313fc29840f58d2203d45104a85844606ca3b8c77112852a067db878494ff12ac4fa4a71814e250c1fa8ac28b2705bc3cb405f815a017a12dc25b11d90ffe1ff859311dd286e0598a1a84e719fc1394a6f848a29b611b863e94d73a04708829d1d8128d633982f71469299624e871c906700744194a6384d20a32530c6090afd297e3388155081a18244cd45ab94ba16ac6884a5d94ba07640e98e5094bb39140f18e7094a701545294a598d521a9411586de94a7015c02d8cf494a302ac0f88a4d8c7209420bdc54102f5292e35786b102b5292633986a10a1a1ad2258c0b702c612c24b8c51512e1291e01f8092948b1d3c19a807c89b7157426d4a438c0e1612520c515091528fe22b8e28839f07b40e749f18a2612324e3cd911b8e04e46e645c38b8628fc4e589dd0b5e274a2e1ca430b8627242db89c693c32784520819d13e127860d0819f13c1170e2d885c313a1290e2df85cb0ba22e3a51fca3f173216ec5c84a3f8b6a171c5ce4a3d8b9a2e6251dc2ed0516) (ReplayFast.packedGroup 6 0x35dc03a816900ae1d22069c0cd0006044412287e91562168c33380d2800f033c068859c800704040668d77093635fc14e829b1b0e361400181630bcd000e24d8d7f019a35dc080829d1b0e0a6c6c285ed019a35dc2318cd702ea000c2c380b500462d740ec80071e6603fc247838f073227f4841449b88c6335c0ba8003019a35dc02b859f046e08f46cb8d951b063604121863316ba07c46c3816f18261d6412844638006161c08080cd1aee00f46bd816308c6361c14e8d7f13ee0e2c24d4463819a35dc01e8d7b02c605d46c78d95166e091c11c82431b2e360c58b8d7e82eb05d42318d8682eb000c08080cd1aee0a740ba449b871a363a231c24716a1071e6c7841f1b2506e66ca81f103c2249a0bacd7f0b3e2d42001cd8f00460e440668d7702ea000c0b78d870472360c66b8b370732365451c86eb0eb22942001c023072e03340ba8cd7166e0e441cc848f1aee02d407f80031e661ba43a98c9716c635fa0bac023072e06e46c9849d1b220e441cc848f019a35dc05a803d078a35ec6ca8d8902c6151c57a80ff1b2e1c5c11d878d1b0605d42b141b9966e008c1c88399072e118c24780cd1aee015c05a851902e2107c0018cd7007a0f1c6bd8d951b2212d45fb87a5100214f434288390b6e20ea001c02307220e641cb848f019a35dc05a80ff17ee3ccc001849a8203363c0dc84af1b26071c66b8715004606e41c784af1b2612746c881011e660ef43748756895f2cdc01181b90722161c1c78463091e03346bb80b517a22f3c0b8841f203201d40828d791afe033c2ce41b9873214e479986e90372335c2578d830eaf2d745a1475388421c861228d96837314e438b878d073200f41e283c71af6363c6c48d910a8e158c0dc8715895e360a29cc0cd1aee14e40b88d93020214da2f5c7571b2d04060668d77016a123c0804539819a35dc05a8fc4895f03346bb80b5047608dc11c82351b2e35fc6c38d811b2a162c60b8f7b0e2a2a4a180d01905c70a540e642b78e420c0450f40cd816a008c5e88bcf0192032c0668d7900ea1d6c1718d970476091c12082451b06361c6c08d7f16ba0b3c02c82b70a72362c3a98d93095e363463784250f3d14e61718d97048a35fc29c82411b02061c00d823b1b0617ac0f481c28bd707644b4453985c6365c1228d7f00b203246bc82471b0e09046c082cf030e08ec6c18b5d0eb601d405a80230e6e40947fa88271fc207f409084230bba1dba15bc2e31b2e09146bf82411b02061c11d8d8316ba091c6c380c91af203340658bd1179e161c2ca8d8b1b2a076c2f582b703850b8e29c8d83046a08dc6c08d7f0fb61cdc17185871fe61ffc5b18cd685c714e46c182371afe03246bc82391b0e08d46c082cf01960b8c4028d8b0b22226a402c5391b0608dc6bf80c91af208e46c382351b020b3c06582e300460e5c7a68d931b2a1af42c58ac68fb703246bc85391b0608e46c382351b020b3c11b8d7f030e1d6c05a80231fea209c0fe81210bba177c3b7c4e907de363229cc5391afe259c66b876f019235e41218d87047a360416780cb05c6215a3b7c1f11b2914e658f8b5d0eb603246bc80750ede364c21687db19ae00f46bd805916ba405c3ac85388ff72c446c747db8eb601640648d7900ea3f847ed90171ef61f6c6c585911b7a201400b82950712123c08647db8eb61f6c1cc89551b2a128c1e08d908fb725746ca476f963201645ae875b019235e403a90170eb21dbc66b803d1af614e629c8e4c8edf1d6c02c80c91af201d47f080230ede362c2c88b1d100a0eac14a88171b211dbe2558397071e161c1cc90828eb703246bc809d02c205ac6bd8d87048e00f411c82431b2e335c6c18d7f03b21d5e3b78d948bd705ac05a8023030e0b3c5918ff30242108c39b84e91b1a3fd41f785dd03f912be1cb85eb095d1d4e25583968e93405c18087488b432cdc6c7459d8b32168433645978b2e16722f6c3131b0517ae2f58c0e8bcf0c546bd45d985360a745a544a988423f82224cd891b160cb420e805b07322cdc11d8d97089235ec11b8235047235fc6c08d870b2205945488b288893362c20e8399166e00f466b82371afe164436e81dd167106e62a38b3702ea362c02d841d160618dc6cb8241048e36046c3807702ca3ec20bac3990a8e05d46c9841f166636520bac33b0732151c25e8b3717a22f3c6ca83d10c722ccc224842107e2365c7f48c611e9605d42ee85ed0bce263427e8d7d1b02010c0dc83970b3616540c78545129906e6021863917a22f3c25487fb031e19b4122826b037235fc10781db030e1d4a2b1cb371b1a2c1420d844082eb05d42ec8b150ac517666ca81e503320e641e28d89153a18e42a38b371c9a1d543ab875b0fb61cbc3c685d9197611242c38d7714fe2c122b1ccd703c6158a589c0a900c1104e2098382838f36540e3833b066636246c78411160a0ec445041c7807a35ec1c8838f091e12742558d911aee071c6bf859f1b2e36546c78af58842058c02b8b370a8e18c41dd87a5088d071e6ca8b131b1e00f46bd8b690722161c1c7848f095635dc0b181c71b0e2cdc57a4b139b1e00f46bd838f095635dc0b1848f0722161c2108d971b2a2da458981c7853a381c0e34b6983aa04746be4b65877e365259bc0ad01622cda5b1c1e11b292d861cd898692bb07844ae4781877e))))) (q (q (q (ReplayFast.packedGroup 6 0x363411f8d870482365c0dc8587039227f41cc871c837300a46bf8b3b1071034e0ba8d811b1e040c6c5803d01a60e4411f838f1b0e09040e441759b1e03440818d8b007a00a46bf801319ae07645ae805500ee2c8c7f085870dce044c6c483330722034e0098cd7007a00a46bf839901a5044e01883b30a0103466c7803d005235fc5ae801319ae076408980d11b0e108431241138206362c00181090956071a081cd8f007a00a46bf801319ae07645ae83a7083a07a436e406389ee04b2014c029048a365c01e8d8f0c6e09240098cd71b2a190c0f883bf132d00a61228d97007a363c31b8421047a360403b82431b0e2d740098cd700060e640318d7d031205d45888d8b1b2a00a46c981030b0e0e2c0e5810f1aee05bc1c640298026335c02a800302e61e043ec80290f5a044a0bac0130372335a031c02f03c608441268062807b360c01e8d948203361c14e8b48810f0e9c280403d924a00f42c58100807b00f411d8d970026335c04382371afe169c11a8d810b4208e403b8ff31b0e40947c486e3192e004c66b83b9078236246c88ea9163230346c94087924a08ec6cb801319ae08d46c085a11fe63e2437181751b1610ac04341758026335c5ac8013192e335a043c3ad0db900f60098cd703c22492009c1c30026365c0f781751afe36540ed80871b1616340098d97007a35ec1208d811fe63cfc72641ef9b2a07bc5a78d8283df004c08041c380261c820c6cb451aed044e0138333067636246c683b11351021e0098d970476360c6ca803d1af609141208d7f1b02076c0c380870b0e070c8128755169e3932043c03d1af6004c6cb82471b0e05941208d8100ee08ec6c18d95048a35fc0ed805916ba363c31c8e4d0eaa1d4481287d90e8e106c20f829d1b1a364c53f8d768027365400180130b0e162c2c48d7f1b1608f46c08d8f166e108431881131afa010c0c4802706560ccc19d80871b1236341cc8afa8227365400985870b12362c6c7863108422cdc2c58d7f047a360401e8d7b010e0e641e38d910a8e111c3da8759046e360c0f28211049d021e57e806a8027363c03781131b22004c6c58d95010e360c1e484488227063441c80131b1636541d28631166e10ac02d803d1af62c0c3d8878d1fb60e141c38331091e36340898700831b004c6c58d95010e360c30782370b4d004e6ca800317a22f3c00981f91b06076c0f281ef1afe35f46c280430312009c199833d067e2534142859d0cda0734346818c83f3004c11b87ff1afd004e0098d7f0f3a004c6bf803d1af6090c6c381651b1e10846ca86330492183c6c78643105e20b450d40139b2a00f46bd80131b26059c0fc8d8316ba18cc1288e4c83f3004c6c9803d1af6059c21682351b02168459140139b2a00f46bd8013013a05940b08d871af22c3c39f40139b2a004c6c18b5d0c6607e4128c05900061d543a8902516d6070c63f8d8d030235f419d8043004d004e11a8d8104723fcc6c3873b20661dec128829d002635da128cff30e7640cc39b8c9b00060b2c17f8d79059a04cc27484ff1b1a109c59383e083f32d74128412180060422089cd7b02ce05846c986911af1041620e839b0581040e11b81051b220ef45e88bcf1b06044c1cb848f09562c246bb87570dc63df40e682950486040c0b78d86822704146c883bd166e0cac199833b1b12363420d823d048a36046cb863715f504167548b65093a36244fa80311b1a365411b8d8303e218e440840d383b22d743738c9681a335dc0b78526819b155c2c1401380060424083848f09560a546c986bd18da14bc0fc82cd09d204cc6bc40038006362c0698d79002610a42118d9312163632009c0d1020a35fc0018d8b019a35dc2d081131b2e16440098d8704720b8a089c0d1020a35fc0668d77016a091c1208d871b0205bc14e8b6681a3123c0688b4c820b03446c980cd1aee015c11e8243046e09146c08d871b06365c03b816f16ba1c0408981051f920adc6bd803d19ae04842c380cd1aee015c11b8d8316ba08f46c080770486361c0b78fe11fb6000c5a38d8a856f04840688d93047a36041228d9700ee08dc6c18b5d019a35dc02b82431b0e05bc3808113020a3f847e180b500363f243f7852d19ae2d5c036412181a2364c11e8d81048a365c03b82371b062d740668d7700ae090c6c3816f0e02044c08280b500423f24180410581a635e40018d8b09d213fc3fe8d8c81a304146bf82431b0e000c6c580b5019a35dc068882b1f8604146bf817100ae16843cd40d1820a35fc11b8d8316ba0a540668d7702e2000c28c80d31af2034401081cd097614b2082c0cd1aee041414e81211b0d04160018d8b056e365c2c880cd1aee05c424b80b50b42041480c41218242360c0668d7705362d0215bc12102eb08ec6c14121819a35dc0b880031b16125c05a8b5d0242365c5fb807704823602090cb5d019a35dc0b880031b16125c2c88b1f16da27bc1c440d381a605d4080c23b1b2d034e6c18b5d02ea365c0698d7f019a35dc0b480031b1602d412382411b0e360414e82cf056e0404090842909d214d46c941758b42000c6c5817505c71fec6c14175819a35dc0698d7f0bb2000c6c5842b02e9034e0698b5d0f39034e0698463004208f41218d811b0e0b8c08044638006362c215872082eb03346bb816900ea02d47de4101819a) (q (ReplayFast.packedGroup 6 0x47a0bac6c902e91e061e78fe300cd0a9613282a502120304147467781d619da117c22b0f0208ba33bc0e3004d0406345823904760402138c2710ced205e06180ee902b10ec568430986122182409c5210a3a149456e47db8fb62aea3c0c049036d19ce0ca820c8b7f19cc47f45a18b7e2bba175c5a10ce6145417587809023220c15f8858901f0a144b1480580962fa23ffc7ff100a0fd41f98db4900b3b141fc8db6885710ac65a83f307f2338a3ffcdb91da60fdc76347fd8062203a3fdc13302b91fd650783748fdf2a2c21647e9837e37b23edc71d0b591e9620f84408f3f182c7c644f985e213e22e5c5cb0b6226522dfc5bf13251b3677e8ef109d638b2102c2050d9a04822fec097187a011c24542d78bfa0b5c4f345fd8bfa0f9412385f28f3b14ac336442b885633823cdc32d06a11e4e30187208ed31da4148478183f2048a3bdc603176d086e07782908103020410d47758a1a2efa3b7c41d07051da6335848a8eb70bdc046860b04651d5e04c80608eab059c0bc475381d20bd452087518cd60a3a3a6c299052e382a151c2a31d111d263a4874d1722173457c474d8b8216d457947499332272c2d989d28e031c046b58cd51e050456292851d022a24da2fac6690cbe16a41228ab08bdf17bc12085f48e032bdc3808d5e8e8f3d940cc8cc48bab0d8c544448d8a2a12322bfc1cd0ab606242bf45cf8b9e04ec09c8dca8b9f000c09b8d9c88bf173c22f8e1515e217544e445cf8b9e2bfc51e89dc8b9f173c70a85c7133114061cf8ace88273bec782839b1e19043e28080d7021d00465738011082513f627e874c85b70ba416d4741884218dc22345658aca05840b48e028acb329c6fe42038bfe159410185f08e7f124c2ec473b85aa2b0a39bca7d15320dfc54642818a9a068414047338a3a146c57047218ce6204a329c2e505b50a8e14d8e16833f0a8c4bb819f034227b22f4c04506ed0446088817e8227213c06b887e8223044411f87330226194c2f485110d420c42089c111047e144412385f10bfe1ac47f281130e411cce28885090cce091c2fb47219f8e13ca38bc4c711591c563478ca51285105632f86690b49103e20a8dff081d0f56229811507a915c622e80ec850316d42b8427b834209ea087cc210501032e065810e896b04ac28440a382c2028a228c4b508a10a9e0b082a68e0b02c45814701874a2b5236ecaad14b91af60b18b068d3302ac51c468f8846328a171c69f05c51a2620e8b608383182c0e043478a260d1a08fc6d5023d1a060508a1c8c9b1a244d2463b826e2502312c151059504b60a2812c8c0b17ec4c645ed8d3e1964330862d0b521a847a3824700f90d0634683408bd718143b4427184e21a02151c2790545172633a87328b7b17242de45e786660cf4245452195b62b942908ae28bc71e4c3cb42dd85ca0b722f0c04d1ecd028e0518a968bb305a451940d38446034a041c213010505360258335080a0dd2031c0c3029a018a2dbc4ff07dd070e0e18b0d07560e8c1ce8d508387070c2db83b7075e35622dbcee7077a35320e1c1c31dd1168e07380e107f516863028a3488a31144091459f989e197440c44518c1611422cec515147d158e3418fbb048a07122abc3d1102a0f3a29cc2f1149114be17b8a848a5b181479d4527869e3d4c60f87bc8387070c77f450181ae11d227bc3631931130632684c1118101de03b874085630ac412182b289770b242b68c3687fb0bb4164828d0cbe1a621eac3d507fa17820a4c1a1029111861328460896b17f422840cd8bf60332257c41d0885079e01b8351140e0212089c1130cce279a080c1010b4907460f381d0895712844fd449b8d1e3f72233c41d10a9119631d86b488c730fc64c427b84be09ea224c363148510ae6a883f51a9d0e361c6842b133910b6502838e885726441c6834913250f861458c04871b263c4c8438b9096231406b887a8713035c7c3409d89a61f1c3e48fb70e5a0e0c04e809b02f10d2e49f900f16250c064428f9d10350bfe05c870485a3178c3ba82d085c717fc7c6412d818604b2165c04701210b0623384651e49079e47481df03cd074647481e703ba074468842b78aca044a14ac021003606d2128c513060d09361268ea31cce074c6ba424d9536349c0f58e4683f31a7c5ea41ef8c0a3e8a0f4c36b1b3d056617b81588027004c6d98da5042236b20e5c1cb1e1e18cc75b41cb8c6218dc75c41c98fca22920e3c671191d070e58683b31ab50706350850f0cea1fd20dcc36113e1063638380da82eb0d2c5bd41218bfe08142fa411387ca26c2081c0271e320d6c52041018cd2196c15740fb883e05cc3ec40d38092024c790889c807b10143914029808227e2009c0131d4e08547284013842e084c725400f816226fa001c01319ae00f40148d7f03b2000c0808d7702de361c11f8d81001e034c3718f890e8e03ec42d4101801e0482069c00f1b1e040c6c5801319ae00f40148d7f03b22d740898c971b120e64068c333071d003e0078d8701a2004c66b803d005235fc0ec82470bd5003e00181031b1605bc0b9818c8007363c068803d005235fc0098cd703b22d7400181751b02034c6c480310766044c4ac86e3001e3e240e08295047e0402069c1751b02363c06881031b1600f40148d7f0026335c0ec8b5d00aa0ccc0698fe100f2) (ReplayFast.packedGroup 6 0x17c404bc25505da047404b84e509361c443c984c504a201443e9834284a3095408e809709ca131438b8cc70b420ac204bc69d04aa30d4262811d05da19d43e782c50cb2197c32d8cd304a20a3c075848108fe025c64c85a11c020abc19082470c850abe61a83930e021f3c32c82510c5e1194157830909a10abe1c98f2f07da148442c842b055e334448e8ad28857348c2158d5d1ae6164456842af83ba3a5c7488e9d1d323a84735832d015a23a212ac2af023a1b6412a82ed0e2e014423787d3096a17aa38bc2ed082a162407581a91072138a36cc69d055f047417682af035206bc3a8855f84aa0e5415242af85da047427284c504aa18f43e7865f051e03ac0da802507260a963808ad684ab047436c869b0936131417682af0e7601443e9869b04f2117c12a8e01054a07b42af449b89361c5a2afc10b04590abe262811d05da157c39d8051055e1f4e0d4875186be138a157c1b504aa0094157473b85da0474262855f0db21a6c461841501d61cec0d48f191ea91cee22f81b50b0a1c04012838e8db330d4272463d80a2120453b460f88de1f922f8c4bb09c90c9e0bf83268bd71f9438b862d124e3c4a2c4ca23096a16222a7c4e50a9e19643e745899186127c2c2c7170a4214cc788454f85da13943e78f8d0a8b197c23f828e89c7151448144c9886e10f445c44c786b619da262c25305da05fc194449f8a16126e26384c4882b1d4424444018d862cba1c6cd1d073a346a1bcc3790b16163476843799cee1624741430392ee34742c48d26855b39dc14ac3a71cf50a3629585f084cf0bb41648328823b01bc0bf82ed0936047410d85eb051a047425d8266851b047425d84e309361804491858508de0722133c4c909c6229413387e501a21f9438e8285071a10445aa808e850b3bec77983bf1aa5099e3e985cd0db1086e11b82430649047608e849b05da099c18184e114460a34142831f04350a3618184e11446126c176828d0c020a52146c28d04ce0c0c2708a230992126c1768645062e0a5411b82ad12320de43f2888286f30e3c1ca8333198d0a5614a8269036a229400f838f0fc90c0e0f7849a8583197c14a421b9762086c158c38f0391099e133828985921eea133c26705da0ca4191828f113a1cec32f87cf09c613244e3837884cf0bb4145804d14760a2407780230186031c191889d09c219e4158824304ce0e4c3f28859115222b461c888284cf126c176828b06460a2451d889d009a03bc0618c93052a099c27084c10e22127c3008675198e18f43fc84010a6e0b0406283ff08290ac624d82ed19260a5427084c10e22127c1818393056232643fc850f07fe14cc20ac7e51032210a1eac4150c1e05d44e589ad122227644c5899f136e153c1ea498d8e3a32da4bbc58b154925a64de86c513a9258e7218da7042a39a24b0c9611a3e0e8c68e496187560ef474944ed89da348248cc96112c62464706496385360a5c709496197ca3a124aecd211d2a0e9c74d48f5899e30cc707829d1cfd21ee20b8080902710641f5468b846e090c190450b9ade3bec1d98f0c8937126c47a44ed9d1e0e8474a422d845a3b6a160c2ed10f614dc160850a845b386c74f829b04590abe11d84ec851b0bb4085826505190a9617682650d160abc132868b0549148640985210e662bb24acc02d0056000a42dc0a902f91c0642d870092ab1b145c9494d8e1a1bf41cd86fe83d312041ad81e8898b23b426288d8928301a408e8292926f01a408e8071052219ac24449278c2622aa3f8c7f115d1158649689048abf19a42af8561120719dc14748f591ea0b2448182c90d9623b247acfdd09c21a72308c6111fd91fc63628b00851b0a34147804d1e511d267688e830b1a3b7a323c2c91869176e323847284e7154430c827286cf02b403042f383560bcc2ed828d06b20d9c2a2436d85523c941b641e983d20a3a173c75306be0392133c2e704ce1cd43e187f1035e205a089c113118d12c605884b083d319ac0f44101846e040225ac4b50e911d0605987408107028404145a78162169a233c0a908cd0db6154836c8db323d452d420585d208121aec0230db10aa62ac835c81970aa4065434788b60d1a492cfe71217006c7d686a90d4e1a8c350803f00821fea47fc0551eed23a620d8afa837701cc0dd434180460d022f5c2ef0bd51a560578b2c801f059c00745a782ce05ea072c69501c9042e4f2810b04d62ed2268c3e90565022e12085a680a7022c02942f585ea13420f4c2690cee07a42a2422d9d563b6c1168e9e918b088c049489b84ba050a175c6a305d521fe4b08e1c84370094011801f036a086a43dc73b01ee0a3a390c6010ce23d5a072c2f513fe0a4c0728544852b0a34147829516150c2617283088a73180c29c414381ae050a305c60b0e41219e1af82690ced216e5578ca91a9a0ec46ac410f84be043a42bc2f7038d0d761ae8a88905708f44154855809201340af41c58aaa071419987a090770da454448398ab2116c7aa482f90ce20b6361886282eb05d424d42b18cb619a444582b0905708dc11548199b8238c409c8e3e8f530e5c3c046c1823a01c42c244619e4a156423045cb8a362e020bac1750b7b18043d444cd86ae13322d0c025003e06d225ac5bd0b9616f42d042b388b2143425a80c30a110a9615282b282eb1b040ba46c9996e))) (q (q (ReplayFast.packedGroup 6 0x296436b900b030e177c7b78287041e01da169c7190de21a8433086590d3e3d1c2d6845d0c3908b60ed801f00d61a8434f8023004a090c03e8f470f4e25320edc01f00d6076c3f886610cb21a7c30e822d0bda1c642d28612845b08dc37c82450c661c620edc01f00d619640ed86fb0f9e08b20edc5cf003e01ac35185d70de20b4c4c181db0b450b4e00f806b0b9e175c37886a10cc2196434f9047062608d465b81170c461bdc7a3873d059e16a42c6825905a607dc50145d78d4a29ba0edc6610cb206f40ed864d0b52263437c45cf803e01ac30e45a394e6260c0df8ab28b2b155434187a1048a0e3c7dd4269958209a2168c2fb05a1162e57086c515b916261d3858592b201822c1c571054615fe0ef81f31a3115c669b8e7303c23b022b7c8950d8a22322afc64f0abe07c40f08e6e8abf34c40ed8d188ab7016c03c84231fc1123640685e088bb18cc2c581db13a1112e50885d7149d06d628a8bc10896123422e81b48ab3168c520454f9a7a35042758cfa8a8b1ddc0e4452b8fde0e3a290c4a7095a063a25cc3f909720412285c41b07e6200a16ac2d504ed12be1cd84ae88533df47db849708522b7c667450191b61b0c46b44e39a8a0e8c6a344db8c1e03a20d3c1a71081134633a880e899b015402d8d3a80a7039c02944c986d2290a15bc511056d09c632e8270898f044c56c86170715131633883de896b173c70f85cf1832371210ac2151d490f7e28b83de885710ac4e6449b89361eea24fc06f1a21126e3438724890b09944ff44838d8623aa239c51d135d0a861508853034221a2232c74b0bcd118e3628ad887ef0acc47342718cce19ac138436b8a1a116415b405386d6014a150c1a305410b5e540879a8087010c4ef4291899a25c2118cf6b0ae206e2106c8290645081632c8fa682430f9409082050cce0b5a021c6c5138101061a78472803b019c4928f790086007411886a90cca010414886a70cc601142458bf110d61a7c351820d189a3144350801f0d4a10641f68c5317b20fdc4858c1d027624bc0fb892888bf0cbc47441bb883a06ea069c88701a5116e11a8860887330b4650442f848e0c92216c61712a50c266ef8df303c633c2103c207061110ae36289ba882b05c42f144138d3e1e721eac71b07a90ff67e383ce87ab1acc3588f79083103ae0758d4a86eb012446241cd839a334c53141a983520dd21dac5fb0afd0dd65d58462836b0dd43fd4087819a06d2017c02f010d0dd602583748753180c1b08974811708f4045437581261fea1adc37507520d6c77b83a31dd90dd620985011de60e94774435b875e0e747814343974623ba146c62905190bd634f842e85cf3b946a483a71dc50b0e42386c510a109d613a88ec856f14dc28242b38d8a23ea144c86d0d8a21ca04bc289012e0ac661887ba855f1a9c35086a50d3e01f45228812855b1b2c4bd42938bca22ca143c16102c619447c786d2850b1bf41cf861c84d3249c316824c83d313ac6b2411d8fca20dc074c11d01d20f041da83bb1aa1069e0df884a823b03a408e83b7075e35aa08ecd57077a3bda071c5ab105d025e04b80e30592047427081a70ea5047651180e381c63f72074c28501d20ec41d98d6e81d3359c1dc8f0c81c7025c07184e5059203a4173867881d3047404b80e309ca138412a82c905da03a417a81e9051e0d0c332852e84ab145428b8370823b038c04b84e505921d4c27040e394461eea04bc2ed023a025c16480e309ca24da071c09701c60b2427288a501a21f92071c09701c60a2c12a82c9023a139463c84890cce32641c78f1b0b11038e04b82c90936025c16484e5012e0bb408e82930ed20a1c12a867501c60b2424288c304d21974388842d0fd50a4e176811d012e095407182c90cea1a9c28684e50b1209a43f5838f0efa116c63c82870b2909a629984e50a42161477c8e63182a35b2071c0e30c02156c2c140e38c02160c334855901c5095604b82c91fb906d645588a10876229a075ccf9053a3492071c6770521025e1768941012d033626488eb087222ca04bc097023a0bb433a80e3186e0a4c32f866901d607e412a847f090603342c485f90c4e1f6a075c11d05da038c14980eb186e12ec45281b509021adc3f241b581c6025c25d8ac1114a117c24f85f101c7025c08e82ed0cea038c2fc81f9036a120c147866904d609a44b585ee836b038c08e809705da19d40fc8605036a139415684150c4e136c075856f1c0106d617687cf0a8a1a72071c097023a0bb42af805101c61f4c0d3805105da18f41a1845f0b4206d470082b7071e126c157858481c704742af81a700a2025c17685ff0356038c2a7845f17820a3c24d85850d6e0abe6568d6e834f0bb43e7869d0cbe120414740e3823a120407181ab034e117c263896b09360dd46b7852b066632b409082b30b090ab6272871684ab0bb43454251855a345a116c8111159072646c88e10a4a241a04bc11d05da025c61b829304d203ac271822d09020ccc1fe81c8845b025c61b866505da04741288793098a0b0c39a8269041a19a4335810b04f217c41fe88c3090a126c3578583114a1fac3228237072a07441ea822c84a30bb408e8097186e09a414980eb098a138c332825110ce120c1ad860d176d094604b8c370cd219ac08e825107fa121424d86af0b06229422f850a84a3) (ReplayFast.packedGroup 6 0x34a035ce7b005e0e640358e7507920f0c0bf8e7b1a2e02b409a8151028a369c711802b0d021b8c372809f2006021460383f11cf20cd463280e5050a175c05a8e0502d228a408d406b818a05fc09a815100d500be0148679005d01ae4da8da6805f00bc01484e6805f39f401484cb183639f426080299cf600a473e80e100d6229c0178e7703620ccc23d8e7b01ce345c0148e7d01c20294702806b18ba151c7198391071e3cdc247826f1c46176479986e90d02369c0a8817e84df013c0a280c30e4e03da0d8c0e71a2e39ec0148e7d01c200bc73b80a51c0a01ac2348e751186017c3718f7d0362151c13a8e33091e0d5a0d8c05f0dda1e34374877909a6142c24785e281cf0384034406b875e0ef473a8d17009e01aa052c0291cfa39ec1dd80291cfa39ec070802f1cee029473f853b114d029653a88c31e7900be07080291cfa39ec234837b07460a4c24784570796030416b85470a7638cc73f806906723e942568d171b4e05fc0d8802b063a04d40738e75068239e413780a5005d0f2e1498457005239f473d83a306f6038425b868511490d5e2ec812d1c450b5e0148e7d1cf60e8c07088a6852700a473e8e7b07460384148858a84eb14ec2988e7e83631a2401b83f905ad03860148e7d1cf606c414980e106ae0f141e582750a7611fe29b8e7e87971a6c2ab4357805239f473b82910d3a1ddc46c4291892a0a364458e0481c300a40d882931cfa39ec23480e10f022b2c6d3848f07320f1468b86810dd21de42698547041305fc71940e18052306c0d8829306ae0d940278e811cfa39ec070829108fe0f3c4ab83cb041239e41fa8da70c4a38cc2a388e511ce16c4476420998363a047f482090b86327c146447f805206c407e8292879722d445d85b1116d0a4e73e8e7b1cea230c1e58f4b1cf20fcc45985470a7638cc73f85310b3a05fa0d8c02913122f6c1ff40299cf611a424084791cea11fc26c829307e200a4062cfc71a2d00a60148c5d18be02b4018805f0dca1bb43b6878d0f360d441aa8e7706560cbc73c8e8113ea06c42b58e831c8603142cd85e088ff39ec29183f108fe021a2f1c71d1cf1148e73d84811cea00a423488a700d2345c018805f0dc61b947be876d0f360d4473b8015065e39e438e8a65115e123c2518e7f0a4603fc702402987360ecc73b80291a2d11fe2408e7507f211fc6d342938526120473a8e7b09b222c446783f90876369c46b847f8c4a011c6498092852739ec247847f09be0a4c2408e7507f2369c3128047059638cc09a814b1c46178c0338d168bc70584058805f0dd21cbc2a4817888ff120473a8e7b08d211fc73b80290e3a345c73c83b30062177e02f83f3065e178a23fc4811cea11fc73d839b0bbd178e64686e48bbf317c45084e5010e0fe46d38047059614bc04942df85be23322e4c4df0f750ffe29983ff1cfd104e0f68864863b0eac3b886808443345c056807518ba317c110831d03da2caa110c04b044e1034721899b17d2088473681cf141639a219cc04702a2025c7a243379a2e00ac027848f18be0cdc19c83350666172473c8e7704a228847a240a5809e0c5c0524341891e317462f8341066639e45388e76805f39dc0278c5d18be1784209802f07e2247a2edc3bf1d01175e06082848b9f029c47b80848b5b04d40bf45a78842169611d8e8283cf0fe40f345a392ce1c6c73a8e231bc640b473f806f078e39ec73b8109026e123c34487950e5e169a271c72f10b513262748912898f1ff468b40cb82ca058c73980cb1c0912ae38d8e7c87df12741f78e7688bb151c6318b12815701540b286950155109e20d8e78806b123c344402f9cda390c01789390069102e7118a2d1cf10fbe24784a108ce38120d8c421036100be68b81cf005e390a1efc1391c450eee1dd8e8087830e6473d82511cee0e6c0388e7486c70ee474042e787823a0215ac7ed042609a61208e68840b388c2558e0481571ca40558b3c821f0b2410287ce807b1824360803d05a619c45608c891486132413482ef021e20ac12c862d15b2131c126882c84d307bc16984c901e2182464486c105de20ac41782690356174c2e088f88357377c67881d31bd9043e35a840b0465029613782b4807b198405282d31f5a1a8434f86a30c120aa4530883b0afa06640d5834506c60b9c44e803d18f62ec437c870d0c3a18e43f883a507761bfc3888ea900ca2cd455e893b021e295a173c06b0d421a7c1f786c900f90a1e14386d685a70b4c1298c4085a70aa433882f7047e1d3c1ef42a38ae61efc2ed41db85ce076c271429789fe0f9a142c4810fa908b6535874d0545076e1de83ab1dc1075e4b0895c836318c422140bf8e56209c3968fc3017e1764534811a830f32443dd411790aa06c203bc01f00d6076c03b811700fa32dc12386a50c7d045e00f8023004a0f4c0c340778d5201dc345801f00d601dc37d86f1022e075c65b822d03be18720ebc01f00d601dc37d86f1022e1c6434f86f903ae08b403e8709047e1bdc2ef89d70d86276a116c7190de21a8433086590d3e0f4c7a3873d0b5a16444e741178d46008c12382410c461bdc7b682970ca208ec16786f903ae25e203bc22d0bda076c00f806b0046009403b8cb7022e061e3d382850e7901de00f806b045a1bc438c80590df20b4c03e8709047e0c5421380970dee)) (q (ReplayFast.packedGroup 6 0xcc68b89b51cea04b434080090dc61bb41f883f50f1a39e404181391cee03cc73f869118ea042671184e9005d03ce053841d088e20042148e331c0a042406480f282730f0c38e412d9cf6176c68b40ff800a378c24784a3150e381207ccd171c8639b40e7849881070cd4247807301060e641e183c91cee345c2668e7b1d0202b4340841d014a1b8c3d88fb707060e1c00a837901fe3814250812d1cfd020e24780051bc6020c0628a65094639fc70281710f2e3ccc37486810e36345a041ce7b01f2020a080c0051bc604f42a0805c81f3123c19a8e7701f2029c0028de300660184376878d083a1b8c7db8383002a03fc70284a11cfe016c0398101025b091c07d8e72820339dc20e848f000a378c01980a700c21b8c7db838706f23a0207fc7611e6610740028de30bb2164c6678e231ce639fc14b824704720fc474188971cd903e673b83a309560942062c399018a03e404140c5873239fc07f8071018903fe1cc83350e3a04047a584e909f639ec24780051bc6107c0968e05082a10fc2a080ff1c66369c0a38aca825b0e6400284a300522ee4022837282030e6438e848f080a39ec6d380a7083e03fc7028071005103fe03980051bc602dc0b88bf6818b345c07c83990e3a123c0028de3005a388c07f83f1080a39ec0148da7014e381409d80c5010903fe41e83350e3a303c2ae8f4b12362f741b886af179503e61cc8a6505ce39f2017c0051bc604ec05c86e30dca027c801811b000a378c09d816b1ce608fc11c802e81e70fe473a83f1000a378c711813b086e03f468b87f3041e03be0028109191605fc00d84f30a220ffa057c23b1cda02bc0bb40d3891e125c4fd8e048183111c5998631017f169473640ab820205d420940a380be414c28540a181e203bc026873481370f9c63b83f11b4e029c220408380e2345a035cc5f07320f1468b8e81015a018c3d886e7192e034c29f406387e21014213844080bb028434080a30dd239fc3978754805f39a40418e6c805339ec68b83bd04a2128c73e40098d0202844d940058052317462f8e7b00d639f402e8e75009e03e473f80050a8e38cc00480c11e523e94445814502a603cc242852112d60c12004ce0500d600241fe802e801300bc73d805d1cea00140358e7d0a8e38cc03180f91cfe002405540638732026c210841d086210d42d38e831cee39b41e28e8103da345c34c86eb0eb20ad412783d71b4d001607c8e7f00ba39d40358e7b005e00a462e8c5f00c63814002841d1cee0f142d381ed0d3a1ddc4e14063809e03047948fa5111603cc3468265090a129c246400581f239fc0028009891e14da002c00501f239fc02e8e75009e39ec01783990052317462f80ab1cee00240b781691ce6388c0618145025a29ec0318d331ee213a439a83111cf2089c38a83f51b4d02ae02e8e75009e39ec0178333078a345c05688091c46030c53d8207004d00260358e7d1cf600bc1cc800100121b8c7e383671a2d00167e3800480133edc7be8383002a03fa002ce7b1c66017473a804f00d639f401783991a2e001400481b11b4d00260588f7505960fc42028e7900f2106c22087b10f5e1b9c64d8b13146e002472183dd113a087c61d8e6d048e02ac73940059a2e39ec71980f91cfe017473a806b1cfa00bc1cc81350146369c0a58e2302c2221400280bf1c09028e058802b0d021b9437490030e5e021460380a307e2102a002c1351a2e03e473f806b1cfa39ec01783990296388c0b088850e5a1cac39786e7104e2c4c002811b09d23cf473b8761091e0a4207cc06b1cfa39ec01783990a76107c09c81351f8e345c05680f91c66059c49f88df0e5a1cc4373878d0d0228dc2208da71c860fc41ba81ec81f300a407c8e051f8e030409c806b1cfa39ec29d851900ba39d40278c5d18be05440a281531f4a222c6d38e2317ba03cc1328485066e118437088dd06ee0c4427584031cf103e609c81351cf6107c0358e7d0a7600bc1cc8171092603e468b826f1efa09d407f8e33000a0d2a07cc06b1cfa124c07c8e7b0a76146402e8e75051a00ba09cce7b083e01ac73e853b0a32017473a804f005e00a409c8e331e523814249827504de345c146c3c50966233a137c493073209bc7404275892605c47be87d70e7e14a471184e9025909be056841f0a761b8c3d687c7192e111c2e884d4836300a440b83df108d04e60b38e7b0162107c0358e7d0a76017473a802f07323f1c68b80e708820fc45658da700561172073c16709c61eca062cabf0bb10176062806b068a00bc02e83d081c31a4473c80c7899214c2052cd1718be1b9c070406b9cf601ac06280a51cea38cc058802f0732017c376878d018e04e40738e7f0a821e92073c3ef01ce0a3209cc3f107f20b2c6d340e782c639d402f86e90e5e152442d40c7814a39d402e8e33005e0e6409a89b51b4e052c7118161098d029671980b1005e0f241e18d171cee029409a80c71c0a03048168e7f02ce15040bc872f0ec2123c44540c7805e0f2468b80b10732317c06386e901c31a0464b8da703da034e0e8822701a5031e09a872f0d79029601783c31cee0f2468b804f1c6602c41cc802901de205c05a80c70182388c2b28e0508ce123c24b8e7f0a6613a40528433023604e46d38acb080a2d7a052cd1718be1ba43408c971b4e07b40e88f75044a) (ReplayFast.packedGroup 6 0x317c01f808f026a00840aa8e32807f00146f18e7d08da00ec1d7803f0092345c721805f0dca1db47cd835501ba01ee0d1844e802f00146f1800d1c4602e402e8da71cfa005c73a807b012a024c5238135003e345c40d82ff07ce1c0c04c84e9112101ee00b8e7500ba369c107807b003e00fc02483e91a2e390c2ee82011cd206140fd87450dce021602f8e7a80f7005c73a84fd000a378c0068e23017201746d38e7d18ba317c048813510361c0c04f80211c66055c00d83eb06ba2684274811b02d205ac7028e73122e041a010c0051bc639f40068e23017205841808e7a80370bdc62e8542802f01746d38c5d133613d448f8acb05ee150a006c05d1b4e00140068e7f09fe005c09a8d33025e008400d8023019e1f0c048808f0b6e232420481ff05d2091c11c8c43045d005e73d8e7d00ba369c0068e7f09fe31dc73a83af000a378c236803b00f6381405b881b0e061c2c3688fb70f0e252473b8f4b122a0fc41a88017010a04bc0a38e330a8e12c2042c5dd059a082c0fe8e6880f7003473f84ff01923e14083826d061a1b82006ce7b00ba369c73e80051bc614ec017809b013a051c719816700f602c40bc872d1f86253c70280c9001a39d4202808507d10036058853b02ce05e439687070e5200146f1881b00160034007409d813601746d38e7b005e39f429d80051bc62ad42028e7513e211b4499409b80ba369c73d802f1cfa14ec20f80051bc604d455a83f1080a39d423683af013611043d887c90eee135a04dce7b026a02c4104402f9a2e02b401740858bba00fc5238027041e08040c082031cd207ec27780ae80f714f40028de306560cd419d8e751cee11b41ce84910139017602280351c6501162d68008806b00146f18033827a0022017cd171cfa39ec1de80051bc600b403086ed0f1a14ec20f80c11d0100a61db801588da228a004c0051cf600bc00a804500a2017468b80091cda3a040f683bf0c7224344878997041e084c53c8e6906b203947fb400980ba00146f18035016e381400a802900ba345c00a804500a200146f180350172388c00580b51cf6029c01980090d020fc41fa86e71cf20cd43d38297031639fc734841f020238cc18b8e7302e62ca2039c6310c7202fa02ec015008a01440334045802a03f403d8d17000a378c01a80b71c0a00543f980298732094401480d0806b005473d80051bc600cc01a8e7d008a0cd402e80731a2e002434087f307e21b947cd80db08d2021403d8051079e0dca042c0051bc600cc73d8015006a39f4022805d00e6345c34086e51f36036413c80db08d21fcc107800907e23fa403d805105fa15e40428e6d04263fdc73440858bf61f4203dc07b01f208d44b14073802a2c9473d8015006a39f4022805d000a378c0198e7700e60fc404280db0e061c2c04f878f013639fc248853b09a5026e19a80051bc60a5c63a83e91c4613a431d8c731c6605ac0888e72810b011400a833500e60fc423485e907d23e5c56040739cf639dc20e8015006a39f4022805d014e00146f18033010a173c37986f51fb61c1c3c680db088212fc1c38e810c720de411d8e6c80bb0e8c0628e76808b00d473e80151cf6029c0028de3006639e41fa80850de61c1c06d80451a2e01741cc807080bb00540028de3006639ec73e8e7907ea011468b80a7010a1bd43c6841b088212fc5388b251ced01161de8008806b39ec0028de3006600d468b80451cf20fd42ed8008808b00d468b80151cf6029c0028de3006601ec04181391cee09442c480090fe61b8c37683f1041e3df43c680451c6601740398e7f199e38144fd80ee80e70014053807b010604e473b85890dda1e3420e833501361a44084405d810604e473b843b01e611fa022ce7b002a152402e40358e3600560178e7b00f639d44da8d17002a0e641cd83af1cee39f40a9871d0822033200ace7b1cea1f3437987071fb626d468b80051bc600cc0228e7d002a11a4235803501b201cc73b83c702a61382039c7cd0de61e247ed86ef07f201cc02d8151065a1a2408283530d9e19f40cd85af04c22f7a01ac0051bc602dc05c8e051c463ce44fd80351ced00563e686f30e0e029c01981e7002a036a022c7cd0de61c1c053846d103600540f3402f9cf6029c0028de3006604b473e802f1cea0ebc23687cd03ce1bcc00a818c805f04b473e862f1cf600146f18033005e39e41fa841b0776173a017c02f066604b473e862f1cf600146f18033018a052c73f853b083e173c57583f11a2e3d2c02283c51999052e01780c50666052c5928d16829700146f180330d0200241f88f4b052e0422017c12d1cfa18bc73d80a7000a378c019807b1cee0e8c20e85cf07e20fd473c8335029613d414b84fd18ea388c24384e902e2345c017858882e30cd42de85e8829739ec73b841d1cfa18bc73f853b15d603f468b412d8c5e39ec0028de3006604b40a581531cee054438d8e7482a310740a84153814e00146f18033078e12742518e7f1c0a03fc05b870f20063e6c3e6808501b639d41f88469008a20da0a5c12d0c5e39ec05380051bc600cc03d814b1cee0f1c38e8e7907ea106c04286ef0dea1e0c3c684450e360f1c38e8e791cf639d4208891309d214cc73f851b1161052e3178e7b000a378c019841d029639d40a8c3f90736173a0a5c71b025b18bc73d80051bc6)))) (q (q (q (ReplayFast.packedGroup 6 0xec19783f30146110468b87b1078e1e2449a8e7c8023009c73b8399006a369c0058e7b0a82059c0028de3078a345c008806b005d009e1cc80351b4e002c73d85410162059c0068e790662009c73a80331cfa12443b787951fb61cbc3d880631109009e0068e790662002c73d8541016210941f980a30882345c3d880271fb61dba019c399006a369c0058e7b0a8202c40b383c9014a1cb43d8806302f100be09a8aca804f002c002849101a6125c02e8e7c802300b4589900f1529002e0068e790016106c73d400b802239f400582e71a2e00d40178da68017009c7398165001a39e403c80051bc601d4019808f002239f40068e79000a378c02b800b00b6381473b8e7b006a369c0228e7508da0fcc01f408f804e39cc0b280111cfa003473c80790fb21ca40be85471cf501d668b8055005a02a438f8b1280c704d40318aca808b0f1463d403f801a39e419780051bc600ec1a887850f161e0c30a83db01b613a409a81371f7e388a019c0b11cf5009e0088e7d001a39e40028de31cf600d405885471b4e091c74180271a2e00b405183bd16262bac73a86e30dda18dc02586d10f1a39b4031809318160dd41078e691c8606143ae4027802239f473d80351b4e091c741802f0162151c0138e77001a39e41988e810c622fbc7ed87b10e09009e1238e83001a39e4013823f047239a473687410c6e1ed422f877f1cea188419983c512bd00be1cc8c7a804f0034123823f187500460138e7f002239dc017803f1ce900be73f8027002239dc38d82951a2d009e0028de31cfe01d468b802d01520184371800d1cf2004473b842300b601e40138e0502c61f62013ce7f008a00d46d3804b005e00cc2c580111cee003473c8423066200146f180751a2e00b405480610dc63edc1c2867d00b612f403c8c5d18be023c0b080cb02ca388c73980c917da091c1558e83101a163c01381810d9e02ec05e87c508a9023e0068e790846016c03c87d880eb01140178070809331ec68b4045801a39e40088e77084600cc73a804500b601e473d80b11f5605840b18204808b003473c801b1cf500ce0088e77001a39e400280451bc500be0088e77001a39e40028de3073200cc0178045891e12844a180991c0900ce1cc800d1cf2004473b83310846016c0028de3079239ec68b8e81016200b403080a50dc63edc1c28379048e39cc0b28b2904d100be0088e75001a39e473d83f3016239dc7408073095e1ebc00dcc9b018d00460068e7900f200146f18ea9093a39d401d832f1cf602c420d83f300220e641e38d171d02017c64a86e30dda1e0c3c680e11352388c2e3816111fd00465f58c35093a1392006c0051bc600bc719800d0066369a006c02f1c6601d473f8167012239ec03a8409080e006c73a8c5d18be023c09a800d008a1b8c02f8d171e763fba006c0911cf600bc71980751cfe150420f80111cee02c41f8800d00921c7422083c701ce345a03ac0111cee00bc719800d000a378c532849d00ea0e641e38e231a2e2954153408f805e38cc0588e7f011e05ea03ac49d0d2100460178e33012239ec1f880051bc6006c73a80111c4601d40b081370736107402d80b1103e1b2c4104011812210242038c5d18be053c04a84ff1cf6006c73a839b083a00bc71980b1127a38140b18fc9002102560488e7b003639d41cd841d005e38cc05883f1000a378c73f808f02ce15040bc8441026e1ec47118fdb01a61a22048ce7b005e38cc00d8e75001a00146f18091012a123c24e84a11cee381420e839b130e026679a887c812b024473d802f1c6600340028de30092025473b8f4b0e3a319c27483c71c460a9c68b4095812a345c5238ab5012200bc002869102b2144429840959cf6107400d8e75065a016c02480910a3200bc71980b1000a378c01d83d300be2ae43718fb7013e1a2433e86911c4601d405c8161026e1fdc08d861b0d9e3c54229825f0aa63d6a048c02f1c6639ec0588e7f02ce15040be808f803639d4006872d0e521b9c022805f1a2e023c73b83c70e39023e39480450092006c73a872d0dce017c68b8fdb1cfe00bc719800d000a1a24069842900bb168c7024049803639d41cc839b0e3a39da017ce7b0092005c0178e7713ea3a0402e8e05003639d468b805f0dd61d6437380ad00aa023c73681ed1499023e2d38239046a39cc0d28e68810739ec68b80ad00aa020c739816f011e169c11a8b291cd1023e7408e7b1cda07b431c862b10c5020e7408e7b048e08e4741864303da18c4431405d821a30d4055402f803639d400b8d1700be1b9c0568055009200bc70289fb1c4601d402e816d08fd017620e8fe0805f1074024802f003639d400b8d1700be1b8c7be86e7015a01546678e7f0d22388c03a81691fc100be002802f1bc5012600d8e75008a1b8c02f80171a2d0116247801b1cea00347db8f7d0d1239dc24e80ff1cfd005e0228016807f0e7c740401b801a00146f1801b1b4e020c09c8e771cf60024053813b1c461c6c68b82510b0a1b8c4fd8e0508521a4473f402f816e02e470289fb1c45006e0258405012231dc28884051336012c048833500360fa2010c05d002f3de46d3400d80ba369c7bc800d1cfe00bc73d400d802e01746d3800d0812101c62e8c5f1e7500360028de300ba369c00b84051cea39ec4f8840907e2003471180b918ba) (ReplayFast.packedGroup 6 0x1b2059c04f091e3d74341806f015f136c56b40a38872065a027c04f184e26bc36289aa809f1ce4027408f847a31aa027c04f00e5011e0dc80470461013e1ec804e80b708f40c882430ca5013e61383951ed21a7415c888911a619fc1648057037e02cc047805b0b16013c0518069015d016e17c8889047a064446d86530161013e34e82b90592015c02d8f69111202cc61587630f961edc469867f037e023c2c585c1068a0a04468804f076a236c13988d4809f1a740388f691112162c1648e9f009e33ac1d58de6809f0be43a5804f01da236c06182fb05ba020a059c8d31ed21a7444481bf00b62114164805701aa035c45f806f01660e4c2378c7881673da434e88890b16075c11e81910486236c32981db01630bec04140af9bd237ac1d78de480b71ce402d8c2711a502ae2bd81b2815306841a7827f0ec61d943db82a2813310f440a40778342026202dc58700b6309c2c584db00e20e541ad405b87b2140402d83d900e7236c36288ce80db019c2ab405b984e016c03b805b003e01b42c380250b1602a4237897100e501de00f806d0fca162a02dc06f0b0e02a42c580770726016c28a86af01562f244c280e88157161c054858b00ee0e4c02d82550385016e178866f03f21c84037852f03860dc435f805a80ef3da434f86a100ee0fb403782df0e1102a65e984f8806b1a2c1218237006902960df82bb0001028e276838d076e0eac74540a195561b1454c409f8d8a2d6a04ec0d71089026e232838e8133067450c40958b561b1a048c0c314f60514050408f84ba202a042c34915ad020e44f86c5113102060e6800080ff0fac032407985da0b243e781ef058101d606782d480e70e6408e406b835e06a201bc03702a1018e34f86a100ee1f7200bc59505523dbc30487e7002d01862b8857f1a96077474440158d06311c00b80151eb9017e2fc862714da25ca02ec05d1256251202ec5b30b72251a015c02b006236fa02dc2f1024606d202bc01b1101015643d87bc8097075466d40499b4a36a40e98ce6803300644c04005800a0002022c9e112de256c0d1897c807f067c4e68a2f033a299a01dc50f0c0600fc025803b0d42011403f83e30b6e012462b400d85420032025c60307ca18a42f940498d5a195c17040458cea2f1201fc6031f3d00ee301850f18ae19540d6803b0a1e180c207403b8c060ba412c803b1ee608aa01dc03b0c06143c17486a10d6a00fc10f8cc8807f096432b860305b6091c320403b80760ba4301850f0d4213fc35a82e90cae3d3c641403b8076143c35082e90c060864281403b8242070403f403585e20c9a019c2b9093623bc42e8c350f9e1a7404b82ed097615d40e688e70cbe196c25e84df1f2e233c14788c103da0354226824908e21ef43db8417090601340cc809710ba07bc4368be311ca17540d488b301be0204423402f893615ba016c6c5112900a62818132804f29bc0f640218f9e1a7432d868509ee20ec270401b8d8a21da00cc6c512f5005e6238c890ac6014441b40158786158a005c5510c32002a008c41d097100364378879033a217a005c1f704c60b42004c009001635d40f18e66801707c40f28d1280133aec69a81eb1ca500164b287488003002c719801507e2004473a8001001239ec0068e7907ea369c5658c5f0666012c0108d17073200146f1802d015a01843728f9b026a366c71180b901b611a452f8376802b008468b8009073200146f1802d1cf602b403086ed0f1a003473c841b1d0201cc2214011802239f40048399000a378c0108d17005a003473c846d0bbe39ea008c009073200146f180211a2e00b4000800d1cf201e41e18e7b1d0239d4056805f01460fcc1978c950dc61bb43c1878d122626a427485c71e9239fc28f88068013008468b80091cea0d8c00b8e7f0022002473a80211a2e000400a80ff1e661ba404240158022002473a80051bc639f45de8014802f00440048e750042345c00080051bc612742528e7d091200a2008ce7b001a39e40048e750042345c1d9805f01461b8c37287830036244c3998e7e8013000419988351cf63a040028de30042345c0168001001a39e420d80ad077e01842c586ed0f1a00247028a750946030473f853b1cf900260108d171d020efc0028de3005a02b403086e700020ccc041839080030f0400881350012369c73d8001015a005a000c00d1cf2000473b89430f321bb400881350012369c0028de30d72005e7bc8d168023002c1044001801638cc0bf848f0002317462f810d13f609c415b83fe8003002c71980170001003e27485348003381473b800d1cf200146f18d17005a0004128800f1285000668b80011c0a39dc24784971cfe0a540028de3005a003473c8e771cf602b403086e30f06295434740019c0a000473d400f8f2a1e6479986ed0eae1e5a000c3f1000a378c05b800d1cf239dc198805b001638cc03c83f507e6369c73a804b1596266c6cd81571c4605a400780ad0166345c736871b043a088c73e8e691c86125400081850031003e0b48e77001a39e40078fc30ab5003e0b480051bc6003473c8e770846016c0058e330f2e125473e871b1a2e09440168220801700d46d3801100160154024400b801639ec2a080b1001a39e40b38079001e0e02008c00b1cf61504058800d1cf210940028de30732009c73b80111cea)) (q (ReplayFast.packedGroup 6 0xbb4190832310fe15d429b823b04a6191c0c38097009e043434583c3078e0e5c25d87cf0046007c195833d067e168432f836d012615a42be8bb50d5e29ec0a38ac5005e02043ff854f023604cc02c803102f202b43c2878900d6015476e402f804200bc0d184ce834b30d43dd406180c21b1a0d1c1a308e626aa0d1c51b0a4a27120d0cd3b1a3a33d414d802e830b147446740638326051429b8062823b04740c240b385e202ca0cfc479028a04cc0c24195823605a42a7417b833e065204fc09f0a4a172a0b1c17b02c605cc69f417b82f6350a0cfc19f1a7205ac761419f82ea05a469d414f82a2053c215419b9c5e3c3c2758f0a832f358c2758d68832b3b1c69f816d1d95064e61487ba81670504059413382663b4a066c0cd1295005e04b8609002d02c619282ef10d6092c0588eb08323127c730816b1cb9063e6b881e91a0106360c68e371c7a058c682418d831a05ac0b98d06831b340c0b38e3882673b5c2758e26815f0d94237835f06de01c405784770316011c498813283171bfc0b9870c82670d9403880af0cca062c23b84810a2a0da41b782f110ae13cc0678133124214dc0c2418b8bf616fa005c083109620fc428884100162132063ca8f02c6031a0c2c13b00fd05860b0815b0b7a25545ba418182b62e3a08fc181023e05844be418192fe056c550417d82c220ba0bdc16b1db101e603c8edc82f30e641a9417786fa2b5a0bac39b15ad05ce1d28ad682e310fc56b416d87422b5a0b5c3a715ad05a61d98ad682cf0efc56b4163875a2b5a0b0c5c115ad056e2e68ad682b30ec456b4157873e2b5a0aac3b915ad054e1bf8ad682a3174c56b414f8b8a2b5a0a6c4e907d904ce274813281af141406b414b8a0e035a0a3c50901ad049e09380d68283144406b413b8a1a035a092c6a101ad043e176810e80230e6c00840a780421aaa008c0a70021031e09280c71b5608446d740c7818e085209cc2770ace011a09bc1b303560034097cce903c2373a096c0e1020904967248da30426393a090c12501ad047e2d98ad6823b116406b4105828206da060c77501ad02d62ac8046811b0bc428b810480ff140c06b40639236035a028c0511066285426881b6807700ec35282f104a608cc7bc803b0d4a0bc4129822b0eb61be4031807f050e0c94120830a80ff1a8434f831507d601f201dcf9700760472031c6a101ae1a7c17883290642047c044808d1b3614d403f403b8d421a7c1788063018201f47a3803b15ae02d40a6894c816b0484178807d0d4e1a84352869f0d4602d430f8ac90ff5048635382f1063e088c0ad815f0516207201dc6a10d3e0fac35386a10d3e1a8c01d808d0c3e0f843fd40c1862a0c4c14386f9048e0c2a031c1ef05a6018c060807d062a0c4c12182870df217b418540c18d421a7c7f487230799018e060818700c50306178831506260a1c37c80c10615047605d86fa82373b2476284eb1c49044651589e904f62802085ccfd09d6353a02ec05d15ad032606487f4821303242954107819214b2082c0c905e90406064830e81ff032433940fd819207e2003c0c9000d03ee064859681f3032450740f781922ada079c0c90fc103be0648c0281db03244dc40e98192064a073c0c9032903960648a0481c303240c740b381921ad2023c0c90cd900ee2cf87770076144c4c480470a6607247ee83a901ca1dea023cfdd0752172402380e1016600ec4c485330b7e1514072cf790e2500ee1b08775131203947ee803b01ee0daa072c5391fb903861d48fdc80f701ec22540df8a1e035a06ec02101a9036e064845081b30d3456b40d791c61b1446e40d5837e0202069c8c11f1621da064c777019103362168950819319bc12d4017802e3222060c23b085d02ee01086c681530c0c060409f813e2d4a03cc5911d9901ae05d80fa80ab02ec254404d81761b6a020c0bb202d00ce05d9018805b0d3c0d080210152192432585731f820102015ccd31055008601084f100423f4a013cf9709750086017849b0572008406682ed005a30d40e6803309763e5c15981bf004e34942da81f4804f0154017802d019a025c02784df057230d4019854b0cbe2ed401382b3037e126c17681cd09763e5c0f68317004201340f785a10cb201e427c8377012604d41cc81f30056032202ac02f005a03342ba82b9186a00cc15981bf09763e5c24d810b05da073467981f31c15009e066802d09760ae461a8f97093615d408582ed039a00bc116858303be07cc013402d805e0afc12d4027853233ca010c601005e0afc01682b904b6015c010896d0a96025c17682f3006601ac7cb865f051e009c06a80df04920b0c02780970a96196c64c834509be12f40cc82890d8a232c45e805508e9033602b802d819a0aec24d802c819b0aec24d888c819714742928a8c8193289c71a408185da0b243238080818f084c10b8e48818b076436340c383de0bbc062868b0185031606282531f2e0bbc190823f045103167bc82ef0d1603140e8822303d903160f7882e8187094c0f6882e818334946af85911ae902fe4808282817b1ac42068a4b02be030c14240bb90461b1441240b980ae402404140b5a05208ca059c6031fb9012e02585b50b7623ca025c8f10b8e23e2024c049009633640f08da0809707ac025406d83aa27aa027c0b30e72013c24787a9003e) (ReplayFast.packedGroup 6 0x942de85770bf6011c0058087158612d2012c7bb0012013c26f802100e2064c237818d058e1a4c04b802901f211dc079800708fa17f424081b3142a20cc0068137009204e40c8813d01fa0172011c7bb009e137c003800908ee120401082c70d26064c237809706d206cc6ff807108fa00a4079817f031a1b1c00685ab026e012418c813d03220c1c02e40218f76013c00484df017601c43dd8009009e137c0c98c3502c611bc010401391fa235c47c81531e0d00263dd804f09be01bc004400f82fa053c0c04009801204ec0c98a550f76064c02784df0276003c00c80271ae205a477e400f8032004a004c7bb000e013c26f80970326026c15240078f76013c26f800f00de1a4c6488007012e008c0128009005e05d40b48d5e805f3c0c0b68d6a80131eec0118009009e137c007806f0d26064c648810d000e04d404b802f059a00c471e8e191ad61af43958827023238bc0938a5500323c3a018c7bb009e137c04b80071922003c349806f006100966ab8ef702d600c477640238f76013c26f800f00de1a4c6488007012e008c012816702e63534018c02f01b60bac04340259aa21b1c0f081f11d1a08dc75940238f76013c26f800705e2003c037801f00121a4c0c98c91021a025c0aa815702b233dc6ac871d005e0bac0be8031004a039410d8d1f0a6e064c6b4811d004601d416c8d471a560a74065813080631eec0c984df071d00be0c98109003f187437e81590e1900263dd800f009e137c0378693000e002400f85f5005202d433385a9048a3ee2014c18b0c39007e3dd80090326007c52a804f09be01bc003871d00461eec027800f0d26001c28a84df0326051424585e70cce19ac3ef808f0f41008e0118027005200bc0aa819719fd00be77784eb1c5500a60b381590215009e013816702b23552013cd6902aa3bd2004c7bb0326013c26f83950011008e0c786cd02d2066a004c009003f001c03180c080131eec0c9804f09be001c037853700320022009cef51e1e05546b4400f8f76145400387cf0cba122c178804f09be064c106806900c6295405d87bb0326137c0bd871d028a06540cf4009801235546b481751ab90026004816902d63baa004cef502da3c02003c7bb0a2a0bc40038831009e137c0c9806f0c3a2b340c540078f76013c24084770a2a0bc426f809703261a94648801f0d26008c00486090aaa13142fd81c50ac6130c091804701d2001c13b40098f76008c007804f09be1454178801f00de1a4c15c81930d4a120423b8345012e04b40138029011a036c07b840d00a603fc0ae802f0242033c023882f0b5603ec2cc80090062004c063815b0e85004e00981108063295400c81ca805f0d1c0c9810307f603a43d040298f76008c027801f0d261a9423b84df032600a42ae804701a217d2014c7bb009e137c50a8027012e145423b86a5003e1a4c0968023001e064c648860d00521eec02784df012e145423b86a5003e1a4c0968023001e064c06885f501de02240ff8228805303240448229159a022a013c023001e18aa011c7bb009e007c34984770d4a3244079800f004e008c01485bd0af61b7441740298f76009c011804f003e1a4c23b86a5192203cc007851505e2137c04b812d0dba20bc1838028801f1eec00f804f0902145417884df012e0c7c00740298f76013c26f8833142a007c3498c910d4a11dc28a82f1012e03f417580f90271009e3dd804f003e1a4c23b86a5192203cc26f851500de025c1898315017a1b1c2d5857b00a1008e3dd804f003e1a4c23b86a5192203cc0c984df08de1454178806f021a120404b802f14a603cc0c980230052009c0738d2519e233e40758d6b1a96041405b8737083a05bc6888171006600e40c18177009900be0c9846f00de043435285bd098a17ec2bb862d015e02a40758d6b15320264554402994a6008c0138d2519e233e40758d6b1a9634b405b8737083a05bc0b8804100663dec0a98c16804f047c0b98d1f1a8e0a7467b40239abe33d468e8d45053a047a010c0211a75007e3dd8193009e137c61a846f05e2324408680bb00de1a2c00f802182c63b3c0b38eca803f058c0d0400f82be02f440240058f760b1405d87bb003e091c1218239001e15d432382670a6e05fc01089690f76050432385750f9e001432e89f500fd008600f82390042090c0f6401f85da1a2c010801f00c1003e3dd8647001d006600c858111dd00662928184801f1eec0118027001e006406a809e804f003c01181a2801f003c00f8ebf0472090c7568001004203146a040198f7615d400c40238aea1eea00cc00f005e007c75f8243000208e475680211a82076400c4021804e1eea00fc7bb05f20bb42ba86470642061c00f89f50a6e008c014802f04ae08ec4178021010201e4050402f81961dcc54f40298f7615d417c82ed0a6e008c0c3810d0c8e1a2c47a81a301ba027a011c7bb0ada1eec011814105da0be41918bb5028a1e8c06b402385f20bb40bf8322803f0be4176832302fe008c0a080bb003d008e3dd82f905da0c8c43f85750a6e025c02784df004602445da866b04d600a2011c7bb05f20bb419085750a6e095c0c3810d0d16052c00f80210086068c47a82ac803f1eec00f85750a6e0be41768321047608d40c3810d0c8e1a2c3e780050cb6027c2fb88f519a22a9a00fc7bb05f2))) (q (q (ReplayFast.packedGroup 6 0xae400f8005000e2b6401f80be8017001c0008005004203c4363800b001a00bc2de8259001e04da006c033000e001401080f10d8e007c2de8259026e034c3628fb48017001c0008005004203c4363800f0f210026005800903de00ba004c00b03de1eec00582ef0042008c027800100120ae400f84bd000a001c0898013038e003400e874701bd00363dd80010026013c00586090d82003400280070042008c08982ef01e21b1c16382b9003e12f400a802b003206641c4808515062c840be87e880271eec006802300020ae400f804f097a004c00b825d0286021406c8b1a802f1eec00280070042008c00081130d8e0b1c014801e80271eec00f8005000e008401180010226002c0278009058e0ae425e879f01be09f4449400d8042008c427400b8042008c00685bd001600bc42787bb0d8e008c00082c70572007c02784bd02860e2412e819d13e5002e011800d0b7a001c46387bb009e12f400280070042008c000800d0b7a044c00f82b900260a0c3b287bf1eca021401185bd11720084303800a80270d1400685bd0d8e008c00f8007033206745218a13010a2822006c005001a005c00281b3000e008407886c7004e004c0ac8dda804f00140d98007004203c40188dde802f1eec00280010366001c01080f1058e013c15c801f004a00b438d80171bbe21d442480a310d5005e0138005000e008407886c70026005c0f882371ba100b60028007004203c43638dd70026396a013c005000e008407886c719d2004c68840258f76008400082c70572007c02784bd000a0114013889b121100863dd8021001213e401186bb0f76008400484f909e10086003813f0f7600cc2de8021009e002425e80250ec61d943db87bf005a041c0a08d99069e04a2016c7bb0d8e007c02784bd000a0034094802d069e3122012c7bb006616f401086c70002002416382b9003e001401a800d02523ecc041812300be17e405980250b6a21c426e888e806b07bc019c0230ac1002e06f800a804f007c002800700f5002e3dd804f0002002400540238d960af2005c83107aa002a00ec005089200f200ac7bb000e0052000c7bb1922069400e8007000a00041c586c7003e21d401a80a480031b1c3dd8023004e113400280bb034a007400f804f097a11c43e0876701720b94648868b0002069c4f1856e8047030c011800705622cc44d18033000a02ec00e80f1003e28340ce8dd3036616f42004033800a001c00e803080471eec00e801f00460f6404e87bb00460f6428087bb00460f6436380050176007400380f1003e16f406181b300ee374a018c46301a500be0038b3e80532a0c0168aa2803b00a4361801d125a00a600e8342804b1eec00f804f097a0522011c7bb000e19e200ec7bb000e19e43dd8c3507b200740108073004a009c01183f6804f001c09f40258b7a04a2011c7bb009e12f42a685270b6a1b1a010c8bd0d8a22ca00ec01d0f75007e0028056803b002427c40058f760b24002401b8d621acc00540198356005e036812e801f1eec00382c901a61eec164800708c5002e3dd82c900123244003810101da1eac7c688310636002c363800f10ea020c0098017022602c456c40178b7a2b640d9800d05f6395a009c15102b6044c2de8848801f1eec3d580830f76002407682c9000e03c47c686c7001e18fc08087ab0016004c00b87bb192200640a886351bf5006644982fb1209005e6fb81f119dd002e04187bb00163244164800701e21b1c3c88013002e0c240f881e519d1005e66981b30f72062461f8c4680271e4411e8df319da37c46f781eb059e37446e187b90255003e122879080171eec16480070572324443a80830d8e21ac1318ad90cf60bec2af81bd053e1dac3af80a7003500263dd80070d461a943538125021e00241ec8a55001603c40078713144a1a5c041811515b1003e3dd800b1f5a19643e786a70d4a043c00380f1009e002433083c91ef215f420c800f1462004c18986d512120072009c1250d3e01f47e5814c801f0c54157400b80162494033400b8f7600241ec812514aa0064389400980de00a43dd86a50d4e043c32c87cf001201bc00f40098f760dec09286a90d4e013c0388ea90e7a1c4c1e984eb00ca01f45128ccb06260c5401d81170dbd001e3dd804f0326137c003800900e2002c0928a250052295438e87e280171eec02780210326137c005800f002e0024177809708fa1a4c23b812d00e2001c129817f04360252007c7bb0016002402784df012e1b1c3dd84df03262b343dd80710ac606cc006812902b63974688816b1cc1002e3dd800b05de064c02784df001211bc01080710d260b1c23e8477005207bc30580f3038e014407187bb009e0084163819300160bbc26f800900e211bc014860b08fa071c349805105c607bc316847701e63e342408007063e08940c686c7001e06ac024824d002604f430880cc8017002c3dd804f09be025c004802108fa1eac05582e5032611bc01183130d8e0094006819102c2012a012c35f06de116a011c7bb009e137c04b8009004211f43d580ab00b61eec02784df001201c404a400b8f760084163804f0326137c004846f00e21a4c23b8097005203cc00580950f7203844d3400b8f760084163804f0d26002423b84df00e2064c23780230052001c23e85fd09020c7c18c80ed0d8e) (ReplayFast.packedGroup 3 0xf1c7bc83d9000a001c01080f10d8e007c006801300ee000c6ea8ddb1b9e37640138dc902ca163419681ba80231eec00a803304b216f400582371f2e002402783c71ef20014003802101e2007c06980f50006376c6e78dd9004e1634008400d802a00cc12c85bd0d8a003200ac0170d8a005200bc00b1ef20014003802101e2007c06984f1000616f47a081ef01ea06cc6ed83f9116500563dd8009009e002c1e38f79000a001c01080f100462b641a180030b7a3d040f7803f0366376c6ec8a17006d003e36280071195002e01080010016006c00740138f7600241ec8021013a007a007c02102fe086a006c0210002)) (q (ReplayFast.packedGroup 1 0xcc0028009071204fa004c0210585001600185bd03de0092001c003001e0042001c7bb0022005401982590b7a000400582371f2e0c4c18f8009009e) (ReplayFast.packedGroup 0 0x1eec0278007097a007c00082b90006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27934 : (runProg 6 (evenMask 217) (s27934,get4 s27934 0) p27934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h87 h96 h104 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s27934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1053 87),Z5232,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1955,Z6158,Z1955,Z1955⟩,⟨(R u126 Z2809 126),Z7185,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z267,(R (R (R Z4798 u12 12) u76 76) u127 127),Z267,Z267⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5457 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2177,(R Z6488 u116 116),Z2177,Z2177⟩,⟨(R u57 Z3034 57),(R Z7595 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4900 u12 12) u76 76) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1577 u23 23) u32 32),(R Z5706 u127 127),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨Z2339,(R Z6777 u116 116),Z2339,Z2339⟩,⟨Z3390,(R Z7824 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z811,(R (R Z5101 u84 84) u127 127),Z811,Z811⟩,⟨Z1779,(R (R Z5846 u112 112) u127 127),Z1779,Z1779⟩,⟨(R Z2610 u116 116),Z6889,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1112,(R Z5292 u112 112),Z1112,Z1112⟩,⟨(R u7 Z1987 7),Z6248,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2848 u23 23),Z7303,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4838 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1364,Z5494,Z1364,Z1364⟩,⟨Z2222,Z6580,Z2222,Z2222⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7631,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z625,(R Z4945 u112 112),Z625,Z625⟩,⟨(R (R u96 Z1654 96) u128 128),Z5744,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2407,Z6814,Z2407,Z2407⟩,Z3447⟩,⟨⟨Z879,(R (R Z5147 u84 84) u127 127),Z879,Z879⟩,⟨Z1822,(R Z5868 u127 127),Z1822,Z1822⟩,⟨Z2659,Z6946,Z2659,Z2659⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4736 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5321,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2052,Z6324,Z2052,Z2052⟩,⟨(R (R Z2928 u104 104) u128 128),Z7490,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4861 u12 12) u76 76) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R Z5571 u112 112) u127 127),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2244,Z6660,Z2244,Z2244⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7739 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5040 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5772 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,Z6845,Z2463,Z2463⟩,Z3517⟩,⟨⟨(R Z938 u23 23),(R (R Z5175 u84 84) u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1838,Z6004,Z1838,Z1838⟩,⟨Z2676,Z7031,Z2676,Z2676⟩,Z3715⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4764 u12 12) u76 76) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1244 57),(R Z5401 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),Z6416,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2958 121),(R (R Z7559 u104 104) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z473,(R (R Z4881 u12 12) u76 76),Z473,Z473⟩,⟨Z1498,(R Z5679 u127 127),Z1498,Z1498⟩,⟨(R (R Z2290 u76 76) u112 112),Z6723,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3341,(R Z7777 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5066 u84 84) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1749,(R Z5820 u112 112),Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z6868,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3566⟩,⟨⟨Z980,Z5193,Z980,Z980⟩,⟨Z1897,Z6068,Z1897,Z1897⟩,⟨(R (R Z2740 u54 54) u61 61),Z7096,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 Z1062 87),Z5265,(R u87 Z1062 87),(R u87 Z1062 87)⟩,⟨Z1960,Z6184,Z1960,Z1960⟩,⟨(R u126 Z2816 126),Z7224,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z290,(R (R Z4804 u12 12) u76 76),Z290,Z290⟩,⟨Z1322,(R Z5466 u112 112),Z1322,Z1322⟩,⟨Z2186,Z6508,Z2186,Z2186⟩,⟨(R u121 Z3058 121),(R Z7603 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z4904 u84 84),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5718 u112 112),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2346,Z6793,Z2346,Z2346⟩,⟨Z3417,(R Z7834 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z840 65),(R Z5111 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,(R Z5850 u112 112),Z1791,Z1791⟩,⟨Z2619,Z6893,Z2619,Z2619⟩,Z3635⟩⟩,⟨⟨⟨Z35,(R Z4123 u84 84),Z35,Z35⟩,⟨Z1123,(R (R Z5297 u112 112) u127 127),Z1123,Z1123⟩,⟨(R u7 Z1995 7),Z6264,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u87 Z2855 87),Z7367,(R u87 Z2855 87),(R u87 Z2855 87)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4844 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1379,Z5500,Z1379,Z1379⟩,⟨Z2232,(R Z6596 u116 116),Z2232,Z2232⟩,⟨(R u126 Z3199 126),Z7649,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z644,Z4968,Z644,Z644⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5751 u127 127),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2423,Z6818,Z2423,Z2423⟩,Z3469⟩,⟨⟨Z899,(R (R Z5156 u84 84) u127 127),Z899,Z899⟩,⟨Z1826,Z5956,Z1826,Z1826⟩,⟨(R Z2663 u116 116),(R Z6969 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4745 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,Z5371,Z1182,Z1182⟩,⟨Z2056,Z6348,Z2056,Z2056⟩,⟨(R u57 Z2946 57),Z7505,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4866 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1433 96),Z5581,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2250,(R Z6680 u104 104),Z2250,Z2250⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7745,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z682,(R Z5046 u127 127),Z682,Z682⟩,⟨Z1723,(R Z5785 u127 127),Z1723,Z1723⟩,⟨(R u64 Z2474 64),Z6852,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3524⟩,⟨⟨(R Z943 u23 23),(R Z5180 u84 84),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1859,Z6020,Z1859,Z1859⟩,⟨Z2680,Z7068,Z2680,Z2680⟩,Z3727⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z4768 u12 12) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u121 Z1270 121),Z5408,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,(R Z6432 u104 104),Z2136,Z2136⟩,⟨(R u121 Z2962 121),Z7568,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z485,(R (R (R Z4885 u12 12) u76 76) u112 112),Z485,Z485⟩,⟨(R u126 Z1535 126),(R Z5690 u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,Z6734,Z2295,Z2295⟩,⟨Z3355,Z7799,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R Z5070 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,Z5829,Z1755,Z1755⟩,⟨Z2560,(R Z6875 u104 104),Z2560,Z2560⟩,Z3572⟩,⟨⟨Z985,Z5205,Z985,Z985⟩,⟨(R (R Z1920 u69 69) u103 103),Z6100,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2751,(R Z7102 u104 104),Z2751,Z2751⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1077,Z5271,Z1077,Z1077⟩,⟨(R Z1972 u104 104),Z6208,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2826,(R Z7255 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4809 u12 12) u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1339,(R Z5481 u112 112),Z1339,Z1339⟩,⟨Z2194,(R Z6528 u116 116),Z2194,Z2194⟩,⟨(R u64 Z3088 64),Z7609,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z599,(R Z4919 u84 84),Z599,Z599⟩,⟨(R u96 Z1635 96),(R Z5733 u112 112),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u126 Z2384 126),(R Z6804 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3425,(R Z7849 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z851 65),(R Z5128 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5855,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2632,Z6897,Z2632,Z2632⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4197,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,Z5304,Z1127,Z1127⟩,⟨Z2032,Z6284,Z2032,Z2032⟩,⟨Z2884,Z7392,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4850 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1390,(R Z5508 u127 127),Z1390,Z1390⟩,⟨Z2236,(R Z6612 u104 104),Z2236,Z2236⟩,⟨(R u126 Z3208 126),(R Z7703 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z650 u69 69),(R Z5011 u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1672 1),(R Z5760 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6830,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,Z3475⟩,⟨⟨(R Z911 u84 84),(R Z5167 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1830,Z5972,Z1830,Z1830⟩,⟨Z2668,Z6989,Z2668,Z2668⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5381 u127 127),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u57 Z2093 57),Z6372,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2950 121),(R Z7520 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4870 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5658,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2259,(R Z6704 u116 116),Z2259,Z2259⟩,⟨Z3318,Z7753,Z3318,Z3318⟩⟩,⟨⟨Z689,Z5051,Z689,Z689⟩,⟨Z1734,(R Z5796 u112 112),Z1734,Z1734⟩,⟨(R u57 Z2518 57),(R Z6858 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3545⟩,⟨⟨Z972,(R Z5184 u84 84),Z972,Z972⟩,⟨(R (R Z1870 u104 104) u116 116),Z6032,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2684,Z7084,Z2684,Z2684⟩,Z3737⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4779 u12 12) u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1277 121),(R Z5417 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6452,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7586 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4889 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5695,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6746 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3373,(R Z7806 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R Z5082 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1759,(R Z5836 u127 127),Z1759,Z1759⟩,⟨(R Z2584 u58 58),(R Z6881 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3589⟩,⟨⟨Z989,Z5216,Z989,Z989⟩,⟨Z1924,Z6116,Z1924,Z1924⟩,⟨Z2767,Z7119,Z2767,Z2767⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5279,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1976 u104 104),Z6232,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2836,(R (R Z7285 u104 104) u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4819 u12 12) u76 76) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1347,(R Z5489 u112 112),Z1347,Z1347⟩,⟨Z2210,(R Z6564 u116 116),Z2210,Z2210⟩,⟨(R Z3120 u128 128),Z7620,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z620,(R Z4930 u112 112),Z620,Z620⟩,⟨(R u96 Z1643 96),(R (R Z5737 u112 112) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,Z6809,Z2401,Z2401⟩,Z3441⟩,⟨⟨Z864,(R Z5136 u84 84),Z864,Z864⟩,⟨Z1818,Z5860,Z1818,Z1818⟩,⟨Z2655,(R Z6927 u104 104),Z2655,Z2655⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4655 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5309 u127 127),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2042,Z6300,Z2042,Z2042⟩,⟨Z2897,(R Z7472 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4856 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,Z5561,Z1394,Z1394⟩,⟨Z2240,(R Z6636 u104 104),Z2240,Z2240⟩,⟨(R u64 Z3220 64),(R Z7730 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z654,Z5032,Z654,Z654⟩,⟨(R u65 Z1695 65),(R Z5768 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6840,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3501⟩,⟨⟨Z915,(R (R Z5171 u84 84) u127 127),Z915,Z915⟩,⟨Z1834,Z5988,Z1834,Z1834⟩,⟨Z2672,(R Z6996 u104 104),Z2672,Z2672⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 Z1223 96),(R Z5396 u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2115 121),Z6404,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2954 121),Z7540,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4874 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1490,(R Z5671 u127 127),Z1490,Z1490⟩,⟨Z2270,Z6717,Z2270,Z2270⟩,⟨Z3323,(R (R Z7761 u104 104) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z701,(R Z5057 u84 84),Z701,Z701⟩,⟨Z1741,(R Z5806 u127 127),Z1741,Z1741⟩,⟨(R u121 Z2541 121),(R Z6864 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3550⟩,⟨⟨Z976,(R Z5188 u84 84),Z976,Z976⟩,⟨Z1888,Z6048,Z1888,Z1888⟩,⟨Z2689,Z7088,Z2689,Z2689⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4793 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1288,Z5427,Z1288,Z1288⟩,⟨Z2166,Z6472,Z2166,Z2166⟩,⟨(R u57 Z3022 57),Z7591,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R (R Z4895 u12 12) u76 76),Z493,Z493⟩,⟨Z1553,Z5700,Z1553,Z1553⟩,⟨Z2326,(R Z6762 u116 116),Z2326,Z2326⟩,⟨Z3384,Z7812,Z3384,Z3384⟩⟩,⟨⟨(R Z780 u12 12),(R Z5088 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1764,(R Z5841 u112 112),Z1764,Z1764⟩,⟨Z2596,Z6885,Z2596,Z2596⟩,Z3608⟩,⟨⟨(R Z1044 u23 23),Z5223,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1937,Z6134,Z1937,Z1937⟩,⟨(R u126 Z2800 126),(R Z7158 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1056,Z5253,Z1056,Z1056⟩,⟨Z1956,Z6168,Z1956,Z1956⟩,⟨(R u126 Z2812 126),Z7189,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z268,(R (R Z4801 u12 12) u76 76),Z268,Z268⟩,⟨(R (R Z1314 u30 30) u58 58),Z5461,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2180,Z6492,Z2180,Z2180⟩,⟨(R u121 Z3046 121),Z7596,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4901 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1578 u23 23) u32 32),(R Z5707 u127 127),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2342,Z6786,Z2342,Z2342⟩,⟨Z3412,(R (R Z7825 u104 104) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),(R Z5103 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z5847 u112 112),Z1787,Z1787⟩,⟨Z2611,Z6890,Z2611,Z2611⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4023 u12 12) u76 76) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R Z5293 u112 112),Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z6252,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2849 u23 23),Z7322,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4839 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,Z5496,Z1369,Z1369⟩,⟨Z2224,(R Z6584 u104 104),Z2224,Z2224⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7632 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z631,Z4946,Z631,Z631⟩,⟨(R (R u96 Z1655 96) u128 128),Z5745,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2411,Z6815,Z2411,Z2411⟩,Z3455⟩,⟨⟨Z882,(R Z5148 u84 84),Z882,Z882⟩,⟨Z1823,(R Z5870 u127 127),Z1823,Z1823⟩,⟨(R Z2660 u116 116),Z6952,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4739 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5362 u127 127),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2053,Z6328,Z2053,Z2053⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7491,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4862 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1421 96),Z5577,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2245,Z6664,Z2245,Z2245⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7741,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5041 u112 112) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R (R Z5773 u112 112) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u64 Z2464 64),(R Z6846 u116 116),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3519⟩,⟨⟨(R Z940 u23 23),(R (R Z5176 u84 84) u112 112),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1846,Z6008,Z1846,Z1846⟩,⟨Z2677,Z7057,Z2677,Z2677⟩,Z3719⟩⟩,⟨⟨⟨Z164,(R (R (R Z4765 u12 12) u76 76) u84 84),Z164,Z164⟩,⟨(R u57 Z1248 57),(R (R Z5402 u112 112) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z6420,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2959 121),Z7561,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z476,(R (R (R Z4882 u12 12) u76 76) u127 127),Z476,Z476⟩,⟨Z1499,(R Z5680 u112 112),Z1499,Z1499⟩,⟨(R Z2292 u76 76),Z6725,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3351,Z7778,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R Z5067 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1750,(R Z5821 u112 112),Z1750,Z1750⟩,⟨(R u121 Z2550 121),(R Z6869 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3568⟩,⟨⟨Z982,Z5197,Z982,Z982⟩,⟨Z1902,Z6080,Z1902,Z1902⟩,⟨(R (R Z2741 u54 54) u61 61),Z7097,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1064 87),(R Z5267 u127 127),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1968,Z6188,Z1968,Z1968⟩,⟨(R u126 Z2818 126),(R Z7225 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z291,(R (R Z4805 u12 12) u76 76),Z291,Z291⟩,⟨Z1328,(R Z5472 u127 127),Z1328,Z1328⟩,⟨Z2187,Z6512,Z2187,Z2187⟩,⟨(R u121 Z3059 121),Z7605,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4905 u84 84),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u96 (R u87 Z1584 87) 96),(R Z5724 u127 127),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2347,Z6794,Z2347,Z2347⟩,⟨Z3420,(R (R Z7835 u104 104) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z843 65),(R Z5113 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,(R (R Z5851 u112 112) u127 127),Z1799,Z1799⟩,⟨Z2620,Z6894,Z2620,Z2620⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4171 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,Z5300,Z1124,Z1124⟩,⟨(R u7 Z1996 7),Z6268,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u87 Z2858 87),(R Z7372 u104 104),(R u87 Z2858 87),(R u87 Z2858 87)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4846 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1386,(R Z5502 u127 127),Z1386,Z1386⟩,⟨Z2233,Z6600,Z2233,Z2233⟩,⟨(R u126 Z3204 126),(R Z7683 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4997,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1659,(R Z5752 u127 127),Z1659,Z1659⟩,⟨Z2425,(R Z6824 u104 104),Z2425,Z2425⟩,Z3470⟩,⟨⟨Z908,(R (R Z5158 u84 84) u112 112),Z908,Z908⟩,⟨Z1827,Z5960,Z1827,Z1827⟩,⟨(R Z2664 u116 116),Z6975,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4746 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1195,(R Z5372 u127 127),Z1195,Z1195⟩,⟨Z2083,Z6352,Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z7510 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5583 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2253,(R (R Z6684 u104 104) u116 116),Z2253,Z2253⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7749 u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z683,Z5047,Z683,Z683⟩,⟨Z1724,(R Z5787 u127 127),Z1724,Z1724⟩,⟨Z2507,(R Z6854 u116 116),Z2507,Z2507⟩,Z3530⟩,⟨⟨(R u87 Z961 87),(R Z5181 u84 84),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6024 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2681,(R Z7077 u104 104),Z2681,Z2681⟩,Z3729⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z4774 u12 12) u76 76),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u121 Z1271 121),(R Z5414 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2145,Z6440,Z2145,Z2145⟩,⟨(R u121 Z2963 121),Z7575,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z486,(R (R (R Z4886 u12 12) u76 76) u112 112),Z486,Z486⟩,⟨(R u126 Z1536 126),(R Z5691 u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2310,Z6735,Z2310,Z2310⟩,⟨Z3357,Z7800,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R Z5071 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R Z5831 u127 127),Z1756,Z1756⟩,⟨Z2576,(R (R Z6876 u104 104) u116 116),Z2576,Z2576⟩,Z3574⟩,⟨⟨Z986,Z5206,Z986,Z986⟩,⟨(R (R Z1921 u69 69) u103 103),Z6104,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2757,Z7103,Z2757,Z2757⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,Z5274,Z1079,Z1079⟩,⟨(R Z1973 u104 104),Z6212,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2827,Z7261,Z2827,Z2827⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4810 u12 12) u76 76),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1340,Z5484,Z1340,Z1340⟩,⟨Z2196,Z6532,Z2196,Z2196⟩,⟨Z3107,(R Z7613 u104 104),Z3107,Z3107⟩⟩,⟨⟨Z602,Z4921,Z602,Z602⟩,⟨(R u96 Z1637 96),(R Z5734 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u126 Z2391 126),Z6805,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,(R Z7851 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z853 65),(R Z5132 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u67 67),(R Z5856 u127 127),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2635,Z6898,Z2635,Z2635⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4313,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,(R Z5306 u127 127),Z1128,Z1128⟩,⟨Z2036,(R Z6288 u116 116),Z2036,Z2036⟩,⟨Z2885,Z7413,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4852 u12 12) u76 76) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1391,Z5527,Z1391,Z1391⟩,⟨Z2237,Z6620,Z2237,Z2237⟩,⟨(R u126 Z3209 126),(R Z7707 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5014 u112 112),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1689 65),(R Z5761 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R Z6837 u116 116),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3489⟩,⟨⟨(R Z912 u84 84),(R Z5168 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1831,Z5976,Z1831,Z1831⟩,⟨Z2669,(R Z6990 u116 116),Z2669,Z2669⟩,Z3692⟩⟩,⟨⟨⟨Z87,(R (R (R Z4751 u12 12) u76 76) u84 84),Z87,Z87⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5390 u112 112),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R u57 Z2095 57),Z6380,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2951 121),Z7521,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,(R (R Z4871 u12 12) u76 76),Z436,Z436⟩,⟨(R (R Z1470 u30 30) u61 61),Z5659,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2264 u12 12),Z6708,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3319,(R Z7754 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z691,(R Z5053 u127 127),Z691,Z691⟩,⟨Z1735,(R Z5797 u112 112),Z1735,Z1735⟩,⟨(R u57 Z2522 57),Z6859,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3546⟩,⟨⟨Z973,(R Z5185 u84 84),Z973,Z973⟩,⟨Z1871,Z6036,Z1871,Z1871⟩,⟨Z2685,Z7085,Z2685,Z2685⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1279 121),Z5419,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6460,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7588,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4891 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 Z1544 126),Z5696,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6751,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3375,(R Z7808 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R Z5083 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1760,(R Z5837 u127 127),Z1760,Z1760⟩,⟨(R (R Z2585 u54 54) u58 58),Z6882,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3593⟩,⟨⟨Z990,Z5219,Z990,Z990⟩,⟨Z1925,Z6120,Z1925,Z1925⟩,⟨Z2769,(R Z7126 u116 116),Z2769,Z2769⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5284 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6236,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2837,(R Z7288 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4821 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1349,(R Z5490 u112 112),Z1349,Z1349⟩,⟨Z2212,Z6568,Z2212,Z2212⟩,⟨(R Z3121 u116 116),(R Z7623 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z621,Z4931,Z621,Z621⟩,⟨(R u96 Z1644 96),Z5740,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2402,Z6810,Z2402,Z2402⟩,Z3443⟩,⟨⟨Z873,(R Z5138 u84 84),Z873,Z873⟩,⟨Z1819,(R Z5862 u127 127),Z1819,Z1819⟩,⟨Z2656,Z6928,Z2656,Z2656⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4667 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5311 u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2044,Z6304,Z2044,Z2044⟩,⟨Z2908,(R Z7477 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4857 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1396,Z5562,Z1396,Z1396⟩,⟨Z2241,Z6644,Z2241,Z2241⟩,⟨(R u64 Z3221 64),(R Z7732 u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z657,Z5033,Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z5769 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,Z6841,Z2459,Z2459⟩,Z3503⟩,⟨⟨(R Z916 u84 84),(R (R Z5172 u84 84) u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1835,Z5992,Z1835,Z1835⟩,⟨Z2673,Z6998,Z2673,Z2673⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,(R Z5397 u112 112),Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z6408,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),(R Z7544 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4875 u12 12) u76 76) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1495,Z5672,Z1495,Z1495⟩,⟨Z2271,Z6718,Z2271,Z2271⟩,⟨Z3324,(R Z7764 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z702,(R Z5058 u84 84),Z702,Z702⟩,⟨Z1743,(R Z5810 u127 127),Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z6865,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3551⟩,⟨⟨Z977,(R (R Z5189 u84 84) u127 127),Z977,Z977⟩,⟨Z1893,Z6052,Z1893,Z1893⟩,⟨Z2690,(R Z7090 u104 104),Z2690,Z2690⟩,Z3756⟩⟩,⟨⟨⟨Z247,(R (R Z4794 u12 12) u76 76),Z247,Z247⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5430 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2171,(R Z6476 u104 104),Z2171,Z2171⟩,⟨(R u57 Z3031 57),(R Z7592 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z512,(R (R (R Z4897 u12 12) u76 76) u127 127),Z512,Z512⟩,⟨Z1566,(R Z5701 u127 127),Z1566,Z1566⟩,⟨Z2330,Z6769,Z2330,Z2330⟩,⟨Z3385,(R Z7813 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z5095 u84 84) u112 112),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1765,(R (R Z5842 u112 112) u127 127),Z1765,Z1765⟩,⟨Z2605,Z6886,Z2605,Z2605⟩,Z3609⟩,⟨⟨(R Z1046 u23 23),Z5224,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6136,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2803 126),(R Z7172 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1058,Z5260,Z1058,Z1058⟩,⟨Z1957,Z6172,Z1957,Z1957⟩,⟨(R u126 Z2813 126),Z7217,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z269,(R (R Z4802 u12 12) u76 76),Z269,Z269⟩,⟨Z1316,Z5462,Z1316,Z1316⟩,⟨Z2183,Z6500,Z2183,Z2183⟩,⟨(R u121 Z3047 121),Z7601,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z519,(R (R (R Z4902 u12 12) u76 76) u127 127),Z519,Z519⟩,⟨(R Z1579 u23 23),(R Z5710 u112 112),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2344,(R Z6788 u104 104),Z2344,Z2344⟩,⟨Z3413,(R Z7828 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z817 1),(R Z5107 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R Z5848 u112 112),Z1788,Z1788⟩,⟨(R Z2612 u116 116),Z6891,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4047 u12 12) u76 76) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1118,(R Z5294 u112 112),Z1118,Z1118⟩,⟨(R u7 Z1992 7),Z6256,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2850 u23 23),Z7354,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4840 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,(R Z5498 u127 127),Z1373,Z1373⟩,⟨Z2226,Z6588,Z2226,Z2226⟩,⟨(R u126 Z3197 126),Z7636,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z632,Z4947,Z632,Z632⟩,⟨(R (R u96 Z1656 96) u128 128),Z5748,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2413,(R Z6816 u116 116),Z2413,Z2413⟩,Z3456⟩,⟨⟨Z888,(R (R Z5150 u84 84) u112 112),Z888,Z888⟩,⟨Z1824,(R Z5871 u127 127),Z1824,Z1824⟩,⟨(R Z2661 u116 116),(R Z6957 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4742 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5366 u112 112),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2054,(R Z6332 u104 104),Z2054,Z2054⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7499 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4863 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1424,Z5578,Z1424,Z1424⟩,⟨Z2247,(R Z6668 u116 116),Z2247,Z2247⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7742,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z679,Z5042,Z679,Z679⟩,⟨Z1712,(R Z5778 u127 127),Z1712,Z1712⟩,⟨(R u64 Z2471 64),Z6849,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3521⟩,⟨⟨Z941,(R (R (R Z5177 u84 84) u112 112) u127 127),Z941,Z941⟩,⟨Z1848,(R Z6012 u104 104),Z1848,Z1848⟩,⟨Z2678,(R Z7063 u104 104),Z2678,Z2678⟩,Z3722⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u121 Z1265 121),Z5406,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),Z6424,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2960 121),(R Z7562 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z483,(R (R (R Z4883 u12 12) u76 76) u112 112),Z483,Z483⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5686 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6726 u104 104),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3352,(R Z7787 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R Z5068 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1752,(R (R Z5822 u112 112) u127 127),Z1752,Z1752⟩,⟨(R u121 Z2551 121),(R Z6872 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3569⟩,⟨⟨Z983,(R Z5201 u112 112),Z983,Z983⟩,⟨Z1905,(R Z6084 u104 104),Z1905,Z1905⟩,⟨(R (R Z2744 u54 54) u61 61),Z7099,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3839,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1074 u69 69),Z5268,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1969,Z6192,Z1969,Z1969⟩,⟨Z2821,Z7253,Z2821,Z2821⟩⟩,⟨⟨Z293,(R (R (R Z4806 u12 12) u76 76) u112 112),Z293,Z293⟩,⟨Z1336,(R Z5474 u112 112),Z1336,Z1336⟩,⟨Z2188,(R Z6516 u104 104),Z2188,Z2188⟩,⟨(R u121 Z3060 121),(R Z7607 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z4915 u84 84),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u87 Z1590 87),(R Z5725 u112 112),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u126 Z2380 126),Z6795,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,(R (R Z7844 u104 104) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5114 u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R (R Z5852 u112 112) u127 127),Z1805,Z1805⟩,⟨Z2623,Z6895,Z2623,Z2623⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4177 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1125,Z5301,Z1125,Z1125⟩,⟨(R u7 Z1997 7),Z6272,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7375 u116 116),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4847 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1388,(R Z5505 u127 127),Z1388,Z1388⟩,⟨Z2234,Z6604,Z2234,Z2234⟩,⟨(R u126 Z3206 126),Z7694,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5005 u112 112),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u1 Z1663 1),(R Z5754 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2426,(R Z6827 u116 116),Z2426,Z2426⟩,Z3471⟩,⟨⟨Z909,(R Z5163 u84 84),Z909,Z909⟩,⟨Z1828,Z5964,Z1828,Z1828⟩,⟨Z2665,(R Z6980 u116 116),Z2665,Z2665⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4747 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5375 u112 112),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u57 Z2086 57),Z6356,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7512,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4868 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z5585 u127 127),Z1447,Z1447⟩,⟨Z2254,(R Z6688 u104 104),Z2254,Z2254⟩,⟨(R u64 (R Z3289 u32 32) 64),Z7751,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨Z685,Z5048,Z685,Z685⟩,⟨Z1726,(R Z5788 u127 127),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6856,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3531⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5182 u84 84) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6028,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2682,Z7078,Z2682,Z2682⟩,Z3732⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z4777 u12 12) u76 76) u112 112),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u121 Z1274 121),Z5415,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,(R Z6444 u116 116),Z2151,Z2151⟩,⟨(R u121 Z2964 121),Z7578,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4887 u12 12) u76 76) u112 112),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R (R Z5692 u112 112) u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6737,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3359,(R Z7801 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5072 u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,Z5832,Z1757,Z1757⟩,⟨(R (R Z2581 u54 54) u58 58),Z6878,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3575⟩,⟨⟨Z987,(R Z5207 u127 127),Z987,Z987⟩,⟨(R Z1922 u69 69),Z6108,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2761,(R Z7105 u116 116),Z2761,Z2761⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,(R Z5276 u127 127),Z1082,Z1082⟩,⟨(R Z1974 u104 104),(R Z6216 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2828,Z7262,Z2828,Z2828⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z4812 u12 12) u76 76) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1341,(R Z5487 u127 127),Z1341,Z1341⟩,⟨Z2198,Z6536,Z2198,Z2198⟩,⟨(R (R Z3118 u116 116) u128 128),Z7614,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z609,Z4923,Z609,Z609⟩,⟨(R u96 Z1638 96),(R Z5735 u112 112),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u126 Z2393 126),Z6807,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3428⟩,⟨⟨(R u65 Z854 65),(R Z5133 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5858,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2651,(R Z6899 u116 116),Z2651,Z2651⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4603,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5307,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2038,Z6292,Z2038,Z2038⟩,⟨(R u64 Z2887 64),(R Z7421 u116 116),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z387,(R (R Z4853 u12 12) u76 76),Z387,Z387⟩,⟨Z1392,Z5534,Z1392,Z1392⟩,⟨Z2238,Z6628,Z2238,Z2238⟩,⟨(R (R u126 Z3210 126) u128 128),Z7708,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z652,(R Z5020 u127 127),Z652,Z652⟩,⟨(R u65 Z1692 65),Z5765,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),Z6838,(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127)⟩,Z3498⟩,⟨⟨(R Z913 u84 84),(R Z5169 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1832,Z5980,Z1832,Z1832⟩,⟨Z2670,Z6993,Z2670,Z2670⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 Z1212 87),Z5393,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u57 Z2099 57),Z6388,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2952 121),(R Z7529 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,(R (R Z4872 u12 12) u76 76),Z440,Z440⟩,⟨Z1485,(R Z5662 u127 127),Z1485,Z1485⟩,⟨(R Z2267 u12 12),(R Z6712 u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3320,Z7756,Z3320,Z3320⟩⟩,⟨⟨Z692,(R Z5055 u127 127),Z692,Z692⟩,⟨Z1738,(R Z5800 u112 112),Z1738,Z1738⟩,⟨(R u121 Z2535 121),Z6860,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3547⟩,⟨⟨Z974,(R (R Z5186 u84 84) u127 127),Z974,Z974⟩,⟨Z1879,Z6040,Z1879,Z1879⟩,⟨Z2686,Z7086,Z2686,Z2686⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4784 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1280 121),Z5423,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6464,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7589,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z491,(R (R (R Z4893 u12 12) u76 76) u127 127),Z491,Z491⟩,⟨(R u126 Z1545 126),(R Z5697 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2323,Z6757,Z2323,Z2323⟩,⟨Z3380,(R Z7809 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z758,(R Z5086 u84 84),Z758,Z758⟩,⟨Z1761,(R Z5838 u112 112),Z1761,Z1761⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6883 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3594⟩,⟨⟨Z1023,Z5220,Z1023,Z1023⟩,⟨Z1928,Z6124,Z1928,Z1928⟩,⟨Z2770,Z7142,Z2770,Z2770⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R Z5285 u112 112),Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z6240,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2839,Z7294,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4822 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,(R Z5492 u112 112),Z1358,Z1358⟩,⟨Z2220,Z6572,Z2220,Z2220⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7624 u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z623,Z4932,Z623,Z623⟩,⟨(R u96 Z1646 96),Z5741,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2404,Z6811,Z2404,Z2404⟩,Z3445⟩,⟨⟨Z875,(R Z5142 u84 84),Z875,Z875⟩,⟨Z1820,Z5866,Z1820,Z1820⟩,⟨Z2657,(R Z6941 u104 104),Z2657,Z2657⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4707 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5312 u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2047,Z6308,Z2047,Z2047⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z7481 u104 104) u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1398,Z5563,Z1398,Z1398⟩,⟨Z2242,Z6652,Z2242,Z2242⟩,⟨Z3231,Z7737,Z3231,Z3231⟩⟩,⟨⟨Z663,(R Z5036 u112 112),Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z5770 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,Z6842,Z2461,Z2461⟩,Z3505⟩,⟨⟨Z917,(R (R Z5173 u84 84) u112 112),Z917,Z917⟩,⟨Z1836,Z5996,Z1836,Z1836⟩,⟨Z2674,Z7012,Z2674,Z2674⟩,Z3712⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112),Z141,Z141⟩,⟨(R u57 Z1239 57),(R Z5399 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),Z6410,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),(R Z7550 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4876 u12 12) u76 76) u112 112),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1496,(R Z5673 u112 112),Z1496,Z1496⟩,⟨Z2276,Z6719,Z2276,Z2276⟩,⟨Z3326,Z7767,Z3326,Z3326⟩⟩,⟨⟨Z703,(R Z5063 u84 84),Z703,Z703⟩,⟨Z1744,(R Z5815 u127 127),Z1744,Z1744⟩,⟨(R u121 Z2544 121),Z6866,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3563⟩,⟨⟨Z978,(R Z5190 u84 84),Z978,Z978⟩,⟨Z1894,Z6056,Z1894,Z1894⟩,⟨Z2719,Z7092,Z2719,Z2719⟩,Z3757⟩⟩,⟨⟨⟨Z259,(R (R Z4795 u12 12) u76 76),Z259,Z259⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5447 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2173,Z6480,Z2173,Z2173⟩,⟨(R u57 Z3032 57),Z7593,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4898 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1569,(R Z5704 u127 127),Z1569,Z1569⟩,⟨Z2332,Z6771,Z2332,Z2332⟩,⟨Z3386,(R Z7815 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5096 u84 84),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1767,(R Z5844 u112 112),Z1767,Z1767⟩,⟨(R Z2607 u116 116),Z6887,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3610⟩,⟨⟨(R Z1049 u23 23),Z5227,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6142,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z7175,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 Z1060 87),(R Z5261 u112 112),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z1959,Z6176,Z1959,Z1959⟩,⟨(R u126 Z2815 126),Z7223,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z270,(R (R Z4803 u12 12) u76 76),Z270,Z270⟩,⟨Z1317,(R Z5463 u127 127),Z1317,Z1317⟩,⟨Z2185,Z6504,Z2185,Z2185⟩,⟨(R u121 Z3048 121),Z7602,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z4903 u12 12) u76 76) u127 127),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u96 Z1580 96),(R Z5716 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2345,(R Z6791 u116 116),Z2345,Z2345⟩,⟨Z3415,(R Z7832 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z823 1),(R Z5110 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,(R (R Z5849 u112 112) u127 127),Z1790,Z1790⟩,⟨Z2613,Z6892,Z2613,Z2613⟩,Z3633⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4121 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1121,(R Z5296 u112 112),Z1121,Z1121⟩,⟨(R u7 Z1993 7),Z6260,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2852,(R Z7357 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4842 u12 12) u76 76) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,Z5499,Z1376,Z1376⟩,⟨Z2228,Z6592,Z2228,Z2228⟩,⟨(R u126 Z3198 126),(R Z7641 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z635,(R Z4951 u127 127),Z635,Z635⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5749 u127 127),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2417,Z6817,Z2417,Z2417⟩,Z3458⟩,⟨⟨Z895,(R Z5151 u84 84),Z895,Z895⟩,⟨Z1825,(R Z5872 u127 127),Z1825,Z1825⟩,⟨(R Z2662 u116 116),Z6961,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4744 u12 12) u76 76) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5367,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2055,Z6340,Z2055,Z2055⟩,⟨(R u57 Z2945 57),Z7500,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4865 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1427 96),(R Z5580 u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2248,Z6672,Z2248,Z2248⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7743 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z680,Z5044,Z680,Z680⟩,⟨Z1717,(R Z5782 u127 127),Z1717,Z1717⟩,⟨Z2472,(R Z6851 u104 104),Z2472,Z2472⟩,Z3522⟩,⟨⟨(R Z942 u23 23),(R Z5178 u84 84),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1853,Z6016,Z1853,Z1853⟩,⟨Z2679,Z7064,Z2679,Z2679⟩,Z3725⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1268 121),(R Z5407 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z6428,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2961 121),(R Z7566 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z484,(R (R (R Z4884 u12 12) u76 76) u112 112),Z484,Z484⟩,⟨(R u126 Z1533 126),(R Z5687 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6729 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3353,(R Z7798 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R Z5069 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,Z5828,Z1754,Z1754⟩,⟨Z2556,(R Z6874 u104 104),Z2556,Z2556⟩,Z3570⟩,⟨⟨Z984,Z5202,Z984,Z984⟩,⟨(R (R Z1919 u69 69) u103 103),Z6092,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2748,Z7100,Z2748,Z2748⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,(R Z5270 u112 112),Z1076,Z1076⟩,⟨(R Z1971 u104 104),Z6200,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2825,Z7254,Z2825,Z2825⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4808 u12 12) u76 76),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1337,(R Z5480 u127 127),Z1337,Z1337⟩,⟨Z2189,Z6524,Z2189,Z2189⟩,⟨Z3071,Z7608,Z3071,Z3071⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4918 u84 84),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u96 Z1633 96),(R Z5732 u112 112),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u126 Z2382 126),Z6796,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,(R (R Z7846 u104 104) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z847 65),(R Z5127 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5854,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2625,(R Z6896 u104 104),Z2625,Z2625⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4179 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1126,(R Z5302 u127 127),Z1126,Z1126⟩,⟨Z2031,(R Z6276 u104 104),Z2031,Z2031⟩,⟨Z2878,(R (R Z7390 u104 104) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1389,(R Z5507 u127 127),Z1389,Z1389⟩,⟨Z2235,Z6608,Z2235,Z2235⟩,⟨(R u126 Z3207 126),(R Z7695 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5008,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u1 Z1666 1),Z5758,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2427,Z6829,Z2427,Z2427⟩,Z3472⟩,⟨⟨Z910,(R (R Z5164 u84 84) u127 127),Z910,Z910⟩,⟨Z1829,Z5968,Z1829,Z1829⟩,⟨Z2667,Z6985,Z2667,Z2667⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4748 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1205 u23 23),Z5376,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u57 Z2089 57),Z6368,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),Z7515,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4869 u12 12) u76 76) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R Z5656 u112 112),Z1461,Z1461⟩,⟨Z2256,Z6700,Z2256,Z2256⟩,⟨Z3317,(R Z7752 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z686,(R Z5050 u127 127),Z686,Z686⟩,⟨Z1729,(R Z5789 u112 112),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6857,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3534⟩,⟨⟨Z971,(R Z5183 u84 84),Z971,Z971⟩,⟨(R (R Z1869 u104 104) u116 116),Z6030,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2683,Z7082,Z2683,Z2683⟩,Z3733⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z4778 u12 12) u76 76),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1276 121),(R Z5416 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6448,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7579,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R (R Z4888 u12 12) u76 76) u112 112) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5693,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6739,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3372,(R Z7803 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z5073 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R Z5834 u127 127),Z1758,Z1758⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6879 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3585⟩,⟨⟨Z988,(R Z5215 u112 112),Z988,Z988⟩,⟨(R (R Z1923 u69 69) u103 103),Z6112,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2766,Z7107,Z2766,Z2766⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,(R Z5278 u112 112),Z1088,Z1088⟩,⟨Z1975,Z6224,Z1975,Z1975⟩,⟨Z2830,(R Z7263 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4818 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1346,(R Z5488 u112 112),Z1346,Z1346⟩,⟨Z2207,Z6560,Z2207,Z2207⟩,⟨(R (R Z3119 u116 116) u128 128),Z7615,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z615,Z4926,Z615,Z615⟩,⟨(R u96 Z1640 96),(R Z5736 u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u126 Z2394 126),Z6808,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3430⟩,⟨⟨(R u65 Z856 65),(R Z5135 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5859 u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2652,Z6900,Z2652,Z2652⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4645 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5308,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2041,Z6296,Z2041,Z2041⟩,⟨Z2888,(R Z7469 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4854 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,(R Z5559 u112 112),Z1393,Z1393⟩,⟨Z2239,Z6632,Z2239,Z2239⟩,⟨(R u64 Z3219 64),(R Z7724 u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z653,(R Z5022 u112 112),Z653,Z653⟩,⟨(R u65 Z1694 65),(R Z5767 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),Z6839,(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127)⟩,Z3500⟩,⟨⟨(R Z914 u84 84),(R Z5170 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1833,Z5984,Z1833,Z1833⟩,⟨Z2671,Z6995,Z2671,Z2671⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5394,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨(R u121 Z2112 121),Z6400,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2953 121),(R Z7537 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z459,(R (R Z4873 u12 12) u76 76),Z459,Z459⟩,⟨Z1487,(R Z5665 u112 112),Z1487,Z1487⟩,⟨(R Z2268 u12 12),Z6713,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3322,(R Z7760 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z693,(R Z5056 u127 127),Z693,Z693⟩,⟨Z1740,(R (R Z5801 u112 112) u127 127),Z1740,Z1740⟩,⟨(R u121 Z2538 121),(R Z6861 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3548⟩,⟨⟨Z975,(R Z5187 u84 84),Z975,Z975⟩,⟨Z1885,Z6044,Z1885,Z1885⟩,⟨Z2687,Z7087,Z2687,Z2687⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4792 u12 12) u76 76) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1282,Z5426,Z1282,Z1282⟩,⟨Z2164,Z6468,Z2164,Z2164⟩,⟨Z3018,Z7590,Z3018,Z3018⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4894 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u126 Z1546 126),Z5698,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2325,(R Z6759 u104 104),Z2325,Z2325⟩,⟨Z3382,(R (R Z7810 u104 104) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5087 u84 84) u127 127),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1763,(R Z5839 u112 112),Z1763,Z1763⟩,⟨Z2592,Z6884,Z2592,Z2592⟩,Z3596⟩,⟨⟨Z1032,(R Z5221 u127 127),Z1032,Z1032⟩,⟨Z1931,Z6128,Z1931,Z1931⟩,⟨Z2771,(R Z7143 u116 116),Z2771,Z2771⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3887,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,Z5287,Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z6244,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2842,(R Z7302 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z4825 u12 12) u76 76) u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1363,(R (R Z5493 u112 112) u127 127),Z1363,Z1363⟩,⟨Z2221,Z6576,Z2221,Z2221⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7628 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z624,(R Z4936 u127 127),Z624,Z624⟩,⟨(R u96 Z1649 96),(R Z5742 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2405,(R Z6813 u104 104),Z2405,Z2405⟩,Z3446⟩,⟨⟨Z877,(R Z5146 u84 84),Z877,Z877⟩,⟨Z1821,(R Z5867 u127 127),Z1821,Z1821⟩,⟨Z2658,Z6942,Z2658,Z2658⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4734 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5320 u112 112),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2048,Z6316,Z2048,Z2048⟩,⟨(R (R Z2926 u116 116) u128 128),Z7483,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4859 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1403,(R Z5565 u127 127),Z1403,Z1403⟩,⟨Z2243,(R Z6656 u104 104),Z2243,Z2243⟩,⟨(R Z3237 u61 61),Z7738,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5038 u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5771 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u64 Z2462 64),(R Z6843 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3506⟩,⟨⟨Z926,(R (R Z5174 u84 84) u112 112),Z926,Z926⟩,⟨Z1837,Z6000,Z1837,Z1837⟩,⟨Z2675,(R Z7014 u116 116),Z2675,Z2675⟩,Z3713⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5400 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z6412,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2957 121),Z7554,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z472,(R (R Z4879 u12 12) u76 76),Z472,Z472⟩,⟨Z1497,Z5678,Z1497,Z1497⟩,⟨Z2282,Z6720,Z2282,Z2282⟩,⟨Z3328,(R Z7768 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z704,(R Z5065 u84 84),Z704,Z704⟩,⟨Z1746,(R Z5819 u112 112),Z1746,Z1746⟩,⟨(R u121 Z2547 121),(R Z6867 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3564⟩,⟨⟨Z979,(R (R Z5191 u84 84) u127 127),Z979,Z979⟩,⟨Z1895,Z6060,Z1895,Z1895⟩,⟨Z2735,(R Z7093 u116 116),Z2735,Z2735⟩,Z3763⟩⟩,⟨⟨⟨Z262,(R (R Z4796 u12 12) u76 76),Z262,Z262⟩,⟨(R Z1312 u58 58),(R Z5453 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2175,Z6484,Z2175,Z2175⟩,⟨(R u57 Z3033 57),Z7594,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4899 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1574 u23 23) u32 32),Z5705,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2336,(R Z6774 u104 104),Z2336,Z2336⟩,⟨Z3388,(R Z7823 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R Z5097 u84 84),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112)⟩,⟨Z1773,(R Z5845 u112 112),Z1773,Z1773⟩,⟨(R Z2608 u116 116),Z6888,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3611⟩,⟨⟨(R u87 Z1051 87),Z5231,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6148,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z7179,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3822⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27934 ok27934)
