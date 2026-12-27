import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s35454 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 9060614240) (lf 11476983971) (lf 11476983971)) (node (lf 11732417495893935570990) (lf 9150566950839874437184) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 16711885013) (lf 7453151215494289850380) (lf 16711885013) (lf 16711885013))) (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 954862082686615592) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 9150612001129799385178) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 8560289131788860375062) (lf 1876069) (lf 1876069))) (node (node (lf 10403111059) (lf 3457387) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 864785693971841068) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535388872717) (lf 1103490770423824406) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 7231952435987167510576) (lf 15906726091) (lf 15906726091))) (node (node (lf 85232590831888008332066826) (lf 981883680853491723) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 100617327796375) (lf 7896161326730020814902) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569875) (lf 1103496271471706186) (lf 14698569875) (lf 14698569875)) (lf 16577781943))) (node (node (node (lf 1204359) (lf 3440925) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 85768349745180) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819292319) (lf 112157703012428) (lf 12819292319) (lf 12819292319)) (node (lf 122610245001371) (lf 7453232280287582666764) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 139275) (lf 3375437) (lf 139275) (lf 139275)) (node (lf 1053944579064430763) (lf 1026922976333217832) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027382981) (lf 1117018059967430756) (lf 14027382981) (lf 14027382981)) (node (lf 9003074085041039229092) (lf 7674593222366639472676) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 117110136283283) (lf 3539321) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 1053936877919010860) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 1103496268921569316) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772475599) (lf 8191246182614638837816) (lf 15772475599) (lf 15772475599))) (node (node (lf 156132597514252) (lf 864793387331960843) (lf 156132597514252) (lf 156132597514252)) (node (lf 66524279136297) (lf 1116992771199860790) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002018649834406036) (lf 6272559592575707807752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007261))) (node (node (node (lf 4630814725) (lf 3309867) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 7896161312436369653788) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6644359235) (lf 1026937269984690260) (lf 6644359235) (lf 6644359235)) (node (lf 53332690034719) (lf 8191264172823892541452) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1695889) (lf 3178841) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 117654187327528) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638143185) (lf 1103496267042521096) (lf 15638143185) (lf 15638143185)) (node (lf 15638257831) (lf 8560054953404329705510) (lf 15638257831) (lf 15638257831))) (node (node (lf 10256777044238822162438) (lf 100059182333963) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339638464533) (lf 864790090944610356) (lf 31339638464533) (lf 31339638464533)) (node (lf 14966989007) (lf 1103489672254357546) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 8560289168072744091736) (lf 679987) (lf 679987))) (node (node (lf 2080595991) (lf 105562176880704) (lf 2080595991) (lf 2080595991)) (node (lf 1116998273120780468) (lf 963872581281824826) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610110881991) (lf 8560027915313891016712) (lf 122610110881991) (lf 122610110881991)) (lf 794689))) (node (node (node (lf 1122439) (lf 3359031) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 9150620974244193681436) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565911115702276) (lf 1053959967663194198) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6510288977) (lf 6493992586751244533782) (lf 6510288977) (lf 6510288977))) (node (node (lf 1187981) (lf 3514795) (lf 1187981) (lf 1187981)) (node (lf 3288719399) (lf 126451354222632) (lf 3288719399) (lf 3288719399)) (node (lf 120410416455883) (lf 1103472078591655956) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454227497) (lf 8191210143922015158310) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12416376969) (lf 810742499986800684) (lf 12416376969) (lf 12416376969)) (node (lf 31339772796967) (lf 1026919678603984948) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432081) (lf 1103492971728814136) (lf 14027432081) (lf 14027432081)) (lf 2007221)) (node (node (lf 1302685) (lf 1117009263874179083) (lf 1302685) (lf 1302685)) (node (lf 855786745484361882) (lf 918839883542921280) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798001593970114710) (lf 8560117987306438590472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681)))) (node (node (node (node (lf 548869) (lf 3162391) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 1053967664244621323) (lf 15235113123) (lf 15235113123)) (node (lf 106115691405495) (lf 105560633245760) (lf 106115691405495) (lf 106115691405495)) (node (lf 1794139) (lf 8559955859918876213260) (lf 1794139) (lf 1794139))) (node (node (lf 81000834017446539126980612) (lf 3260741) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 1035926877187244072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12027664488512300269574) (lf 1035953265466703968) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1603338648727339044) (lf 7453232287984164061210) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 14161240211) (lf 3482023) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 7896161321232462676012) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082885) (lf 1103509462121775126) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772442795) (lf 8560118009296671146032) (lf 15772442795) (lf 15772442795))) (node (node (lf 120407060603027) (lf 98965107114036) (lf 120407060603027) (lf 120407060603027)) (node (lf 7010591510958326464662) (lf 963870382258569270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972369429) (lf 1103509466014089296) (lf 48933972369429) (lf 48933972369429)) (lf 8121032761))) (node (node (node (lf 1597587) (lf 3195173) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 1116978477548240924) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575613) (lf 9150621000632472748108) (lf 12953575613) (lf 12953575613)) (node (lf 999920078253801626) (lf 6789194529629104635916) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 647185) (lf 3211601) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 981890277923356712) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564335815) (lf 1103458883646619656) (lf 14564335815) (lf 14564335815)) (node (lf 1892455) (lf 6789194542823244169252) (lf 1892455) (lf 1892455))) (node (node (lf 12147925125) (lf 3383707) (lf 12147925125) (lf 12147925125)) (node (lf 3959873587) (lf 9150611975841031946284) (lf 3959873587) (lf 3959873587)) (node (lf 8707800064226900869260) (lf 1103475378334548006) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1892559) (lf 8191291218610912624696) (lf 1892559) (lf 1892559))) (node (node (lf 10537361549) (lf 1116994970222805003) (lf 10537361549) (lf 10537361549)) (node (lf 66524816023593) (lf 9150639002936354357302) (lf 66524816023593) (lf 66524816023593)) (node (lf 1761367) (lf 6051207670890045292552) (lf 1761367) (lf 1761367)) (lf 1810621))) (node (node (node (lf 13221568645) (lf 3506477) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298467) (lf 963856088607408156) (lf 127005875298467) (lf 127005875298467)) (node (lf 15235326147) (lf 1117009263874277460) (lf 15235326147) (lf 15235326147)) (node (lf 12913153249393756454942) (lf 6789140490831622602772) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1433759) (lf 3359067) (lf 1433759) (lf 1433759)) (node (lf 130304007577765) (lf 119853210615848) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044953874766020804) (lf 1103463281961631756) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16577781959) (lf 7674638259462424887334) (lf 16577781959) (lf 16577781959))) (node (node (lf 14429642899) (lf 112155286634507) (lf 14429642899) (lf 14429642899)) (node (lf 1387139475112755220) (lf 7896161325630509187124) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1695947) (lf 1103509463463952426) (lf 1695947) (lf 1695947)) (lf 2007251)) (node (node (lf 6375596055) (lf 1026932871938015243) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814629418) (lf 8412697184591615311930) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122609976631495) (lf 7674593206973476683784) (lf 122609976631495) (lf 122609976631495)) (lf 3227907))) (node (node (node (lf 1122313) (lf 3277113) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 837764092583575592) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289283) (lf 1026938370301657174) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 8191102048734865047574) (lf 7181492323) (lf 7181492323))) (node (node (lf 11879456905) (lf 3457381) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 7822230229749414133804) (lf 4228243495) (lf 4228243495)) (node (lf 129207314784459) (lf 1103483073708097556) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196226605860044840) (lf 8560226090190170095654) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1515669) (lf 94564442800139) (lf 1515669) (lf 1515669)) (node (lf 34638307680295) (lf 1053941276368257076) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107603027) (lf 1103509464403476536) (lf 6107603027) (lf 6107603027)) (lf 8121147447)) (node (node (lf 1581213) (lf 117656804786262) (lf 1581213) (lf 1581213)) (node (lf 12685107357) (lf 954868680561950784) (lf 12685107357) (lf 12685107357)) (node (lf 66526963769431) (lf 8191327221019652587528) (lf 66526963769431) (lf 66526963769431)) (lf 3195149)))) (node (node (node (node (lf 286739) (lf 3293463) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 1117018059967332363) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575607) (lf 1035933474928508992) (lf 12953575607) (lf 12953575607)) (node (lf 1558297154224275482) (lf 6272586616372495335436) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 112710479093893) (lf 3227975) (lf 112710479093893) (lf 112710479093893)) (node (lf 102815948431523) (lf 954863182198259752) (lf 102815948431523) (lf 102815948431523)) (node (lf 98531217821735768159698950) (lf 1053968763756265568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108474425541) (lf 7453313352777456877594) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 46732801187861) (lf 3473779) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645491159056) (lf 963864884700430380) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121509793849541) (lf 1103473179177041956) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726117) (lf 8191210153817619808312) (lf 15906726117) (lf 15906726117))) (node (node (lf 837756402579759250) (lf 864791188308672523) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361651826838) (lf 9150548930943806783542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1531272257522515988) (lf 5460866824533992112136) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 136905775456441))) (node (node (node (lf 872488965) (lf 3227943) (lf 872488965) (lf 872488965)) (node (lf 1026919682161262724) (lf 819740900531290140) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953559217) (lf 8412679184486756958292) (lf 12953559217) (lf 12953559217)) (node (lf 14832853197) (lf 7305739392490930634764) (lf 14832853197) (lf 14832853197))) (node (node (lf 385031) (lf 3375445) (lf 385031) (lf 385031)) (node (lf 1351106279510458404) (lf 105560632983592) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14564253833) (lf 1103472077786349576) (lf 14564253833) (lf 14564253833)) (node (lf 65427854647335) (lf 7969786163542802956324) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 117108525670533) (lf 963856091224653852) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 7084369478396991160372) (lf 12148170899) (lf 12148170899)) (node (lf 5436465227) (lf 1103489671985922086) (lf 5436465227) (lf 5436465227)) (node (lf 7584161841) (lf 8560289150480558047288) (lf 7584161841) (lf 7584161841))) (node (node (lf 103914386186381) (lf 963875882433953856) (lf 103914386186381) (lf 103914386186381)) (node (lf 136901614297269) (lf 864793390553235514) (lf 136901614297269) (lf 136901614297269)) (node (lf 65426915254343) (lf 7305586267904576503816) (lf 65426915254343) (lf 65426915254343)) (lf 16577716415))) (node (node (node (lf 11074183301) (lf 3309873) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 1026906483659112476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14161633475) (lf 1035944470044786772) (lf 14161633475) (lf 14161633475)) (node (lf 14967070927) (lf 7674638249566820237332) (lf 14967070927) (lf 14967070927))) (node (node (lf 1187857) (lf 3490139) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 125351037239336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044953874766020744) (lf 1103483073171226636) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1908841) (lf 7010591501604692099110) (lf 1908841) (lf 1908841))) (node (node (lf 118209782145171) (lf 9060483112) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973625493) (lf 963869282746941492) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 1103490772168654896) (lf 1712209) (lf 1712209)) (lf 2023603)) (node (node (lf 1564831) (lf 963886877550231636) (lf 1564831) (lf 1564831)) (node (lf 105015911276715) (lf 1116994970223116346) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976533143) (lf 7453250292487068925960) (lf 122609976533143) (lf 122609976533143)) (lf 3318163))) (node (node (node (lf 1188972292462395396) (lf 3473723) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 31338833158153) (lf 963864884028997672) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758931077) (lf 9150639020528540401750) (lf 13758931077) (lf 13758931077)) (node (lf 15369789635) (lf 8191183113528157863958) (lf 15369789635) (lf 15369789635))) (node (node (lf 14027202705) (lf 3408231) (lf 14027202705) (lf 14027202705)) (node (lf 1450159) (lf 819749696624312364) (lf 1450159) (lf 1450159)) (node (lf 1053955576194228418) (lf 1103500665894404116) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16712016101) (lf 6789194546121779052586) (lf 16712016101) (lf 16712016101))) (node (node (lf 1515657) (lf 94567060602924) (lf 1515657) (lf 1515657)) (node (lf 93696104703966975552176150) (lf 837769592691966006) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430150867) (lf 1103509464806129726) (lf 14430150867) (lf 14430150867)) (lf 2040055)) (node (node (lf 1335331) (lf 119853210615819) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 963875879816708160) (lf 12685058221) (lf 12685058221)) (node (lf 1549304248956297302) (lf 6051198665889813790732) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3326221)))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 1117021358502264843) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325111) (lf 7896161338824648720460) (lf 12819325111) (lf 12819325111)) (node (lf 122610379350171) (lf 7453223273088327909388) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 918820095555379332) (lf 3162443) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167055019) (lf 1035927976698888232) (lf 129205167055019) (lf 129205167055019)) (node (lf 14430101703) (lf 1117021358502264928) (lf 14430101703) (lf 14430101703)) (node (lf 130307766132901) (lf 8560262112390119358490) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 12147925139) (lf 3375481) (lf 12147925139) (lf 12147925139)) (node (lf 105564995961004) (lf 981879283209945132) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886871693) (lf 1103486373316771876) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676909) (lf 7969876246530466807864) (lf 15906676909) (lf 15906676909))) (node (node (lf 981886983952621714) (lf 100062001020939) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 31339772813353) (lf 1026920777310273590) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510330785989) (lf 7674476113383164837896) (lf 121510330785989) (lf 121510330785989)) (lf 1121531563521802424))) (node (node (node (lf 1409392645) (lf 3457321) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 837755299040804892) (lf 56628540153895) (lf 56628540153895)) (node (lf 4765294659) (lf 981901273442500692) (lf 4765294659) (lf 4765294659)) (node (lf 14832738461) (lf 8560117989505461846028) (lf 14832738461) (lf 14832738461))) (node (node (lf 81605370723245044590002182) (lf 3490133) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 116554675683368) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027366537) (lf 1103486371437723656) (lf 14027366537) (lf 14027366537)) (node (lf 15638257891) (lf 7969930278730879074340) (lf 15638257891) (lf 15638257891))) (node (node (lf 47832446984211) (lf 94567060045864) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824099) (lf 9150404814656219037748) (lf 12550824099) (lf 12550824099)) (node (lf 6375989323) (lf 1103500667102363686) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 8191327255104513048646) (lf 974931) (lf 974931))) (node (node (lf 14832345229) (lf 105559559241739) (lf 14832345229) (lf 14832345229)) (node (lf 12953526453) (lf 7896161328929044070458) (lf 12953526453) (lf 12953526453)) (node (lf 65427317907527) (lf 6493992579054663139336) (lf 65427317907527) (lf 65427317907527)) (lf 991329))) (node (node (node (lf 73735) (lf 3424565) (lf 73735) (lf 73735)) (node (lf 31338833174565) (lf 8486529180390187106332) (lf 31338833174565) (lf 31338833174565)) (node (lf 55531042086981) (lf 8412697199984778100822) (lf 55531042086981) (lf 55531042086981)) (node (lf 1004422578034032798) (lf 7969930269934786052116) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 3288473609) (lf 3244383) (lf 3288473609) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 136347495694376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99739700883462732043010058) (lf 1103496267310956556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642343) (lf 7674674288259443916838) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12416376981) (lf 126452897726504) (lf 12416376981) (lf 12416376981)) (node (lf 9002839869819446395028) (lf 1026919677798645812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396644407632502292496) (lf 1103503966308384816) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1108019663920054450)) (node (node (lf 14966579355) (lf 116554675683339) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844221098) (lf 9150639005135377612858) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8191327264458147414166) (lf 7969786148149640167432) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3383707))) (node (node (node (lf 106507) (lf 3244351) (lf 106507) (lf 106507)) (node (lf 57728186064937) (lf 94565516541992) (lf 57728186064937) (lf 57728186064937)) (node (lf 125908377247941) (lf 1053962166686449754) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 8191237156723686408214) (lf 15504007331) (lf 15504007331))) (node (node (lf 1812127763) (lf 3342697) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 9150422824656682041388) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 1103478675795738646) (lf 1679437) (lf 1679437)) (node (lf 199018786078794) (lf 8560118005998136262698) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 972878684649324680) (lf 864790088797028363) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 101717107859607) (lf 864791190456238134) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698602707) (lf 1103496271203270726) (lf 14698602707) (lf 14698602707)) (lf 2023655)) (node (node (lf 11208532131) (lf 125351037239307) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 981890278326222912) (lf 1564735) (lf 1564735)) (node (lf 14564384981) (lf 6789068428839538032652) (lf 14564384981) (lf 14564384981)) (lf 3260687))))) (node (node (node (node (node (lf 90117) (lf 3227925) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 7516979211) (lf 12013854883) (lf 12013854883)) (node (lf 11732417495893935505438) (lf 1026926274868412480) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1777877) (lf 7674512144379207122956) (lf 1777877) (lf 1777877))) (node (node (lf 42334217805837) (lf 3178821) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 963869282075574312) (lf 58827831877675) (lf 58827831877675)) (node (lf 1630279) (lf 9150621008329054142554) (lf 1630279) (lf 1630279)) (node (lf 55531981545509) (lf 6272631660065350516762) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 12013723795) (lf 3506539) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688745) (lf 9150449846254446313516) (lf 62125695688745) (lf 62125695688745)) (node (lf 1495239061920104460) (lf 1103496267982045206) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726059) (lf 7305739412282139934768) (lf 15906726059) (lf 15906726059))) (node (node (lf 85232590957989897410068490) (lf 98965106982964) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642742935) (lf 954863183003811894) (lf 105015642742935) (lf 105015642742935)) (node (lf 8043744303020015894674) (lf 1103500669518282826) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577650871))) (node (node (node (lf 1335431) (lf 3473693) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 1026906483658653724) (lf 99517413499013) (lf 99517413499013)) (node (lf 7084410014100092207262) (lf 1117004865827766348) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 120410684874907) (lf 6789167508031340363788) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 139271) (lf 3457357) (lf 139271) (lf 139271)) (node (lf 1053944578930204834) (lf 102262098051112) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14564253893) (lf 9150639029324633423974) (lf 14564253893) (lf 14564253893)) (node (lf 9003056068993060733092) (lf 7969741127546529169444) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10537312389) (lf 3187075) (lf 10537312389) (lf 10537312389)) (node (lf 3691421747) (lf 94565516967980) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 1103500666968145956) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772475567) (lf 8560181064089500958776) (lf 15772475567) (lf 15772475567))) (node (node (lf 1279038238836817932) (lf 981886979388424203) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35737953542185) (lf 9150611981338590085174) (lf 35737953542185) (lf 35737953542185)) (node (lf 9002984002601856041108) (lf 6493920521460625080328) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2007229))) (node (node (node (lf 9463472261) (lf 3375405) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 954848889352650780) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13356277955) (lf 1035944469373648980) (lf 13356277955) (lf 13356277955)) (node (lf 53332690001951) (lf 8560199054298754662412) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1302663) (lf 3227993) (lf 1302663) (lf 1302663)) (node (lf 130303739125925) (lf 1026938369496236072) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564335753) (lf 1103500665089097736) (lf 14564335753) (lf 14564335753)) (node (lf 128108608413863) (lf 6789194543922755797030) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10256777044239291965446) (lf 105562176487464) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1387139475112869924) (lf 864790092018352180) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1712335) (lf 1103490771766001706) (lf 1712335) (lf 1712335)) (lf 1666396739890462770)) (node (node (lf 4228112411) (lf 105560632983563) (lf 4228112411) (lf 4228112411)) (node (lf 1531963) (lf 8412679170193105797178) (lf 1531963) (lf 1531963)) (node (lf 122610110881943) (lf 6494001586253917896712) (lf 122610110881943) (lf 122610110881943)) (lf 3162371))) (node (node (node (lf 1237127) (lf 3408183) (lf 1237127) (lf 1237127)) (node (lf 57727649128487) (lf 9150638988642703196188) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758931139) (lf 117655261151318) (lf 13758931139) (lf 13758931139)) (node (lf 1859683) (lf 8191093041535610290198) (lf 1859683) (lf 1859683))) (node (node (lf 11879456909) (lf 3375461) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 1117019159478976552) (lf 4228259887) (lf 4228259887)) (node (lf 129206509478091) (lf 1103473178103300116) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500738601) (lf 8560145025396877279270) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14563860617) (lf 864785690750451723) (lf 14563860617) (lf 14563860617)) (node (lf 34638441930791) (lf 9150611980239078457396) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912791199888) (lf 1103496270263746616) (lf 114912791199888) (lf 114912791199888)) (lf 2023543)) (node (node (lf 12953313437) (lf 117656804655190) (lf 12953313437) (lf 12953313437)) (node (lf 12953559227) (lf 918839884616663104) (lf 12953559227) (lf 12953559227)) (node (lf 1777753) (lf 7969885227341442498568) (lf 1777753) (lf 1777753)) (lf 3293449)))) (node (node (node (node (lf 155659) (lf 3211543) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 125353386180708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691405487) (lf 1116998268757999680) (lf 106115691405487) (lf 106115691405487)) (node (lf 52232909840411) (lf 6124994649384040972300) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 95118293082253) (lf 3342661) (lf 95118293082253) (lf 95118293082253)) (node (lf 96218878664867) (lf 98963563118632) (lf 96218878664867) (lf 96218878664867)) (node (lf 12027736546106338197510) (lf 1053967664244621408) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134550210374361710628) (lf 8560036932408750424090) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 7748434236364146507923) (lf 3359091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446953) (lf 954857685445673004) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510062301387) (lf 1103483074110750746) (lf 121510062301387) (lf 121510062301387)) (node (lf 15772246187) (lf 8191246178216592326704) (lf 15772246187) (lf 15772246187))) (node (node (lf 120409073885339) (lf 98963563118603) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651925158) (lf 8412679167994082541622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 46734814781461) (lf 1103503968992739416) (lf 46734814781461) (lf 46734814781461)) (lf 8120901689))) (node (node (node (lf 1597603) (lf 3309861) (lf 1597603) (lf 1597603)) (node (lf 810742502000967812) (lf 8412490002516081475612) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115691389105) (lf 9150639015030982262860) (lf 106115691389105) (lf 106115691389105)) (node (lf 990912328639266970) (lf 7453277316283856453644) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 253963) (lf 3244369) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 105559559241768) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638077639) (lf 1103463281693196296) (lf 15638077639) (lf 15638077639)) (node (lf 57731273482311) (lf 7305703376888051138596) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 14295408773) (lf 9060024331) (lf 14295408773) (lf 14295408773)) (node (lf 12282405043) (lf 9150620983040286703660) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 1103478676869480486) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1892527) (lf 8560226100085774745656) (lf 1892527) (lf 1892527))) (node (node (lf 86322065875085) (lf 918839882200645643) (lf 86322065875085) (lf 86322065875085)) (node (lf 11511308769138242404392) (lf 1116992771199991862) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 48934106587207) (lf 6124994647185017716744) (lf 48934106587207) (lf 48934106587207)) (lf 134156258083004))) (node (node (node (lf 10000375941) (lf 3522861) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 9150548916650155622428) (lf 127005875364007) (lf 127005875364007)) (node (lf 13624729795) (lf 8486529211176512684116) (lf 13624729795) (lf 13624729795)) (node (lf 12913153249393488019486) (lf 7674584206371291693076) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1695903) (lf 3391835) (lf 1695903) (lf 1695903)) (node (lf 130304007577741) (lf 1026940568519524392) (lf 130304007577741) (lf 130304007577741)) (node (lf 972891882010476680) (lf 1103472078054785036) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16577781927) (lf 7969786164642314584102) (lf 16577781927) (lf 16577781927))) (node (node (lf 12282224791) (lf 116557292929064) (lf 12282224791) (lf 12282224791)) (node (lf 101716973740197) (lf 954862083492184116) (lf 101716973740197) (lf 101716973740197)) (node (lf 14966972615) (lf 1103483075587145776) (lf 14966972615) (lf 14966972615)) (lf 2007219)) (node (node (lf 6375858207) (lf 1053954470104891403) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814629402) (lf 1026922976333529146) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122609976631447) (lf 7969741112153366380552) (lf 122609976631447) (lf 122609976631447)) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 3359035) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339370061861) (lf 864785690750451752) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377182403) (lf 9150611998930776129622) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024035) (lf 8560036930209727168534) (lf 6913024035) (lf 6913024035))) (node (node (lf 14026940553) (lf 3506533) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 7896017206044386557996) (lf 11879702699) (lf 11879702699)) (node (lf 120410416439491) (lf 1103489670777962516) (lf 120410416439491) (lf 120410416439491)) (node (lf 136904835916005) (lf 8191327237512327004198) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1777813) (lf 1026915282100977708) (lf 1777813) (lf 1777813)) (node (lf 34638307581975) (lf 9150639001836842729524) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 1103489673596534846) (lf 6107619411) (lf 6107619411)) (lf 7986798679)) (node (node (lf 12953297041) (lf 117655261069323) (lf 12953297041) (lf 12953297041)) (node (lf 12953559221) (lf 954868681635692608) (lf 12953559221) (lf 12953559221)) (node (lf 66526963769429) (lf 8560262102494514708488) (lf 66526963769429) (lf 66526963769429)) (lf 3244301)))) (node (node (node (node (lf 548883) (lf 3326231) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 126452897808486) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 9150620994035402981440) (lf 12953575599) (lf 12953575599)) (node (lf 1558297154224209946) (lf 6789095450437302304780) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 112711552835717) (lf 3260743) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204227498147) (lf 963870381587218472) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893165251) (lf 126451354222688) (lf 13893165251) (lf 13893165251)) (node (lf 128108474425509) (lf 8191183115727181119514) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10182836931262867980292) (lf 3506547) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106114751783085) (lf 8412679162496524402732) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886871749) (lf 1103475378200330276) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 8560145035292481929272) (lf 15906726093) (lf 15906726093))) (node (node (lf 981871590655615122) (lf 963870384875814966) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9076653868811560468630) (lf 981884780768084022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1531270608053633044) (lf 5534653800828964536328) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 136904835801273))) (node (node (node (lf 1409359877) (lf 3260711) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 819740901605031964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953526449) (lf 8634040113371674230868) (lf 12953526449) (lf 12953526449)) (node (lf 14832853149) (lf 7453313345080875483148) (lf 14832853149) (lf 14832853149))) (node (node (lf 385055) (lf 3391829) (lf 385055) (lf 385055)) (node (lf 1351106279510458380) (lf 1116998268757737512) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15637995657) (lf 1103473177297993736) (lf 15637995657) (lf 15637995657)) (node (lf 13208400238713586335782) (lf 8191147092427720228900) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 117110136283269) (lf 85768349646859) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550856883) (lf 7822239241346715402292) (lf 12550856883) (lf 12550856883)) (node (lf 5436465223) (lf 1103490771497566246) (lf 5436465223) (lf 5436465223)) (node (lf 62129454063665) (lf 8191246185913173721150) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 121506572230797) (lf 963875879145439243) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526455) (lf 9150449853951027707962) (lf 12953526455) (lf 12953526455)) (node (lf 48934106488855) (lf 7969669054559328321544) (lf 48934106488855) (lf 48934106488855)) (lf 1827007))) (node (node (node (lf 13221666949) (lf 3326257) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531652230) (lf 1035913683048071196) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15235375299) (lf 9150621005030519259220) (lf 15235375299) (lf 15235375299)) (node (lf 14967070879) (lf 8560117993903508357140) (lf 14967070879) (lf 14967070879))) (node (node (lf 1140957193) (lf 3539291) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486564) (lf 126450683084840) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044953874766004360) (lf 1103486371706159116) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 62129454243941) (lf 7231952430489609371686) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7896026205551422750854) (lf 6442778635) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996881045) (lf 8412679166894570913844) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750412365) (lf 1103492971191943216) (lf 53331750412365) (lf 53331750412365)) (lf 1859795)) (node (node (lf 1826975) (lf 963886874261880843) (lf 1826975) (lf 1826975)) (node (lf 105015911276699) (lf 9150611983537613340730) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804653068439) (lf 8191120055436793167880) (lf 135804653068439) (lf 135804653068439)) (lf 3350935))) (node (node (node (lf 1188972292932182022) (lf 3506491) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 57728185999397) (lf 981879282806915112) (lf 57728185999397) (lf 57728185999397)) (node (lf 15369674949) (lf 1117010363386036310) (lf 15369674949) (lf 15369674949)) (node (lf 15369789603) (lf 8560117995003019984918) (lf 15369789603) (lf 15369789603))) (node (node (lf 1204243) (lf 3457383) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 8412535047308448284716) (lf 11745452199) (lf 11745452199)) (node (lf 1053962173398221003) (lf 1103503964429336596) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136355080093924) (lf 7453277332776530870314) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1777801) (lf 94565516541963) (lf 1777801) (lf 1777801)) (node (lf 101717107957927) (lf 837769593765707830) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698586323) (lf 1103490773510832196) (lf 14698586323) (lf 14698586323)) (lf 16712130791)) (node (node (lf 2617548835) (lf 119854284357643) (lf 2617548835) (lf 2617548835)) (node (lf 12685058205) (lf 8486466149786613104704) (lf 12685058205) (lf 12685058205)) (node (lf 1549304248956297300) (lf 6124985642184786214924) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3162383)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 136348502524016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 9150539935839179931724) (lf 12819325103) (lf 12819325103)) (node (lf 121510733373595) (lf 8560027917512914272268) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 918828891648401540) (lf 3195211) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129205167022243) (lf 1116992771199516712) (lf 129205167022243) (lf 129205167022243)) (node (lf 15503843527) (lf 136347495825504) (lf 15503843527) (lf 15503843527)) (node (lf 128108474179749) (lf 6494001601647080685604) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14295408787) (lf 3408249) (lf 14295408787) (lf 14295408787)) (node (lf 97318457409680) (lf 8412697176895033917484) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912724033677) (lf 1103489671851704356) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 8191237175415384080440) (lf 15906480301) (lf 15906480301))) (node (node (lf 1286173) (lf 100064618741814) (lf 1286173) (lf 1286173)) (node (lf 66524279136309) (lf 1035927976699232310) (lf 66524279136309) (lf 66524279136309)) (node (lf 117112149942421) (lf 7969624018563054534664) (lf 117112149942421) (lf 117112149942421)) (lf 9187586568371679461560))) (node (node (node (lf 2483134469) (lf 3162411) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137507) (lf 864776896805077020) (lf 56628540137507) (lf 56628540137507)) (node (lf 5033730115) (lf 8412697198885266473044) (lf 5033730115) (lf 5033730115)) (node (lf 995415378645057692) (lf 7453340366678639755276) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 1187975) (lf 3539285) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 1026937269984591912) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638143173) (lf 1103489669972656136) (lf 15638143173) (lf 15638143173)) (node (lf 128108608643239) (lf 8191327236412815376420) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 47832447049751) (lf 94560953106443) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824083) (lf 7084387492795500675124) (lf 12550824083) (lf 12550824083)) (node (lf 6375989319) (lf 1103509463195516966) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 8560262138778398425162) (lf 974899) (lf 974899))) (node (node (lf 121506572181645) (lf 1026926277217255488) (lf 121506572181645) (lf 121506572181645)) (node (lf 136902151184565) (lf 954865382027067450) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232641372183) (lf 6789140484234552836104) (lf 52232641372183) (lf 52232641372183)) (lf 991297))) (node (node (node (lf 188423) (lf 3473717) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 8634103132980131954716) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953868503918561476612) (lf 981902374027870294) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690018385) (lf 8191291198819703324692) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5435957257) (lf 3277151) (lf 5435957257) (lf 5435957257)) (node (lf 8707709976289488437388) (lf 1035953265466703912) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99740291179273090748661770) (lf 1103500665357533196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243881) (lf 7969822193439333613606) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1237129) (lf 9060614184) (lf 1237129) (lf 1237129)) (node (lf 9002857884217955877012) (lf 1053941275965521972) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716465226540220432) (lf 1103509463866605616) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2040053)) (node (node (lf 12819095703) (lf 1026937272333533268) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844221082) (lf 1116994970223247418) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076798002144061571222) (lf 8191147077034557440008) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178761))) (node (node (node (lf 221195) (lf 3277119) (lf 221195) (lf 221195)) (node (lf 57727649128457) (lf 1116987273641295912) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747289221) (lf 119854284406874) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 8191246163922941165590) (lf 15772442819) (lf 15772442819))) (node (node (lf 10403094675) (lf 3359083) (lf 10403094675) (lf 10403094675)) (node (lf 1433767) (lf 7896071249239915102252) (lf 1433767) (lf 1433767)) (node (lf 44535388921925) (lf 1103483073842315286) (lf 44535388921925) (lf 44535388921925)) (node (lf 199018786078762) (lf 7969903260431649685546) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 1269787) (lf 954862086109429812) (lf 1269787) (lf 1269787)) (node (lf 135802102669479) (lf 864791191529979958) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134467) (lf 1103500669249847366) (lf 14430134467) (lf 14430134467)) (lf 2023639)) (node (node (lf 11476967587) (lf 126452897726560) (lf 11476967587) (lf 11476967587)) (node (lf 35738356244535) (lf 8412697187890150195264) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885015) (lf 7010429357724455305228) (lf 16711885015) (lf 16711885015)) (lf 3293455))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 136348502524000) (lf 15235080355) (lf 15235080355)) (node (lf 11732417495893667069982) (lf 1035933474257371200) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16711885013) (lf 7969660049559096819724) (lf 16711885013) (lf 16711885013))) (node (node (lf 80999653353768227677749252) (lf 3195205) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 98962489376808) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56630687883331) (lf 9150639022727563657306) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731139018789) (lf 6272640667264605274138) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14161207443) (lf 3539307) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 918828889500385324) (lf 35737416605737) (lf 35737416605737)) (node (lf 1495237412451287052) (lf 1103500666028621846) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 130307900137643) (lf 7453313364872084783152) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 102815008792731) (lf 98962489376779) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802505322663) (lf 954863184077553718) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 1103509465611436106) (lf 1744981) (lf 1744981)) (lf 2039929))) (node (node (node (lf 1597575) (lf 3490077) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 1035913683047612444) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 9150611993433217990732) (lf 1581121) (lf 1581121)) (node (lf 999920078253867210) (lf 7453250294686092181516) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 253969) (lf 3490125) (lf 253969) (lf 253969)) (node (lf 1053944579064422562) (lf 1116994970222805032) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15637995717) (lf 1117019159479058534) (lf 15637995717) (lf 15637995717)) (node (lf 9003074083391570215076) (lf 8560036937906308562980) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12147990677) (lf 3219847) (lf 12147990677) (lf 12147990677)) (node (lf 3959857203) (lf 1116987273641721900) (lf 3959857203) (lf 3959857203)) (node (lf 8707854109071898132676) (lf 1103503965503078436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925327) (lf 7674755362948341383224) (lf 1925327) (lf 1925327))) (node (node (lf 156132597465100) (lf 102263641866298) (lf 156132597465100) (lf 156132597465100)) (node (lf 66524816023605) (lf 1035927977370370102) (lf 66524816023605) (lf 66524816023605)) (node (lf 9003002017000365523092) (lf 7674512142180183867400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1941725))) (node (node (node (lf 10000343173) (lf 3440941) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 9150539909450900865052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624713411) (lf 1053958868151566420) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756520526) (lf 8560262104693537964044) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 1433735) (lf 3277145) (lf 1433735) (lf 1433735)) (node (lf 130303739125901) (lf 117655261069352) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638077577) (lf 1103503963624030216) (lf 15638077577) (lf 15638077577)) (node (lf 15504007367) (lf 7231916401692590342182) (lf 15504007367) (lf 15504007367))) (node (node (lf 84023517546408279781031942) (lf 105557411561483) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387139475112869908) (lf 9150449850652492824628) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 13893198023) (lf 1103500667370799146) (lf 13893198023) (lf 13893198023)) (lf 2023669)) (node (node (lf 6375596059) (lf 1116998269764829248) (lf 6375596059) (lf 6375596059)) (node (lf 34638576115755) (lf 9150548933142830039098) (lf 34638576115755) (lf 34638576115755)) (node (lf 119311441649815) (lf 6789149491433807593480) (lf 119311441649815) (lf 119311441649815)) (lf 3187075))) (node (node (node (lf 1368199) (lf 3424567) (lf 1368199) (lf 1368199)) (node (lf 31338833174537) (lf 1116978477548830748) (lf 31338833174537) (lf 31338833174537)) (node (lf 14295802051) (lf 1117010363385905238) (lf 14295802051) (lf 14295802051)) (node (lf 6913040483) (lf 6494001593950499291158) (lf 6913040483) (lf 6913040483))) (node (node (lf 14026940557) (lf 3391845) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 1117021358502264872) (lf 3154468903) (lf 3154468903)) (node (lf 120410282221763) (lf 1103475377126588436) (lf 120410282221763) (lf 120410282221763)) (node (lf 66528037642281) (lf 8191246172719034187814) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14564139159) (lf 918828887084204043) (lf 14564139159) (lf 14564139159)) (node (lf 34638441930775) (lf 1035926877858742324) (lf 34638441930775) (lf 34638441930775)) (node (lf 1728595) (lf 1103500668310323256) (lf 1728595) (lf 1728595)) (lf 8121147495)) (node (node (lf 1581215) (lf 1026938371845161046) (lf 1581215) (lf 1581215)) (node (lf 12685107381) (lf 9150503900445091135552) (lf 12685107381) (lf 12685107381)) (node (lf 53332287348821) (lf 8191246156226359771144) (lf 53332287348821) (lf 53332287348821)) (lf 3326217)))) (node (node (node (node (lf 286731) (lf 3227927) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 125351842578443) (lf 1351717) (lf 1351717)) (node (lf 106115691405471) (lf 1026926275673751616) (lf 106115691405471) (lf 106115691405471)) (node (lf 50033349713947) (lf 6272568601973985820684) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 112711552868493) (lf 3162439) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 1116991671687872552) (lf 102816082665643) (lf 102816082665643)) (node (lf 12027736550504384708614) (lf 125351842578528) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1603336999258325028) (lf 6789167515727921758234) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 8412670155297269645356) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130306155323595) (lf 1103496268250480666) (lf 130306155323595) (lf 130306155323595)) (node (lf 129207851638955) (lf 8191327243009885143088) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 120409073901723) (lf 1116991671687872523) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651925142) (lf 8486466144289054965814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972254741) (lf 1103509466550960216) (lf 48933972254741) (lf 48933972254741)) (lf 66527500640313))) (node (node (node (lf 873787397950718084) (lf 3162407) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1026919682631049378) (lf 9150359765465805717532) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575609) (lf 1117004865827897420) (lf 12953575609) (lf 12953575609)) (node (lf 999919527894007962) (lf 7674638245168773726220) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 385035) (lf 3260753) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 1026926274868150312) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027382921) (lf 1103464381204840456) (lf 14027382921) (lf 14027382921)) (node (lf 57731273252903) (lf 7453277329477995986980) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14295670933) (lf 810733698323546123) (lf 14295670933) (lf 14295670933)) (node (lf 12550840499) (lf 9150638997438796218412) (lf 12550840499) (lf 12550840499)) (node (lf 8707854109071898083468) (lf 1103483074916057126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128658297176238) (lf 8191327247407931654200) (lf 128658297176238) (lf 128658297176238))) (node (node (lf 103914386186389) (lf 954868683179196480) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115288719541) (lf 7822284280641524072506) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232775721031) (lf 6272568599774962565128) (lf 52232775721031) (lf 52232775721031)) (lf 2023647))) (node (node (node (lf 11074117765) (lf 3178801) (lf 11074117765) (lf 11074117765)) (node (lf 819750800901554310) (lf 981870487116922908) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14161600707) (lf 1026937270790029396) (lf 14161600707) (lf 14161600707)) (node (lf 12913148743045081579550) (lf 6494001592850987663380) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1695919) (lf 3440987) (lf 1695919) (lf 1695919)) (node (lf 103915460010125) (lf 119854284357672) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476048404616) (lf 1103473177566429196) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15503777959) (lf 8191147093527231856678) (lf 15503777959) (lf 15503777959))) (node (node (lf 14429708439) (lf 117656804573224) (lf 14429708439) (lf 14429708439)) (node (lf 101716973740181) (lf 8412670159695316156468) (lf 101716973740181) (lf 101716973740181)) (node (lf 1695943) (lf 1103486374122078256) (lf 1695943) (lf 1695943)) (lf 2023651)) (node (node (lf 1302683) (lf 112157702848523) (lf 1302683) (lf 1302683)) (node (lf 1414162721943142426) (lf 1035930175722487866) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 118211661586583) (lf 8560036922513145774088) (lf 118211661586583) (lf 118211661586583)) (lf 3260675))) (node (node (node (lf 1188959098322862084) (lf 3391803) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26940786647049) (lf 918828887084204072) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295867589) (lf 1035945569556414550) (lf 14295867589) (lf 14295867589)) (node (lf 15504023779) (lf 6789167513528898502678) (lf 15504023779) (lf 15504023779))) (node (node (lf 1450129) (lf 3539301) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 810742497369554988) (lf 11879702695) (lf 11879702695)) (node (lf 129207314768067) (lf 1103490770289606676) (lf 129207314768067) (lf 129207314768067)) (node (lf 15638257893) (lf 8560262118987189125158) (lf 15638257893) (lf 15638257893))) (node (node (lf 12416360585) (lf 1026915279751708683) (lf 12416360585) (lf 12416360585)) (node (lf 65425170161703) (lf 1116991671688364084) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107586627) (lf 1103500668712976446) (lf 6107586627) (lf 6107586627)) (lf 7986798647)) (node (node (lf 1581201) (lf 1117010364392734806) (lf 1581201) (lf 1581201)) (node (lf 12953559213) (lf 9150539929242110165056) (lf 12953559213) (lf 12953559213)) (node (lf 1549291054346977364) (lf 5534689831825006821388) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3260685)))) (node (node (node (node (lf 548899) (lf 3162395) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 126451354222603) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575583) (lf 1053947873438023744) (lf 12953575583) (lf 12953575583)) (node (lf 1558295504352788506) (lf 7453178237092054122508) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 112711552966797) (lf 3293511) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167038635) (lf 100062001020968) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430036163) (lf 1117019159478976608) (lf 14430036163) (lf 14430036163)) (node (lf 130307497681093) (lf 8560117997202043240474) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 10182981046450943836164) (lf 3539315) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 963864885774172204) (lf 106114751766673) (lf 106114751766673)) (node (lf 112713566560397) (lf 1103478676735262756) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 7453367412465659838520) (lf 15906726061) (lf 15906726061))) (node (node (lf 981886983952629915) (lf 981884780365135883) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515577) (lf 981884781841825846) (lf 1515577) (lf 1515577)) (node (lf 1531272257522401300) (lf 6789032397843495747592) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1121531563521933528))) (node (node (node (lf 2483101701) (lf 3309863) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682631049348) (lf 9150404801462079504412) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 869299194305118384) (lf 963886876006727764) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832804045) (lf 7674674273965792755724) (lf 14832804045) (lf 14832804045))) (node (node (lf 647199) (lf 3424597) (lf 647199) (lf 647199)) (node (lf 1351104630041640972) (lf 1117004865827602472) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14564335813) (lf 1103478674856214536) (lf 14564335813) (lf 14564335813)) (node (lf 108203214755541699262988326) (lf 8560081973902582349860) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7822230220957683957892) (lf 85769423388683) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 8412535051706494795828) (lf 12282388643) (lf 12282388643)) (node (lf 6376005711) (lf 1103492970520854566) (lf 6376005711) (lf 6376005711)) (node (lf 7583965233) (lf 8191327254005001420868) (lf 7583965233) (lf 7583965233))) (node (node (lf 10537312397) (lf 981890277923356683) (lf 10537312397) (lf 10537312397)) (node (lf 136902151184567) (lf 918836586081779770) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232641470535) (lf 8191029983444245594120) (lf 52232641470535) (lf 52232641470535)) (lf 16510599358))) (node (node (node (lf 13221798021) (lf 3375413) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 85769423945756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8338874188302428700867) (lf 9150639019429028773972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967038159) (lf 7674737328758622568468) (lf 14967038159) (lf 14967038159))) (node (node (lf 3288473613) (lf 3162463) (lf 3288473613) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 128649974775848) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 1103490769752735756) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 7305739406784581795878) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1237141) (lf 125353386082344) (lf 1237141) (lf 1237141)) (node (lf 9002857885867424759972) (lf 9150548929844295155764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192783) (lf 1103496269726875696) (lf 62128917192783) (lf 62128917192783)) (lf 1859763)) (node (node (lf 10671579287) (lf 981901273039798283) (lf 10671579287) (lf 10671579287)) (node (lf 105015911211163) (lf 1035930176393625658) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804116066455) (lf 6789194527430081380360) (lf 135804116066455) (lf 135804116066455)) (lf 3514795))) (node (node (node (lf 1122437) (lf 3522875) (lf 1122437) (lf 1122437)) (node (lf 57727112224777) (lf 94564442800168) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295801989) (lf 1026940568519573594) (lf 14295801989) (lf 14295801989)) (node (lf 15772475619) (lf 8191210135125922136086) (lf 15772475619) (lf 15772475619))) (node (node (lf 1543675923) (lf 3539303) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 9150404810258172526636) (lf 12819226795) (lf 12819226795)) (node (lf 1053962173263995074) (lf 1103509461987557396) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1925227) (lf 7305739408983605051434) (lf 1925227) (lf 1925227))) (node (node (lf 1777849) (lf 1116987273641295883) (lf 1777849) (lf 1777849)) (node (lf 105015777091751) (lf 9150422830154240180278) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916739) (lf 1103500669115629636) (lf 14295916739) (lf 14295916739)) (lf 16712130775)) (node (node (lf 2885984291) (lf 1117012562409111563) (lf 2885984291) (lf 2885984291)) (node (lf 12684992669) (lf 963875880890449984) (lf 12684992669) (lf 12684992669)) (node (lf 14564384981) (lf 6272559594774731063308) (lf 14564384981) (lf 14564384981)) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3293467) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 136347495825419) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325087) (lf 963882477960216652) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 6272640659568023879692) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 918828892453732493) (lf 3244363) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 837765199746654370) (lf 864793387331960872) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 15503909063) (lf 1035953266137808996) (lf 15503909063) (lf 15503909063)) (node (lf 130307497435301) (lf 6789149506826970382372) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (node (lf 105564995960976) (lf 9150566939844758159404) (lf 105564995960976) (lf 105564995960976)) (node (lf 121510062301325) (lf 1103490771363348516) (lf 121510062301325) (lf 121510062301325)) (node (lf 1067481769849749676) (lf 8560172056890246201400) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15944730714125) (lf 100063074762763) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953558569) (lf 1053942375477149750) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510330671253) (lf 8190984947447971807240) (lf 121510330671253) (lf 121510330671253)) (lf 1121530463204868280))) (node (node (node (lf 4630618117) (lf 3195179) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 864776897878818844) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5033746499) (lf 981901274516242516) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 7453376395475658784780) (lf 1826911) (lf 1826911))) (node (node (lf 1302673) (lf 3359063) (lf 1302673) (lf 1302673)) (node (lf 130304007577771) (lf 116555749425192) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564237449) (lf 1103490769484300296) (lf 14564237449) (lf 14564237449)) (node (lf 16577798375) (lf 6789167522324991524902) (lf 16577798375) (lf 16577798375))) (node (node (lf 10256632915856606773254) (lf 98965106622504) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6863008549520194945170) (lf 9150422829054728552500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027448523) (lf 1103478677137915946) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 8191327260602071187536) (lf 811091) (lf 811091))) (node (node (lf 8117414155484147122316) (lf 1035933476472012864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16711622837) (lf 8412670162993851039802) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151126) (lf 7305649318299359805448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 925793))) (node (node (node (lf 319495) (lf 3506485) (lf 319495) (lf 319495)) (node (lf 57727112241189) (lf 9150611967044938924060) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940561512599404548) (lf 9150566962934502342742) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6510338137) (lf 7453178242589612261398) (lf 6510338137) (lf 6510338137))) (node (node (lf 5436219409) (lf 3318163) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 125351842578472) (lf 1433647) (lf 1433647)) (node (lf 99740291233317385788735498) (lf 1103509461450686476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500754985) (lf 8191183122324250886182) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1515671) (lf 7516520459) (lf 1515671) (lf 1515671)) (node (lf 9002857885867424645268) (lf 98963563479092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396716473473078771728) (lf 1103489673193881656) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2007269)) (node (node (lf 14966579351) (lf 116557293158484) (lf 14966579351) (lf 14966579351)) (node (lf 855787295844155546) (lf 7822338327135587500096) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9076770979996205891734) (lf 8560081958509419560968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211529))) (node (node (node (lf 352267) (lf 3309887) (lf 352267) (lf 352267)) (node (lf 57728185999369) (lf 819754091852234792) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840311429) (lf 1117012562409160794) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442787) (lf 8191291199919214952470) (lf 15772442787) (lf 15772442787))) (node (node (lf 12013707411) (lf 3391851) (lf 12013707411) (lf 12013707411)) (node (lf 1564847) (lf 864785692898099244) (lf 1564847) (lf 1564847)) (node (lf 44535388921869) (lf 1103486372377247766) (lf 44535388921869) (lf 44535388921869)) (node (lf 199018785882154) (lf 8191264189316566958122) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 50031738724379) (lf 954862082686615563) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841255) (lf 9150449851752004452406) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430134419) (lf 1103503967784779846) (lf 14430134419) (lf 14430134419)) (lf 2023607)) (node (node (lf 12013838499) (lf 126450683084811) (lf 12013838499) (lf 12013838499)) (node (lf 34638576148527) (lf 8486484164185122619456) (lf 34638576148527) (lf 34638576148527)) (node (lf 1777879) (lf 7231790286609372577804) (lf 1777879) (lf 1777879)) (lf 3326223))))) (node (node (node (node (node (lf 286725) (lf 3326229) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 136347495694347) (lf 12013887651) (lf 12013887651)) (node (lf 11732412989545260630046) (lf 1053947873035288640) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 2040025) (lf 8191020978444014092300) (lf 2040025) (lf 2040025))) (node (node (lf 81000833945388945089052676) (lf 3227973) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 1026919677798285352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630687948871) (lf 1117012562409291866) (lf 56630687948871) (lf 56630687948871)) (node (lf 1603338648727339076) (lf 6789149501329412243482) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 12013756563) (lf 3285391) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672361) (lf 9150503889449974857772) (lf 62125695672361) (lf 62125695672361)) (node (lf 1495239061920055308) (lf 1103503964563554326) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15772442827) (lf 7674674293757002055728) (lf 15772442827) (lf 15772442827))) (node (node (lf 102814874558611) (lf 1026919680147488820) (lf 102814874558611) (lf 102814874558611)) (node (lf 135801968320663) (lf 9150539923744552026166) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972369477) (lf 1103503968455868496) (lf 48933972369477) (lf 48933972369477)) (lf 8121032793))) (node (node (node (lf 1335443) (lf 3522845) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 85769423487004) (lf 125905692565637) (lf 125905692565637)) (node (lf 35738356228145) (lf 1035940071998275660) (lf 35738356228145) (lf 35738356228145)) (node (lf 999920078253867162) (lf 8191120057635816423436) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 385041) (lf 3178833) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 963875879145439272) (lf 1417261) (lf 1417261)) (node (lf 13356277897) (lf 1117021358502314090) (lf 13356277897) (lf 13356277897)) (node (lf 9003074085041038983332) (lf 7453250307880231714852) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14295474325) (lf 3416479) (lf 14295474325) (lf 14295474325)) (node (lf 3557187619) (lf 1026915280557473836) (lf 3557187619) (lf 3557187619)) (node (lf 8117504253868195217548) (lf 1103509463061299236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925295) (lf 8560199078488010473528) (lf 1925295) (lf 1925295))) (node (node (lf 10537361557) (lf 102262098051083) (lf 10537361557) (lf 10537361557)) (node (lf 66524279119913) (lf 9150620988537844842550) (lf 66524279119913) (lf 66524279119913)) (node (lf 9003002018649834291348) (lf 8191020976244990836744) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1941693))) (node (node (node (lf 11074084997) (lf 3457325) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360931) (lf 8043744272225569259548) (lf 100617059360931) (lf 100617059360931)) (node (lf 14161584323) (lf 116555749523540) (lf 14161584323) (lf 14161584323)) (node (lf 105784551419033653416149022) (lf 7674521155976508391444) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1695879) (lf 3342681) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 1117010363385823272) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638143113) (lf 1103509461182251016) (lf 15638143113) (lf 15638143113)) (node (lf 15504007335) (lf 7305703377987562766374) (lf 15504007335) (lf 15504007335))) (node (node (lf 12282159251) (lf 112159246352424) (lf 12282159251) (lf 12282159251)) (node (lf 1387137825643986964) (lf 9150503893848021368884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14966972619) (lf 1103503965905731626) (lf 14966972619) (lf 14966972619)) (lf 2007267)) (node (node (lf 4228112407) (lf 1116998268757737483) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 981886979791339578) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804250415255) (lf 7305658325498614562824) (lf 135804250415255) (lf 135804250415255)) (lf 3195139))) (node (node (node (lf 1630343) (lf 3522871) (lf 1630343) (lf 1630343)) (node (lf 57728185999399) (lf 819749693805658152) (lf 57728185999399) (lf 57728185999399)) (node (lf 15369543875) (lf 8486529212276024311894) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 6789149499130388987926) (lf 7181475939) (lf 7181475939))) (node (node (lf 1187977) (lf 3424613) (lf 1187977) (lf 1187977)) (node (lf 4228243499) (lf 136347495825448) (lf 4228243499) (lf 4228243499)) (node (lf 129206375243971) (lf 1103478675661520916) (lf 129206375243971) (lf 129206375243971)) (node (lf 13282196222757368004648) (lf 8191291208715307974694) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1220745) (lf 94567060471852) (lf 1220745) (lf 1220745)) (node (lf 31339772698647) (lf 9150620987438333214772) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 1103503966845255736) (lf 5839167571) (lf 5839167571)) (lf 8121147479)) (node (node (lf 1286289) (lf 1035945571099918422) (lf 1286289) (lf 1286289)) (node (lf 12685107373) (lf 7896161332227578953792) (lf 12685107373) (lf 12685107373)) (node (lf 66526426882133) (lf 8191291192222633558024) (lf 66526426882133) (lf 66526426882133)) (lf 3178765)))) (node (node (node (node (lf 548875) (lf 3277079) (lf 548875) (lf 548875)) (node (lf 29139809902627) (lf 1117018060974129252) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575611) (lf 9150611986836148224064) (lf 12953575611) (lf 12953575611)) (node (lf 1558297154224275530) (lf 7453160222693544607756) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 95118293049477) (lf 3211591) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361732267) (lf 864791188308672552) (lf 129204361732267) (lf 129204361732267)) (node (lf 12027736550504854511622) (lf 1117018059967332448) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1603338648727093284) (lf 7453250302382673575962) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 46732801122323) (lf 3424627) (lf 46732801122323) (lf 46732801122323)) (node (lf 91882494582086001678942224) (lf 9150539918246993887276) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912724082829) (lf 1103509462390210586) (lf 114912724082829) (lf 114912724082829)) (node (lf 1062978719843958954) (lf 8560262124484747264048) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 120409073868947) (lf 864791193073483830) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076626847213796245654) (lf 963870383332311094) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1531272257522516036) (lf 1103509466953613406) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 13872496543862660726840))) (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 9150395794262824747036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575601) (lf 963886874932985940) (lf 12953575601) (lf 12953575601)) (node (lf 14832853205) (lf 7231952416195958210572) (lf 14832853205) (lf 14832853205))) (node (node (lf 647179) (lf 3342673) (lf 647179) (lf 647179)) (node (lf 26941055082509) (lf 1035933474257109032) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143175) (lf 1103466580228128776) (lf 15638143175) (lf 15638143175)) (node (lf 56631493189671) (lf 7674638258362913259556) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 99516339626117) (lf 864776894657298443) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 1116987273641852972) (lf 12148170915) (lf 12148170915)) (node (lf 1695823) (lf 1103486373450989606) (lf 1695823) (lf 1695823)) (node (lf 7584161873) (lf 8560262128882793775160) (lf 7584161873) (lf 7584161873))) (node (node (lf 121506572230805) (lf 954868679756480523) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416639157) (lf 864793389479493690) (lf 12416639157) (lf 12416639157)) (node (lf 52232775720983) (lf 6493929528659879837704) (lf 52232775720983) (lf 52232775720983)) (lf 2023615))) (node (node (node (lf 13221601413) (lf 3244337) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 9150566931048665137180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15235342531) (lf 9150611997831264501844) (lf 15235342531) (lf 15235342531)) (node (lf 14967070935) (lf 6789149498030877360148) (lf 14967070935) (lf 14967070935))) (node (node (lf 927837191354318982) (lf 3473755) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 130303739076749) (lf 1117012562409111592) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874094915720) (lf 1103478675124649996) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9076843046387410583718) (lf 8560081975002093977638) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14429905047) (lf 117653515862027) (lf 14429905047) (lf 14429905047)) (node (lf 99517816152213) (lf 9150539922645040398388) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827023) (lf 1103489672657010736) (lf 1827023) (lf 1827023)) (lf 2023635)) (node (node (lf 1302679) (lf 1117004865827602443) (lf 1302679) (lf 1302679)) (node (lf 105016045559979) (lf 102262098362426) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804653068487) (lf 6789167505832317108232) (lf 135804653068487) (lf 135804653068487)) (lf 3285391))) (node (node (node (lf 9740061023700435124228) (lf 3440955) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128485) (lf 954857684640038952) (lf 57727649128485) (lf 57727649128485)) (node (lf 15369609413) (lf 9150621006130030886998) (lf 15369609413) (lf 15369609413)) (node (lf 15772459235) (lf 8191147084731138834454) (lf 15772459235) (lf 15772459235))) (node (node (lf 1712273) (lf 3359079) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 9150395803058917769260) (lf 12819243183) (lf 12819243183)) (node (lf 981897982156300482) (lf 1103496267847827476) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16712016103) (lf 8560289140584953397286) (lf 16712016103) (lf 16712016103))) (node (node (lf 14563844233) (lf 1053936877918584843) (lf 14563844233) (lf 14563844233)) (node (lf 93696104730989123407855654) (lf 7084387493895012302902) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107586579) (lf 1103503967247908926) (lf 6107586579) (lf 6107586579)) (lf 7986667575)) (node (node (lf 105563720745104) (lf 1117010363385823243) (lf 105563720745104) (lf 105563720745104)) (node (lf 12953559197) (lf 8043744292016778559552) (lf 12953559197) (lf 12953559197)) (node (lf 1549304248486510676) (lf 5682263784414951669772) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3293453)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 128650377510923) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015911309487) (lf 1116998268758130752) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610379350219) (lf 6493992581253686394892) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 774704907479523460) (lf 3342663) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102816082649251) (lf 1026920777309929512) (lf 102816082649251) (lf 102816082649251)) (node (lf 15503777987) (lf 128650377511008) (lf 15503777987) (lf 15503777987)) (node (lf 125909316706469) (lf 8560226083593100328986) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10182981059645083369476) (lf 3252619) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 864788446912544912) (lf 9150548925446248644652) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121509793849485) (lf 1103483074781839396) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 7674728341350577111096) (lf 15906676941) (lf 15906676941))) (node (node (lf 981886983818403986) (lf 100064618610742) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35737953558581) (lf 9150566945342316298294) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311307530389) (lf 7453115184498247565320) (lf 119311307530389) (lf 119311307530389)) (lf 1121531563521933496))) (node (node (node (lf 4630585349) (lf 3326247) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 7084387479601361141788) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 9150548947436481200212) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 8191183108030599725068) (lf 14832803997) (lf 14832803997))) (node (node (lf 647215) (lf 3473749) (lf 647215) (lf 647215)) (node (lf 1351106279510409228) (lf 963886874261880872) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15638077637) (lf 1103483072902791176) (lf 15638077637) (lf 15638077637)) (node (lf 13208400238163494748198) (lf 8560118002699601379364) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1237015) (lf 1116978477548142603) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 8486322028001467220020) (lf 12282388627) (lf 12282388627)) (node (lf 5302214727) (lf 1103496269055787046) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 8191291226307494019142) (lf 974947) (lf 974947))) (node (node (lf 12684861581) (lf 105562176749632) (lf 12684861581) (lf 12684861581)) (node (lf 16711622839) (lf 9150503897146556252218) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 6125057697579801018376) (lf 47834326425623) (lf 47834326425623)) (lf 991345))) (node (node (node (lf 1105927) (lf 3391797) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 1116978477548699676) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 1117009263874408532) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 7674755343157132083220) (lf 14967038111) (lf 14967038111))) (node (node (lf 5435957261) (lf 3211615) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486540) (lf 7516979240) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 58829979623499) (lf 1103492968776024076) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731273498665) (lf 7453313359374526644262) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10134659209) (lf 125351036780555) (lf 10134659209) (lf 10134659209)) (node (lf 9002857885867424759956) (lf 9150566944242804670516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192781) (lf 1103500667773452336) (lf 62128917192781) (lf 62128917192781)) (lf 1728691)) (node (node (lf 12819095707) (lf 116557293027412) (lf 12819095707) (lf 12819095707)) (node (lf 102816351084699) (lf 9150620990736868098106) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002144061571270) (lf 7305703361494888349704) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3547567))) (node (node (node (lf 1187977) (lf 3162431) (lf 1187977) (lf 1187977)) (node (lf 31339370061833) (lf 1026915279751708712) (lf 31339370061833) (lf 31339370061833)) (node (lf 15369543813) (lf 1035947767908532314) (lf 15369543813) (lf 15369543813)) (node (lf 15504007363) (lf 8560145016600784257046) (lf 15504007363) (lf 15504007363))) (node (node (lf 1812111379) (lf 3309929) (lf 1812111379) (lf 1812111379)) (node (lf 1433771) (lf 8412553061706957799468) (lf 1433771) (lf 1433771)) (node (lf 1053962173398212802) (lf 1103473178237517846) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 58830516477995) (lf 8191183124523274141738) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14564139145) (lf 864790093561856052) (lf 14564139145) (lf 14564139145)) (node (lf 105015777091735) (lf 8043645207327418089526) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916691) (lf 1103509465208782916) (lf 14295916691) (lf 14295916691)) (lf 16712130743)) (node (node (lf 2886000675) (lf 125353386082400) (lf 2886000675) (lf 2886000675)) (node (lf 7084401006900703232156) (lf 9150548936441364922432) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 136903762043093) (lf 6493920523659648335884) (lf 136903762043093) (lf 136903762043093)) (lf 3244303)))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 774704900767809564) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819292335) (lf 1053954470105055308) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066907) (lf 6789149493632830849036) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 918828892453707908) (lf 3342667) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1053937981860438178) (lf 102261024309288) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8486466157489704943750) (lf 9150621013826612281444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229124) (lf 7305658340891777351716) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 117108525670547) (lf 3506553) (lf 117108525670547) (lf 117108525670547)) (node (lf 105564995944592) (lf 1026915279752134700) (lf 105564995944592) (lf 105564995944592)) (node (lf 130306155323533) (lf 1103492970386636836) (lf 130306155323533) (lf 130306155323533)) (node (lf 1925351) (lf 7969885253729721565240) (lf 1925351) (lf 1925351))) (node (node (lf 156132597514260) (lf 864793392096739386) (lf 156132597514260) (lf 156132597514260)) (node (lf 66524816023607) (lf 100063075106870) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002018649834406084) (lf 5534689829625983565832) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007277))) (node (node (node (lf 4630683653) (lf 3244331) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 9150449837458353291292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5570617411) (lf 9150566961834990714964) (lf 5570617411) (lf 5570617411)) (node (lf 53332690034775) (lf 7969903243938975268876) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1433745) (lf 3424599) (lf 1433745) (lf 1433745)) (node (lf 103915460059301) (lf 1117009263874179112) (lf 103915460059301) (lf 103915460059301)) (node (lf 15637979273) (lf 1103492968507588616) (lf 15637979273) (lf 15637979273)) (node (lf 15638257863) (lf 7969759143044550311974) (lf 15638257863) (lf 15638257863))) (node (node (lf 10256777031044682629126) (lf 100064618266664) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1482805) (lf 8043645206227906461748) (lf 1482805) (lf 1482805)) (node (lf 14027448519) (lf 1103486373719425066) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 8560262142076933308496) (lf 811059) (lf 811059))) (node (node (lf 1302559) (lf 1053947873035026443) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 9150539925943575281722) (lf 16711688377) (lf 16711688377)) (node (lf 119311441748119) (lf 7969732104954111623176) (lf 119311441748119) (lf 119311441748119)) (lf 925761))) (node (node (node (lf 581639) (lf 3522869) (lf 581639) (lf 581639)) (node (lf 31339370061863) (lf 1035913683719208988) (lf 31339370061863) (lf 31339370061863)) (node (lf 11953940565910645915652) (lf 1026938369496318038) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6510338129) (lf 6125057705276382412822) (lf 6510338129) (lf 6510338129))) (node (node (lf 9731940489) (lf 3342687) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 1117018059967332392) (lf 3288719403) (lf 3288719403)) (node (lf 113813212455107) (lf 1103464382010146836) (lf 113813212455107) (lf 113813212455107)) (node (lf 66528037642341) (lf 8560118003799113007142) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1777815) (lf 136348502523944) (lf 1777815) (lf 1777815)) (node (lf 1499191) (lf 1116991671688233012) (lf 1499191) (lf 1499191)) (node (lf 14027448525) (lf 1103490772705525816) (lf 14027448525) (lf 14027448525)) (lf 2007253)) (node (node (lf 14966841503) (lf 116555749425163) (lf 14966841503) (lf 14966841503)) (node (lf 846779546229620890) (lf 8043699256020504772672) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9076798002144061472918) (lf 7305739390291907379208) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227913))) (node (node (node (lf 614411) (lf 3350935) (lf 614411) (lf 614411)) (node (lf 89464347826477860678582308) (lf 864790088797028392) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125908377182341) (lf 8486529214475047567450) (lf 125908377182341) (lf 125908377182341)) (node (lf 8634112179769926238370) (lf 8191327228716233981974) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14161191059) (lf 3441003) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 8412580083304722071596) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 1103489670912180246) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630361895557480490) (lf 8560199070791429079082) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 85231410240267290920763402) (lf 963869285364187188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841239) (lf 9150503894947532996662) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569923) (lf 1103509465343000646) (lf 14698569923) (lf 14698569923)) (lf 16577781975)) (node (node (lf 15235063971) (lf 128649974775819) (lf 15235063971) (lf 15235063971)) (node (lf 96111964126363120197550110) (lf 981890279399964736) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16711885015) (lf 7305577262904345001996) (lf 16711885015) (lf 16711885015)) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p35454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdac09e449f80ce127a744c26120b53976744836b1cb921f646e887ca0b703648024835a0b620d244fc87f113d20564918814a12701e406a82af00760212848c0290901423e0e780cea11b153c83b508b83f208ba41ec49d0bb91fe641e828881731fe405c508981e214fc067501781e220b62a080ce901b20b40444805920e20123fbc059017201643fb8917101a405a843c2fb01de033a842c88d0fb51f4602c807f0fa241b2841c817111d420648688f0a0ff197c2ae407380b201ca7fcc2e51ff141f6447889b924a226a3f9c2eb019d01be02c80b90fe6248c3ed806f000e0a8283dc65f0c9141e602c9078a04302e4810813e912302e43f987f71246245c3ed889120f301b40048488a0ef019417680cea0eb1094202507386d64012838c0c1063941a683484f6a0df00c404447cb81b214dc3e5506d8a62016421e848aa0d701642455069804a033a3fec7fd0171419e0a5838ca0cb1f7c45547cb84f601643e549278fe602e2150c2a1047d2436493890d0e85418e02c825b006a01aa830c7df109d417e7fa8072a053016401b806ca00b016481488dd106a08f40088007200940a602c87e3102240a243dc90710f5402600b80b920121f1a420c8dd1081221e48b8886a0bb07ec16b489790fe225a82dc8dd10393f7e7ef9042905b20b405c5059809a0b0482bc1fb04551fd63fa80b8a0170f1c05c900b02fd3d7e05c855d1ebe1fca80cc1f92031415602c80d3010a01b4829c7df0fd504f607c813c850b0f1c14250518ad618fc3084fef80ca3fba827c07d0509215e493885690db249c436504d915e21fc3f847ef908223743f7503781c60b1c81b504b85da093241cc85b121220e23eac7d511713fbe1768fee9197249c465504982aa0e323fdc7fb017122ce49388b2a08f0c941a25045864a0f2a821c32506854076070901c9003200449287dca083150c06747d381be1f4a81fc17d207b0c9481e483d8172402441e483b924620ea418c91710611f7e48b87dea07b0d0c7e683ca90d724a4435485790ae0d0a3f4c9250fd12136426830ea0771a247fec7431ffa238a81cc0e5206f013404b502f924a20f280fc05d205d20b63f989230fcd1f4e02180968fa3225c05c87d30ff91f1641688350f8a1f443ed8895203d40d63fb80b88f9702e43f987f70f8a1f2c3ed8891203f407c0375033922e2242818c83511ba2252817c1f7047d40b621e85bb09211f3e02d87cea057016c06c827701721fcc3fb87c50f961f6c406902980d6001409e502780b604f2812c53d019d1f3e3e780b8a047245c4065021901a245c3fb47cf8f9e1fe2428c7d110a1407e004848aa03b06d47f948099246202280dc06b1feb02e47fa87daa0330be403283750499206e483881a901f085c62f47cf8f9e203c09e5017849a0d7c09e5001a00220b280ac1c10279404e17c838ea023248c4164817924a205a807c1fb05492236491888ca01b02e4805c817201324943fa5007901e241c4195005827a01ac801c8092003248c3ed4fff924a20027fec92912153fee3e8883491fb249c47e42a1906a02e43e887fa846b0bd4150422d845a007411a4ff983ee08f27fbc30d109b02e44268ff592461fca7f9c04b012d3fc603282f91fdf07e41264fed803e00ac1154feb81d20c6a7f4c7830766053c19a838c90cf1d7c23686350b3d1f5e3eb88669f9b3f344354fe78ebe17dc3cc4fe5840608143ac491f8eb6180437787948fab1f5448f4fe3829e0e3a7f0c17d033d3f7e48d8fdd924e215a7edc76106560d5a7ecc7770eb60ed43cc4fd79f0200b27eac30b164d3f4e026822e9fa30fa40928fd090c324a44304fd18eb60cb41de83569f9f1d7c2b885f90c6e049c2d04fcd925221527e5c5690b213f26191823906dd243e48787429f8f208445ac91d116923264648929103d1f663ec88c90c1d3f1646888e110e53f0e49488c89f8303b418b4fbf8c223ef63a188cd123a243a45ec92911793eee1ed83dd06720a7a7dccfb50eb13ede4108859923a21627dac027005219fa7d9c2091f630bdc14f4faf87de1eaa7d6c2f505393eae179829e9f5318d438b84790a4915be2b4856f08b6005c44189230f853e9e389863109d214927d2c75d0d3e1e942cf4fa38ace163a7d0c1fd03f60f7a7cfc3db07be3e760fd8f9b85ea0a7a15fc1fb057e0a727cbc54b1f2d3e6620783da8bbf112c2ef4f978b823dca7cac545089613da7c9c3e707bd3e463bd85dc9f1f152c0ee85d10cb121de49188769f1b0fb43d54f859ee63e142ee40018012001400085330b66122409f8f8b91263e26483880e9f0f0f9419683549f0b1dec7b94f83818e00b27c0c1fd03fe1d627bfc54709ed3df603387950ee61dd424f4f7b965e0f9c5ed4f798a9e033a7bbc74d0ea6176a7bac5411ee7074c32c4f718ee61e6a7b7c77b18c9235649188d49edb02ec06181ee9ed72c0c1f38bb28f3b1d6c3ce4f698eb61dc43cc4f67863a3d9606481ee9ec703b47b0c43306393d7e49188a68bbf151427745d98bbe1d3c2ec4f5d888a142429e84ee9eb708a4110802c9eb31c6c3a48f578c720fd43d54f558c721eaa7a9c7031ea30bdc15048e5924e23927a7c4d70c293d363668f469e9704240c94c35986a311c2f38c62986b17a42f58c349e9315d42bb802c9e8f080417982549e8b18fc7a1c56b0c1d) (ReplayFast.packedGroup 6 0x2394343873d0b1d467e2b985a4a33b08941ad519b87720d728ccc18b0379465e3c185e0a32b1e0c1c6519388e646462b885a2a31f15c42d0518d87d61eaa8c5c3eb06ad462623c86a4a30f3f3482351858f06053c1c65183852a3e4a8c0c63109d218928bfc63322fb062c3134fa588e63e928bdc45d110a22a2098c1310b4945e63398671005945de2b98624a2eb0f9c3d54a15824e16824feca1513f945ce08881a2a2e3212c15a516f90d6207a8b6c29507b145ae19283cc942b1ef450a516983f60a7a8b3c07f00f2459a8b0c07f00fa45828b3c5570a0545963d883daa2c701ec03c81a0a2c3199c37f515f8ad218528aec05d112a40cc7fd9035001a08fa8adc0e1019d456619e9157803608aa8aac6310c55420684086b2a2a7013c04c5151878e101a8a7c35100a208c28a6c7e9111d38b606d80d301b238b28a5c27b229310f48a3c48b228b4214035514383a603bc416514180b616ec48b8f8b028944fe3b0875d046144f601b80d904f601aa89dc037091644e6842806ca26f0bbc2159108a26b010c04c513383aa04040c851318e3614aa897c61f1e9544b634d8481097618bc2d0512b81f607340d38190a25308b41f99127845a08bc1978356a24b035c01e85010111437e38890de924b0b940fb83c706d62492891c5af0289448601a806aa14319f4850511f893e1b2636286c90eb1447633f8758a23718dc3d5444f893e1332226c44f089a1d62805c07d05ce402a88cc3f306a91fe603e82e7078e1fe288bd001047d433686683c8a22b0dac07a8ff9200e409a889c25b00e1444621887aaa16f0b2c85b4925924a0a22887c2ef01da10bc18b491580622452886c1f320c6400411e510b86560d52884c0f10639441e2a5849ea20b018c0ed80cea20700c4280910180da43fe8298086a1fb001403650fb8e261c3a87cc66f0d3d43de43e8404a1eb0bc418d508f80c6423a879c0d3006201b2878c03500d943be1e382e7102a20ec8778011051143be1e381c302fd103620680cea1db0bbc0ef9016a1c3077c87050eb8bea15c443350e988721222873c71505b1428e0ed8063214543960178070a1c70d9c85350e185fa3de286fc66f0e1d437640a8180a1b70c941e450d98a02021a86bc35f0845435631a85a08a3b1afc24f4017827e3e2400b41bb81ca06ec28e8098a1a73e0411750d18eb61eaa867c5bb0289433643a8742a197163408a4805900a005a864c443093d41ae418906aa18f07dc808883b047a0a241af83c3084543161e1817ea18718d43d550c1a0023fe285fc7cd10a92496492883ea17b10e424550bb8a7e127a85cc0cd084542de28f809a85ab153406742d185aa1e9c16850b58fb22152859c7db00d942c604289270fd542be3ef8072a15b1a6c11650ab8fae1d0a852c0e50a36026a84ac71505ad11263f0806c836f06dc0dc87aa888f11242238758a11301341678523013541be16790a4a0d7071429a9034a0ab071444c502d80d6400c8534f7d85fa108a7b3c86110a924a606c82df006a0aa40fa8287107e249e3ef806a924b20c47fc49239ff61f8c039439182b60e261c48751072120363c683aa8fef01943fb456f80f22032150c05d054115b62b6856e8f9701fc3e547d18a6e1f423e2c05f0f890a1603e8284923b036c2ac49178a7240b248ac07920a9244e3ad8f7c921f03b47b3490980ce4222483c53320d5240603c906e80d70164035407180b201c2036c05900d905fe03d817e847b017411e408980f20222143c07d050d060603d8180830701ec0c1448d80be1232245c05f0915021603c808489b701fc26d448980be1222248c05f0921123e02f848e84830174120424580ba091211fc05d047d090e02e8242828b016c0a2413f80b604fa0a0c05b0281050e02d814289b301fc26c408780f2021a144c07d0511137603f84dc91f71d6c84a48e7923a243a45fc91d117d219648e886491c3247447347c9922e1f22461c9171185200e48b88029133248c49347c392461f0a440c923113121d6440887490bf220442f484b9102212a413c881104d234647088d09173238445c48a591c22292412c8e1104923e6484890091e7242447948a39212228a474c90911d11f3649487cc91ef24a447d48ef925223ba43fc87f11f1237e43f88de918f21fc46348af90fe22ba445c87f1115237646e88f69057237441548db920e236a462c907118921a648388688f8f24943e34885924a2212414c92510511d0e48a87429223244c3a1490b92221d0a3e6c90b0e85005e3e680168f931f2400b47c78f8e005a3e1c7c3002d42a61e381c305ce0ffa7fcc05d1ff1429e07c901580b64052825c0652095247e3b9891e9fcf1dd47f34f718eb63dc2350c75d0d410d663b0835886b71d841ad4f4d80ca3d32126c06504990956032825484a30194128424f80ca093a129c06504a51e563ad87948b431d7c2d0415380c6054a34fc75d0d3d1a9e3ae86a68d471d7435146a58eba1a922d3c75f0b4d168e3af85a28b3f1d7c2cf45a58ebe16921abc76106ad0d763b0835c86ab1d841aa47978eb61e5a3cdc75b0f351e663ad87989f0f1d847c34f4780ca3d1a852c2cd0f55428e17e9040a14319ec016509f8e261eaa84ec2b52137216c423c909108d426638b87aaa12f1c6c16950958bf61dd43ca505b854e407209ec1c300ba)) (q (ReplayFast.packedGroup 6 0x121e0308dbf1d72098406280190046442437882311d6108ee19182170cca46fc3b68ffc8277019c03185710bb904e64cb823913f5015e93383bf0c0e019c49c8f3900ca3bac0318e7f1e7a264c6da9267018a015c1db8e63125624fc09d81390ee21e5496f86ef096e3c344ac8f3505c2036411d8487090a00dc8044e6384c2442478649398c0e264c9338063127239f46f383bd00c6019c73d80651cd236d406380bb1cc63a04356826912a225642f287730d9e252c2b1875310cd398e03180671cf6019473480c7018a02ec00c80230de212dc88482311cf2158c7378e63006e10e427c80d904c2418c4a887dd0bca3b36442845a9bcf0efc9334de5932e27ec11c89509273499c1df806500ce264c2d98ee51e6e181c6da9267018a030c1db8de5127e0dac799842325be3c2c4a889430eb6031c06280bb0bca252c48f856312b61cb431a83090e2645d449c4de580ca019c77280c504c244247854db580ce018c0308de91b6a16cc6f2499380c6181c03385d924ce01943b887b513263b9c89b89e91d9a25341df830b1361264e303806300ce17644a6926713260efc06280bb04c2096c18e87710c0e1e54933801900463acc4f3c6f1077a08c24c9c7710c0e1e543da806300ce176493380611bce44dc37789e91bb625344f3830b047226c41da89929bbb095c6ee52df818a02ec18e52dd92c225ae109821712d54b6e31987aaa5b3490482352d780ca018c20c833307254b5603280611b8a3b0c1368e9ca5a7098412d8ea8a5a31c6411292cfa34a0d52966c06500c60cac1c752cb8e321a9a964c7c1131d4b1e33686cea58b25443e08942a0f31f8444990788f8b1f1411f52c38ea61d5c10552c1854a0a7c19992bf87ce0f6a95ec6370b3d4aee24580b7047d249e2ac892711554ae629884fb09b2116c443889c8d871b0c90f52b78a2a4ad622284eea56703dc0ce8180a563187c0cc51e3881e478a957cfe504994ab6213827906213d561f48f54a557182c0c147ef85be1fba954c4530eb14a9e31085de848b0b9412252a5820a17340a952a3838e0512950c47f00a21a9294fc5490e0e114c278529d91f2233a8e9c8f710a91ce63b287670ed21ce439b87b90f6e1eec8e9890311a228046498b9f18c6302494584110c7a193c32b865518f61cac30880cf02f607ac52a817d179e0ccc1f183daa3a728046498b9f18c63024945864f0cae195463d872b0e3e033c64b86f90df6135c1408c2123a62c8c1418bcf23830f8c8e04987a53a25541098986a53b086410a893ca53701940674fbf865205f47df52999192068294bc3e30f554a562b892938f061d6285dc4cf2176134a948c60110cd4a3e3338686a51b1ce439d9244a5171df420887b4a51307448f3528789d214aa936c66d24d90486198812106b54a1647b86f8a50719a437c528188ce11dc016527f834a3f1c2c950918036424293ec04f013d49ee1d082391dbd49e633392778d12469e8d388eca4eb181c3ce52738ee61bbc3cb52718c0a1e6288bd11700d549be77c8e3905563c22936c6ed0d3d49ae1f58354a4d308e48404ee18ee61e5a73acf111cea0d9c77052678ee249963038798a4c71164930c91124bf22e42c7525d9172244292dc5fd0bb548ce919885ca4b31a2492bc8e910b549561918344a4a71dfc41e52518cce1a22927c4d70df149363708688a497199c14186faa493135c307524789ae1bfa922c59124870d14920c85f117548fe1418e84a47b18f43da46b98d721d6291dc8f910e148e64748686a46f08548df51498a6e452291ac86d10c546363b0918ca46722e42c85231806201b48298900a45f1dd43cc522d8eea17fc3cc522b85e608041275229a05210c68019026862f03b491381f920961e041768317045610bc218832b20920d5a913c2ed243d4896027809aa447081c1048758a44301f416f87faa43f07e4127521d81e2158a90dc0f92041486627884f70c6246da90bc27b24023b7a90ac2e9039640d210dc25b03e6086a909c0d901b63aba908c65b0c95483e07182bb013548360eb83d50321482e07691daa41303b4903c1d3019d48160fd829ca40348046ee82651d9d480e71c80391ca5480613c825f04ee37328ffc57922f947f6333868ca3f713f427d8dfca27344e424451f981de038470151f78a66451424751f589fa021a3f7c2ab010a1fbc82751f38d9a09520bfc1c101f205fa8f8d0650ab547be0698031033a47ac03651ed8a96033a8f5d053010947a606d85312041432e01f90caa3cf0bd406751e581b201b2400c58d100201b28f1c64f0331478607a80f91bdd200640081148a3f147c2b151df837207ba8eec1070331476e0e880cea3b300cc036502180b640828ebc055005947563c08758a3a70c541f6871b011a0b5a8e8c2df03ea0aa414351cf8b8a47360ea810102a5472e19583f306ad47260eb83d505ea108a8e3c3d51f594716176831aa3870b2c18fc0e301350c6618f80bf06314706204833307b12d865b091c1151a1b845b151c18dca1b7c5434b6196da2a2c3718b60a37f199434451bd8ace17942c851bb91de238a81dc665207546e609683b906ad46de2bc8626a36b03ec0c851b388da169a8d8c57310cd46be2b9859ea35b03942b151ab877e1e628d4c0e50135469e42f8342a34b1d5435251a38c5e15cc2d051a19166) (q (ReplayFast.packedGroup 6 0x23dc8b081250e7e19941a189fd0f6e0e54939896e824b01f403c8219056a210c47b9161108a238442c924d0d121b4436986df13fa25bc3b98797072a0d0c19187bf137e04944a0496f94321c4c4e7493b92ca1c4c4b791610cce23fc470924d12754b76199838aa49b085c92649bf937e1c4c4d552d78e6a140a4c5c5f50b3d26164c587bd13094b562fe85d8a5a30f941ec52378dae48da966c2ed04a54b262c68116a273009c00d823091232244001800f22714b161b98250a56310cc0f7522183f2094290dc7550d9d478e33787110d4146de06c87c4a29b10e4246514781ca02724aac54905ee1c2c39647c592aa1f1289dc1f304b208f2122c1f7048944de3bd85790c9e175a89ac64f236d44360288134a16311648fe506381d20c7273fc0311cfd407e08492b0a01302dc05a823d200e050a7d5c1f305d208f27b6c0df22693d7e3d487a505260b627acc2b90d363d060fd822e9e7b15cc3134f398cf200b279bc43b09f6136279ac2011f5539fe06990b086ef075c1ea82f506ee04040a9842302ca06642bc91e30ef6175a061c0c304c239fa799c6c104a53cb61f892d09e1b03640354f0b852a0b4a775c2ed049d278e17180dd0e663d7a4ebc9e313ae17a44e849e38bd6179c4f14ee78c6a1692772c1a901313b262b4858e9d8f3fec11f4ec58c1219621e7c62103250afe1e782be9d77413c42092209d730d7c8e44e2180f201fc710464b8b76192c74f4ea180c605e274fc1c90b7604fa740c10d02f139fe12d8eaa9cfb1e0c1c94e798072067408a4e6f8d3e398e3a985a49cbf0abc0444e4d8c8e237c4094ddd83e608f26ecc8bb10be0d22325c81311be192a6e4c7390f1d284e0fb82a094170b9480f49e984b644324f3c7710f2927963be92d693bb1edc50047d58faa1e3a4edc66d0d4126c63a9874d0bb9266e6ee8dcc93130ba483949879fba0d224bdc71b1f1925ae21e84d892c3070490d495b84321a3a4aac015000e451a49fc367127d253601b806d129711744a3c8850fb924f633286868033181c00c44878c62463209cd14d010d04963bb83b50f2d015e38c87aa8033049402b87751ed20efc1de879500324b1202bc12500ae154409c8f690ee20efc1de83b70f2a00644a6893d127e0c8c37889550ee21e543688f69072a019c03084cb0dde115c4ac86650d0e39bc475894b11723e8a00cc0c501760194030801900461bc411884871b9636fc12b831d1bb1121e06280bb00ca00640118231090e3a8c136831d1d95121e06280bb04b6098418e8eb08273049402b806700ca018c0308019004637a473f8eeb1e7204e4132825b04d23cb475d89e71e8104e62a8806700c225444a685b709a2132c37886ef0da2115c4ad895512b2155c33289470d0e11b4475925f129504960928f69077e4b12092c139024a0eec7b441258272018c03083bd02f204947b643b18eee0ec4966413982720e547b44139827204ee1df8f68827304e43bb83b70f3104e602b855100ce018409d84d10dde015c33081388277015c09d899b12c21dc43ca80c50176006401186f104620c7424349618b0a154406280bb00ce01940318061004a006401184d109961bc437786d1090208c418e92d50f2225ac4c1897713121794185897f1d3617747b689871eb225824b5c019004608c44bd896b131e26ec4de89390646264a4bdc0bb018a0c74032806312f6399474d85b313c925ee032806304da25ec4b8c5b31cbd25ae05d80c5063a019c03185dd12d60c1418589711eb23db24b5c0651d363db47ac896a935b10e489d499b8ee21e54378806100ca02ec062831d1b86006401182311b6e24e41858989042e282a49cc977042e26ea09dc0570aa21e1406280bb00ce019403180610032008c26886f104620c7496a8791090e24e46d58dc30b6604ec4bdc9b1061627a249cc4870a66019403180db1272397c2d985ef118a41e249cc06500c609b401a8e6500da16cc3f088c50bdd121e033806500c2371c061ce9f04da3b1a02bc0c501760064011860724ce0e5402b87711bce1e541db83bd090e4b1473186f1046224e44cd80c3063a284a061c019004608c49628771018e03140618065221204ec32c857312f6277209dc13b13ba1ef44eb499b8ee21e543788019004608c406380c50176019418e899b1426158c948897b935a25ec4ed830b042e3a6a509c06500c23724750826d1d91266e06380bb00ca27744c48a0b10ce085c2b18ea092734b143b8806700c624e44cd85dd140217944f4499b8ee24b1449c87951cc61bc4377899b1cfa284a49cc7951cc61bc406280bb00ce018c18e8e4d12720c2c4db85e5136217743778e791379393600c80230462019c03280631d8e399474d85b31c9a17744bf89e5842e279273ec76d0aca1e5473c898914160c8c10b86651cf742fc1a14e798da2031405d831d1c9a0c2c4bb89bb0646085c4c94e4d8032008c1188585018e02ec03280211d923a6c25b8563130e3b142c68e4d026a3d6496e4e6f818e030c09d86590ae618bc8d1859f021a115c1a292570d0d398e37781391cc61ef45094e6384724b2249cc98f0616266a243d267077a1dc430387951bce031405d80610032008c378831d046224e496284871b6b095c12d8dd89327469c8df49398032008c11880bb018a0c7403280611b963a8c765826d2589) (ReplayFast.packedGroup 6 0x179c5244c618bce3182976cf9307b2075c0c9516fa2e645bc4e451dfa3be457a7e3cfc723794bae3bd8758a5d3030427b52e789ee14f429652e5805213da098c63508f604c2971c3ed21a14b863018866a5af3f141e652d3a5a21ef43db8c48a5a3311c3dc8c56a58b4b14964c7bf0f761f0464d52c5a58a1ee43db8c08a58b305c3de8c0aa5730bac15252b1803e08c2956c561019d4aae2bd802ca52b053c96a41e183c2033a943c4570da24a3a93dc8b911d549ce2a482f724e5114e22984450d3d082610481fb0d4149ce152802b09ed485e2be802ca42b11bc9365211871a07560ea81010325482e10686a4868b246c7ee88b3068a1d042c85079881e41e2891c76d224547fe016833b23ef15f43ac51f390b223328efc8c922e5471617b82a48dff239c47f86fea37304448de517da2c245c63df87c116b945865a087bd1685305660a87c10f7e325a60acc070f7a3052866c76b0cca43328a8c39724a9452e42f9254a28311f4897c2270d4944b6532811118ad448e47388fea22b0734067510388de1a926eccdd90b2943663e087b917d942de10082f3054941e63da877912a9407e3de87c11685402e3b887b49f6703ec09a4f99839a07ba7acc5eb0bca2d5279bc6d31325249e06d89269e6701a490b4f0b8a6e452a77fc05522593bf60e1900a8ff3070c3fc4efb807e4b22779c0db20f13a9e17192ac9d1310ec95c47ef81aa1fba741c6dd24f539e602e92149cbf14d49084e4381b647da71fc1c9228138ee17391509c4f071c88a4e2185c23a223e8c0db0fa1386607692b09ba31c547854d9781ee39e201dc03b1cbd286613292d2942f07149554a0d8c624a1a504c75f252927fe0e491228a3f039428f421b806a086a4fec0d721b127e60e991de93e70bbc90549eb81e20c6a4ecc0d722050a161738284922f017c48b49bf84064b124d3c0551eb126762988f36930b0bb479943cf83b20f3a4b2c2f11ec5257607491c4926b0fac8dc49018da646fa468c2fb23e5214e31991fe908b039485b482381a62402381c3e31f311bf619692d08cbf076480f42bf85ea0afa281c3bf24590b2e0ec912e8377012c0dd42c38e123eca092c7050a320b144df89f9013502be03f807900fa02bc16581250e063892092c2cb015e1bf43888a0d130a049403c807f00fa1c544b98219056a210c43589c9134e3f0c37a84f900f6140c7478ea70586013431e809f0c26062c4f945038e0602ba165c0af0dfa1c445068985024a01e403f807d0e2a25cc10c82b51092229428188431f861bd403d87050596384432f863d0c42184c4f9465f80f201f4713865f10890b2e05787050dfa1c44506898500f201fc03e871512e6086415a884310d627244d38fc30dea1e9c03d82c30c7a184c4f986211d063e840268232858701fc03c812500fa25cc15a8849114a140c421886b1392269c4128fc300f6211416189d913e6197c30942c380f601e40d08934815f1bf44c2807b00fe01e403e8965142e0b2c4118e411c4a38540578f3512e638844ae88711392269c1ea8e3b0f6a1df43bd899d239a0dac70740af80f201f403f8e25024a028400180af015a0a9c38c82c3057a283470c8e2b22c2085c1878903109e214c45287df115e141428186851c8601ac2ae8d970cb6131c71f4823930a1bf44b2812509f21e9403d807f11a225cc4ae882310e2233c4e489a722c624d44fe89d913e613d430a915f088a11442b589df0b3e17d44f549fd8a9213cc278802b08a245f415149f9803a007c14f80cd09e10b2e4c286fd12ca27e40708a170596049427c87a500f601fc912809d0136012c4b9895d10e2233c4e489a713fa27cc30a915f0aca16944ef49fd831618a2165c1250f4a1e7c0508003015e02b403f807900fa0a9c38c906f05960b145068efd1d4e3bcc8b0821712060c3c452884f10a6141428187df115e1a14035855d1dfe374432d84c71df527e64c286fd12ca038409284f900f601f4468809d0136007400f84f509e2033414f89d912e6269c4ae832510e20f324ecc7a70f4a27360c589cb8c4e1d5c1ef48d1942e0494501807f00f21c64506916112062294281865f11a1272603d807d22d526fe05f80c1053e00ac27849658dfa285c4c286fd12c925be2a7896d85ee033a4b2c1250c7a234427c89650e39257603c807d108e0ad4109895c92cb255c50e89058c0e24124abc7b9140523463d2807b00fe01e438c8a0d22c2240c45288d10a0a184c22b845913e6277c2b9859f0c02280c3dc8a1c8dfb261437e87bd108925263a883d89277086415a4845824a1e9403f807900fa27fc38a871112d227e410c82b5108621247e188a50a0a115c22c89d9108a180c2cf484580f601fc2b285730c2a27c237ec07f00fa211437e48e183f20932422c125120622948b388451276240c452916711fe23844fc8667249a254a49dc71912d1241637889e6908b01fc03c807d0dfa2414481884b114a4b5c159412580fe01f409287110e321c5c4e589cd12ca1bf403c807d120a212c159830712910496092807900fa272438d871312da2834504884505660c1c4ab484580fe01f442188f70df9049603c807d024a21144e68713142e25cc8b0821922e22412422c71b13990496092893b0e2a1c6c4e591610cce23fc470924d1291049603c807d04320ad4422884310b2)))) (q (q (ReplayFast.packedGroup 6 0x4ddc60a8bf109c24fac5f446298ee2279c3cc86d1072a49da270c3230cce159c3b787431216217c474834326724942048c75b07d2024431b87ab27ae1c7404887c10f7a270460a93570cce2dec7e88fcf22fa2fd4191876f02622ffc2b5890b11d24a1a098c637031615cc314862b026222fa048cfd127de1384048877126ae2fbc2ff89e70f321b441ca8c150f821ef459f856917c6116426b925f251e19743ec88e2967f2f7c5bb8b3f269e42c419191a697df30543338bef0f821ef43038b0117c62fd48be89e70432179436893d897df1f045ef8b7717de2cfc22c83230bca1dbc9e553ef81224ff2270c7c10f7a2faa048c7c10f7a2c045f58c150ee24d5c5bd8fd122fa0864191809117ea17fc3cc839513ce0d0c36893ee81231ef43e0935716f645f42708bff0ad23054333863f27ee2334308817b01214ff63ad93fba7ae18cc1f493f98e3a1eaa9a9c33326a64b7285fcb9f18f62d746318219064615ac3b790bf1141118e80584630cb14c9e3689326a69f085c9a753f786461dbc47353f58dde23ea9f9c10d041a0d6a9f8c5fb0f354d7633386fa917f13949c044e18c720fa40c584e10c521d5c45f917f07ba18f4329841b00324d729f7d25724a14fb610c9278917f0ce47d840918c0e279c37787710f324fac3ad8f550c7222fc04853db8cd2124e3b682390d65118e2a7900a812305749ed875706720cec23185dd00ce12ac24a84a51f2a149c048802c88c7118c39680c908361964805446386760ce42a4849308c611c47c144938abe031c3aa87570c72149c0489381092611529edc3e91f360f7c1ed93db00460bd420e93e926b94fae2369368917f18e442984e10c521d5c8aa84e50a1a144c24f8171099518a631c84e107d23e6c1ef83db00460bd420e935c89c3194427086288b7b22fc2de53e98caa12642ec52ad8abe4ab29f3d29d0df14f9603382d4a7c700ac2c153e189321cb29dad3b523a94a1e3028ee1250e279a9efc21926454f6e7cd83df004e4f6a9eec44d093d4f6e015858324454f6622c8ec924f61a3a92fc45924bd4f5e4829386a48b0c8c2b49244a7ab2fc43df8c62a7a728043df89b6a7a330843df8be0a6b31bc49ac53cf85f64aba9e6c69f00aa08aa9e5c56724c14f263b785bca78f15ec7ad53c58de223ea9e1c57b25d54f062bd849508a94efe2a384f2a77b15ec3ac53bb8a7a13ca9dccfff111d4ede7e18610a76b233445a8ec8a6b3181c9ac53338646084c99941bd809e06f29d9d2810d3d4ec623b86a2a6af10649ab53afa75e2bf41858a74a75f0c241838aaaa75b151c2785395a72a2d7a9c8c7b9272120164028112a75731f49d4c7bd190d4e863bf93a0a6f707ec9bd53a78f86220c22e53a58cda1a8a9d1c3b323094e8624e86cea73f1dec9b6538b8c1e4e2c30a51d58ad2184273ec1bd01c2026a598c14f1cf929f63ae866d23a9214e3278852873f29f41cf83a114fd29f653e83a916614e765c38399157d4e6e1d3839b15214df663e856918914bfe9be839725fd0e961d283a707362a3a9ccc3a507462b629cbd38107b14d8e3b8936d0a9e4d8c32c5393a7261ee49cac7bd16d94e4e5af93918f6e2d729c5c17b27154e3e33486fa96cb1b9436e8b64a71b4e041ed538b8c7a4bf29c4c54f1ee54e1e0f492c4a70b15c49755383818219629c0c339067600b28f4c07f23d14dfe06680c106354bf697e936ca6fb2a6c1d18b7ca5cf4b9c295537b85d60a7a9b1c1d926c54de62b58b88a6ef2e7c3df8b789f77103c7dd937585ee0f729b9c54f0cb14dc60668658a6df0f641618758a6db103c3da536b888a13c29acc3bf0f393b8631b93588dd71bac77053698c6e049c30185a6a6cf084c1a153658ae217dc2cf53638192077c7dd52158e2e48529b0c75d0e2e3d529afcf8104554d5e3bb833307d20f6479a9356a6b318149ac535d83ce033a9adc33308320f6a994c33308320f6245fc8bf119941e61f1907926514d6609385a6a6af0edc96e531584324c52600cc7d0f8230029aac7810cf21d629a9cf3507b13e6e1ef8f9b07b54d461cd83a7152d4d3e10c8a72a69b1d541ec534b8f82295a970c57325c14d2692c8348a68f180c2d0534598822c2c91b8ab8a6871d6c19987770eb14d062b58b08a67f08641098abaa67b0ccc1f0525fa51e497c475533b8ad231762b38c5ca6730e543689274a66f152427953358f721eec2f38bf0a6670e641a151a188b24682998c027053d4cbe0708096a65b1dd43ac532ba162495c4505329881e2522921d2430b294c0698088ea831b063420e86270e9e1ed2919c56724654c9e2f189e6a64b0c8c3b687cca6470c8c1a15321a4ae0d2298fc6230eb14c763c1814f0bb54c6e3bf849d0bad4a161db879691430c8c1cb83428a0b141494288a0a633013404f531786460e6c1a149cd8c660fa44e652a988a24aa298ac21714e94c4e2f385eb18bd4c460418504a61f1d243d5530d86460d1a985c3e3066610241ed5309809a0262983c36f1ece4952982c21715651d0647588ed10be22e41a387410b254c0e0728098a60322e42ca52ff87322aca5f2cbe50f82308a8dfc217237d4bf63a88702a5f714f4278514b8222452a97cc4190efa1ed297bcc8f0bca31aa97ac4591f454bce225854509e14bc6264804909a125264a487b498b315a42b38c58a5df) (ReplayFast.packedGroup 6 0x1c2c27849fb843224024fbc17d20a1277631b8127268d26de37a872c934b18dc7d7499786ca0d8c73449838c06519a4b3c7550e9a0e3a4a8c3250f99006600c895091eb0ca41fd836e91430f9c8b640198032277450283bb8c0e279a00cca0100321bbc3db8a0487630a5437e401993ba281400c80c7872a499a00cc9dd140a006448289f6803327ec4ee8a051402031c06288a10762265c3b68de5003218f480583f90db61cb405d86650d6623c447a88e50fae240491b836f041a259c190832907e20d544d283bb063a3742450c0190c7a402c4c1890513ee199410b924d11da217c82189a513ca103c4cb88a1136d51a673186a4a8cf11cc863546588e649b2a31c2f724464b02a1ac6cd280d5086118822f07e20cac1d783569de714cc7794e3b838638ea710c3671c414f4604a93d0a64f18cc99351418e364502939c70b24e5462638b91889ba30f9c6e8403b81aa00ea506c713141927e607089f8a35f1c64a1a43e587ca5082863c62f235d14a617290c68a4f14a43d285269d4f0b8c3fd88511d4d51860358007047d258603d8960a8bf011c7eb545d893a17f4268545b862a0c4c067545985fa402aa2bc111208d51561f887aaa8a703bc820545185ee3f4c1ee81070325513ea2587b5086a51361789208a897105420980cea893053c2fe8178a88f0b6c16c8313054951160a8838ea88742948fb5441828e0e3aa1fc74f0ea2042aa1ec0df013550ee338846b0d3d50e63658758a86f1e04367411fa7023d2408f802ca86b19cc10f86a0a86715ec22a53bd8f064ef208ec229023950c614182b0a85f3adc71c82ad1df1474e8e986faa85b11e4296542b88d615d42d2542983be0f6aa13c2830791502e33786a12816509602a869e93fb00f44fe542383f60a8a9e6c75503fa4f32a10c32d06ad507e0eb8198a2af009c8ab541d888a00b2a0dc44528331524277541781ea04fa9bcd3791725505617a82a496d72dac57753c788a213ba955c06303b6041495581529f071d747c1875d23ee4f1a9ffc38b02ca0e4a08ec3f302394ede17c824ea5270e4c1e050b18b7625827c1c32b25250626319858103123e0c9d6862a9f0718cc9db862709e206247c14c5da162317461f411fa7fe047c0c3815f021504767ad94090239504e3c090a50eb1047608e8356a7e723dc37d4a19a7e636ec50c8e9c84ff084c13f54118426410aa07c38f020a1d625b5cb3d05062daa8fbc78323ed503608e802ca81719bc38790570d41502619783310059429619a94088b8f013c85245bf8b8e16fc3ac54058af24eda9f9d40527e5502619b802ca80f0bec127535782420d6c197802c87534d5c1d4540584da095c6e254039bc23c241308edea8031e0c2be83370eb14ffe31b8f49005a047c2d053fd8f063f8a9fdc14f07114fe63ab838aa7e73b0c50c8dd4a7df0b844f453d9867a1d62448c05f11214806900827d04f2099c6e153d781fa03fc3ac53d58c0e1e529e9c7150f552d9e5b386db16d907860f381e09397272c76182691ba94f4631c9130a50b1ddc94253b78c6618929ccc3b707154d8e192832316e14d8608185dca6af4e6460583a715550ea65af8a8507522d023fcc1f70ff14d4e56c823919294d3e57383a3182d4bfe178831c9397098c13d8dc4873f0e7c97f402587ea0a54012818b0c66272c3d983dc804b19bc38a82950e1e15249b084ef088a1a7c01286f125894bfe97f8b39168a0e7454643a58f0a4b121cfc3a5073d009638a934f004a1d7438a86391f194d3e3ae8633252d009614a866f0e2a1c3c2a4875d09de009414a83f50e2a4ce420583dd030a033c18982d7081b06cc3d5440b881610329a0c7b718694ce61fa808b062a0b5a18dc2eb063529e63718a78a65714343d55327831618aa94ec2af1cfd4a1e10c821714f5316e2b4856718b549de19193eca4bf085c53751fd965e08645b651a79ffa240285fc569268142c62b4856b186d3f4e20d82f707b13ce631b85a09d934a747a74ebb83f63f4a73dc5e91861197632e83428cef1dfc3ac86771e7131e64588590961317a42f58b08983f10643be9352982b17d48c74c07893a13225f7c7b719192f866478bdf8f7a328259fd04d0ab12bf636b8ab291d70b7c75d48bf8daa1b8c56945bd86460e6c73d409183d20242281c8e5116649449f9859081234b1404885030b79214e92085928bf74edc42a45bd81220fa47dd818b26c5024604885bd27ae300c3df8c8c8b7b4f5c04887c109c31ef460641318ad616f2048c4e110a63f44098809126ae3f3c45f8b21180e17ec62248bf9f9e22fc3df8b231f9e4f4445f917d04321efc623932b26ed22fe3338afd17c22d045f48b7917f2086422c8323216218a447585e311723b22270c13127ae1d6c1f484e10c6e4fe23ecc60513cd197692b91fc89c33f44098809126ae13845908c07188a4ff42fdcc1f16b62e7463c84590432228442d885d11d222e44ad93271d9113862fd8fd101224d5c33384e10f7e42fc59145fb8eb604c49fd44e195fa2d045f88be916f2086427045bd8b7a1842098c091182a4d5c33393771fa245f4191865d0f7e2c8c10c86290bf63f448be80910cba1efc591821926ae4ddc60a866727a64f5485f84e10262311a32ec09126ae4ddc7e8917d064630543338afd043218a42ff8fd122fa024457e821926ae)) (q (ReplayFast.packedGroup 6 0x62c9855547a10a51e2aa2c2952381550e33295419ffa1a1aa9fc2f908693b1e44a81f305c23b1aa9ec1f32a770b8411f5539918a54de2f687b90bdd54d64468882aa67145424050ab899e134485595318a36454aa97c4a1095635da09cc0d728f213f409c552d8eba1d6c3b08b6302222972a95ccc7094a32eaa94c1c7282d549e6b484a51ab9524606d9028a8e31d6c3b08b550eb61d7c61b81111495331652b8111189131a662686ab0e8a1d24a4880ce96fb1d743ad875f16f931363a2874903a6073c2ed4b7d989e315c3698c5292bf1f045be48bf8eba1d7c45f86d90dbe312a45fc75d0ebe313436a8c508d571d143a4806300ce17722c4c75d0eb616243558ac715861b7c56246ab8eba1d6c3558c6b0dc231ca355c75d0dca1b8c63445898bc633142c4895f0bd61aac662875d0eb61d8445f811116c122fe3ae8a230dbe289a355c7450e9222fc2ee80630da21d743ad86ab15c122fe3ae8ad1093a22fa4afc5890eba1d6c4af8ae0a10f1f04559495f8eb6178c6628761151a0444514895f0da21aae3a387450e921274a9485d68b13178c2c486e30dc21aac368875d0e8e1d143ad874914362b8424e945d0bba175c3678077029a153c507c2fb019d1aae36886e30dc21d743a387450eb61d2450d8ae1093a17742eb86cf029a150484345898bc633142c486d10eba1d1c3a2875b0ec21d24a388b63141e044452e95270bba175c09b814f0d5654a6367854f05f60782855c0e501be1342355c75b0eba1d845b18ba306460e6464f94b704721db469983710d5642aaa38ccc50bd61b94a385527893a3de2a38c75d19193de63ae875b15c133163ae875b0ebe33147bc8c4f0dca31327bcc75b0ebe1b8c70cc6e118ad33163ae875b0ebe2aec55f86df157922460bc8cc5085a38646b78d59038e03644484e2792621d743d1875b03a607bc7bc8413289a0bec39582f7086a05c457086f31a92356c6b88cc71a7609847134f7983a624c47bc49d1807e51c24bfc75f0ec229245a88111185d24c63af876113a224c4088897e9afb16cc2d78d7c9e270c9414183cc88a7114c27848399dbe39cc1b58f1284ff20e413f52fd83a6073497e536787ae0b2c9b746b386461db411c839926ce1acca92c8ef10a9548e3af83f52235548610b8399064649e22f0c62d22661782228c4510c3a13daa8fc40f08695476911829eaa370a447c95519865e0d52a8bc719044a276aa8ac7190d41544e31a84790b3d510ea21802ca89b153ca2655118ef6195c3da542983b250a2767c23906520dba75ac75d036e148c38c922493373ad44cd8dc09d6b3b3c130825b1d693b3e752826d1d9d36c602c805b00be36c2a87c5712a1b1e0c0a785dcaa171d7c31787aaaa131e943d482d6a87b010ca1e5507809a46a2a82c159231d540e029859ea49315ac9245501876e053c0bc531fa63e0f7aa7fc715052a0f741ec8755020e0f3c38754fd8e2e1a9a4c5c571131553ee1b194f6a9f30bdca2954f785d2090a818c243206245329fcc74f27f153d617c824c929700dc21d84ff129653ce069806aa9e31cb4a77c54f0f6923d63b6823911e953b6a7794f129da3c2412b8edea9e353c4137825d1d8553c675482631d3953bea77827904e6099c74d54efa9da09641358ecea9db3ad4752825f1d6d53aea2587b4a9cb18d42d34ae195c2539456f8ae70da62b8aa74cadf151a086453d4c9d842608545b14ae1993a2b8456e86d915b52b8636a86df15c1327636e86e30dca3272a73c04726bd5396a728ca10db6327aa72c6d70dc23292a69c03529a5538e13d8072a9c300c404240f981f204faa6fcf81229d537607c8180a9b7488c14e54d98a8e4ad2a6bc609032553569118faca0c3418418654d384da01aaa68c43d0a6e122aa67c10502a5533629e936a87970ca41e554cb83b20642119c055005a11ac11954c980fa01ec70849259bf637b46f78df3124a37d27fbc07d05be0aa47fb54c791161fc2a62c047046208aca61c7190d3d0d061a082591501530610082f3049952fe07482ed063952f62a2844b093d52ee8ae848b0543003c00a82a0a97311149d654b785f6094aa5ac3e308161bf43f98434a967044492a43bb87762c1c53686e5160952c6298855a8467015411954af8bee1e521ddc6d1077552b6124822aa7e31dd49f854aba81200b408c8356a0930ebc3be832b07d6526c2089048a95304b4a53c6030b4552962a384eea9471d5c3a885daa943191c0c0881711ad52661f59498a93f15f42ee549d8d9a133aa4dc3ad1fb552661d6910aa92f0154a0e54958a1e46b2a49c64f280918467e28610a36f0b848db5491a28614fc2eb548f839a03bc812548d8356064aa45c059203552267f2825087cb08ac1f28faca90f0d9c1328ff8a90b07242d79416a90714ec87454818a6651fe2d990e8a8fb202c7ff8116905b03ac03081df105951ee17980cea8f314dc21e8488a20313fc880547782020f3a400c033100151d60e0813ea8e710a43d550cf8392433aa38c4390b1a116aa37c0e50a7a143c04c801f09dd3cf63178f3ca8db18147b4546ba68e411aa33d255268f49048de516d87f248f28b2c2170cb93ebe3e080189cd3085c79b4a0588e61c6493643db83161d5c1ed49d78bc628144eb4de58ea21d3c0c5917f07d2459250ac3fb2089281631b8a149403) (q (ReplayFast.packedGroup 6 0x41342ad531da456489c16c52938a1e4bca927c75b0ec20f041cf8d689d4b004c2444dbb84ba3adc76f825b1bc10976752826904ba36ea752ce9d04ea37126e6cdcd1d4a09f46db4dcd84e209cc6e64997872a265c73a52019f26075c1ec49cba402272ca01521b83b218640ca51b3a79a08b26e8c1070321266e4cd921b1ba246cc4cd921b1ba236e290dc99b04de09d412e8dc2a367098c6db512f8a22185ca6c50d98cd2493a84dc4a10d3d16f63b485bc9f770f8c7dd50838ace179c2c8506188e6262a7f1c4d727ce183a3b9c6070ee61e527abc71b1ead210ea18828327e6210a731c6691c4f15ac9924dd184d209ec13a8e9a9b2f504484d94309b0f1d4490d4d619be21a146fe4d0d87c60f7248bc9172106285a685c5790c59340e30091b299ff00ac014833c99ef1c5c34f4cd18ad6135c9fb88ff0df1313608d81490bf205e2618c63508f2398c8c44c2f805215fc8aa94cb0c493066948846d0aea4b9a5acc3e716b20a449cb4b59805a063c9c64b4d80520a5419d90df1f2615240c784ee96671c6423f912e95db0a541f38dd115d30b640718098950319cc10f918893db0f5c3ac49d78f721edc5cf49318f722de2355cd4f094a3542330c655289516261d387b715610d062a48624851703d40e4813e821f04343a287490bc61624355810f072a0a2c330893103da0d044eb85d7289a1e8c870843493af1d142e8849929d525fe3ad875f0ec225fc9ce8b4e92ff1d7c9cd875f0ec22ccc1d08a80868304342f18661126207b462683950e8a1e8c3a481790bba176c2a580cf094e12cc6bb858d06820c4ca25843486830e543ae875f0ec208b469383411a761e8c4ae953e926331341ca875b0ec20e7c0f7814f01ce05e2330c3950e8a1d2c3ad87610e9207a41cf814f230a3f8c98e85dd05f2152c0f0410f8d5616242f1810d0e8a1d24574810f02f235a45ac84c5096616346b185dd0cc11aae2f1875b0e921aac49889d713d9043e57485e30e8a1d24087897f189a177424c8b4c92ff1d6c3af9553021e10cc3ad9557021e10ccaa6410f8eb61d7c3b0810f1b2e2bb45a4410f95d2178c3a28749021e0a2c407c4990bb90a2e145880f03d225fc2f59470901f0a2c3ad93352aaa3192145c75b0ebe554a087c745021e0a2c0e981d10f69043e6cb8cd102e22ba425584b7021e202c4098f891ffe225c3f0880f01ea306465d90cb0336342a60cc03300da02a406c8d5121d2353a407ccad19f200cc8f2410f99a212dc6cb817115d21d7c617810f195a33e46858ab704c2078417d8cf68517365c6688171051600cc6b3806d0fb6202460c84a5101d30660198d6700da1f6c404888d19a22ba43ae875b183230bc6b08d00985f1d6c3b080f5290a54a40a0835f078207a40f6842d1c4e35ba60ccae91af2340ca3c80f51d3e51d46c08d871a1a22463108f72901f2ba43ad875f2aa6043e3ad87610b1a043c67f81412a520d7c6188d6a8cc31d7c617428b8f421d7c3cf8cb5198203744488ca9051632ec296858d0a023062145ccc10eba1e8c3cf87610cc2203c4bf8cb103c208b402a823105160b5a448ccc115d232b42f1810d01c2456c16e9061094a32f42998961195e06a47cc8e2712fe196c448506199821d7c65d858d185f19846174d978eb61d742f18ae90e921d142ee849d0de633426b3c0db01b23552668c17115d216243ad8761198e34246ad803301ea03646684b4d81da2d32668c06d0fb62024a9481411ae20d7c618c42d07812d363a2874b0eb61d844f9843320ee4a4a120c1f304b60902574ccd103da05740ad8cb70066073c03185e30eba1d845748d6301b601b43f088c5169a115c2c685ed0cb6359c26585d10a9630c40678d1720c208b25a6c15d02b632dc0198ae91ac6036c03687db111a16246cb4ae98b1205746b48ae90b1a549a574ccd103da07a40ae815b196e00cc2f1875d0ebe1d846858c6920c208b468b933f15022ba45a6506185ba10943d182a7062610d46a582f901b234b4036826120c1342e4bf87b928e133460ae815b196e16246b4875d0ec2342c0a790d9096e35742c68c312abe345c06980d9045a33441638d4aa1b31d7c3ad8d0b029e05740ad8cb7006616246b180db00da1f6c4468d970b1a43646174d979b2e358a685c15d02b632dc01985891ad2073c3ae87611a16054c89c8d1718621634aa84d0b82ba056c65b8d0b2aba55846b180db2abd55860ae815b196e55740f385e318d2557c06c82f11a95557e0ae815b196e00cc3ad875f00da1f8446290d90bd955760ae815b196e00cc2c4858d1ad25546a938d6301b601b43ed888d1b2f35a43ae875b1b2d549e25b8d5c9a1705740ad8cb7006616246b481cf0eba1d6c0f780d101c203bc6688d6300da1f6c3ee87e1111a3ffc4628d0b0b1a365ea938d5f1ac314ccaa84d0b82ba365c2f68d0b0cb607546b386210ba23584a3c8d5eaab7313c10b8abeaab314548a94b5982f2357425f8d6895db3d645a84a85950a2d6410a8aeca62b4c5458f821315a1555e2f595558f822fda407c80f158155363ad933518c91cfe39f8342a67f4cfc3ae875f2a9a29ba99fc75d0ebe4cfa42bc85710c5554e61b87b9185d5546247954f8d521bca618c75d0ebe1d8455b8c31042e2d22aa6c21716192ba610a8ae8aa971d743af876118822ae410b8b4aaa93) (ReplayFast.packedGroup 6 0x38242598dff230a37dc21794be85ab039c0b98e0502b637b40b88df905f2074403086d105aa1e340678dff0a5e16cc0078e03228612e4aad8e0725aa224c0e48f8928ea0d7c47082531ac24e947b88c6a85ab018407381d105f20b521ffc2df037e074c0e881cd039e381c6fd8def1bda109c1e3836523c20ffc43c902313fd44ee2a680e700c24a2417b8dfb019e423c17481bf03a607346f68e0706d647844ff881110fa3fec89d8df102e237e4ab395751bed559e15c8fc183ca3f0289dc1f3047a44ec12b8df912ca37da4ffc9ff2acd56761e38182ab3737b4accc3831bf55586ab081f5041a1b346ff86c11c121aa406880c1006a09d403591490fb61f743f18e01107603b441488511bee0b7c15491d1043a0c3c37a8d610e661114701850909e1565e29995958d9a37faac9c5bb2aed56463668df2ab1f400403550098b5216ec804553f839237b40ad953f1b21563644688092b1a0d7c1c181431bd956367a68f471bfe562e354848eab131744703558781a2380c07584ab1b22538c70450078026005409f9007047d004644988951f123fec09f8011047d54ce03080e9019d49fe2d695329493381c0a78a0f111a47e40f3815f1c0a196c2d68a491de643a424488c5087e49fc2f6558584fa122cabed08500e555ee03e82e72069283e0a5806306be14bc0ad8d912afa55ec5078df2ab071b1ca785581a002090aabfc53b2aed55f60a78471815202d48fc80ed0a6614c429a8df71bfe38047038471297955ee05480b70a5e033c17b82f11bea37dc0fb826123af248c11e4447888e475aabcc0651992534c0358df1005e07e401b802d088e37f2abbc7b31c0d54fe6fb80dd04da00d403587db111a153c2a48e071c0251e42dd85ad1bda54ce0af8e04a54f10bc18e500982a637b2102c1f91be24a9c10084b31c12081425386a31ac24024a9f9076a01337d46f88df705a20aa480452a7840a08046fa820d01d237dc16882a90966129c70486a31ac240261378a76905b09ac8048df3105a4a9c16e80b705be0b8c6fa8dfb040251e42478e010d521c2ca998254905b224c44b8f890fca05040a18005014a071c0e4806b1bf6381c6c882f9230a20b470489e31c054a9e8048df3254e364406c94d30fb620240a08143002602d424452a7a54e46140078e08a54f380caad80b50a76050c703881105f64a9c43e8dfb2aeb109c202555ba1d2556a804c2e106ce07cc89d9009106620dc7c488971d4a0502242d1851be605cc25f8e051bfa1214170825f06ce13147019481112622547c48ffb0282004411e5571912e43a28c2c2ff01ce018424182fb0d8248ac1278253243e05cc6fa83351be20b44702817102b60aa46fc8ded04d616cc53885d921c24612ab7c6f523a237d2ab6d2a50b66559aab4c0db00d5278e0079566890b05c46fc400f81ce0184299805f2ae2003c21e8e012ad21524ab686ad090a37cc17d80cf037e074c0e88e071bf6196c4f18df702e255bc6fc88130f1a231c2f8556d8a6655b4247557386be0502ab8c5332ad21224ab6c5b3254955a607380610a66224c44a90331f123fec455956d2ade37dcab4956aaadf039c030817105e251344f98df9019e423c7038dfb039a37b48f08365219d55b644988c50a9e381c2d6865b02e237e43c685f0aad70374399855caad3196c70381d3019e0b7417b82fb1bea37cc0fb86ad04c608faab3c1731c095596038826904ea37ccab1c8e11be1284e03e8a12a99b1424a6652a78a6620b470152a582b637b2374c6211f290c4637487bb0621445e8708dfa976b000c006911688e31aa40e9854b00ce1b3435f8df31c120b84131872b2286033c70180e71b222ed42388e00976b01fc298806e88e31afc70480e71b221b346f982630d52074c66487b31bf62ed46f6847106d637f4a7b900122792ed624e82630d524a941af94f720221f6ca714925814a071c6f6815b0e4701cc6c8447188861b346f986bf1c12019ca268df704c637b423893ad254e1bd438587b3124911c63668df300ce1afc704944d1bee0b8427c85091c06037439987b31bf6071c033944d1bee1afc70486cd1be6098c22281d30a8e33246fd8bb51bde188495384f708e21c8c83980cf2ac3039c6c84bb59bf6019ca268df70d7e38243668df304c611140e98cc902f655842e88471254a4eb43858df5267a0f1c5da5561a0e6129c6c844718d8a019c222847108da12749529413020a18742c152a582a64a9408186c8a0e741cc6f6555fa45637d2aaec26d1be1556e25c8dfcaaaf1ecc6fd555582c237e235ed18720891ae635e86b8aa7f54fc21086cd296d554e2e485cf1fc948061f39200aaa32fb451f8111168955362ea8758aa970fdc3d55195a14a465272bd54b1cae13fc701554b8a0213ec700553faa2252c2a99c419216d549e65d93e7197d52c62a694b0a9971d743b081f9046152c6a1a86cd0056127aa3ac5b302854fde0da93f6a8e316cc087540380aa1202918c0d324614fde0258134a7cf013c3ae875f27cd4fce0298134a7cf1114a994d258f6634929cec4fb29614cfe3ad875f0ec24e7499f85e50bd22d3a99fd39d0eb61d8499f954aa73b1d743ad939d2a96179c647821715b14e763ae875b0ebe17942f4955aa737179c5614d078b6616b46834d7d9a0235ec6768d7d021d4cfe2f38b5ea66b))))) (q (q (q (ReplayFast.packedGroup 6 0x17444c240eba67a04046f781c3016237cc02e807b020a040c0568021027a33243f080b90a5e033ca1c8e0701d614cc2988dff1c02174436494bc81d7040c08287e1020237bc0e1807b015a02c46f9805d267a02e4010813d0a5e033ca1c8e0710660fe40138cc91c06405c0758df71b220984ac38dff0a6e3804ab086a9141637d4385902caac31cb4aadc70728c71eb43ac54398a6a14ec7018dff01e2561c6fb533d804204f40688fd9019e150c70152c18dea37d4816c2a5257e0a7a058c147205902b6058871f015a0b748fbc027049d433e014802711a21b34383833723ee2612816c0270499051699e8144816302b416e80f3004e02c42a6854f0a9237fc7038e01205a09541af92c11bda16ec867933d9f1651e2960c027015a0b748168255199204040828387070637eca31955aa05b1ca405849179c7e37b2058c0ad016e029c16e802900360084013813d1992033c05882a51bea0b7c1738df71bf654cc6c8824f0d521b0436386cd2ac238246ff8df120323fbc6fc835f28260e0c242827d021237b4004902d1bdd02c616e8021015a00a400d802719924e04058824f0d8e50e2058c0290042006c9c083c3015a0b740798027020a16040848ded09ee37bc70080b10d521b346ff92c1122e55da960d2bf1e6a0f82058c25508324b0499e40ad804237cc17482e11bf637dc4f98df30a9238042a68dff087a153c70382e51bea0b846fb82e91bf602c405682dd01e6009c392829f054a0ae41e183d51be237bc0f98a1710321f2401a8a9cab2b1ebc3848758a43315243839218ab0b196c29a88af2ad65612878cd910cb656546fb90f12b0b3824252851d1bf943c67ec958521e201cc6f88269244e37caac2c5351fb21f6c3f288d5115e56142ac55959b22196c29a8fd92b2a37f42528e0929c64194ab55595ab2a364228ec65b1fb240a43f288af0aa2112c2a2851d0b52565632d85351fb240a43ed87e511aa22bc48e958589f2177c3048644aaeb1bcc5708e08aadb0bc4067831d2abf153c945555b85ce37d2a58c1c700b63f64aad95670fb61f7c44688090286409c2d48013296237fc29989072af61aa4aaf55679fb201b2aadc1c70012001401a90271be2204c91388970d52241caca54bf9fb251d61328072a54f01746fa807d1bf61f6c808889923c237e413283631ff147866fd81c702ba37b272bc2611e1915467ec85511c02395c2988558a2770bc4820508d906e404444b87db091600240384405827a10148468df2880b14cc7ec805f027a153c17887b31bf6033c102c2e900c637b40e3836b25be1094202887910f6408c10280b8a0eb0bc4a99484d80fa0aa4426414ba05237f209ec13d1c06052c29a913a9f5712946fe414b827a380c7ec814b1be606fc0e781cd03a23eac6f64fd981b62a727d5cdfb1bde4784174836b1fb104f654e92a7027a073c6f6413d829637cc1b581bf1f5604f40a18def03b2381c2d785bb1c0a12a46ff4fab829637cc1b582e9037e0324408887d1ff63eac1308df720ea44227d5c14b1be60dac0df80c913123eac7fc80d91be237d46fb82b913d54fc691182a4a54f07446fd52a581b22a727b0c0d929a52a760078d908407036c29a948a82973d840a581d11bf607346f78f61040608046fa83e1078e079454f87c115393d860078f60a06307643da4f61819236447b0921f20613d867b091858d8238227b0cd91017a032413e827b1bf23d846fb414ba86a052c6ff50f79f16050a0a5c0c9049a052c6f690f70b7644ee0e98e06a1ef0324126814b1bda0d7c12786a9037e050c4098f89112e1f84246914d091e00246fe853300e2380c25c8d90a1cf45346fe50319be209d41368e09206237da83fc5bb091d40c606580bd01921b0487a831d0e5a48ac1f690e69fb301ec3e74d61a98201f46fa4a93894237f24ffc35f0499278e06d948a930b153424f482d81da37da3c6c1db02a512161ba95851bf10ffe0e3957a872303b484742d58a6600d4ab487e5115e036c2a78e070e5e41fa13cc5310876136a139c2fb0a9a1cb2102c00b204d003e0b884851c1208146ff827302e638141c882d51bf637e43c6800f02b637b42d9836515364fc4549400f890a38240b98e051bf208146ff800f1c0612e46fe839105aa37ec030835f04f237c495281c70b6651d441688131bee225c17694832286381a13cc35f040a37fc2428e0904e605cc702839105aa37ec02381f902b650846f68681038e51d440888dd07fe1aa4a034273840a37fc1c884851c1205c46fc827304f237c46fb804703f2489c7f7831713c650841648e03097249b2102c3910a9a0814a1a480d8e664e721ffc78d0dcd0e466f983911bee05cc70289851bfe153489d8df503ee0b842428e0904c6039c030815b02e237b46fc836707fe08f4067883305fa21a46fd8427101926162428e0904c605cc70282e1001e1ab470184b91bfa056c0b88ded1bf216cc1b39030872305cc6f9898513fe10cc217839093ff0bc48314985890a0bc4073831d1c0a3824219879d085e37e46fd836304ce1e3454d448581ce12cc6ff89ff1bf612146fb896505e243d46fc8173063a381421289851be60ba41b1815b1bda071ca3a90f7102126161f686c1130a4c747ec87190de51216ab6848493ff55b407389ff1bee121624292a493ff0bf495342d585aa) (ReplayFast.packedGroup 6 0x101c6fa83c30e1642da037c60d1b22052c354814106be02c46f680ad00421fe46f9836b06ce37ec6fc806f014a07240e08e071bde152c21691c913e637d46fb81f704c2248c11f406f8ff237cc3068d91029611240588ded02820dac6fd80ad02961aa4085860d1b2220741af813d06ce37e441a8df7085624247018fd9142637d48e48def00f601ba41ac60d1b22042c0a586a9015a4a941308bb500dd207617782f51bee37d4952826114251fe6366814a8c1b05041af80b11bda009c30687f91bf518360a58021027a126c306410b903a042c6fd481d82820d7c0588ded004e1fe61b58df30ceb0bec126410b821636442978021027a183603b82fd019d042e085852f029605041af8027027a183405f86bf1c1209ec1348df720ee37ca306c24d1be6112613486bf1c11042e08580a900e5042e2978141016237b42248e030a6214d47008e07021637cc238c36b2aad112629780f3016a02c46f687db101204fc2d48141095212ac7028e090b5e381c2248df704f611c43ed90110a5e052cac8814b0d5205040588ded004204f41b58a0b1bf6479c6fa4449816237b4010813d1039052e0588ded01e600a4306849f0b5219d470184ad1b22112405a80a9027e400c0a544498052183433a8e03095a36442508dfd006e02c42558e09093e16a46f680f3004204f43fc8e07039204fc2248f8901a203643f080cf1bee01c417682691be51fe633a8e030c1a05040588ded004204f43fc8df7103b43b40788dfb20ee0dac6f947f98cea380c2568d91016237b401092a50892071c6fd91f921c119d60588ded0cea381c3fc8811838e555a3fcc0290c1a127c058800f1b223f642d48ded015a03cc09f844923d23e2470087e1021640a40398df31bfa09a422846759fb202c46f681c90a6a2a74224c0290c1a127c2d480b11bda02b4079813f08924082306c0b11bda02b4079852f0a96151429f8e071c02380c0e4807f1fb2408429f8e031fb202c46f6805b0a5e152c70381c9015a1514700807f11321f6c2d78e05094612c46fe90291b2105060a0854b1c0e02c46f6852f039214fc7018fd901e602b42a28e0100fe1f3a0a0c1411f121f840078d910cea37cc3068df706d34a9481494e306d111462528e08829712840a5410b8162009c66485351c0e234486783370dd21144085460d804e0bb43064675801e36440a08f890fc220447fd80ad0ff219d46fb4007800e01aa3fcc2611cae001e003823c828302c46f6802919921fe40e08def020e042488f80b11bda03cc2d481408ff302c46f680f3204d19d61788021027a03b406744499f12000c224460d8d9a093a26ec02713fd0a161af825081d7207443e8841103220c40fb836b050a08f418290a8816302b407980291992040408181051bde01ec05880eb05e20bf417b82fb1bee37ec6fa8df3254a0f1c02e860d09ba37fca1c8e072432380450b85392019137605882f11bee0bec6f9867505fa37ec17b8df509ba1c267fc86c986c61ae60ae8df88ceb098412f95551b21137605882fb1be601740808def05fa37ec17b8df5078e07dc1788df7254a03ac066807b015a03cc014882f106240bc40b90350512060c29b86f509b9183605882fb1be60bdc6fa81f705e237dc95282fd1bf603340808def020a040c0568cc90d521b2435c8dff1c12098c3068835047d137630484f71c010da67d58e0881d702c405f81011bde00840e281c3222e381a058c709004204f41b480cf01a203ac6fd80b11be601740808def00f6041408180ad01e600a40138cc90f5e1ecc3ac8e07038a1fe470085390c1602e43fe881b11b6227c50b864d078616a426e82a51bea284c354872c89bb1bd433a84dd130a10f46ff470980420da40758dfb016237cc1b68e090e1237fc2598d9104c227cc6fb470980520404081810506d2008409e80cf199202c46f9836d1c121ae4aa680d101d637ec02e8def00f602b43d787590f66381c0e287fd113e1c2470087f98e0e561a384c43d0c1626dc26e436986d2380c0588df3267a14bc02e81011bde01ec056854f0a92381c70081c50c1602e446d907a86d3030407590a31bf50696134807281d702c46f9805d020237bc03d8103015a03cc01383f903864cf4075881b034a14bc2a6854f0a921ff46ff8e071c02227c3058a17087a0f1c96084dc834b03ac40d933d020237bc1fc80b11be6041408180271992069435486c90d7237fc704836d0c1a0da46fa460d838602b4079802903ee0f1c5098a0b030614dc41786091c0240bc27b86f505110db609e826304d237dca998d9086d31c7c81641a581d6206c99e81011bde070c1fc80b11be6041408180f30052009caa6959f034a3804ab0902d1efe37d4304959c834b00a4acf933d020237bc0e180b11be6017408181052a9a03ac43d881b07f203cc0138cc90e1240b46fa87ad078e3bf471d875903060db41b486630c1a239c41081a48e13017466486f50f5a1d6438487f8ab3f4cf40808def00f602b40e180b11be601740148103020a55343fe889f01d6206c1fc80f3004e3324703959f1c02182c50b83c71bea40b438486f50eb2137421e8dff0baa2612acfcdef2ac2561e27b84f10c62189aab0c05d0dea1c2c3fcc7f91be9553666495611c0e14ec29c8dff1c0248664c292192a99558666494391bfe558429b8e00a873)) (q (ReplayFast.packedGroup 6 0xba40b247239246282a37bc8970fca55a2326cfe5049d0b5616a8e02834b003c6c8813d00de0bc470180cf1fb215342a48dff1c0241b444b87e50c9a1aec8a480351be2489c0d28df28d77003c6c8826904ea37cc9138df08c9b04f40378e03001e36442a48e010a9a37fc83688970fca153c7038fd9034a37cc365806d001e36440108cc9000a00dc01a8dfd1be23fbc0fc844706be0e0448b41a5801e06946c8460dab1237b22dcc2a9061d16d62a4907489bb06446f744918a6642f2003cdff1be60b8402f8fd90a5e008409e85490a9e3804703807f087a1244a5d87fb113240d43568ffb0fb640cc7048489201216b41af8e05000e131c6c84491839237b4007927f1b2255f4a3c43c585fe1524700854f1c0e10f403f81f100be3f642978021027a08dc0fc82011be237d416f82a92a7e21343fd903511d61ccc420903323a2122424586f7201216e42da85bb210237b41e2959888e307240e5959a86d31534076813d2535050e09e854b08e2152c6648df70922127c2d485d12aa637b41b487db10120944127835f05f2050c0e38dfa892300aca034485827a11c6076907688a337c406080bf1bee1cb44aa956e889309b4416436d84c24a9485742a1aad61142121c7e504c20b8495294bd2b0a381c2e8818faaae05966f681c720e5052e33786a4828337d49068dee81d716ec0b28dec814f38240a080a71bee150c09e800f01de36440a5826101d637ca0a5c0ef254a150c0a5827d1bea1f6c41d82431be60bec0c7427d801e1c8a121c13d2022282c7fc86a902ba37b41b58dfb05fa10b439686f50a51052e0078d9101de150c09e82f729f2423c0338ded1bfe05d470285b300e64214a3c8e0112aa1c2c35494cd21cd05060538df7254a38242a1813d1bf2131425584c1096e36446ff8e051bfa09dc039814b0fb620ec446901101de063c6f982431bea53e484781411bda02d4a3f424381de150ca43908f1bd9063e09e80650d8251ec90f872d1bea37c437a91d082974a9417e82f705f637ec6fa8df306c6097c7fc90110fb61314391414180c2018c6c88e211bd903ae17d929a814f029c4b28df8814f38242608395014e02b60308ea0814f04f40374011a54a37dc7ec8e03027a02b44848dff0152029c6f680110b6616ec7028e0702ea405c6fc806504fa37cc3568367211a090a008cded254a37dc7ec8e03027a02b44848dff0152029405380eb1c0e405c2a080651be60db435690070022122a075cded254a37dc7ec8e03027a02b44848dff015202940a080eb20fe01943568df28283224c44b8f890fca050c74f835f000a5592075c13d01a23f6470192a5227637da058c2ed049a50d46ff824f08721aa4032813d0d823824058806f1c0502c67ec8533090901be078913a80433324014806f1bfe03ac6f7810702120084297853b0a6e381c70086212ab613da056d2a5016100860a08e07015a4a9401080b185e237da056c0b11bda05047038811015a37ec0a09576815b02c46f682a11be602b4079836b0296063c3e7414b829601f417b8df4829702c40a58dec85430bec150806f1bfe02c46f680f3004e47dc354848f11263e24ab9824c85432a740588ded0b520504703802101d637bc05680f3004e0a843fb81c71bf6101c70081411c0e03ac6f78109020e009c66487b10eb2093c0378dff087a05047038021004e1aa435d8e09090a0932203c54711210a860a08e0701d637bc09e807f1c02151c31086588043008409e80d11fb2033c2a08e02828305046fb80b11bda07240378dff0b7602b407982f1267a40840c7c0eb1bde00a4013807d00fe37d40c78e0082834a940758def0052009c0a0807d00fe37d470082f7031f152438582a5031e13da0a0c0b11bda02b40e4806f1bfe16ec079902082174574150849081d703ac0858df3016237b40e0807b00de37fc05680f3004204f4178933d0282033c0788e030a6642c43e784711c0d05060588ded038201ec0378dff00b602b429785490a9e1ff47008e07112e0502075c0b11bda070403d806f1bfe016c0568df7254a101c3fe889701d615242a78e011c0e050621e85bb091103ae6fb92a5016237b40e080ad00f6016c20387fd11be1fd4817810b1be605041b38df906d637ec1af80eb0f66381c2248df5021637cc0fb806f1bfe02c46f685bb038202b4014813d0c9a18243058e0109ee1bd414483c3085a108a224c06f1bfe02c46f68df70282042c6f9836b1bf61ecc70385bb254a0704056807b00b6101c3fe88df00521934304860b1c021c2c27b4407816237b40858df302820dac6fd806f2afe37fa0a0cdf701d64a94203806f1bfe008409e814081d74a940858df3016237b40e0806f1bfe02b40798029019a0bf417b8dfb1bea0dac1e380eb080e060c29b86091c021c9c27b4285a0da3802085c02702160a149528eeb1bed0a160858449004e0a14203444980de37fc010813d0a66380c17d9452821701bc6ff802702160be4224824d06be55fc20344498d5201bc6ff80b11bda03cc0108027027a03447ec92a5019e380c6fb85410a7a412c7038e0106be38fa203c0b11bda01ec0e0814b81e602b43e7410b9bf601bc6ff8021027a0bec08581418a5e14cc8fc80ce821702c403782fb267a1aa46f681c100f637fc02d80ad0ff61ff443e889709ba122c21e8e011c76) (q (ReplayFast.packedGroup 6 0x3c6c88021027a33240a98a0f001237fc0088df7004637cc1c18379070e0e046fd8df905c6109c13b95790fb61f8c43b8851061a018c6f881f9088e37f44d686a9243d018e153842705c60d7c00380bf055237d4100829d07861002011c0111bee00246ff8021027a054c507835f000e03440078d9100b208dc13082e103ce0574039836d0fb64044524823d001a1ecc3be90351bf64b740e184dc802303b4003400982be001c8fc8007105a003c6c88e05004204f40a98a0f06be001c06881ed02ba37e413b80730fc21f9443488af0012196c7038f8f23461ecc6fd8427075617a42f58be6801355ac1508e091bfa1afca5e8550800f001c6ff854d000e37fc07580091bda071c6fd806700c5002600480071bfe019c00880231be6003c6c88261004204f40a9835f028a1f6c8088ff912da37d20a2c00f1b220044011810b9be6098495280728013001c6ff849d021637ec07580071bfe019c0048ded00c707248708e06801316a40318e030012001c6ff80231be60044952800f1b2217142e88e051c0e196c878836d1c0222ac2ac82a123f5042e07580071bfe071c0e5860c81d7042c6fa8009000e37fc0338011004637cc170800f1b224a9402c813d01d640d403f8e010a8a25b2085c0090022008c6f982e1001e3644952805900fa40d4075c00f1b220044011836d1be5029e01b956880c700240038dff00ce00440118df305c2003c6c892a500b204f429f80a7019e0bdc6fa807d00c640d43ef913d1525018e0038dff00ce14fc09e80cf05fa37ec17b8df5001e364400880231be609840758ff920022492004c0631c0e00440118df305c24a940078d9104c200240b28dfb000e37fc03390e080c700440118df305c24a940078d9104c200240b28dfb000e37fc033813d0a6a14e47018e0105fa4092004c0071bfe019c0078d910022008c6f98261254a008409e8a0f02a6174470385350a72380c70080a7204a538c85182f70fb637ec6fa90110e11001e010813d000e02d40a280090b52283c0a94007804637cc0038e03050a0044170800f1b22098495287c480130514031810b0a6e0024700410b800e380c00880231be60b840078d9104c24a9408582858d5a029a004c0071c0604f481280071c0600440118df3001e364413080a705ee1ab46fa8a0b106e404444b87db091a002472b41458022008c6f982e1001e364413092a51bda38846fc81450d521f1429d8e07050a555c130836b29ee20cc8088f890fb64a8c0028e56850b16cc0ba8e04828b001c7018011004637cc170800f1b22098495280a70d5a1f2c70089550e4637d2003c4830022008c6f982e1001e364413092a5027a001c29981451bea0bdc06780631bda0a14495821c850b071c1b48dfa828b008c6f9800f1b2200441308483000e05146fd82fd050a0da48828dec86d30724abb42d58c32064a142c0231be601f4299800f1b2200441708261254a087602c905e828b008c6f981f700fa14cc0078d9100220b8413092a500b2417c0078d910022008c6f982e104c24a948eb80eb838e37b401186c91be5008e17d80231c06019409e90408047019400892a5001e364402c813d0046382413d8733019e14bc075854d1bfe0f142a7854904aa381c700835f08e201fc0a28ded06f20e0c6fc8ea71bf505162dd814528f2001437b40eb9c1203ac24d8dfe81d71aa40078d9100224a942a48e0120da225c3f294e280471b040118dff0022003c6c8813d243e37c4136824f078a4a6a037c2df0b71008e09e854d253500466fb801100ce04f401182f1019d008e6fb854d00230044053821d1bfe01bc09e8e03004638041428df50fe641dc6f9820500c637b40078d9120da225c3f28fd901d61f441748dfb085651d46fc40eb838e03aa142cdff00de003c6c88e030046380483688951ff64bfc16a8df314160a1413286b91bd90b5610e813d20ed008e701802325fd0816175831c8047087409e90771be637fc2998fd900de003c6c8805905e2033c01180631bda0a146fa870b054a103c1028dfa850b14cc0078d911fb2016417287c504ca37e42158dfb23c20dacabd8831048908766ff821d25fe01bc00882d51be6003c6c88433085e37e46fd826529f620dc44b800f1b22029c2a482851c050b5687a87a90f4a004470486c12639087610e90f5019a003c6c882d5059237c41388f631bf10b5697f8cc91f1908760378dff001e364410e8e031fb21524700957d20d9087600880a681d710bc6fd406fa5fe43d40088e09027a0c4c0538e0300de37fc03380eb23da381a075c4a51bfa12bc702800f0a3a3642037c01100de37cc0538e030d52101470380eb043a55d2075ce030a66120c7ec82a7002238240078d910d0206946f8869b057237f42658df5087201f4172842f1bf64a9c73c94bf206637e40758488843b10bc80541a584b607cc01a9569043a20ac3f1406f8d5204f496680652ad900460078d91027a004435486bb034a37cc0328485244e37c41b48dff00de0b521b4c2ed06d10696008813d0d5a37fc062c2f127c900460078d91034a01946f9826912b20694033806500c61b446c38011018a1e041c7842b25bd090612087b1806a563a062c1a500ca003c6c88df304d2018c6f680c5127e37e2062c1a500220314215831c8023003c6c880651be609a403180111bf6) (ReplayFast.packedGroup 6 0x1abea2684348d1706440cb81d90c491a1e0888dd88c1b0ee493545b98ef21ed22cacf7d0f69154644787dd091202a4036453984ea1a14038894708bd14a607b88008a3b4514a3c44dd85064e3a247c3e7052a2d3401292ec890b1bec91d83c888e312543c185710ebe11d425390a5189a4ff47f2802c88a345e411280ea889303ec0c9443f80964c0a218c0fb039a064a216c0e1084f012c04c440581060a0c11c8e1c878b085c3719348875b08940a0c7a50f5205048d2835a87571d84a048758870f17f441e43858e1e0b642a492b684cf36ec1338dcc870336ec6e6826504b237021bec02b06f70bdc14e4379842e090c1a4437587aa197a1b9d1790d450db638a829507ce0b621b4c45922c90d863b786e30bce420c1d087d4862f0fc4a04835a85431164343428588f63b9a13ec3eb2335095633686ed276109363dd8bf88487495c345423d8d421e9c8854237842e49e2111c49d258d08761f8919c84030fac1959499075a526c21a838b00a20c5a0f3c53d0a1e13ca0c7c547240d05963d3843482171d3c3ab838c80af1d7402b406580ca042a0a2c32504323c4c141893b033a0d1a0a1c11125b216520a0c46b08fe16749ab413d8c6204ce3b0945481e311b4a7240eb8e321a9205dc71105364a0487c40b18bce4bd2055c715052a1c3a033c4e921f5018e111813306b5008e04b80bf01ca3e9c14f402181ca025a008c3e90ebe446a007c7550e9a0e2a006c6691085002e29a81cb1131002617e91da800f03eca4640058e961eaa001c003000e003c6c880ed1bee0b841718df31bf60024002826d001637c2004c003000e03b46fb82e31bf60b7c6fa82e11be602dc05980091bda00346ff80230fb6564cac6400d80060b8c6fd82df1bea0b846f980b70166001c06880c1001e36440108cc90d9a3d341be838527ba16a4abc958d0fb5000e004800701a2003c6c88003001a47e429a80631c0e063c6f9400d802237dc0078d9104c237cc0088df70006003c6c8800d2ab9018e0318dff001e364429a8e070d9a050a031c0070a6647e2006c1f9000e02fc0078d91049e00346fb827b2309003600380f12b2e380a005c007017e07e412787810176003c6c8802119920dd41be8df9088e09dc6fe80b11bed000e00380bb001e36440108cc9001a018c6f98003000a0dd41be83851bf209dc1388df71be207e408580b11bf90016003800f1b223fc42248df08007059400680631be6000c0048ded000e03440078d9100b2406c00280350f9e37c41af80ea800700246f6800701a202fc0078d91004204f4664807d00fe01ec0558003001637d47008def00d608041ea87db238e42dc0cc88090e2a186c813947321ad018e006806700c605043ed406380c6008a0a0d011101200246f68007001e3644010842d03d637e4a4390e30281019e031800d001237b40a2836900cd05960048ded0392381c3d9800c80cf018c0338006828b00246f6800701a2003c6c8807d00f602ac6fa8def1d724012033c0d1001e08746c84063800e003c6c88261105900360048ded000e03440078d9100b237ec0e3800d1bee019c6f9836b131209a44f48e0900c637c2033c00d1bee019c6fd800f1b223fbc6f88035000e00246f680f11c06071c0688059298237d4abd87df2acd0036033800f1b220034136826102ca37c40fc8df2801b001c068800f1b2200246f68dfb038e00344c48df2801b019c0078d91001a00d46f880eb83f2001c05f824c801b00246f68dfb038e003c6c88059000e034480d80671bf600246f68007017e01f4001800d1bea03ac6f881fb02ca05143ed901103ce23846f941e786d608f20b2c007017e003c6c88261049a37ca0a2c00701a2003c0358d9081d7019c0048ded1bf6003c6c8826d01d637cc1b5894081d73584033cdfb00ce37cc075800b00060d7c0048ded038e001c068800f1b2210c403640eb801237b40e3800701a202fc0078d9100b2226481a87db2066059407581451bee37f4053913d04da38246f886c3243e37fc354849082cb47e40034145801237b40e3800f1b22001c068835f0176008466480eb1bee40ac6fc837306f6042c6f8803504da522a085c1f9088d03ae0078d91001237b41af94b080cf0d7c0048ded1bf6071c00380d1001e364402c898913d209a41308df11c1237dc031c06311321f3c3ed90fc80c7001c0048ded01a2003c6c8807d001637d481389a71f1237f43f090288013001c07680088047001c068827c801300240318dff0ba2381c2e28e05001e36446fb80231be6098400380d106da22ac0338e030a6a196c2ac82a12ad647ec6fe8e091c02029c35f824280cf03bc00340639bee008c6f982e1001e364413080090b52018c3ed888d2022019c142823f002a1232033c0090b52018c3ed888d28f238046fb80231be60b840078d91000e0984808883b017e02ec010813d1c0614cc87491b7091237f435486b10d5e005421f823d08a2525c0ae81fb03da37e46fa836106c6242c6fd88f9250614a2031c00f1b2237dc08580238012001c05f8cc9029e008c6ff85cd0baa4aba011c009029e37dc00380d1017e003c6c880230fb6534cab14023911a00240a785a90046381c00380bf00c61aa412940638a7622342474023801216a400380bf1992172c2e98fe523f20954299958a8013001c06880bf0176)))) (q (q (ReplayFast.packedGroup 6 0xd5c3d3926c81ff07e4a03890901fe018403b8f7d0f02011c23390a502e20e3439480088d8f179c2f58ac081ff018402389090d8e1e04a6581f9211608c4a1083f1069e0ebc07f4f7d83f2011c03081571efa19d27bfc1f9211608c41f883569efb50840a392809ed707e4a034f6395ce29ec1848ab29e1700e40ce91f49dcb3f6c3d3869e9d9319a47f14ebfa21a4fcc3524ebb876e1ddc9384e818a42454a73bc5490155381e61a8c9b18e6179462b4e0580d6370401980029c070f9c14a909494031524500480d81ba20326e8c07b20a9310e2d780f89873075c1e98dd097db19ec33e893e979b3f7c3c74bc78ebe430a5b7c40f16770f8c1ec4afd80b60174735436786ce39da024c04909012a4617e80e703a201844194a4da89a1ed251ec1371d01111e7c580f881ff1d641ab80ff088d28e603e82df206928de54a8a9b0bd62a42432c96b20fa51e23fbc45926020a823eac56b02fa1f5220fd5130ea64622078c60301e10e8e149867d0415067e1fa8ebb033e0e8c9a58ebb083e0e8c7b183f107ce0fb43fb8bd107521ea44328a37021a3b9251bcc7d208e217450ac8251fc1219671f8c7c8fef1f040cf43a3833e1f0420f83f50f520f9c7858843033e3d8c3fb8c77178e2b245268c390746515c42a886111ea1b245c947f78f52210c4328a3917762f340888e05153e1fdc9e28bca8fef19943fb8bce90cb3afc0be8a3718861b245c18a1510de2ae443288f4946f381471f419f9ec63c2c75d83f507ce0fb43d4819f175e28ec6058c0510862fa40888a37278a300a51bc6651556085c36b883c833f067c20f83ed1d91067e75d8a3707da067c5f687a920c228dc75d83ed181e28dc75d83ed033e2fb43d48f0b182630540868afd1e160fb475d8c130cca0a9c7b58f63260a20f251bc7bd0f520fb40cf884317d5067e7b18ebb07ea0fc41f383ed054e1ef40cf8a3d0f5204447e588bb104e3f8451b8f6a833f1ef47b183f507ce0fb42f1819f245e0e5451e8e3f1761067e7b18ebb07ea0fb41538f6b147e05f4799904507f22cec3c1923d23aa234c413819e96770fb475d82a71ed63d8c1fa8a3f02fa16141f88f33208a0fe43bd923d23aa233442c839f1c0d28de36485ff1c0628dc59d8b6f24823f2a7b1c3f107da45841f89170908725042ff857126ca12944214f559bfe48d447a4f4d83b20652799c873104a067a785c3ed27ea4b12775d1511f9a37fa773c7c117a13b9660a8c489d9f1efc5e74ec98f7a2ffa75fc7bf14a93aee1f683a49d731eec5d74ea78dda276a704c0d71c112cee0868a371676044460a8bac9d4311bc0a54e798052007c09a4e4d888636ea71fc17d28ae3edc0cf4e3ba35e4eca308c4ab21350f2e0be85690c220f2a5b7cb6f29662cea70ed0a51c3938860fa81f31d7d38763c190132329382627e85310add107e1f683e707ea107a703d551208e2d126ffc3fb0795107e3d4864f226a1dec3da841f1bfd38161ca922c846f0c9411b46c58eaa0cdc9d9441f8f0615e43d487a30c9e44d43da8dfb083e18942a491330e0e465c362872c9c070e549174e018af2193c89a877b2266176a6ffc1d70b29210e3ba88431fcd0b9e17482e71d7937f692083469bf715e432791350ef61ed497581d71ba137e63a8874b0eae4fc26fbc7b90f6e318a081c1030f1937d6345862a9be71ef4616493f823604ac016484d81de21323e7c7cf127d0e1e3bf83869be314ec83f4c2f89ca30ba6f7c3e729fd23d61ce88f49bdb0364a714dd98bfe54020c4c02703112a4e1308a9292d714dc4b5427989f609e244fc603113d373629990e8827b1c6c09e4d0385823aea139c6cd04e5018e1f8806296fb18d468148bf917e2df26e0c03129e536ee2fc950e9b2314f4a4a4d878b5a520a6b0c5f5232510b60da842c8863069c2184cc98e2243e2626c07929912f9e0729530976b106ca284b6980c2517a5adc337281d2a761f694468313006c0c44a9385fe3cca524c0d91e150636329818c942f0cd49aa4a139c9a505a507c22d046207eca844a0d81c2454a4ffc0e11dc927a60288fd681f3070407c49a7855653824c9c03504ea55a216ac1d723cd06be0ec80fb035e0b524c4c6211efd25b617b870b22d1256617c8252928f193c317913725e645da1c0c66507021b4c93d82a092831dd4a57493f81221c6c7aa461f8eae1d3c9b6861f0e0524ae5ad87bd16d124963bd87b52636175c20993e0922f1db4767490b8c6e262a484c2fb11c1234626990c909a122de30091b0913f04ac23a85a2912b0924105489186422432447c519275921f6232859e90f712743bf85710bad21a63328492909b150c004484188b2210497a4843aa0a1772420d239116d067e088819e907b1a2492b87f8906b1dfc2ee48338e4a033a416c103067920ae31a859e903b455c88648118db64f6a3fdc29b04151fe619283468fef085c990924c8feb0e341c782f90c991b0e3eb86c28fab135c76486f88403104410046af8d5e1ed23e8c32b1f051f3e3898f548f97103c357936c82971c440a547c587c6547a39fc32912191c2632786fb8af2460237bc03d08b6531c04346d5843223947ee873f0d111b261db922c8703179497a426784ce0e02361c6650ed61d0a011c66f00ce1c5c0a58a0d03f6013416080228d771b04a5b46b988de53f2358c6d51325) (ReplayFast.packedGroup 6 0xac00f822e9897319c64491bd189548e679e8547245f15cc3178df501f618aa916c7a91be9489ea0291331a1501262bd8048a4331d7c3ac4e7b80c21332620ce7b18812ade55b85e91571105e1c5838f082e441290bc63508d311ec2d0859f08d224fa23dc6350aea3d2449f847b0b4d4846169919b05ad4826a8185a0a40f077c06751ff8f72324a8fdc54f05e2033a8fcd1d523ef1b8c36f9006a3eb0ccc2049211261547b63dc8a549efb05447be45fb8bf6411a8f4c465127d479e19b9440a3c30924a1b51db8e561ca40675181882246028ebc20d208547563db8fd8890b0fe424251c7828e00b26fec567022237f42c8440b881644ea8d3c56910a6411a8d2c329233f0a0c8c9519d8c7e3efa8cdc04d046105de3028176a32f103c1f1877d232e4a2a8ccc63f0ad63efa8cbd36723811bfe14186fea32b0c8c35849a58ebe26928c9c4d70ad605f496b8614a30b4a6430a51838ef6193c3da45fb82fa17ea8c0c77d07661aba47bc8e311ee4d727b2c0bf1ec93c5e0c2913483c707ac0f18f7312de062c6864f158caa033a526c72b019d10be2178a4c9c5f3c5c78a84fd09f638ba78acf150a0238ca792cf8104613c5e71a8f2509fe3c5a8bcc0c901961cb28bbd3890f69406e1a5901aa2e3159c8514e6ba6e64db2312c61f0c491f161968e6b077218343e282b903f60bac0f281ed10660a7a8b2c2cb03260cec9b74177877a3da200cc01902ed25be00c896ea22b006488a4f7d80323df28b0c019289d3eae00c8faa8aff00642bf47cb80321f2a07fc01901fd3f5e00c8fd69f0700647c14bed80322fb24f4c01913d1293600c8a4c927f006449f4e1d8032387271dc0191c751b1600c86c490670064419484d8032213216ac01905a91abe00c86ae88e3006423840bb803202ea1d6c01907590dce00c8372862f006418b4451803211420c7c019031d19de00c8676828300640a043ab80320eaa8aec019292d002600c80088cc300643304b5980322d628adc0192825451600c9178a28700648ff513d803253aa119c019046544ee00c9396a26b0064a2d51278032512a88fc01928a5446e00c948ea22f0064a5a510b803252aa87ec0192899078600c81e0823f006408f50f98032507208ec01902391f4600c87d08817006420550f780325022878c01926ad429600c90a4a1db006495650e780324e02871c0192719438600c9280a1af006494447f380321fca867c0192411430e00c91e693e700644f950bd8032456a85bc019228542c600c90e09eb700647ad40cf8032033a016c01900593d2600c8f4891fb23f447850af8cf64f0a854c8b106521f32851c6650ed6469a850c71b25c5426e0be8f54a11b0fe4822508b8cd249727efcfdf24a108063be82009fbf3f7c4764c79821a31e283fc02727c541f639293c6907b0864088883c800b0f9c002507b852a4d3405545a5813e49f402585a4a0ef027c93e804d02950f6e1f483db264d41d61f492daa0e7086479b505f87d2466282ac75900324282312d0790c49413632785da939b00644e6917f052215fa825c469105541061ea81948bab17543c0849ea05f0064097940c840b03b4102502d8872116a7d7c3250d613b8e7e189f6935b159c39f499f8a6626b21adc99f06b5279612b8cb2892719949e54019892627943dc80188927499c1df84929cd70cb45b7423b8dae08ea732c6191291372e31d87aa94371d7438887aa93cb286c3de8018938b18bc8cf49c184b639924ded0110fb6395a4ddc60909dd267e3ab85a4931f1c64a914977864618a24a1c6ef13cd124e7d784929273029403648ef84be36e2249c8ef138a124c93348ef8f6e27021b1c36506c639aa1b3c3671dc5124e4e08dcb137a250c36d87b7138a250c24989051375124e6e589bd0cca1a041ca87b7138a0ef44bb8939249a238c47688ef10be124c821898f13ca267a6e5c7b7138a1dc437793d4909709b46e541bd80a606f2002c715000a460a0a2c8e311da21ac425885f028940ae2b98f4aa0531d641eb94da8f970f8c3e550278f4a405a812c7b7200f1ee456b4fb78eaa1d443ab93cf0d9d02b6301812d077202b449a875707720fac8038fb6a037015489350178e1e0bdca6d501385ea37e2806c7bd14c940263de8bda9f6f227ca5584651f6d401e1978934a00b3aa43c98eb09cdf1c5c23c86351cdd400e2378cf69cfb042473e50018de218043ca4fa58e9a1d3c3008fa49ecf3d9c1b84b118ce607e43504b0996122c442f38b0a9ff713f44114c8b99160a0c5e54a85a62a2a127efc84b286137c60e485bb21ee37c270ac07900fe38527edc61d0a8e4f1a7ecc7b919193dfe1f383d89efb1e0c2ee89b10eae03fa612cab5185a1b846124ee5860a0c2c59746cb8a6213f42ac904d01110ebe3db8e0682ef3d242d240ffa77a510a030c0ff03f2011c7e6817702ae05840308f7d1efd01860b0815703f2011c0309221028e50848bc83ae82ef05dc7b543af9dca53120bbc17703f203fc7e68f7f00ee018417d88e10d960ebc36682fb0992150c21080ce82ef07e407f8fcd1efe011c0b781771efb3df419586749faf24fc2d14fcd83f21b04a0343af86560ebc1c6445f8b1a00fc22f4fb79e9252a27d5c7590aff16042bf4f83870e15ec90b457f8afe00b27bfc047046219b4a624be38f761edc5f14f7d9efe)) (q (ReplayFast.packedGroup 6 0xb84186884f0fbe20c4a3053d595ce4dee3de8ad89d370ae49bd4277965e1ef4592426584ee09c41328e9aa79f00cc0188002a79b014c02a835ca78f1c5c5e353bd8eae168a9d9cab509ae2b3a9d8ca5d17a62e8c1e58c80a1170ca4845538985e21cb27d4cca718631ef464c4a818da61fde33287f6803330c423c86350e2e50ac973804d00322a0404b80c101ca13dc7d4518998624e248c4504d8af21dec8264e01986211e45408227003122463188e008a071e3c48d86671122140a9cbc5f90ae220aa9a5c6ed26954aae95585d8966f19a42b48b36a1e3283416d4c5f8e321d7496d4b51a106317a23fc7a90f4e51a21add42b06b611fc8784b4b81b601b25a4cb51169217a45a54f2d844a0fc4796835508ce11dc87b447b950211eca89538da97a132a900c3e724010eb623c89c480c70eb41128063043a50ac23f90f6a71304ac08d9144a4030ce414883df24021122099c71902654e0687080eaa51f089423980628b0f161c9475371842e4c8a39dc3430e761e3a9a6d0f706a92c561828b1495f70c1c57d52c38dda4d3295cc2d925720b6a78acfb525d5114632b8f1482433d2414892c280c70fc4090845101d61d540314c19916e3062880c0d322013c2e06b8f0a934f034c4d342238dda088a820c1d72081417e319905ea0f70f9c83d4fa58de23e92617c631185d062601481889c2b01ec70a501387a2404a081c37f020514e601a8538878b0e9c1e24c198c6a30621f2c1fb07c92ed60648bb4a20300f48805271838a528291cc0370a39090612d824095db1c545764eb581c23ad2634c0ef18d104be388940a823b04740974a41a4e217ac2f48a40a45f48bc27880cb236a48e29b7c05309014d863949160a6bb15ac39f52a58836033a2dcc41d285216e2803c40f29e139f63d2875927ae39f2312c7b70c4a3f663c293868c4b1ee431292a490f71ee45cf431f858e0c7a3c4c5f510f518963db91f9242a189436895171fb2027c31287850f721e2496291ed192e308459187790f8a0fac1dc8083179e1abc14182351c453f6611482549cdf4d843ac4a25a6ba1b643728a24971b059c2694b8990be4cca5c0cb8117122e0a5c0c5eb0bd22e02312c7b726ae3f643128b8d0e2e39ba5c6cb8d200d4a969b78c92971b3f6431284730d2a1e143688a05274a08343dc8789258a47b45cf8c9718422c8c991808310b621744238825056a0a0c5e78b8d1f7518969ab87870c4937ee5cf85eb170918969528fd90eba1a543c2866d0f721e2496292d323da2e7c08894b30646217492188b908ae420c7e5926d1bee31ec3d2864f0c4a37ea9b7c6dd15ad4d9e31e913ca3db1edc8f653658222420a5a8c5eb0bce2d429aeca270dba297a803d1ff0dba401a9abc7b916b93f667ec86e3200d4a9695286e526ab1b748ff534da35e4d2e33a8222a6930c8c5b9533d8bea4642989cf4910fb180c2d0860310fa24fa5e4c1dd03b61ed25e1cbc90c7e2f0a619c5eb0bd230ca5c4c5e7171129663348a589f6f1d2c7db45db8ef6033c88286570bb52cde26b86fe95132cdc1cd83a115112cde34a8b37153131069898c408ecf1d943b351198ad616f259bc6950dba0e9c59b43f39872075c8da8356829b05341c3412f87e644641ae812f21ed40be1f9902f21ee0d5a0efc1df03b61762346c73d0d19102e1f1840aa6431ee451849318f7624c298ec603218d2e360bd81a084471dfc11146ff86521bfa3b3c7670ed22e32648c7b919214c6e3dc8a52a4bb4974169531581c20b5a982d22f234545960ec9164a60703949845301927e305297ac4d70506020c71252ef8e2e121a976c57d1eb54b8e1ca83f90d5d4b7e1928dfca5b303249b852d787ea015a5d8c7bb1761419e2109066a583437c94dc72509dd0bb691582ec8d2b1a543c28b64a3d347a496346958d2a10441d24bbba2ae3fb411585831f011a565dd869520924a6a34acbbb0d2a4b047f6822b214a07e494d92998efa4a62960c05523f24a6c3688cc90efa46041d994f105f61e9c007869ea54f04141c6529987660e2a5ddc695177601548fc875d0cda119c8ad83a507664124a5693f8977747e433686d125ae1a7a34ad2d90d2a104494d4695a5b21b448fc91e30efa1d7494c847708ce42945dd869529e24b043ac82f705f6041496190e0977747e496c929908ee1b443508bbb25354a6636891e30efa1a8c3aa92c129e24a9c17d9298a5b347e436889db25af1e9c3c29181258941261f6918096cb41249624a8b96ca2a2a960c77d29e20bec1c9529b8f764a6c37286dd18214ab623c8cf695172a2436c8a8aa54f1b4403a814706e549fe015927ea54b401c36c87b915a54a8e64985eb18a14a6e94d8ab09c771c6471d4fc181923f0294dc6d9155d4a6635187550e9a19c459893ff217549fe014801f1fda1c6493f42ed849e0bb4169528985da27aa55bc0bf019a158a363c6c7156d39ee73d86a2a50303bc2b1527f8da243848a2869ea48311cc9b44bbb87662eea510c7b91441203e2fe880e97771b44920814722892ee65dc85e9177549ee2538061258d49e69eb8178a4e34bbc521525da6120b5a920c755248149363aa924ca4831d34920524da79a1a82920c38f071a2c449db4e6f8da250ec23c8e6f0d3e48f6339893ea477030406581eea3d301842674c898c06468c8f490c698cf) (q (ReplayFast.packedGroup 6 0x34198832f0eaa1d443ab87610e4a409c37994bd09da00b41dc807525024f3426643f398ce2da21f2d2c507d607dc1f283ad0ec21c721f2d2c507d607dc3b0800d0eae1d44a4486f30e4a0ee4812834ba50245841a5834f04ce03a4a76434d94b2296a1a5c3310ea21d5c3b0835d2036319c5b4844e83ef0034198832f0ea24b141f590e1069a0d2c1148f5b0d5e104c0fb8dcb0e5a030404b84ea83ef07dc3d7834d263208a4006834b069e4b141f587510d5e0f941988f5b041a1d843ab948907e610148d241f7a58a0034198834d06960d3c1f587510d5e040c3d7822907ca30e47ad875703ee0fce0f683f283ef0cc41a5834f263202b481286251eb610dc3b087570ea2522419f863b0fee463434c8afd28d2313474a8ef91dbe38e490180f703ee067440247af869a003496283311eb61d543889409231a13b4056863a869b003419892c5065e43841f587570ea21d543d786a50f4a1c5c1d688e504fa0d348bc8b2b0d5e1ecc31348e584fa0434a3d43ad815a4b1200cc3ad00311ebe198832f0eaa1d443ab8761029611dc87c43c998e22ea464c8c5514c6328c5ec8c850ace511a1b5d3f119190d8656c8ae315362a945638abf14522b9456786690ace467212fc62504be1b1c6208b8116122e941d083290f7208bc928828311c639b475e886b06d60f2212fc6250f5e0d843dc83a117262e745788b71173228c40be82831fbe097c74247af8f722b2456a8ab915a22a5454f85691f96199c85443618f7218943c7891b11ca22cc5a88c9124a22c82117cc6118890036a219453258a49ac028820d07d63fbca2a83610f5e3d0411781ff203a003470390a300ce2fba006d01d00a208bc0ff8ae10de63d041068a8100ce4f547d4800d165e2f6c6528ec117552a060ff820d07d604343b08ee315014076028822f03fe1bcc7a0810d203a019ca3d501d83fe0fac08687610fee3b8e84f90fb0a2252f4285816b09911ebe1b094552886514c962926b041a043497787af0fee2a047038bef801a30c2540d2d31f524cec0068591190e326c5ed8c7314ca3b8c45847f78ece1ee43db8ff125a6275c8418bcf1926316c84547af87d61d8433793450f5e4f5a1b0d45528a64b149359443021a407463386f315c24dbc1b087f70bc6059c85d47f795021ef43fb4361a04a1ee46fb92d313ae0d845f7501da8aa4b141f59453288649ac80e8051041a3fbca308b2b28ea508c20293d4986331c464c85e518a910166f98fa9001a2cbc5ed8ca5175610145324b2b8c764634388929b165630c2a30d4552886514c962926b00a20434a30947528f71d9ca3d947da8d24092a3dc3af0c4a1e3c48d88b3210737dc84192d2a8eb49ac11083eb0ec219bc3d78faaa8c351549629453288649ac31d918d0d321c44312902528c251a61d089d6a8c305ac1d78f2e8f5f1ebc4258434a8bf1c4412886bb1621516e239814aa8ab04b4a21534586fa3d6c7504c4ba6fe54ca5a8cc4b0f722d449a24c918c4a1e3c48d88e5042a48dc9288c90a2f345e48da4b2ba5362cac3348df30f7a295c6328bd10faa31f2a29c1692885514655f8ae7156a2b645718adf07022b1aa27c5e51741510ea21918b258951362f28b86a34b469453d46c78d8e2b6456385e5157d512e5d08c951eaa2f42a23c665233946965678ae514522b1c54d8aa5234a2ad2a21c3b92589510652b8a4528771794525400d8f7a0034592543994ca1ef452b4df39be6308a9f8c8b117a63f0c9f84ec184720a0c760542b8da233243125421a2f20652006cad9192a2f44183800ca83b0bdc90254138af24baa8b8cc9522e23192833c77d20cd0fee6408c6b07f618fc647540f94c231bc64189f719294fc652e8c8118d627dc6474ee79dce2eca1fdcc0f07f6342a614d4590e592cae5eb8a6118de320c5d38c29234a2caa646cc6b189e46f46474c03a7e230b21fdcbd307f62e8a270c4e10f7e1f0464644e189c2300aa06cc6f18a6179464a54098e1e1c9c9024f158afa3c5260dcb0f1836020c522538d8cca498e2b39262a537329c6168bab18e62cbc5328c87234a2f6a818c19503ae40c2613caed00960db25e0c71515d21c3c00f929a8163309c63680b118a10086010852497734e342924bb18f6e2ec25d2cbb90bce17ac5e047658eca1da43db8ba4a65b0f640eb83de8cf715ec99644558e9e1d3422a437d8cf60df4a04540b8ace550a574cae905a50dee1bd90faa04f409c6fa50f982961c4487c90169b970cb487b837d281513ae8b0854309be149a1f9c3eb0d5e45841f984ea8e3b1c746e544eb8ca213aa851c7bd18ca2f445d08c8f18fa325419490a2a763127c26550a38ad6428a685d3b1189d15fe3b0864f0afe342c276870721ee4baaa05c75521ee502627390fa95032a0464d54058bea119424a84ce950331246118c8f150232523fbcc2d194232943fb8c56a7e3116462b53e58f7a31f29f1c2d105b61c549f853e1889a17729edc5cd071d4bb69d98ae49d971d8497593c325d90d6e07a947d282d05060a0835a9d47167c3d286a49ceb213421a4e71974238d63de8baa9b7f18d42954db593c6522c0698e34909703b487a462d8c5a36d46df82611d6118b6765884b1d4513ae275862c855b3a7470f82ad1d79265e4cb8e751ce20dac76e4ff18f6e1ee464b4fef9fde3fc421a484f81b2) (ReplayFast.packedGroup 6 0x4cc00692c50de602b41f583b90bfa0cc439286550a9a150c49284c900921342198c77b03da458213ec17d1d3104ce962800d0ef60cbc9a58251015a0cc41e691c50c7640c409983f107f609f46528ca7190e2cbc5d58bdb14ca08e40be923e84fb09f4202c7bd174109f61fd87bd193232546118c7d09ae09f21fdcae315362a945728abf159e4bb453d876d0cd215a437f43f1a58a0034197934b015a0cc41e6863b02661edc43d87690f723fc49698b2319262f3c63d8b3718410cbe19782210c190f363bd85790c9e1ed417e872d0a9a15242f043318ef61d84388866f231a18ec2bc864f25d61ed41978331187215fc870822902950eb61838b02870305f4745437b8f822b5a1b0c3cd22be0a041a6c4d521bd0036962800d07d61de41dc81ed26c10d2e25192c6843b1b8410a83071fbe10120cbc7b7179d04f638894648163199c3348ada801b0eb400683f1016208740cb8b8717222e9c5d08bab089e2e8c1c083fb027a2dfa0cbc00d075a4b14058821d0792065c7d48ae107ca0dec1f8832906961c6c2438c5d06c20fec333926928190d2e57083e517c2124c1a5427da50623f440840b1875a4d044eb83ad06f6065c312821d001a4b1412f850325a61bcc3b383a101621e3c38d8487123609f4a108c590e7e0ee4334834d1d2a05f463f4503832e3fc210ed2c5043a00321bdd02527a90dae64a87bd19490c5e12892212a3109363db8c92844b1ee45c14197801a0dac0cb822515c209341f2831706f60fcc2818511889e2e1a281c13d09270ca470392d30f7a37cc64a8c6508b2502a1f9d2f7189d0dee18b824d07ca00341b58197044a39c409e834b86524b4c5f0834b194a31cc601849286971ef46f98c95271a319218bc3c9049b065c9a089d70696097c3b3800d032e0dac1128ae125a604f4058c78f123622cc3db91d5234202c460e86651359089638a83f1044a09340a5847708ce2ba418b8293023243821b5c197001a0fc40fb8ae106f60f241b0836b07f61b1c1f9943b14ad0fce1b5844f1c0e0f9462e83f311e24eac3de8c9518ca199411c8fbf0b5a1ad2227d44f17210fee1e4836b18ba0fec1ca94391ce20f94194844f193632548b88665041a1f3463c835c87f750e41f9886311e239c41f28ae127560fec227c44f09d71ef4639444f87ca4eac0be863f1f7e4ed43328683214632921fdc32915b2325463282390cca1ad41b885bb1f7d0fce1f288cb281e199439f8b91172e27dc5d0436b87ca31746298c49148a2e1c61b9447187d0d861b583fb06c204341dc83f906ae1d4435743c9a0122f421bdc197268200340cb81f715c2097c8ea947d04f90d2e1d0902484fb1d9c3c7891b25a609f498d866506961cfc990434b8ad2159c523427d8ece1e3c48d88cb0f6e316c13e873f173e2e544fb8b8e84fb19948ff41f7849a07da12fc7b70f722f3a126c2251d4107de1f882250cde2f0414981f6843b0ee479641f7844a052c0fb833121c107de11283f1043a05a41aa4197815a003438a83f12a160934190800d251e065c1f281f704be09f41a58b91172e2e9c51a856b13ee19947de434b86f630041f983e506950dee1f28a9b06f62b3a13ecc8115be297464f8ba32136303a12fc7c1176507de13e8bd0832f07dc0cb424d801a1c541f8950b001a4a3c126825f015a0f22202c7bd17a10f26773827d12be09f41f2832918020dec1e483f3947e292c530856b0d8623d21e4c3e504fa30041a5c7c118260d2c5fb437b95c62b1c514834b8cca466213ecc0b18fa2b6452b817d2895097e6408adf17a6297464f8ba302fa24d47aa8c0e849b065c05681f7926207dc3dc83a10ece097c75c8329049a1eec6028a3b17e2199411c856b0e863efc3eb85af06e1097e1d086e30f1e246c48c886d10c23ae412f827d180a2fc4332935c84fb37fc47a817d14a5097e5fc88f518ed07de3dc87bb1555065e006928f23a90036006875706421d44197833103ee4b141f5834b06f602b412f819707721abc1fc827d06c20f941e48b0f163a2bd457c8a2d162e101459243e587ca2e443b58ba687cb1db43b78c6e879331741e4866711ce1f3446688e3246e503c5eb4361991e31ac640863f1a1509f65718a9b0eda0d8212fc631185e121c6fa802d0de6144ca5e850d07c9065e3b3800d258a0d2c0fb83eb06f602b419782a30ec21d5c3a8948906620c840cb83b90d5e0fe4081844f09d6140c2f18b09042a097c086827d07e605e2281c44f0ece14443dc862516162c645788b21217e0e8428145118ece32443dc83a117364de43328ffd246d13ae2758b1b161a2c4c57b8af31456101458f44eb8f722e645288c751796322c1d0817d1d19113e22784eb14de29cc5388a1f14ce29d42028a6889d71ee45648ad5153e2b04569856b05064332227cabb1596288c5508ac3152e2b44202c63f07950dee19787550ec20dec84f8dcb0de652f4285851107cb01d4266434ba58a0fac0fb8761001a1d5c3a89489065e0f941a5844f05460eb41dc86af08261bcca28840529da3fac1334405841a4c64202434b83ee4b141a583ad0ec20fac38e434b87ca4b141f581f70ec200343ab875129121bcc39283ad28a20ee41a543e5a58a0fac0fb8761001a1d5c3a8948906620f9422780ad07721abc37988e518ce2da488789cb2049113e96283eb03ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f419e400da3ee1e140068a79044a1d7c31a897b02664e443db87b913ae49dc591422582664e4411287090f72548455c83230ed2199ca59834510b6215447485870f991c26a908a20844b4e440999321044a199c3c28111068a0f1451b413394f204cc38d87090ebe18d47c6470982664e447f883ed0f1629e43c287b70f7247b49698bcf068a30d43848e3f18f51e2e2078a9482672c349c88ff114f218d43af8713252e04cc10c87b90f162b6a586d3910f0a3fc43dc91ed25a60d143c5c71f0f1529e634087850d8629e2585c029032510163dc8404961305149284a79a3f22394569820d27221ee43db89d714f24092581c32526911fee19c87fa95fb11d42d3440b88164ae257bc7850d861622579c4590b25285e3af8573142e3222569c3a514d22b4ca4c8af1a04a2bb61d3939095c71e140064a73a7f63fa4127478b8f161edc4eb8b2314e6324a56dc7b7179e1ce44728bcc947b0c8c92a8a3d06e12b567b6915309952a1e9a88a8695a71e1400688e514d12a1e54383a1166921a636b886895a33fc47d4467b8eb619ea3fdc67d0ff52b361cc937094eb098453a48958cf22252565c75f27092b062ba904a957b3e9480041e38a9e078a238c4711b752a8e3bc936095431bb48f44a9f897e49ea54bc41125312a068cb930a94eb14cc8db46c5866a1b12534c00f23f207a45349049150129a68128a69152e16f410b87b70f72275ca90936314e92a5e5408a6907da1e14361840f152a275c9c895211fe12a5614a8def12912a063c286c314d22a049c89025042e1edc3dc8b23179e0c949f68a74950329ac53485bd204a085c3db87b913ae29e6a90832314eb3fc4358871f192529ce10c919494d70f8c8c04a69801e4752533c0ab1cee13ba530c29520f634342a48f168feb1d7c2b88783029e36ec44f87f5092a429252fca5f0dbe29e252fca770dca2c9a4add25712b5296e0b685a694b3349c69d825b198d293e67f92a894970fa49944a47829e11dc11182491f0528fe85293fc8a27144c4b74a3b82a21fd2365c0d70d9528ce3ae8759247a1682205c04b081528c62b885f91fad25462b389508b131edc3dd85891685003e3c2800f25890ad606183fb1b79003e15a8411001d26b68e0930b245626b2515c7b70f7247b4969834516b9003e47b82b5001e3a9c3d39180801f557c3be83b329e24e2417d8165001e0e2c8f386a5066a4382511c0eb0976545250fd3052346431c222922e94274f5c75f49ad83aa0e2244ac335112923f6327928a8e7b0fbc96d46af88221df435746f98e7a1be215acfd9056921ee1fa8c5e82671edc09946b388e624d22dec7af27210ad6a3e82b4868b044494683450f1d0ad63db887b0d661e1415a92d2879b19a42de42b58f6e23f435983a50f5e47b49ab8785296604443dc885b10ba2b5c6108c97108e209445c9083079a2c8c041821322e60ad40bd82831f762f3a1e6c75d0e323e34961863b079a257e327939e91fb1ebc47289d70296478c25284bb08ae1acc3d7873f0f0a1ee43db92d323da2d7447e8853186a15a489b8c7a90a7044442994b28d67275c8128473126a052c3d7873f0f721edc7f88b5d192619a43598b2301d61d4c3388673126124d637693a49263180c7eb405787da015a492c71905b523f64eb839b1b92246c8f68fdd07361e14a5992d291ef079447ac1ed065123963dc87b713ae0e6c5ae438587ce0a541c248cb8e22542a402c57d100921b63d482da90672bb4027836c900b1dec73747f782f2073c0a947d785222ba2205cae9084e02fc1524297852e102a3d7c7850d851cfe36891e30c491c760e48a12875b0eb47b146ffa1da14b2371c0d927dd1b0e5b2800c8d6b1b04a4e45d78bae1d62341d0ed09a118363708a648bd71df4064842129e1178638b91028baf082c7a4457fa0fa437a065c0cb09e1144e05e93828a072adc88444df8f7e29aa006c00d0f8a4b12249d2ab0bad121e2039078889f28a455a808314f510163db8c2087f7030c6e382571bad0fc63189098875b3b9460b8ee5075904a608c812900590fae47b92508797059c26843b99f024472198cbd1177e17945e243298e4e20ca18fcbab0db62e9a006d38700190c5e55f8e19189d09f662487bd18ad07de026831e82671ee45914049a4464712006c00d258a0cc400692c5009243ac1f5877b07f60ee42fe83170d5e0fe420a841321da07dc57086f30ef640c419483cb04fa2eac5328ae7190e04cc652427d87e228cc5ca8dfb04f90fc61f88a5f1d06289a1f8c44f07e20e847418f2f0bd6324a1f8cacd15ae05f42f58e9887972f6c5ea8aa31d062dca194c6f30ef640c424387b707e2101419483cb149e28a45308a5d0ad208e43b6866521010f2e379849309be3254641817d0796196c74b44df8de64dec11c8e8b02fa4eaa249ce991dda05f4567823919050fc61f88c52890f1edc5eb8aa516ea2f4411c8eed1dd2196c777832f83da11420fbc049258a0fac006877b07721abc209841521da17f41fd871708de0cbc0fb92cf0452442c33893c10896137c83480770995113e61e8c51157a04cc5c243fb8e120f321f8ca45170e2afc0998c3e86fb10aca7841f7a58a012423792ef001a19bc0fb814b06fa08a487b8eca80934b14006833100910e06370937a86631ca41f583b9066104ce11c83808093) (ReplayFast.packedGroup 6 0x3af2601d23100760a9c600c2ab1d3a2fde4b68ebc97df130476f4bd7a1e63712588c089010e0aac0cd920d1d7919d6588867497a733d43d54b9b8eb61f3a5c1d25720852a1e1008587150d2ca63bb939895732f4c4cd4a7f8f7e29fa52cd12d16d9286e8738df890f315cc55c4839a0f637bc83c434d85020d3430a4453a42a114a418c7df21e518b651a8111170d030e061862c8f8b2ad45a38213160d102631094a486cf1504903436390720d8c1b34401a28a33da1dacb4f15dd0ba63e283e317ae286c594869507c61c7c5eb9545076a0804379822d14d20ba4693909e85d32ca41009545045a29a41da871f0de60f8c5eb909f16521a541f191c105360ccc38f8b8305325514985840906be35c469d81cd05d2100443c88311bba2e6c52c8c4b1ab5100634a84091ae20f0c212835f08012ca638f9545076a2ca43b0875d15c21bcc5f4c22d1a4e2f665ec94e88de34a1c3784bd98de232749438aee97af1e84594d545165255245404b2983d21fd620483b30fe91bc656f8c9d16510e161f786f080cf1c643378025052a052c1c2806710652f5619182391ece4cca5e9c0cd27112a561f38a9529e109fe1cb9333060a09fa1dac771076a1f2a54ac02515292f1636d8307047209fc9994bc185964be25dfc30715ff084c6cb426b84d63034556830715fd2ee6113821f00592ece9e7806c975308041cf4a4194825102416c1fd10592e9e3ac8f81020e45725d2c4fb273a10ec8bd4b9d80be01fc29b903497370b8412b8ddc97331fac44390330872124422e86a90d021bca50cca9f24d9096612c8a18972b1f04591435d877a0d7257dc7c115612b7602a804f25711da66418b9704722b3a384c3e7081e1da454a42b78e1213a49e882b68ba72044a9292548b9f172c2e98f808b93173c2e48f80947302fc05e84228f371dd43cd40d581aa28e248ec53109f624721e9c3d323b92706404888d0b7614ec7528e9e92e341fc7c043fb8a164caa061c9c1018625c412b83fb0b6636aa4b8cdbd0b6636a2061c0c304da09844b84ac583a2074c805444d889a26124e0cadd0b6639844e08dae954f0a3c16c42c985920c62538c30b14e22a9c1848ac486170c2c57d8bf4819b03348384b85a55213ba18ec0ed06392c567a485a295bb0fec755430b86162c5253bc05900be377a3e8c3371f710d6676a853b1db903fe07f8051044228ec3e840ff86561d841ac8221045228ec07f426b84d60c147ea426b94ee0c2456e4201840209ac3614b65992a31f49be8ec91931093e23b8467049e43821c0c75d07ea0e02378c75d070108065b282010de24b125c1d22b276e0f62487c90f21e10b363d482cd22612a762cf846b127d28ee3ae87530ce228ea23ec719003a089c23e809302962a7251dc783214a28ec016424f82a22d0470e824e97031c64339821f0d492dce3a98b331e912dc698a925c96d336ec24a893e96831e0c5a048ef8eb63d5a158d2a70eb10806158820111de13825b2c39504e20ac2595c22304921bb424e875d180e4bc47be90e094e7315c6fe8a64946739e485d42b1856228cc3db8b2a94671ee4158c0c7258a0e5415885fd02150ac606382b125890ade38b866f029613a4a0442b1818e08041ca877d0f9629cc58f8b65191e2d7c5928c9b15b22f4452b8983060e084c1928c4902220d1c42d884705620adca18828101062b445198c2296cb0e5458f8a730efa1f2c063820117be260c13b87bd25a62db46398ae71c0e29945ed821325bd2cae56b83a716b92ae631884e91be929ce1f786ae946719bc0334a1789aa3d0a378c6f125090ea62b990c7241211ac8528a32870318e484c420184d61b0c100421d87ce4d6a100c26b0d0208745b0821d07020ea413582010dc24d3a1d4c26b0752080484343818efa087413582010d020e540f482710f962b845398b1f142e0c5c1c08b2a94e72ae4570460d8c1a28a24d6c7d317710876135821d258920f60bd908c843b23bc10e47f5935a1e048fa421d84d608049ca826b258a07a4100826b250e4f541ca877d0f9609ac10082770fea2b4410e83ea8feb09ac3fa83950efa1f2c208871f0e4e29cc41e4b5182222afa5a7cb0f022228b23fac26b258a0e543fa83e30d5d1fd60f487f5072a180c0858b1f25c2287a10ec21d05062f6a3fac3950e3e1d7c3fa8b1f0ae62c6464448ef872a09c61f686ae84d70e543bb926484cb1efc5f4425984b209944778db684b309ac12c82711b852d0619b9444966f4aa427a4adbaabe2b6a59ac7bf16812c2610c8b08907b0804969836b0cca2cac36987bd16be2c9452b883d17a12cae5b68c731c0e47f453292df17b52c9e5af8f59169d29e63be8a789643488c5744af78666106445040218c6a00846df4adb8cb24a2a100caf715b60804578410b829e10447f493fb021650d4a864b1faabe3dcc9454b1baabe4a2c833865896330cd43be8fe5152d2c36060856127612b8ea9a902c95b71ebc56d438d8f0242949ff838d0492471a56dd0490b112ae60a7849d070e4a543d9810a94f3106496e4a618b0e0e9251bd0531b81048e091802c8e131c4c31c83e9261e1c22117cc33045d0666972819894433d2482a478b88d227a23b4ca611c051c2627493268b0f07a4006446980564ac21a2c22d14d1003657188e50019089631a860308d1003600683a48267)) (q (ReplayFast.packedGroup 6 0x2e60768ec3017a02fc06090bd1c3e039c6e280ef1db2014402982591d3a3b4c6e082af0167414c8924069865a02343ab80ef1db2182405980691d0e189c3d287a90c62038470f819d1c9e039c0768ec30172014402982591d3a0b6c76982af0a0229b205cc08d0c1202cc0348e8701c2387c0ce8e4f01fa03b4073832d1e7a066c3a8813502aa0d3c0b582591db6528c3cc86c680d3304c04680b3033630e47688107017a06441eb8ebd065a3b740e580ef1db214d406880691d8603a46e28059106255ea034c08d0166066c08380bd03220f5c75e807d18723b44173832d1dba072c17f82ab113603bc76c832d1dba14d404687550ea21d5c0688d2d00d2016401889e31c1215bc12c8ed70a022e9c76940b381de3b641968edd0a6a03440708e1f01ce03b46e28ec30166196c76d80d502be399c05c94dd02023a1a05cc03100b201e440c881b0fbe1fb405c8dc106020212080c0ed1d86039c6e283eb1229035619680d51daa3b740778ed90cb63b6c04681c50392072c7438e671da20dfc8e740b381da039c0708e1f065a3b7408180b30722302c76a81011dad040e06880ef1db20cb476e853501c2387c0738dc501da3b0c45688231da6023432385a91152399c0818ed105c60c0a456c03111b2235c46d87df0fd222b46e08085060e1572454c32d1dba16ec2d78b111da9208e2808b3f13f911ae2588ed4865b208c76980c1017e433c76180bd217a387c0738dc5011a1d443ab80ef1db234b487987db10760cb427c84fd1dae111420493ad1d0e1bd42358915033a393c07e8053005a27a41038e9d23a23af2235c08d017e0a9c15782ab1d3a3af40fe805521ce0a72196d0f30fba1fa4018808d0ea21d5c06880bf1a5a48c401d8087054e0aac1f58e9d03363af474381fd00aa434c14e819d21ce11ac1968e791c9d208e06080bf219e3b0c05e90bd1c3e039c6e2808d0ea21d5c0778ed901a234b428088231d0e2764918819d054e0abc7278e9d01fa01444f490d3086e1a044a64823817a02fc06090bd1c3e03bc76c8501219e3b0c0738dc524620fae04687550ea21d5c05f8d2d054e0aac1f544d988621824310899d1dad0fae8148ebc8607371402c807901a222641f5408d9826136476983030182023405f90cf1d86039c6e280ef1db243cc91887db054e0abc15588811d3a3af48b486f50e1609e476b44d98606030404680bf219e3b0c0738dc501de3b6491882a7055e0aac74e8ebd00aa3d048b4869b0e1613642988ed6860713e418146cb894e3b52321c5b302ae399a181c0ef1db2023427e8ed71fb634b494f9462811b03bc76c80c1017a02fc76e8535011a196c76d80e7217a03b46e28e1f1d86035476a8303095e13660778ed901a23b7c549873323e10c0e04680d51daa02f405f80c101de3b6476e90bd1c3e196c76d850109463b4a06ac0bd017e030476e90bd1c3e136476b80d509b23b5c05e80bf018242f470f80ed1d860c0c15382af18010c0e05e80bf018203bc76c90bd1c3e039c6e2803100b203b4761865b1db614d406888230fd61fc481987df115e2a4c6e0855b060615bc3218dcd09763b4a26cc0ef1db203b476180bd017e030485e8e1f01ce371429a843d09fa1b2c7fd87eb0fce40cc44094790c7e1362365c0ef1db213f406880bf054e0abc1558e9d1d7a45a437a84db113a22043ef88a71b820c1c2ad408d81de3b6476e8535011a3b540708e1f01ce03b46e28ec30062040476b84fd18161b2c18089268203039c6e2803101da3b0c0778ed90a6a034406a8559124e22a412c87e910460a9c1558bf681ab03b476180e71b8a03bc76c8535018213e428087fd1da63af422292b509e21bd406a8831107d035615582df088a017c14391d103e2005474e915d0b02280406a81c503923a1c0808e66940340cc3ef8489152616ec77f896d82aa399a3fec4f90a0228042228ed28c93182495a43eb8fb643ca071c7df01ce2f5a046c0ef1db23b7429a8c2107d63b5c22586491c3e037c0718dc51d860b7c3fe8ebd115628043ef808d0a2a25b47698259014d192676e8c210c92226e0738dc48c930fac76b80b301de3b6429a80d121e61f6c3f288d5115e156427c85df0c1219221f5c0ef1db214d460e88ab11521f7c443889b0fd20fac76180e301d22f5c70f43eb81de3b6417182df1da23af41f58e1f18663b4c2528a93094e3712619c99d13fa1824305819b20823a1a549ca931b810fae06f8dc507d637b476f43eb81de3b6436884a51da600dc27d80a7087609e422e826d07d530760778ed901a2156427e84fb1c3e3b4c0718c1d1d8530861c88c1381c2387a3fec0ef1db203442ac84f90bbe03bc76c8d2d2ad63b7c35f929f282652f21c8c0ef1db23b7429a80d100f20e44733805b039222643fe88a711be156427c850109fa3b4c76b85df0c12191c2d78b1189463b6a1c8c07901de3b6476e853501a2030405f80e70722371476180590062304c6e8800b1d0e3b44588806b124e1f9428088af1da63076ab58c0f894a3b7a588c1011b8a00c476180ef1db2034454990f30fba1fa46078b10982700c40778ed901a21f6c453806b0ab22a4c607c501094a3b4a605cdc500620164761807901de3b6429a80d1017e13f43658559124e0a9c15588a704b23af46e8800b240a3a1c1ea8ed082c7058c7334c079e82) (q (ReplayFast.packedGroup 6 0xd4e87980d321fd0cb60d7832d05fd04665a48b2681d30bfc0d7806901d2143c21340e9888e387c0d782ff0a7a0d4c1bf81af05fe14f407480690ac613e491882a7023220721a9c1af05fe14f4074837f221a0d4c29e80691a5a0fec2b1437f9c3e43cc3ee87e900d23a742b184f9246200ec15382ad1d863f043f942ff82aa3b5c0d780691cce0dfc26084ab098a3b6c76a8dc50b660bfc07e94791c3e224c2138f8909f203e44328e870c120734003437f9dae0a747698edf02d63b6c1bf804b008a014470f8dc51d3a099c342894a86ff399c14e81af01d2178c1bf85a90b5e16cc76e8ed5095a0e4485b879d0d861cac51943919b8a0bfc76b437f82ce178c7338ed7053a3b4c0d780e900d2371426780370a7e0bfc18787db101203e47438fb3039a44ac88b8f98861f371403890f31396099c81b8e1e85ff0a74769819b220206d470f429d835e12d425c84a11db6371476a81551cce16cc14e8ed701fa51e470f889317ce3e240d58102853b371476a8edb1cce16cc1c8832c852f13e42b141af82aa399c76c816b1db60f4476e837f1da606bc76a85b3052e12fc6e2829d1de618247c480f91d0e188476b886501fa13e417f42979cce05ac1e581af9db20dfc76981af061e0f4476e81d300d2152c14b85a923b64322187c0b7015214cc29885530aaa023476a8ed71d8612942538edf139637146f687dd0fc61fa44288c03061e416c70f41af86fe3b4c76c81551cce06bc2998ed5094a129c76f808d1d86272c3998ad6835f0f4476e81d306fe3b4c0b58edb00d206bc2d485b31daa110c8ed9106835f0f4476e837f1da6014c76c80e900d234b414b8ed50c86071c0e08ed11d0e03ec0d3843122563e640d783cf1f6618247c394731dae422443284fd1c3d0a5e1e88edd03a60dfc76980531db201a422184a70a96371406d80cf05ba258474380fb034e44ac7cc82970059190e0b58edb1db2000426c87db02ce2d2c6e244d9911a20242448013027d0f4676c853502d63b6c32d837f1da605547338643088e16bc1e884d9181e3b52321c5af0392202446a8c430c8e3a1c304843089b3036c29a865b0fb6229c46080730aba1b942f843d181b6072400089c121650dfe76c837f1dba14d40b58edb0cb6055473385af07a2072474384310c12191c0b388d91b8a1f7ca4843d186fe3b740b58edb1db205547338c431f121f84a48844686ff059c03480e902d6115c0aa8e671db2371426583d12922152c3ed88091102136474380f90b523da43618e7906fe441a2cdd0b11da10fae2a780ce87a3066c0da89d91c3d0e4628d85091c3e03f476b429d9de63e2407c84311d0d03a63018edb01d23b641c8829d07a23b4c863859b1daa132c32183ea8b3712cc6e294910fca22bc2b7891d1dae1afca5e43eb8c060f448638ed3053a0e4476d80e91db216141f58ed509663714a4887e1118a17b42b7c65b1dba152c7b943eb87a2180c074848302ce132a1e8c3910c063b6c0748ed90b0a01a4236859b08ca12fc2528dc51daa0f4470f89dd084d0f461f585b312d90a762b889dd01d2180c1c8829d1daa43ac2d48edb1db2161403484271c3e0f447698465097e37141f5cef301fa3e244628ed70bda196c76e84091d0e055407c8e6687a3373401e850115c50a768758ed90b0a01a425984a51b8a3b4c863890b006e52442ef84270fba3b5c717888505390e463018edb01d23b642c28069024e0e4487584271c3e0f4424a893f07d623143f090f3088f059c6e243eb8b5234b42f685ef0cb62b4c2e48edc87a31e6c2b88edf099213442398157070e2b821c8c60301d20f2c30180e9171a049c76f860301d23b64034846d08ca454c2538e1f130a371487987e1118a3b6c2c2806909360dfc76e865b0f0e17ca1bfc1d314990d3ea4884fb08763b343ee432d80d20c0e29e8562860315042b142ff885a387a074c0e900d2080e2a1856281d3180c0748ed508da14fc41590c70e9e15c4101429d8876116a101c0691eea00243da410381f23a1a074c6031db603a428d85091c3e3b5c0b381551b8a399c080c5b301fb551c87940e99db63b4c41590c70ae23dd421881551dba3a1c73385af088e361a073c9611ccd038e2128dc501b601ec69680e328e644447688ec31dfa0b8c75e89e31396096434d8d0281c7013c03490890a463a7491291c3058a3b0c12c8ff71d790386173820281ab0bc42a4908e81a3035c99a80868173057c733408d8a6a43f476e40898a021bda034c32d1dba023406080bd017e42f40768e1f1d8602e472780d5103201a415382ab07d63af474381c5040e0a740ce80f7218901a606a87eb017a02fc06090bd1c3e039c6e2803100d203bc76c80d1224a3fec0448ed31dae13e495a40d5817a02fc06090bd01c6387a05cc0bd017e030485e8e1f01ce371401880ed00d20cb476e808d0ea21d5c0778ed91a5a03f42188e87038a02e406a81fd069e27a421b80e1139608c411586810d360a9c7698501224a531c22e40e1811a03540fe80bd017e030485e8e1f00f2039c6e2803101da3b0c0778ed9065a3b7429a8dc11b6a1f7417182df0fd23b4475e901307a20a7438582a71ff63b5a06ac0bd017e030485e8e1f00f2039c6e2803101da3b0c0778ed9065a3b7429a80d104b23a746e08db5055e1f7416f87e91d7a3fec04487fd1dad) (ReplayFast.packedGroup 6 0x196c29a80a91c9e01a40cd8f6d09f21454769803f0b1a02842ac88ab2066408c44388c31b0e521422d84610be63b547338437001a151489985d5214a105a050c0e71db23b6c05a8e1f033613540448f6d0a2a3b4c0548e4f007e13e43e9865b0a6a05ec05180a101ba3b0c0ad82bb206e399c75e8e9d0b5e07d438e856d230902266e280db0111039e05a8e1f09aa01a4696853d0a1e039c76e811d0c3604e40cd8f6d0132451c6e28089003e03642788ec30e2a44447cc4139839a047430d80a9234601a405a8e1f0a1e14f476d8e4f027202648a38be72612006c00f8ed315a60644278858d148a0f9c38a90d0827302d40d48e1e823b02d470f81a928dd039e31081d90652079a05acedb0152393c05a8dc501a643cc0738e87033a14a40bf801307963b4a073c0b51b8a3b6c87987e1118a13540738edd0152393c310811d1eba3dd476985a90b1a54da08ec4d5016a039c76e8621023a074c2a3801303363d2ca3b8f84823b135405a80e71dba3714054811d1d0e18847c78178823b112c0548e4f033a111a05ac0b5095a02d42a28edb0152393c0348ed900260674743815b222a399c08e8edd0e4e1ba208ec0d70a6a16bc18140b59db6047425c8ed308623b5421c80a91c9e163402f803900f201a407a85b302723b740e9816321d2453405a941706b6005c4b7880b10260c9c75e8885118e07d422f86b10bdd058e2c69539112504e6a428f8b1b0d047676a8edb0152393c76c801303360674743815b1cce04e476e865b023904e6310854705963e1208ec53303920e42073cdc501a6022206acedb0152393c28792930bbe468c25084ab095a3b4c76f8cc91b8a163406c8ec303ee3a7412e868515750346069832c818b112c883806923b5022676d8ed70152393c6e2803301123b6432d806d0fb61f8444688c501a20314769858d1b0e17b476a85a9297a1afc26940d18a923b5a062cedb01123b6432d8dc50a6a02a4727803300da1f94457855909f24ad43048dc51db63b640548e4f006601b43ed8809290a399c0e787e5115e235432d8535018a3b542d68644818b031460740899db63714034853d0ac614f40548e4f006601a469684f90a1e142c2868e1f00da0d4c3ed819b033a21dc4048e87290a44547cc8e6705ba1094a3991331da20f0c0e58402810f551c036401381523b64009808900aa03446e280871d86035476f89cb0e6639fc51382a7055644a475e8467023a415a06ac0871d8603446e280130112015434d8915054e0aac603408781a237140548e4f010e03d47338ed9007201a41a984fd01aa3b5a068c0a901a2393a044c0a91c9e0224068c08701ea10c2044c089122a3712043c0a91c9e00e400980871b8a43cc3ee8fff02260cfc48a82a7011201540688ec30556415c75e40d180d243d2044c2a7010201a41e8831b0559021e00984a71db2004c0448edb027202a472780391daa021c27c80d1022a1ffc4038815118e039c76e85ad0cb617b2073c4450152393c20494d9275a3a1c30492b303862a4476840d19daa022476d80d10b6610c2068ced901ae022409c8013088a3b542998087097e034476f80e70e663b0c2da82f103ca418a073ced91daa14cc0448edb01ae157445588c30f0e17c2068c4f91db601a432d85e51dba063c20482dd1d0e056c07340879db23b54299801301123b6c09c80d70152393c01c8069010e03443f888af0ab2196c76e818f097e3b7c39982f11d8504e60448ed901ae02a472780391dae13f404387eb1006045400980a91c9e00e476c8edb1dae13f41a98dc501ae021c3f888af0a6215642f281390d95022676c80a91c9e00e40448dc502c63b5c27e835282c702246e280131db2035c0548e4f007202045d983530fb613e42518ed5088a01a41fd8edd275a074c1944089897a004e76c8ed313fa1fac40189d91b8a02a47278039098a3b6c009858b0112044c23589fd0fd6221c81987e70a0201e402f842708723734248845d0f861dac10886d3064e40ea044c0a91c9e03d40b1401393fa1fac40180d7007202240098114898b27f43f5880301ae163486580130111111e0548e4f007243cc1a984f90bbe1024304817f1d0d10c60ad8e66884f14cc28080d087f7270405c428b8152393c2d485c50516399a1e8cdc51d3a3b0c12c929c801716a40348079094612f425a8ed51b8a29dc76c80db21e614cc3ed888d0912004c1e885491cce170c76e908f00120b740058ed087a33bcc7c480a91c9e01a4074d5291d3e03a2181c0790152393c03480f50392408416e911482ff02a4727819d01ee1f6c3ee88150fd205fc0c041c58152393c743819d1b8a01a476989d906063b620bfc0a91c9e067403481c503863b74768854721ae27cc0bf43cb8c123d721c8c0f50c950dfe6c393b921950316034956b018a3b0a196c1731b890bfe9848ad2853b5244832891c835f34b483741ad897237120d3c4b51db505fe75e89a71d8505be0e08809102a2264853817f05ba0ff41af83c308463b42081c609283503a62cd8edc815334b40d7829d1da60bfc074819b065a13e42878e1f007a0d4c6e2816f095a055c76d8ed51cce16cc05480870fd6408c07c8e87035a0fea054c1af01d2066c19684f905fe143c70f829d1da600f41a98dc5095a3b540b78edb02ae399c2d980a921d2224c0d38f890205)))) (q (q (ReplayFast.packedGroup 6 0x5e73380011db2001476b8ed50a6e02a47278d2d17ce06a474381c1002e3b0c25c8dc5006603640d385b300da13643ed401797ce013c42281b6800313e40548e4f01ea001476b8ed5087a017c03f806909fa13ec70f8ed3009e283491289ff033606e474381c10136036c06e8dc51d8605cc15d82c71db63af474e85b3000207d400b409b838202a472780f51daa001476b809b1016408c40b8b9d03020b743058edd03a6153c85e409b838202a472780f5000a3b5c76a853700be01fca0b8e9f0b663b7476d81d302e63714019806d01c605bc3ed409381ee3a1a046c99d011318249b9405b80d21ccc8fd8ec280171c2c7a8400580d2016c70f809300163b4c00280691db2026c6e2805901b652443ed8815013a028c76a85450896057c7338089019e063c88a81bf03a23b7474392291da214d46e882e707fa1c2c0c1860909ed02260028ed90112026c0518ed50a8a52f42578edf02be399c354800b1da63714a4887e311ba21443ef80db00b20b740468ec313961ccc188408d819201a404682ef0fe63b441ff8ebc8147001405c8533000a022404e800b1da6026c6e294910fb620243ef80db00b201a474f8edd080e063c74382dd00f6070481a409d8152393c07a80b8813705cc002408980163b4c00280890fb6524419640898b52002c7698005111a20246e68ed50b820a2c76e405b80b617f4002405b815200140058e4f00b63a1c0ce81731b8a3b4c01f835309f2071202dc079000a02a4727815f1cce03d42038edd0392016c88d82dd01123b541ac85bb01a24082044c4a90009016e002815f1cce101c76e81c90152393c07a805b00f2002c769803f00d23b6400980d70336022429a8ed50a8a445425884af05ba3fd418740898a66005674f85bb2ae2204a005c0050152393c00a8e1f0016128c76a80891db2004c06b819d1d0e05cc6e28bb30fb6057c73389c1080e3b72044c4b50009005602780690a2a02642a492b70c6601a428a9225009e026422280e709e10016044809b000a129c76940058146066c04480151d0e001476e80a91c9e03dc76d90cb013a1ffa051c0b51c3e022402180051dba3b6c0548e4f00d2026428785151db23b4c32d858d014617b42d78430814702a472788c1013b2024a428430813702d470f80890086001476e8edb0152393c0348ed50b5a026c04c84f90a1e145476c8ed31b9a54d44e8409b800a3b7476d8ed50b5a0d6404480a91c9e005474380f7016a387c0cd837f1da6145425c8ed90cb6040c9384089800a3b7405a8e1f09aa01a40448ed9012714f408e40058152393c05a8e1f1db6024c27c850f0a2a3b6476980051b8a52443ee888513a23b540e981790ba20312002c093016a387c28a8ed30a1e3b6427c8edb0152393c0028ed513a2220c44694810861001604980b51c3e02a47278edb0a2a3b4c2c6803f0a1e146427c8005002a3a1c07b809b1d3a027486588070966222c76f868508c1027625980a91c9e3a7476d8ed30b1a539476f86a70f3a1a146278bbd0c4a05f47d38c3a8137024c05a8e1f0136145c0d7409b8152393c05a8e1f01261454769850f1db2539428c84f9002a3a1c07b80691a5a026c0db8096813702a47278edb0b1a00fc021804d1b8a3a74a4887dd110a3ffc2308efb0432497a049c5470152393c00a8e8701ee02d470f8edb00d2024c76980a3013a026ca1e819b003e3714865852909de1ffc052860921b9028e0548e4f01263b4c01f80151d0e03dc03d80b51c3e01a415380a3003e010c02693ad1b8a3a7437a8059031e0b741478ebd03ea0a1c41f87df0f92524403684391db2035476a40a381263b4c2a380a91c9e005474380f7016a387c76d80690132066c86587ff102a06e407384f30c12060405281c11002028a073c3f51a5a4f4a049c0b51c3e01a46969225225e52e48a983f527a5001600a80b51c3e3b6c0548e4f00d2024c30b810701ce163400241078126185c00a80b51c3e02a47278069007e00167698515244a0014a5c40e78152393c00a8e8701ee02d470f806901ce20643ef8803020e0454769819b2ab1041e034818f0126151c0548e4f002a3a1c07b80b51c3e3b6c865819b020e3714a488ed9023b143c2b1410780861f4c7b6828d09ca439c7c940e780d2024c30483c30152393c00a8e8701ee060c0e1859a8127151c05a8e1f1db602a47278069256e3b4c0c780931f2a079c2798ed51db213e44e88883111622343f294812922028e73380a182b63712049c6f50152393c76d80b51c3e151c95b8ed30b1a00fc00a8e8701ee01a414c8ebd012604543ff90ef0b35024e05a8e1f00d2066c0498099003e5292049c0a91c9e005405a8e1f05323af476d8547256e3b4c2c694e509ce028487382f10086024c0268ec31d3a09641548a6e81430a6420d83e0802b02d470f806901423b7431081d9002a066c1e78195003600a40838097131242c4450401581ce3b6476d80b51c3e028476e85470c424adc76980a91c9e163401f81d900d2033c0518e6701ea432c3ff88071076223444594811daa177c37484f908b6005408e81a91e99047637a82dd07860a641448ebc814702d470f80a11dba06a4a3b40a1816a387c0d480a1016a387c26a80e71db2022476d865b0152393c7b685151da653942c68a42814302d470f84d501ce3b6404480431db6) (ReplayFast.packedGroup 6 0x1c64a1e87a700ee01d42fe800f23c623ec3ae895d010e12e4253846701121dfc59582fb1f6e4abc1aa857909ea024c0b2808c8127077c8ed4089802a01d404384a700ee0224a5b9295048e1142046c3ad1d523c147148f0709fa1f12044c24f04a1021e35189350ce628ec1284069833e249202fc9b10292451202dcb5f15b20e645d0401580b601dc25385fd002a42c40ad85d8802b05c402f801500b643840fe81fb00c211cc47d846f0d2e129c2fe82230eba01a41b5877b226e4bac2bf87b50aca18f40438ca7185a3b2464340879be61ef45b2406983fa07ec7f480610eba1dec89b92eb0afe1ed431285cf06c6275a02fc06100b6119c00a8bb921c207f47ad84a7044623ec0098b310f664a52009c31917520e941e0836b075a004c78486ad1e05016e03b85fd002a0184111804711f61d746649145080238ec34f87a70d861dec1158f8103fa016c39685630192132402f8fd305fa17242e683930b29017e0b8916080b715342a184c8802b1d7400a84bd094e1a5c4024015802a23ec962401580ee052401381710afa011c00a9157298a067c3a6803f901e458200ac029004e43dc094918a800b2ad436d8c2c8003005427c803f1da600042508ed9000a3b5c27e8e1f141a110c02780131b8a02a4727803301b601b43ee8fff033627fc74380f7022a161475a8480802b004c6e280a91c9e00cc000803f1da6128476c80db00da1f9445780051dae14c42528edf002a3b6c2ac855b0cb63b740e9805a807f005476d80a91c9e004c6e280330002001476b8d2d0b1a0d3c76c853f095600fc3ee90f3061e387c28f81b6807f02a472780151db616340098dc5000a3b5c21d800100660d3c76c84ab1dbe14e474e8069110a3ffc22d84f909fe387c984819b0352024c86540158152393c0098dc5006600040028ed700fe01a425484af09463b6476f8ed301b6524414e84fb087625343ed87e50d0a22044578e9d04f226749ce880d0dea18243708ec31d363e5c2a680091dba3b4432080e08027000425381731db6004c76c8001000a3b5c0548e4f1da600fc21d84fb0b1a116c74488831112182444088c504f21bd42598edf0c4a17cc2f785a90add004e25680018002056c6e280a91c9e00cc04380150336004c0028ed71daa10f402f807f1a5a03f4a3c85511c3e225c7ff81a90fca3a1c03891d901ee03643e381131d86083c0db8e9d009a2112043ced90002021c06d80a0810f001476b80131daa51e444b87e5000202a472791d90141005600980011daa001476b80a91c9e005476c815b1b8a00cc06d8086802b004c00080051dae3b5421e80a91c9e01a40ad8dc502be00cc76d80fd1c3e51e42a88be71126221476988c513a2163427c82ff0bdd004e00081cf1daa001405480690b52004c00a8edb0b5a3b740f780891db215047ba91a31ed22904893808d028e29e48c093f9245902360e780050152393c03494cf02a6473400d8e8722aa067404c8e1e81133b5400a8edb0002004c0ad8dc50152393c0198069039e07bc2d68edd0b5616c42d480051dae10f429b805f00fe023406d80891da601b42f485e50fb61f7444687e91ffe534404d8153239a006c0798e870f86045c785866b064e387c3e6890d141a3a04997885510c6428451e8b87299e435204dced5002a3b6c000801302b637140548e4f0066036c03687db0fba1fa444085ad1dba16a40468ed300d2073c0f78d2d028e026c70f8a0d1d02013c2918f8d265d026e00081cf1daa001476b80a91c9e3c2c27e8e8729ae25aa044c0051dae02a4727803301b60a740368ed30fca22bc2ac84f909fa283470f401582be0002009c00102be00542d48ed501523b6c2d68edd0112006c3fb81e9002502260f485a9002a3b540cd8001039e00140548089299e054c8e68f39004e00a4079902f013618cc315409b9db616b476e85ab0b6237140548e4f006616a40028ed7087a017c03f8f751ed23b6408c80db00da1f6c3ee888d0f863ffca68866b064e04543e6890d0bca179c42a8863147a2e82044ced51db616b476e801380261ecc9fc40139daa3b6c2d68edd002a37140548e4f0066066c03480891c3e004c1a98541052d02260548f39239600040a38ed51db616b476e85ab0b6200546e28e4f0066066c2d480051dae10f429b805f00fe06a44fc8e870c5603dc7ba8f691db2132c268811901b61b4403687db0fba1f9444687c31ffe22bca6881f10cd60c9c08a90e10f9a17942f388e30ab20a84647401582b6000676a8e67000200542d981731db5005673380051dae3b5400a9478802f0f54a0a40158152393c07a806911263e2407440019cce3b540028ed70152393c6e280330002026ca3c4001802a37140008e671daa16a42dd8edd03a602a47278033000a3b5c76a80171db2036c03687db110202244b540179daa001476b8f75002e182428d896b1c3e20c444e40158152393c6e280330002399c07a80051dae3b5421e85371da6005404e8edd0b5216cc76d808d1db23dd4304896b113a40cc3ef888729a201c422e86d717dd02360e980051dae52443ed88810119005e0348300800302a47278e6701ea001476b8ed50a6e01a427c80011db2005c769801506023b7204ec03f21d2026e44988971f121f9449c9416802f399c0008ed91daa005c70f81ad000a3b5c25a81011db5)) (q (ReplayFast.packedGroup 6 0x2d4a17fc21705fd0c0e013801b1f6a450a180c2db008e283a176c7bd03390aae11c839900010a3e1f6843505722cea117c959259a10d2093cdb31bd216ec6f14097a682049c53091d52482178c1478019045e47b200cc6351582006423c87170256431c04b428f824e37dc2f482ab0bc60a3c10687af032e1edc38c821f192e51946448c9318f619a488c422f9bee17a43db8b230f5e37dc2f48197024e0aac2f1828f041a4c5c42a8fc30f6e0c8c1d287851306091c64b8c7b0ad6467c26b938b022d049e2f18785024e219c8d88757258a0ecc58d41278f0a2b443d787b9032e0804176810d024e2b4c106834910aa3f0c180822f1bed0c063c287b90f5e065c10082ed021a049c12387b70bc6287c08b8a55030631ea117cad30f761ee43af878506060c04535822e86071d7c2b98c890efa3e02180c2e925f22a0431e924917f10bb62f1878506020bb496243019fb21ee408b83010f5e1ee40cb83250f6e178c8d1878518c6295464b8c7b164603c48cf8246860341241d242ff84262c4a178c5770aea2ee414742ed83d2468c3fa42e987ce4d6c99492f903b2144a173d047022d0b7636183bd24cd0b2e3988266858f1efc64942bb8f82304215bc7bf15590ab63038f69077e4dda155c2ab0ee20a8a155d3770c0646ac151c9d717410a863de8196853b0c8c98342998cca2b3410b86d724b10a3e20f800e85170fb49e342898f7a024a143c32320e5099e1338279a04a2b9a133cad71bce2bea132c37b15610976136892884b30e645e242538d7619d2128ca191d4d093e38a8aa6848f10146f9422f97c62f9210ac67923c108465438588841f1d9c1f241dda7222db2044c1dd011107f60eb83d283df08044bf41e78f4e39f20e7d1651e9907362bd93e0838b098442741c1954224d20d7c1110ad205f42fd916d0d7906b61d98f2e835318148d141a7a6a62e820cecde70339065e0cb819d966a2d720cbc1972722499c5af4197a7220efc5af418988ce49b2092c3e920ea0f6c0c5905f024a0f720c1c4d702fa411c42d885511f23f0c37c8f4e83030864333828323a6410a0b1c2770f7a2e8407f8399178a0dac0af8163079105fe56693331942015c597416f99fe42ba0b1c30715fe1c7c568415fa58a04a497e92c482730b2c4f6412983da476a052c20107322eaa033c0a500cd045e5e7811d022e2f2c3db935917a1045e08b812917a1045e09c819717a21ddc7678117175d054e31a8e008273161c75c41299bce04767678bae822f181c8d5411381a647ac70241078d860f02081c2f113d504061f693d281ff1b0c9ca40f785d2161a074c869237624f2073c66d13b603845dd40e386a24432070d4250d4103763168b388137080404d40d58ce21a92068c0390fdd03265178a6314ba28d4a908a28818b209442440bd8c6e418205cc20d1bf902d6466886f06c102a6750800e814b19bc055821f044e2d34276802c80470adc01140a3833e1d7c3bd8acb27ae460419e840f10710286239942a812f4b9c04b92e9004102763e0809281373da4361839e813308bc6184093811a0994623408d9bce4b4a044c5cb299d021e541821515d501d675585b31cc101a63068a5c80bf094c3bc92ae8027017c1118013000a23ec3ae835f04022d0400080ff0112021c34a927f06d61ab4049807500d2388c6ca8e311ff20234808802d0fb64392049c05f1682004c11180ff010e49fc5dc878303f6093c66482a31f3a4b72034c05f1682004c0028201044603fc043927f17721a5447d8a7b00020dac356875d00d2377c6e78499011a0aac1278dd519924e22034c08700be080400088fb04461a541b586ad00260d7c3ae80691dea1264046824f19921cb417e93fa811b1e0c0fe93db1f01021e044805f040200041af80051bc201d40438e3900d23be2044c00500be088c00980ff16821e0c3ae804d228a38ec7f6822b214a3e041c785bf0b9a13442e384ce810f01d400282011bc2017c111801301fe1a040fd9059049e38e478e894b12aa3c9a03ac14f00be00144e58b4112ce0e2471d910e80d343046e0405f8eba017c336801303f24d2c0029401242a127487084cd0a864a0202fcf6b002723ec35c800f27aa004c11188fb05f60014394805f017a447ca2e405f8efe114489e92c4802b456c9574013a3c60014009899b296e09cc17d872d0a9e4a52009d1e300264dfc9c4401391f61ae400791e3000a46bc0cf92cb2a2a1c6422b847721c2198c3a6866d06d60bb40098081002a0b4c5748189007e099c55c82f106f900fe5728ab52766141200ac08105020aec4cd8ae515ce2ad49c78903114a141c2ab8ad880271c648d7819f2a2a19b4176800f0e9a478c03482d925720bac0098ae70f7e401c5594013a00e2ae2002c17111f6001400a80130d4e1e9c351875506aa2ea43a6875300ea01dc1b98149007d004e002801511f6129c23b8467097a004c3d38077269a2ea40ad85d900be19840b2405f897a129c0ad90fd0bb1004e25e8477094e005402f86a0800b00542fe8075000a1a9c35084a700bd001603a85fd002a1ae400791e311f61e9c38c943d010e088c1b580130d460dcc3a987550e9a19c40a4880f06aa527c27884ad1c5e1f140028eb6802723ec04382230e321e9c03a84a708ce28fc3bd86c300ee17f4009916102b64fa2043c0150d72) (q (ReplayFast.packedGroup 6 0x1d6c3b88b84804b0db401283b1253e11a4533416f815e1eaa07bc3f50eb60b7407b408f87ea1d6c16e80f7011e0b740b7809507ea1d6c03d807f00fa047431b952327a60b1499b8e8e823b01ec03f81d513e20474049819d22be3f144e441d583c607540ffc7c11369075603d807f03aa457a0f1c7c1135d07560ea87c112f107564698875139206363e089a0811f1d6c0b781d50116023c1fa8633031a41d44e682c50ca24a941ee41d587ea022c0ea80950eb601ec03f807d266e3a3c16281b683ab0a541ee841d065105be0d581b307ea1d6c3d5906f06ba02ba056c07b00fe01e40b78de713ea02b44f0915f11a6209c16e898d22e607a449b40ad82de379c4fa807b00fe01e4056898d015e269449b81a1230a207c2b58fc310d627bc30989c90ef618f49b689a8839b461c4e441bb80f601fc8af8f4513a5067e057950a82df01ec03c82dd02de379c4c6819f135227244388873108e228c41281e9126e45cc0d180af13c204344e281bb0ebe18bc7c689748377115c03f807900fa24ec508931108f2273a0cfc2dd07c6103c30f895f13de067c49b81e322fd067e4c6807b00f202bca8589e102223f1c8b9416f9bce281a07bc0af25b500361d2800d01ed05962f1810b8766042a07bc1e923d900363c292c50f721a0415382dd150a065c3db819b001a08040b280f70e3e045c7d78c9282cb1edc0cd800d04ce1ee416e81970d020a9c54282010d2a1b5448d8165192e025c3338b090b520f1408b810f1501059634a82010f1e1cec39b925882b3018400041558c6225ea0a8c2e7032d053e16e816e8237324c11c8b9e81bf067c9cf864f176a0cba05fd13b16160f72051d05d05b5020679d8e4509fa3cfa02fc58723a900fe2fa90eb0ae21d7c7e7803f13164cf498e94a90236017c04080a3017e28c45c092010f4a037c3bd878a81bf067c3bd8362817f1e940cf849506b211a416d81bb01be2b52051c0a3093a126402f93888147028c87585432439028e2b885f5007e4cf426581571f2102069dd85df277e132c0ab92d480bf00fc98e90eb00be00ae015808080bf00fc99e85712952017c5f68fcf0145017e05f803f267a046c4c587a50ae252a444f8fcf0bea43ac0a7819f02da05649298bed00be052c6138ae9052628c419e94050cf61bca02fc03f267a046c2b894a9029e1d7c1e08775278a1e2a01fc571113e3f3c2fa90eb08ca00fc02f81510c5e02040b2815524763e1425289e7258905960a4802c82ab17d47bb94a31595020638a867d010105461ad803e816307b41a9405f807e1c542328571113e3f3c875819f0ebe283402f8c152222046c84a82db03f600b202fc1ed03ca3f3c8758a0d015a00fc23284730ae2227c2fa862f0b3a017c38a823103fe0206149837280bf067c12788331ebe033c0ca802d09320524a1f85dc807f15c444f8fcf21d6067c3af805f02a202c401f87a502ca2ba201fcc1502d2067c8758fcf0ae2227c02f8151007e02042fa80b10ebe05540b2c77b244505560cf8ae902ca0c4c18a815503ca4fa406740b1a6261e940588ae882a317d47e7803f08ca11cc2b8889f033e1d7c871913b21ce2d640ea829124a63c5401640818ef615c47e790eb0102017c44f819f0ebe488c57487a510864b1205fcfe725890206232930100be00fc2328571113e3f3c875819f0f4a2ba404080b18f4a4ae415280bf1d0102060cf8571113e3f3c8758ae921c60a344ff831d05b5017e23284730ae2227c2fa875f0ef63e04016814924a619fc1d58230807f11cc2b8889f0ebe0b743bd8f251f9e43ac2fa89470ef6119423984570ae2227c0a7819f0ebe2b4c0a88499093a129425389e7039a0b4405f8a39062a4f8c02f8081133600fc0588ae485a3454c2ed82ef05ea0b420e6c77b083a0c0c0c981cc82a33f3c87585f5128e1dec2328571113e17740a481d502a2073601690e72a3505463bd85710bea177444f8fcf21d6067c3af804915d21e940aa8c14829f36ec0a781cd008e0cac0a887830ae21d7c1c384950771073636481cd08e20dee1d992c4839b43ac2fc8fcf029e0cac3c1819f0ae21d7c8c8859f02561e9457481cd244624fa1b1c40b003a2c8219ac34303b90cae195833516d23582195cfcf06c60cdc19a8333065605443c1819f0ae21d7c2fc9397267a167c3c587a508150d8e23a8335066e3934016415182a20cd419b837b06c600b42258dba86c70d8c0cf875f06fa16749e9437d86f6054419a83370eaa4f04016437b82560d8e1b1847526790dcea0c870e86c7054419a8337005a393499e43618686065a1adc19f0ebe4f4a0a8c35b0f0615c43af933d02a211d482a435b97da28220a8c1510f0617f4a4f857d24b6009ca1a83370f662cc21acc67128650646a0f949303210d565678abf154a469c54640478efa0d6c023814b126a0d5420894f105f60ecc9fd404786b2011c3aa86730cda501c598404786c2011c0288355076651221b0d3c506c200ac1b192c481bf022c06f863b0bea132a1b1c2dd209208aa1b0c75d2802429401681f916610d6e1aa847708ce42949d1835988220d569e292c486a71c943bd913d0e4e11421a8c1d307d50d3e0fc919a865b1a4490c43278eb61dc4226431b8a96441c3778912859f0b3c0db431192b64f7a187c1af022d0bfe7a389bf12b23dfa043c2ff010e) (ReplayFast.packedGroup 6 0x212a0c3d347069106161b581418f720932091cb9116aa0aac563411f824637dc3be81230ef20b7408f87b91726065c56482ab18ed047e08f82dd017e048c3dc81970ef21d8c3a687510e3206140a0824c830b1b440b7820d051e0ae408b9043179a215404b8fc3142e437a0b7c5e1001d048e0f487710ef202fc1b5811f0e32050402b8313054e03b43be81230272087c15c90370d3605bc88a908f1ee6265c7888ef71d260f1c5ba416f8ee21d3c05f85430a9a05bc0c7817988aa149c498863a82df3c6c71b8f211e52449401e85011731050600087790e9a1a7c0b7854d0f5a05020b7cf732192050679886ad1e41047e05f811e82731d3402b87190d4a11cc2f0863a82471df43a68751017e4afc1478b3b25fa473422482bd023e1a94a8a84bf144605e208fc7710ef22b8437987ad1e61047616e8af081ef079432c40bf872a499c05f40c584022dd459e8399154901f603e81dc817f0b74056c0bf015a0e841cc80fe815b080413c87b7015902fe10089d7040238d402d408f8402023c05f831f0dba2a2205fc27915361b6454c408f811e09e4057839b151502be10080ad8f7a016a047c3a107322d9a045c7bd04f101fe9b68e6b07c650a203ec0a504f1006e0ca8193003602fa03dc12d08e601ec11082290c062c5203dc47f028101e620783ef0e120a544a4808b07ba076419440438dae46fa012cb47145e020c577401192562d1c5178b57167a4bd4577400b80ce123a003c00712ae1edc003c011015a251416e8011015a25e40058991000e258c03c807d2666005e109909c8017004400b800b05ba03da005cebb0015005e0568011001626e41db8043104222d416e946d12f21b244d791b91365004600880070f7e25ca008c011015a005c1848264802f010c03d807900fa0acc06281a0802301e403e83050566010c424882522c5001e00880ad023a02b416e8007007e01fc0578025137226cc7a288cf11a6228c43a801707ce2f1c4d59167138500963e087bf1405001e16e8011000e01ec03f8079011e260449680250ad2461208ec1ff13e1023e021800b0022023c10086c9023a04e4088811f039a268a047c043002202b40478139023e048c4da8397132904e64ea8093037623248b1408f8086002c00880ad0bfe3da41ca808f024701ec03c9173023e20844ca88592965023e04789ae823f01ec03f807923bd047636482e881ef001c056807b00f224bc4bc9173135d023e3df89de802f25e44e489a08023004400580ad05ba25e43e0819c8023005c056807b00f20cfc021808f002226841f3819f135e45cc088882110b249541cc894480231f04005808f008602b403d8079137203dc42e882522e6024c00881a281ef0e5c8a894b30022024a047c01700161d6c0038771011e045c4cc83e726b64ca420c833315ee4be409c828d2b062ca2047c017015a063419f80af00161d6c05683e722ea023c3e08990811f4d6c30c92f88087001c4998007015a1f044974017800e005c02187c11265010e00b800b0086023c03d82dd032e00440e68eeb04022662047c04300f601e416e819722de024a021c7c1002d009616e897c802f002c00380ad00f601e449782dd12f22724439882522e6068c4d78011821a06a2003c007001702b44e387bf1439001e056811d011e0094005800701ee047400b87c100f601fc4b48999033a02bc008809322be233442c933312a500963e089f0800f002c00b809102de1c2c100807f00f20094005800701ee02bc1f4875b0819001e100807b00fe001c1db8e90800f080403d8079000e0edc709400782461d6c00583330eee4aa408f808f002e02440b7870d2686160c14d802d000e010c6ec412380160fa40c3935a823f005c005809102de0a6c19987770eb6048c08f80291441048e091804f1dc1048e005863702de080400b809107d201fc03c83b71c661c1486840078016023c1008123076e01ec03f80791d2238cc0c280068247005c005809102de0a6c3ad83330eee4aa438693d7024505be525800a81ef3f44005408f85ba002c3ad80af20e9002e00b808f0a9203dc0b7900b28b2002c0c88a390011064621090bd189905be07b808f002e1dc43ad807b00fa002c0c8816f04020edc7464191989a1c040db416f85ba293c626888f036d03de04780170016023c07b85490eb605bc310840703b2197c8ee81990e0e4baa0b7d00b28b2075c0f18422823b270c3de89b8811f005c047875b00f601fc03e811d1d1e3d4c0db411d802e023c07bc2dd0eb606c40d9816e811f1dc43ad807f00f201f47128e151ea2023c805865f1ea60b0c80b408f8ee201e403f807d1c4a3d4470a875b1f5a53548e481d7004e081c1ba82010322390438f8e33089a0ddc71e83191c1e16ec715830b129d005e3ad807f00f201f404780f7002e04740ea8e251c2a402ca2c941f03fa009c0849595054907562a4811d01ee023c3ad81d5189a1dc4477900b03fa2e120eac01701ee49ca08ec01701ee023c03d807900fa04740ec81d51c29047607b8017023907569398e10823b153c32c803f05ba047200bcb9b002d00961db8e32802f023c03c807f004a01f47128291052a385400b8185051a03dc3b8846327ea53c2012c025052a03dc99b402581ee023c62681d5004a4cda0eac1fd0a9207520f1c07900fa08041db8e2283ab))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb490a866d0eba1e04100801301b60854a1b801501c21bac49a8ea704aa1acc11e951508ce1e9c79a90e1214a456c08493d703ce16047cd8e53013e2cdc008942f169d038610086ed01b63c8c35480e10a86005490a801301ce4dac79394d111263e2423b84670cda08543ae90e10496456a073c66d286e0804a61869f25121e9c93a8f090d5e0eb2070c66d0dda036ca1b8061002a08047918215052a133200ac0db0dda00548f140db800e1bb4100866d0eba1e04354835f092e1274366800116b60174081871123c604f430880e104a22ee47ad915b20ae3cac6f080e7025e3be406d861d0c460b941228f3120d63a52081c2010dda48549798f2702063cac340829b094612c478e8de1087613ec06d894c85371bb43c0866d0eba1b345ad8e3b0536080437686a9094e3784366800106be48549798f2702063cac06d82411d6e1a74239849d04023cbc7b8829d13961b1a14ec3190d8a2a5a14dc6ed1ee20804009921525e63c9c0818f2b0cda530c34f8f1d0f4e13ec55a8b07185a0c1c78491810631040e36686ed242a19b434084ad094237849d294c31e3a541c71c894b0206272a082c10524f1004e009866d02de1bb490a8201042a50dc7918015052a530c78e8e7b2512541c79a926f1c720b747f692fb1e4e1edc27f8b04852b1bb4100869d052a3c9c2a48452852b1bb435494d111263e2436286ed14fa4384125c20106be03cc08281091ce6405474a40158dda0804336943700c237841258215242a1d743c0871119921c8407081890d8a00548708fab02120ac49eb84ef06e63a5415f83571ca604bc82c82a723de38e2009c6ed0026080490a849b092e0a54795829b0e3e025a14dc68104023cbc25184b119923c746f084f1006e036c79387b717490a5625484a11e5e332404b4293822e1ee41e4428f90d63f0c0be834d22d5031e5b98a9d0b41026e063809a82972e040a5941484fb379c379409b85ba02bc04d839d16860e841768b44849b0f8c37e91b307b1031e04d80af0742379c07f409b85ba02bc100839515da2ce46f38607013502be1d380c7067e02bc03e4221844209346438de718f61f045ff42658f72246c7ee81a0849f1ee40d0424d8f7231ea0eac1d5027108be3a88b6f05ee1de43964079881e01e441c422184421edc9f242298eba0b74376946501cd03deaaf928b021603da110c2dd05da1efc6f38aa90c0e24147b4894317f60edc5fe82170cca25dc5bb4207821e33b20ffc10f19d107f617b870b2a39078e0c88a2883af105418a8328839b1d4459d828d11421dc41f6818d0ef21cb42a1854d086607340b8817509a20756379869b099507363b883ed0ef606340b881cd01d21de44cd81390de507363be8779296d02963bc877106d61df416e80a4833f1784379408b8ef21dc41b5877d05ba099c5d5808b014b0f04a5b82aa81171dc4532877d17560c8c3bc836b04ce08e4052877b0ec6067c1fc840f06de0a745ed8863225a3f7464d817f0c5e022a0cfc3ed0ee21de41b5877d1756099c3bd8c73014a03a4643856b0476328464d8139033e083465393230cd2389c42a41bb97222b1c58b825918e506c66438b97159e096458e419f8ee202fc41c900d0792022e3b8819f041a04e45ef82170115067e82188551f864ea44fb84ea8203073456340e98e8a067c05c81e901d206c408088390c5e06ea0e6ca2903662afa0ddc2dd0ee24e4c3b880bf04fa50e43b882dd022206ec7b7923302a106ee3b8877d09d606ce088946b237a2dd48a588ba836306340ba81b10e8a15342a181b3033e07a40c6815505ba05c421984cb0f4a2dc450680a305b6471402a8b5908ce283a0d8c1b30f4a1d140cf815503d21de40d88b7103da079417b80ce836f1bcc46841b38e8a067c0aa8771031a1de43a780570de606a40b88175250223420d8c3130e5906a6328834081d3067c05c80e90ef21dc41b585e30e8a1df40c6874d017e06c43638e0714824b4c3de811117423dbc2e983230ace2b44734885302021c541f98457241606a20d8c169234503a63bc877106d606c42f1877d05ba2a3459c81190c5e431c02b845701d22d8a0d8c7710ef22b8402b862f0d8e1b6c70341a9817e18bc3638e0701334c8c42d88f3102223dc04c40b9833e02fc05c41a1832e4d8c1b040b98efa161c3b8874505ba1edc4eb91d5272237dc191805707e206a443d862f14d247b405c92d2833f1df43bc8745017e067c2c381a104ce47541f88a69041a06a49aa82dd0ee207743be8dc912363f7498b89d6835330d4465809683431edc0cfc771033e4f543bc877106d61df43a282dd034207745d58c73165e0c8c109933310b623a491b8ca10e22260c96d8e0714e506863b8877d02c5067e3bc877106d61df416e8763017e4f540ccc16303ba2eac6398b2f194e08e49998bd50cd2216c42a88f3264a16dc35b419196a22a320c6c0bf0ef21df411780010ee21df43bc818d13ae06420cacb030669064671a81a6831b1dc43be8779032209e4812818c832308e40c2418d8f7a069a091c36b17462a6c59c8b75042e2e0c021411f817e1de43be822f00021dc416e811f024606340cb89d7049a0aac812418d8efa1de4117818d023d05e63a7869b02f106363be82dd0ef21dc405f80010f72048e1b58769034e18fc091411f8efa10d43bc822f023e) (ReplayFast.packedGroup 6 0x11e47a48051009a5394260809081b7017c33780ad0eba008c05880da8183017c33780ad0eba0b748ac8758811b008c08480c100be003ca0e82dd1fda4b04312820d024a06a41108129020a15a404641298e56238411141098046030402f800f283a0b747f692c1041a02b43ae812502522394084412985ba455c2f180970ae23e0409782330b450496011805f001e0304a0e82dd1fda4b0410682010212178c085809681b70b748ab80da820b003c106878527222b444eb83cd0281036e4b8810527b103060f4805f001e02b4207936d0eba0f8c01182dd039e1c0c7dd8fa10eae0cec38892970c7608cc7f6893081771e140ca40ad91ee02b205cc6d1200502b63be82dd11ca0b74011877b0ef21df404b86250ec61e3c48c87850f721edc9c88ad113ae05046fb8e6318f5023e108834480bf017c047805f00462c7a047c5fd0215019e19087b70669008e04790490046017c0f4806705ba008c1088345185e02b4327877d082203043af8573163202e43af83b3242e24fc142802d071a1f4205cc5730ebe1df438f872710f219340a38337072502b6945808f8b0e008c8ea406780460f8c8c0805e804702b406d8023001e08a41f1918101721c6402b80670472023c10440b984521d7420780ad02d604944c180db0bc60b7405d80b90da204a205dc983015a036c114840f0eba05ac09285e305ba1c443128128817302b406d8229081e0f8c8c08023001e1d7416e91570472093405d80b8845308a4011800f041a02b42f182dd046a023e011800f015a178ca15869d011d08e63bc872b24da1bb4470834a8453036c4c181e90183003448d88b305ba03048f640239306036c1c2846f2856008c0d640db8bfa02b63ae82dd015a23f44af904d0c9e489c06d800f253e20b4a0940db870a036a0cac19527210826318800f041a1ea43ae80b9230206a205cc3e3081e4a5c05c87b529e218649ba41ad812e0b74094c11d1b92246c09491ec83530b7404b8234815b1d740d4873d023a47b405682dd13064d043688dc9123604a645980c18f0a37dc9699365272102b64c18785075e02b40d4808f8c4a1cfc106942b08ae1d7439e898305ba1c7c5458a250f0a023c34392d2815b23dc10491af0eba05540078129035a06a439e878505ba08a4a7a8eed018210ac0568f2e81830fb415384251e1e0b5c92e93031eda03046f581c50d522342114c3ed01721ed43288653226a2dc2094d1c507da0a3497e80b90252401a104c1a90eba08a41f1840f252e3eec30c894904123ec2114c2290d72003a114c1ad0472083416e81ad072a08a20d4c2dd0e2e1c440078625012e083434c81ad047a0e546e4891b1fba06a412741098c4a0b7439c810883530b7438c8717001e1a6434e87a70f4a1d7430f81a90172539c94084d2847b1c4431280970e2e003c34c81ad047351f479741ad840206b211ac8e504570b74114c2651b9108763b58950842b30e41eb8e648027246c7ee801283cf079c5f987bf18d9079e6f381e683ff044492241e786d61edc636418b85122faa0c1c3231cd1059604d8fc8827b0dac0d38239289a2e42097c05105ba4d7a084d391179a097a082cfed22ae160a008c5bd0cda003448d8fdd040200440b7820d0027410c12f4011802251943d3866d027a04140b7833314fa3e7c92085b920550046082866d02de004437685bd067e1e04084833314fa3fb48ab8583002604bc7cf818b02c904be3ae812f01764c7a0b2c33317823e7a009c5bd067e0414336816f0022455c90a86ed0f7604241d9833314fa1594006891b11661a543d383e924da4c6422b90e1042a1844251871f012e004c2c7808117b90426100800d12363f7410683b320862ec2082c71f012e1bb438c866d2986115c0c4816f020628143dd85bd0402003448d8fdd041a410c008875d1166456c71d856502120ecc2c7821d1759040e1139141001d039e523926c81c31bb4002400d874a1ee43db86950f0a08043be8dc90bc6059470383b3230209c43d48b23001a47541d480f681231c5ca16401b87c64e7c7dd840f12be02445da865703264cc400d40db92be224204fc75d1425001e00393a680cb001ca45403d800e1f0a00ac1ff1ac9004e2a48fed09e1004633686810f021aa4100835f242a1bb4009869500220054a61869f19921e9c375806528461abc04f8001258e4bcc1d682c91e023bc47828245087620bc41b888510fe1b9c4e584ad287a38bc714803d08b9027e33686ed002a1a7c3d380130d5e0b7400894c319920194a1186eb0d2a48543408201049201847f683ad059208ac7808ef11baa01345b58e29013e3c1439484f0813f13fc4a583bb185630b45df8bb680cb19b437680150d3e530c66487a7183d005637687810f2e1bb400a846708ee42943c0875d0cda08547d580110d3a291c11482712589005637687810eba19b42518f7100222a7c2338477214a29f40828065152e4b12008c6ed0cda1d743c089351d4e0954a8a91e308ce1e9c852915b0022128c253810521c2092444a838b183e08d2008c013126a3a9c233875d0cda09548ad90a50f4e1bb48f19515047a1acc3758695242a1e041008215286e43847d58f3502124f5c0f38b371f36027c0088015160e2cb451683b5163a060c57c401588ae080400a8e4904260d5200aca590f7e55440f68aa28027)) (q (ReplayFast.packedGroup 6 0x308c01581170016012464c8de50cd2334463e40478ee22b6416e877d00b62e843a28381008e0132015c7710ef6319416e877d00b61de41b58ad9174209645928323034e1d8c3a6808102864f2c7d19243287219a445888bb116a043443d8c9910c2217c63e802b06e20d0c05a8137041a05eca1f938081034b145928ba10646115c075820d1bfa07a4a1c40678f7a017202fc77125a501763b88c5700461dc43bc836b00221df43bd87630ea2326c1338bab18e60c8c2b3805d0786017c653866911ce2434488874311fe218c45c885f02ca164499983f9225a2cbc7bd83d91bca0e041408c87248e30b202fc7710ef631cc3be8bab04ce1de41b5875128be0aac083840f0e060f8c03c80e902f606c4597905123e64cca02ec7710efa2eac3bc836b04ce0b7403e877b18e6326c3b1874d17b606cc532805d28be0aac0f4810680bb0c8c6538669043a4f2c962885508ae05fc82187a52415013652b81ff18f90126052840f0399011e0aa80a480471dc45f08023017e0c8c3b8877906d61994008877d0ef61d8c3a2804715b22b1c55f856700920404552821d24c2215422c8343156a3d5c94340498ee22afc3bd8ac715b20c8c008874505ba012455a87cf03c6519a024c7710ef20dac332876324c5011e3b8877905320daa011c7710ef20dac33280110efa1dec3a282dd15362e1c5d08b910136085c36b884116fe008c3e7812280472e1c06e818680231df43bc877b0ee20b7408c8e0700220dac288802307e61b1c04d818280471dc43bd82dd02321df4008877906d6008c2888e070d8e06ec12c8b250bca2c3a011c0130ee21dec16e81190efa004428883230ef21d8c3a6871907da008c2f080eb0d8e11dc04d813d00922ba409c828101d20fe4207836f008e0cc2024c1e90025011e91a90da80471dec3b886c701360834009877d002214443bc836b1c0e0b7404c811880271dc496240118ef64d02007cde711ee001416e83e3081e4bf40f481ed2302003c8c191db06d6083c00887cb26da53bc1ca817502e225bc2b183dd16de4f540db821500ae0662008c40f001e460c1f180e8801f0f8c0f681e925fa379c47b800f0ea22dbc38182f70326033c013854d0a860a7c0c6817502e213443bc81d504f9003e1f1936d176a0d42006c03f0035001e0ee8bdb207e2992002c05f001a1d74023804d0022001c0708005098e12cc033866f011a053c4028bb8800f011c16e801311ca013402f800d041a003c23e84f9011a1c641f68081002202b4023875d0d0209440b786b908de1d4c8a284c70966522402480f31c42425c18994f10856000478f8f1900ba10e402080068027004405680230b7a004c312872522ee01dc89340138102013402382dd11ca004c6e44081815a0134023805f001a1e142f180810cde023410f8091075e1d7416e82f108e61d6409985a281230204008807706a50236054805e8103178c023805f001a025c9618067809a017c0068067001e11f41f680ad008e1d7404687530ce6012484b8313014253c2033c011009a011c02f800d0eba0b7410f8227000a12cc3498805067a4f0c0164011815a011c02f800d01020244008821f044e075c03385e3012e028618a8415082644d4228854d0925019e0068067008e0204048801103ae013410680a080cf011ca3e401185ba2bc402f800d0122003c1c280670102105489a85430a9a132c2f1828b0e7e0042033c06700bd0246040804d00be003402b83ed0e320244007909705b614840a540a18c4a08aa048c05f001a087c0408415009a015c04881b903d6542419491c48123017c006805700460244a1586970172028431d4091809a0834023809105ba08d2048c081082a23d42f1800d00be089c10f83ed0e32105420980ad009a011c04b941505ae42f42a6865509250206056804d001a008c08e81e922ee00fc16e82210f72065c08b80931c7e47b2033c46f001d004616e8010809b017c006805707da0a9c011840f00f21894026809700ce1d443a68779045e047c5b787030a8615341488487011a0b040f4817102ea05e47228081246237aa046c785001e067ca8a4067809a017c006840f00f20fb438c802326da39ac03f92d903b21d5454a83dd0206062450d404d801a07a406f404788221df40119177008e017a006c05f011a00340268023070a02b48758221023a0b743c287b923da4b4c187939080231e14515400d80be02341c2800d0022462431281ac80230834026800d0c4a06a4006805f004600442f58ada809b003402f808d070a02b43ae802307c6103c9b681cf1f75003602f808d0f0a0b7438f804d0402003448d87271d423f74106921f00ce2a5a026c05f011a0e14056875d00460b7402683e3081e4db40e7870307ba1d5c0fe809106a61c5c9268ea120b21a6c2b085268123103c056802322ed013602f80a90e3e1d9416e8af1015a01343da83f9011a017c04882dd0cde1c7c05c820d27220b743c287b704f202ec581885f10ae24846e492a302ca37ea026c08d00be0134011875d015a0b7433787171f021594a0484d5041a18f408e80db0441024602f804d0cde1c7c046875d015a3e042b287172812138c26a820d070a0b74011863508f215c411080f10b2e03040488561227a047431e80dba16a093a060d03913590136046805f0cde030406d8635255a) (q (ReplayFast.packedGroup 6 0xa40514053804602e4004800100d212ac2508d5b1a4e00dc13680d900d61f6c40490112a7a34ec0148d4904ba1bd4139402985f203bc1b3910505aa363c6848c431a1d008e05c8009000201a43d087a30f3e1aa401184ab094254bc6ad8d27006e09b406c806b0fba221402994bd093e361400f843700522f4c2c6845b09f213fc66e80e52352074486182d2805300a46c2875f0ec239e40cd910127ee3372029c0010046128401b80b90956349c0348d5b04da036403587dd0fd2002404780e500a634ec371835f224e493a047cd2700d2356c3ae87a30eb61e7c3b082db19ba4b145ec808f09f200ea029c2f918d1008e05c800100d21e843d1879f0046356c69384cf1afe09b406c803501b616a4087851d17a6361402980ac81b7008c000808d1a4d008e354802281731d6c3ae8cc70a86553c66384ab197a12dc65d80011962330c0348cb5017232cc06d82571d8d02e600482f9198e12ac0008cb1198602340ef80a5a1da4a02004c0a5001213046634009814a002435480690e8e1d1405c84a9096a13043678d7f1aee356c17d843904da036489087db111a122c29d90b71b1d03860348d512a7a34ca05cc0a50002130469340a580121aa400080690eb61d7c05c80a51a2a32c46938d1d1a4612dc01b8d1b01ba1f6c446914d0b521b0468882610d8d037603491e51a2902960048069014a32d466380dd04ae1b0465940dd814a331c25b8cbb001202e465e8069196a033c35486c1196654f441b889701b74cfc8a640a5817200243548069006a02946a88d7f04da036403587db202254f43608d32814b00d400480b90d5201a43a3874501b612dc6ad8d710d9e09b406c82e305f601ac05280ef0fb6363c446818f29a2361206dc035001202e406786a900d2133c06d8d4f04da036403587db202254f43608d30814b072c05240db80d210e406d80e104b60372070c0350d5201a403887db111a404405d80dd8d8234aa06dc439006a1aa413680d900d61f6c446933f0919033e35480691b1a330c6ab8d7b096e00d413680d91aea01ac21c87db111a40443608d39017707cc95d40b9801200042558d271b1a127404640a381463522052c53b00c9028e37a825c813301a406c80411aa210b42d6810f19cd019e1368a370075010603480d901a6333a004c7450f6a150431e800100d2002401b80231aee331c6ad8d271ae2036413682e301de42dc2b184f900d61f6c3ee87df111a22043f48885007633746c88d850876116c02085e3095235fc5ce923929a225ac0e381c30ed604c2020c0690f421e8c3cf8d8d0b1a2f4c0da8f6502d210d201bc099197601046584009896e00040348cc71ab6349c06c826d006a42dc55b806b09f2146c3ee8cdd0fd200ea000c0a5006e00241fc80a300021d743ad876115c2019c1e080ef0175019e3a2874b02ba0e4a01bc03701461b4400080690eba1e8c3ad875f0f3e1d840fc822d16c24844a6082f30d2a0c5c088806703c205d429f84ce801300dc08680a3000201a43ae87a30eb61d7c3cf8761001207e480c94cb045a0d3c6a68cb9005e0a9c9088cd304f65304089869503210026000815d001102a603480b88013028c03480a9001202e61348263196902a64268d2e801300244268cfc801300dc05186d1000201a40048d4d197235ac6f687db1012404405488bf0b1a05d46b640a98e8e1d1435486cf141612a469f8d6d05ee521407783511add0026051800102ea1b44267853f01de002201bc0a30eba1d6c57080a3000202e436681690d5201a46558ce719d6338c01b80a906be1d743ad8761045a0f041538425038902e6368875b06f602e205ac6a915c1028e00087a10f461e7c05a84ab014605a45e940a3816a12ac2548d8d021e16a4000875d0ec2028c23490ba814712ac2548d8d021e057468485af01de028c6c740b5800202d40ba84ce8183484411640b98e8e1d1448486ce816b1d743ad84c10de602d409b86a90eba1d84116800100d21e8c3cf8169018207e490894c105e60d7c85b8d7d1be202e2060c13701de1d143a5875b0ec2150c0048393078202ee0f291da8173362ca388cf2816b00040b48001016a057466f40b58eb61d7400086f3098205746828d01021e03bc68380a383a6476a050c0a102ba32b2050c75d0ec244e411680690f461d7c3cf85b3021e12346558893229e038c7c480a301f206ac657400181420002056c75d0ebe11142848480800300046ae80a580aa01a43ae87a30ebe1e7c3b0822d08d244fc240851b01450006034875d0eb61d7c0508d4b196e00dc0528d690de612ac26086a91abe35947e6800104c2395c3ed888d229a16a436340a984c20b84ac08e56814b01a46a5827b059502863b0875b175201a43d18e74813300dc01a8d1a80270014009409198820fca00ac15b0966131c0b38cfb1abe35942d98014811b1d743ad875f0ec20464363933f042e3104635406981da01a2040c6cf15c101a697f8745085d019e3ae875b00d1017e3ae875b1849017610c952c809b0d949e440498dfe29a2023c5a90e920e1c2fe816102ae0052015c7470da24e82011c75b0eba1bca009c75d0eb61d845f4401197b2001600283a48017002c002801280170b743b8800b03ba0b74150800b8ee21de41b580110efa1dec3a8802300ba017c0338c6517422b6412c8b25008e) (ReplayFast.packedGroup 6 0x225c16d803b997a53442489526806f008c3ad8009005209e401986a9000201a43d1879f1ace00dc69b87331a76009435f82db1a6644843ed888d20da124469a93e71a6100de011875b001200a413c8033006a1aa44de953c80671aa40048001196234446908a750e66347435f8d26805300a40198cb104c23442019c26d13c900a60348cb51a2a096c695402580461aa43ae875b004a0024034876104f200a468a87b717b100a635480291962344453a86bf1a3900a63ae875b0ec20042012c009000201a46608d371aaa34846b382610051004e01186a900120004034875b133609e400980250e66330469b8d211ace00a63d8953c804b1d6c3ae876100d2004468a402380120004034875d0eb61bcc5708cc71ab6362469d82610e6a09e2004c0690eba1e8c3ad879f0ec200243798ae12456008c69382d30021008e034875d0f461e7c3b081f90181002600486cd00461b0400940238012008c3608cc68047002401186c11afd008e01180090d52000403487a30f3e1b046c484cd00660b6c69393e7006a01646c2908520d9008e00480690d82356a004c00100d21e843ae87a30f3e1d840118d55004a07e4019834f045a353c2968ccf00124842012c02500d2008c65a875b1a2a09d413c402580d2008c000872f1aa9008e36886a90002008c01287330d9a35e4266802900670154a65402984f601a46b3875d0f461d6c3cf87611a4200d48a48d8127ce336416d82af14be2f62012c02304f600ca011c00119821ccc03487a10eba1e8c3cf876104ce09bc65881f929960d3c11680550a5a32a49088cbb00135304280869500bd0006034800100121b440148023099e009465a8cc3196201241378036804b00a400486d10046133c0008069004a355c68a8d4f04ea1a1401bc75d0eb61d7c5708adf157612749cd4025805200243688023099e1d743ad875f04f60094570849d0d8d00ce3ad8278804b0004011803701b2002413d806b0fb6404401486d1099e348c0128d8300661ad413989550dea09746a24033800200a469180090eba1d6c69c8ae10d5254f2012c0010052348c00480231aea1a1401b80d904f601ac3ee88850da2133c29f894b0876336c22e80e5052d008e01480010942008c17d8025198600ec0198d82807701a46ab8d230eba1e8c3af879f088a4f9c28494cd00de4dbc16d8cdb15a60202019c029004a330c0348d570002348c01a84a11af6002452486a900790096250802305f601a40298025007600cc02e90b701323562019c0010082002436884a1005242ac0128053006600d403281b5267e081a019c4a11a3a019401981b519c1010601d802500a6000400484a1008201740338d1d199600c403240678f3e01a43d182db0eba1d7c848875b0ec200d402c87dd0fd2019466a82af2126066c9f98ad3076a33b2032c75d0eb602d4524405d80020024034875d0eb6354468a8275006a02d48a4403b804a014c00080090942008c17d80290da201a43ae875b0ebe13e42af851b0d0601040df803b1aa2345413a80350a3a45242d48e070da6024201dc04104f600ec68e8ccb0a6e00c4032851d05c616b46928d18807700d402c87db0fba22043f4803b19aa292429b843d0d5226dc26d402580a60004034802509f2142428d8d1f1aa6019c66b4025804a039410140258eba1d7c848805300020024250802305f601a43d1875b0f3e1d8416d807127e62b4c0478d15199e339c60d802500ba0ed2047c00115a61e7c03487a305b61d743ad8761011e2f64665408f801209ec0008ad30eb6113a040c6f50eb61d7c3b0825d055e0ed43858ce480e30104034819b00de347c6a98cd704de4484829909280df1e843d180710159014e00084a100460bec3d087a300a632fc9f38509015a01bc038d11b0379014e0298543235a014c2508cbd000232c40348cb500121d743ad8ca900de066c84987eb206602d4a68406f996201a465a8ca9055e1e7c3d182db0eba1d7c848875b0ec24fcc56983b51955014e2508cbd087a14dc2a18001196201a465a802309f2146c654803b0fd61f9c819888129a2136c35486f505f61cb2024ccb10d0a32ea014c0290e8a21343da403d9ef20022014c4a900460bec85b402380121b443ae87470e8a1d6c0404009804613046638001096a00dc0348d5b1a4e01643ed888d00121ecc25484c11afe12d46bb84391b1e14ec24485bb1a12076c2a182fd0149008e2a180010eba1d6c0118d8d1a4612ac06786f2804702e4004800100d2008c0298029096e00dc01e804900de1f6c0388d151cae3442038c06900b2444c695406f80d21e8c3cf82d3111a404404780710eb609b406c80592a7a03843f18d311a5221448a6825d055201bc2d486f50f7a025c592408f80d234546888d1304c2282a038cd511a56353c21c825b017500f600080090172008c0298029096e00dc01e804981de435a01ec2f9096e01a43d1879f05a600f43ed80dd0f421d743ad879f0ec201c404d81d1217a2f6402492c480b309b4786403d896e223402c803d1a82350c6c387b31a8d016668e8d1b1b0e349201ec88d00b201a40fa808f1aa2353c21c914d007a16a42d980f319f20e0c3c6408f8eb609b406c82df055201ac3f1885125920c32014c0691ab6349c2678d7f04da036401a806b0fb62234404901129a254f46c28d3b299a)))) (q (q (ReplayFast.packedGroup 6 0x159c2c940998f7a028a037c06f01060262084c4dd15a1041e03380f10b41041607780d901fd040e304863a8203182427940ff8c4e088207cc62b044103de274822081e718cc11040f18c5e0882077c579044103b600e8adc81d7026c11b40e98eda059202dc20100b5039e04d8bbe81cb026ca0840e38136174a057c0af06d10386057837881bb1c6407392c280ab1f0402a40db890a1ed206cc64f0441033e568871f030903260509249012900160028cc4818b00145f04029800a00a2003c005000d0306002943881170014045407d800a01f205dc00502c502e600280fe80b7001402d40b7800a032205ac00514b102ce002844e815b001413b40a9800a47f2053c0052259029600285f28147001463940a1800a319204fc005182d02660028b7e812f00146164095800a308a048c00514ad023e0028a64811b001456c4081800a2cba03fc005164901ce0028c9a80e300145ed406f800a2bd2035c005175501a60028a9a80cf15cc1104065860a2dea030c6fb0441017e1f78639008d013e027822080bb099c26f8a7f056e1efc5478287155d01663d2886c80ab2fd43de8bf080030004167405380024f4a027c0010e79012600085d6808f000484f4041800225ea01ec0010ced00ee00094de806f0004a44403580024f72017c00125d500ae000906e804300047c04019803205dc00080190c0204ec94885750eae1d3c2b28b7d021a22dc1108abd005611b431a90eb1ed20e540b6891f064e4da458694b70996157c112802f0e26427c01091750746083416684d5006a18f480583f9006e06740d0811710b640f4474817d14a229544808a52806f088431f81e7203e0d2442d885511d2218401b8bc31586245c5c540378cca24049928b8e806b183c466885902a20d2480f402f98524b641b394f080430064300813b16fa2af4015822d07ee3fcc60c94b70ff500669f5802f25c20884078810d00321c6c389800504ee50e41e480ff15a205f47898a1510e5006600280ff003200dc97093eb08da03c4095803500421354017812d0c6a180c2cf8565021a0884378803b0c1e233442c83490ff2031201dc46d0c6a180c2cf874f0c7a2f1c21487b4803300dc9f5860311ee006201bc001006a18d4078812d27d600bcaa54035800218d47c692c4806700043d5402fa5c211b431a90eb0c06167c3a7875700fe4b12015c46d0c064c7475d80f7258900a641081a302fa0f2200cc47b0031009631882208047002c3e5401588b21a345794013813e000a000c01302e20002009c01301360004034875d0e8a1e8c3ad875f0ec21d2403b8211175207bc5468435216205cc0f4816702b628a492d81110d8e33c2009c00100d2352c0098d69002a130c2588d630e6635a40348d4b00021d743a387450eb62b8413386cf04de018468b4015802635a40348d4b00021d6c3af8d65002a1b1c046826302b2345a00ac0011ad21d743ad804715c1004e00a8000801307242d78e5e80030024000806900461aa40098025005232d469e8d2b1ace1c8a014c0250026008c3548009000201a43ae87a30f3e1d84019822d242207c40148d67005634dc491953a805701a46b3875b04f21ccc3b0879f00d21e8c3ae822d242207c400e82d708d244e435480730fb64044a9d802a80531d84009879f00d21e8c3ae8033045a48440f882d70eb6009413c80230d5200240008cc119661ccca9d8cc7106e1afc44b803a804b004c01186a900120004034875d0f461e7c3b0809b005208b416b8025005e32cc65b80a9198e00dc01a8457090605d42654037998e32eca9584bb27ce32f46618cbf087a0282017c7610f3e01a43d1875d045a484400e82d708d244e46b3827b04c234dc015cd3b0d5200ac69894910fb6223424886bf1a6500ae3ae875f0ec212949f394031a6634d404a906d026a225c0158ce2804b1d84009879f00d21e8c3ae8009005208b4908801d05ae11a489c80230d5200043af8d55196a34ac6b380a91ab600946a786ab27ce500c6a9809520da04d444b8ce700571f948ec40258d5201a435f899f1aa1004e00080690eba1d84009822d03f64164153913f00aa00946aa8cb5199e00bc6a74025804a004c0fd913f00aa1d743b0822d054e416400480010056098469b8ccd1a6200be2809230805700043b0801320b200940fd913f00aa00bc3ae822d054e008c004875b198232cc6548cbb015200da012c7610026416400081fb227e0154028802f0eba08b4153802300121d6c13c8025005633046548cbb0e6600de8928501198e2e6401ac6bf197900ae3ad875f0ec200ac66c8cef022600140c8402b8d521ccc0158d771a6229d435f8d7280571aa405387db0fba22343f48491224a337435f8cd4804b01a46aa8cb5199e353c05980a68027008c3548009000201a43ae87470e8a1e8c3ad875f0f3e00a413c80331aaa32d468a8d2b006a07cc01286cf0026356c15382db0056264c0d284970fb61b7c3429011062e2b1c6a7823f009e128c05b84811aae13e42f28926804b01a40198d15001234ac65a80350002359c6aa875b005209e401186a90ebe1b4401282a7224209040d287db0fba2234414821b0f6e0c8c35f8abf1aa2390c24889070ede159c220954080671d6c004802904f2008c354800100d21e8c3cf8033006e330465987332a7a331c41b80250d7e) (ReplayFast.packedGroup 6 0x24fc57e4005800a0064003400b8022019c01040058172002c1498013258a003c82487bd02be00141518079011a06140718ad0801f004c01f800b003500169c380048017005c005833f00b5002e9698023002e0f0c9c3833f0026001c00580c1000a054403f81af10b6215442e802511d223e443588b9001e02840148457002a1e9c01780c5242a009c0848184805f27ec92580ce802b001c01980470e2e0052011d2d3258a4e1c003800b013606bc060401b822e005e3de8013a5a24b14039801307c64e1c361802303ba02d41ca918100d6519c05180df0035004e020808f00e2001c96892c50d86002c0ee801307da026c0be81af1e664b8c822401380e21b0c0ee8325008202d4005808f00e6001c9688081002e2b441418013237a028c017817d1e663c4a017c02501b2041407780db0f6a30e4331802e8027005c56892d1000e01cc0388041011e1b0c00580b50026031404081dd064a22c445d886b117a00f442f9427004a515c1fc800f04021ed40518e0700d618f42b3804c802f001c968807300e2010404786c3016a004c06287170102077402788b1007a005a027c6c3008202d403992d1258a46f405880a2802702040ee80a90ff2216c42e88f9104a22e492591bd1fc22b4400980a2808301c400392c50c72013c06286c300820774040805f15a201f40c0404f800e0e14962403d90d615a40be828f013d00a6088810e804f03dc33780250d4a01a429593872071005e33780f70e1e009423785e10a560b7482c4015807a0312007c0d9001e0412009c0d900c1001e02787bd000d003e41e87b4800f4b140f48013000e4b4400782dd03ba013c053807d28d5004e96288f7002a0b7403e801504ce004c00a92c507da460403581ed00264b1400782dd002a07741928097000e4b4456880af018a015c051800b270e023c081945701b221543da806310c20fe40748184802b1ef40274013804e02e402787bd0052066c0078325000e025c053808125a2020c00b8ad1002600540624017812e00a40408083001e0a0c133801701c900a60078325000e002c962804f048e1ef406080ad01162b4413380e510b6215447c886b284e0fe4a8887b503d6046406c40278132013a003c04f001a02649c3800f01720c940138007048e0304056919f01162b42003c0b9004e4b141f6804f001e0b741e187bd018227dc8c088cd00d62164133807d159a411c82180c5021a0834a2d8006804f003c96283c301e200a41f6805300ce03c430181070b3e1194013806e8053019c078800f01720c9402782dd0f7a180c2cf845708e601f4014404f80e64b1405b80bb00ae003c16e8197064a022c5688095017a061433480c901260244050804f09ae15a47f1811d0c7a4a2c151404f8e320b740cb8ad1009e0364002928b01660a8a048c0570cd20324049871905ba065c19285670ed60874473885511fe436402d804f28ae0242064c00d131e03c405087d5012102f604a92c5016e02ec02b8719001e0b740cb832507da022c568866d00b602f4006898f01e22ccc050809109ae15ac0be91930c2a0a044668ae910b2475a05ec2dd016e02ec02d92c50e561de402b8719001e065c1f6808b15a20f0c0499181054602f405085671d4e49b4106900f08ae410c394885310aa02447e180f326724d9c06440bd816e037405dc00f05ba065c0458ad1018a023437080ea816f022c568800f05ba065c03f80e70119004e00582dd0cde1c4483b8012801f003c14940b381c6023204dc025008101eea778ec480df03e49d680fe802b086422c83470e82217445c801480374b14045801a80d3009407b8524807f00fc53592c4807f1ef405d403d83022b42014c1dd018a02a404580ec804f03ec34580cb2369004601383391f4207ec99694d6801b17d4008877f093a003423981c0801b0404008803d0f1204b47e7803f0216043406c871f001a01ba008c03d021a042c01f81850052031457086650d86042c062810100221a24476885f00dd00a6085803d021a17d401f81010ae211cc05e90610f4a03c405c8029001a01a41068ea301aa48f2034c349068e026c1918068805301ec00c866f28b64a8482b8fed0226437a006c03d021a042c01f801910b24b14056824701820034041802880df031405680b9043201bc1a387bd06460a8a037c0c501520774986806a807b17d48c8803f003215c479c927d0216115c6b080c5020202dc08f8011045a00f4570868f1c3623b405680c1017202cc5c4806e823f042c361403d8bea464423a81010ae212749298fb7029200f205bc5f5231e03c408585711e72464422b8d61018a00fc08086d1094a1bcc41a814d0292535c16e871f258a00445688fbb016e1a3c14980ad028a02e2085c5710bee1dd408589411fce4644252815d0bb9042e0b4946c82033aec96285f9021503b632e8ad0813f3c4c568408b91ee4b12031c7292279001e0318153011e2b44039809f00d601c404b81dd0e3201f400383f9007e015c04580f129de1ed40be84d70202094c762921b17923972003c3ed02a6018c38c811f0502001c1068ae9003a03b45b994a6800f001c0788056823f023c0a98ad100c607740388325012e00fc02b80a3232603c204fc7c1013d04763349123250504668ed8329030a436456840bb81760232089c5491375003e00792c4821f)) (q (ReplayFast.packedGroup 5 0xf603d8058803700bc16e80270082099c01a80650da2006c01e8b9f04fe012c08d401b80360434032804104ce1f0402e80bf04260d2442d88e9009e010c026c04b0099006e0208267001a0b740138055005e02fc10982dd006a019401480110b4e42b42d0857508ae041c368800d109618fc002801b062201740314005817e3acc02f8089000a01d2020cb95008101ae3e082c6808f099c3de87bf008d00860108c928077012c01d402180420aea00dc021003501a601093ae80270084009405580420152002c31b0009019e156800480cb1f640024063804209aa030cac50009017e802800480bb2414002405b8c52001202cd00b0009015e4f3800480a71e44002405180423012027c021181901360108c1080971bbc002404980422dea023c021155501163c9800480830084580403f80422de201ec021181100ee3b98004806f008418c822d1d5d00d61db80048057001430089e7000a180400885a70b42396401784a51caa0edc01585b30b5a391c0448e5a8057001401080190c0200442d0874f0ea61d5c2d384750dde00d4001802f076e00dc72884bf1b4a396400685852a6e23143f08a711ec200ac7254037a41e4b340fb8048806b001430080110b4e12fc6d280d30062129472a8e590b0a00bc0ae806d1c8e1f842d9953880670084270402fa4ce001200ec0050c0a004438c847b018e007410f83e70fad00a63028004804f00848be4007800e21f2012c91f0009008e010809d031500866f38004803f181c002401b860e0192008c00513ce00147b4800502ee18dc09d8011157a18d475d894301e200341ca87910036166425284bf24fa00dc91d815d0c920174002822d02760c6415a80c314e2021c7568e1701fa36e200dc0050f2218d44a1863702e2005e0068169277a005a009c59500f642e47624011800a05dc55e89430c6e18d43d487a50276004c3c880110eae166400d8f6d00ee4bfc180401b801a005e002813b24764a0401a84ca802700140bb8ebb157a18dc31a800d0f521e9409d87990e9e004c2ce84bf0fee44e44874011800a004400986350f521e9409d8177002e243c00282310ee2008200bc0050f4a1ea4009813b0c6a005c3a887950d36243a00bc0050026279c00287910659004e2cf882b0b464af40088013000a005421f87a90f4a04ec28182db02ee283a00acabd0009004e0028f690026168c0b680050b462af426987910075004e41585a3085a00142cf87a510564af400887a915d204ec102805880230014006813b003e48243d287a9128611d42d1804500a2012c02c82d905d6442406693b0801f1d5c996902b07bd001e30185751e92) (q (ReplayFast.packedGroup 4 0xce41f38025005e1b44005800f0416167c2d0866308ae04340138017008d0056006800525ae0072006c0150019004e3de803e801b0b7401380250c06006c0198047042e0034581805b0cca0082006c7bd0f7e4d8c02280508013006c02440038486013a000c01b007652dc232800d130a00a40838019022611d400885a10aee1d3c002802d03e20a9c02080370ea6161402b8061002600f425b80430786106c09083e701560a443d9800b00021cb40cd852f00aa000c6d38d9d1bb603446e940039b62161400480030056368c6cf8da101ae0724475400980b203d402f880b10263ffc46f8115007236640048d9a80bf072407a9485024e04fa02ccdad1b5e03446c940559c5a4f3c03687db0fba20ec3f48fff010a000c08a80f51c163834172904e805f0bfc0174053817e261a027c0bf2645011605f8f3680872594017404182ba00ba01bc171005d00d6029802e80630114017402982d200ba00dc035005d005e0708032800b00bc03280290022005c00284a502d2169a00bc02f0052004425f8a5a800b00bc032804b0032014c0148005096e4da400b4005805e1614020801b00d2212c01482dd002a08b45428eb1014a23143f08eab1b7200640328011001a00d4265803724261194779806d0b5a00c40028e1713ba1692020c7bd0035) (ReplayFast.packedGroup 2 0x16e8003007601ac16e800080070004003804d000e000402587bd00a1000602e80330002000c00d8067000a1f040044003804e011c33286d7042e000c11d82170b16014c4788868800f007c02b400580361efc009400180460194018800500024da2002c00d0062004400a82dd006a0014003801b0522)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35454 : (runProg 6 (evenMask 217) (s35454,get4 s35454 0) p35454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h64 h69 h76 h80 h84 h100 h112 h119 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u55 := (R u119 Z2825 119)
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
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35454 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R (R Z4662 u112 112) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1575 u63 63),Z5630,(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u100 Z2282 100),Z6895,(R u100 Z2282 100),(R u100 Z2282 100)⟩⟩,⟨⟨Z247,Z3620,Z247,Z247⟩,⟨Z1023,(R Z5078 u84 84),Z1023,Z1023⟩,⟨Z1763,Z5826,Z1763,Z1763⟩,⟨Z2560,Z7290,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z424 65),Z3806,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1183,(R Z5244 u120 120),Z1183,Z1183⟩,⟨Z1937,Z6206,Z1937,Z1937⟩,⟨(R u119 Z2748 119),Z7689,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨Z621,Z4283,Z621,Z621⟩,⟨Z1381,Z5464,Z1381,Z1381⟩,⟨(R u121 Z2128 121),Z6654,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3454,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R (R Z4914 u84 84) u112 112),Z899,Z899⟩,⟨(R u127 Z1598 127),(R (R Z5735 u112 112) u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2336,Z6965,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z302 7),Z3671,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1073 u69 69),(R Z5109 u84 84),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u100 Z1845 100),(R Z5860 u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2608,Z7496,Z2608,Z2608⟩⟩,⟨⟨Z476,Z3864,Z476,Z476⟩,⟨Z1235,(R Z5294 u112 112),Z1235,Z1235⟩,⟨Z1968,Z6382,Z1968,Z1968⟩,⟨(R u119 Z2863 119),Z7751,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4371,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1403,(R Z5492 u112 112),Z1403,Z1403⟩,⟨Z2185,Z6736,Z2185,Z2185⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z941,Z5012,Z941,Z941⟩,⟨(R u1 Z1675 1),(R Z5768 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2405,Z7024,Z2405,Z2405⟩⟩,⟨⟨(R u71 Z322 71),Z3725,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R (R Z5158 u84 84) u112 112),Z1108,Z1108⟩,⟨(R u100 Z1861 100),Z6010,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u119 Z2646 119),Z7576,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4131 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1302,(R Z5345 u112 112),Z1302,Z1302⟩,⟨(R u71 Z2012 71),Z6462,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z7849,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4458 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1442 u84 84),(R Z5552 u112 112),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2220,Z6804,Z2220,Z2220⟩,(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3572,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z5049,Z976,Z976⟩,⟨(R Z1738 u36 36),(R Z5798 u112 112),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u64 Z2471 64),Z7204,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3763,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1135 7),(R (R Z5184 u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1899,Z6114,Z1899,Z1899⟩,⟨Z2679,Z7602,Z2679,Z2679⟩⟩,⟨⟨(R u76 Z580 76),Z4190,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1343,(R Z5405 u120 120),Z1343,Z1343⟩,⟨(R u100 Z2069 100),Z6546,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4583,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R Z1499 u125 125),(R Z5601 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2241,Z6846,Z2241,Z2241⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3422,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z4679,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1580,(R (R Z5635 u112 112) u120 120),Z1580,Z1580⟩,⟨Z2295,Z6899,Z2295,Z2295⟩⟩,⟨⟨Z270,Z3637,Z270,Z270⟩,⟨Z1049,(R Z5083 u84 84),Z1049,Z1049⟩,⟨(R Z1787 u36 36),(R Z5838 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7326,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z431 65),Z3830,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,Z5268,Z1197,Z1197⟩,⟨Z1951,Z6226,Z1951,Z1951⟩,⟨(R u119 Z2758 119),Z7695,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z632,(R Z4302 u120 120),Z632,Z632⟩,⟨Z1388,(R Z5474 u112 112),Z1388,Z1388⟩,⟨Z2140,Z6682,Z2140,Z2140⟩,(R u64 Z3089 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z910,(R Z4919 u84 84),Z910,Z910⟩,⟨(R u80 Z1635 80),Z5745,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2345 u125 125),Z6982,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z3690,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R Z5119 u84 84),Z1077,Z1077⟩,⟨(R u100 Z1849 100),Z5954,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2613,Z7512,Z2613,Z2613⟩⟩,⟨⟨(R u76 Z480 76),Z3881,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1248 57),Z5301,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1973,Z6402,Z1973,Z1973⟩,⟨(R u127 (R u119 Z2868 119) 127),Z7760,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨(R u80 Z680 80),Z4415,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1412,Z5504,Z1412,Z1412⟩,⟨Z2189,Z6750,Z2189,Z2189⟩,(R u126 Z3209 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,(R Z5022 u112 112),Z958,Z958⟩,⟨(R u65 Z1695 65),(R Z5772 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2425 u63 63),Z7085,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z330 71),Z3733,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1115,(R (R Z5165 u84 84) u112 112),Z1115,Z1115⟩,⟨(R u100 Z1865 100),Z6030,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u119 Z2656 119),Z7583,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4147 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5373,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6486,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z723 7),Z4531,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5560,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2226,Z6813,Z2226,Z2226⟩,Z3321⟩⟩,⟨⟨⟨Z141,Z3585,Z141,Z141⟩,⟨Z980,(R Z5059 u84 84),Z980,Z980⟩,⟨Z1743,(R Z5804 u120 120),Z1743,Z1743⟩,⟨(R u57 Z2518 57),Z7224,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z366 71),Z3780,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),Z5198,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1905,Z6130,Z1905,Z1905⟩,⟨(R Z2691 u36 36),Z7625,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4227 u112 112),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1352,(R Z5412 u120 120),Z1352,Z1352⟩,⟨(R u57 Z2089 57),Z6562,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z4610 u120 120),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u126 Z1536 126),(R Z5610 u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2248,Z6878,Z2248,Z2248⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3428,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z4687,Z873,Z873⟩,⟨(R u127 Z1586 127),(R Z5644 u120 120),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6920,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z291,Z3645,Z291,Z291⟩,⟨Z1054,(R Z5092 u84 84),Z1054,Z1054⟩,⟨Z1791,(R Z5843 u112 112),Z1791,Z1791⟩,⟨Z2589,Z7356,Z2589,Z2589⟩⟩,⟨⟨Z459,Z3839,Z459,Z459⟩,⟨Z1207,(R Z5278 u112 112),Z1207,Z1207⟩,⟨Z1955,Z6350,Z1955,Z1955⟩,⟨(R u126 Z2803 126),Z7738,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z646 u69 69),Z4319,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1392,Z5479,Z1392,Z1392⟩,⟨(R (R Z2159 u46 46) u58 58),Z6713,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3106⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z914 u84 84),(R Z4959 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u80 Z1646 80),Z5755,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u126 Z2382 126),Z6994,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z312 7),Z3707,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5124 u84 84) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u100 Z1853 100),Z5974,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2633,Z7518,Z2633,Z2633⟩⟩,⟨⟨Z484,Z4086,Z484,Z484⟩,⟨(R u121 Z1271 121),Z5314,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1981 7),Z6418,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u64 Z2896 64),Z7766,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z686,Z4434,Z686,Z686⟩,⟨Z1424,(R Z5518 u120 120),Z1424,Z1424⟩,⟨Z2197,Z6757,Z2197,Z2197⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R Z5036 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u65 Z1703 65),(R Z5780 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2441 127),Z7123,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z334,Z3739,Z334,Z334⟩,⟨Z1123,(R (R Z5172 u84 84) u112 112),Z1123,Z1123⟩,⟨(R u100 Z1869 100),Z6062,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2666,Z7588,Z2666,Z2666⟩⟩,⟨⟨Z535,(R (R Z4162 u84 84) u112 112),Z535,Z535⟩,⟨Z1328,(R Z5383 u112 112),Z1328,Z1328⟩,⟨Z2030,Z6506,Z2030,Z2030⟩,(R u121 Z2957 121)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4554,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1484,(R Z5570 u112 112),Z1484,Z1484⟩,⟨Z2233,Z6823,Z2233,Z2233⟩,Z3326⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3594,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z984,(R Z5064 u84 84),Z984,Z984⟩,⟨(R u100 Z1751 100),Z5812,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2541 121),Z7254,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3786,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5215 u112 112),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R Z1920 u69 69),Z6154,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u100 Z2706 100),Z7633,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4242 u120 120),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1365,(R Z5424 u112 112),Z1365,Z1365⟩,⟨(R u121 Z2112 121),Z6594,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z811,(R Z4623 u112 112),Z811,Z811⟩,⟨(R u126 Z1544 126),(R Z5618 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6887,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,Z4715,Z882,Z882⟩,⟨(R u127 Z1592 127),Z5708,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2325,Z6953,Z2325,Z2325⟩⟩,⟨⟨(R Z295 u69 69),Z3661,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1064,(R Z5097 u84 84),Z1064,Z1064⟩,⟨(R u100 Z1796 100),(R Z5848 u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2599,Z7393,Z2599,Z2599⟩⟩,⟨⟨(R u76 Z469 76),Z3858,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5285 u112 112),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z1960,Z6366,Z1960,Z1960⟩,⟨(R u126 Z2816 126),Z7744,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z651 u69 69),(R Z4343 u112 112),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1396,(R Z5488 u112 112),Z1396,Z1396⟩,⟨Z2167,Z6726,Z2167,Z2167⟩,(R Z3120 u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3512,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,(R Z4972 u112 112),Z926,Z926⟩,⟨(R u1 Z1663 1),(R Z5761 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2394 126),Z6999,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3713,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R (R Z5150 u84 84) u112 112),Z1103,Z1103⟩,⟨(R u100 Z1857 100),Z5994,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u119 Z2640 119),Z7557,(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨Z509,(R Z4122 u84 84),Z509,Z509⟩,⟨(R u121 Z1279 121),Z5325,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1992 7),Z6434,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z7827,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4443 u112 112),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u76 Z1432 76),Z5542,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2206,Z6795,Z2206,Z2206⟩,(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3566,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z972,Z5042,Z972,Z972⟩,⟨Z1729,Z5790,Z1729,Z1729⟩,⟨(R Z2449 u112 112),Z7163,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u7 Z340 7),Z3753,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1127,(R (R Z5176 u84 84) u112 112),Z1127,Z1127⟩,⟨Z1893,Z6082,Z1893,Z1893⟩,⟨Z2671,Z7592,Z2671,Z2671⟩⟩,⟨⟨(R u76 Z575 76),(R Z4170 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1338,(R Z5397 u112 112),Z1338,Z1338⟩,⟨(R Z2052 u36 36),Z6522,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z746 71),(R Z4563 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1495 u125 125),Z5582,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2237,Z6835,Z2237,Z2237⟩,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3609,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z988,(R (R Z5070 u84 84) u120 120),Z988,Z988⟩,⟨Z1755,(R Z5819 u112 112),Z1755,Z1755⟩,⟨(R u121 Z2548 121),Z7269,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3800,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z5233,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1924,Z6190,Z1924,Z1924⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7650,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u76 Z596 76),Z4263,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1375,(R Z5436 u112 112),Z1375,Z1375⟩,⟨(R u121 Z2121 121),Z6634,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u65 Z840 65),(R Z4651 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,(R Z5625 u112 112),Z1553,Z1553⟩,⟨(R u76 Z2272 76),Z6891,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3415,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z4663 u112 112) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1577 u63 63),(R Z5632 u112 112),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6896,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩⟩,⟨⟨Z267,Z3632,Z267,Z267⟩,⟨Z1032,(R Z5079 u84 84),Z1032,Z1032⟩,⟨Z1765,Z5830,Z1765,Z1765⟩,⟨Z2570,Z7308,Z2570,Z2570⟩⟩,⟨⟨(R u65 Z427 65),Z3808,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1189,Z5245,Z1189,Z1189⟩,⟨(R (R Z1948 u46 46) u54 54),Z6214,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u119 Z2749 119),Z7690,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨Z625,(R Z4286 u112 112),Z625,Z625⟩,⟨Z1384,(R Z5466 u112 112),Z1384,Z1384⟩,⟨Z2131,Z6658,Z2131,Z2131⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3455,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R Z4915 u84 84),Z907,Z907⟩,⟨Z1600,(R Z5736 u112 112),Z1600,Z1600⟩,⟨Z2339,Z6972,Z2339,Z2339⟩⟩,⟨⟨(R u7 Z303 7),Z3675,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1074 u69 69),(R (R Z5112 u84 84) u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u100 Z1846 100),Z5864,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2610,Z7497,Z2610,Z2610⟩⟩,⟨⟨(R u76 Z477 76),Z3866,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1239 57),(R (R Z5295 u112 112) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1969,Z6386,Z1969,Z1969⟩,⟨(R u119 Z2864 119),Z7752,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4391,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1405,Z5497,Z1405,Z1405⟩,⟨Z2186,Z6737,Z2186,Z2186⟩,(R u126 Z3206 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z942,(R Z5014 u112 112),Z942,Z942⟩,⟨(R u65 Z1689 65),(R Z5769 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2408,Z7025,Z2408,Z2408⟩⟩,⟨⟨(R u71 Z327 71),Z3727,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1109,(R Z5159 u84 84),Z1109,Z1109⟩,⟨(R u100 Z1862 100),Z6014,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2649,Z7578,Z2649,Z2649⟩⟩,⟨⟨(R Z518 u12 12),(R Z4138 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5349 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6466,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z719 7),(R Z4459 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1447,Z5553,Z1447,Z1447⟩,⟨Z2222,Z6807,Z2222,Z2222⟩,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3574,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z5052,Z977,Z977⟩,⟨(R u100 Z1739 100),(R (R Z5799 u112 112) u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2507,Z7212,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z363 71),Z3775,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z5185 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1900,Z6118,Z1900,Z1900⟩,⟨Z2681,Z7603,Z2681,Z2681⟩⟩,⟨⟨(R u76 Z581 76),Z4203,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1346,Z5406,Z1346,Z1346⟩,⟨(R (R Z2080 u112 112) u120 120),Z6550,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3018⟩,⟨⟨(R u80 Z787 80),(R Z4594 u112 112),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u126 Z1530 126),(R Z5605 u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3424,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R Z4682 u120 120),Z859,Z859⟩,⟨Z1581,(R Z5636 u112 112),Z1581,Z1581⟩,⟨Z2310,Z6904,Z2310,Z2310⟩⟩,⟨⟨Z287,Z3641,Z287,Z287⟩,⟨Z1050,(R (R Z5085 u84 84) u120 120),Z1050,Z1050⟩,⟨(R Z1788 u36 36),(R Z5839 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2584 u58 58),Z7330,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z436,Z3833,Z436,Z436⟩,⟨Z1200,(R Z5270 u112 112),Z1200,Z1200⟩,⟨Z1952,Z6254,Z1952,Z1952⟩,⟨(R u119 Z2761 119),Z7715,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z635,(R Z4303 u120 120),Z635,Z635⟩,⟨Z1389,Z5475,Z1389,Z1389⟩,⟨Z2145,Z6690,Z2145,Z2145⟩,(R u64 Z3090 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3495,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z911 u84 84),Z4931,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1637,Z5748,Z1637,Z1637⟩,⟨(R Z2346 u125 125),Z6986,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z3691,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,(R (R Z5120 u84 84) u112 112),Z1079,Z1079⟩,⟨(R u100 Z1850 100),Z5958,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2616,Z7515,Z2616,Z2616⟩⟩,⟨⟨(R u76 Z481 76),(R Z3903 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1265 121),Z5305,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1975,Z6406,Z1975,Z1975⟩,⟨(R u127 (R u119 Z2869 119) 127),Z7761,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨Z683,Z4427,Z683,Z683⟩,⟨(R Z1419 u12 12),(R Z5506 u120 120),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2191,Z6751,Z2191,Z2191⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3534,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,Z5027,Z961,Z961⟩,⟨(R u65 Z1698 65),Z5774,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2426 u63 63),Z7090,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z331 71),Z3735,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1118,(R Z5166 u84 84),Z1118,Z1118⟩,⟨(R u100 Z1866 100),Z6046,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u119 Z2657 119),Z7584,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4150 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1316,(R Z5375 u112 112),Z1316,Z1316⟩,⟨(R u71 Z2021 71),Z6494,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z725 7),Z4539,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5566 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2228,Z6814,Z2228,Z2228⟩,Z3322⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3589,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z981,(R Z5060 u84 84),Z981,Z981⟩,⟨Z1746,Z5805,Z1746,Z1746⟩,⟨(R u57 Z2522 57),Z7225,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z367 71),Z3782,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z5199,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1908,Z6138,Z1908,Z1908⟩,⟨Z2694,Z7627,Z2694,Z2694⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4230,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1358,Z5413,Z1358,Z1358⟩,⟨(R u57 Z2095 57),Z6570,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u80 Z798 80),(R Z4611 u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u126 Z1539 126),(R Z5614 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2254,Z6879,Z2254,Z2254⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3430,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,(R Z4698 u120 120),Z875,Z875⟩,⟨(R u127 Z1588 127),Z5645,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6922,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z292,Z3647,Z292,Z292⟩,⟨Z1056,(R Z5093 u84 84),Z1056,Z1056⟩,⟨(R u100 Z1792 100),(R (R Z5844 u112 112) u120 120),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2590,Z7359,Z2590,Z2590⟩⟩,⟨⟨(R Z461 u12 12),Z3840,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1210,Z5279,Z1210,Z1210⟩,⟨Z1956,Z6354,Z1956,Z1956⟩,⟨(R u126 Z2806 126),Z7739,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z647 u69 69),Z4334,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1393,(R Z5481 u112 112),Z1393,Z1393⟩,⟨(R (R Z2161 u46 46) u58 58),Z6714,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3117⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,(R Z4963 u120 120),Z915,Z915⟩,⟨(R u80 Z1649 80),Z5757,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 Z2384 126),Z6995,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z314 7),Z3708,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5125 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u100 Z1854 100),Z5978,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2635 u55 55),Z7519,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨Z486,(R Z4095 u112 112),Z486,Z486⟩,⟨(R u121 Z1274 121),Z5317,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1984 7),Z6422,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2897,Z7779,Z2897,Z2897⟩⟩,⟨⟨Z687,Z4435,Z687,Z687⟩,⟨(R u76 Z1426 76),Z5519,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2198,Z6760,Z2198,Z2198⟩,(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3551,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z968 u84 84),(R Z5037 u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u65 Z1704 65),Z5781,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2443 127),Z7135,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z335 7),Z3741,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1124,(R (R Z5173 u84 84) u112 112),Z1124,Z1124⟩,⟨(R u100 Z1870 100),Z6066,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2667,Z7589,Z2667,Z2667⟩⟩,⟨⟨Z545,(R (R Z4163 u84 84) u112 112),Z545,Z545⟩,⟨Z1331,Z5384,Z1331,Z1331⟩,⟨Z2032,Z6510,Z2032,Z2032⟩,(R u121 Z2961 121)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4555,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1485,Z5575,Z1485,Z1485⟩,⟨Z2234,Z6826,Z2234,Z2234⟩,Z3328⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3595,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z985,(R Z5065 u84 84),Z985,Z985⟩,⟨(R u100 Z1752 100),(R Z5814 u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2542 121),Z7255,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z387,Z3789,Z387,Z387⟩,⟨(R u71 Z1167 71),Z5216,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1921 u69 69),Z6158,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7637,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4243 u120 120),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1369,(R Z5428 u120 120),Z1369,Z1369⟩,⟨(R u121 Z2115 121),Z6602,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u1 Z814 1),(R Z4639 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1545 126),Z5620,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6888,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z885,(R Z4722 u120 120),Z885,Z885⟩,⟨(R u127 Z1594 127),Z5715,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2330,Z6957,Z2330,Z2330⟩⟩,⟨⟨(R Z296 u69 69),Z3663,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1067,(R Z5100 u84 84),Z1067,Z1067⟩,⟨(R u100 Z1797 100),(R (R Z5850 u112 112) u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2602,Z7490,Z2602,Z2602⟩⟩,⟨⟨(R u76 Z470 76),Z3859,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5286,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1963,Z6370,Z1963,Z1963⟩,⟨(R u126 Z2818 126),Z7745,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z652,(R Z4358 u120 120),Z652,Z652⟩,⟨Z1398,(R Z5489 u112 112),Z1398,Z1398⟩,⟨Z2171,Z6727,Z2171,Z2171⟩,Z3121⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,(R Z4984 u112 112),Z932,Z932⟩,⟨(R u1 Z1666 1),Z5762,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2396 u112 112),Z7003,(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨(R u71 Z319 71),Z3715,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R Z5151 u84 84),Z1105,Z1105⟩,⟨(R u100 Z1858 100),Z5998,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2643,Z7561,Z2643,Z2643⟩⟩,⟨⟨Z512,(R Z4123 u84 84),Z512,Z512⟩,⟨(R u121 Z1280 121),Z5327,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1995 7),Z6442,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z7838,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z696,Z4446,Z696,Z696⟩,⟨Z1433,(R Z5544 u112 112),Z1433,Z1433⟩,⟨Z2207,Z6796,Z2207,Z2207⟩,(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3568,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,Z5043,Z973,Z973⟩,⟨(R Z1734 u36 36),(R Z5793 u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2459,Z7164,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z341 7),Z3754,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1128,(R Z5178 u84 84),Z1128,Z1128⟩,⟨Z1894,Z6086,Z1894,Z1894⟩,⟨Z2673,Z7593,Z2673,Z2673⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z4178 u84 84) u120 120),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1339,(R Z5399 u112 112),Z1339,Z1339⟩,⟨(R Z2053 u36 36),Z6526,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z748 71),Z4566,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1496 u125 125),(R Z5584 u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2238,Z6836,Z2238,Z2238⟩,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3610,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z989,(R Z5071 u84 84),Z989,Z989⟩,⟨Z1756,(R (R Z5820 u112 112) u120 120),Z1756,Z1756⟩,⟨(R u121 Z2550 121),Z7275,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3801,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5238,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z1925,Z6194,Z1925,Z1925⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7674,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z599,Z4274,Z599,Z599⟩,⟨Z1376,(R Z5440 u120 120),Z1376,Z1376⟩,⟨(R u121 Z2123 121),Z6638,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u65 Z843 65),(R Z4654 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1554,Z5626,Z1554,Z1554⟩,⟨(R u100 Z2276 100),Z6892,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z4666 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1578 u63 63),(R Z5633 u112 112),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u76 Z2284 76),Z6897,(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨Z268,Z3633,Z268,Z268⟩,⟨Z1044,(R (R Z5081 u84 84) u112 112),Z1044,Z1044⟩,⟨Z1779,Z5833,Z1779,Z1779⟩,⟨Z2576,Z7320,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z428 65),Z3809,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1193,(R Z5265 u120 120),Z1193,Z1193⟩,⟨(R (R Z1949 u46 46) u54 54),Z6218,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2755,Z7691,Z2755,Z2755⟩⟩,⟨⟨Z628,(R Z4287 u112 112),Z628,Z628⟩,⟨Z1385,(R Z5470 u120 120),Z1385,Z1385⟩,⟨Z2136,Z6666,Z2136,Z2136⟩,Z3071⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3456,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,(R Z4916 u84 84),Z908,Z908⟩,⟨Z1606,Z5741,Z1606,Z1606⟩,⟨(R Z2342 u125 125),Z6976,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z3677,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1075 u69 69),(R Z5113 u84 84),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u100 Z1847 100),(R Z5866 u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2611,Z7499,Z2611,Z2611⟩⟩,⟨⟨(R u76 Z478 76),Z3868,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1242 57),(R Z5296 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1971,Z6390,Z1971,Z1971⟩,⟨(R u127 (R u119 Z2865 119) 127),Z7754,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4394 u112 112),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1407,(R Z5500 u120 120),Z1407,Z1407⟩,⟨Z2187,Z6743,Z2187,Z2187⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3530,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,Z5019,Z943,Z943⟩,⟨(R u65 Z1692 65),(R Z5770 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2422 u63 63),Z7032,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨(R u71 Z328 71),Z3729,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1112,(R (R Z5162 u84 84) u120 120),Z1112,Z1112⟩,⟨(R u100 Z1863 100),Z6018,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u119 Z2651 119),Z7580,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨Z519,(R Z4139 u84 84),Z519,Z519⟩,⟨(R (R Z1311 u30 30) u58 58),Z5350,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u71 Z2016 71),Z6478,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z720 7),Z4462,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1458,Z5557,Z1458,Z1458⟩,⟨Z2224,Z6808,Z2224,Z2224⟩,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3575,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,(R Z5054 u120 120),Z978,Z978⟩,⟨(R u100 Z1740 100),(R Z5800 u112 112),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2509 57),Z7216,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3776,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R Z5188 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1902,Z6122,Z1902,Z1902⟩,⟨Z2684,Z7615,Z2684,Z2684⟩⟩,⟨⟨(R u76 Z582 76),Z4211,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1347,(R Z5409 u120 120),Z1347,Z1347⟩,⟨Z2083,Z6554,Z2083,Z2083⟩,(R u57 Z3020 57)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4598,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u126 Z1533 126),Z5606,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2243,Z6866,Z2243,Z2243⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3425,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R Z4683 u120 120),Z864,Z864⟩,⟨Z1582,(R Z5640 u120 120),Z1582,Z1582⟩,⟨Z2313,Z6905,Z2313,Z2313⟩⟩,⟨⟨Z289,Z3642,Z289,Z289⟩,⟨Z1051,(R Z5086 u84 84),Z1051,Z1051⟩,⟨(R Z1789 u36 36),(R (R Z5840 u112 112) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7333,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z440,Z3835,Z440,Z440⟩,⟨Z1203,Z5271,Z1203,Z1203⟩,⟨Z1953,Z6274,Z1953,Z1953⟩,⟨Z2764,Z7727,Z2764,Z2764⟩⟩,⟨⟨Z641,Z4307,Z641,Z641⟩,⟨Z1390,Z5476,Z1390,Z1390⟩,⟨Z2151,Z6694,Z2151,Z2151⟩,Z3091⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3498,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z912 u84 84),Z4935,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u80 Z1638 80),(R Z5750 u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2347 u125 125),Z6987,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z3692,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,(R Z5121 u84 84),Z1082,Z1082⟩,⟨(R u100 Z1851 100),Z5962,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2623,Z7516,Z2623,Z2623⟩⟩,⟨⟨(R u76 Z482 76),Z4059,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1268 121),Z5308,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1976,Z6410,Z1976,Z1976⟩,⟨(R (R u119 Z2874 119) u120 120),Z7763,(R (R u119 Z2874 119) u120 120),(R (R u119 Z2874 119) u120 120)⟩⟩,⟨⟨Z684,Z4430,Z684,Z684⟩,⟨Z1421,Z5511,Z1421,Z1421⟩,⟨Z2194,Z6752,Z2194,Z2194⟩,(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3545,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),(R Z5029 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u65 Z1700 65),(R Z5776 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2427 u63 63),Z7096,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z332 71),Z3737,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1119,(R (R Z5169 u84 84) u120 120),Z1119,Z1119⟩,⟨(R u100 Z1867 100),Z6050,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u119 Z2658 119),Z7585,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4154 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1317,Z5376,Z1317,Z1317⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6498,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4543 u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5567 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2230,Z6816,Z2230,Z2230⟩,Z3323⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3591,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z982,(R Z5062 u84 84),Z982,Z982⟩,⟨(R u100 Z1749 100),(R Z5808 u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2535 121),Z7228,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3783,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1161 71),(R Z5201 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1914,Z6142,Z1914,Z1914⟩,⟨(R u100 Z2695 100),Z7628,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u76 Z586 76),Z4231,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1359,(R Z5415 u120 120),Z1359,Z1359⟩,⟨(R u57 Z2100 57),Z6586,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4614,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u126 Z1541 126),Z5615,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6884,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z877,(R Z4699 u120 120),Z877,Z877⟩,⟨(R u127 Z1589 127),(R Z5647 u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6926,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z293,Z3649,Z293,Z293⟩,⟨Z1058,(R (R Z5095 u84 84) u112 112),Z1058,Z1058⟩,⟨(R u100 Z1793 100),(R Z5845 u112 112),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2592,Z7360,Z2592,Z2592⟩⟩,⟨⟨(R Z462 u12 12),Z3841,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1222,(R Z5282 u120 120),Z1222,Z1222⟩,⟨Z1957,Z6358,Z1957,Z1957⟩,⟨(R u126 Z2807 126),Z7742,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z649 u69 69),Z4339,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1394,(R Z5485 u120 120),Z1394,Z1394⟩,⟨(R (R Z2162 u46 46) u58 58),Z6721,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R Z3118 u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z916 u84 84),Z4964,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1654 u128 128),(R Z5758 u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 Z2391 126),Z6996,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z315 7),Z3710,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5146 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u100 Z1855 100),Z5986,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2637,Z7520,Z2637,Z2637⟩⟩,⟨⟨Z491,(R Z4111 u120 120),Z491,Z491⟩,⟨(R u121 Z1276 121),Z5321,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1986 7),Z6426,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z2898 64),Z7812,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u80 Z689 80),Z4439,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1427,(R Z5539 u120 120),Z1427,Z1427⟩,⟨Z2200,Z6761,Z2200,Z2200⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3563,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,(R (R Z5039 u112 112) u120 120),Z969,Z969⟩,⟨Z1706,Z5784,Z1706,Z1706⟩,⟨(R u127 Z2444 127),Z7153,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z337 7),Z3750,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1125,(R (R Z5174 u84 84) u112 112),Z1125,Z1125⟩,⟨Z1871,Z6074,Z1871,Z1871⟩,⟨Z2668,Z7590,Z2668,Z2668⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4166 u84 84),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1336,Z5388,Z1336,Z1336⟩,⟨Z2038,Z6514,Z2038,Z2038⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z742 71),Z4559,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1487,(R Z5578 u120 120),Z1487,Z1487⟩,⟨Z2235,Z6829,Z2235,Z2235⟩,Z3337⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3596,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z986,(R (R Z5066 u84 84) u112 112),Z986,Z986⟩,⟨(R u100 Z1753 100),(R Z5817 u112 112),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2544 121),Z7262,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3792,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5220,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1922 u69 69),Z6162,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2719,Z7645,Z2719,Z2719⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4247,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1372,Z5429,Z1372,Z1372⟩,⟨(R u121 Z2117 121),Z6614,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u1 Z817 1),Z4643,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 Z1546 126),(R Z5622 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u100 Z2270 100),Z6889,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,(R Z4723 u120 120),Z887,Z887⟩,⟨(R u127 Z1595 127),(R Z5722 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2332,Z6959,Z2332,Z2332⟩⟩,⟨⟨(R Z297 u69 69),Z3665,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1070 u69 69),(R Z5102 u84 84),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u100 Z1799 100),(R Z5854 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2605,Z7491,Z2605,Z2605⟩⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,⟨(R (R Z1233 u84 84) u120 120),Z5290,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1965,Z6374,Z1965,Z1965⟩,⟨(R Z2821 u120 120),Z7746,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z657,(R Z4359 u120 120),Z657,Z657⟩,⟨Z1399,(R Z5490 u112 112),Z1399,Z1399⟩,⟨Z2180,Z6728,Z2180,Z2180⟩,(R Z3123 u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,(R Z4988 u120 120),Z938,Z938⟩,⟨(R u1 Z1672 1),(R Z5765 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,Z7016,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z320 71),Z3716,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1106,(R (R Z5154 u84 84) u120 120),Z1106,Z1106⟩,⟨(R u100 Z1859 100),Z6002,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u119 Z2644 119),Z7568,(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4126 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1282,Z5338,Z1282,Z1282⟩,⟨(R u71 Z2007 71),Z6450,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),Z7843,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z703,Z4450,Z703,Z703⟩,⟨(R u76 Z1436 76),Z5545,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2212,Z6799,Z2212,Z2212⟩,(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3569,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,Z5045,Z974,Z974⟩,⟨(R Z1735 u36 36),Z5794,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u64 Z2460 64),Z7182,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u7 Z344 7),Z3756,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,(R (R Z5180 u84 84) u120 120),Z1129,Z1129⟩,⟨Z1897,Z6094,Z1897,Z1897⟩,⟨Z2675,Z7594,Z2675,Z2675⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z4179 u84 84) u120 120),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1340,(R (R Z5400 u112 112) u120 120),Z1340,Z1340⟩,⟨(R Z2055 u36 36),Z6538,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z749 71),(R Z4578 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1497 u125 125),Z5598,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2239,Z6837,Z2239,Z2239⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3611,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z990,(R Z5073 u84 84),Z990,Z990⟩,⟨Z1757,(R Z5821 u112 112),Z1757,Z1757⟩,⟨(R u121 Z2551 121),Z7284,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3803,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5240 u112 112),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z1928,Z6198,Z1928,Z1928⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z7675,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z609,Z4275,Z609,Z609⟩,⟨Z1378,Z5441,Z1378,Z1378⟩,⟨(R u121 Z2125 121),Z6642,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u65 Z845 65),(R Z4655 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1564,Z5627,Z1564,Z1564⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6893,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3420,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z4667 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1579 u63 63),(R Z5634 u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6898,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩⟩,⟨⟨Z269,Z3635,Z269,Z269⟩,⟨Z1046,(R Z5082 u84 84),Z1046,Z1046⟩,⟨Z1782,(R Z5835 u120 120),Z1782,Z1782⟩,⟨(R (R Z2581 u54 54) u58 58),Z7322,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z430 65),Z3823,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1195,Z5266,Z1195,Z1195⟩,⟨(R (R Z1950 u46 46) u54 54),Z6222,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u119 Z2757 119),Z7692,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨Z631,Z4290,Z631,Z631⟩,⟨Z1387,Z5471,Z1387,Z1387⟩,⟨Z2138,Z6678,Z2138,Z2138⟩,(R u64 Z3088 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,(R (R Z4918 u84 84) u120 120),Z909,Z909⟩,⟨Z1611,(R Z5744 u120 120),Z1611,Z1611⟩,⟨(R Z2344 u125 125),Z6979,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z3689,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R Z5118 u84 84),Z1076,Z1076⟩,⟨(R u100 Z1848 100),(R Z5869 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2612,Z7506,Z2612,Z2612⟩⟩,⟨⟨(R u76 Z479 76),Z3875,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1244 57),(R Z5300 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1972,Z6394,Z1972,Z1972⟩,⟨(R u127 (R u119 Z2866 119) 127),Z7757,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4411 u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1409,Z5501,Z1409,Z1409⟩,⟨Z2188,Z6745,Z2188,Z2188⟩,(R u126 Z3208 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z954,Z5021,Z954,Z954⟩,⟨(R u65 Z1694 65),(R (R Z5771 u112 112) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2423,Z7048,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z329 71),Z3732,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R Z5163 u84 84),Z1114,Z1114⟩,⟨(R u100 Z1864 100),Z6022,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u119 Z2652 119),Z7581,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4146 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5371,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u71 Z2018 71),Z6482,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z722 7),Z4463,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1461,(R Z5559 u112 112),Z1461,Z1461⟩,⟨Z2225,Z6811,Z2225,Z2225⟩,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3579,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,(R Z5058 u84 84),Z979,Z979⟩,⟨(R u100 Z1741 100),Z5802,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2512 57),Z7217,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3778,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1143 7),(R (R Z5190 u84 84) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1903,Z6126,Z1903,Z1903⟩,⟨(R Z2690 u36 36),Z7624,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4226 u112 112),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1349,Z5410,Z1349,Z1349⟩,⟨(R u57 Z2086 57),Z6558,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4602,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u126 Z1535 126),Z5608,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2245,Z6875,Z2245,Z2245⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3427,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z866,Z4686,Z866,Z866⟩,⟨(R u127 Z1583 127),Z5641,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6911,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z290,Z3644,Z290,Z290⟩,⟨Z1053,(R Z5089 u84 84),Z1053,Z1053⟩,⟨(R Z1790 u36 36),(R Z5841 u112 112),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7337,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z450,Z3837,Z450,Z450⟩,⟨Z1205,Z5275,Z1205,Z1205⟩,⟨Z1954,Z6286,Z1954,Z1954⟩,⟨(R Z2770 u125 125),Z7728,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z644,Z4318,Z644,Z644⟩,⟨Z1391,(R Z5478 u120 120),Z1391,Z1391⟩,⟨(R (R Z2157 u46 46) u58 58),Z6702,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R Z3095 u58 58)⟩⟩,⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨(R Z913 u84 84),Z4950,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u80 Z1640 80),(R Z5754 u112 112),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2380 126),Z6993,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z310 7),Z3696,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1088,(R Z5122 u84 84),Z1088,Z1088⟩,⟨(R u100 Z1852 100),Z5966,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2629,Z7517,Z2629,Z2629⟩⟩,⟨⟨Z483,Z4071,Z483,Z483⟩,⟨(R u121 Z1270 121),(R Z5310 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1977,Z6414,Z1977,Z1977⟩,⟨(R u64 Z2895 64),Z7764,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z685,Z4431,Z685,Z685⟩,⟨(R u76 Z1423 76),(R Z5514 u112 112),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2196,Z6753,Z2196,Z2196⟩,(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),Z5034,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u65 Z1701 65),Z5777,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2439 127),Z7097,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3738,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1121,(R Z5170 u84 84),Z1121,Z1121⟩,⟨(R u100 Z1868 100),Z6058,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2663,Z7586,Z2663,Z2663⟩⟩,⟨⟨(R u76 Z529 76),(R Z4155 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1322,Z5380,Z1322,Z1322⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6502,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4547,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1475,(R (R Z5569 u112 112) u120 120),Z1475,Z1475⟩,⟨Z2232,Z6819,Z2232,Z2232⟩,Z3324⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3593,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z983,(R Z5063 u84 84),Z983,Z983⟩,⟨(R u100 Z1750 100),Z5809,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2538 121),Z7245,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3784,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1163 71),Z5206,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1919 u69 69),Z6150,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u100 Z2700 100),Z7630,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u76 Z587 76),Z4239,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1363,Z5418,Z1363,Z1363⟩,⟨(R u57 Z2102 57),Z6590,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R u80 Z808 80) u112 112),Z4615,(R (R u80 Z808 80) u112 112),(R (R u80 Z808 80) u112 112)⟩,⟨(R u126 Z1542 126),Z5617,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6885,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3443,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z879,(R Z4711 u120 120),Z879,Z879⟩,⟨Z1590,(R Z5650 u120 120),Z1590,Z1590⟩,⟨Z2323,Z6948,Z2323,Z2323⟩⟩,⟨⟨(R Z294 u69 69),Z3651,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1060,(R Z5096 u84 84),Z1060,Z1060⟩,⟨(R u100 Z1794 100),(R (R Z5847 u112 112) u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2596,Z7390,Z2596,Z2596⟩⟩,⟨⟨(R Z464 u12 12),Z3854,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1229 u84 84),Z5283,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1959,Z6362,Z1959,Z1959⟩,⟨(R u126 Z2815 126),Z7743,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4342 u112 112),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1395,Z5486,Z1395,Z1395⟩,⟨Z2166,Z6725,Z2166,Z2166⟩,(R Z3119 u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z4966,Z917,Z917⟩,⟨Z1659,Z5759,Z1659,Z1659⟩,⟨(R u126 Z2393 126),Z6998,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z316 7),Z3712,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5148 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u100 Z1856 100),Z5990,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2639 u55 55),Z7529,(R Z2639 u55 55),(R Z2639 u55 55)⟩⟩,⟨⟨Z493,Z4115,Z493,Z493⟩,⟨(R u121 Z1277 121),Z5322,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1990 7),Z6430,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z7824,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 Z692 80),(R Z4442 u112 112),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u76 Z1430 76),Z5540,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2204,Z6793,Z2204,Z2204⟩,(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨⟨Z88,Z3564,Z88,Z88⟩,⟨Z971,(R Z5040 u112 112),Z971,Z971⟩,⟨Z1712,(R Z5786 u120 120),Z1712,Z1712⟩,⟨(R u127 Z2446 127),Z7158,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z338 7),Z3752,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1126,(R (R (R Z5175 u84 84) u112 112) u120 120),Z1126,Z1126⟩,⟨Z1879,Z6078,Z1879,Z1879⟩,⟨Z2670,Z7591,Z2670,Z2670⟩⟩,⟨⟨(R u76 Z574 76),(R Z4167 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1337,Z5395,Z1337,Z1337⟩,⟨Z2044,Z6518,Z2044,Z2044⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z745 71),(R Z4562 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1490,Z5579,Z1490,Z1490⟩,⟨Z2236,Z6832,Z2236,Z2236⟩,Z3339⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3606,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z987,(R Z5067 u84 84),Z987,Z987⟩,⟨(R u100 Z1754 100),(R Z5818 u112 112),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2547 121),Z7263,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3799,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5229,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R Z1923 u69 69),Z6182,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2738,Z7649,Z2738,Z2738⟩⟩,⟨⟨(R u76 Z592 76),Z4262,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1373,Z5435,Z1373,Z1373⟩,⟨(R u121 Z2119 121),Z6622,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z823 1),(R Z4650 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1547,Z5623,Z1547,Z1547⟩,⟨Z2271,Z6890,Z2271,Z2271⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z4904 u84 84),Z897,Z897⟩,⟨(R u127 Z1597 127),(R Z5734 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2334,Z6961,Z2334,Z2334⟩⟩,⟨⟨(R Z298 u69 69),Z3670,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1072 u69 69),(R (R Z5108 u84 84) u112 112),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1817,Z5855,Z1817,Z1817⟩,⟨Z2607,Z7494,Z2607,Z2607⟩⟩,⟨⟨Z473,Z3863,Z473,Z473⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5292 u112 112),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z1966,Z6378,Z1966,Z1966⟩,⟨(R u127 (R u119 Z2862 119) 127),Z7750,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4370,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1401,(R (R Z5491 u112 112) u120 120),Z1401,Z1401⟩,⟨Z2183,Z6731,Z2183,Z2183⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,Z4989,Z940,Z940⟩,⟨(R u1 Z1674 1),Z5766,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2402,Z7023,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z321 71),Z3719,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1107,(R Z5155 u84 84),Z1107,Z1107⟩,⟨(R u100 Z1860 100),Z6006,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u119 Z2645 119),Z7574,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4130 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1288,Z5344,Z1288,Z1288⟩,⟨(R u71 Z2010 71),Z6458,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),Z7844,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z705,Z4455,Z705,Z705⟩,⟨(R u76 Z1439 76),Z5549,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2219,Z6802,Z2219,Z2219⟩,(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3570,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z975,(R Z5048 u120 120),Z975,Z975⟩,⟨(R Z1736 u36 36),(R Z5796 u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u64 Z2462 64),Z7202,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u71 Z361 71),Z3757,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R Z5181 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1898,Z6102,Z1898,Z1898⟩,⟨Z2677,Z7595,Z2677,Z2677⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4182 u84 84),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1341,(R Z5401 u112 112),Z1341,Z1341⟩,⟨(R u100 Z2057 100),Z6542,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z751 71),(R Z4579 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1498 u125 125),Z5600,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2240,Z6841,Z2240,Z2240⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3613,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z992,(R Z5075 u84 84),Z992,Z992⟩,⟨Z1758,Z5823,Z1758,Z1758⟩,⟨Z2556,Z7287,Z2556,Z2556⟩⟩,⟨⟨(R u65 Z422 65),Z3805,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,Z5241,Z1182,Z1182⟩,⟨Z1931,Z6202,Z1931,Z1931⟩,⟨(R (R Z2744 u54 54) u61 61),Z7676,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z620,Z4278,Z620,Z620⟩,⟨Z1379,Z5462,Z1379,Z1379⟩,⟨(R u121 Z2126 121),Z6646,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z847 65),(R Z4659 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1574,(R Z5629 u120 120),Z1574,Z1574⟩,⟨(R u76 Z2278 76),Z6894,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35454 ok35454)
