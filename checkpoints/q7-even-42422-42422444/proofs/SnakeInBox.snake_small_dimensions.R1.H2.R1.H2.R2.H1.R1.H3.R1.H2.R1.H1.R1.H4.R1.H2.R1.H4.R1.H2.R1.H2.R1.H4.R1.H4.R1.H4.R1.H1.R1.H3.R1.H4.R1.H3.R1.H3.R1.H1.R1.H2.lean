import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s26883 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060024331) (lf 90117) (lf 90117)) (node (lf 125906229436549) (lf 1103490773108179006) (lf 125906229436549) (lf 125906229436549)) (lf 11953940565910645915652) (lf 125909316706469)) (node (node (lf 42334217805837) (lf 1117018063456993324) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 7305577262904345001996) (lf 24741897609229) (lf 24741897609229)) (lf 129206509478091) (lf 2023651)) (node (node (lf 46732801187861) (lf 117661971955796) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 7674611229068567592982) (lf 1482805) (lf 1482805)) (lf 14295916691) (lf 3162383)) (node (node (lf 981886983952621714) (lf 1103483073842315286) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 855787295844221082) (lf 8560118003799113007142) (lf 855787295844221082) (lf 855787295844221082)) (lf 1558297154224275482) (lf 3547567))) (node (node (node (lf 1204359) (lf 1116992773615435804) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 1103503968992739416) (lf 127005875364007) (lf 127005875364007)) (lf 1630279) (lf 128108608413863)) (node (node (lf 385055) (lf 1117021362528796724) (lf 385055) (lf 385055)) (node (lf 8707709976289488486564) (lf 7231862344203410636812) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1495237412451287052) (lf 16712130791)) (node (node (lf 7822230220957683957892) (lf 1117021365884239974) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638441930791) (lf 6789149501329412243482) (lf 34638441930791) (lf 34638441930791)) (lf 121510330785941) (lf 3162395)) (node (node (lf 846763051944411276) (lf 134705073340448) (lf 846763051944411276) (lf 846763051944411276)) (lf 11732412989545260630046) (lf 14832853149) (lf 3178833))) (node (node (node (lf 4630814725) (lf 105565196288040) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061861) (lf 6125057697579801018376) (lf 31339370061861) (lf 31339370061861)) (lf 13356277897) (lf 199018786078794)) (node (node (lf 1140957193) (lf 16644489270) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 738671705165398036) (lf 11745452199) (lf 11745452199)) (lf 8707800064226900869260) (lf 2007277)) (node (node (lf 10134659209) (lf 1103492968507588616) (lf 10134659209) (lf 10134659209)) (node (lf 100617327796375) (lf 1044926379994693664) (lf 100617327796375) (lf 100617327796375)) (lf 122610110881991) (lf 3260711)) (node (node (lf 10671579287) (lf 1103483074916057126) (lf 10671579287) (lf 10671579287)) (lf 12819325103) (lf 6376071201) (lf 3490139))) (node (node (node (lf 1237127) (lf 1035953265466703912) (lf 1237127) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 7305703361494888349704) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 15638143113) (lf 1925351)) (node (node (lf 936845489248239752) (lf 136353670496340) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105564995944592) (lf 7453178242589612261398) (lf 105564995944592) (lf 105564995944592)) (lf 1695947) (lf 3260675)) (node (node (lf 1269787) (lf 1103464382010146836) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 7969930278730879074340) (lf 12953526453) (lf 12953526453)) (lf 1777753) (lf 3424565)) (node (node (lf 12013854883) (lf 1103486374122078256) (lf 12013854883) (lf 12013854883)) (lf 13356277955) (lf 15369789603) (lf 3441003)))) (node (node (node (node (lf 155655) (lf 136351521865735) (lf 155655) (lf 155655)) (node (lf 1026919682161262724) (lf 1103496271069052996) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 117111747289283) (lf 9003074085041039229124)) (node (node (lf 95118293082253) (lf 864793395116589108) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510409228) (lf 8191020978444014092300) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 120410416439491) (lf 1859763)) (node (node (lf 10537312403) (lf 1117021364676280404) (lf 10537312403) (lf 10537312403)) (node (lf 1387139475112755220) (lf 7674701301061115166742) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14698569923) (lf 3293455)) (node (node (lf 15944730714125) (lf 1103509462121775126) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559227) (lf 8560118005998136262698) (lf 12953559227) (lf 12953559227)) (lf 121510733373595) (lf 3260741))) (node (node (node (lf 1597587) (lf 136352328024092) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 6051162634893771505672) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12027736550504854511622) (lf 16577781927)) (node (node (lf 1187975) (lf 1116994974383554614) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488437388) (lf 6789149493632830849036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 114912724082829) (lf 2023639)) (node (node (lf 10256777031044682629126) (lf 1103463281693196296) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 93696104730989123407855654) (lf 7674737332057157451802) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 9002984002601856041108) (lf 3293467)) (node (node (lf 990895282651824268) (lf 1103478676735262756) (lf 990895282651824268) (lf 990895282651824268)) (lf 1432179319744348190) (lf 995415378645057692) (lf 3391829))) (node (node (node (lf 13221568645) (lf 963872580610506792) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 7674584199774221926408) (lf 57728185999397) (lf 57728185999397)) (lf 15638143175) (lf 15906726091)) (node (node (lf 2214731785) (lf 1117009268303364154) (lf 2214731785) (lf 2214731785)) (node (lf 1433767) (lf 6494001592850987663380) (lf 1433767) (lf 1433767)) (lf 5436465227) (lf 1941693)) (node (node (lf 14563860617) (lf 1103509461182251016) (lf 14563860617) (lf 14563860617)) (node (lf 7010591510958326464662) (lf 6789149506826970382372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 122609976631495) (lf 3162411)) (node (node (lf 14966579351) (lf 1103496269055787046) (lf 14966579351) (lf 14966579351)) (lf 7084410014100092207262) (lf 729169) (lf 3514795))) (node (node (node (lf 9740061023700435124228) (lf 2031656) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204227498147) (lf 8560226073697495678984) (lf 129204227498147) (lf 129204227498147)) (lf 1044953874094915720) (lf 1925295)) (node (node (lf 1812127763) (lf 136353804714070) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 855766396733489174) (lf 3959873587) (lf 3959873587)) (lf 1712209) (lf 3383707)) (node (node (lf 85232590957989897410068490) (lf 1103478675661520916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 8560054953404329705510) (lf 1531963) (lf 1531963)) (lf 136903762043093) (lf 3359031)) (node (node (lf 8338730055520019054755) (lf 1103496269726875696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13624729795) (lf 15772442819) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 963886874261880839) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 1103500669249847366) (lf 56628540153895) (lf 56628540153895)) (lf 13758931077) (lf 1892455)) (node (node (lf 774704907479523460) (lf 12886376500) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103915460059301) (lf 6493929530858903093260) (lf 103915460059301) (lf 103915460059301)) (lf 1053962173398221003) (lf 2007269)) (node (node (lf 10537312389) (lf 1117019165787209814) (lf 10537312389) (lf 10537312389)) (node (lf 103916265447589) (lf 7674755344256643710998) (lf 103916265447589) (lf 103916265447589)) (lf 46734814781461) (lf 3227925)) (node (node (lf 1279039888305586188) (lf 134701314785312) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953559221) (lf 7969930282029413957674) (lf 12953559221) (lf 12953559221)) (lf 120410684874907) (lf 3260743))) (node (node (node (lf 872488965) (lf 1117019161894895644) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 6051207670890045292552) (lf 22542605918217) (lf 22542605918217)) (lf 15503777987) (lf 57731273498665)) (node (node (lf 1302663) (lf 1117004869988352054) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 7674737324360576057356) (lf 4228259887) (lf 4228259887)) (lf 121509793849485) (lf 16577650871)) (node (node (lf 12282159251) (lf 1103472077786349576) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 747687700647411744) (lf 101717107957911) (lf 101717107957911)) (lf 52232775721031) (lf 3522845)) (node (node (lf 4228128799) (lf 1103490771363348516) (lf 4228128799) (lf 4228128799)) (lf 106115691405471) (lf 14967070935) (lf 3539285))) (node (node (node (lf 11074183301) (lf 1572904) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 6494001586253917896712) (lf 57727649128457) (lf 57727649128457)) (lf 15638077637) (lf 1062978719843958954)) (node (node (lf 5436088337) (lf 1117018064396517434) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 7674737328758622568468) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6375989323) (lf 2023615)) (node (node (lf 14564139157) (lf 1103475376589717516) (lf 14564139157) (lf 14564139157)) (node (lf 9076653869361651826838) (lf 8191102056431446442020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 122609976533143) (lf 3326251)) (node (node (lf 2617548835) (lf 1103478677137915946) (lf 2617548835) (lf 2617548835)) (lf 106115624304824) (lf 1859683) (lf 3457381))) (node (node (node (lf 1188972292932182022) (lf 1116992774689177644) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 837765199746654370) (lf 666609712812425228) (lf 837765199746654370) (lf 837765199746654370)) (lf 50033081294923) (lf 974947)) (node (node (lf 14161191059) (lf 15436611686) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 6493992586751244533782) (lf 12148170915) (lf 12148170915)) (lf 114912791199888) (lf 3260681)) (node (node (lf 120409073885339) (lf 1103496267847827476) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414162721943142426) (lf 8560081975002093977638) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16711885015) (lf 3440955)) (node (node (lf 55528894308389) (lf 1103489673193881656) (lf 55528894308389) (lf 55528894308389)) (lf 15235375299) (lf 57731139018789) (lf 3506547)))) (node (node (node (node (lf 1106053) (lf 136349911154716) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 1103509465611436106) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 125908377247941) (lf 15638257891)) (node (node (lf 918828892453707908) (lf 1117009267900710964) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577765) (lf 6051225687487578062860) (lf 130304007577765) (lf 130304007577765)) (lf 44535388921869) (lf 7986798679)) (node (node (lf 14295408773) (lf 1117019166055645274) (lf 14295408773) (lf 14295408773)) (node (lf 9002857885867424759956) (lf 6125057707475405668378) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1531270608053633044) (lf 3227927)) (node (node (lf 103914386186381) (lf 134703328296992) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 7674737351848366751806) (lf 12685058205) (lf 12685058205)) (lf 990912328639266970) (lf 3195211))) (node (node (node (lf 1409392645) (lf 981879282806915112) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128487) (lf 6051225685288554807304) (lf 57727649128487) (lf 57727649128487)) (lf 8486466157489704943750) (lf 16712016103)) (node (node (lf 1695903) (lf 1117010367546572854) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 7453160227091591118868) (lf 11879702699) (lf 11879702699)) (lf 130306155323533) (lf 1121531563521933496)) (node (node (lf 14429905047) (lf 1103483072902791176) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669479) (lf 999889283538255904) (lf 135802102669479) (lf 135802102669479)) (lf 52232641372183) (lf 3277089)) (node (node (lf 6375596059) (lf 1103503965503078436) (lf 6375596059) (lf 6375596059)) (lf 12953575607) (lf 14967038111) (lf 3342681))) (node (node (node (lf 188423) (lf 136353669611560) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 7969741112153366380552) (lf 1400875) (lf 1400875)) (lf 15637979273) (lf 15906676941)) (node (node (lf 14026940557) (lf 981896881838440524) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 8191327227616722354196) (lf 864788446912544912) (lf 864788446912544912)) (lf 14966989007) (lf 3162371)) (node (node (lf 118759605059732) (lf 1103490769752735756) (lf 118759605059732) (lf 118759605059732)) (node (lf 12416639157) (lf 7674638258362913259556) (lf 12416639157) (lf 12416639157)) (lf 9076798002144061571222) (lf 3244337)) (node (node (lf 11476967587) (lf 1103500667370799146) (lf 11476967587) (lf 11476967587)) (lf 1597507) (lf 6913024035) (lf 3457383))) (node (node (node (lf 221195) (lf 136352328155180) (lf 221195) (lf 221195)) (node (lf 1053944579064422562) (lf 6493920523659648335884) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 99740291179273090748661770) (lf 2023669)) (node (node (lf 12013756563) (lf 2031808) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 6789149499130388987926) (lf 12282388627) (lf 12282388627)) (lf 6107619411) (lf 3195149)) (node (node (lf 837756402579759250) (lf 1103472078725873686) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911276699) (lf 7453313359374526644262) (lf 105015911276699) (lf 105015911276699)) (lf 2040025) (lf 3244351)) (node (node (lf 125906229436579) (lf 1103500668310323256) (lf 125906229436579) (lf 125906229436579)) (lf 55531042086981) (lf 1603336999258325028) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 100064618266664) (lf 155653) (lf 155653)) (node (lf 810742502000967812) (lf 1103496270666399806) (lf 810742502000967812) (lf 810742502000967812)) (lf 13758931139) (lf 130307766132933)) (node (node (lf 80999653353768227677749252) (lf 1117021361991925804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 7453151215494289850380) (lf 26941055082509) (lf 26941055082509)) (lf 120410282221763) (lf 2023635)) (node (node (lf 46732801122309) (lf 1117010369559838804) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387139475112869924) (lf 7674638250666331865110) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 14698602707) (lf 3211535)) (node (node (lf 1286173) (lf 1103490770423824406) (lf 1286173) (lf 1286173)) (node (lf 855787295844155546) (lf 8560226090190170095654) (lf 855787295844155546) (lf 855787295844155546)) (lf 1558295504352788506) (lf 3178821))) (node (node (node (lf 1335431) (lf 864793393505976348) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 1103509466550960216) (lf 819750800901554310) (lf 819750800901554310)) (lf 12027664488512300269574) (lf 15504007367)) (node (node (lf 647199) (lf 16644472884) (lf 647199) (lf 647199)) (node (lf 8707655931444491223180) (lf 7453223273088327909388) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 114912724082885) (lf 16712130775)) (node (node (lf 1237015) (lf 16644882534) (lf 1237015) (lf 1237015)) (node (lf 34638441930775) (lf 7453232287984164061210) (lf 34638441930775) (lf 34638441930775)) (lf 121510330671253) (lf 3195163)) (node (node (lf 990878240020267148) (lf 134705744511008) (lf 990878240020267148) (lf 990878240020267148)) (lf 1432179320012849198) (lf 14832804045) (lf 3244369))) (node (node (node (lf 9463472261) (lf 12080021544) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 6493992579054663139336) (lf 26940786647049) (lf 26940786647049)) (lf 14564335815) (lf 199018786078762)) (node (node (lf 2214731789) (lf 954868686601748538) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 972858889278324756) (lf 12819226795) (lf 12819226795)) (lf 8707854107422429315212) (lf 2007261)) (node (node (lf 12416376981) (lf 1103496267042521096) (lf 12416376981) (lf 12416376981)) (node (lf 105015642742935) (lf 936857579513495584) (lf 105015642742935) (lf 105015642742935)) (lf 122610110881943) (lf 3309863)) (node (node (lf 12819095707) (lf 1103489671985922086) (lf 12819095707) (lf 12819095707)) (lf 12819325087) (lf 778321) (lf 3277151))) (node (node (node (lf 1368199) (lf 136354743484456) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 7969786148149640167432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1044953874766020804) (lf 15772475599)) (node (node (lf 1204243) (lf 981902379396579414) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 7674539171474529533974) (lf 1466419) (lf 1466419)) (lf 14966972615) (lf 3285391)) (node (node (lf 50031738724379) (lf 1103472078591655956) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 8560226089090658467876) (lf 16711622837) (lf 16711622837)) (lf 5973401685) (lf 3473717)) (node (node (lf 15235080355) (lf 1103489672657010736) (lf 15235080355) (lf 15235080355)) (lf 13624713411) (lf 15772475619) (lf 3457387)))) (node (node (node (node (lf 155659) (lf 136351521865739) (lf 155659) (lf 155659)) (node (lf 8412526040113556504708) (lf 1103500669115629636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125908377182403) (lf 9003074085041039229092)) (node (node (lf 112710479126669) (lf 1116994974249336884) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292645) (lf 8559955859918876213260) (lf 97318390292645) (lf 97318390292645)) (lf 129207314768067) (lf 1728691)) (node (node (lf 12147925139) (lf 16644735060) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740197) (lf 7453367393773962166294) (lf 101716973740197) (lf 101716973740197)) (lf 14698569875) (lf 3326223)) (node (node (lf 18143888187405) (lf 1103472078994309146) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107381) (lf 7674737340853250474026) (lf 12685107381) (lf 12685107381)) (lf 122610245066955) (lf 3162439))) (node (node (node (lf 1597603) (lf 1117009266290098204) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 6051198663690790535176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 98531217821735768159698950) (lf 15503777959)) (node (node (lf 1302673) (lf 981890284097585206) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 8560117989505461846028) (lf 1433647) (lf 1433647)) (lf 121509793849541) (lf 2023607)) (node (node (lf 10256777044238822162438) (lf 1103464381204840456) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730989123407855638) (lf 7674755346455666966554) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 9003002017000365523092) (lf 3375389)) (node (node (lf 1302559) (lf 1103483074781839396) (lf 1302559) (lf 1302559)) (lf 11732412989545260630046) (lf 1826911) (lf 3424597))) (node (node (node (lf 10000375941) (lf 136351924568104) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 7969732104954111623176) (lf 57727112224777) (lf 57727112224777)) (lf 14564253833) (lf 15772442827)) (node (node (lf 3288473609) (lf 8412679170193105797178) (lf 3288473609) (lf 3288473609)) (node (lf 1564847) (lf 6789149498030877360148) (lf 1564847) (lf 1564847)) (lf 5436465223) (lf 1810621)) (node (node (lf 14564139159) (lf 1103463281961631756) (lf 14564139159) (lf 14564139159)) (node (lf 9076653869361651925158) (lf 7305658340891777351716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 122609976631447) (lf 3195179)) (node (node (lf 14966841503) (lf 1103500667102363686) (lf 14966841503) (lf 14966841503)) (lf 106115691421881) (lf 5973352481) (lf 3375461))) (node (node (node (lf 1188959098322862084) (lf 864790096044785708) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129205167038635) (lf 8560289124092278980616) (lf 129205167038635) (lf 129205167038635)) (lf 1044953874766020744) (lf 1892559)) (node (node (lf 10134659219) (lf 14631305306) (lf 10134659219) (lf 10134659219)) (node (lf 3691405347) (lf 936831191234117654) (lf 3691405347) (lf 3691405347)) (lf 1513254010252525584) (lf 3178761)) (node (node (lf 102815008792731) (lf 1103483073708097556) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 6789194543922755797030) (lf 34638576050203) (lf 34638576050203)) (lf 14564384981) (lf 3408183)) (node (node (lf 1351717) (lf 1103500667773452336) (lf 1351717) (lf 1351717)) (lf 14161600707) (lf 15772442787) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 963886874261880843) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 1103503967784779846) (lf 56628540203047) (lf 56628540203047)) (lf 15369674949) (lf 57731273252903)) (node (node (lf 918820095555379332) (lf 136352328220724) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 95119232770189) (lf 7231799293808627335180) (lf 95119232770189) (lf 95119232770189)) (lf 1053962173398212802) (lf 2007253)) (node (node (lf 12147990677) (lf 1117021364810498134) (lf 12147990677) (lf 12147990677)) (node (lf 101716973625493) (lf 7969930271034297679894) (lf 101716973625493) (lf 101716973625493)) (lf 48933972254741) (lf 3277077)) (node (node (lf 86322065875085) (lf 134701583253536) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559213) (lf 8560118009296671146032) (lf 12953559213) (lf 12953559213)) (lf 999920078253867210) (lf 3293511))) (node (node (node (lf 1409359877) (lf 1117021360918183964) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 6124994647185017716744) (lf 57727112241189) (lf 57727112241189)) (lf 14430101703) (lf 1621353597059760168)) (node (node (lf 1433735) (lf 1117009268034928694) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 7674755338759085572108) (lf 3154468903) (lf 3154468903)) (lf 130305886871693) (lf 136905775456441)) (node (node (lf 14429642899) (lf 1103473177297993736) (lf 14429642899) (lf 14429642899)) (node (lf 105015777091751) (lf 882795691481792544) (lf 105015777091751) (lf 105015777091751)) (lf 52232775720983) (lf 3178785)) (node (node (lf 6375612447) (lf 1103492970386636836) (lf 6375612447) (lf 6375612447)) (lf 12953575611) (lf 14967070927) (lf 3359063))) (node (node (node (lf 13221666949) (lf 16644571176) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 6789149491433807593480) (lf 57728185999369) (lf 57728185999369)) (lf 14027366537) (lf 15906726117)) (node (node (lf 5436219409) (lf 1117019163908161594) (lf 5436219409) (lf 5436219409)) (node (lf 1369121227842846736) (lf 7674755343157132083220) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 6375989319) (lf 16577716415)) (node (node (lf 14564139145) (lf 1103478675124649996) (lf 14564139145) (lf 14564139145)) (node (lf 9076653868811560468630) (lf 8560036937906308562980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 135804116066455) (lf 3457325)) (node (node (lf 2885984291) (lf 1103486373719425066) (lf 2885984291) (lf 2885984291)) (lf 106115624304816) (lf 6913040483) (lf 3506533))) (node (node (node (lf 1122437) (lf 1116994973712465964) (lf 1122437) (lf 1122437)) (node (lf 1053937981860438178) (lf 6051198665889813790732) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 58829174317131) (lf 811091)) (node (node (lf 10403111059) (lf 136354878455910) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 7231862349700968775702) (lf 12148170899) (lf 12148170899)) (lf 1728595) (lf 3293449)) (node (node (lf 102815008776339) (lf 1103500665894404116) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559979) (lf 7010591501604692099110) (lf 105016045559979) (lf 105016045559979)) (lf 16711885013) (lf 3473723)) (node (node (lf 55528894341157) (lf 1103490772705525816) (lf 55528894341157) (lf 55528894341157)) (lf 8338874188302428700867) (lf 1603338648727339076) (lf 3539315)))) (node (node (node (node (lf 1204357) (lf 1116987276057215004) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 1103500669920936016) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 117111747289221) (lf 16577798375)) (node (node (lf 385041) (lf 1117010367412355124) (lf 385041) (lf 385041)) (node (lf 130304007577741) (lf 7674539165976971395084) (lf 130304007577741) (lf 130304007577741)) (lf 42336231399437) (lf 7986798647)) (node (node (lf 14295670933) (lf 1117021365078933594) (lf 14295670933) (lf 14295670933)) (node (lf 9002857884217955877012) (lf 6493992588950267789338) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1531272257522401300) (lf 3277079)) (node (node (lf 121506572230797) (lf 134703462531104) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 7674755366246876266558) (lf 12684992669) (lf 12684992669)) (lf 999919527894007962) (lf 3342667))) (node (node (node (lf 2483134469) (lf 1026915279751708712) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 738665108095631368) (lf 31338833174537) (lf 31338833174537)) (lf 14027382981) (lf 16712016101)) (node (node (lf 1695919) (lf 1117018064128081974) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 7674521155976508391444) (lf 11879702695) (lf 11879702695)) (lf 121509793800333) (lf 1121531563521802424)) (node (node (lf 100615985488019) (lf 1103486371437723656) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 1044925280483049504) (lf 135802102669463) (lf 135802102669463)) (lf 103367511432038939215151126) (lf 3162407)) (node (node (lf 4228112407) (lf 1103509463061299236) (lf 4228112407) (lf 4228112407)) (lf 12953575599) (lf 1004422578034032798) (lf 3359067))) (node (node (node (lf 319495) (lf 1026938369496236072) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 8191102041038283653128) (lf 58827831877675) (lf 58827831877675)) (lf 15638143185) (lf 15906676909)) (node (node (lf 11879456905) (lf 13691781196) (lf 11879456905) (lf 11879456905)) (node (lf 105564995961004) (lf 693636808134836246) (lf 105564995961004) (lf 105564995961004)) (lf 1712335) (lf 3187075)) (node (node (lf 972878684649324680) (lf 1103492968776024076) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953526455) (lf 7969786163542802956324) (lf 12953526455) (lf 12953526455)) (lf 9076770979996205891734) (lf 3309873)) (node (node (lf 12013838499) (lf 1103503965905731626) (lf 12013838499) (lf 12013838499)) (lf 4765294659) (lf 15504023779) (lf 3178857))) (node (node (node (lf 352267) (lf 1117009267363840044) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 6789068428839538032652) (lf 1417261) (lf 1417261)) (lf 99740291233317385788735498) (lf 2007267)) (node (node (lf 14161240211) (lf 1117009269511323724) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 6494019608349008805910) (lf 12550824099) (lf 12550824099)) (lf 14430150867) (lf 3244301)) (node (node (lf 981871590655615122) (lf 1103473178237517846) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015911211163) (lf 7674674288259443916838) (lf 105015911211163) (lf 105015911211163)) (lf 1794139) (lf 3277119)) (node (node (lf 99517413499013) (lf 1103503966845255736) (lf 99517413499013) (lf 99517413499013)) (lf 55531042021381) (lf 1603338648727093284) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 100059182333963) (lf 286725) (lf 286725)) (node (lf 1026919682631049378) (lf 1103500668712976446) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 14295802051) (lf 128108474179749)) (node (node (lf 81000833945388945089052676) (lf 16644407340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510458404) (lf 7674512144379207122956) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 129206375243971) (lf 2023603)) (node (node (lf 10182836931262867980292) (lf 1117012568583127124) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387139475112869908) (lf 7305766419586253045782) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 14430134467) (lf 3244303)) (node (node (lf 18143888236565) (lf 1103496267982045206) (lf 18143888236565) (lf 18143888236565)) (node (lf 846779546229620890) (lf 8191327237512327004198) (lf 846779546229620890) (lf 846779546229620890)) (lf 122610379350219) (lf 3195205))) (node (node (node (lf 1597575) (lf 1116994972638724124) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 1103509466953613406) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12027736546106338197510) (lf 15504007335)) (node (node (lf 647215) (lf 864793395250806838) (lf 647215) (lf 647215)) (node (lf 8707709976289488486540) (lf 8560027917512914272268) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 121510062301387) (lf 16712130743)) (node (node (lf 47832446984211) (lf 16644915306) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772698647) (lf 8560036932408750424090) (lf 31339772698647) (lf 31339772698647)) (lf 9003002018649834406084) (lf 3244315)) (node (node (lf 990895282651873428) (lf 1103473179177041956) (lf 990895282651873428) (lf 990895282651873428)) (lf 1432179320012849182) (lf 14832803997) (lf 3342673))) (node (node (node (lf 10000343173) (lf 136351521865768) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 6789140484234552836104) (lf 57727649128485) (lf 57727649128485)) (lf 15638077639) (lf 199018785882154)) (node (node (lf 3288473613) (lf 12886425658) (lf 3288473613) (lf 3288473613)) (node (lf 1433771) (lf 6125057704176870785044) (lf 1433771) (lf 1433771)) (lf 8707854109071898083468) (lf 2007229)) (node (node (lf 14563860629) (lf 1103500665089097736) (lf 14563860629) (lf 14563860629)) (node (lf 135802505322663) (lf 972886377069330464) (lf 135802505322663) (lf 135802505322663)) (lf 135804250415303) (lf 3326247)) (node (node (lf 14966579355) (lf 1103490771497566246) (lf 14966579355) (lf 14966579355)) (lf 12819292335) (lf 6376005665) (lf 3318163))) (node (node (node (lf 1630343) (lf 136354877718568) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 8560081958509419560968) (lf 102816082665643) (lf 102816082665643)) (lf 972891882010476680) (lf 15772475567)) (node (node (lf 1543675923) (lf 1035945574925123670) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 765694402843901974) (lf 3691421747) (lf 3691421747)) (lf 1695943) (lf 3318163)) (node (node (lf 85231410240267290920763402) (lf 1103473178103300116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 8560289139485441769508) (lf 16711688377) (lf 16711688377)) (lf 189121973370964) (lf 3506485)) (node (node (lf 12013887651) (lf 1103490772168654896) (lf 12013887651) (lf 12013887651)) (lf 14161584323) (lf 15504007363) (lf 3285391)))) (node (node (node (node (lf 286731) (lf 1572999) (lf 286731) (lf 286731)) (node (lf 1026919682631049348) (lf 1103509465208782916) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 14295867589) (lf 9003056068993060733092)) (node (node (lf 112710479093893) (lf 981890283963367476) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 6051207673089068548108) (lf 97318390292621) (lf 97318390292621)) (lf 981897982156300482) (lf 1108019663920054450)) (node (node (lf 14295408787) (lf 1117012568717344854) (lf 14295408787) (lf 14295408787)) (node (lf 101716973740181) (lf 7674728322658879438870) (lf 101716973740181) (lf 101716973740181)) (lf 8043744303020015894674) (lf 3178773)) (node (node (lf 1279039888305635348) (lf 1103509462390210586) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685107373) (lf 7674755355251759988778) (lf 12685107373) (lf 12685107373)) (lf 122610245066907) (lf 3211591))) (node (node (node (lf 873787397950718084) (lf 1117010365801742364) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 6124985639985762959368) (lf 26940786663461) (lf 26940786663461)) (lf 13893165251) (lf 9076843046387410583718)) (node (node (lf 1433745) (lf 12886392886) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 7453340366678639755276) (lf 3288719403) (lf 3288719403)) (lf 130305886871749) (lf 16577781975)) (node (node (lf 10256777044239291965446) (lf 1103466580228128776) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 93696104703966975552176150) (lf 7969903251635556663322) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 9003002018649834291348) (lf 3440925)) (node (node (lf 2214846491) (lf 1103486373316771876) (lf 2214846491) (lf 2214846491)) (lf 106115691405495) (lf 6376087639) (lf 3473749))) (node (node (node (lf 11074117765) (lf 117660629778472) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061833) (lf 8191093033839028895752) (lf 31339370061833) (lf 31339370061833)) (lf 15637995657) (lf 15772442795)) (node (node (lf 5435957257) (lf 1117010367815008314) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 7453367392674450538516) (lf 1450033) (lf 1450033)) (lf 6376005711) (lf 134156258083004)) (node (node (lf 12416360585) (lf 1103472078054785036) (lf 12416360585) (lf 12416360585)) (node (lf 9076653869361651925142) (lf 7674593222366639472676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 118211661586583) (lf 3244331)) (node (node (lf 1297054836638056464) (lf 1103503965637296166) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 106115691389105) (lf 729121) (lf 3391845))) (node (node (node (lf 9740061023700435124228) (lf 98967589650476) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167055019) (lf 5534689831825006821388) (lf 129205167055019) (lf 129205167055019)) (lf 1044953874766004360) (lf 1892527)) (node (node (lf 10403094675) (lf 15302393956) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 6125057705276382412822) (lf 12282405043) (lf 12282405043)) (lf 14027448525) (lf 3211529)) (node (node (lf 120407194837147) (lf 1103489670777962516) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629418) (lf 7305703377987562766374) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 16711885015) (lf 3359035)) (node (node (lf 29140078370853) (lf 1103509463866605616) (lf 29140078370853) (lf 29140078370853)) (lf 15235342531) (lf 8634112179769926238370) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 2031751) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 1103509465343000646) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14295801989) (lf 13208400238713586335782)) (node (node (lf 918828891648401540) (lf 1117004869854134324) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915728511141) (lf 7453160222693544607756) (lf 103915728511141) (lf 103915728511141)) (lf 1679437) (lf 2007221)) (node (node (lf 14295474325) (lf 16644751446) (lf 14295474325) (lf 14295474325)) (node (lf 103915996881045) (lf 738675003700281370) (lf 103915996881045) (lf 103915996881045)) (lf 1531272257522516036) (lf 3162391)) (node (node (lf 103914386186389) (lf 134701985955872) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559197) (lf 7674737344151785357360) (lf 12953559197) (lf 12953559197)) (lf 999920078253867162) (lf 3342663))) (node (node (node (lf 2483101701) (lf 16644276252) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061863) (lf 6493929528659879837704) (lf 31339370061863) (lf 31339370061863)) (lf 15503843527) (lf 197919140266024)) (node (node (lf 1695879) (lf 8412679167994082541622) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 7969930265536739541004) (lf 4228243499) (lf 4228243499)) (lf 114912724033677) (lf 136904835801273)) (node (node (lf 12282224791) (lf 1103475376321282056) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091735) (lf 909817289648668704) (lf 105015777091735) (lf 105015777091735)) (lf 48934106488855) (lf 3211553)) (node (node (lf 2080595991) (lf 1103496268921569316) (lf 2080595991) (lf 2080595991)) (lf 106115691372719) (lf 14967070879) (lf 3424599))) (node (node (node (lf 13221798021) (lf 136353132675112) (lf 13221798021) (lf 13221798021)) (node (lf 89464347826477860678582308) (lf 7305658325498614562824) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15638143173) (lf 15906726093)) (node (node (lf 9731940489) (lf 1117021362931449914) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 7969903248337021779988) (lf 106114751783085) (lf 106114751783085)) (lf 14027448523) (lf 1827007)) (node (node (lf 101165137297544) (lf 1103483073171226636) (lf 101165137297544) (lf 101165137297544)) (node (lf 1515577) (lf 6789194542823244169252) (lf 1515577) (lf 1515577)) (lf 9076798002144061571270) (lf 3522861)) (node (node (lf 2886000675) (lf 1103489672254357546) (lf 2886000675) (lf 2886000675)) (lf 106115624272048) (lf 7181475939) (lf 3539301))) (node (node (node (lf 1187977) (lf 1026926279700283436) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 6124985642184786214924) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 58829979623499) (lf 679987)) (node (node (lf 12013723795) (lf 15705047146) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 7674584207470803320854) (lf 12550856883) (lf 12550856883)) (lf 5839167571) (lf 3326217)) (node (node (lf 120409073901723) (lf 1103509461987557396) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399583387) (lf 7231952430489609371686) (lf 103916399583387) (lf 103916399583387)) (lf 1777877) (lf 3506491)) (node (node (lf 99517413499043) (lf 1103492971728814136) (lf 99517413499043) (lf 99517413499043)) (lf 1613893) (lf 1603338648727339044) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 1116991674103791644) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1103503968455868496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125908377182341) (lf 15638257863)) (node (node (lf 647185) (lf 1117012566435643444) (lf 647185) (lf 647185)) (node (lf 103915460010125) (lf 738667307118886924) (lf 103915460010125) (lf 103915460010125)) (lf 44535388872717) (lf 7986667575)) (node (node (lf 117108525670533) (lf 16644784218) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 7231862351899992031258) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 119311307530437) (lf 3293463)) (node (node (lf 103914386137229) (lf 134704133701664) (lf 103914386137229) (lf 103914386137229)) (node (lf 7084401006900703232156) (lf 7969903271426765963326) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 14832853205) (lf 3375437))) (node (node (node (lf 4630618117) (lf 11543085096) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 747672307484590088) (lf 57728185999399) (lf 57728185999399)) (lf 14564253893) (lf 136355080093924)) (node (node (lf 927837191354318982) (lf 1117019163639726134) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819243183) (lf 693635708623208468) (lf 12819243183) (lf 12819243183)) (lf 8707854109071898132676) (lf 9187586568371679461560)) (node (node (lf 118209782145171) (lf 1103489669972656136) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 828753594659684384) (lf 105015642841255) (lf 105015642841255)) (lf 122610110882003) (lf 3211559)) (node (node (lf 6375596055) (lf 1103475378334548006) (lf 6375596055) (lf 6375596055)) (lf 12953575583) (lf 6376071249) (lf 3440987))) (node (node (node (lf 581639) (lf 136353803845672) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 8560036922513145774088) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14564335753) (lf 15906480301)) (node (node (lf 14026940553) (lf 136353133625420) (lf 14026940553) (lf 14026940553)) (node (lf 97318457409680) (lf 7010456384819777716246) (lf 97318457409680) (lf 97318457409680)) (lf 13893198023) (lf 3195139)) (node (node (lf 118759605059720) (lf 1103500665357533196) (lf 118759605059720) (lf 118759605059720)) (node (lf 136902151184567) (lf 8560081973902582349860) (lf 136902151184567) (lf 136902151184567)) (lf 9076798002144061472918) (lf 3375413)) (node (node (lf 15235063971) (lf 1103509463463952426) (lf 15235063971) (lf 15235063971)) (lf 5033730115) (lf 15772459235) (lf 3309929))) (node (node (node (lf 614411) (lf 1117010366875484204) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 7010429357724455305228) (lf 26941055131685) (lf 26941055131685)) (lf 113813212455107) (lf 2007251)) (node (node (lf 7748434236364146507923) (lf 16644669516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 7305676347593705472022) (lf 12550824083) (lf 12550824083)) (lf 14698586323) (lf 3260685)) (node (node (lf 981886983952629915) (lf 1103475377260806166) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 102816351084699) (lf 7969822193439333613606) (lf 102816351084699) (lf 102816351084699)) (lf 52232909840411) (lf 3309887)) (node (node (lf 125906229502117) (lf 1103509464403476536) (lf 125906229502117) (lf 125906229502117)) (lf 11953868503918561476612) (lf 128108474425541) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 126452897726504) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 1103509464806129726) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15369543875) (lf 130307497435301)) (node (node (lf 81000834017446539126980612) (lf 1116992775226048564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 7969660049559096819724) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 129207314784459) (lf 1859795)) (node (node (lf 10182981046450943836164) (lf 1117018066141347924) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387137825643986964) (lf 7453340372176197894166) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14430134419) (lf 3260687)) (node (node (lf 18143888236557) (lf 1103500666028621846) (lf 18143888236557) (lf 18143888236557)) (node (lf 855786745484361882) (lf 8560289140584953397286) (lf 855786745484361882) (lf 855786745484361882)) (lf 122610379350171) (lf 3227973))) (node (node (node (lf 1335443) (lf 12886179868) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 5460866824533992112136) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 12027736550504384708614) (lf 16577781959)) (node (node (lf 81605370723245044590002182) (lf 102266795671606) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709974640019669132) (lf 6272640659568023879692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 130306155323595) (lf 2023655)) (node (node (lf 10256632915856606773254) (lf 1103458883646619656) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 7969759136447480545306) (lf 34638307581975) (lf 34638307581975)) (lf 9003002018649834406036) (lf 3277083)) (node (node (lf 990895282651873420) (lf 1103475378200330276) (lf 990895282651873420) (lf 990895282651873420)) (lf 1432179320012783646) (lf 14832738461) (lf 3375445))) (node (node (node (lf 11074084997) (lf 136351656099880) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 7305649318299359805448) (lf 31338833158153) (lf 31338833158153)) (lf 14027382921) (lf 1630361895557480490)) (node (node (lf 5435957261) (lf 136352328269882) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 6493992585651732906004) (lf 12819226791) (lf 12819226791)) (lf 1695823) (lf 1941725)) (node (node (lf 12416376969) (lf 1103503963624030216) (lf 12416376969) (lf 12416376969)) (node (lf 135801968320663) (lf 6494001601647080685604) (lf 135801968320663) (lf 135801968320663)) (lf 119311441649815) (lf 3457321)) (node (node (lf 12819095703) (lf 1103492970520854566) (lf 12819095703) (lf 12819095703)) (lf 12819292319) (lf 778273) (lf 3342687))) (node (node (node (lf 1122313) (lf 136355146186792) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 8560117987306438590472) (lf 102815948431523) (lf 102815948431523)) (lf 1044949476048404616) (lf 1925327)) (node (node (lf 1812111379) (lf 14362869846) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 792716001010778134) (lf 3959857203) (lf 3959857203)) (lf 1827023) (lf 3326211)) (node (node (lf 85232590831888008332066826) (lf 1103475377126588436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1116998273120780468) (lf 6789167522324991524902) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 14564384981) (lf 3522869)) (node (node (lf 15235113123) (lf 1103492971191943216) (lf 15235113123) (lf 15235113123)) (lf 15235326147) (lf 15504007331) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 1572875) (lf 548875) (lf 548875)) (node (lf 56628003282983) (lf 1103496271203270726) (lf 56628003282983) (lf 56628003282983)) (lf 15369609413) (lf 9003074083391570215076)) (node (node (lf 112711552966797) (lf 1026926280237154356) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577771) (lf 6272568601973985820684) (lf 130304007577771) (lf 130304007577771)) (lf 1053955576194228418) (lf 2040053)) (node (node (lf 117110136283283) (lf 1117018066275565654) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 7674737329858134196246) (lf 99517816152213) (lf 99517816152213)) (lf 1744981) (lf 3195157)) (node (node (lf 1279038238836817932) (lf 134701180551200) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107357) (lf 7969903260431649685546) (lf 12685107357) (lf 12685107357)) (lf 122610245001371) (lf 3227975))) (node (node (node (lf 1089541) (lf 1117018062383251484) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 6493920521460625080328) (lf 31338833174565) (lf 31338833174565)) (lf 14430036163) (lf 1908841)) (node (node (lf 1695889) (lf 136352328237110) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 7674701295563557027852) (lf 3288719399) (lf 3288719399)) (lf 112713566560397) (lf 16577781943)) (node (node (lf 84023517546408279781031942) (lf 134699301470216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 7969930273233320935450) (lf 101717107957927) (lf 101717107957927)) (lf 1761367) (lf 3490077)) (node (node (lf 2214846487) (lf 1103489671851704356) (lf 2214846487) (lf 2214846487)) (lf 106115691405487) (lf 12913148743045081579550) (lf 3490133))) (node (node (node (lf 13221601413) (lf 125357211287592) (lf 13221601413) (lf 13221601413)) (node (lf 57728186064937) (lf 8560027915313891016712) (lf 57728186064937) (lf 57728186064937)) (lf 14564335813) (lf 15772246187)) (node (node (lf 3288604689) (lf 8412697184591615311930) (lf 3288604689) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 7674728321559367811092) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5302214727) (lf 2023647)) (node (node (lf 14563844233) (lf 1103473177566429196) (lf 14563844233) (lf 14563844233)) (node (lf 9076626847213796245654) (lf 7969741127546529169444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 135804653068487) (lf 3309867)) (node (node (lf 1335331) (lf 1103509463195516966) (lf 1335331) (lf 1335331)) (lf 869299194305118384) (lf 663585) (lf 3424613))) (node (node (node (lf 1188972292462395396) (lf 1116991675177533484) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 129205167022243) (lf 5682263784414951669772) (lf 129205167022243) (lf 129205167022243)) (lf 1663051) (lf 128658297176238)) (node (node (lf 12013707411) (lf 136354744238180) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 6272631657866327261206) (lf 12550840499) (lf 12550840499)) (lf 14027432081) (lf 3227913)) (node (node (lf 102814874558611) (lf 1103490770289606676) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629402) (lf 7969786164642314584102) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1777879) (lf 3391803)) (node (node (lf 55528357437477) (lf 1103486374658949176) (lf 55528357437477) (lf 55528357437477)) (lf 14161633475) (lf 1876069) (lf 3473779)))) (node (node (node (node (lf 77978150488493595035746308) (lf 2031627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1103500669518282826) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15369543813) (lf 13208400238163494748198)) (node (node (lf 918828892453732493) (lf 7896161325630509187124) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390243469) (lf 7674521151578461880332) (lf 97318390243469) (lf 97318390243469)) (lf 44535388921925) (lf 2023543)) (node (node (lf 12147925125) (lf 1117018066544001114) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424759972) (lf 855768595756744730) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1531272257522515988) (lf 3211543)) (node (node (lf 121506572230805) (lf 134702522892320) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685058221) (lf 7969930285327948841008) (lf 12685058221) (lf 12685058221)) (lf 999920078253801626) (lf 3162443))) (node (node (node (lf 4630585349) (lf 105564659351592) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 7305586267904576503816) (lf 26940786663433) (lf 26940786663433)) (lf 15503909063) (lf 15638257893)) (node (node (lf 1433759) (lf 117659958689846) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 7305586274501646270484) (lf 4228243495) (lf 4228243495)) (lf 121510062301325) (lf 1121531563521933528)) (node (node (lf 14429708439) (lf 1103478674856214536) (lf 14429708439) (lf 14429708439)) (node (lf 101717107859607) (lf 936838887815544864) (lf 101717107859607) (lf 101717107859607)) (lf 47834326425623) (lf 3244321)) (node (node (lf 4228112411) (lf 1103500666968145956) (lf 4228112411) (lf 4228112411)) (lf 106115691372703) (lf 14967038159) (lf 3178841))) (node (node (node (lf 73735) (lf 963886874261880872) (lf 73735) (lf 73735)) (node (lf 89464347826477860678565896) (lf 7674593206973476683784) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14564237449) (lf 15906726061)) (node (node (lf 11879456909) (lf 16644522042) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 7969930269934786052116) (lf 106114751766673) (lf 106114751766673)) (lf 14027448519) (lf 16510599358)) (node (node (lf 118757323341960) (lf 1103486371706159116) (lf 118757323341960) (lf 118757323341960)) (node (lf 31339772813353) (lf 7305703376888051138596) (lf 31339772813353) (lf 31339772813353)) (lf 8191327264458147414166) (lf 3178801)) (node (node (lf 11208532131) (lf 1103490771766001706) (lf 11208532131) (lf 11208532131)) (lf 106115490054320) (lf 7181492323) (lf 3408231))) (node (node (node (lf 106507) (lf 12886310956) (lf 106507) (lf 106507)) (node (lf 1053944578930204834) (lf 6272559594774731063308) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 99739700883462732043010058) (lf 1666396739890462770)) (node (node (lf 14161207443) (lf 136355146891370) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 6494001593950499291158) (lf 12282388643) (lf 12282388643)) (lf 6107603027) (lf 3178765)) (node (node (lf 120409073868947) (lf 134700240994326) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 7305739406784581795878) (lf 105015911276715) (lf 105015911276715)) (lf 16711885013) (lf 3162431)) (node (node (lf 125905692565667) (lf 1103496270263746616) (lf 125905692565667) (lf 125905692565667)) (lf 55531042021443) (lf 13134550210374361710628) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 7896026204447548293148) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 1103509466014089296) (lf 127005875298467) (lf 127005875298467)) (lf 8412670172895966150788) (lf 15638257831)) (node (node (lf 385035) (lf 1117018063993864244) (lf 385035) (lf 385035)) (node (lf 6936768500368374268044) (lf 972854491231813644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1495239061920104460) (lf 2040055)) (node (node (lf 117110136283269) (lf 16644866148) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 6272640667264605274138) (lf 1499191) (lf 1499191)) (lf 121510330785989) (lf 3326231)) (node (node (lf 121506572181645) (lf 134704670638112) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 7969930293024530235454) (lf 1564735) (lf 1564735)) (lf 14832853197) (lf 3457357))) (node (node (node (lf 4630683653) (lf 136350984929320) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 1044909887320227848) (lf 57727112241161) (lf 57727112241161)) (lf 15637995717) (lf 1925227)) (node (node (lf 1187857) (lf 1117021362663014454) (lf 1187857) (lf 1187857)) (node (lf 1450159) (lf 6051225691885624573972) (lf 1450159) (lf 1450159)) (lf 8117504253868195217548) (lf 1121530463204868280)) (node (node (lf 7896026205551422750854) (lf 1103490769484300296) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841239) (lf 936839987327189024) (lf 105015642841239) (lf 105015642841239)) (lf 119311441748167) (lf 3227943)) (node (node (lf 6375858207) (lf 1103478676869480486) (lf 6375858207) (lf 6375858207)) (lf 12819325111) (lf 778329) (lf 3473755))) (node (node (node (lf 1122439) (lf 136354072313896) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 6789194527430081380360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15638077577) (lf 1067481769849749676)) (node (node (lf 14027202705) (lf 14228652116) (lf 14027202705) (lf 14027202705)) (node (lf 105564995960976) (lf 7305604289999667413014) (lf 105564995960976) (lf 105564995960976)) (lf 14966972619) (lf 3252619)) (node (node (lf 118759605043336) (lf 1103509461450686476) (lf 118759605043336) (lf 118759605043336)) (node (lf 16711622839) (lf 8560118002699601379364) (lf 16711622839) (lf 16711622839)) (lf 9076798001593970114710) (lf 3391797)) (node (node (lf 11476983971) (lf 1103483075587145776) (lf 11476983971) (lf 11476983971)) (lf 5033746499) (lf 15369789635) (lf 3359083))) (node (node (node (lf 1155085) (lf 1117012565898772524) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 7231790286609372577804) (lf 26941055131661) (lf 26941055131661)) (lf 120410416455883) (lf 2007219)) (node (node (lf 1220629) (lf 8412679184486756958292) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 7453250300183650320406) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14295916739) (lf 3293453)) (node (node (lf 981886983818403986) (lf 1103478675795738646) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855787295844221098) (lf 8191183122324250886182) (lf 855787295844221098) (lf 855787295844221098)) (lf 1558297154224275530) (lf 3350935)) (node (node (lf 125905692565637) (lf 1103489673596534846) (lf 125905692565637) (lf 125905692565637)) (lf 11953940561512599404548) (lf 130307497681093) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p26883 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4fa304c6910c111836348860c8c1f1a44307452d8d2614b2294c6930a51149634985248a571a4c29543198d2a0c6218ec69506390c5e34a83168d731a3c35c46bd8d1e1af235dc68f0d752f1e34a8bc6974b018c5d24cd785963192634cc6900d10c0613d830099ab01e4073818502c9334e2f4802c99a319543664ccf850e33363b187538fce1d4a3bbc7f90eee0e9a0d1c6590d9906860d186cb0341332e2b686a30d6d321615880cf059d1d3e3a781cc98f306dc02d832718f10c0618082028873019421c4b2396460c9c5704c2398ae1df63e2877c8e7f0adc02d81b719261cfc6114743990a1d0a664c32518611cfe39f87f50ef11e6e3bf879a8e431fe43904cc780ee0314141803b0105049e0728126998b00a420f4cc38056107a660c4e7194d32fe0eb82068e9710dc2ad47078e96098a053c707014d32f606f84d7017932ee06f8cb989b202f239dc73b010d1c4e3f28712996f0b2405e80d9035132d605e80d7035132ce3c586ea99631c8c3c64caf80ae32ba038c05700e132be3758070995b015c11d8069000a0852626cc4d014d32ae1598c229953037c38047998f1a1fec3cc4701857202f2036c057014e1c043fc86eb00da00141064c4f80ae32a23c7c0a7189e04a2382c0a70e021c143fc87f50dd61e3c654c06b000e108a653c063057602f264cc057193132961938c30994702bc16f4c9b9936124a650c031010d1b7e06584cf0dbd327e264805707be109264ec05708491e863d084ea9937009405e4c99800e01aa385c70b014d325e02b81288dbf094402b86de8ffb1c04053420d841a085a3f5c7fd0fd619da64ac057046200d40344c9386d60e82648c6ef0eb1323e60f8070991b032411b82af1861322e02b803700d530c602b8c570f8a1d0c10a8011000a30c262bc0570de61c7462b4c4d989a086a3bdc7e50ef51e1e3fa87869913076415247958efe1e52643c77d190b1f14394473b8e76029a641c04d052632060ec82028e071c0c0534c3d86d6029c61e816498ff00cc02b80c9030a01ac387810498d331a40e64c7d83ae1c9a63dc6ef0df531e6074812684bb0dac12e4c7789f216b42c04c1980c630623b7c7fd0edd1d3e62887368dff1d3c3e286fe85b3035c14b82d898c3035c14b8c6098eb0aec1114c738ec61d1e3f3874698330aec60c47098e12029a3d4c7fd0f5131c6173830498df0b9c1b74c6d85ce0c0a387c70f0ff61bb2632c4db01791b9606a86e49877058c1738c648e97029c61d874a8e931fe43a44c6b8fea1cfa634c7370ddf1fd43774c6780b2029c627812e98cb0c0c5fe836e8edb1ffc3b646f98ff61be2613c677184e1f2a631c0d918c301340484c5b8ff61d2a626cc4d0e7d312e02d8c5a8e771c043fc86f68dcb010c04846db8e761d0c36d86e50dd61e4c6254c5f8e0a029a36fc0a70e021c1436d86df0dd61e3c625cc4b00d931763fa878e98b7075410b4c5987be14e421546e380b21b8a38cc0590196093405387010e0a1b6c36f86eb0e32315e0348003024d315602c812698a7135405e46e38dc6029a628c7f50e31313e38c8c4d8fea1c12371c6e30e0d1d6e372875a9897001c21247158ff21c52624c059006a0324623c069183f029c60f86ea8e4f0b1c031833304451c6e3f287268dc71b8c38d8126985b30b439d4c45836a049a621c7f90e751c8e3fd87229883076413c478b8ff21e2a61fc0a7187b1c8c61dc7fb0e0530e602d8235042a073439d87f90e6530de0e680a7183e1cca61ac0ab05b130ce38d87e50e8130c60938069185f1c54616c7f90dd530ae0e681050e6a30a63fd870e984f1ffc3f44c258dca1d0a106c743014e1b943844205840a00741064c2383aa0852610c0f303011d5e16780a70eae307e3fc8700983b012c0484c1b80c60b1c60cc1d70445305e00f802b0405305606d82dc98271ac41ad813905ee0d32608c693081a168c2924bfd97fa1db2607c6930ad21aea606c1e103c61a32605c68f0ae618e435b4c0982720d3a603c16303191d7e3fe875e980b1a54176831898072f0c0164c01871e044c60047698ffe1da2600c68f05de0d8c18c4bff8d2613ec2b585a5022a149a5fec7ff0eb92fee27b85168fdb0b9410883288f771fb433b47ab8fee1eaa374c6e90f7615fa5fcc7c10f921dd25fbc7ff0f752fd62c08bf38cee1ef43fb87ec8f671ffc3d94bf187020e0c17d827297df1cb43b0c7f70ec12fb601380290bd92fae0f38be9858a09ca045c08b034d2f9e1ca86cc97cb0b0c1384be3858209ca5f0c5a30cb2106425e4bdf8d221824363852497bb13d428a41db83b607641c24bdb87020e140ec8bd9858609ca148c1d9052209c25ebc3b3070115761f4855c97ab13741f4849297a70e341c24bd18d52156a5e7c7f90eed2f361c986cc97971e445e4c7e50e352f1e1c582ef062d2f1605a802c9787076c0ee868c978322141c688d6977f139c05e4bbd81e21432463c6a10d7921e643c838d118d1afe34786be97771a3c34f86ba83eb042c0fa802c8abb137424645578aba1a0c2ab4bb987c6128c5dbc4d509192ed610081f900592ece2d3839b0d992ec62d386cc84eb0b1413a4baf83be09c2322c4750c891f363fe87cc975b18ac5d24bab81f605ea5d4c6870d0618b41648222974f13fc280802c974b077c160822a974716b45d0c4f90afd) (q (ReplayFast.packedGroup 6 0x37d62d586d68c33186434647738fba1dca6f9c7d10be537c60f78da29a93133c6a44d758d2a35d23efc03100d631ec3ef4def872a0f426f6c6a30d752a6e0c58185153537ae35185710d7537a616081df0449379e6458de5985e31526f1c2bb1bc1079e027809483cb07940f3868c9bc3075c1124ddf81be13c26eec0e90f1d376e24784930b3e36626ecc2b7037e317a6ebc54d07d610e2556c497093a2ab26eac1c306f605e26e9c2b9051637460ec82709b9f373c532823b16e1373e1278235049a29726b3c5031acd37362ea85f89b97126424b8a7e9a6734cc2114dc9899635142144dc78c5608aa6e2c2bd0791370e27180bc9b8331ec0414cdf807e337a6dfc2c3017936f65dc8a829b77032c035470f8a261c3c0354db98b6206026dbc0e501d229ba387c70f020d12e625c84f09b6b00cc035478f80b21e3a6d9c055005936c6357868c84bf0ab40e9827d04bd36be0e080f3027d36b60e1837b05860f226d5c37b17c936a615d82dc85c3035c04a42db85c202b416d4da7875a0bd41bf4da58b4e023c0d44da38ba617d26d0c4f50ac6145a6cfc1130631367608d8d9b86c20c626ccc5030b29365e07681789b2b10342964d9389fa30426c8c4fd0a49363e06c84f09b1b036404a4d8b8ece0c0a6c4c6890c1d361e2ce84fd0a4d361627e852a9b0707f418d4d8186c20c726bfc6b10abd35f6358834c9af7104c6bcc4fb0a5135de27d85269aeb0e443664d7387220c626b8c4190c1d35be5fe8c709adb1ac409c834c9ad7167c24385929ad316846b3c1710b292f7e2098bde823b04742954d658bc2177c0164d6389fa164a6b0c38d0d991cae3b6872a9abf05440d24d5d84d60dfa6adc2e706e135660ec82728da71b4c1c04d5789ee160a6aac05b0f2631746128c5f001a085a6a9c01b040535462cf859899d3073467480829a9f013c0494d4d862601441044d4b84a235261ef8d47884a351665980689a87016429c87f5179604ba6a0c03900b2030c69f81270e2a1bda69fc18b010534f634a8691041134ee01b80cb04a201a269cc2b10e121df41d04d37818a126c01e80869a6b00dc2128d33996601aa698c043012534be15f84db0cdd34b60e080f302f134ae32e84c28b1b16345d54d29836231a2693c1bb064e3152692c13f0a86057a691c205040e0bc418c4d21818e00f424e808699cf194c6734d1f8dd601a268ec03500d1334e2f58cd29a3710e4313c6230c4e1a3268cc5ed0d19345e21c84669a2b0fb41f5868c987b01ec15a8c3c8e0f01ec15a836b0e0d344e61682169a231eec3de857e994313dc2bf472599421c9264ac1d1192a30b410a4d0f81be0b7a686c1870399342e03081c7017934260358d0798f60212682c00300d5340e32a86509a0317743044cff8efa0ea267ec2bf05b933ee060803100d533e62bd816899ef00d4035416586d606dc0b24cf5876202f2679c2bd039632ea5dfc1cb177d33c62b384fb182133be1ed842299db195c1534ceb81d604fa66bc1c700c2335a674c6f90e692efe1658bbe99cf17743284ce58e221bea37fc03101821bfa619c2e706d91b860948c33043912de5e486e0833b0674366419f81b2067c25b809299c72f0c1034ce18a7204ba66fc513020d33760ed820299b71c4c3704cd987c210e2665c3db084932f626b84388547139405e429f85461b2414f47a18f2e1e82656c1cd0e6e3286377806a993b073439b8c978dde01c2646c0d9096a025263fc65705491bfe04186ff04bd31665e483e78de201aa1f2c3e707ca1a32626c069185e3112624c2cb079130e63b4875c8e9b032c156803504fa074c12f874d0dde01a21a8cc250de601c21a4c3490d0a0d423ffc0cf18711cee03b873a841b016c10647fd80b631323fdc0c919591b7e03e86de8db7017436d47f9835e31220fac11703e9097603d825c8fef0ac416947f589a231623f9c0e718fd049e0d781268fe3019465e47e7835e325a3f2c1af19191f8e2658c9c8fbf01dc650406980ae01a2037c05700dd01ae02b806a82cb01e40b2421580b60852043c077010d097e03d825e82cf01e40b3416980f205a2213c05d084d109602e8424810701dc041447980fa11e2211c05d084510ae02e842a88530174214421980b6086210ec05b0439085e02d82168437016c10d412f80b204ba094c059025104ae02c812a825b0164096447780fa11da042c0770109098e03d826288f701f423d426180f609823e7c68f19951eee3fb87ba8f6b1fdc3da47c98fee1f3a388c7f50e211e5e3fc87fc8db31fe436c47818ff21e5a3b3c7810ecd1d563c087548e631e0439847c18f921f023d7c7c90f5d1cbe3e4872e8fbb1f9c3f147d98fce1f623cfc7e70f3d1f463f387d08dcf1ffc37347c78ffe1f7a3bfc77f0f8d1ee63bf87b88f4b1dfc3d247c58f8a1f723e1c7e50f851ce63f287388dbb1fec36e47858ff61e1233bc7f30ced1fbe3f886768fd31fbc33b46e78fd219da00bc6e7002d1b8637080168dbb1b7400b46d98db2005a634c0c900ae31a266ac36b036e0ad41d04cab80b632aa622c0e900b2311263ac1ad19a9302e0318c748d431a846054c0f8d46303a463c68f118d182e348860a86371a5418d4bad80c62eb2111c063044508ae031822a844f018c113422580c60892114c06304511ade34786b68a4f1a4c293413f80c2) (ReplayFast.packedGroup 6 0x3d9e17a83869c1b389c70687d29ecb13dc7b1c4f5121920de0f981f1106d3d861ab83029ebf09641534f5d804e09ca7adc6a30d193d6629c8a889eaf0ecc774451b8a361f4a7aac2e50d361b9a3cec2e5060516462c8868c8d731ab421b85548c830d7c35c44a1894219043ce4f53809a02621f8c3ef07e13d4617283069e9f0e2417a83ad07013d3602680929e970ca461c83049e9307c44294f478fa61f543b387af060e19d428c4f4581b2024a28dc7af0a353d0e1ab88529b4707c46d14f418d0a2f5a785c1011e153cfe2b1890e9e7b0fe45ee4f3b87d213742474ee99dd21b5a79cc37f038605ea79bc5a30946135429284ff09fa124a79ac6a90d193cce05784929e63124c26a84c4823b168c20d811c8f931f843e48e26982315d46084f2f97f20dc2796c2b904f13cae00f82089e5313bc05e4f2782723b72792c3f50c5e389a791c7af0fa53c862078e169e3f0d3478ec1c101e605ea78dc1eb0c1d3bfe1d98efe9e331ebc28c4f17805a0bf478ac5070d193c4e3b087bc9e2310dc7654ceb99d60572787c2d705513c36162827897fb2ff463646478f761f843234f0b8ece0c12784c1ff0c1d3c1e41a810112153c16207860e9e07056422b81549e03077c16082789dff1b5c3538d469dfb1a7c36b4efb81da048277cc36702b13bd622a8ad988b2055a56bc9a3144a171450f49a19dea16f42e589a095872b0c56b85c515b13bde2b1889a9deb267c2e28a209d6319e436b4d4b899e352a692c1c91a4930f60db8c3c8e0f06dc3834be389c22f8a627c0cd189d332611d8cc89c830ac47204db9838a36e26ecc05b1bb137260668dc89a8706f46a14c93856a324a74ac6571d6100ee01d8e949c7b06e471e4e2b8d2638aa25cc0d9097134fe01c8d3e84bb0ad412e47f7819e1fda3fac05d0fe93b560f08ed49d8701547614ebb89923aea75cc2bb1d713bce0e283729b3f0e646cf4e9f80723a7a73dc5a71cf536761c88d9c9b8f0b246e34d678b42359a093c059024d2f5e1c48bd69db70bbc76d429185860a42778c3651bd516360e2858c833f012c0cf4beb8c9a2faa5d7c2c1175d3bbe2ca868b07093bb62738eeb858a02f2771c5791dc53ba6342837e9dcf07cc1434ee583ae088a771c63b1d1d3b8617a834a9dbf159c2924edd8ade155a76dc38b06fd37c63188df09db30aec1144ed7804e006c10447058e0a00040078d329dab0cbc1134ed383ae089a768c6890c593b3e2ee86530c153b361ed842699d733ac0af4c8584fa32126a3c4e1058a193c33746db9a8e1b6a71cc1d51c713b2e35485030b6215526ccc5b11b313b2602881209d8f0fe46e64ec581b60b7a5edc38505162f6a698c0d51a613b0e14586051d8307641034ebf89fa165275ec5e700593aee1ee849708ed2f8e3278dda9697077c5f14311969608dc1884eb98c3e08a275bc0411d6b17c41ff4e5b872e396a759c0cb00d13ac613582a09d5f0aec1124ead8b4e06a228ac4f70a293aae61282169d5315ec2dd43738b1e05ea148c373052133a60618ce89d4f01840ad4ea5837a3a8e29c812880330a5400c4ea183763a1a188c23116ad006600c80230622080a74fc18b0186021274ec6b106a53a6e24d808499cb00e40618ce49d331a1c2954e97864e1f9274ac283010d3a4e1c7817a9d2307541064c4b8566312a64ac23119293a3e34f86b697631a4432c8bb09d1b1e4462e8bc918be002c0944e8b8bb6182a744c6870d02156a532ca6514b93a1e15b8ca49d0b1d7c1844e838b4635da740c65d179939fe0d78a6c99cb062c6724e7d8e2a315273dc65d011e131273cc3df08ed37760da8ddc9cef07cc2fd4ce5810a33940834d47802a00146a34803864a200a73ac03700d639ce1ff87850dd939c62cf8d749cdf196c5e64e6d8cb61b32735c365177539a6352835f0d7534d629a8aec96db0f6c69a4b4b9696090c5b64a63845a08c45314c9199220b42613c2e503e2174c6d1869b184d399e3c283fc9ccb0d9470a4a65845a29926d2c39b1b492ec61cc8bb09cc702cc05482de9cc30ecc72fc38907a539762d086cc94932d3411f8a489cb7196c0fe8e599b120c5a534c23114d1395e03280631cab176c3164c4f8de21e4462746db8db6085a729c27904e60bd4728c38d0701393e2d081a89c9b16942924e4b884a029410b4e49803e00940158ba70a51391e3108de09c8b0f8c2464c37836230da6dcc3b31b71390e60682229c83093c1694e3f871e2ec271ec57d02d10fc61f8868c9c77163c2ae4e398566087271bc0f70a9a04fa71ac41d00a2183a719c0ed030138c63e3875c9b4f0e246d34e2f80c602f25fac2e902c62fd2716c3890d9938ae27d86b10d1932f62348cbd08d938a62b98c109c4f17542f94e258d560ee436b4e178bb6385a087c2f3021e0c6a320c7c70c81388e1cd865d011e0a92710c407082e00b2662c01b1989387e02780989c3b175470dc5f51b17362c3ea4e198aee1aea689cd1300d1385e31b8608961b0e4418b4a93961a2a5c24b8a92961b126424d8b0c9c2b1a7c709c5790d7538461fc8e0f8fde38363d785149c1715bc2ac4e098bea381e3e88762860b0b941824e058d5a1d2a701cac1030e29ca700c5d50be937fe2ea825b0c8537f62b484fb0d4635e42ad843f0d6d37ee23a86469bf3145c1828df78ece1ec258fc25b163d))) (q (q (ReplayFast.packedGroup 6 0xf0c0b583808c0713dc27c89028b7f0f04162837e8a77169429342eb8a760c0a045c08b17fe0bac2df86030d0a0e3c5f88fab1f09180e1c7817117e11796356868d07f7179475e42eb8b7e022c2d2838f0766045430181a8824b159c6bb4105859a0a12045c10501160bac48f4105811622142df8125020a20e444184f701161f24354838f17e23e141fd81610b5616043de8761114607cc6f7835506060b9446048838116359c48e48398116202e1d988f8901318c442947c99ace1aa4045838f0d2a0bbc2df8bf107663e140b0816b1db616ac2db8be91f0e0b145f58b4b0046076427985490a7a2f1c18d866f01fe0f4c316814d197618bc23283f50a323c8c3d3891b08ff2fdc7bd43fb871e3e3a1fbc7c917b10496045890a820b16fc41c838f17e205c40b083b30116060c092888d020a24541c78bf102e205841fb8883123622fc0f98c770f7a1d8447b43f789ea175448e8c770f7a3f0446041259206242448288b30baa13e463b87bd1bde3f041b08898820b226c44e880b101222844438ef709ea16b463b85d50d3a3d5c23f87bd07ee0fec09287ab0f7604146d0488d9f6616fa41cc3b3071e1aac1ad8f6e8b7f23e4045c08b1de216fa3f4cdf70a311ed67cf875c8dd313d42ea8e0e8b7f022c1c78bf102e23d02045c2eb011623b22cbc5771d1d14ee7038dcc88ff14ec2c0411d8d3e3a3c35d862f06aa386a045c68f071e022c2d286cd05d6197c045880d11ea3d0c2ea88ad18022ffc44888e705ca1a7408e88eb09f21fa43e88f24823b16940b884fd08fe166408e8bc4811730042cb88df01161a7c7a187b50ae23a3c35d862f06aa23d441c84f711b60fe423a8e0d1c4e16fc37487ca90732364455888d10723b1c1728d8a8f6b23d42ea87b50af221dc46d88e711223a3c0f985630c5e3ed23dac8d91156238c44683f905ca158c34e8fae8b2f3f1c045c87711be23d434f8f43115a300444881f305ca022c47385710d760d5474783030c5e1ed2045cf43115a22442cb88eb09ee23d42ea85ad1f821ef42c0816101153f1e34782eb0b420e3c32f86cc9edf0bd47b78ee0811b0234756483983e220e27e0c2e50d3a1eea3e7c5691aed1af631c87ce8adb15b435e4fb7822a15dc2934bd98baa190a5e2c4831f25165e3478e3f0b4e0e3c0b885968f6b381c700408b8af23a3c31c869f0d763f0c3478e3f0b4e0e3c3da808a8c2b1a6c1088614816b139c77e408b9f8a022c34582fb05fa02d42ad8065088a10bc21f8bd5097e023401640b5816a19bc05b83c10b763bf205ac2fd05f6138405a840308222f1205ac4ed016a1a2434585a7097e02347c9842d07e5022e2d3838f17b20e141c08fb700460b0c1e18fc101153f160a181a49f8710347bf47b58b4e0e3c2cbc47f0d16354425981a688ff169c23f838f17b20e141c0802305860f0c045447f8b6611fc2cb453b8f6a14ea7e0c5b70866155a7dfc4df0b753ef627083f109253ca62768f28854701941514f9d886619ba791c5191e46389a7abcf9d1ef53c962bb8f571e4a3a3a7ddc1f30f393ede5ec8385004e3eda7dccd1508713ede015850d03c93ed61fc85151e4617ea706c3f91c193ece1778d9e85d73b8c17582ef1b3e3b8c47c4df985ca13dc6fc4fb18592390a7d7c4f51c1d3eb634e853a97d30ecc5f48eda9f5705ac7c54fa98c761f3a7d3c5051e693e96282842f07e5367e1b08d9e9f47137c2484fa189aa1242614cc290f193e7e5fb85809f3b1ef43d585149ec30b940f68f609ef338843044f71882e18327a1c3bf1ee1336e0eb862c85d70e3c175817117e223e228ec4df091d0bae28e88a2820b0bac66d81048a3b247428e8f731e8623e41d989251216230447e888509ee0b9423a8e570f7a1d846f783551ef221a27ccc43708d53e3e09c8f8e91ef0b941c7830311ee0d547c64f9183b23e427cac5db0c1935b61ad8d6c9f031aa47c24e578afe395c2c14f439e8623e27bac35b1ee93dee27b85809d3b04e474e4f75875a0e3c1e84f439b4e2d2c3558f7a9b631a442ed8db09acf16c46b348af9e8622ba7b6cf9306fd3d0634f8f8509ce3dd42dd4e5782c23d02301c37f07a617fe15c80d705b914767b6841d08160e3c2d286911f321a7c36686030bfe14743468f8105fa2f1472b8f949f373e4c1c04f418b563d0272bc0b31cae19ba7ccc5a51eda106408a88f9071e0ecc0d483d301ae079a7cbc4fb1e693e561c78f93005a05bc5ec4f9385f60bf40164f419e823e127c6c3b307a13cc679884c29edb16947c684fd1ed93e362d28f8d1ed93e4615c82729eeb07147ba4f8d9f260e3c7c683b31f213e4e2d28f6d0d063e147c8cf5711f13e3627d8f8c97e30ecc5f882c507053e3e17a83bf0d563dbc1a94f8d8d160e040e28f8b89ce16ea7c4c0bb0b753e1e1bf8beb0d193e161d986d69f070f8c2474f818d220bec2f0868c9eaf16947ab4f7f8b4a04542ba852c9efb04540d4451d8d06147435b4f7b875a0d6c7704f7983da0c0a7bbc4fb0ad214927bac0b703962fc2790c6591e413dce34886591c7d3dc635282f5071e0dfc5a58f709eaf15dc7b9408b811602f23dac7b50f793bfe1c48eff1ead3dce08a852c9ee30d7c77045e78d5e179c3464f6f96960dfa5ecc38517b20e027b6c1150a5520e60f988389ed71a241bf4c1189fa30427b4c5750a4d) (ReplayFast.packedGroup 6 0x1ba4d0c561134228744ce50a18f161e0a50ec5c10b96287284fc4af083d422e234846b2116427625a8d4ea13710ec2228a0ca1331a44347882ea12f1a443478695113e040441750958d1e23e2849c0cd1915226e347869511361a3c3498903020220b27e6c1a9106932de65b868f122932de2b08cb71f994246219908f89ce155265ac6c30d8a32d27e6c62f0d2219ec33c868f0cfa205482084371f9a156c2aa862d00ea04dc273908d859202f265bc62f210e03fc36186910cf619e4362868f0d2a19f440a9041114610dc080855b0aaa18b441a813709b232da845c0d901aa11aa844c6910d1e4102843c68f0d26242a7f9c03f1fe5421638e832719fd420e29a8533142542063578352a0ff0b9c12d8370a0fb0df42c68f869c3b07c41ab82e51c3941ee2cd8d2d0abd2f1e1638c1b04462f1c0f08b0d079141e61f7858b092541de1338bd2a0eb012c04c507385e20c5a838c65b03fa3a2a837c5a3083214927a0c6a90b721b5a5b8c1c51e812d7610882e9065129965ae8a65149d2d765b8823704622d725b8cb5304862dc251bc05700b2017451b506d8056008c00e838f1ed941ae0eb8d4ca0d340b41218c90a0cf13ec832c6b10272156a831c6930b3a1b32830c6c70d960a927c7c0431f1d417e0a18d76a0bb014c292505b8cae09ac1c1837f0d1203e477986509dbf13ec76f50598642415282bc6c50d86069282ac2b70435297e3418a5ea0a7075c1a19051858e088a827c5351fa139ce01b83dd093639cc826c0c100d1412e0d880d10e152e4e3378b5589ce1b5a120c24116aa412c5c9822d17012d565aa824504662daa5aacb5504722d22120c241049e092411e8b468483412c117824116e1412e5ae8b53046a2d7a824cfb30dad411e2d1852ca0834104434504590c621140f9883ea08707b40f7889ea083247c3188922a05b00d4816503f84a201c281ec031010540ee0748128a0732f0c6a65037857e32ea81ac395034d40ce0f282709c8b137c7225031835e32b2817c57b02f52b760d88adca05b090c034502b856e1e5a814c3df099e1092813c0f7027d3e0e26a8f8286df0ba41b75025838a05e2811c0470412080c32d86088583077c1608222a04313741f48438a03f3554212901d801e0054106501b87c6147280cc2c904510c160808304a02f04e40ae44eb899213aa80ac5690d6d15b6351856ca0273734016810b063140461ac8391201f0ee41e8500d8236402e2ba8528a0130edc1ea50078a0e156a802c62b08d1400e2548d8e97f32fe42c050018afa2c82136c26d04ca022a00bc795002d3ffe02b8c4697cb3034113438b84060e2c5f247258066039c0c280c90e4a059a75bc4971d6d3ff60de85331d793fee2698cee9ff3132c29a8cee9973037402f81cb19713fde26783df0845342624d8d088e1f00cc3874ff5836a04a2670c1bd19c13fce1ed851307f93afe2ce8ebe9fe315dc5dd4fef836232b27f6cfe918e13fae1828fe99bee36827f3c39f1be93f960f882ea9ad30324093803318b11b4e342868302e235a41c786d29fc7193c2474fe182c631da7b4c5a5022a3da27efc63f0cdd32b60648cac9fbb16945f34fd38aea3f4a7edc2e70dcd35761c68d5c9fb315e47474fd786aa38527eace990c1d3f4e2098d909f6f0b140f28e529de318ac67a4e958412081c1cb82ed06b20c62746c5a51f6d35c632c8d70818b0e3474a403b818a00ea69fc0c31a7d0e2e1c58ef09b2316746c84d39836234e23ffc2af0ffd130602c8e8c897f130436384be9c830ac4384875b1c813f460d78ebc9a6701a40028216989f313c5e487e70026000c6994fcf808e300a7e6c4370ade11aa7e5c2d705aa02f27e4c2cb1df91f363e685fa9f8f04046384fc1872e1b322dfc2c50b7e0e0c07c817a9f6b0f447d9c3bd077602f27c6c3891f193eae09c856f02b53c3e0448f0e9f3f1a0c34280fc9f1f035404a4f738c521a327b7c4fd0a0206020b7c02d02de3e6a1f9c50507e53d8e12d82849c6338c43214f57883213127a1c40b09fe14aa78ac6ad1e293d060e583809e4b096c1b64c35816e30d2791c1d904ed3bc617783189ddf070c0c04d53804e354a76dc3e300593b1e270848c9d7b03940944e2d819207326bec3ef0919324e09c8be91afa0b1c1124c8781ce05946438c929bbb14e46ee46038c063d8c482416d82da1652713c6af1ace1a3270dc1ed18d9383607b868c9bdf359c1a54dcf8d623c520ccc1990d99373617882f30059359e17b8d66991b013c6464d8b839205726b3c2f9005933d616482249813043c18d82f1005930065338b93046e2e025f5c6b10a0e0be43464be98d6230225e2c1390691297e345834a91ef0abc64a470580ba1c1247acdcf04a6093c11e8a5091c703bc078868c91b7195c36648d981f61a321d7c3af16d608fc52f46418d4a1902457c5a10b251c1e0ea870691570afc16f43af847209445294025873609ac01281710b423bbc36a8382804b177432b826b0ca213847b9848d07c61824012863b11f1066e4578892804b195c0cd80250d22195c2d38bcc83371a442d08e2c804b09ac2ee86570ca21384348848d004a09ac1cd865711420ebc1c1816b017a0b54152819b0d990ebe1d78cf491430e6c04482d70549227625386cc911b10bc235488383e607c441f4839910a07cc45147c9871e)) (q (ReplayFast.packedGroup 6 0x29c4098813500c20c7c05184c7028e29ec2238a81099e134c5418a89017a0b2416282bf14ea29dc53c81d5046a1ffc39f81831de629ba873c447150143962668a8900ea2efa6d9c247046229ec19b8a7487cb0f946d950e380c6252c816806914e600bc0eb8037005a0f9453f47a381a61e8c27550e1835e052453650df8daa2a2286ec6d507a1436e23090d98b962a1a86bc27d14ed20ee12580351a91183609f8a6c8a8b075c53990d703be113454581e308821834812883b0a8a329a41dca7714e629e414f827d1075435e0f181df14ee07ac06d8a79053e09f4226844115161834812883b848a20ea7accbbf1eb132e62698cb9151143563ca8ceea1a7033403450d183ae3a52867cee514e543367dc8a80a19731145374e9180f63a42864c31f1a3f29dc6d68a6e8ffb086c3fe8c430002347a863ca7f1f07128c7c14cb9899632e454250c58b1e2f52861cbbf14f9344e000800d1a2543060388a269c6f04fc71b80f50c4d32966528a6c9d5b0e3c75650bf858229da85ecde914ed42ee53881b3036242e654490a98daa29f26b7c14714f5186e6b78c6e8c33186c30c454f873602240d44545a1520f1c31590188a7f151429f868c8a9315242a78c0c952326d44d7849d129923d61c688f4951b2a34140827d15212a36546827f15e142de47088290202224a85ac5530d19372e1ce86cc82db16840b64acf9b962b3a569d0b515a6126c54250b5893a125c54150b386d6098a854cf41215d25e64db8979136242a44b150af89ca42ba858c6910d2a075c10450af9de218ac0158438a15b06bc29a812ca157039437150a98a6a005a84fcc990fc5426602a841e8fbf03043ef509180960482843c04f0d221a4c843508f80a60482843c3e3213d420e36a89b889d7125c2754cc38d221a4c00e8cc29c8b005c600c68f0d261a54600856311313006348868f0d26158c0814bd38a66005a5afc5b91c152d4e4c18a1112de420c00b4b478d1e1a541b3819b12712cc6347869506ce066c4fe44c18f1e130452ec013084529165228b5f170208c45334a4594ba08fc1198a4494bb2d241258a52948329745a9825314812976123824914b923d65e981c306fd0ebe47a83af180129960e2858702f92946598823f147528f612582331479290e07c8178909f29945288b471c8a29945288b47148521064208837109d29465328245049608cc5284e45847229022c2c4ab0b0a39125f8c38917e13d8e04081010321380e2098ede976719745d94ac189f23d5255fce03157d2a7654e8b1503122b025a3c23f04a2092c5a34ccd9c3633347b14ed18d0a3b42812ca730be229fa658c38907051fd63fa8cb11c793fbe281859a9b2b15cc6ca4f11805600a417f4f098cb218220adc10d026615ac0ad4e998b46106474c8d709aa300a42848d51204a164a6dcc39b215132de714840d09fe3cc265ac38d196a099c7b64cb5805a05dc7cd4a0f8cb6107478440c584d60e340628a09854e035c04949778bc207dc6b848ff86fa1a32474c6910d2a282244dc9e3087e279240fc81f1131225e270859290af075c778481f87f222523e6c27b040919c6219855a8657033406589e88433074411882188207241c0f88858802f1a5434788a3210e144c07f8017196e23a4081856102ae415c6d781c10d8a1a3c0af869506ce018433c867d06560f4c338855509ce0afc65a46718aa2215a195cdaf0d1e1a541b385610cf219f444b8daf01e636e2081c8e9103e005c8438cb71136040c080868f213207c440c41038ac203fc0ab813705ca1a3c0af869506ce040c080851300c2048c1aa867f21321f343b5832b0ce21a6c2fb88310faa3c443b38f1d18da2f5c412432b8d1e206434886790d8a1a5433e832b065a0e7c10883d312ee20c41028437211e3f2a474c0ff0ac2005c0af835b02ae04e434788e8903f421c080856101fe005c0ab815f196e1b0c36288ff1b5e3f1440f48ff8d1e03fc2b0815f0d2a0d9c08181010d8a23fc1e986c30d221b1434786951042211c45d81a903e225dc504c297040925de498898f1fde26b247fc56101fe055c099868f02be1a541b381010a26158433c868f0cfa208482b8db9112f155442bd09b134120461e98366896f032403540178ac203fc362868f0d2a005c1aa8159096e01d442b813903360f5c1e882bd1021215e34786931205204633c867d2122342a25bc513196e12dc229845f141912de65b84b71022215a409c6110c79204622c8810802f32dc00b8513096e204c506845310af172c50f4813996e005c28984b708b2117c408c5cb141112de4d184591331005e65b85610cf219f400b84b71022265c4d18147089a156a408c017196e172c408814713fa117c4fb48118b9612dc65b85610cf219f42ad844d088e287a25bc6910d261a5442b88ff03e2225a00bccb7002e12dc4dd845f0b9626d225bccb7096e27f40a389891fa21ee638f87b90ac912de34a8691008e08240e7845f089a116425b81470b9627da25bc5610cf21a4c33e855b1022204c2e58a09141e261401f83db01ca12dc82740178d221a544cb89a3131e051c22f804712ee2674104805901ca073c0ec899300f611344cd8459133200fc7fc83db002d05c60b88f4ea1533f2c1e950a799663fda755c26b1b4d1e4e3c981d1055e3aaa852c1d121470abc10b4a1d9966) (ReplayFast.packedGroup 6 0x2a142298a269bcf29cc125824319db2a2c6768a78918f0e7c05b81c114de04d40a38ee50452088c1608a7b14e6187c0f08a77070e2a2c463836b0492212a676c0b9015602dc30f8cfd05be19bc6f4839319d936f603c86e290af289c0648a7d035602dc058894b22323adc125825314e629ec0eb8ee51bc6215c19c832f063e18443128a810d1a444454481c514de36dc6228de70e3e2f2453f87950de20f94035850b000e1f8c2128a85099e36f275bd119144e032453e81ab017202dc02b894b1d6e0c7c60c8a73006a406411182c100d21844314862b039e29dc37586ef181a2a0415a87fb0e9235242698a83151241e40e2863f216629ba75bca27019206ac88e8a73006a31340348a6f0dd61bb40e287150f0a2a240968c550a5e14e4299801315022a1c315843d2042110c53f8a831d6e2a1288eca27019229f442b8a81222201c454486eb038a446e38a90caa233289c53e81ab016e29e41589117063e308a88bca2704a229f415880c91dca29cc01a906904f609f453b81df175a2e941398a810c22193c6a48a82a22b40b45395113858201ec53b4c238192094461183a8a22303240d580ab016e14e4269870505620ad453c8a7705160b72887c43b14fd443618f82229eb329b4011c1df14ee075c5398023221a18ac1688f5915014436297802b22163834540510b89ca10e2884c2ad14f20b440f1483b9076184480c5107838e04fa41dc09b220e29e460c883b14e5441e15690be8fff0ccc3ff8a7aa20b0ac453c80df09b6329a881ca6d14e236cc15d831f044a184488081591e0611742258a7f150a2a041ed84cb084a1e445e48c45025a29bc29c8a89038a139c868510181b60aec1ad82dea1ff139c87ec5c3151143ee16484e50cdd42e622e90b9150943e62308a8aa1c30f7c21250b98b9e29c271bc00b18a937261938cab0e8a1e5429a8ecc8dc306ec02c83270dc2317c6338c6b00220872370c00b001a1b826d9c1af03621fe6536834314f90b4603d862b1502017430f8a8b017e02bc05580ad05a2289c06e90d1150a29c453c84cb055a09f4122875721c24362168c61f151602fc01a824b00d21bac37987f90eb629e4156827d05a11fe606f8a850ff2132c67bc62b15011fe653880df150a02fc05580350c2201ec4a58cf71502372429787f9056a29f431286291b6629b4706c53921bd36ce1a1813f01ea38323fcc0570ff21e5c53681ad036229bc53e83431b5d33de06f8a85006a434c30886eb188633dc3158a7499ef074c1598231042d30b606d8a27006a037c54280bf0156252c05284c9099613345418a81151215448108e370c560c7c6d98a75042a14fe616806883c7036c5138a7101be2a1405f80ad217229d40f190f70449078e05f80db144e037c5428a71217229d4056853f1502078c112453f94e2036c51381af00ae037c54280bf189e14e467b8a890dde1fec85441e3817e036c51380df150a29c485c8a7503c2078c01580af129610e429f90d8a1ef252c26484cb099a2a0c5408a890a92408285cc07b035e0acc11887f91d0e133485c50f5855a09f4834460d8a5e14e430650f3836629c2878c78b0e2a43c418f8343025a29b2878cbad174a2a043088428a1df154454450ed817e2a1406e8445144e40fc54550d180be036c05e43a5863e0da41df83a514f90e8654490d10a622a1c53881b3029629ec621858b063e015c05f83a114fa0d0c53a823b21da1e5c0068214a1db02bc05580a9195243b21d0c1b3179e162c098831f00ae02fc05583a1186e29e406f90ed8b8a2a121d0c079013e000453783a1195a43ae1b490e9830605e2868ca890f16162c05f842321a2003c0038a7b00d60cdc19a86ef14ea376453e50d18b161e2c538835500ce057c21183db14fe17142278a84a11b019c1aa81550b1604e40af80df150a02fc75d843d15020f7c64f87ff0f2a2a2c37a807119ee01ac11d8a73005e29d430290d09d77037c5428a71017e02bc0558a7f19161bac3c08ebb0af617142dd8a88986f06c415887968fff094c2128cb300e116461a18a7d05920d041a3858b026204d4030831f1296138405e80bf14e21ffc53b81df0c9e351c7de8e530c4a16423ffc1b100f60ad40538c370ef6060c66a83a114de0da40bc47fb80f60ad462f458b826a018418f84c70e7e289c2c590eb0ffe423453a458b8e7e289c04e80a502720c7c0a58a7b0b162a1426584c915022a0c21e902114fe18443158c8b14ea1bac11d8c430435162e39f8a27098e04e409a894b08862a046f784d3099e2a2454187fb0b7629d4355858b06820b24346864b0c4a2e4a39fc1490e7d1fee03380a3014a0c7c6f78a7d14e243a40a58a7b07521de43778c6b0ff54396616821a99530abc1598a79195229da6f7c4d321bd1cfe6f78a850e7e29f42238a81059632e26f7c1470272018426584c915022a0c1f4902121ca1abc31580731bdd43ae03a90e98272131c4a58a2702be0cdc19d8331066a29d453e90e90e7e08fc5428a8b09962a0430e8fb8a1d3289c09c831f013a131c4a5815f06760cc419a8a7d0e7e2a142658a8100e23ee4375861121d11cfe39f80df01ba29e4513815f066e0d6c1af8a75046e214a39fc13500c20c7c39f8a2702be0cdc3ff8a74a1d3310c82a47ff813a029426380bd058a0afc53b8a7903aa08dc1a882148e7f)))) (q (q (ReplayFast.packedGroup 6 0xadc62f8c6b064e087400886e2813f04d4542820f04362a040118a7500f2027c53781c1038607145368a7d15121b842998be388962a1a42bc135150a083c0118a7510ae01e4000800b14de07040e18a6d14fa3164693485794e204d4542820f004629d442b8a8b047e15143e2485794e204d4542802314ea215c15b884890af086c540843f14fe04d4542820f004629d402d81ab0c67317c3778c8a843f322c109c43f14fd083e0688a708163086c5408135150a02c45138a7108964362058c21f004629d415b8213041e29f412480b0843f184410d8a81004629d442b8a8717c629fc21f8a8b047e18cc000821e97c7008c53a805b035600dc645821f0dd6084438a879700f2002c5378c55038229b242bc21b1502008c53a81ab089210f45458a7f047e00dc7ff807d00f22a0c537902103863d0210dc135150a086c53681c921f921362e28a70843704d454284cb004629d40d58a7101a2086c29c8a890396071453e8a6f1b6e0adc1938dbc843704d45428a710436212653e81cb0f8b1714544421b826a2a1453884cb01a2313c5138175150e008c53a82b70dc2184c87c417594e23fe409ac02314ea05d45138a7110922a2c10d823d14f6054c0a38a87088e1f145368a810f222f2409a421b82ea289c5388caf150e215c38f884d14da439c09ac02314ea42b409a821a909b05d4513814717c621245458175144e008c53a8a7b19da29b40e38a7d109a4162676ccaf02460562657c17508ba289a5f1c74510af1e543e2c849151605d4513802314ea11742238453150e2a0453f86131d9a14c429a87c51511213630990e6909305d422f8a268f8b0724536417582ea2a2c3e28a7d038e070c0e58a7114da36dc54480c908a2111453f8a81006e316475247c58f8a29b453881c9151205d454585c10fcf116c54347c5804629d419381ab0f8a31e40968a6f038a2a242998539150e110c54047c5804629d419382b7035633fc38e417582ea07860648a7082eb07840118a75047e06ac0ba8a810c26407c15b8a7d049204d2319c02314ea08fc2a28633151105d60ba8a8300fa008c53a823f0a8a2a240f08443150e18ce03886eb0dde1c546ec8a7d038e070c5368a6f0a6636dc7fa4175804629d411f854503c210ec53f8071006e1bac37987210f8a087c15982af14ee29e432781751a5d087e0118a7500b606ac623807914de07040e1821e82eb184421d8f3b17aa12940ba81d9204a18ca0bac57b035602dc13c827306d205d4537859502d21a2c0748e51038e29b236ec1e504f107860118a75047e02742a28a8909a62a040f08cae8a8b008c53a81ab0392072c5368e8714f9087e6528a7c84370c9c53e41e198861c8438a80a5004629d40f086111896085c10d8a77039e004410f8a6d064e29f40e58a7115121f9c2998443150d087e0d580b9016e07040e48a6f1512134454183e90c9e09e4249836919f1078638a8749013a008c53a81ab043e29f40f08a8903923a1c536421f838e070c0e58a7114da36dc54487e709a214bc8108a8283c30274052802314ea06ac05c85ab09a22a0c1f49021194a07045378ddb17c618fc53b81d5216504ee0678a70826b06ac0e381c3039629b46db8ea3151102c60e381c3219629b2011c0230162289c09a81e0816302c40118a710192070453781c714fa087c05580b700d21bac37987490eb604ec11182c1039e075c53b8a73190a097453c827b05b904ee09a80228163008c05b80b1129600d401b8a7314fe075c11282230d5e0d0409d83e484932f2437880708047008c85c8248804729c45368a27043e032442681d703be29cc53b803500d21bac37987150eb6008c53e8857190a33b2011c1ab0386008c6db81288493087c05c82490a8a2132124c159150e29b40f0831f14e22a04856871d0efa21240f08333063e087c12481df109909260e28a6f14fa335453b41e194e2087c05c80b704460b040f085451502092436e81530b9a2a1a463ca8714e221262e08a888dbb42e40ac424994ee071c0e081c9026e052453e8a6f070e2a24543836b0a62212210fc21f14da071c53e8de70292231a10fc249043e379a260c71f0f2a10a2124c0b7045218ac05b82231bce29c41608a7700f6075c53982290c2206ac540861f151609241228a7b14f2054c54385350dba2a1406884cb085213043c882b5179229f409481c31b6d1b7605b822302a62a1c29a82290c520b0453b807b03ae29cc0e7861100b2114c53f8d0f07b6010476683cd0f1a1b746db8eb7838a1b5a10fceb70c3e087c0918a711516440c53c824f048a29ec53980471d2a054c1ac85db150e408c2298ff98b962a1275bc0b71bc208a4539831f1d6e2a2c124824514f6440453c4eb794e2118422c844d08be2a1c53f8a81150a42b45e58ff89bcf02dc5138eb71bc2379a75bceb72223187c5454eb7944e02dc125825314e629ec7728337066629b442b8a70909b02dc112861f1de22a0475b8a8b016e088c18f813514da213429c8a890396071453e8a6f14e2311442b871d22061d6c3fb8a78909b02dc111813514da0c7c1128611035604b438f8bc90f2a1bc44268a2700de001c213484d816e088c09a910302a640242b7884c9d6f02dc1128ef11502088c18f861103562a1c09a8a6d0a6a04b438f8bc90f2a1bc42138ecd0852001c53f84cb00de) (q (ReplayFast.packedGroup 6 0x29b4014894b0c3206d453780f901f6346c0798a6d01c614bc095461981e629b40718c548bc708fc3fe447b857e03cc53687f501c6008401180bd21a202fc5138a71035e315437183e7979200041f343a78c560892190c027221908d618f822681ef1ca43be832719a903ce3fa80e30052252c07980f501ee29bc03c83a708f60afc16582c5059229e453e8a7714ea04ec1b5805b0c3208d45408db71512308c5418e3d09a230fa11ac3a7057e29e41648a75046a03cc53782cb14fa0b1453b836b027611ec3fa85e319560c8453d8147144e01c43bb86ea846b08dc11a8d6f144d178e1d382c914ea016c0798a6f059629f41628a7706d6075415f8a79027611ec05d80790fea038c014873d18d6316c3918c5f04c605a4267863f0bc518661d382c914ea0b1453b81d5057e29e409d82cb14fa02ec0798a6f01ee03d43fa894b0c22189c30c8a81151608e467b8743042d178e2bd84931505084e1098a8a88f70e9c05680f314de00840dc81b721862a221d3c6330042008c3a080bd017e0e9c53e885714ea016c0798a6f00f203dc07a87f501c600a4013894b0da21b543468a890372379c54184d10afa029c385871b0f861e6c71e85af06d214bc23d827914ee3a44308866e88f718fc2f1847b22160f7c54046338e820e9c53e885714ea03cc53780790fea1dec5458dcf150210fc222844d14fe2a145138a71035a18cc86f4dcf805203cc07a80f70e82008401180bd1296215c53a877b151618646e780bf074e29f402d8a6f00f21fd4368868d0daa2a240dc870b0f3637645418de78c96379a6ecc3df0afa3f7c23d47418e8233e687f8a848e8302bc1d38cd714f91c1e11f8070874f215c53a805b01e629bc03c80f50fea038c013839f036e33fc3a0871b074e131c27284e709c21c2c5408a8915061e6c2be8e3d07be0dac67c847a874f1d0438d8cff01e629bc1cf885714ea03dc07a802712960e9c30886270c322a04545877b19ee1c1c53b4cf7836e1fd4071802903aa0dac7488c4b02d2133c39e857b1506316c249863f04c51dee0118239047e29e48688a268e0f198467b43a78052376467f80f314de1fd40db885714ea03d407b8dcf0e821dec1cf80270e0e33dc53b836b074d1c1e02d894b0c7e1b3c346864d0e0d376667f80f314de01e43fa81b710ae29d402d802901ea03dc6e7870b0f361d0438d839f01c6009c4a58a891bb22a0c2be8e3d06d629dc67b864d0c7e1a3423d83df1502154c8854dd994de37646f3c493091e167c2ca4dd980b618fc32787078e0e29da6e7c94b1b9e2a2426984d115022a0c611d10b184642d26e7c94b1b6e2a046e784cf150536de2a8910a8e8333fc0798a6f036e215c53a805b00f203dc07a87f50042008c4a586f1014e131c05e8db715121d0426584c915022a0c2a8862720411d0607a80f70de203cc53781b700f21fd442b8a7500b633fc05380210046131c05e8db715121d041cf802712962a1465d80dd14f2289c11b90ed1502133c5418dcf0c22312c53b864f19ed373e3378dbd8c961b3c3464db7899a134c5428a8101be43b453c4cff8042008c05f820f017a136c5424cf98c7e29dc67bc2791ca209ca42bc13110ad32a654280df01ba29e481f8a268feb1fd43308ca90556009c1124ce18052009c6e3862b0c960be46e7910a90af009c111412f99f204ba3facca90556038c01387f509ca139c2708a8115122a0c67b822b063e215c536853919c233e65e58ff690af009c65482ab19ee08ac4a580f301ee0d1c1a18a7d1f6e215a67bc66b0fe933b66a18a6c8feb32a4052809b055600a400d8021004e008c4a580bd0fea09e453b82ad056a29e453e90d1144e0894308861f0c4a18ac1688a8b150229cc63e8c1914f60c7c71383430ffe094c07d8a6d000e313453747f58556008465480290036009c4a58f930fea0894660c6251ee51fd6014802100363e4c1b48ca90556038c01380f70a1603ec536849314de2a0c66086110c562a0467687f521bd33b67288b4b070d330611583bf1ca63d9a654c02114ea0adc53e8c57150a29c4634c6d50f89315e01184db1951308e270864b1bb518ce02b84cd041e18ca3bcc63d20822a2a1d4c4e71c490e9653881af063e02fc53c82c90046019c07083a514f60ccc53e910518460ea454587790c3e1bbc6f09114874b06bc18f8023049a315c3be83a518d2092462a4c69835e038c0018db721d231a242bc2b514ed004e0dd86ef00b2083c3fd8a770dd61e2c091800b00261e5c15b82b114ea29e46608a2710ae37a2660c1df22060b02657c1bb00b2083c5f18c590dd61bbc3c58715025a31542978013215e2a0426587e30ff6184485e4c59841e01aa5f1c1bb000e000c01a8c5514e61c7c6f1879510af18443f18cf6909329f40d88a708dc308dc7594545848e29ca10dc2bf18c905d63fd8a76826b008c09a8cc114e904d6265820f00ba008c27382bf0daa29f405e82b700c229b40dd832707521de43bd8c511c6e029a04fc07b04fa1d5a011c135150a083c10d8a81004629d404f84cd151207240e581c514da29f4537832702ea289c2a28c45047e2f2454586f1043d08766458a7e82eb086c540817517c502c62e58a70813f04d45428a71109204d4542820f0162215c5138a71013e29b40e487c4813f008c53a805b026a2a14107809f0356) (ReplayFast.packedGroup 6 0x6ec190831f06720cbc096852f0a6a4332190cba514ee32145384263815a378453980bf06662e9487a8a76846b00d425b8a70843b08dc09d8c96843729b40dd8ca482ef1774307416995161f9c2e68a7081f3017c75340f78576088c7788a81044a0f6c30880630046187c54580f700da2a1207bc20f09961ffa079c0191512134c54084430246055a036c0df043500665388a2700da03cc53c90a900ca2a042678a83013a0294051806314ea332453d80b30152131c4a58327192a29cc16e801905321b3425284f080db008c81b806c81e7018c0798a7480db29c45138a7900da131c01180bd01e629d436a83a5144e01b404e80a5222e3b945458a730c3e41a45d290d681e73a5c854406d85920b2c53a8e9714f900864a5802900da2a0407b8a6f01f203ec01084c709a6133c5448a830b1e36f4249402182d22a24079813b00420afc53c40f381e629b40b48a890c3205dc53e816921bd05de0798a6d046a29d43fa80e3064e08740bb86e2843b087403d82c514ed0876079821d14d908d616481691512008407b8a6f01f603e40798a6d0fea038c013894b14e206bc6608177075608aa010c021004602fc10780bd09b22a120b4c16914f203cc53681bd00da2a0429c87f501c60afc67f878f02ef03dc5378029004e01ec03e8a7702ee2a0a0b4c13b01ee29bc014802702d201ec03e8a7715060b140bbc4e10c9e09e40bb849282d303cc53687f5037a01b4540853901c61e3a095cd55203a10aa07bc0f7025629d40798a6d036a01e40368a810fea038c0108023057e33fc0b480bd01be2a142658ddd0dc60f9c544416981e629b40da807900da2a0402c87f5098e1384273870b15062a243ca816881ef03cc53681b500f201b454080590fea29e409d82350e161e5407b84e109ce2a0c544816987be14e421140f794f204ec0798a6d036a1fd403c8059046a1c2c3bf870318b604ac53a8169064a29ec1938a7d063e03dc36a8a89064229dc0958a7503aa01b454080f314da14e40da87f50052008c4a585af0af615f45418493091a18fc324826306d20f241e58a710d9a17142528a84864301b454080f314da29e40b4812b14ea0c9c53e86d5151214e409d81b50fea01e402c82350e161dfc01485af0af615f4541864f092508d60798a6d025629d40b4832714fa01b46f78a8082d329e407b812b14ea01b454080f314da05a453e82351972289c3f28a70846b29e40b48a7d027603cc53681b500f201b454087f501c63834633416981ee04ec0958a75064201b454080f314da008401184c7099602f454280dd144e3a5c53840f7827604ac53a80f314da06d40368a8101c600a405d82cb058a29f453b832706d603dc1908169099e15ec5418669092504ae013812b046a04ec7578a78846b04ac1d38027046a0c8223dc4d90b750e9e0368a8101e629b401080270046131c26984cb15122a141648cbb045602f406e83a5144d04ae0368a81004e04ac16383a704460c7c6f7832087570c7c37143a78c2201b454080f314da038c0108027004602fc107813b017a2a1453c84d909aa302c5448a83063e350a095c12b22210c860798a6d00f206d410ec0e30fea1b8a095ca7d00da2a040798a6d0042008c1648cff0256131c26580bd150a32a406f80dd14e21bac53c8715188a0c7c88b412b81e601b41648cff0c2229b40da8079150201643fa87090e161df43ca8321084a0f7c5418cd5075629dc1b4864f1e0101b60798a6d0c661ca453a871b144e087423d80f314da04ac1938a7d0fea087430883a70e36289c39e831f00460c9453d874114f20f343f88a85041e3a4453b8dad14de01e403647418e36289c1d3821d0c221fd409d82371a2601b239ec2bd058629e453b813b046e3a42394c62b04391c6e095831f01e629b4013871b0e5229f238dc21d0042008c21a871a874f1cf41d38a7c8e7b04ac18f80f314da009c394c32714ea1c761648222874f0e9c51384c70042008c38dc075059602f223dc23f0c3a2a2a1d3c4c7025603cc53683a7150a13242668a83151211ec53a83e7864e42a21d3c0f300ce087e2218156843b03cc53680e30052087c21c852f07ce2a142238a27074e028c04e8129185e08721d3c029043e0f9c5428447144e10ec53f803701e6111454584390a5e29b4071802100461c6c54481bd02520e9c5e480bf01961bc405e8a7900de0aec11f8a748e370f9c542821f025603cc536802100461c6c53c8cf301be29f4653832714e91c6e1f38a85088e289c0798a6d02760e9c319c1af14e118660dd90a887cf00a410f8439109a2a242a080b181622a1a1d3c029043e10e429780f314da1fd4071812907ce1e3a10fc0f314da1fd407184c709c6137426b8a8915062a140de807d041e1e3c26b8a85041e03cc5368059098e138c54481bd0fea1374541807d0f2e1bac2998a87087a112c53f8c8b144d04ae09584e3151203cc53684c7037a135c542820f01c61fd426e8a8300fa1b8a095c12b17921bc43138a27043e29d41d38a79042704ec645903f0425087621d821c88f703cc013894b099a2a246e38ce105f2431483c80fc874f009c15d83a6843f189c513812b17921bc438e8c250fea186410f8a79013a11ea313c447089629c486c8a84843f1fd4002823f043e2a2a002c00500d1186611b86e1000b001410a412b81e6))) (q (q (ReplayFast.packedGroup 6 0x8dc0108023027e0c7c10d86eb188632ac7758a768437003c51380b1013e04ee53a8237027601c20dfc1bf14fa04ac0028a8100ca086c536821d837a2efc544421b84362a140028a810a8e154454385bd151106fe0958005150206ec0df85ae82570d4453b812b000a2a0403280b1013e29d4157800f144e04ec02b8023043a317c03e8a8309ba3baa1a8c12b0162027c53a82af001e289c09d805700f6317c10ec00f144e02c404f821d14e908ae01b90d2843704ac0028a8100ca02c404f8a75055e003c513813b00ae008c26b8169017a0b1453b807b0436317c3778d3b221d086e0028a8100ca135c01180bd05962122095c22b151202c404f8a75055e04ec0078a27046e04ac10d8a7d000a2a040328bbe845702c404f8a75055e04ec0078a27046e04ac10d8a7d000a2a040328023099a13445428a830596314a095c00515020084011858b027e01862a38551118d00160108023000a028c11580610a5e162c09f4005813e29d40028a85074a02c4157800f144e08dc09d86da80c308ac030812b099e0d44541412b800a2a14058809f14ea0abc0078a27046e04ec09583a58c2605a21a8c005150a008c6298005150a02c404f8a75001e289c11b8169058a184c53b8c4b0e8a310c3ca86eb084e001c370422b800a2a14058809f14ea0abc0078a27046e04ec536822b0c221b6c269801980322a22115c005150a02c404f8a75055e003c5138237027605a430986df1506351c1a88a76800b1084058809f14ea0abc0078a27046e04ec0118005099608ac53b82c5017a018453686331002093a151c58702f5093e02b8c8e8457027c53a807b0996003c51380b1055e08dc09d80572176323a04fc2c9013d078624a8478813f027c54280630046319204fc063016204ec0078a2700ae008c0f08a8b04a202f426382a309ca2a0404f84e709c208ac5448a83063e0e9403e824f14da0cdc1a18a7b1c8229f2127c539025e3fdc001824e85472a2c151843515010a8e308800f144e02c409d84e11506327c3ca86f5207d078630f81e1150202c40078a27004637845398243044a027c71741e18046139471740b1816229e209ac7fb18d638e2059c2c118320a9a058c8ab19fa02c4545802305aa05a454280b31502019409a8dc3151104d622485bd150d02ce0588169150a04d487e40b1801e289c01180b10c2202cc53a8063074e01b467c40b38162008c3098a81057e0a8a058c00f144e02c40318a75047e201c058806500c601843178ed103c202cc357834f079a398a1d5c219006a14fa059c0b100c6003c5138a75047e018453680b3100629ea059c0b103c202cc1e682de83c3003c513806314ea08fc03081e114fa0adc10d435186a2312a127c7950dea434a107cc0d0449083600790c08163003c513802300da0afc54280bd041e13942708a811506327c3ca86f5041a093c6a4803514e6378c0588a74849f003c513823f049629d46f18a72841b008c0368a85001e289c2708a8309ca2a0464f87950dea139c544820f016229d4314806b001e289c010894b000600dc01a8a7f14e630640eb83e5063e0d0467640b1801e1c1c513400f801e02c430c8a788163003c1d586110c4e2a042158a8b14e2017c0108023027602c454284db08a602f453f82ab05920b1416583db14ea29dc53e845d047201ec0ea8c4b03622a1c10687451b921e5453684270a5e138a058c00f00be008c2a482c921fe02f2007c3ab0c22189c540842b1516017c010894b015a036c06e8a79150a132c3068a750c52003c122824f14e629ec0238ee503ae0cbc0168cc107ca0f641f78a7f084a2a0c62e87a2801f0374542800f016229b2007c3ab01ba2a1406d8a79017e18443138a8108562a2c53885c51512003c15890a8801f06bc265805d0c6a1e2c3cb800f084918d63ed86348c1b189c540842b1516037454284cb01b629e405f80af015a0eac3088a710ef60abc32443ab8c4e2a042158a8b14e2183453a8613075602b405780bf01b603743bd8a79150a0abc2658649816239fc80f43ab8c1a29c402f80230a920eac53c454994ea189c2158a8b00be008c11c8549017a136c0028a848a9310ac54582390c4e2a043098a71058a0b2c53b8a7d0a92312a30cca7100be008c1d5c06d057e2a141d580bc8c1b29c402f8023059240646f48de11b6629dc539860d017a29c426d83ab1509183603d8627150201742158a8b017e036c06e8a79150a0ab413e824509961d5a2d7d0ef14d9152663587590fed138e39f813e8857117c54290db14e102c60a480b087cf132c66543ab89ce1f12002ca8114ea0abc02e820f098e008401184e109ce2a0c544807d07be43cc80f87090f2e317c3098c250dd6317454584230c1a14c418f8a87000a1184513409f89ce2a2402e820f098e075c0ef8a7314ee0ab4879809e874b06f40df87f88427008c27183a509c6252c53c83ab087214bc2a8854914da084c3758715044e089418f82c7025a06ec53e43ab805633d21d3c023074b078c653432584a6091c5458a730c3e378a0f1ced91bc629cc01a8a7101be2a1402b80bf015a36cc1908a7b048e01a437782251bd243dc53b87fb03c61fe2190c31f066e0ccc5368caf14f9098e0568de114e61bcc3ad826314fa0c94536833706410c96375826314fa02b46f08a730de61d6c38a80af1296) (ReplayFast.packedGroup 6 0x3c5138021129600040038a750006002c199833d068a29ec126824714f229cc0eb800d825603dc53f400b802a29b400280bf015a003c51382230452306c5398243049629e454580df0c422a145388a811eb2313a001c0650002001c53a800b002a29b400280bf001e289c02b8c47000600d43718a73063e0032005c0050042008c03d807d00f229dc5418a6f03be0dec6ea8dab030216242a74007800e001405f800b14f20184379875b05a50186003806080cb005453681bd15121b54000400b800e000400a8a6d000a02fc0078a2714e206bc6648c3114f60c7c1e6800b00f601e468f400b802a29b40028a71035e02fc007824f144d001e000801514da001405f80af015a003c5138057046e1dec118823b14f22a2c5398a7b01be0f345428a71035e01943cb8c5f0dd63174645800b14fe001c00186e304221f8c21f8a8080cb00545368a71035e01ec03c90c900c9002e00280bf001e01ac5134001802a29b400280bf001e289c02b8a7d0376000453c800b14ea0c9c743823f192a2a2c0388a728017000453c800b14fa027e0078a27183229cc01a8005002a29b406f8a85037602fc02b82c114ee1fec3778c588003002c0078a270002090c11b813514e6075c53a4001800a02fc0078a27002a29b453e81bb00023a1c53a40018016003c5138001006a29cc006c1d7000a02b41114001802a29b453e81bb001e289c02b8005017e311c0058a7d002a29b400280ad00f600040068a77013e29cc0ec813501621bac621813b1dca29d209dc327042904d600280ad001e289c11b822314e902c600280bf001e01a4513409f801600545368a7d001e289c121809f14ea0c9c402409fa226002e53e809f14ea02c40058001063e005453681bb000a02fc0078a271bca01aa058c31f002a29b40dd8005017e02b40078a2700ae1e5c62f86eb0e663174628813b016204d453c8a7f045634ec1218a8b14e6391c6f08a810c220f9a09dc01514da06ec00280bf001e289c02b802100462a1406f8a7114f2311469c8a6f21d638b209ac01514da06ec0078a27000a02fc18f80a90042252c0588a790e3229ec1978339025629cc01a82431ffd04ae0eb83e48163003c513801514da0c7c657409f863e00545368a7d0376001405f800f144e015c7438c95047e08dc5398a8b14f201c603287970dc61bac6824065800a005453680bf001e289c03d800b14ee31547618bc914fe1bc4645401580ca04e400a8065000a003c513807114ea078c35680b080e3001400a8a7100ca01c454080df150a151c86c4071813e1e2c002801501be2a14032852f017e003c51384cb1fee10a454186111a8e29dc15980708163027c3c58005002a019429780ad001e289c4a581e3183218445398e43181615340e78a81185a10a204fc065000a003c5138015013e29d40f186ad0dd602fc0548021129608d46458a7314fe30640eb834107c9027e3758005002a037c54280650a5e02fc0078a2700c208fc1188a8b14e6322c53f8ec314ee10fc1598a81099601c685d870480c3001405f820c802b019400a80611501005653c807114ea0abc0078a27046e0194297809f0dd61e2c62180b1074a085c00a84268163003c0708004813f003c5138a79027601c60328005015a252c09c8071150215342a98e4280e3019409c8a79000a02fc056800f144e01c4375902d219d01c6032813914f214bc00280bf015a003c513878b00e2052c77280e11fee2a1c5398a83048640b413186111d9a29fc7c182d10c9e29da038c065027214bc0388a89000a02b404f86110451027e269878b085101c600780211a49019600280bf015a02a40078a270042008c4a5813f0b160194540807114f2027c53a8343066e0d1c1a08a7d14f60ac412690e30dd61bcc5e7875b059e02c453981d707ca29fc5b686111bc102c613d82b1063e0014056827d14ee077c13883690745027e038806515020014007809f074a038204fc07114f20abc0078a27046e01945408021004604fc2c58005017e1b6a038c06515020084011813f000a02fc0078a27013e29f41a1833514ea29ec11d80710dd61b541d0409f800a29c40328a810042008c09f858b063e02fc0078a2700ae06c404f8a75056e325453980b10c22184c545812b14fe3aec6458a830dde351c0ba412b8c0a1de422a8e688163001405f800f144e0adc64a8a7314e206c402b8b6d0bc629fc5458ec3026a29da04fc005001e289c0108023027e015c19b81e314f618448468591150501960108023027e0c7c00280bf001e289c02b8065087a052c53f8a7b013e03846458ebb0dd62a0c62190210c2211245458253016229f482a859114e902c6010802300ca052c53d800f144e04fc002843d013e038475d8a8308922a2c12990210c2229fc05f8c8b0dd6310c18f8343067e29d4655821914ee29cc6e982910c9e0dec5ed409f888601960108023027e162c18f8005017e02bc0078a271296019454280df14e2057c53c8337066a0cec1988a7514fa3ee411b82af036218443fe40658042008c09f858b063e001405f80af001e289c4a5806514f229c40af8321066a0cec1988a7514fa3ee415b81b10c2218742f18a8a80cb003c2748005059a0382002c005150213940028a810256027c53681bb14fa019410e409f837e001454080650162027c53a800f144e)) (q (ReplayFast.packedGroup 6 0x15c61c9827b10f21f041cd882902c6143c1cb90b7031a31bc1cf86a91bea3dec3de87610336188a182c2190ae21df441187db060a37dc5fd47c1872e0e4c44844cd8b2215c427d8f77087e13323d5c1c502f906363b887750f561cbc3e08bfb031a17047bd47a387261af447c40ef8ade04e40ac87a3004e141c077821b19251f8e31b8e8a8e77176c00940c7818e1cea3edc0ff10462224080812511851f1620781768f870abc0699093046e32423d6c029003e04823d1c13902b2405c022812087c30f84385479b82c63f1c5f7818c86df058c27b8bf906dd0c16452830511111e3e2ae8d7d0ab51cee24c84c90e750b461c9838d07360b423bfc1390435188e85b8c7111250b4636585b11b321aa436b862305a11dde34482f91ef1188e35885030d961b142d88d990dae1ddc1e2859309c234b43258d7f0c4619ba3bec3551bd90b460e182d0899b1a8c2668c0e856b0adc15a8b668ef7353c14f47799bee0c1a3bbc5030b62366435486d71e6a070c521477381ea441a3a5c33d0b31162e086811900590d461a8858a84371ab410d4725835a1c92241c4831aa11d161c6905a8e87032c81f4741872a3c3a39fc4cf1cf115162ba85448e7b132c67740218cba00822ffc28d0bfd1ca631590fa80170e5c005471b8b46365238cc03120991c2e2b590668e13135480147078a623fea371c35b20111b7e2b38d7a8db7194c68046498382308231ac0d9213916fe1e085be8c67017c7e7416f871e05ba313c1b7190d18860658d4a8bcf0bdc2f34619840a08240ec9060813f163c04f461580a2300a306c1b52075001614b80048c0b09fc81e45f7838636fa2f9c2c50c9e35622f1c2c7045116be2d8859d1d963cec6b145918d4640522c5c08b0b13197471f45538d521b5c35c855507763e722a8c69b16b9153e1648ee48a9b11b466c846a8a9315cc6c94547872a0c822a2c119082a14a229fc4050a4913a621b86ad09f61552271c5d30c2910d61fc84351e79133682f855a886b37cc3d6418d82020632215c5f51c0e0d3a214c6ad0ab50fbe33380bc874f168c292433186622a3454743a59aa63b221d1cf111a290e8613781e8869f0b9c183420f869a0d3c163820e86db0c5c34286ba86a3195471f41778ca605da1a3c5b1068b140c6b5421986be37aa10bc219042d0d0630f901881e7137c079433d82f205fc0e2859286772a4c585433180fe2a34577828315f50cbe24e849b17350c96262859f092612fa190c35b07a10b661b08b0c85a71a9c36b42d198921b5a148c2431a5109c6073870e84c702e405584f084a7069c02581a4849f35147fb424d8c861dcc1b6415b885e1ac427d8693082a11046b3815b17d2303401642479aca07f4009423d81da05ea11dc04b1e8908d602580928467020412d8211154d08be0fe80238d8e1b2c0118d89063508ae28585091769087634a8dcd0d19086e2b7874a8433291411e8a40842f2914520823b045e293a10ac02b04270b14138420d83e204d418441fb8cae09ac1c682a683c7078c0fd8a51041a1714524420d96a208fc52641fb947a092c1198a5b0b8a295a0f1c1e316762d942e28b6283c7078c0fd8231168217145c341fb947e171453541e394d22e0a0dfc3f91fc906f61cb8dcd063506261fc85f282eb0e446c041698bb618dc7b8413b8736069209ace070bed04ae016810b1d29047e21b8e5481ef0e5c6c140f387c6124a058cb4b210102a6749837e814b1354254849081430e241e8409f838a3efa038c6830d160d32032c6911cd9018617381f320fe096c7738189060d008e205841d0a463022010c59f00331a547e04015881a411a009c65b0c1d003e32b826b0ca100362438d02801707ec08f831a800f0364048400581ae013404a8c610b4e2f9c16c4003872a0f4a000c00d063e002c53a801514da00040028003183229cc88490be8007003418f800b14ea000c0078a270002029400280bf14f20384156800714ee2a040b48ba5107618445418b6d0c9e431a006c00b14ea0054536800f144e000400280bf0042008c0068a7901c20ab41588a7714fa05a40ef903f0032446c375400d801629d4000801514da0014054800f144e00844a581e3002629f40308a77221229cc60c81d70c520cf40064061802629f40058a7500060054536800f144e001405f80210046077c00c8a6f189a00bc01a8a7318fa0a2c1c54013800a037c542800b14ea000c00a8a6d001e289c00080a5014202fc5f180690dd6004c73e401986f637546d581810b42153a005ca71000200140548c57056e2a146348a7c800700040078a27000629d415782b7056608c411d8a7914fa29dc5398a7b079a0a2c16d4003800202940078a270046000c53e82b1220a29e4542809f06420c9453d4003800202940078a2700160ccc001854514f5001e00082b114fa0ab453b82af14ea02940508005017e02bc0078a270042252c3158bad067a0d147dc852f21c643c437540018002003c003800501c200540798a6c800f00040038a81014600545368005017e02bc056800f144e037c54284cd00322a2453a86d514fa3a1c3bd8a8b0892055a00cc0071502003c51384cd151218ac1094007802a29b400784cb09a600645424003800a02b40eb82250d5e02a40078a270042252c199833d14f60f941268a7f01ee29e2000c0050152) (ReplayFast.packedGroup 6 0x93239ac39f18dd1b8e05b80ab05ba1b8a391c65d011e0a9a007c26b1ed6003a04cc0991c3e01340bb47178d1a0d94669462988120e9a313c37b02f918961ed83fc8c132fdc7f043c789962db218dc3c70635181e11689328c032b245178231158d14ae2e98fae851302041444365902a38541b2880c8a1718c461345098b521b32260c59d1b0910061188af687cb15ec24643c78d1614aa1acc11502ad0d3631c8e8e8677090c52c433984de0e12030c7cb0faa1db43aa876700c10cb627e8baa85331b1c15d41098d121a143458fb10c5903e62ba811b06c203e46ce868b06c20e4414c81088603015469142bb8ca20b1481941098a8a404c202810885330bc46ce42958c7615cc35b42938b4a14b2110c6810d0615cc5ef41b598720cb2098c5e103ae182a095cabf153a062c0c28a9881e31b141eb40a981520602031c38d06fd017e5d3852a807300e40eb8047025e04ac0a0814700be018c078405f828e05040eb804700be3b4c0988e951aca06d2095c12b0fed06d63049022825706d40eb8039025e03c403a805f05923b94314812b0c560b2423184db078e02f20dac1d7007204bc0788047029e054c031c06305da1c720b2c58b0a5104be0eb861f19e904ae17683590699049e289803f080104265d3900c81fb1a3407dc50b0a1200b2078c0470412176c811409d95260cec54a849d1621018e09583190d92385a01cc1d719ea049c22c84570882075c023805f0a9e0884320812f080e181c20784131c42359c0318299040603c414b82931a62042401c83390212060c071831f0c2203f4283809d036a059407d80d1052a1d3c62a4295960a2bf456f8627156d05960da805d09960a540b28c5d20522b8455c8b070c4e2bfa0b2c73702ca03440e6429598aa0f9438f879520522e3c5ce8b2d0c4e2b520b2cae715ca034c03d40fb84922d1201cc1d700be04bc710840f01e234c40848457024e00e404ecc7d02b100e60eb805f08b204bc710854f008e101c6b3840f01e234c408481270c0203f4283809d0306114c22b86af08820a64101829301c608843038063063e18440da8c550e2e1c7c391879501f640a45a1803915a103ee5958b9b02ca2e32078c04703ae017c2a7812f0c4a42c407d805f008e075c2a7812f080e359c710812708ae0a540788158852b075c02f812f1c420aec2a78457024e011c14c82030442181c0a68c7d06020a5415243e58fea3152180c6611ca50aee22c854f0c8204bc02f81d708ae049c0238e210532080c1c988f8813b049c229809d15750a661ac810b02b104be02f80470a9e189435790b103ae32fc1048e95072e0c3c1ac83e4824f075c023805f0282049c38e412b83ae32fc10483970631049e74a81311c4102760eb845901fe180404e81270882114c023805f02562b8c5818b09036a2bac3fc80e7030a033c7c78293039a2c0439a872302c9049e8298c7d1e05027622c80ff0882114c0eb804700be036c6f18c19057636a414c83010c223a5413d8407081e3884031813116222c3c54b84cf21c21e3437c8d3f15d500e602f804703ae1104300812b00ea184422b8453036a00e42608a9b0eee049c097809d039904be07281d718320aec6d48299063e3a5413d84071a82018c558812f15651dde2298601008e1fe2260c04708a6115c30080750072017c0eb844102563e3c698829d034a169435b82488257103c2018209025600b46e68ba901f9049e0da8737024e31443bb8ebc813b02740678b950a6a1304827412781ca1cdc39a8c510e46049c827831f16520b040b28b8a807306d45cf8b13165e03940c28039156a0c045cb80cf039a1cdc39a8c510e46049c0b2831f05822e4201cc1d700711fe60eb8ae3152e2bac0d680388c031fdc02390b103ae017c38e8e950c0203ea3fbc1d719e91dde584853517310ce685881d71d2a056430086070eee388419c88d886030a5c6d44039830a039c061803918560c0467442959832036c6d4829505763b141ad8f0320a60f42031c4e1091a1ddc03140fb880e388407d8e268feb14d426040f181e2042c6d88208825f14d40974609980a1b2430447e79d92423c30747e586be1a9470c44bb8976353a124c9150377158c48541b7849204a20dac1b7036a06bc0dd8b16836f1f940d681b715d11f9656e8ada870f01a438c80330001088e1c6826b18fd02a6054838680c7018c01682250446142c6d847db89c23f8a3e0c5330c190de60e1837914851e8e2f485eb0b151e6e1d9879987120dfa024c049083d1df60e383d11869188e31181a08e6306840d485a11ddd188e727864887cb1a3418c80f107c901ee03d82ad18bd15c667780371439146e39f87991fed10ae1d9800284af31cc12b418987f2146c0c440158aea0052182c2690bd607a2168c56102b103be07782d1072623aa077c305072603bc47086cb1c060c141c988ef060a0e4c07788e10d961e8c479812501fe20243d1839311e6174c13d88790f823d2421543058d960e4c07784cd11bd03be3e0839b072e0e341c9827b01de209c365810117f61e9c3d88bf70e6211fc182887888ff058c60385c71ef503be3e0839b071a0e4c2b080ef1bda0d5441388c502c61e6c7e385c108fe1d72077c50f0f820e6c1cb839304f621e441490b702c60634637839f0ae21ac46fa8f7b0f7a1d84311835501dd))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5e32886691ba11d46283875091f721ec47d808110552c4e27a8e1095a7249447e88c1122a221441a891d14a2235a563c17d03863ada54ac5b502d907ee062804b03f5282632b88150ca2007c54a4007800e12f2260c4c10979025602780948bd30dfc0e183848303362c6754095835202540558180890b14147ad42158bd20854242481594120a82109c2131a050a6614c874a857705dc329881505750bbe177880d042a2b4a32fc8a509b611f425f448987220f444528ac70911142632f8508891316cc24448d188721192325c8d1120d03ee34a85b101f63fbc245864b101a3cd2569c689101a12162428d02959f159c202842f08d1157e5db855d08c5062647e891f12460624485455987f2242a224c5590892157a36ec29f0552195c36e4acd9a2a156a55acb0310cd28b634a8f351f4e2ad2515cad3159e2b3218dca2b045a28b2011c02306352c4629286c70c1d0b7616e83bb07a12c3e63083d69617168c2614a63830e28e2525cc0b20a20f4a19dc33b14c6292c11b8b5a86772dbc19d8b4e96130d841c8815507a11226244859a960f2d24554828116cd0f3e60c8c1b079d0c66572831907a91d6606582af059e1d643778c6b1a651df61458f90867f2b941e8431982ba1df4675415586320cfc0aa4b0580a6015418e46738d0e1a0c3394b0390aa11d442f48d1905e234445d836f122d2c0606b8aea92ef0afc33741898ba6062202fce990832168c32c8f431e62013402f8977012202bc06c849317c107fe74c841912ee07fc02f4aff8ad613ec1d3411f8c6e047a47ac65b0d22397220ec6cb0d923f5218dcf4306361074404431783fa0e5c72d8317080e105c406441b92ee106c83744c1a0421192117c38d11e903de20c84c0801708bc0fe800b01ee3d0c20e880c91eb0bec133838511ea08f200cc65b00312bf60288ec095f707c43ce4a3d9e2a1792435c2a71e5a0aa241bc837108207bc435475197da3cd2123c7950ea1043e2dc8a3c8027022405e400b872e043c12380130d12002a57bc54915f51dce0608af68c0b030430246278386189a007c38d001d088631d82208907167c241433f867e1dca1bdc37b20f92bee2d18cb6871707641c545bf816e16fa57bc03d1a110a4601a829094f7033c61b43ab84620eaa062c657018929e653c848f0172365c53d4aef80a6107a575c66b11492ba61e183c101792b9e1e18b7105a51dde1d98b9285c30a5c17043eb80560fac3bb44e98ace13a2572c15d15ba441a0b4c20102d12b8e218880c95c31d9c7b04adf87660b4a08fc71d023d2b760af80eb02b9229e17288a695b7159c6bc4ad58fea14fe2ba85270aea14fc2c548cf8392071c36b48cb919e16b4465426588d611b4218841e82e70e34014801b1092200413281730179042633f810895a31aa405e8d0b0b721562446c56f11192b2679d8f8308d12b1e1bc81c31b2e0c6255fc1370435155e0e581c70aad19ce66d87768bf319cc2fc4abb8aea364208fc6ad023d191e1748646957329e46c348c5838a2312092c58b02492ade32c8e70956b141c3fb4ab386aa2ac61cf83d0954f0e7c0014a9d85ce1de254dc15107a12a6605b8f88952f0e6c0324a958cce1232541ca831ca90d2e355835b06952a4e026805103512a3e1c98320951b404447c4a8b816e02ac16e4a89815a02ec27843cb87961b32543cddf07ad19c62b78670950b17842c54a83807211a252dc5751b0e296c6c84a818056007c1034a7f9bd237841504a7d872a3df253dcebf09be29e627e859d0e9603b42cc40b185ea0eb404580b08093141402440b19e9e369c78e80b094ef1a4c3464a758b261b0c34644098836149c29284090b15106e2d184ff0fea162c20d852c94e70a8452482a494e341742934a6f839602f2536c0ed02fd29ae17a83ad1e3e3d3a3dac7b518e129a60a6846c81430eb40504a5b880a162a190c3b9064109361cf824c876f0edc05e477989ea04043bc851694b307ac7af4a5784b207ac5fe8c328fd313dc3f48c708ccb0e6c04785a7034d198e3318665017929461748a4f84b62902526c5ad17e92926026820886cb15dc1b24a4587660e243558e2520fa369a323c25b0c8d290e3498fdc948311d427c81631e5e160a517c6a90b621b5a3dac1630f691f1e3e587c717b110ae2158a2f206a28fe0b5883a947b16dc05e4a2f853610aa513cbc30411287605b80b90cdd1c8e1cd87229297035c16f430186160c02479c1c3034923667c58f84918f0d847c648c58b1a05ec17e8f8686cb0d8c5dd405f86ca017a461c3651dd922961b28fb481fb0d9407e40fb86ca03ea0b2c36502c91e8e1b287a28c2b0d9430a458b86ca162a1f7c36507dd17de1b285f682b70d940ad422f86ca08ba0dec365037908ae1b2822a848f0d9412343fb86ca0fea2f2c3650bc9008e1b28022843b0d9410e489386ca314a036c36500d922261b28db890f30d9465a485786ca3c5a426c365209121261b28f6c90770d947e5482986ca3eca411c365202505be1b2816e902b0d9476d480d86ca3732404c3651811201e1b28d66900b0d94794480386ca3e4a400c3651f351ffe1b28e208e030d9438047fd86ca36fa3fdc365177d1fe61b28cba83eb0d940fa47f786ca2ed205ec365017900b61b2802c8feb0d945d3477786ca2ea23aac3b90a8d1d3e17485d504b6) (q (ReplayFast.packedGroup 6 0x8ae1338814842b205411a80ad04f1084e06588f680332a3400c42078c3e40120fec80508d506f632c8f04831302e424741759512343a00cc019118e23e20b4c49d092e2a8a0aac81910aa020441f411f862229541168a6082271f1c70040fb97863462046c8c90ac62332026c66907dd006600c839911f2367c0898175009a0bc40468da51762081a07bc10f109901361cc8d9f02260d840ba82f307ae0f443988049809a0b82010c1e51e19006601088f9009210dc00c8cf10ade0d84790866b07221aa434a88a509de01d47cc846502be2b7431783f50822100c07f83fb101a1a3416c84f303d6247c2fd87d31e32242a024c02111f200641c880f706c2090402490410c7a1aa456388d7118220d4434891d01f6248a024c01911f20e44010836107a20eec1de88050ade03dc32c840f037a012472c82011046177c7d283e908fa326c03a846481ef0d1c0b4404991f200642078ab7004217740c48177042a08044068a2c803323e40108019009203dc21b856f1d9619ac1c883610d2a22941eb82d70cc2142207dc21102a9012600c802111f218f407c839106c215bc07d86670b6e139426d855308c6012423540fb8ade2a1c452807508da2234577815e803323e401086a9037a047c11380f901f605a478685a9158e00640fe8923124a247444288c111ae20d41088163163d07f643288471096219c42c885f156a20fc34d85d709ee191a0dec2f103f20b620b4c6a90a0616c436b82cb0cde1394270907a81f71aa434a86530bba35d42d485030b623cd436b82f105e60de407d87ff040205da0aac1631649045e1b88d5704b201ce2378ce6804303dc0b4811700e60554010866111ae2494124891f11821ba448a416980e6045c07b88d70c060e5c0aa81bd0cc224942ea891d118220d448a869d1499055631b9070822f23e403986a703fa045c115839106c20f441cf891f110a230446b874f1249045e07b824903fa03dc0b488d710d21a5447c83910a1206f403986a706c20f441de83bb178e2014575807502aa0c641eb80ff022e042c58083cf07f6084c316862f0c0624944858e010a2e07bc3d3887f1036182443e416991f201cc353839101ee1a542ed863702d21a341f58bbd1b3508ae34a85db02d21a3411582d882d305a431b8ae30211084e5ea843d097d07f6330807281fb17542eb886080e7230403980f711f203f446b83970426197473881fc84270b74124821281fb23e407e80728483089c769907284673cfc483421385d2242c48f8923122a156429541fd837a235c30188351182245416e891d0b5a2fd42e98922837b23bc13b8361156106260c481fd0f8906261cb81fd0bba05dc50482690ffe105c203810b037903f61b0831680e703f434582e305e20bcc15d88f9072208cc10980f900e60d841e8839f031209dc16e829910f621fc43888731036090443e42dd85ba22e434c88bc85bb1a6c34e89108533180c16e85d50f761b9c3de87cb1be220c44694277921e245c2d6864a83132194423869b031101ce2cf84831ce21d2c016863d095a40842538072848316b41b7421385e21a2434a821319a20bbc31e9021094a12ac039c07308cd08ce47c839105761a5407e868b0d0a2f941788301053209dc1b083d1077618f443482330482305410b42339ea608ca180c2bb11f20c0407b869507221422180c8f907220aec34a80fd0d161a145f2863d0cce21a41b08300853323e41c882bb01fa0bcc17886890d0a1a2c34a8667053218f4810848b005a0d840398a87160a119a180ca87114a0c04187821701b60902180c2f30d0a1a2c34a831d06022a043198d16857703f417982f111f20e443ff82bb061608043fb83d107760e2c177866f015e024432f438b8da20aec7a9820101fa0c2c18788f907221a141e8838b05e61fdc34a868b17ca12241198a508913122403a8b088da30aec07e88f905e61fdc3448653162e35d424580f90b510aee07e82f311f20bc43ff83910d161a2415d860f0d8e196407b8175061a287436883d10daa165207bc0f911f1017e07b805e85770bcc17886890d0a1a2c34a8177082e0aea1e7c7cb0fa62fdc3d7890d165a240c5fd890485bb244c45f89091066248446a891b09ea2cea0c4c865108e212c42e88591032219c42f85d709ea293207ec82d168a23e45868391079e2d3c07e82dd0492014410381dd208218f47608189001a21a4492888511ae248c59788c0831303fc0c442dd81fa2d3c41688f901fe2adc124818992163d9428b891d11ae245441a86090f4d03f65a78b4511f22c341c8882d01fe03f4540863d20822bbc0c48561197a01d416e83d681fb2d3c47c8391168a20b45868b0f00a20f3c36880fd1e4621a4119c8fd124a221446b8923118208cc41a46d18b5235d43298ad281fb2c340fc83910d2a177407e86d107a12d6e3298227068204c25a8c41302ed2d3e08d882c968b20b418982d911f1287650e8d96905b20b46b988f894a3294441f4b4390ba2d062b188589677174c5264a5190be219c40c885d108e212c5288854905b0d8447c482b9056158c4164b2f8422096c5b44095835202540d246e992161564174869d0dd124662818f34906320c44888fe1123124364158da1105924166d0890c9207240c7f08904965b23246d088cc965700740484b299f9219ba2acc55911f9) (ReplayFast.packedGroup 6 0x2df42878b3d081a0e9c6c884fb0b822dfc27685bb035607140e48b2115f203a429a87b902511b963068b208d93429c67d462589da125428789c1006e12dc37687850c4a0ff45bb83dd1f722de43308f368cbf17145bd464b8e4a2c82041c083167918162e58b7c8be72dec2e58b3c8107020c1b9c5cf16f505265bd8b7f0b8a2cf206ec14915f1020e05f80d901ba2aa4529803100d62cf435786f10e722cf406c8aa9017e020c130c6c91595020e3258b7d0dda1be4375878b01ba294c06c8aa900622cf406f8b6b017e02ac32f826116ee1b9424a86e908a22dd43838b7f06e6020c663860504f617ca1b9c183030e2c8407683728dd31bb437c86ef14a6015c2348ac91772193c5b3807b0c0a0d240c3858f16411b963ef803b04f609fc2f9cb490be62d9a130c64b07d21bb437c86eb0e9203745298b3d01b22aa406f8b6b015611142778ac90fb618fc5b382ad0c0a09fc0c1818704c22c841b48add02f1197e37686f901ba294c06c8aa901be2dac5bc865f16ee111421d83af16ea126c69b8e73007609ec13f85ef16922bf45b3465f8c962df4375878b01ba294c02b80d9155201dc59e80df16d6133c7fb8a7b0a62197a368c5c116fd192e59e80d9155202fc35786d11596110c32546d18de21ce4364c18b03991abe0d981b10cbf2dfc36a8b728c972ddc37887390dd61c5406e8a5300ae2cf406c8aa901be2dac05f864b099e0d245bc865f0a5e150c57c860d02522c840718ef30306073232fc09f1a1a2c82325c6eb00ee29ec5b986d516fe10040a28af8826304c438e464792ea1b3231dce0718d9160e78388a2801f003c3a28efe80e7096403985828c6f208408088b2823f047c19d463389b229ba314c0c919390d760b8808a841f083c43741718cc23aac1ae81710d2a1a44820863d0a8f08144dd8225844a41121d6c16f0c1d0e464418628844b18a4821888310dd05c6755822502e20e42112c3ad0a8e0eb41ad82248c53218c821888087e30e541f841b585ca08440da8f6086bb0d747c6461583da33320cdc0a10335129602e807d099e317a247c6fb0f0e31741ed83e707fe18442f7863c86e3123c420888f03da21d2149c6cb0d8e0a9c15482b91d89013e02a804f10d502562d28d870a760a4c2808094865f0cbc5568aae86c30e341d9836106e10f2605680ab0791100638a878b0a72134c52e8ea48623129444e411f88020c4430a822d023e14d45194615948e14d451843118622090c11b8d3485bf02dc16f45e79a2a442a200c5e70a6a2bc42008a3485bf02ac16f46098176328a301c7f50a51179e08f8b5689c7009c00d820a86932ddc2698b7e814302841a4801883471a441cd81a287e31a440d140a189c602841f888f8853b1b2c14e8d2a8ac71494205858a8ab3196c2f081f70c1d154e3438a0f0fe914665e184ac87ab1c2c217858a81430f54050851911d9138e1aa850907a91306485877910690f567eb88f906aa0f542b7807087ab3f5c47c835507aa13047c68fd70142247c7e988851216228c48a8869049220d446b81ed153913061ca900e87e318ec32041a38b4e068a050c349003202841a488f8814302841a485ef06aa1d542848f8d2082122c1ea83f109c5122e245904086971b9426040a18692028447c42f182c21cd2050c5190141089617886af14d502861a488a3069223e43aa834911060d547c68349110a0284492834b022502861a480a106aa3e341dc86610cd20894271452b82022162107c87b0202206a050c34911f20d540508755041e0d542ba807107aa3044185434b84b6235a107c3550cc21a4c10783d509fa0d2c52d451986aa14261c9900e86930d543528e1283df07bc1a4883c83df07bc0f988428323195c284834f03d60aa4150807f04b206443958c328a131d743b2876d0e5e30cc0c8825900fe31fa273c6c907ad138e48588a3122a092441c8835153a235a25fcef7113112163558484895b079440a43bf85ea0efc6ae40078b46001c58544ab8a52375c232407182720ee46098bc500e23bc483243d587720ea471283d50b750d2e17b86ab181a0d2a253c0af09de2342247c5ef106d122e09c843704363c9c36a80708913099c8364485877e3b82241cc7b0e310f5654583d488fb10ac30a436186c2088a231c1d91a9910ae0158f2a8813168c2ba8408805300a40bd441185ce229a1d0c2fb0741100e20a852c842b085443543fb87f214621f8c69309fa179c52d43ef8af61572112cbc5182608921f5cd311a9e11921e7c63109c50ef63478484874317ac1d043bb86ae2bea1bdc6931f2d0a5627f86288443088414a415b82b61c2a1bac37506f50e6631b8a82872f1b1c215434b87720d2a1c8ca451e9d0636080818c800b23a4002438b8cde2e4c27084e70d0622ba1b8c26b0e8a3ba21b7c35b01410d86135800f1962138451f420f8d2613ec35881390e161514107842f100d0d260f8886c868f381c73b431d829a14b218ccf1107e10856025821482cb13ec2b58164862f13d47ed42f19b4e3d3c6f482f086172ae46c38d9107c629e2180c5a514f90bce47187e685e33c741a442ef872a39720b7c417080e05ba174c6a9172503de33580f685c30e6c0d0828d07a50b761cd88f485b3196c3f142bb8b623e0214cc6371f2901961c9806484ef1aa42d889191f0a0bfa120c6cb0551))) (q (q (ReplayFast.packedGroup 6 0x20c04984a905a1042e0378aa9033a010c0ca8b7f16fa00f4565808316ee14c40858093092a12a42578b7b16ea1cf48508ff2821706545bf8b7d16ee067401e8acb014a2c84073818302162dd422982d0833b06545bf846f039906560ca806f155212a43954195807a2b2c26f80a5164201bc5548195003e010c2468a530af61c9459e4195833a2dd40378aa90106024c0c18b3d007a2b2c5be80a51642039c66f87110b962dec11e81c9032906760378aa9010627040f385852036353c061c39b11b5029659e80a50c0a2dea052c08300de2aa40528b7f033a2df2052c58f038a0134052406f96fa00f4565808300fe2cf4187873516fe13540378b210b1e07145dc889316ea144c0618af901ca339424a809f0d521e3a061c58f01862a22037cb3d061e2dfc01e8acb03161cd45be8195039208f4388806e847b1cdc11e430f8b822df20e6cb7d16f20734168c5bd16f507d601e8acb0382192c59e41cd94a6020c26a84f1007a2b2c019849509522aa4075818b1679037666b8b7281873c74756864880ef12a41688aa90df61bf437c80770186314439c81cd1642111c06e41cd818600f4565818b035a073206ec03d159603740e2858f08f614bc2a18fd115f103765bb805d007a2b2c0418b7f069206cc06e87031d7a0aac57c81c1112501be01e8acb030a039c5be81f519be01bc52942d1807a2b2c24a84a91d3e2aa211ec1ad0106224c10bc2bf029e2daa0fac03d1596172c5bd80c904e22dd45dc857b0e49065601e82d0829f033c0e6414580da2daa085c7071852337a06ec5310a7203745be40e9a04219848624087888e2dda042c44f16f901be2298b74807b270439a83c516ea01bc043818301d212542548aa9007a03ac529814f088e05045be8b7715f214d408580850df631443068b21032a0c42085c73501d201bc2548aa901862cf2075ccfb0182341a074c7350dd201ba043c06f0e6a020c04384a90469021e39a806f078a2dd455480e914a6053c22f844702822df45c08b7715f214d459e80c301d62d242f883db155200f426a808309e212541ff87830f0e1e2c37d8427010e18446a38b0681d703a452980830e6a111c5bb814f16fa050457c853508be2e04022806f09aa0f144e084f101d61afc48a40eb8ada3a24784848b20823b443398a3c81d32aa439a806f09aa0514075873500de1354074808309e212543ef827b02160e920a2c73500de135407480eb1d920c5426a808313820c4427840eb955233ec37686f901062d2427884950fbe00ec13d8b0716d62a2c380406f80de03ac0a28b7c81d70f145ba806f0282294c01b821700de03ac0e48b7f033b170459e40eb8dda1e142428aa9047a2e0404180e900de05041e2856108d22dd4529803716f20f744e0819d046a03ac24a8eb51691067611e873500de05041e2856108d2135c2428aa90972067c4e0819c81d705040758c1d212231840fa830f075e10bc68a8b430d4a04fa242c23d170201bc0a083c50ac211a45298b7516f20f7439a87730182126c3ef8e7504f617bc2f88b4900a23b0459e8b67030e09fc5908b6b03820afc3f8423d80de050452983c516ea2de41ee8735088a2ddc267823d155233ec24d86c90dd614bc298878116fe11dc26c81c91d5108f65bc8735088a2ddc26783c516ea020c037814114a600dc02b807d047a064c59e8b21019212dc2e081ad0dd62dfc3cb84d903920aac05e423d80962de439a844516ee133c2b083c516ea020c074806f0282294c0758121183a2cf472d80c916da18445dd863c80df2de41e28b750e6a2be4037845b088a117c5be8b7714a614d401b8ff70f2a1bd410bc4b7167901be57c8b7900de08f45be406f878a2dd439a814f0886294c5bb84cf00de1b247fb857115521e441d7821717921894630406f8e6a110c5bb814f14a601641e28b750a722dfc0378183167a078601b903080df1cd426c844316ee133c1e28b75029e294c01b83dd00fa020c03786eb0f161e0481486110daa2dcc59e8a7b16d634bc31f81e109e108f657c87350ac208f429a8b77088e057211ecaf916f20f145ba8735090a111c5bb8ff70f1a1e4437c8bc90c1a2c8411e818303262cf4554803d01863a6a11ec735088e2ddc7fb87911792183459083c516ea2cf411e8495093634c4554423d8a3615ec11e81c50da112162b0815c80df294c0378cfb075e085c6308aa8878b1cd4227845308762df45298b77078a2be429a848516f21b247fb8aa90f2218d45e4862583261b92242ca5316ee2df457c85350e621ba21e2c73501060f142518624878b020c39a8b3d08762ddc2298a53089e2df45bc83c5038212140c985c115522dfc67d86c909b21bac29785bb0f0215ec39f8641892a13c2242c6351a5a2aa4364852f090a36ba1e2cb7901d21cd42288b3d08762ddc2298a53089e2df459083c50c6a2aa436481870a5e14c44158b7f0c8206021e2c0830e6a2cf459081ad08762ddc5bc84cf08a6294c064844f16fa17045bf84d9039202f415587050a5e06042dd83c50b42297c2cc473586e62cf2398c4b509462aa43648b788e5717cc5be40e98aea2df407485f28e3b19845ea4719806e424c24b83dd1cce1bb2374c0830c4b135427840e981d2020c094c4db09e103a62ba80e916ee10345ba83a7088e294c34184fb0d16189459e40e98aea) (ReplayFast.packedGroup 6 0x59e1ab8614810b1a9c47c83b30cc219ac1c48adf02ce247c34885db033a0214171837f07022b9c0b988890331067607381eb033a22140f68868833b059c16c891e810b059c48f86910d4e23e433089251f1a0d5456f80e706061d8c3b287530fba1ebc042825902e639bc0ce858905ba23f4322891c833b23e4330892502ce247c56f80191e4223f4322891d0b62167448a890b0b0636820ccc58d11fd05ce045837517e102160b3891f0d221a9c47c83b30cc219ac1c48adf0f3632c417e8173110a022c46288350b0e021432c88fd05120b3472f4173838a1a4473788890545059e47c83b30cc224943358f8d06aa2b7c07385d502ce22140b9818b06061d8c3ee864304b232c40e28195907639820c5c1f110d105ce47c80e705ca2a3c46041678d4e23e433089250baa3e341aa8adf01ce09ec0f9808b17e205840b3817305ca0dbc46041738b560c0c3b1875d0fba2fdc37386430b02096448e8da70b62230434e891482cf16340f9827b0baa0ecc1c48355003219d418187630fba190c12c8da70f3619fc34482fb05fa231413b8587122a13d429f890a82b302841ab88c08293095c63641458b4607fa09dc0c11b820e1a093c01906cd045e184834f014222a2083c2d3071503a61c988da81cf006445140dd8582306c15040cf86263b22052c637110d028e2ef860e81370ec472f4091903a20cc41788211c3a2062043c22513550216366867f06fd020e49489311c8a251203ec5a51c0501e63de8771022d01de07786930d520dec471832105fe0ecc007406f9e620244799800680bb152c813405994722c6411b8b1a808708a43538e42807f0d547c6819a807b219c42a8b030941002659e80090cbe00240d9806f16f200f4565805916ea00fc02e804308ba110c5298b77019201ac37784a48087010c5be405d801201e402e8a53088e11745bb853116f9017604d82ab007a2b2c02c8b75007e002402e806b0dd6020c5bb840115f201dc03e8144810700f456580830886135c5be8ffd15f202f403ec06f16f2070480081f480f3026c03c8a53007a2b2c02c8b75007e01bc5bc800909a201ac375878b19de2ddc221830e80f3002422e830e80ef020c15880dc80bb2f24378809b007a2b2c02c8b75007e01aa02cc08500871704004c06f16f2002426784c916ee2dec021843b16e9010e5bf807700de2de400484c916f62df401e8acb0086294c01984b70de21ce437687850dd61d2405184c70106144c1ee83fd092a126c239847115521c9459081c5118602f40368b67042e2dac0c1825f1e9a2d22021c06f16f200242678b77099203a2004c07916e606c403b8b7d16fe01bc5bc807d007a2b2c041800914a600cc06484b7020e1bc415882b50e722dac4618127038a2aa42e58b21051a2dec0c28271191a2dd2004c07916e601dc5bf803d0106033c0048043056a0294461400980ee2df40378b79007a2b2c02c800900ba2be45bb808716f611045ba8513092e039a043c05d010d033e5bf8077007a03440678b7b16d601b4052c1c902b1010e03c8b73036201dc5be806f16f201f401e8acb0106317c3cb87870e66049c5548043014a060c04984950b962dec223845316ee3fcc5ba40a5836201bc5bc807d0f2e1ccc0938aa918be1e1c0a785cb16d62dec22f8453170202945ba4127836200f4130410780ae307c25b40e9888e2dea073c06f16f20f7401e8acb007e0ff43c187890f021c4c23b81070af6060c0c28f1d164102960378b7907ba00f45658513007e049c1fe85f1092a01245a4407996fe020c3fd407796fe01dc227837280ef01bc5bc807716ee133c02e807d007a2b2c0418b7506e6136422e8a530192322c37586af0f2e0aac05e81c503922c8457c818503c101de0378b79087a2dd42218b7b01a2112c52990930dea1e94275406f80f22aa459e803d1596062c39a80a516ea00fc03786e9092a01dc0758a5280f3039c2548b7b167a065403c8b77167a01bc01e8acb0a8203a422590211642294c392857b0e3903a62a080e880f32cf407384a916f612540b38b2100f206b40b98199029204ec04182ab017a072c5b982b505622dac327828d165609ca0ccc03d167a059c59081ad00f2052409d80e709522dec2588495014a020c73d81a5071e05cc15580bd03962dcc15a864f04e905ce265805d01a21e820b3c0e7096612c44e081990276020c0a481c5017a163c77987ab003602441e081728293039c25481488277039c2548b7b02762cf2073cb3d0dd22dec073813b89be0652073c6e916f62cf40528b7500de00f4565819d01ce14bc2a0854316ee2be42658cef17963f42073c19d167a01bc01e8acb01ce2ddc2ae8e3b0af6112c590872514a5039e0b38a531f1e34c40c186e916f6132c02e819d167a034401e8acb013e2c8409d80e70b4216ec24881cb16e630f43278b6682cf1ba45bd84cb014a2dd41ed805d033a16ac59e80d1007a2b2c01f846f21262db4375878b0e421cf434c809f164201e407381ad030a1fcc0b38c750db22e8427c82e70bb22fca0cecb3d0dd22dec0cac5c516fd042e2658ea50a72435438f40a58e6a113c037c19d021601bc2208b7480df07340c1810b07d213740528b21032a2dfc0dc803d1596039c0378aa916fa337c386872102ce15ec24684a90be507360378aa9033a010c0ca8b7f16fa)) (q (ReplayFast.packedGroup 6 0x22e214fc62f2082242c30581eb11462454783820284f31aac34182610b6613842cd8daf09ca136c117859d036a041c10e869f07a2085c13c814d11463c1c56142998b0628aa13cc1571df6014c2324261836a1a9c1304269858a02f2117c1b50d4e1a0c117826187a60b54337422f8b66225a083c6790d06000c2d08a9505aa236c41d85b3020d08760da869f0ac219e403f82490cf21a142ce906311b60c2c1e9828f0f3106d634f81b510d21a9c34f89230d5619e410b88a31182245444282e503da3d843b187d11be2247c3298fd31cba092426041b58d4e1a7c49186ab042e1a5c0fd88691146230448a8885124a08447b081b50bae1d8c3ae87d91eaa14dc30b41178f3a029408b42198a56211210ac9231176211c44388a903e218ec0b242039fd20c22100c68100ca196c3078413037a16a20fdc3551c2a07720fcc0a11152222c1ab884a83cb028444a885506ae22c20cfc19f114507760ee886906ae039a0eec0a1118107067c288d907122dc20cfc15910d100a60be817b003600a2011c11b0826008c0fc82010aea180a011c41d004506561d9839506c209ac77480890706071402641658c62368a0adc895103a0204437412583da333a07dc0fb101d03f613583830786013207dce65102d01c61ad807081f30ed41db40ef8072002203fc59f1d0101de7c085b90b6e0652014c84900520e0a01ecc89055100b62b38cf109f61a4c5ff802d1dbe2b6c55d900d021a00f403b807f01f205942ac822f0d8e03bc354847c81df03bc354821481f31b1c077842f053210ac154819f06260faa03fc07f086e10cc01e897680ff01fc67884db1bbd01fe27d8567005a2b6c232814117a101de7d0855d1f4611940a08edc807b00b455d8cf1007a00ac03f403d805a2b6c27d900d007a1e8c5ff8076807b04940168adb021a3b7c36384fb201a15145ff856719e203ec077814d028638143d1803d02ee07ec40a826902ca0bfc56783bd0c7900f60168adb021a13ec80680fb0d260d9c3518fa908f900b627d854519e203ec202803d01f203f42ce852300fe00b42b381571e0611642c88126805b04cc016407f8cae17ac03f40fd85b200f207cc15b038203e401e8405082613ec2a28bff0ace33c42ce85230cae03bc07e881504d2189c016813302ae3e7c16841c1807a03bc16e83d282b700f432b8693179903f632b820903ba01fe1348314807b13ec2a28bff19e203bc349807f02b6070401e86c703ca205201ec0ef09f600f407e85670406417c70283d305aa0ba2101c03d040603f20f2c6a903c9080e07783d083832b5409ec6c7027a20520adc56717fe00f4202841309f6151407786931002212440188791e3a099c7028751005903f635484fb17fe33c407e807f0a8a03bc34981e5102a1b1c26688f8824b303c47c40fd880a049403f84050a4603f417a413d8d8e21ac13c80ad097503f609980ef09f61514404856701f637f477c407f880a104c27d85450ace1a4c3548bc3005a04cc70285ed043a082201ec41309f6151434982170d52289c5ff8cf10ace16bc354840508260fd427d854501f603bc349813d086610dc21f84411d1e056c0e080ad07920b5c36e804300fe213c01e80fd10cd07066a78ad1057a0b0c14f415b8d520f0c130817b02b504f65ff8cf10ace16bc354840509f615142ad81331e3a04f40adc02d100641da09ec6a909f6159c2aa85b70ab6155c2a28bff19e203ec077869300422054363905f027a0f246e2877a827b20ec27340fb8e1604e40ad820305da04f435884fb0d26086c21780fa82b708640e0815b05ef0d6c47c41c199e215ac5ff813905da1ac407784fb0d2635e429281190d8e20540e081e50b150bd656d84150059085610a801d09590bb617682f707aa1b7a176cbff06220be417b82f505da04f435880ef09f61a4c2b58aff15b6149423e86c704290c4620a82f705f20f84016413d827a0bdc17c831b062200b41f4870a86230c4407786930682148c46d4341863604f417b82f90d123e94016431b82320c46188841515b50c567638650862304f417b82f9005a0f8456d42d981de1a4c46d413d85b21ac427d869315b604f420a871685bb0b5c15a42d98f4638aa168c44108ae401a09ec13d0d6215bc80385071c16009c77882f90daa3a7214cc5df07e5080e35582dd040605dc14c82d107722e4c164835b1789080e16c82030d1217842ed8cf51d39080e101804700a20b441ad8faa84073ea4188802b040623e2189c08901aa16a42b384648407085c547820286231a445f58807005a075c74e430f8912022a16ec2d1082e101c4038d6d05b30ee4168cfa911f10ad633386a9109a19a408742ab83ae2922151c5fd14ed0a561608ed905410a36347869f0bcd09de1a38fba84e7016c8154271974a3b542f1806284c3009c00d8bed10ad097e15480470c3101be10883570011017e2d1829500be106432c81191b2201ba12bc64d0cdd08f6300831b048608dc562421780320d8c70a41ff85ca3d2a0fac5d3077607c43188e0883cf21a4735885083c321a47328850839b090c3a640eb806203aa0a7c1b1029d00fe00c803e82630d04098405d839201720e0c505159906e611b8758816305c405841ad87320a620cec10109ee058c3da8fe70c3506660f985d504b638c4636417387763d8448f80651109) (ReplayFast.packedGroup 6 0x4b633c8b550daa136c56b40f98d221a3c820866b000a1a3c34890410cf219ec31688ab19fa1a54451869312161b0c33f86c51076010c60c82c1181622944148ae70dae16d400e815906aa235c0e2819d02ce415c6af8723029a377c1324005a12a04b4348868f000a198482040438d8a02841ad808705ae03e41e84005825a02cc348867f0d1e1a4c34a813902e60014119890f120e227c51181fb089610f44fe8949141a0f3401b8a071aba268c0d88043195905ce050835b13f9001636082bf01661b0c362868f0d261a540cf89151146092448588c102e627f451182e513761de40a880051f99069e0c2898c825b139484a812d19fa0b5436186910cf219fc362868f0d261a5405e89770862228c48588a5105221345738355038a16d446b8159033a059c14081a504a6357c6ef841f14d1059e3478834828326244c689cf18f20adc842412d8d221a3c34a80ab015e036c06f80d705ae03cc1128139136a24c44c7894d208210c40758f3b020e12644d940eb929a33ec37686f90d261b0434a8495064a03ac74f8183030e258c4c580ed211d041e34788fc81ef07cc84b40bb86463eb2059c67d025a02ec2b786b906aa02cc36290dc81e71a4434a883b040902ee09682150175021e348868f0d2a081404340c78a5e19f410d856f028e050408340bb816604b405d82d505ae19e407b40bb81661a443478695040a08944d583cd0d221a54102868f044a263c54580b3025a0b3436186790d8a28bc67e866101ae00a44a681a7158e059c0c3898a816709fc34780bb0166230205dc12d0cfa1b542b786b8816709fc05d86090d821b1413d82df0d2a1a3c1b3819b025a27bc1698a2f0cda1fe4330899721a2252c4fb81b1168e02cc4aa8057001200c415b8327086e031c4c089f50a8603cc232427f825a085633e877e825b04b40eec68f0d2218f2096c6910d1e410409681dd13fa0f347a0812d027207744fe83cd0cf22d5441d41398d221a3c34a8546825b14bc348868f20822cc418f81391312268c0d7812d17921bc415f8ec51296252467d895e83bb1a3c0ee42038d221a54145820482e71a3c34a88a303e2078207ec68f0d2a066a05dc6910d1e1a5410283670336021a052c2fb067101be1c7808901fa05ac026404999422e84480401b842e1a7c451869f1216012434f86a712460b0c35586a90d2e1a140f088c1122a0b9427a80a506d2006c49285d70f761fac3f786770fc21dac3d78767029e145c7b0839f1e0e22145e0837f0da6068c12c891d1bf623f200dc69f0d52245435588c103c21a9c491868516b601bc09383b317ae0e24007801b02c224744428c771e263d82052c69f0d56230417286a7124607841088217033e1aa448a86970d0219e446b80431fda20d407f80a50ca62d6c037812705de24742d680bb03d631b43ae876117ee1da403c8ba3029e0584237839f19ce0b8458b40bb8d561a9c5ad86530d02182c30784550d9e2e12052c2e5124a175c13f8faf11f21d741fa817318da1b1c78d40498d3e247c05281fb05ca1a7c35389230ba60b0c35586a90d2e19e4101885d10b213d405d8049109609fc707875d07f20c0c42a8bb3110502ee34f88590d52217417282c30cf2085c10a885506a202ec7f542158d3e1a9c49185d30d2e2c4a101c69f0d4e07d449140a58d3e1a9c49185d305861aac3548679042e211c45988b903f607c43188435116202941a88214814b22cc052820285871aa434f8248857b00b401442bb9146235c61d8834853f117c22986da853301d4414429598c60d2a140c6651766071475841a7834e38cc0d4427f8d320c5a13cc239168509ce4728e651245053e0fd87ec814f06c4158814f0e72029a0bdc6591ead00a61c48f8117e20ecc15d808b0b7e16e40bd8f5d0051098634882f282cf206c40e8825106620840b3881881f703ec139425581f642aa117c0fb2095087607d8ffe840303ec36c40a781f6029a0ffc0fb0f2d078e07d8756820f041c4fc40738eda2fdc0b180731ab5070e7698294836b154c2b18526832b399431e418b8cd620ea0bcc1c3038a3bf20acc91d1cca23aa007c3b3032a003a09ec3a91c4a0d6c03885090dc616ea08bc11705020a0c4e84117934e09fc4d44107802e25aa05dc219103101fe353869f12461aac10b81e1118201fc1b3901900dd01fe34f88350d56230417286a71246078410881590d521a5c05d839f07660ca40ff88d70ed63c1c3af81730b3a01fa05dc3930d3e1a9c49186ab11820784354891502b2006c48e84f90a16247c10080bb03d624943ce85d715821d7205dc69f03f6003c41a88d700ff1a7c03f81eb0402062c48f407f98da1d745fb891d1fc22452024c07f10b9006e33c81b5020e006c074800f0b3a012203fc81900862162024c2170d3e228c34f81fb121620d434f86ab122a010e0808fed1b4222a478587b0803706d433c807f0d3e21a447e869f042e228c10b86810d4e1a7c0da8107045e1b1c2ce826109b6139427083d104f2054c1e981510cf201fc00d84670c7a183c02482988037085c0fd86810d4e1aac34f81b5020e087411786c70b3a098426d86830b6613842cd83d104f2054c14f83d3059a19e405d80430172248c03f868508aa006c3cc877d03c5006e1fa8179004e006c09e81eb022e1d8c3b287470f5e0954485821117ba)))) (q (q (q (ReplayFast.packedGroup 6 0x1449b80831266035c116879280db0d54036408380820b1c3478691129218f4228893d088a004449889450cfa010c0418e050aae050c402806c825f00144f290a5138904b60028dbb1351035e6008ecc81a318440028a23128a27ac5088451006a090c0658a0b00d20f6c375878b1886187c4e580cf83a2392a066c9dd0c7e0732060c243090600ea033c005019603044a94041800a1b1434783d311f100ce033893d008224c2008c0d7025a033c1cf801101a218bc06680050d2219ec33c86c50d1e1a54820862d0886204434786912082184433c867f0d260d4c4858033127a144c4a2412d80221b0c362868f0d261a5485888a3121604045498166819f004407f80d1019a0014348868f0d261a540678c7d2162081415589e1127600bc13d895704a2086409d40cf8022034406686910d1e033c096904102961844019412d82961b0c362868f0d2624bc49d8945066a005c2978daf1f8a24b40c2882a81f7001411f8239126d03e636a89cc819f004407f80d10c5e19ec33c9089043e18b2008c0d10d221a3c82080d1019a0014347869301f2110c21b8011049227aa008c0cd01a203e422184370d1e1a4c00882491289004606680d101f2110c31580fb0286184434880cb04a21d0c37586f318861d6c067812d08c6032c00286c50d820a944ec89bd12fa264c06c90a31d4206bc00889d3036e1fec29989da825b09ec15682ce819f050c02886910d261a54271820b019e073c0c190a312f626440d7862881f71844002892912d225943488695040a09ec0dc40f98c5e1a3c17b80f881e7184c49140df8c224102068c0cd000a1b0c34886c50d820344222909b129227b401b80df0c8e41ac4e786e10de61d6c00289ed0d2241ac4e782af046e032c34a87cd059d037e06884450886288c00b852f019a1a4434a80df085632f206fc005088a110c51180170a5e426c28980ff129227b4065861101be1c3c0ab80f31b5e069c4d140df81ca00cc4c440d1819a1b0c36286c101be034423481510c8e03ec0a58988824729cc10240fb81f60c7c6b489a281f7285407c80fb1da6273a07dc00513da032c6da86eb0802289438a80e51a4e1b5450340f98cf619e42a7862c81a3116c0688123019a055c34886951dae081400286c50d261b0407c40d18d22033434a82051dae001436286930d82034407ccd4d019e00f40ec8e2301bb136c6c740d18d1e1a44066863d0c221a54102827b000a1b1436080f912da25844b4803701a20d9c1e981b901ba2592068c00512d20c7c19b80d112c903e63478691019a18f4308845b02ae00ce01986910d2a3b5c102800501f20c7c19b80fb138603444f140f984f60014362868f0d821a541b380f907a614bc06e8017139606e44f540fb8066001418f833701f6272c06889ea81f7144c07940f9800a1b14347869506ce441c1e940f38d2603ca06fc0cd0d221a3c3498695127e24f44a483db08b63b5c31e89450c22037c49581431252144c00b852f0a62251c0e4813f01e70d6c46f40df8d221a5476b8205000a1b1434986c10a6a005c21389290f2235340678bc9007a18340c9892c819b021c06640db8d221a4c1f184a3083d033606689f101af015400286910d8a1a4c3608695040a10ac69e841f096a00f2066c0050d221a3c349808713be24e401b80cd13fa18f4222845b0c2227cc4fc812f001208dc37086eb0f162d0476640d1846e0abc87286e0819b00144ef825103c102ce42c83f910a9021e34a868f03360014078406d800a1b141eb86910d1e1a4c47788e107f22372033c037006a26ba002c6c5212a0c840028eb90d22425403381950009019e84a86c500ce01b406d8aea80db019c0028611212a02cc36186910d8a1a3c360869500da033405580af017e035c16b80f301a20cfc22a84c5010e089454881e481a30c7c050800912720eac4d540cd80ce42543628aea80db1b1484a806707a2001406f845b19ae0572033c0050c3a00140368a8b04f606ac05c80ab212a0f34308806701f204b406684f108b612544a28a0b133e28443ef80c916da25742678709142d033636284651536052c066899d12862724501897101f62612066c0d1125e26644cd80cd078d034651b80d1127e25bc4c189c5140203ee1938d6881a30344265814101f6270c5b68932828324ec5b689fe81f7132c06882b701f608bc375879507ce109464c893c825b11542288945133e286c4e58a051422015c06682b7099608bc0ff87950dd6427a07cc69301661a3c1244067a12a0f34002862f016619fc0a3845f08c20534046804300ce25e41018798811b261c4cf8a1b139628145088973064e034415b84cb04a9019e033835501660b3434786930d2a2d0c02184bf02920232036d0950d221a3c34a806d03160892036c06d212a0f3433c8b5501e6263c2e789b480871a4434786930d2a12fc5a18c0103e2243a002c00501f2036c06f846700864252075c62d2081010e06b80df01b602bc05586910cf619e4347869505ae03cc0218225027224c44c790410c5a302c0158cc30cc203aa07cc0f9025a22ac0b9866702720afc41d81ab0cf220a433086d7140e08a40e281c9028104b645580050cf619e436280f9027228540b9827b025a20ec4bb86110c5a292c160802b039e277441486d70b6a281c0e28493131a286412e82472051) (ReplayFast.packedGroup 6 0x1a44347863d208225244f689cf046e21a2018c0050d221b1434786c10d2a00c431e90411bd200cc4dd82a1044900ce00286910d8a1b0434a81d7024500c6018862b0066187c09c4033806200cc30f8948806700c4019861f142900ce01980310c22004400286c50d82187c50f846700a60aa44dd9087006a04ec50c8cb3193d00ce01880050c3e27b2018c011000a1b0c34886c10d2a00cc4f4805700a60aac4f184c50062254a02bc005006624dc34789a9049621a2029c055216100ce0198251007500ce00889430d861a44360869503c2091449890b1055601542628927127a00c624e8106802300140088053006200cc49b8931019a091402b403380a600c40088005006626a44f1824b0be2015e348868f10c500ce05880530c5e00c423486910d1e1a4c1288033208210dc5a1403b8d1e21a2019c011006200cc065805304a201a43758c43016218bc23489b70076285c02b82070e52351c31f81cd13b1015e00880b1136e014c348868f1396410430890a48077004405889b700a600c450585f10066032c12880690dda1e14317846909ae39cc1ee895d07fe0364320403181620044018894500ae00ec50b4057800a27ac4db86910d8a1a4c36083e3210e128c7c180cf15de0aa406b895c807702c40188945000a27ac00889b7006a10ec50880530c42184404140318876001405f80c10062034406489948063004401880530c5e10ec058908b018202fc03682c9007600d406d818301b2266c14885c1140218cc509403b8196060c06c805708760b244d884cf131e029c4d686330b8226e2018c03b018202fc00880530876019c06880dd1362253401880da81bb1b0400286c505521a443498cc50d1e1a5401a813b0dda1be406d89590506331c0c1908f041e25ba06dc6910d1e037c31040d18022014c00286910d1e27944d4824b006a037c6a4403b818202fc0088053087601b416480b10c5e00143478693092a13b425a81fd00ce06ac01d89e51352092c01a81bb049d00ee0338251007626c44a684cf0062087412782b10a62420c4d6403b806a04ec37586ed0f021be401d89590c42133c1ef86111fbe11e2060c0bf002200140688495094612d44d989e70182256a068c0dd0d221a4c66280bf0022014c00286c50d1e1b0434a82a901a2423c06d89a912a625a447d815b01ee083a06dc0110d82001436282a90d221a3c34a80db044a253206dc05304a21a3c0aa40d78c7e1a3c3498695039a0a0c107864f12cd034603380050306033c4d989e712b6091468e8c7b198d033e36186910d8a1a4c1f18aef035102fe00886c30d221b1434980bf12820f8c84384a315de06a406740bf817e136c6c780bf087624fc0088931000a24dc02986910d1e249c0678183198e1bec62e80df2051033e4988005126e249c14186c10d8a0aa43488693198a1a3c34a908f041e24a205fc43b127e0f7c26784db002224c4002893700da125425a892700761bec37b8c5d0f0240a423c86110c7e0b2433740b18022001436286c1088601b402084db010602c415482a101b202fa066c9310be224f205fc6790dae19845748f008163110c0368041010619ec33c867f0cfa02fc5a58baf0c9e29d4160868f016223e205fc4db0082110c0298011000a1a4433c868f0d2a1b5c47c8225105226a449889b1131e269c4dc80bf01b20ab402b82510366134c0f18005022e254c4a6827d12a1020e844805280831b54020406d80a618bc348867b0cf21a3c075405380a6116c4a48011089e00cc00289ed137604ec375878b00821b54221845b142a113c50683db144a134c21185391312071c165880500da052c4fe405389b60044348868f00a6288c4db844501a218f2029c0830082004402980db019a114401980d7025a1bac3c58c4301c6001407889e5137e278c1ed8231019d03c612190a5025e270c38380f881af0044020808300a6036c06684510066001406b81df0e4e03c409686eb0f1603f44f989f10e0e1b544fd40d781ae1bac096c12d096e00144ca813b84863aca06bc4510f16038c06b89d513ae1c1c36a89da81c726c44d787072105035e3c58057000a074c06b89e513c60f6c76682010a5e14d4071897f0686441a06bc24301960ab413e8c9100d1033600289ed137611a450a8243019600d403486eb0dda1e2c38a8c430df240a48528a19139e3e0c06b80cc81b7014c041804100220014222843b13da26ec0198243019601a437586ed0e2a310c37c90a5139e035c4ee81cd0c7e1ca206bc2c7137600144f686c50d82077c06b80d913460aa44af8dab198e061c4c640d78c66342c2fb8a2513121f044c640538106010400880050d861b14360861100a6111421d909b13da26ec0198243019601a4376878501ae408421c8a19003e0f6406d86470a260ff424a849b12be03640498d8d11e61ff415040db94321b0c34986950cfa1eb40c1877312be064c4d185990b8228940e585ba81af00440298083088a26ec00289ed0c22010406d80d901ae273c109831f10522cc206dc9bb000a1a44362868f0d821a54154822481af0b1c1148333202d014e0418011000a1b0c36286c101ae27b44dd8469142a090c0658035027614bc00b824f0c8e286402980da8277035c00880431375035e30881dc81071a3c348894910262524222893f08a224f40088931128a)) (q (ReplayFast.packedGroup 6 0x198449140bd8ede1d7c6368a59186500461328010814f247c08980a707ed02ce6208740816313f40ac40a9868a0562036c3950b4e01b2053c91f103e07c40594005800a376a052c3b31961027e080861a811f1b1c1204005800a0c62046c0050a31021e00283a281070014061407b800a236a010c005004101b60028cd080d300147404067800a162202fc0050bc9016e002903880af00145f24055800a3ee2029c0051f0d011e0028e3e807b001479a4039800a3452018c00517850056002868c800f001c1b28005000e15cc7358e2909fe1a2c34184f30e3603fc2a48159044200e420685a319e22eec1aa814d0d420a347bf84a72032119427684090062195466880151ac20c140f5829d08de00f42d58efd073e05642d6827311220c243ae8769008e232c42d85511169011e2e98f55116d00f62bf87bd0ec20c24448403196522a643198b92802b001c2b98e6b0e36088401c8205073a307457b90190741001e7e1803d182205642ba801501fe29b4003865d0caa221441a88d701ce249413a816304b641fc59387750e5e1734603400781ce00c40298c111f86103400a8119008e001c237803d0236168c2ba85250d0613cc07f81590722015402b857f0f7a1d84184834f03f1015e002840d1f86005408c8047000e168c2ba85250d161a0c608803919e216ac36b8fbd0cce0a645724055800a05641aa83cb06121d745fb8df50afd00c6029840d1f86005408c8047000e11bc2d185750a4a1a1c34180ff1822056401c8cf11e4200c46b88481122a07ac14a817b09de0a7c02a835506121d745fb8ba280ab06044264053800a011c2d1801502363f0c01e8dca808f00142d18bcd11f1010e00280e880830014366403d982210342d18cf10aea1494341868b038223e201dcb39162a15f459a4039881a15d455d87e5027a23e201ac72d031e058c46b4033800a00b427d8ce28063106c02f402f8b3e056200bc3f90bf20fea008c46b08da1534216841e801b17ac013826f05f602940068f38800309840004005802200bc0a38153029a0104002845f089a11645a980170062261c50d8a0b14420394085401780220104002845f134100160028041002200bc36086c5029a054c0a386c30c8e288c4c48bd314490016008802f002e19f40a386790082382c0a980390d1e1a4c3178005088e092401a40058c5e004401780170d221a54102814d02a600140a380390cf619e434786930cfa410448588a31c0a18b42728441007600cc6d2816702022594018827912d100ee02080050d821a4434a80170022081436280471a7a00f436184bd1a62005c0088047005e34f40ec86c10d8a1a4434a8205029a1b0c0d28005007a035476b867f0cfa164c01d80bd059602a201dc011005e1b140a686c30cf223cc36b4033805e004400b86c10d8a1a4434a8205008e34f40a686c3000a00f469881a5007219e433d862d088219f40a381531c0a03542158f3b013e157c0b68662802f00bc008815300660044348868f0d261a5401d8043002e113422089bb141a144c0818898802f00cc021801701fe00bc0088147180225e2021c03b006603fc0178011000a1a44362868f0d821a544db8a2308be113422c8a1b1422282c11282a9054203540a382c5133e261c0d780e5021628843fd808d0c3e29fa01dc02f000a1a44362868f0d821a54317803b008627ac4db8035048a089415082c106b6214a021c033002e14bc01d80ff005e0044021814712f100ee0198011088200ec00b852f00aa42bc02940558d1e1a4c289890a80a7005c29780050d1e1a4c4e1827913c500ee348868f007626da019c02f006600c201dca0b0be2247a01ac9cb144619ec33c868f142218b407940318022054c0184033805e004433c867d0ac200cc2268147029a156c0218962806715840178011000a1b0c34886790d8a1a3c360867d028e05344b189690c8e091443185f112da11042ad8042806305344b9402f810e00440178031089627f400289df00221a4433d86790d1e41040f0862d048a00e44d54031805e27f400289df00221a3c34989f900622d0c021823901de26aa018c01113fa1a4434780c7208100be008846113f2117c4fb85cb132d00463478869005e00cc3088031002207ec01a803b00a6250c4998939126a016c07d894900aa015c1fa894301a6108426583e708ca31740a5807b125606bc4974055929224f422a89450b9624ba029c6950d8200143628691040a29cc00e82a508563b5c1958251046e27244e7861100a6270c84986eb0f160f9c30e89c480a71a443498695087e421c84c89c5138e023c64f81210f2a014c4b2403b8d2a00bc36080050d8a1a440188035040a29cc00e82a508563b5c019861100221a4c4f48937137e0cac07d89ed0076278c44d90872132279c0478c9f02421e544b480538dea36d201dc611000a18741e389e4805f004400286910d2a014c10281d9190609ec69e8055005e27a449b895300ce278a017c03b00a6076469e80550d221a54102827b190600c4008802f046e27244a789c300cf12743ef402f80221a540298c830076076469e8055005e1a44102827b006600c434789431266249c49e80fb1a4212744a4848f00af187449f40538d1e00c44348035806a014c49882371349014e1218606806b001449b89a9046226fa019c031000a) (ReplayFast.packedGroup 6 0x39c00788f90726002410b8369106a3f8419087bd11821d840f0819f077631c4636891f01fe07ac5a8800a801f002447c836901b2003c1c9807b016203642ba80fb0a4a10140198028801f02c406c800901ce0b9c10b85750a4a0fd4209819f0069000600d82170bba194c04c80008013002446b88fd11f2085c451888503c207b4007836f11823d843b187530512011c41a400f859a0172004c00f11ae039c00488f91cc20b54042807f0eed003e46b800f11f1014e0178068808f019c004808a8053038c28e80e4801b0034033808a802f07cc1fc83071e8e1d943d78016801b23e41c480531182008c48580e71e0e021440580291f1a011c7a0866912460d546fc80410b9217340068805044e07841088b3e80a70dbc47c404781823e0201ac8a3123e20e40208052806703b419e81891b2d00b601382fb03b607642f4902e8047159c01186ad086e00b420981ac805b01bc011805909d2046c5ff802d006603fc0608661006a017a011c05901fe00cc01689230046247c82085d3003200cc48f806f044a17d43ea876700bd008e019805901fe159c01684fb082601f470186c701b2039c0118035008e07ac58880a31509011e0fd83088047008c00385dd16a238d46408c17008e339a01ac05901fe00cc01680070ec223e444288fd106a0af4040803480bf247c41c88a31ea2230202cc5671af200b400384fb0a76387c01983f50dbe247c037805900c20894102805f208217ec55287d5110a20d4073815515c20402030c0330031017e2b38d79082a01bc27d84371c0a0424099805e80b3159c6bb80d9006613ec29d8d7907ea1b7c48f802d00de18bc21f863d08522afc099902f042e198447c8225124a2fc404885fb11ae221403080e6806713ec2b48e6b0d4608841b280590f9e16446bc853b1d0603640168415087e00cc70f855b026604dc817837100e304ac413405986ca088435185691cd601bc27d850f0a5e001c0168e8d021a41d416d8ff11fb2050c0a686bd0892156c3389019018216e421f8445205e0384134820505b6078419d856511da1edc0f7871500b218345798af515da2bc419887c3146101be3f288f90ad601c2029c2eb1249013e83f8924808323e444281e10082247c02788d7019a1d8c3e88165017d013e0b880531181010644281ed11fa194c02088d702e2004446088351ec21d8c3a98289059a3982020c88503da23f406687630eca1d4c3cf872f0cc2248c020883501320204143825919ce11bc24f85cf0b923d8c54f857512150106066875d0ed21d8c3a9876105ce194c0f6839501fa010448580db00f21d5446080cf073e0dac08283d2804b09ec01288d7042e228c17386a904b223e415a8925058a043c061809b00dd01261cd865b0346235c45182e711fa24940328a431142067c0f080db1216006c27b84750eaa2304094804f124619b404d85ab021e01243de876118da07ac3f1409b8cd62132027c6110bae1a6c10881c31a22171c2e18b3e8017002c0a28835124a23e446088d711fa228c32d819f009e0e7c016806500fe03645aa86d702c611d407781311d5229944678b2280df175c491404f87260514005865b00de096404d81eb102a007402785532015026e15d80d900c901be41a8145124a002c45188d705ce23f40168065122a290406c406780ce194c00840138d8e004406d86cb1d9e05dc1fa87e901fe004c3118ef48027169400d8b550026233c77a404d82ee0fd476780ff0a2a158402688cf15b1019e47c80e700120d74045891f11820784029c1f5017d011e27083e4807f002432a808a804b00244424011871e004406d80408023009400888f90012022c23786890cce19440428217008e39846ef803f0bfe4104112863d040a2a945b1849911f900fe7308009071e022c1be82fd042e00fa008c0530022017673088f880a71e6c47c401184da23e43e4838f01fa006c008800907663e145eb8b550082014c0cb8ea921a2017429e8156807f17fc0d08111007d0096033800901fa00941c7801b0116085c47c80e700823e347c28e570f360d543de82e30d121d841818651044a07ac2c2860e80cf002407e8025010a006c045825904de23e4073888510162d5472b8e6101a61efc1668753050a07ac0f983ad123d00fe13787ff19ba05da012c4f7121500467ba88f88013202c1c788f91cc200247c28ee900360a3c521400980ce3e3473082d505ae002431f830f042e0094087803f107613c41cb816b14860294170814d02a20444008862f04b2029a01fcb550d06006c2d2853e8013009413d838f0306249432b8661077e09ac0379041038618f401f8223001e0b7c093800917122aac15981d50dfe299c03a804c804b196c47c8a4300363e1404d88f9004a0ecc187816e8137196c012838f11f2290c1d98e6100362d5441d89770e760ec40e2809b0efa0e0a080c871010222c205acefd016a2e4c05b8ea881fb290c47c40fb8162036429340f989b23aa207bc0d701820392079c57b0b5103c62bd850c81df15ec24840eb8af605f2074c57b02fd03962ca815881c716640ac40df8b36056206ec48702b1036e2d0815881b316740ac40d78a060562027c01d009d035634d814e81a70b1412b40d183f61852067c1fb0aa103360fd8e1a819707ec0df40c783f60832061c24d0dad03062d88158817f))) (q (q (ReplayFast.packedGroup 6 0x15dc0004015801e2242001c0030a7d004e35080008023237c007ce650001002e2bc8000801300047478001177600041b285a5001208842d187e50046003c29184591c3e000473581571b5e002a007c0010d660d9411080090b4639ac3f2834d01b21694011850f0022005400780ff0a4204340a18057205e0dc41028019002e004a00cc3ef0002081473582db11ce047c0f34013807603e4009400f8046003c2944017802e00041028e6b05b6111447381e7047a050c08f4017840a173c2e68b60802b000400886b306ca16947358009044208142d182db0fca0d3406c80230a1e02dc05580b904c608a404b846507de015421c8f1107b239241e1814302f20dc40098827002a005c55081871639005e064803700d61bb43c283fd013a05a41978b591d2e2d3200aca631451004e59b8b3314761c6459a4011800208842d180091cd60d942d28d31029a14a400881790015004600083650442002473585a501b21404817800b86e20814038400980020d943f28221069a16942d186cb0d8e39ac00580090a02147c29080111a6201d4455825e8023008c0ab813f0172098c255400b80021aec341800b0a4611640af400fa04e055a004c00100120d9400780110002082434f80308023000401180090016168c29187e506ca003c00886cb0d8e205400a84bb1a6218d405580af0026055a00ac0010012002c3f286c70b461b2c40a80230a460d9400780111cd60a4c154815702ea0b7c3048013827e0d342a686b314ee19345f6401180021b2c3638e6b0d0a023435b820908b2055c07a813f01560b7c049808e801f00041b287e50d8e1b2c004800b0a46168c205800f0d0a200c04686b705fe03d456c400f8002002c74780010d660a8a005c525074e14a4726800900160004006823b0d961b1c735817505520d9430c400d84420002005c0011776002c294814d000214a4110846d0d66016a005c0010a52002c53486be8017000429286c7074e393400486cb102a03642948023069a003411a8d31015602bc005400d800214941a686c7074e393400486cb102a036429480231cd6023c15c8ec505be1824005c46508720fb4005836d061a1acc00a400b80020d3401187e519d61acc01c8087018a0ddc05a40098002008c735801f14e21b1c365834d082a14a402280510096023c15382b91a1e182446840078d1617a41968384800715d427f87f50b16100a000c003000e0002002c02d016200c2001c90b11f200040018389001e00647c688a30b060d5419088c11fd6245403b800c8007004c41a88d70002242c47c80190036228c001839300a6058c0ce818d156631ba001c8d70032228c17380130b06006c41a800112162214002892504b6000c6d089150012058c0c6907e801300bc06080f701ae030c36b83790ba200f2001c005124a242c00088d7002620d400c801b0b06005c48f888511460b9c3d387b10eda1ecc00887671e4a00bc7e3839f0006028436b8915049223042d584f501750016000890b11ae004c41a80190036160c00b891f0cb2221445185dd04c200143d380110015001600c80130b06006c41a88d70002242c6d08915000a00240b18bfb0b9a2af200bc885114620e41a787630eba1d943ee8bf70e5e1ebc6ff8da108fe249400289148027235c00088f90b4e004c48f801900d2228c442806d124a067c0cc401380020fc447c40118eda13dc0b18073009d003e01f80108017177406e8651005e103c0de84c3042e320a004cd2d01d203ac2838b5e8007030400180f6800b0304054400385e21b5a000c0050a5e002c00d88f900120da410b88fd1146242c1738003124a003c00081e10196247c54b804901b63c340108027005603c2007c0050016242c0048217001e228a001c0050016242c10b88a30012000c007cf07033e3fb2001c217033e085c0058005001223e445180410106242c3308923072a13d400d8fed01fe0c8446081e10a16247c007839f00061b5c5aa86691076004c0e282970341003e002800b121613d410b88a311f20e5400483211182010404180db0cc2248c0f0850b123e3fb432b801b019e1dac3af87a9017a31b404481eb0099001647c8009042e00041c988a3122a001432b82b505ae0f5c1e98355073e003c3a08a571141003e47c80010726001448a82b505ae0f4c1cf83d706aa010c005890b042e228c47e8009106a3c1c0798fc70322027c06b80c10ec6173c0c381610f3e003c24f4005842e067c002400f88de037a002c1e10002002410b88a305ce23f4005890b06d22494065891f0cb623e403283930642230400780ad015e0b5c1e9839f000a02cc02440058016242c48a82171146006c0048369106a03cc04f80d70182058400280de801f000447c8009042e228c17388fd0016242c49280cb123e019448a801b001e20d40798fc701821d7436b809b0ed20e7c06a8922801f245400088f900120da410b802500910006073800f03060024173800b11fa3c1c442890b010200a44928001002e247a014c8fd001e2214040800904b6078409280cc801f002417388f9106a2214020892503c20334068875d059a1db45538f248017008c48a800b0b4a045447c8395034a0c04521800906d2003c14d800311e63dbc7b4400f822a0e542ba80948017002407382e7001e002c47e8835110a293c02089248017) (ReplayFast.packedGroup 3 0x3a016c025005900ee09a803a803f09c400f403d83f63a1201dc1fb0f3900c6018801e805700ac00f4025804a007a01cc0c70041005e00f80170012116418e4029842e005401c80ff000200a40f0803703f607b418487630fa200840b2802f805e003a01cc029042e005400f81fb004a000400b80090a5a0fd4317802d04ee00dc01040018b2e000201bcee3000100d608e800080673a3c00040318d660002007c00f11e100be31c8000805b003c456402b8d6a0002014c00f10ed00961af80008043003c476401f9c2a000200cc0010aee002432d841b036a00740fb8018803700ac401826700c500661c6822a802f)) (q (ReplayFast.packedGroup 2 0xf3a001c00b006500060088001002e00ac0048025001a008c0148003003a009c00d910706b200340158009001e085c01880290006009413382fb071a004c00f862f000a001c0f485250a4e17441fa80ff002a00e40f0400f801a00a454b8018801b003410b8015002615d4012802103c207c420880350ba6) (ReplayFast.packedGroup 1 0x85c000802f0005000601b8021000200b400a81e10ba618c40f8803b0a1607c4288803d0fae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26883 : (runProg 6 (evenMask 217) (s26883,get4 s26883 0) p26883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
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
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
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
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  intro h48 h64 h69 h76 h80 h84 h100 h112 h119 h120 h127
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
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
  have u60 := (R u64 (R u62 (R u48 Z3276 48) 62) 64)
  have u56 := (R u64 (R u62 (R u48 Z3278 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 Z3280 48) 62) 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26883 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3903 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z910,Z6574,Z910,Z910⟩,(R Z1736 u36 36),Z2596⟩,⟨⟨Z267,(R Z5301 u60 60),Z267,Z267⟩,⟨Z1082,Z6894,Z1082,Z1082⟩,Z1900,(R u121 Z2955 121)⟩,⟨⟨Z459,(R (R Z5758 u56 56) u120 120),Z459,Z459⟩,⟨Z1288,Z7233,Z1288,Z1288⟩,(R u121 Z2119 121),Z3382⟩,⟨⟨(R Z651 u69 69),Z6194,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1496 u125 125),Z7595,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R Z2318 u46 46) u61 61),Z3620⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4964 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,Z6690,Z961,Z961⟩,Z1765,Z2649⟩,⟨⟨(R u7 Z314 7),(R Z5413 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1124,Z6951,Z1124,Z1124⟩,(R (R Z1949 u46 46) u54 54),(R u121 Z3046 121)⟩,⟨⟨Z491,(R Z5864 u60 60),Z491,Z491⟩,⟨Z1346,Z7322,Z1346,Z1346⟩,Z2169,Z3441⟩,⟨⟨(R Z699 u80 80),(R Z6338 u80 80),(R Z699 u80 80),(R Z699 u80 80)⟩,(R Z1574 u32 32),(R u126 Z2384 126),Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5075 u32 32) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z981,Z6793,Z981,Z981⟩,(R u100 Z1848 100),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5506 u56 56) u60 60) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z7068 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z1973,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z574 76),Z6006,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1381,(R Z7421 u80 80),Z1381,Z1381⟩,Z2220,Z3503⟩,⟨⟨(R u71 Z742 71),Z6410,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u127 Z1594 127),(R u48 Z2461 48),Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5178 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,Z6832,Z1047,Z1047⟩,(R u100 Z1864 100),(R u127 (R u119 Z2862 119) 127)⟩,⟨⟨(R Z386 u80 80),(R (R Z5615 u32 32) u60 60),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7182,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u119 (R u71 Z2019 71) 119),Z3323⟩,⟨⟨Z599,Z6102,Z599,Z599⟩,⟨(R u76 Z1432 76),Z7557,(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2242,Z3566⟩,⟨⟨(R u65 Z851 65),Z6498,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u65 Z1689 65),(R u121 Z2542 121),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4305 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z914 u84 84),Z6610,(R Z914 u84 84),(R Z914 u84 84)⟩,Z1743,Z2607⟩,⟨⟨Z287,(R Z5327 u32 32),Z287,Z287⟩,⟨(R (R Z1102 u30 30) u54 54),Z6898,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z1908,(R u121 Z2962 121)⟩,⟨⟨(R u76 Z467 76),(R Z5784 u60 60),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z7260,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u121 Z2126 121),Z3388⟩,⟨⟨Z657,Z6226,Z657,Z657⟩,⟨(R u126 Z1530 126),Z7650,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2330,Z3637⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4989 u32 32) u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),Z6717,(R Z968 u84 84),(R Z968 u84 84)⟩,(R Z1790 u36 36),(R u119 Z2657 119)⟩,⟨⟨(R u71 Z319 71),(R Z5429 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1128,Z6961,Z1128,Z1128⟩,Z1954,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R Z515 u12 12),Z5958,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1363,Z7378,Z1363,Z1363⟩,Z2186,Z3447⟩,⟨⟨(R Z704 u80 80),Z6358,(R Z704 u80 80),(R Z704 u80 80)⟩,(R (R Z1578 u32 32) u63 63),(R Z2396 u112 112),Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5106 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z985,Z6801,Z985,Z985⟩,(R u100 Z1852 100),(R u119 Z2748 119)⟩,⟨⟨(R u7 Z339 7),(R Z5549 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z7096,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R u7 Z1981 7),(R u126 Z3208 126)⟩,⟨⟨(R u76 Z581 76),Z6022,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1388,Z7491,Z1388,Z1388⟩,Z2226,Z3517⟩,⟨⟨(R u71 Z749 71),Z6430,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1600,(R u64 (R u48 Z2471 48) 64),Z3763⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R (R Z5190 u56 56) u60 60) u84 84) u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1056,Z6876,Z1056,Z1056⟩,(R u100 Z1868 100),(R u127 (R u119 Z2866 119) 127)⟩,⟨⟨(R u1 Z398 1),(R (R Z5623 u32 32) u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z7193 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2030,Z3341⟩,⟨⟨Z625,Z6126,Z625,Z625⟩,⟨Z1447,Z7576,Z1447,Z1447⟩,Z2271,Z3572⟩,⟨⟨Z859,Z6514,Z859,Z859⟩,(R u65 Z1698 65),(R u121 Z2550 121),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4553,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z6638,Z926,Z926⟩,(R u100 Z1751 100),Z2613⟩,⟨⟨(R Z294 u69 69),(R (R (R Z5349 u32 32) u56 56) u120 120),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1107,Z6906,Z1107,Z1107⟩,(R Z1921 u69 69),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u76 Z477 76),(R Z5809 u60 60),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1325,Z7278,Z1325,Z1325⟩,Z2145,Z3415⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6298 u80 80),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1539 126),Z7678,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2339,Z3647⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5049 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,Z6750,Z973,Z973⟩,(R u100 Z1794 100),Z2670⟩,⟨⟨(R u71 Z327 71),(R Z5462 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z7017,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z1959,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z522 76),Z5974,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1370,(R Z7398 u80 80),Z1370,Z1370⟩,Z2194,Z3458⟩,⟨⟨(R u7 Z713 7),Z6374,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1582,(R u127 Z2439 127),Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5124 u32 32) u56 56) u84 84) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,Z6807,Z989,Z989⟩,(R u100 Z1856 100),(R Z2770 u125 125)⟩,⟨⟨(R u7 Z343 7),(R Z5575 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u56 56),Z7153,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u7 Z1992 7),(R u127 (R u119 Z3255 119) 127)⟩,⟨⟨(R u76 Z588 76),Z6054,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1392,Z7498,Z1392,Z1392⟩,Z2233,Z3525⟩,⟨⟨(R u1 Z814 1),Z6450,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1655 u80 80) u128 128),Z2507,Z3780⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5220 u60 60),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1070 u69 69),(R Z6886 u80 80),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1873,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5644 u32 32) u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),Z7204,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2080 u112 112) u120 120),Z3355⟩,⟨⟨Z635,Z6150,Z635,Z635⟩,⟨(R (R Z1472 u30 30) u61 61),Z7586,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u76 Z2278 76),Z3593⟩,⟨⟨Z879,Z6538,Z879,Z879⟩,(R u65 Z1704 65),Z2576,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4919 u60 60) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,Z6666,Z941,Z941⟩,Z1755,(R u119 Z2640 119)⟩,⟨⟨(R Z298 u69 69),(R Z5380 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1115,Z6918,Z1115,Z1115⟩,Z1928,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z481 76),(R Z5830 u60 60),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1337,Z7307,Z1337,Z1337⟩,(R (R Z2161 u46 46) u58 58),Z3425⟩,⟨⟨Z686,(R Z6318 u80 80),Z686,Z686⟩,⟨(R u126 Z1545 126),Z7777,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2346 u125 125),Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5065 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z977,Z6765,Z977,Z977⟩,Z1817,(R u100 Z2700 100)⟩,⟨⟨(R u71 Z331 71),(R Z5479 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z7047,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z1966,(R Z3119 u128 128)⟩,⟨⟨(R u76 Z529 76),Z5990,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1376,(R Z7408 u80 80),Z1376,Z1376⟩,Z2207,Z3472⟩,⟨⟨(R u7 Z720 7),Z6390,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u127 Z1586 127),(R u127 Z2446 127),Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5155 u60 60) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z6814,Z1023,Z1023⟩,(R u100 Z1860 100),(R u126 Z2815 126)⟩,⟨⟨(R u71 Z364 71),(R Z5600 u32 32),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),Z7167,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u71 Z2012 71),Z3317⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z6074,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u76 Z1423 76),Z7517,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2238,Z3547⟩,⟨⟨(R u65 Z843 65),Z6478,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1659,(R u57 Z2522 57),Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5245 u32 32) u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1075 u69 69),Z6890,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1894,(R u121 Z2949 121)⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5650 u32 32) u56 56) u60 60) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z7217,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2095 57),Z3373⟩,⟨⟨(R Z646 u69 69),Z6178,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1485,Z7591,Z1485,Z1485⟩,(R u100 (R u76 Z2288 76) 100),Z3609⟩,⟨⟨Z899,Z6554,Z899,Z899⟩,Z1729,(R (R Z2585 u54 54) u58 58),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4130 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z911 u84 84),Z6582,(R Z911 u84 84),(R Z911 u84 84)⟩,(R u100 Z1739 100),Z2598⟩,⟨⟨Z268,(R Z5308 u60 60),Z268,Z268⟩,⟨Z1088,Z6895,Z1088,Z1088⟩,Z1902,(R u121 Z2956 121)⟩,⟨⟨Z460,(R Z5759 u60 60),Z460,Z460⟩,⟨(R (R Z1310 u30 30) u58 58),Z7243,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u121 Z2121 121),Z3384⟩,⟨⟨Z652,Z6206,Z652,Z652⟩,⟨(R Z1497 u125 125),Z7625,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2320 u46 46) u61 61),Z3632⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4966 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),Z6694,(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z1787 u36 36),(R u119 Z2651 119)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5415 u56 56) u60 60) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1125,Z6953,Z1125,Z1125⟩,Z1951,(R u121 Z3047 121)⟩,⟨⟨Z493,(R (R (R Z5866 u56 56) u60 60) u120 120),Z493,Z493⟩,⟨Z1347,Z7326,Z1347,Z1347⟩,Z2180,Z3443⟩,⟨⟨(R Z700 u80 80),(R Z6342 u80 80),(R Z700 u80 80),(R Z700 u80 80)⟩,(R (R Z1575 u32 32) u63 63),(R u126 Z2391 126),Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5085 u56 56) u84 84) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,Z6795,Z982,Z982⟩,(R u100 Z1849 100),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨⟨(R u7 Z336 7),(R Z5511 u32 32),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R Z7078 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z1975,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z575 76),Z6010,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1384,(R Z7469 u80 80),Z1384,Z1384⟩,Z2222,Z3505⟩,⟨⟨(R u71 Z745 71),Z6418,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u127 Z1595 127),(R u64 (R u48 Z2462 48) 64),Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5181 u60 60) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,Z6835,Z1049,Z1049⟩,(R u100 Z1865 100),(R u119 Z2863 119)⟩,⟨⟨Z387,(R Z5617 u32 32),Z387,Z387⟩,⟨Z1235,Z7183,Z1235,Z1235⟩,(R u71 Z2021 71),Z3324⟩,⟨⟨Z609,Z6114,Z609,Z609⟩,⟨(R u76 Z1436 76),Z7559,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u48 Z2243 48),Z3568⟩,⟨⟨(R u65 Z853 65),Z6502,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u65 Z1692 65),(R u121 Z2544 121),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4307 u60 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z915,Z6614,Z915,Z915⟩,Z1746,Z2608⟩,⟨⟨Z288,(R Z5338 u60 60),Z288,Z288⟩,⟨Z1103,Z6899,Z1103,Z1103⟩,Z1914,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5786 u56 56) u60 60) u120 120),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1316,Z7266,Z1316,Z1316⟩,(R u121 Z2128 121),Z3390⟩,⟨⟨Z663,Z6238,Z663,Z663⟩,⟨(R u126 Z1533 126),Z7668,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2332,Z3642⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5019 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,Z6734,Z969,Z969⟩,Z1791,(R u119 Z2658 119)⟩,⟨⟨(R u71 Z320 71),(R Z5435 u32 32),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z6999,Z1129,Z1129⟩,Z1955,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R Z517 u12 12),Z5962,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1364,Z7383,Z1364,Z1364⟩,Z2187,Z3451⟩,⟨⟨Z705,Z6362,Z705,Z705⟩,(R Z1579 u63 63),Z2401,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5113 u60 60) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,Z6802,Z986,Z986⟩,(R u100 Z1853 100),(R u119 Z2757 119)⟩,⟨⟨(R u7 Z340 7),Z5553,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z7097,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,(R u7 Z1984 7),(R u126 Z3209 126)⟩,⟨⟨(R u76 Z582 76),Z6030,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1389,Z7494,Z1389,Z1389⟩,Z2228,Z3519⟩,⟨⟨(R u71 Z751 71),Z6434,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1633,(R u48 Z2472 48),Z3775⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5195 u32 32),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1058,Z6881,Z1058,Z1058⟩,(R u100 Z1869 100),(R u127 (R u119 Z2868 119) 127)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5629 u32 32) u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),(R Z7197 u80 80),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R Z2053 u36 36) u56 56),Z3351⟩,⟨⟨Z628,Z6130,Z628,Z628⟩,⟨Z1461,Z7578,Z1461,Z1461⟩,(R u76 Z2272 76),Z3574⟩,⟨⟨Z864,Z6518,Z864,Z864⟩,(R u65 Z1700 65),(R u121 Z2551 121),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4555,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,Z6642,Z935,Z935⟩,(R u100 Z1752 100),Z2623⟩,⟨⟨(R Z295 u69 69),(R (R Z5350 u32 32) u60 60),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1108,Z6909,Z1108,Z1108⟩,(R Z1923 u69 69),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u76 Z478 76),(R Z5812 u60 60),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1328,Z7283,Z1328,Z1328⟩,Z2151,Z3417⟩,⟨⟨Z683,(R Z6302 u80 80),Z683,Z683⟩,⟨(R u126 Z1541 126),Z7695,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2342 u125 125),Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5052 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z974,Z6751,Z974,Z974⟩,(R u100 Z1796 100),(R (R Z2690 u36 36) u60 60)⟩,⟨⟨(R u71 Z328 71),(R Z5471 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),Z7022,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z1960,Z3106⟩,⟨⟨(R u76 Z523 76),Z5978,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1372,(R Z7403 u80 80),Z1372,Z1372⟩,Z2196,Z3469⟩,⟨⟨(R u7 Z714 7),Z6378,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u127 Z1583 127),(R u127 Z2441 127),Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5125 u32 32) u60 60) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z990,Z6808,Z990,Z990⟩,(R u100 Z1857 100),(R u126 Z2803 126)⟩,⟨⟨(R u7 Z344 7),(R Z5579 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1207 u32 32) u56 56),Z7158,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,(R u7 Z1995 7),(R u127 Z3256 127)⟩,⟨⟨(R u76 Z592 76),Z6058,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1393,Z7499,Z1393,Z1393⟩,Z2235,Z3531⟩,⟨⟨(R u1 Z817 1),Z6458,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1656 u80 80) u128 128),(R u57 Z2509 57),Z3782⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z5233 u60 60),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1072 u69 69),Z6887,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1874,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5645 u32 32) u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z7207,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2083,Z3357⟩,⟨⟨Z637,Z6154,Z637,Z637⟩,⟨Z1475,Z7588,Z1475,Z1475⟩,(R u100 Z2282 100),Z3594⟩,⟨⟨Z882,Z6542,Z882,Z882⟩,Z1706,(R (R Z2581 u54 54) u58 58),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4935 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,Z6674,Z942,Z942⟩,Z1756,(R u119 Z2644 119)⟩,⟨⟨(R u7 Z305 7),(R Z5388 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1118,Z6927,Z1118,Z1118⟩,Z1931,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z482 76),(R Z5833 u60 60),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1339,Z7309,Z1339,Z1339⟩,(R (R Z2162 u46 46) u58 58),Z3427⟩,⟨⟨Z687,(R Z6322 u80 80),Z687,Z687⟩,⟨(R u126 Z1546 126),Z7782,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2347 u125 125),Z3670⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5067 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z978,(R Z6779 u80 80),Z978,Z978⟩,(R u100 Z1845 100),(R u100 Z2706 100)⟩,⟨⟨(R u71 Z332 71),(R Z5497 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z7048,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z1968,(R Z3120 u128 128)⟩,⟨⟨Z531,Z5994,Z531,Z531⟩,⟨Z1377,(R Z7409 u80 80),Z1377,Z1377⟩,Z2212,Z3498⟩,⟨⟨(R u7 Z722 7),Z6394,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u127 Z1588 127),(R Z2449 u112 112),Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5159 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z6815,Z1032,Z1032⟩,(R u100 Z1861 100),(R u126 Z2816 126)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5605 u32 32) u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z7173 u80 80),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u119 (R u71 Z2013 71) 119),Z3318⟩,⟨⟨(R u76 Z596 76),Z6078,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1426 76),Z7518,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2239,Z3550⟩,⟨⟨(R u65 Z845 65),Z6482,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u1 Z1663 1),(R u121 Z2535 121),Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5275 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z6891,Z1076,Z1076⟩,Z1897,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z431 65),(R Z5715 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z7227,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2112 121),Z3375⟩,⟨⟨(R Z647 u69 69),Z6182,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1487,Z7592,Z1487,Z1487⟩,Z2295,Z3610⟩,⟨⟨Z907,Z6558,Z907,Z907⟩,Z1732,(R (R Z2586 u54 54) u58 58),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4131 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z912 u84 84),Z6586,(R Z912 u84 84),(R Z912 u84 84)⟩,(R u100 Z1740 100),Z2602⟩,⟨⟨Z269,(R (R (R Z5310 u56 56) u60 60) u120 120),Z269,Z269⟩,⟨(R (R Z1098 u30 30) u54 54),Z6896,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z1903,(R u121 Z2957 121)⟩,⟨⟨(R Z461 u12 12),(R Z5766 u60 60),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z7258,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u121 Z2123 121),Z3385⟩,⟨⟨Z653,Z6214,Z653,Z653⟩,⟨(R Z1498 u125 125),Z7627,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2323,Z3633⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4977 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),Z6702,(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z1788 u36 36),(R u119 Z2652 119)⟩,⟨⟨(R u7 Z316 7),(R Z5418 u32 32),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1126,Z6957,Z1126,Z1126⟩,Z1952,(R u121 Z3048 121)⟩,⟨⟨Z509,(R (R (R Z5869 u56 56) u60 60) u120 120),Z509,Z509⟩,⟨Z1349,Z7330,Z1349,Z1349⟩,Z2183,Z3445⟩,⟨⟨(R Z701 u80 80),Z6350,(R Z701 u80 80),(R Z701 u80 80)⟩,(R (R Z1576 u32 32) u63 63),(R u126 Z2393 126),Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5086 u60 60) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z983,Z6796,Z983,Z983⟩,(R u100 Z1850 100),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5518 u32 32) u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z7082,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,Z1976,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z576 76),Z6014,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1385,(R Z7470 u80 80),Z1385,Z1385⟩,Z2223,Z3506⟩,⟨⟨(R u71 Z746 71),Z6422,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u127 Z1597 127),(R u48 Z2463 48),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5185 u60 60) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,Z6837,Z1051,Z1051⟩,(R u100 Z1866 100),(R u119 Z2864 119)⟩,⟨⟨(R u1 Z389 1),(R Z5620 u32 32),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z7190 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u119 (R u71 Z2022 71) 119),Z3326⟩,⟨⟨Z620,Z6118,Z620,Z620⟩,⟨(R u76 Z1439 76),Z7564,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R (R Z2266 u12 12) u36 36) u60 60),Z3569⟩,⟨⟨(R u65 Z854 65),Z6506,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u65 Z1694 65),(R u121 Z2547 121),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4458 u32 32) u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z916 u84 84),Z6622,(R Z916 u84 84),(R Z916 u84 84)⟩,(R u100 Z1749 100),Z2610⟩,⟨⟨Z291,(R Z5344 u32 32),Z291,Z291⟩,⟨Z1105,Z6903,Z1105,Z1105⟩,(R Z1919 u69 69),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u76 Z470 76),(R Z5794 u60 60),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1317,Z7267,Z1317,Z1317⟩,Z2131,Z3412⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6286,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),Z7673,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2334,Z3644⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5027 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z971,Z6735,Z971,Z971⟩,(R u100 Z1792 100),Z2663⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5440 u32 32) u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z7003,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z1956,(R u121 Z3058 121)⟩,⟨⟨(R Z518 u12 12),Z5966,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1365,Z7384,Z1365,Z1365⟩,Z2188,Z3454⟩,⟨⟨(R u7 Z707 7),Z6366,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1580,(R u48 Z2402 48),Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5118 u32 32) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z987,Z6803,Z987,Z987⟩,(R u100 Z1854 100),(R u119 Z2758 119)⟩,⟨⟨(R u7 Z341 7),(R Z5557 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z7146,Z1182,Z1182⟩,(R u7 Z1986 7),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z586 76),Z6046,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1390,Z7496,Z1390,Z1390⟩,Z2230,Z3521⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z6438,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z1637,(R u64 (R u48 Z2473 48) 64),Z3776⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5205 u56 56) u120 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1064,Z6884,Z1064,Z1064⟩,(R u100 Z1870 100),(R u127 (R u119 Z2869 119) 127)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5640 u32 32) u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z7202,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u100 Z2057 100),Z3352⟩,⟨⟨Z629,Z6138,Z629,Z629⟩,⟨(R (R Z1469 u30 30) u61 61),Z7581,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u100 Z2276 100),Z3589⟩,⟨⟨Z875,Z6526,Z875,Z875⟩,(R u65 Z1701 65),Z2556,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4722 u56 56) u60 60) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z938,Z6646,Z938,Z938⟩,(R u100 Z1753 100),(R Z2635 u55 55)⟩,⟨⟨(R Z296 u69 69),(R Z5371 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1113,Z6911,Z1113,Z1113⟩,Z1924,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5814 u56 56) u60 60) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1331,(R Z7293 u80 80),Z1331,Z1331⟩,(R (R Z2157 u46 46) u58 58),Z3422⟩,⟨⟨Z684,(R Z6306 u80 80),Z684,Z684⟩,⟨(R u126 Z1542 126),Z7713,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2344 u125 125),Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5054 u56 56) u60 60) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z975,Z6753,Z975,Z975⟩,(R u100 Z1797 100),(R (R (R Z2691 u36 36) u56 56) u60 60)⟩,⟨⟨(R u71 Z329 71),Z5475,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),Z7027,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z1963,Z3117⟩,⟨⟨(R u76 Z525 76),Z5982,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1373,(R Z7405 u80 80),Z1373,Z1373⟩,Z2198,Z3470⟩,⟨⟨(R u7 Z716 7),Z6382,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1584,(R u127 Z2443 127),Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5146 u60 60) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z992,Z6811,Z992,Z992⟩,(R u100 Z1858 100),(R u126 Z2806 126)⟩,⟨⟨(R u71 Z361 71),(R Z5582 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1210,Z7159,Z1210,Z1210⟩,(R u71 Z2007 71),(R u127 (R u119 Z3257 119) 127)⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z6062,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1394,Z7512,Z1394,Z1394⟩,Z2236,Z3534⟩,⟨⟨(R u1 Z823 1),Z6462,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1657 u80 80) u128 128),(R u57 Z2512 57),Z3783⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z5241 u32 32),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1073 u69 69),Z6888,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z1879,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5647 u32 32) u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),Z7210,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u57 Z2086 57),Z3359⟩,⟨⟨Z641,Z6162,Z641,Z641⟩,⟨Z1481,Z7589,Z1481,Z1481⟩,(R u100 (R u76 Z2283 76) 100),Z3595⟩,⟨⟨Z895,Z6546,Z895,Z895⟩,Z1712,(R (R Z2582 u54 54) u58 58),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4950 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,Z6678,Z943,Z943⟩,Z1758,(R u119 Z2645 119)⟩,⟨⟨(R u7 Z306 7),(R Z5395 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1119,(R Z6932 u80 80),Z1119,Z1119⟩,Z1937,(R u57 Z3034 57)⟩,⟨⟨Z484,(R (R (R Z5835 u56 56) u60 60) u120 120),Z484,Z484⟩,⟨Z1340,Z7312,Z1340,Z1340⟩,Z2164,Z3428⟩,⟨⟨Z695,(R Z6330 u80 80),Z695,Z695⟩,⟨Z1547,Z7783,Z1547,Z1547⟩,(R u126 Z2380 126),Z3671⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,(R Z6780 u80 80),Z979,Z979⟩,(R u100 Z1846 100),(R (R Z2714 u84 84) u120 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5501 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1163 71),(R Z7053 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z1971,Z3121⟩,⟨⟨Z535,Z5998,Z535,Z535⟩,⟨Z1378,(R Z7413 u80 80),Z1378,Z1378⟩,Z2216,Z3500⟩,⟨⟨(R u7 Z723 7),Z6402,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u127 Z1589 127),(R u48 Z2459 48),Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5163 u60 60) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z6816,Z1044,Z1044⟩,(R u100 Z1862 100),(R u126 Z2818 126)⟩,⟨⟨(R u71 Z367 71),(R (R Z5606 u32 32) u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7179,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u71 Z2016 71),Z3319⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z6086,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1427,Z7520,Z1427,Z1427⟩,Z2240,Z3563⟩,⟨⟨(R u65 Z847 65),Z6486,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u1 Z1666 1),(R u121 Z2538 121),Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5283 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z6892,Z1077,Z1077⟩,Z1898,(R u121 Z2952 121)⟩,⟨⟨Z436,(R (R (R Z5750 u56 56) u60 60) u120 120),Z436,Z436⟩,⟨(R u121 Z1280 121),Z7231,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2115 121),Z3376⟩,⟨⟨(R Z649 u69 69),Z6186,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1490,Z7593,Z1490,Z1490⟩,Z2310,Z3611⟩,⟨⟨Z908,Z6562,Z908,Z908⟩,(R Z1734 u36 36),Z2589,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4170 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),Z6594,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u100 Z1741 100),Z2605⟩,⟨⟨Z270,(R Z5325 u60 60),Z270,Z270⟩,⟨(R (R Z1101 u30 30) u54 54),Z6897,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z1905,(R u121 Z2961 121)⟩,⟨⟨(R Z462 u12 12),(R Z5777 u60 60),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7259,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u121 Z2125 121),Z3386⟩,⟨⟨Z654,Z6218,Z654,Z654⟩,⟨(R Z1499 u125 125),Z7630,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2325,Z3635⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4988 u32 32) u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),Z6713,(R Z967 u84 84),(R Z967 u84 84)⟩,(R Z1789 u36 36),(R u119 Z2656 119)⟩,⟨⟨(R u7 Z317 7),(R (R Z5428 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1127,Z6959,Z1127,Z1127⟩,Z1953,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z514 u12 12),Z5954,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,Z7339,Z1358,Z1358⟩,Z2185,Z3446⟩,⟨⟨(R Z702 u80 80),Z6354,(R Z702 u80 80),(R Z702 u80 80)⟩,(R (R Z1577 u32 32) u63 63),(R u126 Z2394 126),Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5100 u60 60) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z984,Z6799,Z984,Z984⟩,(R u100 Z1851 100),(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u7 Z338 7),(R (R Z5519 u32 32) u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),Z7084,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z1977,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z580 76),Z6018,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1387,Z7490,Z1387,Z1387⟩,Z2224,Z3512⟩,⟨⟨(R u71 Z748 71),Z6426,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u127 Z1598 127),(R u64 (R u48 Z2464 48) 64),Z3757⟩⟩,⟨⟨⟨Z141,(R (R Z5188 u60 60) u84 84),Z141,Z141⟩,⟨Z1054,Z6846,Z1054,Z1054⟩,(R u100 Z1867 100),(R u127 (R u119 Z2865 119) 127)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5622 u32 32) u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z7191 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u119 (R u71 Z2023 71) 119),Z3327⟩,⟨⟨Z621,Z6122,Z621,Z621⟩,⟨(R Z1442 u84 84),Z7568,(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R u100 Z2270 100),Z3570⟩,⟨⟨(R u65 Z856 65),Z6510,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u65 Z1695 65),(R u121 Z2548 121),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4459 u32 32) u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z924,Z6634,Z924,Z924⟩,(R u100 Z1750 100),Z2611⟩,⟨⟨Z293,(R Z5346 u32 32),Z293,Z293⟩,⟨Z1106,Z6905,Z1106,Z1106⟩,(R Z1920 u69 69),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z476,(R Z5805 u60 60),Z476,Z476⟩,⟨Z1322,Z7273,Z1322,Z1322⟩,Z2136,Z3413⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6294 u80 80),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),Z7674,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2336,Z3645⟩⟩,⟨⟨⟨Z35,(R Z5045 u60 60),Z35,Z35⟩,⟨Z972,Z6737,Z972,Z972⟩,(R u100 Z1793 100),Z2666⟩,⟨⟨(R u71 Z322 71),(R (R Z5441 u32 32) u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z7004,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z1957,(R u121 Z3059 121)⟩,⟨⟨Z519,(R Z5970 u80 80),Z519,Z519⟩,⟨Z1369,Z7388,Z1369,Z1369⟩,Z2189,Z3456⟩,⟨⟨(R u7 Z710 7),Z6370,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1581,(R Z2427 u63 63),Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5121 u32 32) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z988,Z6804,Z988,Z988⟩,(R u100 Z1855 100),(R u119 Z2761 119)⟩,⟨⟨(R u7 Z342 7),Z5560,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u32 32),Z7147,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u7 Z1990 7),(R u127 (R u119 Z3254 119) 127)⟩,⟨⟨(R u76 Z587 76),Z6050,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1391,Z7497,Z1391,Z1391⟩,Z2232,Z3524⟩,⟨⟨Z811,Z6442,Z811,Z811⟩,(R Z1654 u128 128),(R u64 (R u48 Z2474 48) 64),Z3778⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5206 u60 60),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1067,Z6885,Z1067,Z1067⟩,Z1871,(R (R u119 Z2874 119) u120 120)⟩,⟨⟨(R u65 Z421 65),(R (R Z5641 u32 32) u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),Z7203,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u100 Z2069 100),Z3353⟩,⟨⟨Z631,Z6142,Z631,Z631⟩,⟨(R (R Z1470 u30 30) u61 61),Z7584,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u100 (R u76 Z2277 76) 100),Z3591⟩,⟨⟨Z877,Z6534,Z877,Z877⟩,(R u65 Z1703 65),Z2560,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4723 u56 56) u60 60) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,Z6658,Z940,Z940⟩,(R u100 Z1754 100),(R Z2639 u55 55)⟩,⟨⟨(R Z297 u69 69),Z5373,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1114,Z6912,Z1114,Z1114⟩,Z1925,Z3018⟩,⟨⟨(R u76 Z480 76),(R Z5826 u60 60),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1336,(R Z7298 u80 80),Z1336,Z1336⟩,(R (R Z2159 u46 46) u58 58),Z3424⟩,⟨⟨Z685,(R Z6310 u80 80),Z685,Z685⟩,⟨(R u126 Z1544 126),Z7723,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2345 u125 125),Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5060 u32 32) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,Z6757,Z976,Z976⟩,(R u100 Z1799 100),(R u100 Z2695 100)⟩,⟨⟨(R u71 Z330 71),(R (R Z5478 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z7046,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z1965,(R Z3118 u128 128)⟩,⟨⟨(R u76 Z526 76),Z5986,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1375,(R Z7406 u80 80),Z1375,Z1375⟩,Z2204,Z3471⟩,⟨⟨(R u7 Z719 7),Z6386,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1585,(R u127 Z2444 127),Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5148 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z996,Z6813,Z996,Z996⟩,(R u100 Z1859 100),(R u126 Z2807 126)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5584 u56 56) u60 60) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,Z7163,Z1222,Z1222⟩,(R u71 Z2010 71),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z6066,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1396,Z7515,Z1396,Z1396⟩,Z2237,Z3545⟩,⟨⟨(R u65 Z840 65),Z6466,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1658 u80 80) u128 128),(R u57 Z2518 57),Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5244 u32 32) u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1074 u69 69),Z6889,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z1893,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z428 65),(R (R Z5648 u32 32) u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z7216,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2089 57),Z3372⟩,⟨⟨Z644,(R Z6174 u80 80),Z644,Z644⟩,⟨Z1484,Z7590,Z1484,Z1484⟩,(R u76 Z2284 76),Z3606⟩,⟨⟨Z897,Z6550,Z897,Z897⟩,Z1720,(R Z2584 u58 58),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4957,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,Z6682,Z958,Z958⟩,Z1763,(R u119 Z2646 119)⟩,⟨⟨(R u7 Z309 7),(R Z5406 u60 60),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1123,(R Z6942 u80 80),Z1123,Z1123⟩,(R (R Z1948 u46 46) u54 54),(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z486,(R (R (R Z5860 u56 56) u60 60) u120 120),Z486,Z486⟩,⟨Z1341,Z7320,Z1341,Z1341⟩,Z2167,Z3430⟩,⟨⟨Z696,(R Z6334 u80 80),Z696,Z696⟩,⟨Z1553,Z7787,Z1553,Z1553⟩,(R u126 Z2382 126),Z3675⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5071 u60 60) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R Z6791 u80 80),Z980,Z980⟩,(R u100 Z1847 100),Z2719⟩,⟨⟨Z334,(R Z5504 u60 60),Z334,Z334⟩,⟨(R u119 (R u71 Z1165 71) 119),Z7054,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,Z1972,(R Z3123 u128 128)⟩,⟨⟨Z545,Z6002,Z545,Z545⟩,⟨Z1379,(R Z7418 u80 80),Z1379,Z1379⟩,Z2217,Z3501⟩,⟨⟨(R u7 Z725 7),Z6406,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u127 Z1592 127),(R u64 (R u48 Z2460 48) 64),Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5170 u60 60) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z6829,Z1046,Z1046⟩,(R u100 Z1863 100),(R Z2821 u120 120)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5614 u32 32) u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7181,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u71 Z2018 71),Z3322⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z6094,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u76 Z1430 76),Z7529,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2241,Z3564⟩,⟨⟨(R u65 Z849 65),Z6494,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u1 Z1672 1),(R u121 Z2541 121),Z3801⟩⟩,⟨⟨⟨Z247,(R Z5290 u60 60),Z247,Z247⟩,⟨Z1079,Z6893,Z1079,Z1079⟩,Z1899,(R u121 Z2953 121)⟩,⟨⟨Z440,Z5755,Z440,Z440⟩,⟨Z1282,Z7232,Z1282,Z1282⟩,(R u121 Z2117 121),Z3378⟩,⟨⟨(R Z650 u69 69),Z6190,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1495 u125 125),Z7594,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R Z2316 u46 46) u61 61),Z3613⟩,⟨⟨Z909,Z6570,Z909,Z909⟩,(R Z1735 u36 36),Z2592,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26883 ok26883)
