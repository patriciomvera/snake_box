import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s17877 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981894675969933376) (lf 57349) (lf 57349)) (node (lf 3825524745) (lf 792721502327144480) (lf 3825524745) (lf 3825524745)) (lf 6107619411) (lf 3211553)) (node (node (lf 112710479093893) (lf 8855464086054305038408) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477613) (lf 855785091249979448) (lf 4362477613) (lf 4362477613)) (lf 123710025195679) (lf 3424613)) (node (node (lf 12147925125) (lf 9150666050922397696102) (lf 12147925125) (lf 12147925125)) (lf 16711622839) (lf 8121032777) (lf 9150593952646429409308)) (node (node (lf 4228112407) (lf 828739304229896204) (lf 4228112407) (lf 4228112407)) (lf 15503843529) (lf 16712130775) (lf 8855473082258443518004))) (node (node (node (lf 1335435) (lf 1026937269984591936) (lf 1335435) (lf 1335435)) (node (lf 10920940896786848186376) (lf 6789194542823244169252) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 1531272257522515988) (lf 3473717)) (node (node (lf 1302667) (lf 8855401042256591503444) (lf 1302667) (lf 1302667)) (node (lf 12550840499) (lf 8781650082664010203198) (lf 12550840499) (lf 12550840499)) (lf 1843422) (lf 3408249)) (node (node (lf 10134659209) (lf 6494001586253917896712) (lf 10134659209) (lf 10134659209)) (lf 69823350956091) (lf 1679533) (lf 963864884029161516)) (node (node (lf 87046201075363972919820304) (lf 7010456384819777716246) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 57730333810761) (lf 1040505) (lf 900819985864589366))) (node (node (node (lf 11074084997) (lf 119855223881792) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 7453313359374526644262) (lf 26941055082509) (lf 26941055082509)) (lf 53332287348821) (lf 3195211)) (node (node (lf 5436088337) (lf 1035945570495938646) (lf 5436088337) (lf 5436088337)) (lf 101167217918100) (lf 1603338648727093284) (lf 102263910039610)) (node (node (lf 50031738724379) (lf 8781478916191355863048) (lf 50031738724379) (lf 50031738724379)) (lf 1597507) (lf 1974385) (lf 819754092523339828)) (node (node (lf 15235113123) (lf 7010591492808599076886) (lf 15235113123) (lf 15235113123)) (lf 1679437) (lf 3227913) (lf 963870384271835190))) (node (node (node (lf 106507) (lf 1080992560946430016) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 828759094365454384) (lf 4228243495) (lf 4228243495)) (lf 122610245001371) (lf 3227993)) (node (node (lf 14161191059) (lf 9150639026026098540640) (lf 14161191059) (lf 14161191059)) (lf 9076626847213796245654) (lf 57731273498697) (lf 819740902544556060)) (node (node (lf 1279039888305635340) (lf 6493992581253686394892) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 97926681115941660810297348) (lf 1859795) (lf 1026919677798383668)) (node (node (lf 1026919682631049348) (lf 720660608680460314) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 7449731147) (lf 3195157) (lf 1035930175722225722)))) (node (node (node (node (lf 548869) (lf 1080973869248479296) (lf 548869) (lf 548869)) (node (lf 3288637449) (lf 8781478929385495396384) (lf 3288637449) (lf 3288637449)) (lf 14698586323) (lf 3408169)) (node (node (lf 7527046286980976582794) (lf 9150620998433449492552) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91882494649641645491191824) (lf 882806689014251576) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 122610245099679) (lf 3359079)) (node (node (lf 117110136283269) (lf 1080992561886003306) (lf 117110136283269) (lf 117110136283269)) (lf 1414164371814629418) (lf 131407411962027) (lf 1116978477951549468)) (node (node (lf 10805829783) (lf 76972793921548) (lf 10805829783) (lf 10805829783)) (lf 117661570236610) (lf 16577650871) (lf 9150666023434607001652))) (node (node (node (lf 1597603) (lf 116556688949312) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 828752498369429540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14295908500) (lf 3408183)) (node (node (lf 1695903) (lf 8855446078252865290324) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 107759119564868) (lf 12282388643) (lf 12282388643)) (lf 6913040483) (lf 3219847)) (node (node (lf 12416376969) (lf 8781397851398063046664) (lf 12416376969) (lf 12416376969)) (lf 69823216672815) (lf 69826572574823) (lf 94566456229932)) (node (node (lf 15100813469) (lf 7010483406417541988374) (lf 15100813469) (lf 15100813469)) (lf 13490495625) (lf 991345) (lf 981884780365217846))) (node (node (node (lf 13221601413) (lf 1080987063388209216) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 828753597881057318) (lf 97318390292621) (lf 97318390292621)) (lf 66526963769429) (lf 3211601)) (node (node (lf 11879456909) (lf 1117010363788755030) (lf 11879456909) (lf 11879456909)) (lf 34638441930775) (lf 61029942616103) (lf 119856096297024)) (node (node (lf 120409073885339) (lf 882780300735184904) (lf 120409073885339) (lf 120409073885339)) (lf 14161584323) (lf 7584161873) (lf 8486322028001467220020)) (node (node (lf 6778429477) (lf 855766399552307222) (lf 6778429477) (lf 6778429477)) (lf 44535388872717) (lf 3195149) (lf 1008906380545622070))) (node (node (node (lf 1155211) (lf 131949851967552) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 855780692129726512) (lf 12819243183) (lf 12819243183)) (lf 122060489179290) (lf 3440987)) (node (node (lf 12013756563) (lf 1117015861346893920) (lf 12013756563) (lf 12013756563)) (lf 35737953558581) (lf 7584161895) (lf 1008892084880932892)) (node (node (lf 86322065875085) (lf 738667311682322444) (lf 86322065875085) (lf 86322065875085)) (lf 125908377215173) (lf 2023543) (lf 1116991671687970868)) (node (node (lf 100067236438178) (lf 8781442897289941483546) (lf 100067236438178) (lf 100067236438178)) (lf 1827023) (lf 3211543) (lf 900822188511789114)))) (node (node (node (node (lf 286739) (lf 1008918473160097856) (lf 286739) (lf 286739)) (node (lf 7046733833) (lf 87967910199328) (lf 7046733833) (lf 7046733833)) (lf 14430134467) (lf 3244331)) (node (node (lf 253969) (lf 1080973870188331080) (lf 253969) (lf 253969)) (node (lf 1080961229026328720) (lf 101162049798200) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1008928926708908190) (lf 3285391)) (node (node (lf 10256777031044682629126) (lf 7010456377123196321800) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 105015911211163) (lf 1925349) (lf 6863008545114027376684)) (node (node (lf 12819095707) (lf 7010456383720266088468) (lf 12819095707) (lf 12819095707)) (lf 126458200178882) (lf 13872496543862660726840) (lf 7822257256844736544822))) (node (node (node (lf 2483101701) (lf 1080981565829988416) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022243) (lf 6494019617145101828134) (lf 129205167022243) (lf 129205167022243)) (lf 1761367) (lf 3350935)) (node (node (lf 1140957193) (lf 1035944470984310868) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 122052770775120) (lf 1482805) (lf 1482805)) (lf 15504007363) (lf 9328656391)) (node (node (lf 12416458889) (lf 7010555456314998652936) (lf 12416458889) (lf 12416458889)) (lf 105015844192414) (lf 132507192058063) (lf 1008900882987483180)) (node (node (lf 11208532131) (lf 765694405394120726) (lf 11208532131) (lf 11208532131)) (lf 99739700883462732043010058) (lf 925761) (lf 1053942375476887606))) (node (node (node (lf 73735) (lf 1053967664244621376) (lf 73735) (lf 73735)) (node (lf 792728653582860428) (lf 6789194546121779052586) (lf 792728653582860428) (lf 792728653582860428)) (lf 12691900407449987498056) (lf 3342673)) (node (node (lf 792721505079361672) (lf 1080983765792981082) (lf 792721505079361672) (lf 792721505079361672)) (lf 101717107957927) (lf 16040911075) (lf 9329164352)) (node (node (lf 8043618171440365453450) (lf 7010429357724455305228) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1859779) (lf 974899) (lf 837768491032854580)) (node (node (lf 99517413499013) (lf 999881586957221910) (lf 99517413499013) (lf 99517413499013)) (lf 13758980237) (lf 3326221) (lf 9150666024534118629430))) (node (node (node (lf 1155085) (lf 8043744296414825070664) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 909823887658270768) (lf 16040452267) (lf 16040452267)) (lf 69825498701915) (lf 3211615)) (node (node (lf 10182836931262867980292) (lf 1035953267077333092) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 66524816023607) (lf 66528037642341) (lf 1116978477548437532)) (node (node (lf 87971467526284) (lf 6789167508031340363788) (lf 87971467526284) (lf 87971467526284)) (lf 8412670172896167502018) (lf 8121147447) (lf 9150503893848021368884)) (node (node (lf 1035927981531652258) (lf 8781478926086960513050) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 101553310987325458780586000) (lf 3162395) (lf 1026922978078392378)))) (node (node (node (node (lf 1204357) (lf 1080976068271767616) (lf 1204357) (lf 1204357)) (node (lf 7046897673) (lf 6494001601647080685604) (lf 7046897673) (lf 7046897673)) (lf 1744981) (lf 3309873)) (node (node (lf 1187979) (lf 1008918475173527628) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 999903577189777470) (lf 3691421747) (lf 3691421747)) (lf 53332690018385) (lf 3391859)) (node (node (lf 14429708439) (lf 6789140484234552836104) (lf 14429708439) (lf 14429708439)) (lf 104466155389082) (lf 1974477) (lf 837764097147093036)) (node (node (lf 14966841503) (lf 828743701202665492) (lf 14966841503) (lf 14966841503)) (lf 44535120437257) (lf 2039992) (lf 8486340043499488362550))) (node (node (node (lf 4630618117) (lf 1026940568519524416) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 792724800862027814) (lf 1417261) (lf 1417261)) (lf 16577716439) (lf 3227973)) (node (node (lf 2214731785) (lf 9150566962934502342742) (lf 2214731785) (lf 2214731785)) (node (lf 1387139475112755220) (lf 130849266532440) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1603338648727339076) (lf 98965375156276)) (node (node (lf 101165137297544) (lf 7231952413996934955016) (lf 101165137297544) (lf 101165137297544)) (lf 35738356228145) (lf 1080995317913796814) (lf 1035922480751755308)) (node (node (lf 11476983971) (lf 792716003695263766) (lf 11476983971) (lf 11476983971)) (lf 8043708269824413548682) (lf 3350935) (lf 900819989488533558))) (node (node (node (lf 13490004101) (lf 1053968763756265536) (lf 13490004101) (lf 13490004101)) (node (lf 7449485359) (lf 1071950177185366058) (lf 7449485359) (lf 7449485359)) (lf 1558297154224275530) (lf 3490133)) (node (node (lf 1812127763) (lf 8634112177562782056544) (lf 1812127763) (lf 1812127763)) (lf 105015642841239) (lf 16577781927) (lf 131950724497520)) (node (node (lf 18143888236557) (lf 693631314334793740) (lf 18143888236557) (lf 18143888236557)) (lf 55531042054213) (lf 1666396739890462770) (lf 954862082686713908)) (node (node (lf 1026919682631049378) (lf 1071939182068957206) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 5436465227) (lf 3260687) (lf 954865381221597242))) (node (node (node (lf 81000834017446539126980612) (lf 981894678385999944) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 999895881279586352) (lf 1450033) (lf 1450033)) (lf 105784551419033653416149022) (lf 3342687)) (node (node (lf 14295408787) (lf 1080989263351119972) (lf 14295408787) (lf 14295408787)) (lf 8120639541) (lf 8121032805) (lf 8265096193911231774748)) (node (node (lf 6375612447) (lf 7231952416195958210572) (lf 6375612447) (lf 6375612447)) (lf 8412670172895966150788) (lf 7986798679) (lf 9150593965840568942644)) (node (node (lf 7046750245) (lf 6789149504627947126816) (lf 7046750245) (lf 7046750245)) (lf 101553901350691461164236816) (lf 3375389) (lf 1116994970625966138))))) (node (node (node (node (node (lf 90117) (lf 1026930672914726976) (lf 90117) (lf 90117)) (node (lf 7046897703) (lf 8781442900588476366880) (lf 7046897703) (lf 7046897703)) (lf 6107586627) (lf 3244321)) (node (node (lf 6346382602072256233604) (lf 9150611991234194735176) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583703085) (lf 8781505964177399201848) (lf 7583703085) (lf 7583703085)) (lf 123710025162959) (lf 3457381)) (node (node (lf 14295408773) (lf 1080990362862747750) (lf 14295408773) (lf 14295408773)) (lf 16711622837) (lf 1925227) (lf 1008892086894460956)) (node (node (lf 6375596055) (lf 8781478918390379118604) (lf 6375596055) (lf 6375596055)) (lf 15503909065) (lf 16712130743) (lf 1035926878798266420))) (node (node (node (lf 1597579) (lf 1035944469373550656) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 7010555471708161441828) (lf 1400875) (lf 1400875)) (lf 1531270608053633044) (lf 3506485)) (node (node (lf 1433739) (lf 9150548947436481200212) (lf 1433739) (lf 1433739)) (node (lf 12148170915) (lf 1071961172301643838) (lf 12148170915) (lf 12148170915)) (lf 15101313184) (lf 3449251)) (node (node (lf 12416376981) (lf 6789149491433807593480) (lf 12416376981) (lf 12416376981)) (lf 35738356211759) (lf 1080992568731861164) (lf 1026915279751872556)) (node (node (lf 10625756967207516225552) (lf 693636811356061718) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 48933703852041) (lf 1040497) (lf 918834384642506806))) (node (node (node (lf 13221568645) (lf 1026943867054456896) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458404) (lf 828753596270444582) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 66526426882133) (lf 3244363)) (node (node (lf 5436219409) (lf 1053959969005453398) (lf 5436219409) (lf 5436219409)) (lf 828761849185206420) (lf 15369543845) (lf 102263910547514)) (node (node (lf 85231410240267290920763402) (lf 855758702970912776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 5033730115) (lf 62129856913489) (lf 7527091336166825705524)) (node (node (lf 1351717) (lf 8781478923887937257494) (lf 1351717) (lf 1351717)) (lf 44535388921925) (lf 3260681) (lf 9150566945342316298294))) (node (node (node (lf 221195) (lf 1117021358502264896) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 8191183127821809025072) (lf 7449600047) (lf 7449600047)) (lf 120410684874907) (lf 3277145)) (node (node (lf 10403111059) (lf 1053965466563592288) (lf 10403111059) (lf 10403111059)) (lf 9076653869361651826838) (lf 7047274597) (lf 900805692213428252)) (node (node (lf 1279039888305586188) (lf 6789140486433576091660) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 117111478853827) (lf 1859763) (lf 1035926877187342388)) (node (node (lf 6912663591) (lf 6789149501329412243482) (lf 6912663591) (lf 6912663591)) (lf 1695947) (lf 3227925) (lf 1080966172667019322)))) (node (node (node (node (lf 155655) (lf 1117002666804314176) (lf 155655) (lf 155655)) (node (lf 7046832165) (lf 855771895499833376) (lf 7046832165) (lf 7046832165)) (lf 14295916739) (lf 3457321)) (node (node (lf 7527046286980775231620) (lf 1035937873914544200) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318457409680) (lf 909828285167910968) (lf 97318457409680) (lf 97318457409680)) (lf 1008928926708973774) (lf 3408231)) (node (node (lf 7822230220957683957892) (lf 1117021358905032810) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1414164371814629402) (lf 131407411765419) (lf 810742495222071340)) (node (node (lf 12819112095) (lf 76972793987084) (lf 12819112095) (lf 12819112095)) (lf 126457663258818) (lf 2039929) (lf 1080962875072053300))) (node (node (node (lf 873787397950750852) (lf 1008923970718318656) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 102816082665643) (lf 855774096133701668) (lf 102816082665643) (lf 102816082665643)) (lf 117112082825364) (lf 3424567)) (node (node (lf 1695919) (lf 1008922873220038740) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 1071964470836527172) (lf 12282388627) (lf 12282388627)) (lf 7181475939) (lf 3416479)) (node (node (lf 10805747849) (lf 6494019600652427411464) (lf 10805747849) (lf 10805747849)) (lf 105015911309487) (lf 69826572574767) (lf 900814491930394668)) (node (node (lf 15100813457) (lf 720658409657204758) (lf 15100813457) (lf 15100813457)) (lf 13490487432) (lf 991329) (lf 1008906378532094006))) (node (node (node (lf 11074183301) (lf 1117015860944044096) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 8781478932684030279718) (lf 95119232770189) (lf 95119232770189)) (lf 66526426865737) (lf 3244369)) (node (node (lf 10805715081) (lf 1008926171754922074) (lf 10805715081) (lf 10805715081)) (lf 30239992635415) (lf 108203214782563847118798886) (lf 123151745286151)) (node (node (lf 6862900449933387776138) (lf 74772696924168) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 15235326147) (lf 62129454063665) (lf 8855256909476329340980)) (node (node (lf 55528894341157) (lf 8781505945485701529622) (lf 55528894341157) (lf 55528894341157)) (lf 1495237412451287052) (lf 3244301) (lf 1026920779055136822))) (node (node (node (lf 1269899) (lf 136347898544192) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 855780693203468336) (lf 16040468655) (lf 16040468655)) (lf 120410617757850) (lf 3473755)) (node (node (lf 14161240211) (lf 8634112179761805312100) (lf 14161240211) (lf 14161240211)) (lf 3825655861) (lf 66527500755017) (lf 1026906483658850332)) (node (node (lf 87971467575444) (lf 6789149493632830849036) (lf 87971467575444) (lf 87971467575444)) (lf 117111478853765) (lf 8523817079) (lf 98964502741044)) (node (node (lf 126455515504802) (lf 7010591495007622332442) (lf 126455515504802) (lf 126455515504802)) (lf 1958095) (lf 3227927) (lf 954865384040333370)))) (node (node (node (node (lf 548883) (lf 1026932871938015296) (lf 548883) (lf 548883)) (node (lf 3825606665) (lf 87967910264864) (lf 3825606665) (lf 3825606665)) (lf 14430134419) (lf 3309867)) (node (node (lf 385055) (lf 1117002667207360584) (lf 385055) (lf 385055)) (node (lf 131953275027600) (lf 999900279326097464) (lf 131953275027600) (lf 131953275027600)) (lf 1008928926440472734) (lf 3309935)) (node (node (lf 10256777044239291965446) (lf 720650713075810312) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 102816351084699) (lf 1925325) (lf 819749694476828716)) (node (node (lf 14966579355) (lf 693635712381304852) (lf 14966579355) (lf 14966579355)) (lf 1646665) (lf 2040054) (lf 7896044233139708969014))) (node (node (node (lf 4630585349) (lf 1117010363385823296) (lf 4630585349) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 6789167522324991524902) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 52232775720983) (lf 3547567)) (node (node (lf 2214731789) (lf 9150666041026793046100) (lf 2214731789) (lf 2214731789)) (node (lf 1387139475112869924) (lf 1071978764487606352) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 15504007331) (lf 819740903416971292)) (node (node (lf 828750302433935496) (lf 7453277314084833198088) (lf 828750302433935496) (lf 828750302433935496)) (lf 105015844126878) (lf 132507192058031) (lf 1026915281496997932)) (node (node (lf 11476967587) (lf 765694407004733462) (lf 11476967587) (lf 11476967587)) (lf 99740291179273090748661770) (lf 794689) (lf 1080963973643763766))) (node (node (node (lf 188423) (lf 1080989262411497536) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 792726998811541546) (lf 1433647) (lf 1433647)) (lf 12691900407449987481672) (lf 3375445)) (node (node (lf 1204243) (lf 1117012562812010586) (lf 1204243) (lf 1204243)) (lf 105015777091751) (lf 15504007335) (lf 1008916274136809479)) (node (node (lf 8043618172539877081226) (lf 7231799293808627335180) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 14161633475) (lf 811091) (lf 837768495193604148)) (node (node (lf 125906229502117) (lf 82470352060438) (lf 125906229502117) (lf 125906229502117)) (lf 13758931085) (lf 3162383) (lf 1080963974583681078))) (node (node (node (lf 42334217805837) (lf 8265105225299742343240) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 96762929479728) (lf 12819226791) (lf 12819226791)) (lf 69825498701911) (lf 3244383)) (node (node (lf 10182981046450943836164) (lf 8855491123045232099428) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8120639543) (lf 62129454227529) (lf 85770363207708)) (node (node (lf 2214846491) (lf 792710507210866700) (lf 2214846491) (lf 2214846491)) (lf 7822338331541218279556) (lf 8523800679) (lf 954862085505450036)) (node (node (lf 3288653861) (lf 7453340374375221149722) (lf 3288653861) (lf 3288653861)) (lf 101553901283135817486237712) (lf 3195163) (lf 1035930177333149754)))) (node (node (node (node (lf 1335429) (lf 1117004865827602496) (lf 1335429) (lf 1335429)) (node (lf 10920724719606016802824) (lf 6789149506826970382372) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 46734814781461) (lf 3375413)) (node (node (lf 1302673) (lf 1026932873683042380) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 104460584615998) (lf 3959857203) (lf 3959857203)) (lf 53332690018337) (lf 3424627)) (node (node (lf 14429905047) (lf 7010501413119470108680) (lf 14429905047) (lf 14429905047)) (lf 102816283967642) (lf 1974445) (lf 900814488306450476)) (node (node (lf 1318945) (lf 7453340371076686266388) (lf 1318945) (lf 1318945)) (lf 57730333745221) (lf 8523735103) (lf 8855274924974350483510))) (node (node (node (lf 4630683653) (lf 1035947767908483136) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 8781442903887011250214) (lf 26941055131685) (lf 26941055131685)) (lf 14967038103) (lf 3260741)) (node (node (lf 3288473609) (lf 981902374967394390) (lf 3288473609) (lf 3288473609)) (node (lf 99517816152213) (lf 1071978764487688286) (lf 99517816152213) (lf 99517816152213)) (lf 1603338648727339044) (lf 1116991672963498036)) (node (node (lf 101165808402568) (lf 7453313342881852227592) (lf 101165808402568) (lf 101165808402568)) (lf 35738356228129) (lf 1080995317913796782) (lf 8855491092258906521644)) (node (node (lf 12013854883) (lf 8191147084731138834454) (lf 12013854883) (lf 12013854883)) (lf 8634004080183119200394) (lf 3383707) (lf 9150503894947532996662))) (node (node (node (lf 13490069641) (lf 1080990361923141696) (lf 13490069641) (lf 13490069641)) (node (lf 3154468903) (lf 7010591507102250238000) (lf 3154468903) (lf 3154468903)) (lf 1558297154224275482) (lf 3539285)) (node (node (lf 10134659219) (lf 8855473106447699329120) (lf 10134659219) (lf 10134659219)) (lf 7010591510958326464662) (lf 1108016365720846502) (lf 136348771008632)) (node (node (lf 15944730714125) (lf 7010483400919983849484) (lf 15944730714125) (lf 15944730714125)) (lf 55531042086981) (lf 2023651) (lf 963869282075672628)) (node (node (lf 1026915284114751620) (lf 8781650060673777647638) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6376005711) (lf 3293455) (lf 963872580610555962))) (node (node (node (lf 95118293082253) (lf 9150593976835685220424) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719405) (lf 8781650074967428808752) (lf 3288719405) (lf 3288719405)) (lf 105785658228184424664121374) (lf 3514795)) (node (node (lf 10537312389) (lf 1117018060370149476) (lf 10537312389) (lf 10537312389)) (lf 8120705081) (lf 7047258185) (lf 9150539909450900865052)) (node (node (lf 2080595991) (lf 7453313345080875483148) (lf 2080595991) (lf 2080595991)) (lf 8412670172896167501956) (lf 7986798647) (lf 1008905281033994292)) (node (node (lf 3825606695) (lf 747685504442744864) (lf 3825606695) (lf 3825606695)) (lf 1728595) (lf 3440925) (lf 918844280247222336))))) (node (node (node (node (node (lf 155653) (lf 1035937872303685696) (lf 155653) (lf 155653)) (node (lf 7046750217) (lf 7010591498306157215776) (lf 7046750217) (lf 7046750217)) (lf 6107586579) (lf 3277089)) (node (node (lf 7526974222789667537028) (lf 1026930674659786824) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 7453367412465659838520) (lf 62126769446957) (lf 62126769446957)) (lf 123710025162911) (lf 3506533)) (node (node (lf 14295670933) (lf 1117019159881777254) (lf 14295670933) (lf 14295670933)) (lf 1531963) (lf 61030076604459) (lf 1026906485403975708)) (node (node (lf 6375858207) (lf 7231979437793722482700) (lf 6375858207) (lf 6375858207)) (lf 15503909059) (lf 16577781975) (lf 8855491096656953032756))) (node (node (node (lf 1335443) (lf 1080980466318344256) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 792723701350400036) (lf 58827831877675) (lf 58827831877675)) (lf 117112149942421) (lf 3522869)) (node (node (lf 1695883) (lf 9150566961834990714964) (lf 1695883) (lf 1695883)) (node (lf 12148170899) (lf 107758045757508) (lf 12148170899) (lf 12148170899)) (lf 15101313184) (lf 3473785)) (node (node (lf 10805764233) (lf 7453232278088559411208) (lf 10805764233) (lf 10805764233)) (lf 69823350956087) (lf 62129856929895) (lf 1080958476085624876)) (node (node (lf 10805829789) (lf 693636812966674454) (lf 10805829789) (lf 10805829789)) (lf 57729796874249) (lf 1040481) (lf 954863182198341686))) (node (node (node (lf 10000375941) (lf 1035951066443415616) (lf 10000375941) (lf 10000375941)) (node (lf 1351104630041640972) (lf 828753596807315494) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 66526963769431) (lf 3490125)) (node (node (lf 9731940489) (lf 9150666042126304673878) (lf 9731940489) (lf 9731940489)) (lf 99517749035156) (lf 125909249589412) (lf 109955995140103)) (node (node (lf 85232590831888008332066826) (lf 882780299124572168) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1614019) (lf 62129856913457) (lf 8043600170231632674868)) (node (node (lf 3557138469) (lf 855766397941694486) (lf 3557138469) (lf 3557138469)) (lf 44535388921869) (lf 3326217) (lf 981884782781349942))) (node (node (node (lf 352267) (lf 128651317035072) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 828759095439196208) (lf 11879702699) (lf 11879702699)) (lf 122060489244874) (lf 3342681)) (node (node (lf 12013723795) (lf 9150666047623862812768) (lf 12013723795) (lf 12013723795)) (lf 9076653868811560468630) (lf 66528037642343) (lf 954848888547180572)) (node (node (lf 88521223397525) (lf 7010501415318493364236) (lf 88521223397525) (lf 88521223397525)) (lf 125907571876035) (lf 1728691) (lf 1053941275965259828)) (node (node (lf 127005875298467) (lf 7010528444612839030810) (lf 127005875298467) (lf 127005875298467)) (lf 14966972619) (lf 3277077) (lf 1116994970222854202)))) (node (node (node (node (lf 548871) (lf 109959619084352) (lf 548871) (lf 548871)) (node (lf 3825508361) (lf 855771896036704288) (lf 3825508361) (lf 3825508361)) (lf 14295916691) (lf 3162411)) (node (node (lf 139275) (lf 1053952272424058952) (lf 139275) (lf 139275)) (node (lf 131953275027628) (lf 909828286778523704) (lf 131953275027628) (lf 131953275027628)) (lf 8265145767599913156766) (lf 3457383)) (node (node (lf 1237015) (lf 1117024657439916144) (lf 1237015) (lf 1237015)) (lf 105015911276715) (lf 1071985919098699946) (lf 7379508371979579588652)) (node (node (lf 14966595743) (lf 1071933684510949388) (lf 14966595743) (lf 14966595743)) (lf 126458200129730) (lf 8121032793) (lf 1116991672091082804))) (node (node (node (lf 872488965) (lf 1026938369496236096) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 8191264186018032074788) (lf 129204361732267) (lf 129204361732267)) (lf 117112082825364) (lf 3440955)) (node (node (lf 927837191354318986) (lf 1026937271729553492) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12550824099) (lf 1071967769371410506) (lf 12550824099) (lf 12550824099)) (lf 7181492323) (lf 3359103)) (node (node (lf 12416458901) (lf 6789167505832317108232) (lf 12416458901) (lf 12416458901)) (lf 860289795624386718) (lf 69826438324327) (lf 9150539918246993887276)) (node (node (lf 1008894837821505680) (lf 720658410730946582) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1663051) (lf 991297) (lf 1026920777310011446))) (node (node (node (lf 13221666949) (lf 123153758814272) (lf 13221666949) (lf 13221666949)) (node (lf 11611234469) (lf 855775195645329446) (lf 11611234469) (lf 11611234469)) (lf 12691792317210438565960) (lf 3260753)) (node (node (lf 11879456905) (lf 1026940570264436826) (lf 11879456905) (lf 11879456905)) (lf 93696104730989123407855654) (lf 13208400238713586335782) (lf 123151745286155)) (node (node (lf 8043492070650799079562) (lf 74773770665992) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1663171) (lf 16175186096) (lf 9150404814656219037748)) (node (node (lf 99517413499043) (lf 882787995705966614) (lf 99517413499043) (lf 99517413499043)) (lf 1495239061920055308) (lf 3260685) (lf 8855473083357955145782))) (node (node (node (lf 1400971) (lf 918844283602698312) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 8781505959779352690736) (lf 11745452199) (lf 11745452199)) (lf 1826911) (lf 3490139)) (node (node (lf 1220629) (lf 8855473108646722584676) (lf 1220629) (lf 1220629)) (lf 66524279136309) (lf 8121032807) (lf 1035913683047809052)) (node (node (lf 87971467575436) (lf 7231871351402665394188) (lf 87971467575436) (lf 87971467575436)) (lf 125907571875973) (lf 8121147495) (lf 8265042163909842763828)) (node (node (lf 126456052375714) (lf 828746999737548826) (lf 126456052375714) (lf 126456052375714)) (lf 16040845519) (lf 3277079) (lf 963872583295090746)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035940071326974016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897713) (lf 8781650066171335786528) (lf 7046897713) (lf 7046897713)) (lf 14698569923) (lf 3457325)) (node (node (lf 647199) (lf 9150539935839179931724) (lf 647199) (lf 647199)) (node (lf 131953275011216) (lf 1071957873766760504) (lf 131953275011216) (lf 131953275011216)) (lf 1004422578034032798) (lf 3482023)) (node (node (lf 12282159251) (lf 6125057697579801018376) (lf 12282159251) (lf 12282159251)) (lf 104466155454634) (lf 1925293) (lf 819749698637578284)) (node (node (lf 12819095703) (lf 7010483405318030360596) (lf 12819095703) (lf 12819095703)) (lf 48933703852101) (lf 16712122552) (lf 8264979114614571089974))) (node (node (node (lf 1409392645) (lf 117656200593472) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 6789194543922755797030) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14967038163) (lf 3178821)) (node (node (lf 3288473613) (lf 1080980467258097748) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112869908) (lf 130849266532432) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1876069) (lf 85771235622940)) (node (node (lf 87970997764232) (lf 792708308187611144) (lf 87970997764232) (lf 87970997764232)) (lf 105015575691422) (lf 131407411994831) (lf 8634112148975479734316)) (node (node (lf 12013838499) (lf 6789194535126662774806) (lf 12013838499) (lf 12013838499)) (lf 120410282221763) (lf 3162371) (lf 1116992771199598646))) (node (node (node (lf 1122313) (lf 1117018059967332416) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 828755796904312874) (lf 3288719403) (lf 3288719403)) (lf 1794139) (lf 3391829)) (node (node (lf 1543675923) (lf 9150612004428334268512) (lf 1543675923) (lf 1543675923)) (lf 135802102669479) (lf 16577847527) (lf 1117015862219309152)) (node (node (lf 1286173) (lf 6272586616372495335436) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 811059) (lf 900818886352961588)) (node (node (lf 125906229436549) (lf 1071939182068891670) (lf 125906229436549) (lf 125906229436549)) (lf 112713499443340) (lf 3211535) (lf 1116992771602710582))) (node (node (node (lf 80999653353768227677749252) (lf 963880279876485192) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 1071953475720052784) (lf 16040452263) (lf 16040452263)) (lf 69825364451415) (lf 3277151)) (node (node (lf 10182981059645083369476) (lf 1053967665586847844) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 4362543157) (lf 7584161893) (lf 8265042150715703230492)) (node (node (lf 2214846487) (lf 8781442889593360089100) (lf 2214846487) (lf 2214846487)) (lf 8412634141899923931268) (lf 8523800663) (lf 9150566944242804670516)) (node (node (lf 3825524773) (lf 84669375315994) (lf 3825524773) (lf 3825524773)) (lf 101553901350691461298487312) (lf 3277083) (lf 1053944575842664506)))) (node (node (node (node (lf 1597573) (lf 112158642372672) (lf 1597573) (lf 1597573)) (node (lf 10920940896786848202788) (lf 747687705076613156) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 48933972254741) (lf 3391797)) (node (node (lf 1433745) (lf 1035940072937799756) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 999903577189843006) (lf 3959873587) (lf 3959873587)) (lf 53332689952801) (lf 3252619)) (node (node (lf 963870386419851410) (lf 738665112659066888) (lf 963870386419851410) (lf 963870386419851410)) (lf 1564735) (lf 1876173) (lf 918828887084367916)) (node (node (lf 10625612834976808796176) (lf 1071938082557460500) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 48933166948361) (lf 69826438225983) (lf 9150422830154240180278))) (node (node (node (lf 9463472261) (lf 1080983764853276736) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 7010591501604692099110) (lf 26941055131661) (lf 26941055131661)) (lf 16577650839) (lf 3342661)) (node (node (lf 5435957257) (lf 8855446079352376918102) (lf 5435957257) (lf 5435957257)) (lf 101716973625493) (lf 13134550210374361710628) (lf 100064886784054)) (node (node (lf 101165808386184) (lf 828737103596027912) (lf 101165808386184) (lf 101165808386184)) (lf 35738356162593) (lf 1080995317913600174) (lf 1080958477025542188)) (node (node (lf 15235080355) (lf 792716004769005590) (lf 15235080355) (lf 15235080355)) (lf 8634058124478226456714) (lf 3178761) (lf 954863185017077814))) (node (node (node (lf 109960827576452) (lf 1117019159478976576) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243499) (lf 7453313364872084783152) (lf 4228243499) (lf 4228243499)) (lf 1558295504352788506) (lf 3178841)) (node (node (lf 10403094675) (lf 1035951068054077536) (lf 10403094675) (lf 10403094675)) (lf 9076653869361651925158) (lf 62129454243941) (lf 810733699129049116)) (node (node (lf 18143888187405) (lf 720652912099065868) (lf 18143888187405) (lf 18143888187405)) (lf 97926090784102505085681668) (lf 2023635) (lf 981883680853590068)) (node (node (lf 1026919682161262724) (lf 1071939182069088278) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 7449747535) (lf 3326223) (lf 1008908577555349562))) (node (node (node (lf 112710479126669) (lf 1008916276150272072) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362477615) (lf 1071953475720249392) (lf 4362477615) (lf 4362477615)) (lf 105785658228184424395685918) (lf 3375461)) (node (node (lf 12147990677) (lf 9150639029324633423974) (lf 12147990677) (lf 12147990677)) (lf 12416639157) (lf 66528037642313) (lf 8265105201110486532124)) (node (node (lf 4228112411) (lf 828739302619283468) (lf 4228112411) (lf 4228112411)) (lf 14430052547) (lf 7986667575) (lf 1026919679543509044)) (node (node (lf 3288653833) (lf 6789194540624220913696) (lf 3288653833) (lf 3288653833)) (lf 5839167571) (lf 3490077) (lf 954873077803057216))))) (node (node (node (node (node (lf 286725) (lf 1053952271081603136) (lf 286725) (lf 286725)) (node (lf 3825606693) (lf 828750298272432160) (lf 3825606693) (lf 3825606693)) (lf 14430150867) (lf 3326241)) (node (node (lf 7527046280383705464964) (lf 8855473093253559795784) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583834161) (lf 882806687403638840) (lf 7583834161) (lf 7583834161)) (lf 122610245099727) (lf 3539301)) (node (node (lf 117110136348821) (lf 9150666053121420951658) (lf 117110136348821) (lf 117110136348821)) (lf 34638576050203) (lf 1630363545429098570) (lf 1035913684658733084)) (node (node (lf 10805829787) (lf 7453340366678639755276) (lf 10805829787) (lf 10805829787)) (lf 15503909071) (lf 16577781943) (lf 1053941277307781172))) (node (node (node (lf 1597587) (lf 1117009263874179136) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 7010591500505180471332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14295908548) (lf 3359031)) (node (node (lf 1433759) (lf 981901275455766612) (lf 1433759) (lf 1433759)) (node (lf 12550856883) (lf 107759119499332) (lf 12550856883) (lf 12550856883)) (lf 1843360) (lf 3187075)) (node (node (lf 12416458903) (lf 747672311913824264) (lf 12416458903) (lf 12416458903)) (lf 69823216705591) (lf 69826572574827) (lf 1116987273641459756)) (node (node (lf 15100813471) (lf 6789122477532624715798) (lf 15100813471) (lf 15100813471)) (lf 57730333745161) (lf 1040449) (lf 963870381587300406))) (node (node (node (lf 11074117765) (lf 1053965465221333056) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510409228) (lf 8191183122324250886182) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 66526426882121) (lf 3178833)) (node (node (lf 10805715085) (lf 1080981566769725526) (lf 10805715085) (lf 10805715085)) (lf 1499191) (lf 1892455) (lf 116557561364544)) (node (node (lf 102814874558611) (lf 882780299661443080) (lf 102814874558611) (lf 102814874558611)) (lf 13624713411) (lf 62129856716849) (lf 8264961099116549947444)) (node (node (lf 6778363941) (lf 855766398478565398) (lf 6778363941) (lf 6778363941)) (lf 42336231399437) (lf 3178765) (lf 9150593966940080570422))) (node (node (node (lf 614411) (lf 1117024657037197376) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 8781478938181588418608) (lf 11879702695) (lf 11879702695)) (lf 122060489244826) (lf 3359067)) (node (node (lf 14161207443) (lf 1080987064327864416) (lf 14161207443) (lf 14161207443)) (lf 1515577) (lf 62129454243913) (lf 963856087936139292)) (node (node (lf 88521223397517) (lf 738667310608580620) (lf 88521223397517) (lf 88521223397517)) (lf 117111747322053) (lf 135255098540210) (lf 1080962874132135988)) (node (node (lf 127005875364007) (lf 792718203792261146) (lf 127005875364007) (lf 127005875364007)) (lf 16040714443) (lf 3162391) (lf 102263037624378)))) (node (node (node (node (lf 155659) (lf 963882476215304256) (lf 155659) (lf 155659)) (node (lf 7046897701) (lf 8191210140623480274976) (lf 7046897701) (lf 7046897701)) (lf 14698602707) (lf 3195179)) (node (node (lf 139271) (lf 9150666034429723279432) (lf 139271) (lf 139271)) (node (lf 1080961229026328720) (lf 101162049732664) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1008928926708973726) (lf 3457387)) (node (node (lf 10256632915856606773254) (lf 6051162634893771505672) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 105015911276699) (lf 1974507) (lf 810742499382820908)) (node (node (lf 10671579287) (lf 675621313334919188) (lf 10671579287) (lf 10671579287)) (lf 126458200178888) (lf 66527500640313) (lf 7379535399074901999670))) (node (node (node (lf 1409359877) (lf 1035945568885194816) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 1071946878650482724) (lf 102815948431523) (lf 102815948431523)) (lf 14295793812) (lf 3506491)) (node (node (lf 1187857) (lf 8855473099850629562452) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 6980042832) (lf 12550824083) (lf 12550824083)) (lf 15504023779) (lf 3383707)) (node (node (lf 12416360585) (lf 6789194527430081380360) (lf 12416360585) (lf 12416360585)) (lf 105015844192430) (lf 110620845065368920025317422) (lf 9150593961442522431532)) (node (node (lf 2885984291) (lf 6789149499130388987926) (lf 2885984291) (lf 2885984291)) (lf 58829979623499) (lf 925793) (lf 1035927976698970166))) (node (node (node (lf 13221798021) (lf 1035953265466703936) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 1071947978162110502) (lf 97318390243469) (lf 97318390243469)) (lf 12691900403601495457864) (lf 3293521)) (node (node (lf 11879587985) (lf 1035947769519194202) (lf 11879587985) (lf 11879587985)) (lf 93696104730988573316399126) (lf 13208400242012121219110) (lf 136348770959424)) (node (node (lf 8043618172539944263818) (lf 74773770731528) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1728707) (lf 974947) (lf 819754096684089396)) (node (node (lf 125906229436579) (lf 82469278318614) (lf 125906229436579) (lf 125906229436579)) (lf 112713566560397) (lf 3293453) (lf 1035927978309894198))) (node (node (node (lf 1663115) (lf 954873080621727816) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 882802289893998640) (lf 12819226795) (lf 12819226795)) (lf 53332690034775) (lf 3162463)) (node (node (lf 46732801187861) (lf 9150621013826612281444) (lf 46732801187861) (lf 46732801187861)) (lf 4362543159) (lf 7047274569) (lf 1080949679992602652)) (node (node (lf 86321998758028) (lf 8781397853597086302220) (lf 86321998758028) (lf 86321998758028)) (lf 125908377247941) (lf 8121147479) (lf 900818889976905780)) (node (node (lf 126456052433063) (lf 828747000811290650) (lf 126456052433063) (lf 126456052433063)) (lf 62128917192781) (lf 3326231) (lf 8412724206189379584058)))) (node (node (node (node (lf 1138821) (lf 1053954470104891456) (lf 1138821) (lf 1138821)) (node (lf 7046832137) (lf 1071944679627227168) (lf 7046832137) (lf 7046832137)) (lf 14698569875) (lf 3522861)) (node (node (lf 81605370723245044590002182) (lf 9150593979034708475980) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 104459510874174) (lf 1466419) (lf 1466419)) (lf 1843297) (lf 3359091)) (node (node (lf 14429642899) (lf 6493992579054663139336) (lf 14429642899) (lf 14429642899)) (lf 104466155454618) (lf 1974501) (lf 837764092986343468)) (node (node (lf 14966579351) (lf 6789149498030877360148) (lf 14966579351) (lf 14966579351)) (lf 57729796874309) (lf 16712122552) (lf 8412553067204515938358))) (node (node (node (lf 2483134469) (lf 1008926169741606976) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 7453277330577507614758) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14430134423) (lf 3195205)) (node (node (lf 5435957261) (lf 1117009264277127252) (lf 5435957261) (lf 5435957261)) (node (lf 1387137825643986964) (lf 122052770775128) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 57731139018789) (lf 1116978478823964700)) (node (node (lf 101165808402580) (lf 8781442887394336833544) (lf 101165808402580) (lf 101165808402580)) (lf 860289795624386718) (lf 131407411994799) (lf 8855473077860397006892)) (node (node (lf 15235063971) (lf 7010555464011580047382) (lf 15235063971) (lf 15235063971)) (lf 120410416439491) (lf 3318163) (lf 100064014368822))) (node (node (node (lf 9740205138888510980100) (lf 125352782102592) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 8781478934883053535274) (lf 4228259887) (lf 4228259887)) (lf 52232909840411) (lf 3424597)) (node (node (lf 1812111379) (lf 1026943868799320160) (lf 1812111379) (lf 1812111379)) (lf 105015642841255) (lf 16040911015) (lf 1117024658312331376)) (node (node (lf 18143888236565) (lf 7010456379322219577356) (lf 18143888236565) (lf 18143888236565)) (lf 55530505183301) (lf 679987) (lf 918833285130879028)) (node (node (lf 810742502000967812) (lf 999881586957287446) (lf 810742502000967812) (lf 810742502000967812)) (lf 1695823) (lf 3244303) (lf 900822184887844922))) (node (node (node (lf 81000833945388945089052676) (lf 8265123239698251857992) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 96764003287088) (lf 16040583343) (lf 16040583343)) (lf 69825364451359) (lf 3318163)) (node (node (lf 12147925139) (lf 9150666049822886068324) (lf 12147925139) (lf 12147925139)) (lf 66524816023605) (lf 66527500738633) (lf 7896161312436369653788)) (node (node (lf 4228128799) (lf 7010591487311040937996) (lf 4228128799) (lf 4228128799)) (lf 8412670170696942895236) (lf 8523800631) (lf 981883683269722164)) (node (node (lf 2617548809) (lf 1071941381092343834) (lf 2617548809) (lf 2617548809)) (lf 101553901350691461298454544) (lf 3293467) (lf 1080966173606936634)))) (node (node (node (node (lf 1204363) (lf 1008922871206674496) (lf 1204363) (lf 1204363)) (node (lf 10920940896786177097736) (lf 6789167521225479897124) (lf 10920940896786177097736) (lf 10920940896786177097736)) (lf 1531272257522516036) (lf 3424565)) (node (node (lf 1695889) (lf 1117004866230616140) (lf 1695889) (lf 1695889)) (node (lf 12282405043) (lf 104460584681534) (lf 12282405043) (lf 12282405043)) (lf 53332287299617) (lf 3375481)) (node (node (lf 10805764245) (lf 6272640657369000624136) (lf 10805764245) (lf 10805764245)) (lf 35738356244535) (lf 1876141) (lf 954857684640202796)) (node (node (lf 10625756950164884652048) (lf 5903651740395191353366) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 57729259970569) (lf 14093884494345342271550) (lf 837769594705231926))) (node (node (node (lf 10000343173) (lf 1117012562409111616) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 7231952430489609371686) (lf 24741897609229) (lf 24741897609229)) (lf 1108007568553951382) (lf 3162443)) (node (node (lf 3288604689) (lf 1008923972731666518) (lf 3288604689) (lf 3288604689)) (lf 101167217918116) (lf 1603336999258325028) (lf 100064887291958)) (node (node (lf 1269787) (lf 828737105206640648) (lf 1269787) (lf 1269787)) (lf 35737953509409) (lf 1080995317645164718) (lf 1116987274044571692)) (node (node (lf 12013887651) (lf 8781442895090918227990) (lf 12013887651) (lf 12013887651)) (lf 8634058124478159274122) (lf 3211529) (lf 9150548930943806783542))) (node (node (node (lf 1138699) (lf 126452293746752) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 828759093828583472) (lf 7449468971) (lf 7449468971)) (lf 122610245066907) (lf 3211609)) (node (node (lf 12013707411) (lf 8855491120846208843872) (lf 12013707411) (lf 12013707411)) (lf 9076653869361651925142) (lf 66527500755045) (lf 819740898383806492)) (node (node (lf 10477894764999764770828) (lf 6125057699778824273932) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 97926681079912863791333380) (lf 2023603) (lf 1008905279020466228)) (node (node (lf 8412526040113556504708) (lf 7010483408616565243930) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6375989323) (lf 3178773) (lf 1026922976333267002))) (node (node (node (lf 112711552868493) (lf 8486529204579442917448) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446959) (lf 855785090176237624) (lf 62126769446959) (lf 62126769446959)) (lf 123710025195735) (lf 3391845)) (node (node (lf 14295474325) (lf 1053968765098475622) (lf 14295474325) (lf 14295474325)) (lf 136901614297269) (lf 8121098345) (lf 9150548916650155622428)) (node (node (lf 6375596059) (lf 828739303156154380) (lf 6375596059) (lf 6375596059)) (lf 15503794371) (lf 16712130791) (lf 8634112153373526245428)) (node (node (lf 7046832167) (lf 792721501253402656) (lf 7046832167) (lf 7046832167)) (lf 6107603027) (lf 3178785) (lf 963880277192015936))))))
set_option maxRecDepth 524288 in
private def p17877 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27ce0ce8b4900e9266e0248084930f27cc4cd815b130d2e8601e80849153063c071814a88bf117c4544b9f8592043a5cec0751692067a5cdc0e90542052a5ccc40f08fe11925cbc34508762dba5cac0b700720f2403c4b93804e037c070839109ab134426a856697230d441a785668cd319a422c4b8f87fe11625c6c29f057d2e2e1f4839097130f6c2e94b87832a02b25c2c02d07320f2402b8b83966e01da5c0c43b09252c462f38b1096ff12a425f4b7d84be175a5bdc3dd0ba52de60cc8ac695e7101c5794b7781b604725a7c4c707152d262e48600958f09dc5634b478bc6172a5a2c5f102892cfe1e480769673127c0cf4b33813a026c19a4b1980520dd2357c49b0866067c59981108d53174c5a346a7883a03ca351c34507211a761f5834507151a5e2ac861a8d2b191c1f8434b84ee0cd21a4c34506ed0b8e1a583490acd0b6e16d855f05c5100e0308b18802b100c00a453f820214fa113c065044d1a4e05e8b4e8d230f6c59f468f80c22ce2340c175168919ee0308b48857b012c15e405780a2015a0a1c063028501e6030807884530194114414580c6051203ac06100e90ece03383b28223014c088411380a6044a1d8c067076101de03080768caf1a8c32b462b8d4618aa330c6a30d0118fe34e86608bc71a742f145d38d4e174a319c6a70c7d189631986248c2f18cc30b466d8cf619b232cc67b0cb1191633d86448bfb19ec2fe468d8d2a1a3a344c6950d191a0e34a86828ab31abc2ac46798d5e1a22318c6310cf1199631886648ca318c4328463d8c6218f233bc6770d2519d634886748cc71a4433146058d22181231bc6a90c6d156634b8558962703640298b1296eb16042ca45b580da16d2202c06d08090ee603783b8811701a4045408780d2021a1ddc06f077508ce0368232846b01b411a423780da08da042c0690109020e0348082811301a404448a980d622a20a6c06b0299052e035814a82a301ac0a84b738afe164a567c34d159d2dc61a28b6f87d20e2230ac6950c292db62c0859296d72ccc0ce4b698922124c5b3c40f08d524ce0fd8201126517c635385f096ab09ac5aa4b658b62068a5b1c18901592d860148378906f232c2d3883696bf06c40ed4b5d808201722ecc7e310d20c9c3d940978bb2025a5adc12905c92c6658c80788bcb1a442f24b598a8e0fca5abc33d03392d561f580ac96a72ccc0d146418d5219021dec06f077916de04b85b702212d4613380ac969f0e641f84b4d813e02ac14546e3867a1b8a5a5c09f05252d260168078968f191c1f945dd8bba025a5a2c05102212d0e04d80a705152b0e24e8ac28d57170432545d38ba6025a34cc6ab0d3215625a0c34507112cfe24e83f6961f025c58781a28c2719dc30946398d3a18e258ccb19012d17562ea80969587025c1fb8ac30ba51cee0d8873a967b168447c4b3b8362075a59cc051016201d402b8b378b82172a113c307044d2cd62d5887c8f0f0194113461d8d5618723b2c7870b4e1d92599c5eb0c052cc632886310ba1173e30986770b9d2cbe064824f05152c6e03480c9049e2c6a2dcc5b90ca12cb613381e896571884305c6950c152bfe1338afe965306a425348e38b66238a2edc5db012d19563558654964f16a44844b2585360aca591c5ad121517862f086a90b7d1cde0628736857b0af40eb460d8d4e183257ccaf90e7d2c8630185c18d3a170258fc8630b42219230ec61d0565172635485c8963b12ec566c559159a19f258dc0470105183e354860e9633174c35385c68e6f01a401e80828c33149c39b45b9812e16e42ee45d78bae025a144c289012d043e029810e8bd71a742f545b78bd61a742eb42898bb60a242db86188bcf1a9c2f34b1786fe00aa582c097160a16f239dc27305a607a22fac6910be91cd639d85290e692c560c88332962705ec08745f38d5217ca588c5ff033d2c3e58285fe829f01ac0a74b0d83160cca585c60116131aa42f04b0785fa0762566c6af0d2d07860378acc83b3076400d81e0960b1a9c2e94b038136027419b4b0184e62bfe0d881e895fb06c40f54afb813602741994af98b5a1ca257bc04300b9054e035815286630fa424a432f8662029c1974af581520cca579c367084d2bc60dd81bd0acd2bbe08d82e095db1aac30e4aeb853e0b02574c1b700552b9e07e8ae68c4f1abc3134ae785420c0c1604ae5880e03fc214469b8542041416046678532078c16646578d3615622fdc5fb0d46195a2fcc6670d5e17e22ddc5bb0cce1162571c66d0cf618ba570c6af0ccd2b7e18b8319055a08d256ec7230b4e1cca30fc5fb0d46187a2dac1c104e208d2202c26d046900561ff840506ba005431a86a70b692b6e1fe841e95b306d40d9831a95af0c5c18d806d036609bc11a448b869a122a1dfc06f07c60d341df4ad587d2065c21d848c8b0b0e2c2c283888bdb1a442f64ad385420afa568c0a5005506de0da81b70acd2b3e1f18388959b0f941df4acb8b2615fc2c08390959309ac563c3ed01592b160c6848c8b2f15fc2cb466f8d4e19ba561c6a70c8d14fe07b81cd0055123e135853e891701bc1f183b883ab123c054848a839f07540e7802a8cff1aac33f48bd875e1172356c6af0d5922a6075814c91432284454844311792286222844911412b06205840d00552afe0dc826d03e12af6237840108b1) (ReplayFast.packedGroup 6 0x207c2d288288b5f16bc2d885b3183516be2d785a50b4621222d7c8690b5e2132608c8350b4a20aa471cc110ef6169c3af4847908e169c4714847908e16944324b27964e168c2d08906964f2c9c4854c1f983e30862d185b10ed5307e3c585a70ecd30760c380ac9837239c2d3884898330bb43d8461f8c3e0ae260bc829182b16844134c138b42215a608c5b30b4a1daa607c0dd021506b60c381ac981b1da4605c5a10ed5050e12b814297d301545f44b9d81662e72357c1790d5d03d601d80f4977702f45dd45f5868617d2604c0b9033d2e4e1f58b92958f01a45634999806e26622fbc2010bed301e0d484a29103137c4404b3f816e2cfa5f2c26917c92e1605b8b848d230304348468f805a1a3a5f6c1bb17d92c961ec8b24980b064c30949f3819227ca4f0c03513c1137626e8bc6869706641a5467b816219ea5fec2a1062919ae07e86c68b6b00f4335445f8326117a284c5090b690d4e5fe8c03010d08de1de83bb00520d4c5d582369807006c00e8c01846a02ac1dd4bff87c60eea5fec09d013e08d401483ba97f70fb413880ac865b07241964bf98aba164a23bc4e308ed087e27181c7043e2f1c5fbc67f0c1103d620e80f497db0b440f64b77836207b259dc56505c12a360208b3a91132ddc09e449187da06642484883951a2a542828a5490ff0d6c5eb44fd819e1292279c5890b0e0e32273c4f309ce13f447744f189ba13cc278888889cb220c272887e866310d41984ac7818a2b1a5ddc3a3093e0fda51dc0d902b202cc51d4ba1818a2e825cfc1b303b52dae0c98bc085c7159c1718b47896600aa592c34307860ec2202c1b9080928ee0ba833b16d62e7a29dc28b0a360a4a29cc539015614ea133c26703d527ce1248049010527b60b380848f0f059c0a6461388c205322edc7870c26176a4f5c0b313e527965da837293c305740598076926b00d405989349333090403c499588f218c42f745b98b720fd24c9c1cb13230ae433684c0930f04b4253497f82ea068a36cc6d9124d256e57682b8926b057449a495982f62fb24abc1c9164925460e584c0926b01dc5a380f28b2b160c18085948d7b1af45e34911853207242548bc70af62b3231bc63706b91b660f989348c8705240b545f783fa07dc51045f587b20f0c1d8835d0c72190a2e7c3eb0715089e1a383b882870c1c11e82270286001400885ce844f17dc2fa86130b9a089c00380748b9f09542e746d5830203545cf46d181320d1c026802a8d1b1184245466b818a01722fcc68d0cd505862fc81608bf701cc2fd46c9895612e2363c2fd15d5062e0c58bd08d87191434245fb82c617ec21146c18092022a35fca331482141452544bb895612ec35ecbbb0d0d1ade1aa842a8d67141451d46b1897619b63418620856b0a6415a462f838e18ae25584ba865b13d425d425b875e1162091c6250cb5017e12d805f0d86007c050811d01460cb4315812316da1ada315cb75059f1b3c2d386da8247049c09182ce88ef071c5e3425b8d82096c35f83210d790cde2d485a10db10b3e034806b066e25fa02fc0a1003e04745b3805f059d0cde4a8899502b6256a167c5ad0d91017e050801f023a0cdc5d886c30d82028c034806b065a017c35986bd02821afc190899112ae05744ef812705f627aa02fc6d500be096e18f83270da1017e0868999028215c414e806f00d2017c036806b130e0c2c4c889e512ae18b4317803502ba18ac33685ad13be0b3c36386b1024a096c1ff844b1222116c36880b100ae0f7c23b8b048dab26640a086d5024e25624bfc9ed13bd2566034806b05e625fa36ac06900d6264c4f0815d12b10cde05080a3066e047c09186c30daa16b435e46d58daa26662d686b48dab266436a4b6780de01ac5b34b37805a015c59b867a8d871b0c502c5ad0dab168436846c3803e028408e86c3024e06a45ba86cf0b661b52361c06900d605b2360c6c30d8127b64c8815d12ad25460ab815912a11b0e2d386c2933301a417889ed133225dc0ac8a0493db01ac4f58999863e0c94361497f933227b40ad897e97eb09b40dc81ea97e7099c57e4bf18092021a0e0c1bf0382159a5f7c56703820c6a2edc06504aa176a5f6c0d90b6d2fae03383df0ba52fa610b888714912f9e0648249010d2f96067818b01592f8e0678be1831a02b2443c887126a080451c4887842a07ec1098926910313dc278888689cb139427584df11012f7e2a68bdd97b62f742d185a710cd2f7648685b110d52f6e2d485a10b5a21a25ecc40f17552f5e25584be97ab00b41e2807697a7115c1d845cf847a01d42e787868d4f00ec3534bd180da09bc05645e1873a10742f08056979f0c3c19745e18bc203ca2dbc0530b6d2f3625885870acd14f604f809d0a792f2e0c780e302392f261f4838e86f70f8c1bd42ff8b060bfc2ca42958192021a146c295013a0a325e3c4a909752f1633c867c963b12a458e4bc38b0616525e0c0dd02952efe1378334977b1024213437b869a0e2a1b8c371003a0dea5ddc62505652ee623f84a0976f0c0c2ca4bb5881210a22a9c2a10635107e32a867f0972154c20f442d881210b25d9c58905bd0da61b4842e9763101c2144baf853e0b0a5d6c58902360b7a5d5c14908cd2ea61b48426974f10242324ba5820e0b125d1c1b304690f8603383e10ba52d2603480c70159)) (q (ReplayFast.packedGroup 6 0x442613c5050451211e04d884697df0ff434c4aef823627fc5d98a6184e607aa452c3e90715210e3fc831f0fa9173e2e7854c906f20dc42188a49443161c55b85668f3b1e74530478f86421e3a2fbc5f7144108760e2821c8827162420942a585460a940154ab785522bba503c197027517de50385f6953f2ae454f859d156d2bbe155802a94ff09d40f54a618fca0c9c3da47b18f6214b43d74a07841207cc49147f78fee0be417a886a834b24fc53281fd149105be0b8816f034a054a4ffc58915dd1e4e19083250f251e462248790925f29fc530833d140d0ce619c833b13fd17de51a85f7125d1f663ec83270f491e7619283210f39221e4438219042a080c4904bd981be03842b34bab831a124a3a8c751146a081449747f798ea1e323afc7d3063e1fda3a8c1ff042e248a3a6c741064e1d42147c28f18e21d341778768851f0be43af426584ca0a3a5b4c80d088e20d25b3cb670b4e168c3924b678e7a16c439448bd8aba109a207c40f11792d1e3da85a70fa90e361a2838c9443246450d81fd14412c9e270890095cf162c5934abd8d421642516c299191d23462d3872a901322442d388088e7f1c9c2d3873e9127224c405c5a7101522fe5948080914719043244847813e12522bec57d107b169c2d888d08afb21042d1883c89bb2b3426e43b58afa0ed4621483787fe1004451448989120aca415c4b1168d204662d802a8f870d54634477b809e0dd401481da8d2f19443034669907e0ba43e1465786aa318232ac53b0a9902060408c2e8c332cc41f845db84aa176a291c67f0caa18ac30c842088d315dc2be88be8247048c211440f99122f5a137c1cb15bd05ae615887e810331b46118b6d15ce05ac1378081108e204441b83af0b2a20dc20784690b4e100441544898cda2f5a234c4ab11c620dc20785a710561eac23a8468881f103c426426f98da16942d9848902d6148c0408841103a211c39483af15ce1dac0e5865716ea0b9c13746578b4a16cc394876b0396210460881d508de31740ec8a2c891316cc2d2816b103e12245738841103a1dac423872906b60ebc25581cb097e2db455e867c8b7716ec33e4489810205ae28c85ae810302040b54487812e19d423c44698cae19a2207c8cb0e6212ac3e488bf0ef6072c14c84010afa1a5c62243b585321a5a040cbd90292121c2448b69081e05242c0846916ce2ffc0a483b501020aba473cc2718fe239a32bc2990afa195a56fc1c90e1d186607681c3058909be6338bb106aa03b462442378a5a18620b5c149175615742b2826f0636006c202816b046e2b7c2498bbf013e0c0404382e1023e05b2234cbef04dd08de0a4823708d12eae0a48bab08d62b7c6374c91848a03ee30b8686810303ec040816e991f072c25d421f83c6087a2fcc1e30995141e2fc8506991b108c61586c89917072c6254c8995c219f2643cb910721321661584c0902320442d3889899070c745fe44118822159a62ac299038a3152640c16b009205ba169c40505a60c525dfc31b177e0c5a5e1cc2f06022f0c6174c7f8a4a237263ec3e5077505ae0b5816f018e021a63dc3ff117931e600d802906e51d7e17982fb0e811d1e3af82f10e8d31c61758c7095bf028456f4c6f87ca124a632cc6518dd284e5578a13093a2ada63bc2af062931d617d876a953b0c5c18c806d055d2a66035806d0631283e04f848c9417282c54c849f141d282e24d849914152a5e5068a97093a2a72157c2ad055e00aa639c06b00d205ba638c2f50f6931be3e382e91095142618a85090acd31b628b85ae98d707141594c6987f6109a633c407084d319617682f70f55318e1f5838895bf029c0cc8ade85c700ac15682e2810701140414c6181fe10ba62fc66d178d317628c8bfe98b7161c259856684df0c6c18b826f04692af65708abc98b312846174c4998922f5a62bc6b105712fde2c382e291732fdc10e484387fa22e22d5c5ab0b5a210a62ac2eb056521ee44985a510f5301e6038c3a98a723ec2d38854883f0d6c20f43cb82b60f2a628c2e70b311c266128708989f16b440e4b2d80362cb2626c2990af61562625c2990565312633682b8988f161c1704c4585320ba41594c4385320ba40e582b298830f2c36184be9807162c60a4c018b162c7a4b7c1e312dd0ede3b085a70ef90d4e03983ca846f30046018353080a01bc11b814902da02ac05483b715a2119c0b78adf037e157408f812d05c20cd261fc625056d235647d85a511a930060128027180130ee61d8c258b5a309261ec6850d0e189432c8c3d056d306617b8c18987b155c211456f8ade20d261dc7090b4e1bc261cc81b0b4e227a61bc1c9178d2b6e1ad8ada97ff0d345ff4abd90822af441a46fd88861bf2330c66117ad30d60548334986730cc2d385a1107d30ce42085ad11a5305659185a718292c8e41485ad116d2c7e58f85a7164530be6178c318b5616b42d0884c985f30bc2d385b311d130be43585a5109530b66168c0b8b5a302a616c78d0b4e1da2615c6590d0930a60c780e30299298e2388aba93fb297c4fe849d14c5309e293852d11b51e06293852d0f01104e2098566984b168437946a981861aa2444c8890275308e61185a70b66235a611c8570b4a210a60dc5a70b5a1fe2455c8ab1052168c41248ab8b4e16c445a481f903e169c2d988aa903f) (ReplayFast.packedGroup 6 0xe2263cc02918f214741bb4c8d818e0222632c31f064e203262bc39d17a732945908cce9617282c58586a6964f035c2f04a1f87be2f4a47bc35b1919120e24184a490230a7c50f88108ef303740a6418781ba061c0a64747808a021227bc1c909f2315a273c7930f4d083e3a3877883ef07dc101820e89cb139427388f709ee13ac47648f789ce2c9c47b477998ca1de248ec1f7041e08040fa891c964f12d42738b2699cf072425e82b88033009400c81da99cb0d6c25c42c3853e0bf408082c2975b0a7c17e8bac897b19b425e4ac7823627fc0f28ce3070a2b1a671c2fd17192b1e17e8a550096010409c4a55805603dc56349ff853e0bf44ff49ef9502295418389ee8977072425d4ce18b1630ca66fcad315f52f8603783e517c129e62a1854714f133762ae856505bd336e1b3842e9713178c0794adb88862b6a0e8c199092504260e881090589223e2b1855b05b922061ed81850ba513c60608b8889cb139444084f1111d330615082c4996702740f4447d893a11f2657c3e704d61fca5f5c17917d503ae07480eb1887134c26c8566925f05e44974c27867a32ca59bc25f184d0fae1f58390832b065408e4b2d819e2d8a561c33d03451aa62a386a8925f0f6c56148d58c96191c2f58c428fe7033405647f182ee095c2e947df80ca09742eb47dd813e01723ecc0c30a960fda3cccb2d00b91e5e1d48af68f2b11841df45ab8b56235238cccc10fe60c7c3e747178f96215c18f87f08e2b1c543d683270fbd1c5619283210f2d1c4e660832506421e62388c7110e261c5c19387288e231c4438a831f0e3116263ce85888f231e743ec83210f2a0c943c847d98fb211243d583270fb91da641386f101de1da208cc1190271141e200850686730ce44974a9b87d6326426b8029072128a60ba8112943b013c1bc49f581622cda4e9c045021524661e189190a0a192432083b2924f01340854919878632ba443c0550275081605e83a307ee1aac02b41f996620fca0fbc1f9145229240fb893e83f3221c10281f91231221e50d82111245083e1078a1d04322452107c20d041e249a18dc31b03220c520d3c1a709490696443875103491e5619083250f291b66074814a83ff1b644e98cdb03fe1b644e98cdb122d1e3e192878e8fdb1ef43f5831f10511f063f687c1063e20d24e9c6d9041608440fc892083ff07fc48a47558ede169c3aa498993ea2a6c54789d3142228ec4c44a05940a3372639c10718e52ebe17e8bae88430ff422184208a0f0ebc283845899bb02940118acb059d336e102821704222862494c0a30132195248fc91f0a0a24a266cc159033d050e0ac81428aa701b4035855299af16a44184cd586b61b22669c2490e6d03ee12380fb097d1b0e2d08834879b0f3436184c099a31554159461d8c3a18a2667c0b900ad2b3656684b8999b17244f04ccb8952313264ac18118552cae05e8c949193169c46445f98b0e0b92284c57b0bf10876595821c88bf0c4c22f85089993072417582990975331e5ec802a9633006c58c42a385460afa209c413005532261f68c8894b7064c52d4bf7956e2fda51cc1e3053a0b321e9c3d30a3e2fc236cca390db2247251cca3903fa07dc5124a39943a082451c41a1893a068204bc0510176095404b4cc58052008400d8c76941b00f450645bb87fe12ac1ad84b9075e16ea661c04d084d096e200825a81c3037407084669983217c3f083270f5d23be47784ed09f213fc47648ef998223dc27488ee9983138c27a8900806300c402b4cbf80460dd265ec02d00e932ee06c8110997303640a241c1838208ca65bc3e508c2089a65ac455029932ce12b8b0e934305dc4d04c9f805a015a5a9cc9f0345039e073811c86170a74185495580ca018c4aa410f82ea2d4c0874b398c7a174254bc04103ba147c0eb4a0b81822ce2136ca0b152d06e60dc826d03d12d2e1f1834d0721123e1358b4b091d32c61a38c7c8f4709d40f7474399621e8c17b874299630bc4176875696c303bc15a41df809e2d840ef4caf87b20fca656c2a5005603dc1604c6185fa0a7c6308ae2995704142154ca987ca0ee2577c04f18892b8e17e8aee88b72b8c22d4c8788ae278a5acc0c316b12a7601780d702ae02e40a28a9d00ad0b565f68391190e00a416a81ec994f060c2198c2a994b126c0bc8c0881c7038c60245e1805e1782651c41d06b9328628583ba833b02e40ce8c9f9642015a64ec29b0ab1326e5e284cc852f0a5c2ac4c9989ae29fa563c6c703b926660cc8ac6816b02d44cc4c9782ea30aa64ac3990066015a4acc06312b12ba60208ae8992719fc2604c8f820a10a2644c26b17c5104e55b841298ff31fc3db82ed0ed529a6534875d05da1ea2534c2f705e21d123eac7d510d60ba43c64a0d818a021a19cc33914d20cfc506474798ca1d1a63fc2f105ee1d3a63ac8050a5a201a586c5630ab60b7a54ec5f30b7d210e1ff842282672c340994589908621aa0a3c02b028e2a72208c589082131c62d087f698df0bd43b84c6d85f21d5a630c1b113fd287e14f8bcc8487089412149819452260411f8a5492e3294450f824112e131160378c4494b7066418b4711864a0c84388428b8132028c1454a27863e1d3a184c225061125de52d89770482289a59fc039167d317615082c0988b0d1c0154c438222003c2e94c2b81aa))) (q (q (ReplayFast.packedGroup 6 0x1b5a183c3370db50286050855306650a1628b80eb025e0b5c5ee42758e7a0a044344237940225cc0ac89e683d30c1c1428237050220c2075c1b101d612520eec54d14f229ec50a8abb03ba2a82075c0eb03622a5c1c2841103d209d41818bde882303ac0d88a970e76017c086884a870b0bf457f407987b20f141f88b3100f10cfe05b80c112b90c1e4638287106909762088412825304a417782f3106504a63df82fb0f4d03ae0d88041152e0b0414f81e90146097202fc1b1008203ac0908129060e2a5c1608c5d01ca0a7c0f4805f195a029c1c2811c860f04a409081b1082a2dda075c1b1109203ac1338b7717ea07ac5308a7f03ae165405384af025604bc54b866b17820c1c4ee89c3042a26fa183c33f139226cc4d284d7060e1f843f185290fcd0cfe477851111fa0cfc20b89b90b1e26d219fc33f0672163c4d344d7935a272419e89bc895f03ac0d8849596ee105417e8a96891b22bc27688b2882f151442d84ed10cd10565758a9681d706c40208a971252212c0f480a301d604c409582c104bb0dfc15240eb83620ea454b892910962bfc02081e901460e0c24680ab014e06e45fe84d71092015426c84d306fe03ac152841718fe125409b84a50606105412e84af0d6a244c4dc833d0fd524a60d88a9700821cec1bf8a051959212e2c382de909306c40208c990a9a2fcc57f8a970a2e0dfc4948a5485bf0a7c17e82de8fdb20d42d188308fd7273c4ec89c713ae26e42a3859d10d11e4642485a910950cfe19f833b067a26d219fc9c1067e26da36ac15518091ad624c87910fda1f0422188e8895f27544e789a3139a26c44c7859d083a0c1c3f5448d958232aa20bc567057b105c15e425d891a275c4e889bb04ba276a20ac9c5136e271c12e89ca857b105401540eb86fe03ac01541dd8a960cf415e41d7836229845fa804117fa07740eb440585ea1bc21b0cc6f10350d7e252846b09290b5e2cb859516ed0b265398a750b1e23f215ec85309f2219a145ca65152a2a4412ec5471189043e1ee854707ed03d607a873b051503d607a812b021e285a07acaa3151a267407a8131142e0bf40bb8a3903722bfc52c8a7d0a3a0cf4506898d02ba00d411e89ea821f06c415e8a9515460cec0bb8a39096a2a34257839307522ad455585111572030412e8405093e29640d180650c0617fc31c812113ba0b2408780050016004c2e9835f07b20f045ff8aac81eb2a8c54a82d7142e0cec0bb8a8d056228e425a899d095e0e4c1d48ab515562ae4060803b093e10740d186030bc618e407a801306c112be0d8804100ba32bc04e809f053e2eb457e858719d10b5e54a8a8d056204945fb812b13ba267455c80d50daa17a458480f507522aaa145ca8d16020a2c50b812b15d50a2e58082d7147206c45308a95151a0a2c2578aea851701ac034828b13ee263453e81590cd60cfc35a44af8b0e12bc5c88c7e83bb06c40208bfd0a3e0772130c0cf05210976130825d149e101452c48e5894e063425040d183560342462c8a111ca231422088b2933f267c0bd81750302277a4cfc99f02e605f44d4499f9342267a46fc8e711bd2fee1f38ca097d701b45fd4a9f8866228a508c3d901822fac34a498b83220c3c36c446f88e211bc43a4703953e262c50987310e0601cc44c449b8936284424c8a12995f32cc02e4c7f807e331a24dc49b14252b7e0e38ade98b7010c1bc46a987ba1aa2485c06504aa175a39ac7350fa923f647e890a98af157c2b184da98330f9c113495785ea255a3f4c78f0fd12fde0658b5c944f005c65f46e9816e289a372c6e908921b925f4c4a90999140627c8501100526ae08f84a688b7215c2d18852861705041ff845b06151f3666e82730f991ed63db85a10f69244e489812913551e762d0879c944f0f141ec84028ea7289c3a947bb853612ea3a1c2e716ea1d0a3b8c8070f1e22323a1c7430ee2206c17487ba8e2f098412e8a328e2b1c5438b419581ca06520a8c15108d5040e07c810300552d6608a8bf691c305cc4704a9d82e62a7259dc03318ad025e032809694d30f745ac487983fa21e23ccc0cd0f3128e60208b5e93db01bc65749958162327a0c3c165030d2556030895484df0ac4137487984f22fa2438c2a918b511ce438887908e621da486c99518551dd6063899a8cd329a43348774920f101c57284650299240606389ec91c302cc66c48a382f632ea42cc3df0786127459288a30d251f4611e8cbc83c311840f0427184e2142c5d147cd8aba2cea3c4c27303dd1e160828bb08f0315ec51c46a38d460eaa215c10306d610aa3bfc363084d0bde17d88e085e3295c4c1823d14cd0a1611b85270a520a1442c42ed85da1d9c3c482f10e950bb617687b305ee1f42176c2e905da219a39ac8fd0e6a149c2948c190efd1cd639a87810a5a0bb43e6473598321e1211bc2370e6923f647e89010a5a241a47ec5270a5223f23eacc7f0fa9242e482890d0a4a242a678c2fd195a040457546f3905203bc3794cef8372317e0f782730629234662f82b88e37234438d4ced8952339259cc4071762109c026834506e924765758b8d02022d7a01cc03906ba2ce403b430186022dd2248c197092507de0fb891c82db09dc0cc816d0666052425384908d7b05d40cf44df89be1af20a8c14b02a2064c2324ceb80e208f44b84ce99722) (ReplayFast.packedGroup 6 0x2072087c0c3021d121605887d088930f6c22441a1818206820a7c191029d117e24281a684c309a4130419585b20652188c31108bd12461ec8918891b0be427b448380a6235223ec2590d5111c605f87f088d705e4278444982f211f21e9c0c707a506860bc81a0888b2a6463b41e783ce112422286f6852f1a8434f84ab07fa0a5c291445d809a0de2210c51717b9028605180a0870f20b42108820852b0e1c5ed424f849e0a5221fc12b094d10f629388f0885710a43bf8102883f1c4c38c436b86d60d8c1524413965230c2203c2fb05e61eda025c04b00550fbe2d685a10f6d0e1e28b8406870b04146604127824e2ed21bfc10317610dee2d3887486df079416e405980b22f6a172c4ff09da236c22488ae855713fc45040598a2e01620f3c6fd0df107362d68c1282a31b0450683aa826b00a400e81da80b3016427c85a109da23c2093c40902a2037423541098212073202cc05907de0dbc5028383024e0aac0cc841303320dec50281e70a9a161c1c084db17ca1fcc2b084b309620eac2158b59020604d20f3c587140a079c1c284da824f0fbc02c836f0706281415581270a6214cc172819706fd049e09381e70a9a0dec04d853a86f728140f3837b05c90dfe1bf8a9b0bf215942158ab685571284155405987de0dbc1c1841f00b20e1c0cc8a05087a104e2988412887b0e1c0cc8381140a0b940f3843c870f0bf414f8587070e0b72155c58b09f216aa02cc05907de0e0c54d836f00b2079c1bd836f07de0e0c02c81e7083e2814172809b0ca9016620f836f07de0e0c502838100b2066415584138a660b92155c41f00b206641b783ef07020e0c502854d04d20b9202cc36f07de0e0420f83830b162814093853305ca065c0c685f905560dfc55b8059185e2ca41d5892702690b9624981ab815a06ac25341278702161c26d8c57111e104c1728127094d10f62c38a0509b612cc2588cf0870f07941bf8386883f162c62c441796b60b7220ac58b18e1104e2c3849105c90cae16e82e106562e1a208c3af101d101e2d085ad09f2215a1f7c5ad0a010e1e5028cf0870b12cc2b084b1020610a21bdc09f0ca90dce661842886df13e42d48b3c86bf0a7c36382fd0a7e0afa19fc33711250cee2d08b34867311cc238847510e50cde2d085ad10190cce0828bb4865b14d429b80ac860f0c1c3d0830718ca1f5a183c7e9063e1e3c3dc42f7809e2b020b0c16108b90bc60828bae85db0bb417883c5078625e2178ca85079225ea176c97d15160f1c5434251852609420e6c1cd15810b5e330862c85170ff414542c98336058a15dc51b0a1e22fa073c0e710fd0a2e254857909b90a2620f8abc850b16543d040e781ce1a1a133c35b0ff9053e188814e848f10f42c383908487041c1078ba4847701cc123423789c62442107c565085107c62c9855d085107ae06c8455028907a6083842e83bb19fc5768cd10659075e0bc819e83a707ec48b41c18ace0c4c0e041bd8b26156c26241bb81962bdc21741b18aba2ea20a1c03f00b903e62828a5c81eb01ac60e40e78c2e090a02fc04307520d1402f805d013e04bc07e838880bf0d141d4804300be050c07381e500ba026408a802a81cf010c1d4834500be03d407c8389024202a4073842881f30ea402f814300860e1c07c414387520d141c6838b087a10dc055811b15e207c202fc3a900860d14020805f0f32050c55f838d114a0e2c1bd869d0b9e02ac05481f1004a06ec0de8c79120e14342038ae5174e10fc19a8581062e2ec40958105090606c41b784e503a61f54334873514c6083a0e9c9ef15262a0454a88830b3a1fd20d8cb191742147c0d881d303ae1cbc2d0873083af25dc4c082f111ce23f446c84eb0ee1074e13689fd0e2233ac4b8823b12c506c63ea86690e861cd410782ed08e20fbc55941438752010c3ee80f9868a03d426c8389080e03f407c8af1140a00aa07ecbb101eb0ddc075c51d06e5017e02183a900ba0d141d480430132027c55b838b07120794269825c808301040d8805f00ba32bc04e8afd0b0e026454b829f172233c202fc0eb025e04ac02f810d00a60e4c0d882d7050a099c5bb8bf503d6298453f81d7014e02ac12987cd161a2a5c08280f701fa0aec571814b10922d2c286835f092603d439b8ba103a60f04477814303d2284c24d88c503ba2ac20f4c8fd0b52237a0a1cab5155a285c55d849d142103d6075812f050a2ddc02f810d036207ac3e683a914c22c3454b80f7014e075c07e814b05762b8c5a580ab02560d7c2498a7f17ea1434424899f014601040158341020a099c12982d70726255411b80f503d20ccc10a8a831306295c4f88a090166050a0f4c1e90512297c4fe854311bd0a2647e82c90b1e0f742a18a7114a629bc19f891881eb017c075812b025e0b5c14281b104ce298453f81eb04a60ea45bb810d161a2a5c08280fd05762b8c07b80a703ae052c4248bf5169614343e680ab06be255411b83d5092603d44c487030516231453c84990f22239c17b4237821a267c029823903a623bc183898911fa0a2c1448a6b14ee280411b833b0dc90a261ee854701860bec144433394da27a45338a03147625d20f4c8fd03d2151420b848d08860ce2183caa3152a285c4fb8a3b13190a16020828516be146c02080eb03622a5c07b812f05ae2c5c18385a3066e)) (q (ReplayFast.packedGroup 6 0x6ec1018bc3096a04d45c584a0840705441738b8c82a3165400b81510d760bd436741518b2a30b45e18b2902a206ee28d802082a3005c2ca8405178612d40ec81c9041a00840dd82f90a32054417d8073042a080c10c896112be243c5a18b4d00b62d4217cc20d039210143fb85a706ae30543b4851905f60d6c17c4357896a07642538507191a149c17d41bb8b2a1fdc0dd84fb072d06ee01080170b2a08340e484050fee169c1cb81bb182a1da41ac82f9987a13020ddc5950fee0e5c5e184b503b2146417d84db06ae01cc1e689670746129c0dd890e841b0bd439342078392071c38641f585ea21320e9c1f508e6074c48a41f5840e07d4106892082d705ac29a42c9919220ca0edc89f06b622da010c59517b9005e20a801700420b2425a81db19c60be220ac4b5088a10542a8cbad13fe09cc6718ac715f911162c584450a8b14645ee453f8ad615ba222c0590b16111420a866b06a6070c2d085ad182a207441a835b190a2b6a222c2e7041e30c416484b5165207641a9422f845e3312118c1470462111229bc6330d29141e1b384f886a713941a981cc88eb11d428343538b420d4c1738533171a162c3fb453586b6108a1a9c3530b5a12521a9c35319c614ca1a9c53300b2162c2d08535181616b45ee8c250a361ca429b899312a203b43428645176a0d4c619850f075e2c7a29bc58b06aa0cc229ac53300b216842c58c0b0b5a3054379835b03922642298c58b0a610cc65de8331185d14ce2c581630a63143c5ee4527839601cc4b442c589520b12258c2eb0961148e17484b0836306c42c94491818224ba1b0c34309210bee17d8360837704ac0dd450d853618743c045098cda2542280c35b098113e65de833089ef1e240ff40d180b60342137c26f0edd01e605b807885f70bec63642f985f60be435c42898b4216b414444f18de61daa276c0ab15e9048e077812316c113ae09e813903120472273c2690525139628b8bda857b2254039872c84a3060c48640a3857a2042036c06d00d20264051825089bb026c50744db991a129a26cc131094d135e07b81010055093e023824e88bb0d54566444180e60ebc62042c58af6078c2718c9b08ed0a8e22e8a1d058907b60f68b77054505be38086fb08821bfa0a9c16f02a63202269c5b111f113161f486a289770d6c20741538092054a259cc67182908d6053823506350c8619083250f3511665d18335862a0c6c19a44438b4e211221ec5a30b6220321d3ca071111054e0b780870136054a1cfc0ab18690c9e3e084e7064e1e4c3ed439b90ba169c48241a794b6069a1cbc5a110150dc60e68c52841f0414107433b910a169c40142c18b62169c448420f841e0b02109c525087903e607c84590d7e084c221429786760a5c1d3839b0742251219dc29706760e741ca894c867725241d18aa685ef0dc45138b19020e090c17b8428852f0a5c19d83970732253a19dc94b073e2aba14bcaa9154a0e944a3423f867621ea100c399148507f60598b0e83f7286c4b5823f146503e607c81fb03fa0a5a07cc20114a203e45334201840212ca25ccb9115a233a2239c213041a080450c4339867211cc237887c896724cc49b85051255116651886b3146d110e48f892487df02e40d143cb87960fbc1d2839712710fbe49f839915110f2e547893d073e2a1a198c427094223941984387979a20ac510416387de30045ed851917b616b40b18c3108862ca41c38785052a145c1e5444397b616b416482950a2e162c2d087d509891046256852d0a110f2e2d0858b182a215c612881d186633541ad83ff075e19f434288f715c219141e58c7a870f2ffc5cc426786ae099a164c58b056b146c5ee41638b5a058a14bc93b12821414496416397b6145c0b142898592300a0b1c1630b42101a0b1c1cd056a058c2b882950b520a5c0b182b5082216842b8829518060e1c255867f0c56339428c880f08860a22208c5a90ae20a5428d8297904a20c42698443052d0e1e35085910593110c41a42b582c630c417981cd020a15c421785a106aa0a542c586c90cfa1a0c57086a50b222da4082833319b610a41fd84a108da30cc15a841108b10ad6619825b1039058e2c5828f02c6104c16487610dd6208415a80ef0c4619641c342c9852a162c616829909750ad63b086eb16c220820b1c58b051e15c414a858b02c60cdc15a84b3088e16443508aed097203b416484d9039912e62c584dc856b16a42b884ed056a03b4214842f07f60d5427842b589da15c426b82b50972146c42944b9895612e43e18558856b15c434386830c4a1a9415a44d78ae2186c34f82b5856a1644223875a82c7104c6188571052a162c2728163085210bc1fd835509e20b2614c8c2c82c703b416486eb0e46135c25384db0c46066c1b385fd02c601cc40942c981da13ac26d86850d0e0d9c2fe8625056a1b743858757094e01cc16444e58b5215c42728429085e0fec1aa84ed09e307342558acc89db0a6428d876689cb162c07684e5039a13ae364835509b51396343862509bb0ad461644db894e04ac1d544d9895619fc34c86c907f61ada26bc2b50ec1134e2c8844319ad13162d0858b185a0734516872889671d6c3908a2d105912c60e48c4a85670acc2a88590857f0a9415f44af83c61d8a24dcb0103722ff2144c1c70e3e0a2438e44958b42) (ReplayFast.packedGroup 6 0x265c525803f012a172c2e685eb0c7e1814451844d0d7a278c20c81551736303a04ac02b0abe290c59f8b9502aa056411c823d13c628cc1888b6a800710c45218003012a0f64520843b148a26bc06882db04e228f41a2802b0aa2026402183a9055e0c1a138c09f013a026413889f917c60692187c1c1146509c64918a43093e07f42de85c30bce181434088a31812034c36a89e283fb248c2a8899504e103465218003087626bc52283dd149629242188551061e248c0fe82d913f217bc24f866508a201641a54003948a000c068830f805602640218345055e2adc58140d1800600ac491830f01a226ba187ca4303fa27e424f80af02ea0b642f785eb0ca2180c5b28bba85b307f44fc8431005628a445182c7179e278a0fec4310056154404f809b013a2d244b589950b7a179c0fe89af1146278c1878b1483fb00ac068c2d91665000e04f809d013228f4001896b01a227e40658be3146a095c02581810799012e491805100c2154405785d30095034651e8a450646248c0668a35067a095c0bb800312d61544521849f00c207f436580d10d890c8e0bb800312d60184218802b0aa2290c0578051005a291424f8457199e16f42e185e70ba6181438b832311c2302408989e302aa26bc18988a88007154452180af018a03240638923146a27e419e8177148a115c00180ba88af127c5a943cd887626ba05dc05102ee11c405d402b879a00ac138c96b01920692015c099013e00ac04e827113f22f8c51a83cd042d10d61ec8a4084e30f34491802d148a00ac2a88a43093e333c2df85c30b8a1724302865111c2278c21a8a3f08ae0f041e2827088af154452180af0136278403b83f1132e0f642934435879a248c522802d0aa2333c2e286510b7e1724521849f0056026c1e48b3f0412278429a441588e6265a1e6ca450056154452180af01360314065896b13f2127c1e68a3f079210540aa815d02b2265c4f184730ef21086520845507b214dc5924415818a25ac52183cd147e0f2452280cb13f2127c2a880af167e17342e886050ca20fc404a8a0a879b033451a802b0aa2290c04f8345075222941c48435149213542a5854d10110da63bc89e284f7278c138ccb71481053e1ee83688057290c523802b01c3126452240b5823e26ba03fc5510799012e2de89948057291c2b3802b14820d34025896b018a032451a825904aa292c5198bfb00fe09c40e9404b948e290c1ed85510096172c2e885c10ca2156c51a80cd0841012e5238567005629041a68099029e248c06680cb146a27e412c8255149628cc5fd850b07820efc05a89e11436265c07081b30095053e0158a4104f628d4067814e84f70d3412c8255149628cc5fd83c104f619ea0a7c02b1482024c52183db0aa202bc4fc814f0b7a170c2e2866f0c0a19441f883f70782122c22a847908f610c42958b4b149613545228463194a05644f1414f8aa22652015ca4307b61544273864b0c92170432085c9005628d406480cd084225aa015ca4304ae096412a8a3d149628cc2b5896b078a02d450d81b3029e28fc02788791246032c015841513f1053e5928b3f08aa115c0aa814f13c500ae04f8099068a0ea4015838b0b0a13445ec456b818a085e49182171491139e2a88a43015e0fc41e2896b0192139c51a45679486291c1ed800d12d6031406480c7146a156c49189f914861544057856180a2192c32385c108d6000c02b455b8aa2139c521400d9486291c1ed8551015e018400689af00a6060c2e985dd0c8e18c41f883c1078a2904245845508f2121e2198a44801b027c04e8099001a27e40658b2d090d139e3ec8a48890f248c43c8a34801b01845218a4707b6154404e84870862139c319846b00a200040068923019a28d42ad8a41078a01e41d98239048208f42818a1b174628ca2adc0511246016c56744e78aa2290c05785bd0c8e0fc41e483c5147e290456783a9193e248a243ca4702f2018452183db0aa202bc2ad85d3090e191c22a83f107820f14273455b83361544028892300b612943694551948629141d0c3a1149114d64cb852788e62902273c48b148113060ae8b11192d11ce0aa815913c60374309444593ea02d411c823d143609c4519443996ae28f2210c995124510564f089968177191c2ff80bb093e068c1438bba881b22e423b4405802e0ae20a8c2a102a10f362e08994872f1184654437b80ca2df20b6c99902d90da62a183f286bf18042f986030bd60364451814508620d5e22a81d4843b078c1748c550502087219ac2c300b90bee274828303c6087462a42f986f61ffa167c57f176d0a3e59984e683cf005c147416f83ce05ba0dbc567036e03a457742198ea61daa0e9c1d30bed054e5da8429085e10340a942158b4a217a108c1cb16fd08362718be8841710e421a81b684130f641e18692840700cc02b8b2b017227ea053c0a701360a4a0ddc1bb145629ac1048942837706ec4988211144506ee1058217123506e60dc833504e62ff20a8c33504d22ff207bc10506d1028e6308ce2802f028c00b859506e1028e2ca8420804314a447a40178042005c2ca82ce8043054425a855102a2165400b82e70376080c575835f01da03dc0808105171a00a40e180a3106e0084287851902d7305458f816b1871080e0dd8bc302a20a7c25a82e715d624744d58c468377)))) (q (q (q (ReplayFast.packedGroup 6 0x1d6451818713c5019624f849913f2291c1f48ac480b70e4c5228a430832000450280ff00b62bcc3a3896b06fa040c03286630b86265449183a918cd0196218844d089e12641a9820b148d016e2cc80ff14922914521805b07562ef409589f9093e019403a8513077d01d61ea85210e6d01965d0848b05da0a5444b405b81fe29241c98a4300020d9c212836313360ea44b58923016e26542e2865100b62d2c1f58a4114960f140a7405b8726248c4ca85c30cc628142158a4508320e04438805b148e12642c6845280b72eac1d3404b959e290201fcb2b07860d0c31b85be8073228c4f1403784d60f9c5b1402b816e07e403b400d87ba0f6c5258c89148d001e1e4803880070f141f84001800625ac0628923019228d40008a47000e27e45218551015e00ac519800d0496074a015c05102f212741ed806504aa025c2488605050e068a006c00312d603144918051019228d40008a47000e27e40bc8a43093a0f6c01585630abe1594057809d037e08cc0e0830d13c628f40318c2680070004523800713f205e4521849d07b61544057800d07e21934302819f006e265c00389f90006026c0aa815906d1003652183c9001a28fa01bca430002291c00389f9093a0f6c2a880af006a057403c8a3f001a186403b400d8006290c04f83c1078a089c52040078196033c0d24003800200ac2b2845508ce000c0aa8a430002291c1ed802b013603a44c5814b147a0c4c0c28a33000e25ac06280c9018e248c51a89f9012e127419e860507dd001e015800302aa262c51e80e90136052c1898a330002291c0c28a4307b602bc0038a35019a248c028807f0fbd001e015800302aa03a404d814b062628cc4c58a3d0e2e00045238185148602bc13c823d000e248c06589f9093a00fc56140079486000452383db0056158c2af8565015e0154028802d0dd2100c0e98a41079206dc51f40039486000452380e1000625ac000800701260032003c0af148615440008a4707b6000c4b5800713f2032c49180cf146a00dc0158479086201ec4d78195147a095c0254037805a19c433a85c90c9a01d414183f6800f290c0008a4707b600ac057849d02f2016c51e8037135e001c03dc001090e291a03cc3c90c322cfa02dc001148e05e4521849d000625ac057819f007f00045238179148612741ed8551015e17fc303866f0ca211ec34883f10b3a15041e28a4b0a7a290428587170019000e5218001148e0f6c01580af018a03240638923146a27e4028849d000600dc51e833d04ae06842ff8881094a1b3201bc179032a10c4003c4790c62181c0cf40039486000452380c713f2127406280af135e1af430185c103f900060158551148602bc00181b513f2085c0008a3f000e248c10180330b7a16fc2e185f10b92181402d89e3006e2cfc0ce819f12d6125c06484dd146a115419e8145147a036409e40378006211c01f896b036a27e402d89e302ae265c022802b01be000451f80070aa2248c10185bd0c6600dc521809908aa2c94520834d054a2ef44e9405b800228fc2a881b5000e248c10185bd0c6600dc0158a43013603a40a68c0501a100fe0008a3f0aa206d40038923040616f4319803713f200ac521809b02b2049c4f18a4101d2053422a8b24800f00dc00081b513f200ac04d80c512d6001c0ac815d13c6265c0748b9b029a00fc5de810a800f000451f8a43018a25ac01b802b000606d44fc8217167e171c2f88007032a262c42389af03d6278a003c0cd006e06d42a8805b000d00de0008a3f0056000c0da89f9042e154452180af02aa00dc03c89e302aa000451f802b000606d44fc82170aa2290c0578923040600cc5c285bd0b8606744b585f10c0a03240cf8a35092e0cf426e8a3d08aa06540a280d9135d01e60aa8001147e00ac00181b513f2085c2b1855f0aca154452180af013a01e4491805104062e142e0896b019201ec03e8a3503821a345198a4107b2242a03cc155000228fc0158003036a27e410b8551148602bc01bc0cd018a28d44b583c9167e17342e886050ca229a4525816d087100060008a44800f28d44fc86e3147900060728923018a25ac0668a350056000c0da89f9042e154452180af0136127c01b815502b2049c4f18a41012a1b641ec8079060a0c4c00080070bb628ca01bc0e5124606041a280368303290c0da89f90056000c10b8a0b0c02172424f80e5124603144b580cd146a02bc5ce807703020f141a38a40842f05dc0ba8a3d027b06544d74037818a25ac015855f0aca026401b80351436265c06f8ae881cb06d402a80e50275049e0ae8414823b2a744f140e580aa06d409e802b0006026c072811d053e0aa41538195147a06d44fc8a430da22914520806707b2085c0aa8927024e211a10bc1771486282c05d8603146a01fc064896a836b026404f809d17c628d40658216830300ac04e80990472090411e8a1b146606d402782af0465034622a8270812b00ac2b1855f0aca027411c823d061d000e0158a430862000c51f809512462cac2de85c30b8a179c31986050ca210ec52289af05b2228c51e89e3192a0604074899701a227e4183c18708aa1184138cb251481034624f8c09041205546028a40812b000c51f84310056154452180af0136033406280cb146a25ac4fc8061079210ec52289af093e014c0ba84c108fa) (ReplayFast.packedGroup 6 0x1ec52180010e8e29140018497017a0e8c04c4075879e29041ec83930752248c52480bd0132191c2e9825301261d4200fc0db135e03744f1817b00c6014c00f8345148a000c24b8001013a0e4c1d489231492290c058899500ea16f40ac85e713f22a7c4518a47086206341f48b93015a292c1298b7a813b036c4d780dd13c605ec0698a450006125c04a81110bd617b430185c311c227e40958923132a0e8c521409b80f6000c24b807d16561aac349409987820f3c21a83f080f7000c03d84a680ef02c44ca80770b86291c30281d6812f28cc2428a3480f706a400140799486248c1d18a4480eb05ec01680b1074a016c4ca83c1078a16f42e28a410be2194465c8455044e30641eb8a4b0a860fda02dc99501622e0a004c82f09c620b2002c2530159000e5218a450006127c4fc811f140a26bc03d8a4300b628fc0018a45093e27e40048079148e0fa400284311755002600683a90349000e02d8a3f148601ec001811f135e00241ec8a41075201bc00681a4801301e45238003001210c41f48baa8013000c002c079148e063402d8a3f148601ec00083a907d2248c50280bd015a094c4ac807513c5000e02d8a3f00f60ea452189f9018201e4523805b147e291403d839312460014004896b132a01dc09d85c5032e19442398a4107b2000a004c0c1000201a4041874707820f3c520806707b20fc432586490b82190466780310012286c1d98b1b04961afc51a8b79017628f2002c923148627e403c8a4700b628fc03d839302aa01dc4b58005027501de060802d132a16fc2e185c90c0a01dc5ea88e1078209ea002c155124601e45238a45148601ec1c9816913c605cc50586030c0217042f98ccf000a051422a8ad480f32914521807b072612641ed807902aa025c4d78121124602f404c89f9194a180c30385c10ca2265401883f112d6286c1e0824f0349026605a809780f2055452183db148a126403d8393030610cc04b89230132179c04d811113f200145e9409780b628fc1d4807a80f3290c1ed8a45093201ec03c89f9023e26bc04d8097013310cc1c980991491026e21981830bce19bc54f847913c611540c34099817a0f6c24c86470cba0fdc27f845080f3016c51f807b00f2066c1d4813a80f305e452180c107b6291424c805b147e01ec1c980010242248c02880790d220fc42a083c1133625ac030802d132a115c2de846b04a609fc1498a3480f305e4060864b0c9a15842e08605132a00c41f7896b04fa286c58d8a3480b72914521807b0726016c523849907b6026c4fc8079135e04844918b2b167617140aa865100fa1a4a03cc17901820f6c24c84330132112423c845500f2278c06c8a9f0d5e17bc0aa865100fa0fc203cc0dd00f201f40a683f10322192c2418a3d0bd60ca4089407982aa05a403c896a8133030433a86310c9a181c1f880990d79026e521805b148e0f6c5228499023e26bc219809b0306278c0c3845508f204ac33989230b822caa04dc05b148e2914521811f135e2a7c2f685c31656025e095892280b7016c4fc812b00b627e408f89af1486248c59585bd0bce18cc18389e3114610c404b405b80b626bc0cb83e91701016e5218a45093e030403d8393013a01f402d89e301ba064c60284210299016e521809d00fa01ec522849f01820e4c02d809b0862228c2f786510cca0e0c1fc845114921504172409b815e290c522849f11c225ac09f80c112fe027403e807b0136248c086839300b6031c32583f107f20f741ec854114962904524899916960aac16d80c50b2e1f1a063c09d015e290c522849f11c225ac09f80c112fe026c49185eb16260fa40e880c5949200043a38a3d063e0cf451a8b1b19a6286c28e8319096e1fba057ca43013a01f403d809b1246291424f80c10726181c32883f107f20f741ec854114962904524854b146a029c4f6409d82ea290c5228155141618042e48b3f12d605a41af89e2813704340cd88868133055403e4093965e07da03ec00107820f243a3896a80f701ec51f8a4500fa248c1ce823f00f628fc000809316ea290c0a1809783aa11544918b2b0b7a18cc5928a4107ca2eac50384928127291c5ba8a4500f628fc04b809313f1025e095811f124626bc1ce843305f1024e03d8a3f159e29040498923073a0ce422a88591485024e03d8a3f024226bc5218433072a0be203fca0b148501ee02d804d809a0d241a280ea80eb05940d6405b81da10645218a4500b601ec4d7805d00fe248c05e8075068a024c08280ff02761db437a819b012a113432e86630bce170c45189950062187c0af4095886210cc1c483e9148d024e03a8345084a290c03f8923017a291402d807b135e017424f849913f2291c1f488a507121614218809313c6228c2f685c3132a00c44b58a1b00d2082c1bf4093809a01ac0b280dd05c62daa03ac07f1246290c522805b00f626bc02e8419147e2ef459585bd0bce012c24f806513f210c403a404b9656171432885c30cc611341048431009501fe02d807d8002050a02ec001072a0e8c51f8923009a017203dca45148601ec1d18121124501ee5228a4300b601fc523849901fe048403e892300f62b3a03fcb97177a2b5203eca41148e2e9c43b8c29190d01ee5228a4307461064218843b148e1264226811f0cba18fc4fc866f0c0605e422485a707dd)) (q (ReplayFast.packedGroup 6 0x360078a47075a0034521401380c626ba007c00f000e0f444b5400f87ca000c4cb800513c6035c003896b148a000400a8a3f001e02240438a0d02aa007449186a7164e0ee42ef809108aa2d12007c003132e005451f83e5000a278c003896b148a000411c800f003a00f402383b918fa248c50d84550a060e7454e89f917c2094c1168a33035e08a430885c10025003e00a8a3f07ca000c4cb800513c6035c003896b148a000404281550d4e177c2f8802b13f214541de8455028a02440bd85e1001d00ae0018997148a00144f180d702e62c2c5214015800e25ac0008bf10a2a32c2009cb2b1485003e4d7812512450016003896b07a200143468a46800b290c003896b148a0eb400189970932003400a803502ce27e40bc834d0182067c30186070bd6194465389af031e001451f83cf00f61a44015801307750016060849902f2067c30386510c06178c2ff806f075a000c4cb8001072a1a9c348800b001e00ac002846a806b0054003896b075a290c0068a45093211b4001899717420f3c51f842f083a128437c4015800e25ac1d68a43001a00f4522849907b601bc0018997000205545d083c1079e28fc01d841d072a00541f8864b0bd618e431f8ca706ba114c4d783410a660f8c4548247156e0caa00aca43148a001c4b58155075a00345d083cf147e0e54001899700760f0439b849907b604fc047808d0182030c4fc8a35024a092458d89af1466286c21981af04a200540b0400d924602f400640138a2a2832003c003132e001c01a89f8800f0eb402d8013148e248c522800300ba278c003815501c604e202ec34d0162000c4cb815b164e017403d8a3e80b7010c51f83e3148a000c4cb8a43000e0f240ad89e3024a26bc02d8a470d1a144c3ca405b816e0f6c2198060806f000c4cb803582ba001a009c923016200365228a410006265c491802f14860e8c24c83db040a00ac0098a3f083a0032015ca4107ce029a009ca451486126449183a307b6000c4cb802f00ae171432883f10782089c22a8923148a290c1d18003132e00bc02b85bd0bce329c4d780130b8a194424c83db009a2922009c003132e06240c7811d13f1001e04181a5010601e404180930472248c0038071009e000c4cb801301ae278c03580d5135e002c069802b148602dc01a800100b626541e083c50b8229041a38c45072e06cc5238a3307b601f44fc803704c2292c51e818506f501c60038043005601c4049c92300f21a3a009c003132e00d4003801300f6020c49189950b7e2c2407882b101e61064347823900b60f040158bff00e214440ef4071847201c400081d304ca07ea041c043000d01de1a389e50915018e09289f88027001c0018997006a290c5228a41078a004c491804380021e5a009c3a300b5001e5218a3f000e0e545224007948628fc0018997148a2cfc2e585e3016e10743538013000d00ae52180b70006265c01a8a45005628fc1ca841d167e001c2e58013171100ae52285411486000c4cb8035008629041e283d9074200aa021c345148a15045218003132e00d403d8063148e12641ed802b040a0f04491848b00860ea44f2406380f629145218003010627e424f807712460ea40318136810701ec1a2800100ba1e5c491405d80de000c4cb8035132a016c1e0848b072e115402e89e280fb000c4cb815d093a01da03dc39300022bdc03c406180c2000c4cb800101aa060c2db8c2b04a617a407a85c913c227e2031c43b159d0176001899702b6035c2de85bf0be217240a28003132e056c000817f02fa291c51e83e503162f9404b404b817e2d5a00fc001003e1e5c00f834500960e241f483d7159e29045218923017a000c4cb802f092e000452284a50746015c2e2865107e20f041e281a9133625aa025ca43124602f40018997005e125c000839300ae29242de85c30b8a28142f386050ca2012c02683d707ba02b4525826b03490136502800107ee1f642a18a3516aa292a025ca45092e000c4cb8039148e12946538189135d00e60018997032e06340c989af13f2278c0ab86bc80672cac3558208803f129c001801f027206a451f8a43148a000c4cb841d1492166414a80330a9222ca019c6fb0a32146c5d082bd12d5007e2538125147e290c52283950006265c20e8497124600361d5804a8007000c00689ab135d003652180631246003406e89e3003e28fc04d8b2b07ba16f452585e7172610c4451400d801a129c001400d803e28fc03d8001148601f40958923001a25ac04185210e8d00c60198cce805b073c085401f948a01ec0018497068a007c49183a9025601340908419135e025452184a500ba113417c865d08be11fc2f387790071007e521803112d600b400f8345148a000c24b83a3132a1714328800d07820f14520806f07c6122c5ff8093040a150404e80a79496150c524409d892e000452487d9146a09ac05380ac812700041ed83dd148e292c23f8481065a0e42006ca45074626542e286510b8618142df85c9016201ec001849707e20f6c1ee83d9148e292c5208c0500de11144f18a3511c200344fc4031948a01ec5218063124602f41d180930c9617040188a1b16360692031c43f0005007e1a28a4500f6000c24b800101a6036c06e89af13c6014c031817b003e25ac3a38a4300ea025408885ef0ca2024c57b89228127) (ReplayFast.packedGroup 6 0x203dc77718662db445d83fd0b2a164c3e2857f046e233a03cc5b3119501de21b8c4280eb09345cf407189c630da037cc9110fd01ae5ae8334801f003c045406985a20b4a033c3030b31019615081b880c7016400b85910566153c35840618a3601765b68bdc80b70c0415a4057845e0202029c1ef01560b52028c3e9159501362848c8a80972afc5f68c5e8093130c0ec4047871a0a5a022c5a7105d010e02185ad0d85010e0b182890b16111c0218333020a19ac17e82f1085210bc62e81c307f60d542d0833701ee336c2d68b1f186630ec0e6881d0fce05042074043888e058c00b828918620a542c585a1066e141c2d68b1f17ba30b4198881d0a2e2ca42508355039a0d4c23686c9038619f46248ae101da096c5da8c328077078c01d403f80aa087a01ec4a90962072427186b08077138c14081c7081900060f6800080730724649402d805a0afa01bc2eb05f500d600b81288067005c20340318b4e1e82017c5a3101100ae3d585a70f91007e2718477178a104200ac1c9050e08840ee860880272c7c61c83af18650046627889e801f01140238cc0801b2b7c39981c50ef9002e00b8b46800f169c3c540058b621f4a001c2e70b32079a000c00113f2001c1e0800f147e0034521800514820f144b58775068a012400589230726000c4cb802f017a015c2df8b0902aa24044f180d701e610641e98378800f002c491800d0726000c4cb802f148602f402b85c50ca2001452083d91492291400089f907e20fcc24c8a47031a001a007ca45001a0e4c00189970016248c01780051482107401f8a42801b002c491800f147e08040078a3f000a290402d800d0006003c4cb8a3f148a10740058139022e04640028a410022291c1ef8343124600bc00089f906ba18d431e86330b8a0ec450f899508aa278c3c3896a802300340058010801b290c0028a41001e28fc005892307322cac01985bd0b7e125c319800d164a11bc5234011800610ec09c400f9486292400189970016248c017800113f2001452083d9017a0e9402b85c50ca2003c4d78189172e01340708a46801f002c001810d0271002e0218a45148600145208003132e28fc01d8343072a0f0c20e835d0bea18ec22a866314920a54229844f092e10c40324001806e25ac0098a3f0002002c1e08049010e00441a2851f06e9002e01b896b0022002c028800e8017002c521849d0182001452083df02f2019c00a846b0b7217fc5b24015806e25ac0098a3f009200440058a43093a03040028a4107be05e4001801f1496096412f8a35146600544f9854102aa0fd434b819e803f0d1407e8c62802b094c01b896b0002097c51982490521004e008803712d6002c521849d000a2904019800e8023002c521849d0182001452083df0006265c1c98011147e00ec1a183c307e2192c31c8ca3148900461c9803712d6002c521849d02f2001452080670006265c00083a912460144008807502aa266a008c02f199e2c84604400b800a290400583d91485002e523819b003e00445258013147a05dc5228a47000a29040338003132e00040058923005e02e4667802b0b861c5c3028beb007a00e2005c0111496004c51e8a470336000c0008031001600d438b805d17d5002e5228a47033600145208003132e014c00589af1486005451f841d0786012a02ec197026d00d6523801114960fb40098a3d02ee29140028a4100ce000c4cb80010ba617fc01b896b00d200d40ab89e3032602b41358a35067a068c01ec49f148500d60bb80051482019c2e985ff00fd00ae028802a8023291c0cd8011003f007c5214011802628f41318177000a29040338003132e00444918051005e02e4015cb05199d00460088a3f148e066c001801587520052008c013147a098c0bb8a45000a29040338003132e107401589230022014c00589af007a25ac01a804b00b70f0c521404b800a29041a18003132e00ec1ae86350c7618cc2f283b101e611540aa81571852278a01ec3c7126900460028a4100ce29140098a3d02ee098c01589230006265c008803512d602cc1e38ccd0ba900d61c985b4802329140098a3d002200c60608a4280230014520806702ee098c01589230686000c4cb841d0076175c2ea83e10bc618e430785ff06ba0f041e3896b007a2e8450681550472012c3538a3500222f9c59b8a32805701441ce80b9160a00c2009ca45148e00145208003132e000452180370182127c4b5806916f2292c0098923005e00cc1d18ccf040a28fc2de85c50a8e01243068651146a02640438be7049e08e45198a1b035e2cda009c03712d62914521849f0182291c0cd801f000201a45bc8a4b0332001452083e9002602b45e8825304d228cc51a810f0a8e193c1b08677147e14bc1a283a9169d007e522800307260e5451f8015972e04da009c005000226640cc8bd10d7d003e2da8922801b19041ab8b24800f2814000854b0a8628d45648a4a800b000c003896b001a00f40028a3f079e0ea403b400580260554006800513c6003c523817f0006265c06b8a450d4e177c2f38ca7135e290c58580628027001c4b5800d007a003c523800513c629140018997000202141e7842f148628fc1ca8499083a004c2268453086210cc2c5801f135e05bc092815713f1004e001899701ae197c32e8b090bce1a9c65381570025))) (q (q (ReplayFast.packedGroup 6 0x15ec014401580060052030c003043501660018c6a808f011c00b404587560162009cbdd00c212d42878b1f0146000428c80910026011459c8c14808b02740508bd70d0a12ac62086590cfa2b846178b8f10860114236815b180d028e5dc8c2e813b018400b835506b212ca03fc4bf0cb6155461f4061985e02745ee8061182a2ee40008519012201fc27185bb0137143c58f40618f0a2f745dc8001014230b40578519014601846338383012e0d5404d82110d0e189415c82b70fee155c2d380a6814730541ff80a2815f03b45d88c1501de02b65948c3a814f12a4108867d0d0e313431284050f69028e287809481432f7428d81c7012d02761c1809a808b0ffc25d401d803a0112019c01d0065004e00e8012813700741cd4099803a076a04bc01d0e7d025600e816a812700741644091803a30e2047c01d0ed1023600e87e4811700744334089803a206a043c01d0e4d021600e886a810700743fc4081803a23a203dc01d0f1901e600e86f0805f138400b4021804200ba03bc409000101ae2d387ca80b30a5c00b401d89ca073403585150a66016400e86a10cfe01dc03d8353038601e203dc07b00d6146c28a8ae680f714cc00e86a10cfe016403d86570d9101f6216800080f714cc2c58c1500b20074350867f00f6070c28085ad00ee125203dc07708260d4a03cc62b180101de290806a80eb1194000404f98e6013a035c533003a1a8433f80590a6216b42d087290c5e2192031c2d70611017e2d387f6809f041c0f482430852054c17b836b021100ee387874f0ed600ec3c1401f83960ae2004c0031822017c004875b05fe1e9c167801f00590026027800916e6017e3618832801320b40e48003005a002441984df05321e9c00e86a10cfe01c2004c009005a20b40e4800300be0004035800301da2ed400580ef0dce06a42ca86430f4e0c9c28687da80bf00b44168063001601d4076842907f6017a03ac82d00120724001806b91a200b2031c02d07fe017e11b85950f4d016e5b9802c809f145c3f640458f1a0a6c3fc401589ea0052020c35509f100060208ce100021d7441f85950f5215f428b8b73107200f441d404386b2005a020c5a700f100060338ce1000220fa01fc4a919cd00c62d3800a80430084296852511f100be475821311d9008601088f2803f078c03e4017887a202428d802f002e007c38d4017867e005c17f8030805f00bc44585a71009007e001843d1012145c19d850f0076201c00b843d10120cfc17f802f0a2e0cec40687a1003e2012017c33f059e005e3aa803f101a005c19d8517005d00fe00b833b0a2e0b0200bc041101a00fc00b82e90f7100fe020880d058200fc25a80410e56010c3dc8c8b0c421a0c14c82b104de203428c850f10da223443f84ab091221bc1aa8b3905f231a41da40438b2a0cfa020c0410b4e1fec28c802e80830ac401f833f040e000c2d188090a1e169c403804109120a6414240418a1e201c25583c1096a0cfc1aa826716720be45b98bbd18ea11d4400403f8a3600fc160880c807f146c01740358b62002a019c1c711f500b602288c0801722ac40f851b0a2e208438f800b0eb2300c413802d104611dc343862518aa16543d2400b8a2e1c7c410802d104600cc00582c50f4900ce00185171806209c38f8821005a208c5b685950f4a128401f84c4805b2dcc60b40298006199a013c4af0e81008e00181e30af2312c3108689099d00765ed8059002e00742d6853f0b22143c021401d97b6145c2d685a110ae0074013882908960cdc1c1885f0952028c01140278a2e215c02c801700b62ec4633872901da0d544c987850ed500762d68059002e16842c8856d10be2f6c28b88570b160072011c58b185e2f7459485ad0a2e215c61684f10919007600e8c2d0392018a00ec3830015006e13a8283050e1ca2005c2ff0016224c19b800b853e002c1a284f30036008c00e802705fa0b7c17080a104e6135c0994027803a002c1a284f3053e046c08a84b9009e0b0a00ec00b003a006c1a284f3053e0bf408d8b41071a13b41b7402380360d14279829f00d6017c57d8416803b0d1400e801b068a13cc27682de803b0e2c1c481e513fd006e2a9834519e20d14012801b0aa60bf4335869b18ba00b41bb400b80160d441a7801d004e008c014829f002e0bf412e8387071e027c03583ca80170bf4279800b00d6027c1c583890066337c02089fe80670a7c5d9807705b9002e00b83ca800731445ee80030a2e002c17982ef002e0b9c628803300f6209c01a82a118ba2b4c24d81a70a1e040425084a70a362efc03a88630256116409a81e117fa054413b80f880f70b9c107403580160bcc628803300f6005c2c4832f1652145c28d84a70336146400582f305de215439381c7006a0ff420c86f1002e0b9c40d84db06b617ec039896501da261409a801918b613aa03dc00b05e631440198b2905de1f9400180170b121bc43c28bb9104e01ec185807f88da1282019cc51185d002e628800a806300c43dc400b80161684019800a80f7005c03d87a905ea1d14000c5a7000101ee17982ef18a220fa02bc057028d01e6420807919c2234c03d81f1130e166203dc841114e01ec03f88cc8003338446982ff0f8a020467088d30606165c46781e300010206177884080ff145c41e407b9866019c03d407d8606) (ReplayFast.packedGroup 6 0x231c48188f907fa08da01cc5b110ad007e28f801e804b003c45a84e91161007e00f801b000a0a64031803d038a0164310860b0072009402a8060804b007c031803d038a0094022403d8e7a13a439c402580be018c019800500f215a42af828d0532025430d86270072022c02481ff19de0094009403983c6021200fc063000a007c012c5b116ce00dc42f401f90d2240c10e873c800b017c002400180021bba009c5d906421d7a008c03d001f018c0078041094d003e040800f012210a2007c0110026020400780c300f2109c1b9842900fe157c1b186a3014a02a41cf805701722efa009c0c30026030c26280c3008d0066043845a801f017c0208039092e030c00783570049003e00c8063001e00e4197805d00ee028c21380ed06aa09b438a841f0066019400f803e80bb0064031800f00720cbc061826d064e1c5420f8401006615e4032801f03922c742d2805c8033030c03c855d00fa006421440398082030c25385af00c600e403a836307d601ec2a640398b5e018c28b8c230066007401c409d8b4a110a049c5a7005d01d645e807880a3017c3d9402f80be00bc29484c70f62143c3d9402f8066169c01785290ece14b42878764809b12f404a402f83c6169c0268051005e12a414c8573098e030c00484cd0d161a641fd840100e90146049804d09520a6429685290ae6027c04e80c30a320144665867d0156002c03c855d014d02ae67688170a2a1c72053c45d084d0146004840107fa0144005409f89c6013204ec8610a2a1c92049c04d053215cc04981cb0c42186c3418627178e13242cd808a809b14b429485a7009a214c044c50f10a101362d385290a5a145c28888608083022404084288033006402040038006013201dc003007500fe001803e80a7014c020404b8096010204dc00312b502660018122812f136402040958006312a049c003191502460978040811f04c4020408d80060ae2045c003059902260968040806b00d445a40878b4e134a042c85f0b62240a03acacf179201d2032c065043100460618010800b00143db400f8362003a041c1bd001d02065fc800e80ff160c007407d8afe003a03dc00f159602ac04f853a80f3164c007406f801e2db4262406789ea23c202dc00f16da016a02bc23100ad009603b8427004a01460078077084e0d8c0618b7300a2004e5a58012804b030c5b88024807316bc28b88d70142003c2d7851711ae00cc471806700720d542ca8b73084e1f2446e83fb046d00e600780c30066238c2d7851711ae16545b987c911ba00e423481e300d31a2c1064067801e00cc47181f50b5e145c46b881f0392146444c85010d0e189462585950f9101962d3874c80c72dcc007403d801e017c01887bd00661dcc01a88b50a2e2dcc01e88ac80bf1654007403d807a22c2016c5730aea00b202ec29b05321e7a000c001062d013e46188ff11ea0a2c48440418b32003a019c067001d007e2718714803b238c2d285a7108a00f43d54019825e011a008c00f0b2615fc023400f97ba145c00f85a700321c241b885450022007c0078c2f0082007415a8af9018201cc019401d97ba020c1b840198a8a00641b8800f01760174040804f0fee01ec00e8bdd0392018a02ec5b3003d006600c8c2e804b2b3c009401997ba00640128371014230b402e809d0135017660d801e804b128400780c3004a102c5b74025991e003a00ccbdd001e151415a80bb00ba0e14287877b00320094082807c80bb30b400f805f00ca0ad405d805c80cb0ad404b401f97ba146c6178b29003d018e1b8800f0a1e010405e401f810e0dc42a28089001e030c00480850aea01e40398c2f00c6071c0208065163e12ac5eb80af18821a1c1d68617002609142368223044a007c641808c80cb02142d1850f0115018e6178087181a079c02ec00f06e22f7402081cb0a8a143c58f80af014e3122019c28101f5007e5eb867d0d0e1ab430b80b0802701dc03a400f97ba004c019800f185a30542d380630a2e1fdc32d83710c4a017460d82b50176025c059801e80bb145c4ab8370802700cc007800b010a303402e808d0026024c1fe85750a2e0dc4031865301063272031cc2f0026024c03480ac80bb002c15a805d00120ff4043800f181a00cc28b83710176072c0478c3d00fe108a019cc150a2e0dc41ad85190121003e28d851900c600cc28b837100620264044808700f20d6c03981c70026024c2ba83fd00de003c150850f163e0254255887f01da19f46608c5d0ab204d456b8065160e0a8c5e587b512da0b2c4a9406f838e01cc046809b044a01ba04cc5a70067018c57c8709002201cc04282810a2e0dc4019809901f6020e255809a80c702ec0318011010a2be459180830502145c1b880330a1e039c58f40638a2e30541b880b501760b1c3ce80970b4e02440e3850f011a0d6c58f829d00c502d62d3866b0f6901a607780b680cb01a4032402585422b5c01282351969004e00980b480bb02fc28b805c804b00941568ad903660c6c65a40c380ba145c5b680be818300cc57c40bf80260dc205ec489163d02ee15d8bdc8173037465a40b787fa108a05ac51706e102ce03d80ef0e1102c62cf8505048902be2558097038e02442208c3a814f03b4051c0770851005e2778016814313ec00b400182920002027c0f7009d027600187ba8053)) (q (ReplayFast.packedGroup 5 0xcc00680630002001c00185a70011000e0028001000e017c00588f10f9e010c29181c90142188400186830e721404290889c8017169c0004009801e22c2000c06300020024003851910b500062a0800080130044009800f0016001c0028063102a030c02f835b00121ebc1fe809916521bb2009c0070026018c422401380c6001c10a4011800e018c42740078002146c00080070a2e2b7400380110a2e001402f801300d60a040e2851718aa169c31087050c2a08ec28c889a8027030c02f8005038a001c28b88570f5a00240498023095a0222008c007001a2ca461140078022017c002801301de001c00b86e10b4e1b7a00bc007002e1edc2d98b290055005e2638b290039004e0028071000a072434386250119001e00284a909c60724026823703c607242bd841b013601a2002c0051842004c28b800680270edc60f80050b4e146c031805f00750016031800d0ec2001438587630952138c23b867d0cf2030c3b5802d005e132c02f8026801b145c00040058a36307a000c0050b4600cc60f800f000a00c400280130002003400285a7018601e4004807d07fa08dc42d40018032005c000803303b2001402f806316ee14442618539008a023c0488a0d02e2169c40c86ef0e4a216c039809312dd006600080330a3a076200bc0050027169c028400d803e147c4294001800a168c000800d00c6138c00285a710b5000603180130032003c0198001000a017c288801f00161d9c3d9885b10c20a642bb8029095a030c3148bef001100060068005003e00942d180008027168c002400180360c7402f801310a60084007851110c2017c3d9800b140a00140498017095a030c041851d06da0d94004835510320abc1fe809908ea0002012c01f001a00142d184e30043018c42d401f8b4e001200dc00500be00cc00d83250e9613a40318748803700cc3b384e900c61d8a006c033183e0034002805f0036168c009401b801a0c742d780790abe01f402f801b00da0c5c18a804b0456007c01081ff09fa0a4a010c08f0945007e0c983e90355006e2d7828d00f201f402f80970186014c0ff400d801a16bc03c807d003e006c51581c9004a29340f98a6b091e0082012c05f0f46008628a80211545006e03c807d00be0a3c00d401f80f201f402f828d0037025c00d400d8b5e01e403e805f0a3e0a3404b800d003713dc0dd400d80f201f428885390a3e00145b3859b038a28ba002c033183e007c0028033018601e403e8035051a006c0ec800d144a00f4012803f006e019a01ac00f006a01e403e80c3003e001401f8039000a007c061807900fa00fc28a8299039213d4664804e807f) (ReplayFast.packedGroup 2 0x66000c00680008007018c00385a7001a002c001800911e223740198005001e017c02d85190f9e0ff444e835b01322ca4383400b801a16cc005400380aa018c0018007013a001c019800d000216cc00188dc801f003447880151205000e001806300de1282005c0330001001e01980068007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17877 : (runProg 6 (evenMask 217) (s17877,get4 s17877 0) p17877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h96 h99 h104 h108 h116 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s17877 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5590 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z978 20),(R Z7442 u116 116),(R u20 Z978 20),(R u20 Z978 20)⟩,(R u57 Z2095 57),Z3470⟩,⟨⟨Z291,Z5695,Z291,Z291⟩,⟨(R u20 Z1193 20),(R Z7739 u116 116),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2431,Z3778⟩,⟨⟨(R u76 Z480 76),Z5866,(R u76 Z480 76),(R u76 Z480 76)⟩,(R u76 Z1430 76),(R u20 Z2686 20),Z5040⟩,⟨⟨(R u7 Z722 7),(R Z6999 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u99 Z1797 99),(R u121 Z3047 121),Z5409⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5611 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z996 20),Z7512,(R u20 Z996 20),(R u20 Z996 20)⟩,(R (R Z2159 u46 46) u58 58),Z3568⟩,⟨⟨(R u71 Z324 71),Z5758,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1268 121),Z7795,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),Z3859⟩,⟨⟨(R u76 Z574 76),Z6807,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1557,(R u126 (R u118 Z2818 118) 126),(R Z5238 u96 96)⟩,⟨⟨Z782,Z7179,Z782,Z782⟩,Z1835,(R u64 (R u62 Z3265 62) 64),(R Z5431 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5631 u96 96) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,Z7591,Z1088,Z1088⟩,Z2243,Z3663⟩,⟨⟨(R u7 Z343 7),(R Z5810 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1337 u94 94) u122 122),(R (R Z2586 u54 54) u58 58),(R Z4372 u96 96)⟩,⟨⟨Z609,Z6847,Z609,Z609⟩,Z1659,Z2878,(R Z5314 u96 96)⟩,⟨⟨(R u65 Z856 65),Z7248,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1924,Z3353,(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5647 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z7693 u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2336,Z3727⟩,⟨⟨(R u65 Z422 65),Z5848,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1391,Z2669,(R Z4965 u127 127)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6948,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1736,(R u121 Z2961 121),(R Z5346 u96 96)⟩,⟨⟨(R Z916 u84 84),(R Z7303 u108 108),(R Z916 u84 84),(R Z916 u84 84)⟩,(R u7 Z1993 7),Z3413,(R Z5516 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5595 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z982 20),Z7452,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u121 Z2115 121),Z3509⟩,⟨⟨Z297,Z5700,Z297,Z297⟩,⟨Z1206,(R Z7746 u116 116),Z1206,Z1206⟩,Z2440,Z3784⟩,⟨⟨Z486,(R Z5870 u127 127),Z486,Z486⟩,(R (R Z1469 u30 30) u61 61),Z2758,(R Z5056 u127 127)⟩,⟨⟨(R u71 Z736 71),(R (R Z7029 u104 104) u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u99 (R Z1813 u67 67) 99),(R u121 Z3060 121),Z5415⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5616 u96 96) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,(R Z7529 u116 116),Z1046,Z1046⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3574⟩,⟨⟨(R u71 Z331 71),Z5771,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R (R Z7813 u108 108) u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2509 57),Z3868⟩,⟨⟨(R u76 Z580 76),Z6817,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1571,Z2830,(R (R Z5246 u96 96) u127 127)⟩,⟨⟨(R u76 Z797 76),Z7193,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u99 Z1848 99),(R u64 (R u62 Z3275 62) 64),(R Z5435 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5635 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z7595 u116 116),Z1105,Z1105⟩,Z2254,Z3690⟩,⟨⟨(R u71 Z363 71),(R Z5816 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1347,Z2620,(R Z4440 u96 96)⟩,⟨⟨Z635,(R Z6861 u116 116),Z635,Z635⟩,(R u65 Z1694 65),(R u64 Z2895 64),Z5322⟩,⟨⟨(R u20 Z879 20),(R Z7263 u116 116),(R u20 Z879 20),(R u20 Z879 20)⟩,Z1937,Z3373,(R Z5493 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5651 u96 96) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z7701 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2345 u110 110) u125 125),Z3737⟩,⟨⟨(R u65 Z430 65),(R Z5852 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1395,(R u20 Z2673 20),(R Z4984 u96 96)⟩,⟨⟨Z683,(R Z6957 u116 116),Z683,Z683⟩,Z1752,Z3018,(R Z5350 u96 96)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z7352,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u99 (R u71 Z2021 71) 99),Z3424,(R Z5531 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5601 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z986 20),(R (R Z7481 u104 104) u116 116),(R u20 Z986 20),(R u20 Z986 20)⟩,(R u121 Z2123 121),Z3521⟩,⟨⟨(R u7 Z304 7),(R Z5706 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1232 u96 96),(R (R Z7764 u108 108) u116 116),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2451 u127 127),Z3823⟩,⟨⟨(R Z515 u12 12),Z6770,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1487,(R u126 (R u118 Z2803 118) 126),Z5208⟩,⟨⟨(R u71 Z745 71),Z7059,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u99 (R Z1817 u67 67) 99),(R Z3095 u58 58),Z5421⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5622 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,Z7567,Z1067,Z1067⟩,Z2189,Z3613⟩,⟨⟨(R u7 Z335 7),(R Z5782 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1288,(R (R Z7846 u104 104) u116 116),Z1288,Z1288⟩,(R u121 Z2547 121),(R Z3922 u96 96)⟩,⟨⟨(R u76 Z589 76),Z6830,(R u76 Z589 76),(R u76 Z589 76)⟩,(R (R Z1602 u96 96) u127 127),Z2857,(R Z5297 u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z7233 u104 104),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1893,(R u64 (R u62 Z3279 62) 64),(R Z5439 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5639 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1123 u94 94),Z7633,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2267 u12 12),Z3696⟩,⟨⟨(R Z386 u104 104),(R Z5836 u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,Z1369,(R u99 Z2651 99),(R (R Z4468 u96 96) u127 127)⟩,⟨⟨Z650,Z6892,Z650,Z650⟩,(R u99 (R u65 Z1701 65) 99),(R u57 Z2941 57),(R Z5327 u96 96)⟩,⟨⟨Z907,(R Z7284 u104 104),Z907,Z907⟩,(R u118 Z1960 118),Z3380,Z5506⟩⟩,⟨⟨⟨Z247,Z5672,Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z7719 u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2404,Z3752⟩,⟨⟨(R Z461 u12 12),(R Z5856 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,Z1401,Z2677,(R Z4989 u96 96)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6972,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1759,(R u57 Z3022 57),Z5371⟩,⟨⟨(R Z969 u67 67),Z7361,(R Z969 u67 67),(R Z969 u67 67)⟩,Z2052,Z3441,(R Z5576 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5605 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z990 20),Z7490,(R u20 Z990 20),(R u20 Z990 20)⟩,Z2136,Z3550⟩,⟨⟨(R u71 Z318 71),(R Z5737 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),(R Z7788 u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2459,Z3835⟩,⟨⟨(R u76 Z526 76),Z6796,(R u76 Z526 76),(R u76 Z526 76)⟩,(R (R Z1497 u94 94) u125 125),(R u126 (R u118 Z2812 118) 126),(R Z5234 u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z7133 u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1831,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z5426⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5626 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z7586 u116 116),Z1076,Z1076⟩,(R u99 Z2232 99),Z3635⟩,⟨⟨(R u7 Z339 7),Z5794,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z7851 u108 108) u116 116),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R (R Z2581 u54 54) u58 58),(R Z4264 u96 96)⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z6840,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,Z1611,(R Z2872 u127 127),(R Z5306 u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z7244 u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1919,Z3328,(R Z5453 u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5643 u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1139 7),(R Z7687 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2316 u46 46) u61 61),Z3713⟩,⟨⟨(R u1 Z398 1),Z5843,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1379,(R u99 Z2659 99),(R Z4728 u127 127)⟩,⟨⟨Z654,(R Z6928 u108 108),Z654,Z654⟩,Z1726,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5342 u96 96)⟩,⟨⟨(R Z912 u84 84),(R Z7289 u108 108),(R Z912 u84 84),(R Z912 u84 84)⟩,(R u7 Z1981 7),Z3386,(R Z5511 u96 96)⟩⟩,⟨⟨⟨Z270,(R Z5686 u127 127),Z270,Z270⟩,⟨Z1182,(R Z7730 u116 116),Z1182,Z1182⟩,Z2423,Z3757⟩,⟨⟨(R u76 Z470 76),(R Z5861 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,(R u20 Z1409 20),(R u20 Z2681 20),Z5014⟩,⟨⟨(R u7 Z714 7),Z6993,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1763,(R u57 Z3032 57),Z5401⟩,⟨⟨(R u20 Z974 20),Z7413,(R u20 Z974 20),(R u20 Z974 20)⟩,Z2056,Z3451,(R Z5586 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5592 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z979 20),Z7443,(R u20 Z979 20),(R u20 Z979 20)⟩,(R u57 Z2100 57),Z3471⟩,⟨⟨Z294,Z5696,Z294,Z294⟩,⟨(R u20 Z1195 20),Z7740,(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2432,Z3780⟩,⟨⟨(R u76 Z481 76),(R Z5867 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,(R u76 Z1436 76),Z2719,(R Z5041 u127 127)⟩,⟨⟨(R u7 Z723 7),Z7000,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u99 Z1799 99),(R u121 Z3048 121),(R Z5411 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5612 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z7513,Z1023,Z1023⟩,(R (R Z2161 u46 46) u58 58),Z3569⟩,⟨⟨(R u71 Z325 71),Z5759,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),(R Z7796 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3861⟩,⟨⟨(R u76 Z575 76),Z6808,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1558,(R u118 Z2821 118),(R Z5241 u96 96)⟩,⟨⟨(R Z783 u12 12),(R Z7183 u104 104),(R Z783 u12 12),(R Z783 u12 12)⟩,Z1836,(R u64 (R u62 Z3266 62) 64),(R Z5432 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5632 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z7592 u104 104),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2245,Z3665⟩,⟨⟨(R u7 Z344 7),(R Z5813 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1338 u122 122),(R u118 Z2605 118),(R Z4420 u127 127)⟩,⟨⟨Z620,(R Z6854 u116 116),Z620,Z620⟩,(R u1 Z1666 1),Z2884,Z5316⟩,⟨⟨Z864,Z7256,Z864,Z864⟩,Z1925,Z3355,Z5486⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5648 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z7694,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2339,Z3729⟩,⟨⟨(R u65 Z424 65),(R Z5849 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1392,(R u20 Z2670 20),(R Z4979 u96 96)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6949,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1740,(R u121 Z2962 121),(R Z5347 u96 96)⟩,⟨⟨(R u20 Z926 20),Z7322,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u99 (R u71 Z2016 71) 99),Z3415,(R Z5518 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5596 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z983 20),(R Z7456 u104 104),(R u20 Z983 20),(R u20 Z983 20)⟩,(R u121 Z2117 121),Z3512⟩,⟨⟨Z298,(R Z5701 u127 127),Z298,Z298⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z7754 u104 104),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R Z2448 u127 127),Z3786⟩,⟨⟨Z491,(R Z5871 u127 127),Z491,Z491⟩,(R (R Z1470 u30 30) u61 61),Z2761,(R Z5195 u96 96)⟩,⟨⟨(R u71 Z739 71),(R (R Z7032 u108 108) u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u99 (R Z1814 u67 67) 99),Z3071,(R Z5416 u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5618 u96 96),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1051,(R Z7537 u116 116),Z1051,Z1051⟩,(R (R Z2186 u108 108) u122 122),Z3575⟩,⟨⟨(R u71 Z332 71),(R Z5773 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z7817 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2512 57),Z3875⟩,⟨⟨(R u76 Z583 76),Z6818,(R u76 Z583 76),(R u76 Z583 76)⟩,Z1590,Z2834,(R Z5257 u127 127)⟩,⟨⟨(R u76 Z802 76),(R Z7198 u108 108),(R u76 Z802 76),(R u76 Z802 76)⟩,(R (R (R Z1870 u104 104) u108 108) u116 116),(R u64 (R u62 Z3276 62) 64),(R Z5436 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5636 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z7596,Z1108,Z1108⟩,Z2256,Z3691⟩,⟨⟨(R u71 Z365 71),(R Z5822 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1355,Z2635,(R Z4441 u96 96)⟩,⟨⟨Z646,(R (R Z6874 u104 104) u108 108),Z646,Z646⟩,(R u65 Z1695 65),Z2897,Z5324⟩,⟨⟨Z882,Z7264,Z882,Z882⟩,(R (R Z1949 u46 46) u54 54),Z3375,(R Z5498 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5652 u96 96) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z7703 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2346 u110 110) u125 125),Z3738⟩,⟨⟨(R u65 Z431 65),Z5853,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u20 Z1396 20),Z2674,(R Z4985 u96 96)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6961,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1753,(R u57 Z3019 57),(R (R Z5351 u96 96) u127 127)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7353,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u99 (R u71 Z2022 71) 99),Z3425,(R Z5550 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5602 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z987 20),(R (R Z7484 u108 108) u116 116),(R u20 Z987 20),(R u20 Z987 20)⟩,(R u121 Z2125 121),Z3524⟩,⟨⟨(R u7 Z314 7),(R Z5707 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z7766 u116 116),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R Z2452 u127 127),Z3824⟩,⟨⟨(R Z518 u12 12),(R Z6789 u108 108),(R Z518 u12 12),(R Z518 u12 12)⟩,Z1490,(R u126 (R u118 Z2806 118) 126),(R Z5209 u96 96)⟩,⟨⟨(R u71 Z746 71),(R Z7064 u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1818,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),Z5422⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5623 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1070,Z7568,Z1070,Z1070⟩,Z2196,Z3620⟩,⟨⟨(R u7 Z336 7),Z5786,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z7847 u104 104),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u121 Z2548 121),Z4064⟩,⟨⟨(R u76 Z593 76),Z6833,(R u76 Z593 76),(R u76 Z593 76)⟩,(R (R Z1603 u96 96) u127 127),Z2858,(R Z5302 u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z7236 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1894,(R u64 (R u62 Z3280 62) 64),(R Z5440 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5640 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,(R Z7639 u108 108),Z1129,Z1129⟩,(R Z2268 u12 12),Z3707⟩,⟨⟨Z387,(R Z5837 u127 127),Z387,Z387⟩,Z1372,(R u99 Z2655 99),Z4485⟩,⟨⟨Z651,Z6909,Z651,Z651⟩,(R u65 Z1703 65),(R u57 Z2945 57),(R Z5339 u127 127)⟩,⟨⟨Z908,(R (R Z7285 u104 104) u116 116),Z908,Z908⟩,(R u118 Z1969 118),Z3382,(R Z5507 u127 127)⟩⟩,⟨⟨⟨Z267,Z5673,Z267,Z267⟩,⟨(R u71 Z1172 71),(R (R Z7723 u104 104) u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2407,Z3753⟩,⟨⟨(R Z462 u12 12),Z5857,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u20 Z1403 20),Z2678,(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R u7 Z707 7),(R Z6990 u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1760,(R u57 Z3029 57),(R Z5381 u127 127)⟩,⟨⟨(R u20 Z971 20),Z7364,(R u20 Z971 20),(R u20 Z971 20)⟩,Z2053,Z3443,(R Z5580 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5606 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z991 20),Z7491,(R u20 Z991 20),(R u20 Z991 20)⟩,Z2145,Z3563⟩,⟨⟨(R u71 Z320 71),(R Z5742 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R (R Z7789 u104 104) u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2461,Z3837⟩,⟨⟨(R u76 Z529 76),Z6797,(R u76 Z529 76),(R u76 Z529 76)⟩,(R (R Z1498 u94 94) u125 125),(R u126 (R u118 Z2813 118) 126),(R Z5235 u96 96)⟩,⟨⟨Z758,Z7139,Z758,Z758⟩,Z1832,(R u64 Z3220 64),Z5428⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5627 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,Z7587,Z1077,Z1077⟩,(R u99 Z2233 99),Z3637⟩,⟨⟨(R u7 Z340 7),(R Z5795 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1322,(R Z7852 u116 116),Z1322,Z1322⟩,(R (R Z2582 u54 54) u58 58),Z4308⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z6842,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,Z1612,(R Z2873 u127 127),Z5307⟩,⟨⟨(R u65 Z851 65),Z7245,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1920,Z3341,Z5462⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5644 u96 96),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1141 7),Z7688,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2318 u46 46) u61 61),Z3715⟩,⟨⟨(R u65 Z415 65),Z5844,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1388,(R Z2661 u116 116),(R Z4732 u127 127)⟩,⟨⟨Z657,Z6937,Z657,Z657⟩,Z1729,(R u121 Z2955 121),(R Z5343 u96 96)⟩,⟨⟨(R Z913 u84 84),Z7291,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u7 Z1986 7),Z3388,(R Z5512 u96 96)⟩⟩,⟨⟨⟨Z287,Z5691,Z287,Z287⟩,⟨(R u20 Z1183 20),Z7731,(R u20 Z1183 20),(R u20 Z1183 20)⟩,Z2425,Z3763⟩,⟨⟨(R u76 Z477 76),(R Z5862 u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,(R u20 Z1412 20),(R u20 Z2682 20),Z5019⟩,⟨⟨(R u7 Z716 7),Z6995,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1764,(R u57 Z3033 57),(R Z5402 u127 127)⟩,⟨⟨(R u20 Z975 20),(R Z7418 u104 104),(R u20 Z975 20),(R u20 Z975 20)⟩,Z2083,Z3454,(R Z5587 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5593 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z980 20),Z7444,(R u20 Z980 20),(R u20 Z980 20)⟩,(R u57 Z2102 57),Z3472⟩,⟨⟨Z295,(R Z5697 u127 127),Z295,Z295⟩,⟨Z1197,Z7742,Z1197,Z1197⟩,Z2434,Z3782⟩,⟨⟨(R u76 Z482 76),(R Z5868 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,Z1447,Z2735,(R Z5046 u127 127)⟩,⟨⟨(R u7 Z725 7),Z7001,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u99 Z1805 99),(R u121 Z3058 121),Z5412⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5614 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R Z7520 u116 116),Z1032,Z1032⟩,Z2171,Z3570⟩,⟨⟨(R u71 Z326 71),Z5766,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),(R (R Z7808 u104 104) u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3862⟩,⟨⟨(R u76 Z577 76),Z6812,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1560,Z2826,(R Z5244 u96 96)⟩,⟨⟨(R u76 Z785 76),(R Z7186 u116 116),(R u76 Z785 76),(R u76 Z785 76)⟩,Z1837,(R u64 (R u62 Z3267 62) 64),(R Z5433 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5633 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z7593 u108 108),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2248,Z3677⟩,⟨⟨(R u71 Z361 71),Z5814,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1339 u94 94) u122 122),(R (R Z2610 u116 116) u122 122),(R Z4421 u96 96)⟩,⟨⟨Z621,(R Z6858 u104 104),Z621,Z621⟩,(R u99 (R u65 Z1689 65) 99),Z2885,Z5319⟩,⟨⟨(R u20 Z875 20),(R Z7260 u104 104),(R u20 Z875 20),(R u20 Z875 20)⟩,Z1928,Z3359,(R Z5487 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5649 u96 96) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z7695 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2342 u110 110) u125 125),Z3732⟩,⟨⟨(R u65 Z427 65),Z5850,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1393,Z2671,(R Z4981 u96 96)⟩,⟨⟨Z679,Z6950,Z679,Z679⟩,Z1741,(R u121 Z2963 121),(R Z5348 u96 96)⟩,⟨⟨Z958,Z7334,Z958,Z958⟩,(R u71 Z2018 71),Z3417,(R Z5519 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5597 u96 96) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z984 20),(R Z7457 u108 108),(R u20 Z984 20),(R u20 Z984 20)⟩,(R u121 Z2119 121),Z3517⟩,⟨⟨(R u7 Z302 7),(R Z5704 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z7757 u116 116),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,Z2449,Z3789⟩,⟨⟨Z493,(R Z5872 u127 127),Z493,Z493⟩,Z1484,(R Z2771 u125 125),Z5196⟩,⟨⟨(R u71 Z740 71),(R Z7036 u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u99 (R Z1815 u67 67) 99),(R u64 Z3088 64),(R Z5417 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5619 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,Z7554,Z1053,Z1053⟩,(R (R Z2187 u110 110) u122 122),Z3593⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5778 u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1279 121),(R Z7842 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 Z2518 57),Z3880⟩,⟨⟨(R u76 Z584 76),Z6819,(R u76 Z584 76),(R u76 Z584 76)⟩,(R Z1600 u96 96),Z2836,Z5275⟩,⟨⟨(R Z808 u96 96),(R Z7200 u116 116),(R Z808 u96 96),(R Z808 u96 96)⟩,Z1871,(R u64 (R u62 Z3277 62) 64),(R Z5437 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5637 u96 96) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u118 Z1109 118),(R Z7603 u116 116),(R u118 Z1109 118),(R u118 Z1109 118)⟩,(R Z2264 u12 12),Z3692⟩,⟨⟨(R u71 Z366 71),(R Z5827 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1363,(R Z2637 u35 35),(R Z4443 u96 96)⟩,⟨⟨Z647,(R (R Z6876 u104 104) u116 116),Z647,Z647⟩,(R u99 (R u65 Z1698 65) 99),(R (R (R Z2929 u104 104) u116 116) u128 128),Z5325⟩,⟨⟨Z895,(R Z7267 u104 104),Z895,Z895⟩,(R (R Z1950 u46 46) u54 54),Z3376,Z5500⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5662 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z7704,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2401,Z3739⟩,⟨⟨Z440,Z5854,Z440,Z440⟩,Z1398,(R u20 Z2675 20),(R Z4986 u96 96)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6963,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1754,(R u57 Z3020 57),Z5356⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7358 u108 108),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u71 Z2023 71),Z3427,(R Z5558 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5603 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z988 20),Z7487,(R u20 Z988 20),(R u20 Z988 20)⟩,(R u121 Z2126 121),Z3531⟩,⟨⟨(R u7 Z315 7),Z5715,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z7768 u116 116),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,(R Z2453 u127 127),Z3830⟩,⟨⟨(R u76 Z522 76),Z6793,(R u76 Z522 76),(R u76 Z522 76)⟩,(R (R Z1495 u94 94) u125 125),(R u126 (R u118 Z2807 118) 126),(R Z5221 u127 127)⟩,⟨⟨(R u71 Z748 71),Z7073,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1829,(R (R (R Z3120 u108 108) u122 122) u128 128),Z5424⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5624 u96 96) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,Z7578,Z1072,Z1072⟩,(R u99 Z2226 99),Z3632⟩,⟨⟨(R u7 Z337 7),(R Z5787 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z7848 u104 104) u116 116),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2560,(R Z4072 u96 96)⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z6837 u116 116),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,(R (R Z1604 u96 96) u127 127),Z2863,Z5303⟩,⟨⟨(R u65 Z845 65),Z7238,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1902,Z3317,(R Z5441 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5641 u96 96),Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z7650 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2295,Z3708⟩,⟨⟨(R u1 Z389 1),Z5841,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1376,(R u99 Z2656 99),Z4668⟩,⟨⟨Z652,Z6920,Z652,Z652⟩,Z1712,(R u57 Z2946 57),(R Z5340 u96 96)⟩,⟨⟨Z910,(R Z7286 u104 104),Z910,Z910⟩,(R (R Z1972 u104 104) u110 110),Z3384,(R Z5508 u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5679 u127 127),Z268,Z268⟩,⟨(R u71 Z1174 71),(R Z7726 u104 104),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2413,Z3754⟩,⟨⟨(R Z464 u12 12),(R Z5859 u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,(R u20 Z1405 20),(R u20 Z2679 20),Z4995⟩,⟨⟨(R u7 Z710 7),Z6991,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1761,(R u57 Z3030 57),Z5395⟩,⟨⟨(R u20 Z972 20),(R (R Z7390 u104 104) u116 116),(R u20 Z972 20),(R u20 Z972 20)⟩,Z2054,Z3446,(R Z5583 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5607 u96 96) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z992 20),(R Z7499 u116 116),(R u20 Z992 20),(R u20 Z992 20)⟩,Z2151,Z3564⟩,⟨⟨(R u71 Z321 71),(R Z5746 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R Z7791 u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2463,Z3854⟩,⟨⟨(R Z545 u67 67),(R Z6804 u116 116),(R Z545 u67 67),(R Z545 u67 67)⟩,Z1553,(R u126 (R u118 Z2815 118) 126),(R Z5236 u96 96)⟩,⟨⟨(R Z779 u12 12),(R Z7172 u116 116),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1833,Z3231,Z5429⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5629 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,Z7588,Z1079,Z1079⟩,(R u99 Z2235 99),Z3641⟩,⟨⟨(R u7 Z341 7),Z5799,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1328,(R Z2584 u58 58),(R Z4320 u96 96)⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z6843 u104 104),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,Z1614,(R Z2875 u127 127),(R Z5311 u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z7246 u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1921,Z3351,(R Z5472 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5645 u96 96),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1143 7),Z7691,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2320 u46 46) u61 61),Z3725⟩,⟨⟨(R u65 Z418 65),(R Z5846 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1389,Z2667,(R Z4939 u96 96)⟩,⟨⟨Z663,(R Z6942 u108 108),Z663,Z663⟩,Z1734,(R u121 Z2956 121),(R Z5344 u96 96)⟩,⟨⟨(R Z914 u84 84),(R Z7292 u116 116),(R Z914 u84 84),(R Z914 u84 84)⟩,(R u7 Z1987 7),Z3390,(R Z5514 u96 96)⟩⟩,⟨⟨⟨Z288,(R Z5692 u127 127),Z288,Z288⟩,⟨(R u20 Z1187 20),(R Z7732 u116 116),(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2426,Z3775⟩,⟨⟨(R u76 Z478 76),Z5864,(R u76 Z478 76),(R u76 Z478 76)⟩,(R u76 Z1423 76),Z2683,Z5022⟩,⟨⟨(R u7 Z719 7),(R Z6996 u104 104),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u99 Z1793 99),(R u57 Z3034 57),(R Z5407 u127 127)⟩,⟨⟨(R u20 Z976 20),Z7434,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u57 Z2086 57),Z3456,(R Z5588 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5594 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z981 20),(R Z7449 u108 108),(R u20 Z981 20),(R u20 Z981 20)⟩,(R u121 Z2112 121),Z3475⟩,⟨⟨Z296,Z5699,Z296,Z296⟩,⟨(R u20 Z1200 20),(R Z7743 u104 104),(R u20 Z1200 20),(R u20 Z1200 20)⟩,Z2438,Z3783⟩,⟨⟨Z485,Z5869,Z485,Z485⟩,Z1461,(R (R Z2740 u54 54) u61 61),(R Z5050 u127 127)⟩,⟨⟨(R u71 Z733 71),Z7003,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u99 Z1808 99),(R u121 Z3059 121),(R Z5414 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5615 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z7522,Z1044,Z1044⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3572⟩,⟨⟨(R u71 Z330 71),(R Z5767 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),(R (R Z7810 u104 104) u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),Z3866⟩,⟨⟨(R u76 Z578 76),(R Z6816 u116 116),(R u76 Z578 76),(R u76 Z578 76)⟩,Z1566,Z2827,(R Z5245 u96 96)⟩,⟨⟨(R u76 Z791 76),Z7192,(R u76 Z791 76),(R u76 Z791 76)⟩,Z1838,(R u64 (R u62 Z3268 62) 64),(R Z5434 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5634 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z7594,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2250,Z3689⟩,⟨⟨(R u71 Z362 71),(R Z5815 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1341,Z2613,(R Z4432 u96 96)⟩,⟨⟨Z631,(R Z6859 u108 108),Z631,Z631⟩,(R u65 Z1692 65),Z2888,Z5320⟩,⟨⟨(R u20 Z877 20),(R Z7261 u108 108),(R u20 Z877 20),(R u20 Z877 20)⟩,Z1931,Z3372,Z5492⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5650 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z7696,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2344 u110 110) u125 125),Z3733⟩,⟨⟨(R u65 Z428 65),(R Z5851 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1394,Z2672,(R Z4982 u96 96)⟩,⟨⟨Z680,(R Z6955 u108 108),Z680,Z680⟩,Z1749,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5349 u96 96)⟩,⟨⟨Z961,(R Z7351 u116 116),Z961,Z961⟩,(R u71 Z2019 71),Z3422,(R (R Z5520 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5599 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z985 20),Z7458,(R u20 Z985 20),(R u20 Z985 20)⟩,(R u121 Z2121 121),Z3519⟩,⟨⟨(R u7 Z303 7),Z5705,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1231 u84 84),(R (R Z7761 u104 104) u116 116),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R Z2450 u127 127),Z3806⟩,⟨⟨(R Z514 u12 12),Z6717,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1485,(R u126 (R u118 Z2800 118) 126),(R Z5207 u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z7048 u104 104),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u99 (R Z1816 u67 67) 99),Z3091,Z5419⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5620 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,(R Z7566 u116 116),Z1054,Z1054⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3595⟩,⟨⟨Z334,Z5780,Z334,Z334⟩,⟨(R u121 Z1280 121),(R (R (R Z7844 u104 104) u108 108) u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2535 121),Z3881⟩,⟨⟨(R u76 Z586 76),Z6829,(R u76 Z586 76),(R u76 Z586 76)⟩,(R (R Z1601 u96 96) u127 127),Z2848,Z5296⟩,⟨⟨(R u1 Z817 1),Z7217,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1879,(R u64 (R u62 Z3278 62) 64),(R Z5438 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5638 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z7632 u116 116),Z1114,Z1114⟩,(R Z2266 u12 12),Z3694⟩,⟨⟨(R u71 Z368 71),(R Z5831 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1367,(R Z2639 u35 35),(R Z4464 u96 96)⟩,⟨⟨Z649,(R (R Z6879 u108 108) u116 116),Z649,Z649⟩,(R u99 (R u65 Z1700 65) 99),(R u57 Z2939 57),(R Z5326 u127 127)⟩,⟨⟨Z899,(R (R Z7283 u104 104) u108 108),Z899,Z899⟩,Z1957,Z3378,(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5671 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z7708 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2402,Z3750⟩,⟨⟨Z459,Z5855,Z459,Z459⟩,(R u20 Z1399 20),(R u20 Z2676 20),(R Z4988 u96 96)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6970,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1755,(R u57 Z3021 57),(R Z5362 u127 127)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7360 u116 116),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2044,Z3430,Z5566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5604 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z989 20),(R Z7488 u116 116),(R u20 Z989 20),(R u20 Z989 20)⟩,(R u121 Z2128 121),Z3534⟩,⟨⟨(R u7 Z317 7),Z5736,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R (R Z7787 u104 104) u108 108),Z1235,Z1235⟩,Z2454,Z3833⟩,⟨⟨(R u76 Z523 76),Z6795,(R u76 Z523 76),(R u76 Z523 76)⟩,(R (R Z1496 u94 94) u125 125),(R u126 (R u118 Z2809 118) 126),(R Z5222 u96 96)⟩,⟨⟨(R u71 Z749 71),Z7097,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1830,(R (R (R Z3121 u108 108) u116 116) u122 122),Z5425⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5625 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1074,Z7582,Z1074,Z1074⟩,(R u99 Z2230 99),Z3633⟩,⟨⟨(R u7 Z338 7),(R Z5788 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z7849 u108 108) u116 116),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2576,Z4116⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z6838,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,(R Z1605 u127 127),Z2864,Z5304⟩,⟨⟨(R u65 Z847 65),Z7239,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1908,Z3326,(R (R Z5442 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5642 u96 96) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1137 7),Z7651,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2310,Z3710⟩,⟨⟨(R u1 Z392 1),(R Z5842 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1378,(R u99 Z2658 99),Z4724⟩,⟨⟨Z653,Z6923,Z653,Z653⟩,Z1724,(R u57 Z2947 57),(R Z5341 u96 96)⟩,⟨⟨(R Z911 u84 84),(R Z7287 u108 108),(R Z911 u84 84),(R Z911 u84 84)⟩,Z1977,Z3385,(R Z5509 u96 96)⟩⟩,⟨⟨⟨Z269,Z5680,Z269,Z269⟩,⟨(R u71 Z1175 71),(R (R Z7728 u108 108) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2417,Z3756⟩,⟨⟨(R u76 Z469 76),Z5860,(R u76 Z469 76),(R u76 Z469 76)⟩,Z1407,Z2680,Z5012⟩,⟨⟨(R u7 Z713 7),Z6992,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1762,(R u57 Z3031 57),(R Z5396 u127 127)⟩,⟨⟨(R u20 Z973 20),(R Z7397 u116 116),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2055,Z3447,(R Z5585 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5610 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z994 20),Z7502,(R u20 Z994 20),(R u20 Z994 20)⟩,(R (R Z2157 u46 46) u58 58),Z3566⟩,⟨⟨(R u71 Z322 71),(R Z5752 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1265 121),(R (R Z7792 u108 108) u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2472,Z3858⟩,⟨⟨(R u76 Z573 76),Z6806,(R u76 Z573 76),(R u76 Z573 76)⟩,Z1554,(R u126 (R u118 Z2816 118) 126),(R Z5237 u96 96)⟩,⟨⟨(R Z780 u12 12),Z7173,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1834,(R Z3237 u61 61),(R Z5430 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5630 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,Z7589,Z1082,Z1082⟩,(R Z2238 u108 108),Z3661⟩,⟨⟨(R u7 Z342 7),(R Z5801 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1336 u94 94) u122 122),(R (R Z2585 u54 54) u58 58),(R Z4368 u127 127)⟩,⟨⟨Z599,(R Z6846 u116 116),Z599,Z599⟩,Z1623,(R Z2876 u127 127),(R Z5312 u127 127)⟩,⟨⟨(R u65 Z854 65),Z7247,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1923,Z3352,Z5479⟩⟩,⟨⟨⟨Z194,(R (R Z5646 u96 96) u127 127),Z194,Z194⟩,⟨(R u7 Z1145 7),(R Z7692 u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2334,Z3726⟩,⟨⟨(R u65 Z421 65),Z5847,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1390,Z2668,(R Z4953 u96 96)⟩,⟨⟨(R Z673 u30 30),Z6946,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1735,(R u121 Z2957 121),(R Z5345 u96 96)⟩,⟨⟨Z915,Z7298,Z915,Z915⟩,(R u7 Z1992 7),Z3412,(R Z5515 u96 96)⟩⟩,⟨⟨⟨Z289,Z5693,Z289,Z289⟩,⟨Z1191,(R Z7737 u108 108),Z1191,Z1191⟩,Z2428,Z3776⟩,⟨⟨(R u76 Z479 76),(R Z5865 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1424,(R u20 Z2684 20),Z5027⟩,⟨⟨(R u7 Z720 7),(R Z6997 u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u99 Z1794 99),(R u121 Z3046 121),Z5408⟩,⟨⟨(R u20 Z977 20),(R Z7440 u108 108),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u57 Z2089 57),Z3469,(R Z5589 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17877 ok17877)
