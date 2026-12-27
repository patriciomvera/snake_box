import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s37702 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178809) (lf 855765297221861396) (lf 57349)) (node (lf 125906229436579) (lf 8412670144302153367576) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 981890277923356730) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 1103483073708097556) (lf 7181475939) (lf 7181475939))) (node (node (lf 1400971) (lf 3408231) (lf 1071961172301299744) (lf 1400971)) (node (lf 1351106279510409228) (lf 9150485866255372320796) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13490512009) (lf 8486511185782886891584) (lf 13490512009) (lf 13490512009)) (node (lf 1630361895557480490) (lf 1103486373450989606) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 29139004465171) (lf 954862086377865268) (lf 891817185730150462) (lf 29139004465171)) (node (lf 3959873587) (lf 9150593961442522431532) (lf 3959873587) (lf 3959873587)) (node (lf 13758963857) (lf 8265123246295321624660) (lf 13758963857) (lf 13758963857)) (node (lf 2007253) (lf 1103512763341062206) (lf 2007253) (lf 2007253))) (node (node (lf 85772310036618) (lf 6346382606463792283672) (lf 85772310036618) (lf 85772310036618)) (node (lf 106115288703129) (lf 1053941276368257076) (lf 106115288703129) (lf 106115288703129)) (node (lf 48933972287513) (lf 1053968764158951526) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 1071931485487562760) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3195205) (lf 8781478922788425629716) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 1026904285441196056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289283) (lf 116556688949306) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848542276) (lf 1130511268944838682) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 112711552835717) (lf 3252619) (lf 6789167522324991524902) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 981870489130188828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120410416455883) (lf 1116998269160849472) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 1130504672948715562) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235077) (lf 128649974464523) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 7896026217641687826484) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698586323) (lf 9150639019429028773972) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 138002265997386) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572181645) (lf 774702707247513624) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559197) (lf 7379562420672666271798) (lf 12953559197) (lf 12953559197)) (node (lf 122610379350219) (lf 1103472077786349576) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178773) (lf 6125012663782550487052) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3293515) (lf 7305649328194964455450) (lf 4630814725)) (node (lf 12416491657) (lf 8043591149838238384156) (lf 12416491657) (lf 12416491657)) (node (lf 1630279) (lf 128651317035066) (lf 1630279) (lf 1630279)) (node (lf 13208400238163494748198) (lf 138001460477984) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1187979) (lf 1116976279800709144) (lf 7231952432688632627242) (lf 1187979)) (node (lf 11879702695) (lf 1116978477951549468) (lf 11879702695) (lf 11879702695)) (node (lf 182524098150412) (lf 981894678385999944) (lf 182524098150412) (lf 182524098150412)) (node (lf 131407411994799) (lf 1103486374122078256) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12215058578) (lf 105562445430848) (lf 12215058578) (lf 12215058578)) (node (lf 135802505339063) (lf 864790092957876276) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510330671253) (lf 1035945570495938646) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 6789095448238279049224) (lf 1941725) (lf 1941725))) (node (node (lf 35736342732825) (lf 8412535036313332006936) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691372719) (lf 918834387058524214) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832803997) (lf 1103492968507588616) (lf 14832803997) (lf 14832803997)) (node (lf 3244321) (lf 7305649320498383061004) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9739988966106397196292) (lf 3391835) (lf 8781505947684724785178) (lf 9739988966106397196292)) (node (lf 90068884532267570048622602) (lf 1116978477548388380) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1035945575865450695) (lf 8265096213702441074752) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9076870067985174806694) (lf 1130507971080994852) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187981) (lf 1116978478823964700) (lf 882802289893998640) (lf 1187981)) (node (lf 11216124835161333678124) (lf 864785693971841068) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449731143) (lf 9150539935839179931724) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 1130512370469748792) (lf 2007267) (lf 2007267))) (node (node (lf 12416393353) (lf 125353654616164) (lf 12416393353) (lf 12416393353)) (node (lf 66524279136281) (lf 954862085505450036) (lf 66524279136281) (lf 66524279136281)) (node (lf 16577650887) (lf 1117012562812010586) (lf 16577650887) (lf 16577650887)) (node (lf 991297) (lf 7305676339897124077576) (lf 991297) (lf 991297))) (node (node (lf 15235063971) (lf 8486367048604578218008) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421873) (lf 1008906380545622070) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025195727) (lf 1130500272888872972) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326251) (lf 8781505939988143390732) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 1071938082556870676) (lf 155655)) (node (lf 12148056197) (lf 954846692342661144) (lf 12148056197) (lf 12148056197)) (node (lf 15235375299) (lf 1053947873035026490) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 1103490770289606676) (lf 15504023779) (lf 15504023779))) (node (node (lf 42333143932933) (lf 3391851) (lf 111056580591648) (lf 42333143932933)) (node (lf 103915460059301) (lf 8043735265026314502172) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490495625) (lf 1008911878103760960) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234498250) (lf 1103490771497566246) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 46732801155093) (lf 1116991672963498036) (lf 8781541999571487998020) (lf 46732801155093)) (node (lf 12282388643) (lf 1035922479812231212) (lf 12282388643) (lf 12282388643)) (node (lf 1008919579920498832) (lf 8634085149367948017748) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8121147495) (lf 1130514570298343492) (lf 8121147495) (lf 8121147495))) (node (node (lf 119857170497674) (lf 7822122132363240767512) (lf 119857170497674) (lf 119857170497674)) (node (lf 12953526425) (lf 1116991672091082804) (lf 12953526425) (lf 12953526425)) (node (lf 66526963769369) (lf 126452293828710) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 6124985642184786214924) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3162439) (lf 891794095985967124) (lf 1597603)) (node (lf 1035927981531652258) (lf 1035911485635477528) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125907840344261) (lf 1035947767908483130) (lf 125907840344261) (lf 125907840344261)) (node (lf 195719848296484) (lf 1130525562596212762) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7527046280383705464964) (lf 3473785) (lf 7305739406784581795878) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1008892086894460956) (lf 1433647) (lf 1433647)) (node (lf 129207314784459) (lf 7896161336625625464904) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574823) (lf 1103490771766001706) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136348821) (lf 9329164346) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 9150404814656219037748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 1117009264277127252) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 138003608223832) (lf 2039929) (lf 2039929))) (node (node (lf 990895282651873420) (lf 7379508360984463310872) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864795044384964764) (lf 8043645207327418089526) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 9224371956933029675162) (lf 1103475376321282056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522841) (lf 7231817308207136849932) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 6789167515727921758234) (lf 13221568645)) (node (lf 1450121) (lf 9150395794262824747036) (lf 1450121) (lf 1450121)) (node (lf 98530627489893313900199942) (lf 7822320312737077985344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577847527) (lf 138001997414432) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695883) (lf 819740903416971292) (lf 8781505956480817807402) (lf 1695883)) (node (lf 12819226795) (lf 8412535047308448284716) (lf 12819226795) (lf 12819226795)) (node (lf 112713566560397) (lf 1026930673720262728) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344681134) (lf 1103490772168654896) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 14362787986) (lf 1008922874092453972) (lf 14362787986) (lf 14362787986)) (node (lf 12819292339) (lf 9150485879449511854132) (lf 12819292339) (lf 12819292339)) (node (lf 9003002017000365523092) (lf 117656200806486) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800671) (lf 693629115311538184) (lf 8523800671) (lf 8523800671))) (node (node (lf 87045020344130017658339344) (lf 900803493190123544) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105565935550638) (lf 954863184077553718) (lf 105565935550638) (lf 105565935550638)) (node (lf 69825498701915) (lf 1103503963624030216) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 6789167508031340363788) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205143287027277830) (lf 3162463) (lf 891802890870751264) (lf 9740205143287027277830)) (node (lf 783720904639398026) (lf 8043645193033766928412) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 40136939708425) (lf 8043744292016778559552) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040039) (lf 1103492970386636836) (lf 2040039) (lf 2040039))) (node (node (lf 1204243) (lf 954857688331354156) (lf 7231979461982978293816) (lf 1204243)) (node (lf 11879702701) (lf 9150485875051465343020) (lf 11879702701) (lf 11879702701)) (node (lf 1827023) (lf 9150611993433217990732) (lf 1827023) (lf 1827023)) (node (lf 2023651) (lf 138001058037816) (lf 2023651) (lf 2023651))) (node (node (lf 32437673631771) (lf 128650377510919) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524816023577) (lf 8634058110177997701172) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526426882133) (lf 1035951067114553440) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 7305739390291907379208) (lf 3162371) (lf 3162371))) (node (node (lf 12013887651) (lf 7527172385566955733016) (lf 12013887651) (lf 12013887651)) (node (lf 106115624304824) (lf 1035927977370370102) (lf 106115624304824) (lf 106115624304824)) (node (lf 123160269373654) (lf 1130512367516958732) (lf 123160269373654) (lf 123160269373654)) (node (lf 3211569) (lf 693635708623208468) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548883) (lf 3522875) (lf 747678907909849108) (lf 548883)) (node (lf 125905692565637) (lf 9150548914451132366872) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 981894675969933370) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772475619) (lf 1130534358286712852) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 6789194542823244169252) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 9150539909450900865052) (lf 97318390243469) (lf 97318390243469)) (node (lf 50032947060803) (lf 8634112159970596012096) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224444022773874507946) (lf 134701315194918) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 99516071190675) (lf 981884783653765174) (lf 1071965570348023878) (lf 99516071190675)) (node (lf 29140480991253) (lf 9150638997438796218412) (lf 29140480991253) (lf 29140480991253)) (node (lf 123158994157712) (lf 1026937270790029396) (lf 123158994157712) (lf 123158994157712)) (node (lf 8523800663) (lf 1103512763743715396) (lf 8523800663) (lf 8523800663))) (node (node (lf 15944730714125) (lf 702645112269930520) (lf 15944730714125) (lf 15944730714125)) (node (lf 9150449853405433594008) (lf 981884780365168694) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 103972048137830297449857048) (lf 1117021358905032810) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293453) (lf 7010429357724455305228) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 738675003700281370) (lf 1409359877)) (node (lf 1368229) (lf 83571340345368) (lf 1368229) (lf 1368229)) (node (lf 117111747289221) (lf 1117015860944044090) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 134701314785312) (lf 15369543845) (lf 15369543845))) (node (node (lf 253969) (lf 3416479) (lf 8781478932684030279718) (lf 253969)) (node (lf 7449485359) (lf 8634112140179386712092) (lf 7449485359) (lf 7449485359)) (node (lf 8634004080183119200394) (lf 9150539933640156676168) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076833839) (lf 134701583630378) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7822230220957885309074) (lf 981890277923356679) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1499191) (lf 7527136372163099492404) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 8634085150467459645526) (lf 1744981) (lf 1744981)) (node (lf 2056427) (lf 5460866824533992112136) (lf 2056427) (lf 2056427))) (node (node (lf 4228128799) (lf 8412526029114077249560) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956087) (lf 8633941017687197483062) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305051) (lf 1103483072902791176) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 765688905285763084) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 8781415875692177211418) (lf 11074183301)) (node (lf 32438747504683) (lf 819740902544556060) (lf 32438747504683) (lf 32438747504683)) (node (lf 98531217821735768159698950) (lf 900825486107148352) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 138003608223776) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140957193) (lf 864776899690758172) (lf 7305739412282139934768) (lf 1140957193)) (node (lf 16040583343) (lf 819749698637578284) (lf 16040583343) (lf 16040583343)) (node (lf 14832738445) (lf 1035937872975020104) (lf 14832738445) (lf 14832738445)) (node (lf 974947) (lf 138000521166896) (lf 974947) (lf 974947))) (node (node (lf 48929945329673) (lf 1035947770391609434) (lf 48929945329673) (lf 48929945329673)) (node (lf 16577388711) (lf 9150503893848021368884) (lf 16577388711) (lf 16577388711)) (node (lf 103367511432038939215151174) (lf 8634112174264247173210) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826438225983) (lf 7305649318299359805448) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87046201075363972785569808) (lf 83570400378904) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 35738356228129) (lf 8486466144289054965814) (lf 35738356228129) (lf 35738356228129)) (node (lf 69825364451415) (lf 1103463281961631756) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260711) (lf 792710506137124876) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13490135177) (lf 3514795) (lf 891809487940616224) (lf 13490135177)) (node (lf 1053937981793255562) (lf 9150449837458353291292) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1477220814650114056) (lf 8265123235300205346880) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1876169) (lf 1130525563267301412) (lf 1876169) (lf 1876169))) (node (node (lf 12013707411) (lf 1026915282369413164) (lf 882806687940509752) (lf 12013707411)) (node (lf 106114751766673) (lf 954857687458938924) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 1117004865827897420) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 1130534360702631992) (lf 2056403) (lf 2056403))) (node (node (lf 50031738724379) (lf 128652189614186) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 9150593965840568942644) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348761) (lf 123153758945376) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227907) (lf 7231979435594699227144) (lf 3227907) (lf 3227907))) (node (node (lf 55528894341157) (lf 8412616101106624823320) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 1053942376819408950) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1130534357749841932) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 7010456383720266088468) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 7010591491709087449108) (lf 1204357)) (node (lf 56628540203047) (lf 8486511163792654336024) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 954875276826345530) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 1130496975293464602) (lf 15772442787) (lf 15772442787))) (node (node (lf 112710479126669) (lf 3391859) (lf 8781505953182282924068) (lf 112710479126669)) (node (lf 103915460010125) (lf 963856090620674076) (lf 103915460010125) (lf 103915460010125)) (node (lf 99739700883462732043010058) (lf 1053947873438023744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 1103512761730449446) (lf 15906676941) (lf 15906676941))) (node (node (lf 86321931657349) (lf 105557411708935) (lf 86321931657349) (lf 86321931657349)) (node (lf 11363446580124630417428) (lf 1116987274044571692) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6107619411) (lf 1035944470044786772) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 138001997561926) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305586188) (lf 7379472332187444281368) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814629402) (lf 1053942375476838454) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275530) (lf 1103463281693196296) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244303) (lf 666609716570521612) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3490121) (lf 882790193923620890) (lf 2483134469)) (node (lf 1368201) (lf 7379472334386467536924) (lf 1368201) (lf 1368201)) (node (lf 7822338331541218279556) (lf 1053968763756265530) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 65428391780391) (lf 138000520839200) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 385055) (lf 702645114081869848) (lf 891803991590617126) (lf 385055)) (node (lf 4228243495) (lf 9150638988642703196188) (lf 4228243495) (lf 4228243495)) (node (lf 1679437) (lf 963880278936961096) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 1103512761998884906) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12282175635) (lf 105560632983563) (lf 12282175635) (lf 12282175635)) (node (lf 105015777091763) (lf 8412580087702768582708) (lf 105015777091763) (lf 105015777091763)) (node (lf 1531272257522515988) (lf 1026938370301657174) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056381) (lf 666607517547266056) (lf 2056381) (lf 2056381))) (node (node (lf 6375858207) (lf 810731504266543128) (lf 6375858207) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 900819988549009462) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305045) (lf 1103489669972656136) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 891789696731185164) (lf 3490077) (lf 3490077)))) (node (node (node (lf 73735) (lf 3227993) (lf 828746999737548826) (lf 73735)) (node (lf 58827831894059) (lf 981870486714007580) (lf 58827831894059) (lf 58827831894059)) (node (lf 127008023109831) (lf 918839884616663104) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 1103478676735262756) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 981870490002604060) (lf 7305766433879904206896) (lf 3288473609)) (node (lf 62126769446957) (lf 1053936877918699564) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302214727) (lf 1117002666804641864) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 1103486374658949176) (lf 811059) (lf 811059))) (node (node (lf 48932092846089) (lf 1117012563684425818) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772813337) (lf 8412670159695316156468) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967038163) (lf 9150639022727563657306) (lf 14967038163) (lf 14967038163)) (node (lf 1040481) (lf 7231871349203642138632) (lf 1040481) (lf 1040481))) (node (node (lf 2886000675) (lf 7822284261949826400280) (lf 2886000675) (lf 2886000675)) (node (lf 35737953509409) (lf 8634058111277509328950) (lf 35737953509409) (lf 35737953509409)) (node (lf 105785658228184424664121374) (lf 1130493675819008012) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195179) (lf 828739303156154380) (lf 3195179) (lf 3195179)))) (node (node (node (lf 352267) (lf 3457381) (lf 101160975794208) (lf 352267)) (node (lf 24741897609229) (lf 8265042150715703230492) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512069) (lf 981890279399964736) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 1103478676869480486) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1728659) (lf 94566456066055) (lf 1071957873766629432) (lf 1728659)) (node (lf 3691421747) (lf 8486484153190006341676) (lf 3691421747) (lf 3691421747)) (node (lf 13893214409) (lf 8634040113371674230868) (lf 13893214409) (lf 13893214409)) (node (lf 1728691) (lf 1130514569895690302) (lf 1728691) (lf 1728691))) (node (node (lf 85232590831888008332066826) (lf 8456634379) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639129) (lf 1026919679543509044) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332425) (lf 1053967665586847844) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 8781532959386884407304) (lf 3318163) (lf 3318163))) (node (node (lf 12148056227) (lf 7822338305145354944536) (lf 12148056227) (lf 12148056227)) (node (lf 13356277955) (lf 900825483422728250) (lf 13356277955) (lf 13356277955)) (node (lf 15101321437) (lf 1103472078591655956) (lf 15101321437) (lf 15101321437)) (node (lf 3506485) (lf 8781343814799604269076) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 155653) (lf 3211577) (lf 882786895388737556) (lf 155653)) (node (lf 12148121765) (lf 8486457120597125791768) (lf 12148121765) (lf 12148121765)) (node (lf 14161600707) (lf 1008911876090232890) (lf 14161600707) (lf 14161600707)) (node (lf 6778806339) (lf 1130504671472320532) (lf 6778806339) (lf 6778806339))) (node (node (lf 1663115) (lf 3424615) (lf 107758045659168) (lf 1663115)) (node (lf 97318390292645) (lf 900805695837372444) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512009) (lf 8634085138372831739968) (lf 13490512009) (lf 13490512009)) (node (lf 131407411962059) (lf 1130507971215212582) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46731190509587) (lf 981883684142137396) (lf 909831584239665214) (lf 46731190509587)) (node (lf 12282405043) (lf 1008900882987483180) (lf 12282405043) (lf 12282405043)) (node (lf 15101173905) (lf 9150566961834990714964) (lf 15101173905) (lf 15101173905)) (node (lf 2007221) (lf 1130534361105285182) (lf 2007221) (lf 2007221))) (node (node (lf 981870491076804746) (lf 702645108646051864) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12416622745) (lf 1053941277307781172) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865689) (lf 9150639029324633423974) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 5682263784414951669772) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3227973) (lf 855765298966937620) (lf 1597579)) (node (lf 12282290339) (lf 9150611964845915668504) (lf 12282290339) (lf 12282290339)) (node (lf 125907840311491) (lf 117655261069370) (lf 125907840311491) (lf 125907840311491)) (node (lf 195719848542244) (lf 1130512368456482842) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 112711552966797) (lf 3375481) (lf 6789194543922755797030) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 8486511165991677591580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129206509478091) (lf 918844282663174216) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856929895) (lf 1130507971483648042) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136316053) (lf 128652189450298) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 8412535051706494795828) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916739) (lf 1053958869493825620) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 1130525565817438282) (lf 16577781943) (lf 16577781943))) (node (node (lf 846763051944411276) (lf 6715425574329711493144) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 7527136373262611120182) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 1130493675550572552) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195157) (lf 6272586616372495335436) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 738675007189975066) (lf 9463472261)) (node (lf 1515685) (lf 8412526031313100505116) (lf 1515685) (lf 1515685)) (node (lf 56630151028807) (lf 136347495825466) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911075) (lf 134703328296992) (lf 16040911075) (lf 16040911075))) (node (node (lf 1433745) (lf 83572212875288) (lf 828755795830571050) (lf 1433745)) (node (lf 12819243183) (lf 7822230229749414133804) (lf 12819243183) (lf 12819243183)) (node (lf 13758980293) (lf 1008916275210747976) (lf 13758980293) (lf 13758980293)) (node (lf 131407344877774) (lf 1130507971886301232) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14362542226) (lf 954873077803057159) (lf 14362542226) (lf 14362542226)) (node (lf 12416639143) (lf 7822320306140008218676) (lf 12416639143) (lf 12416639143)) (node (lf 1098999269653364932) (lf 9150639020528540401750) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1941693) (lf 7010456377123196321800) (lf 1941693) (lf 1941693))) (node (node (lf 53330676293661) (lf 819738702581776408) (lf 53330676293661) (lf 53330676293661)) (node (lf 105565935550638) (lf 9150503894947532996662) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832738461) (lf 1130514566271811592) (lf 14832738461) (lf 14832738461)) (node (lf 3277089) (lf 738667310608580620) (lf 3277089) (lf 3277089)))) (node (node (node (lf 79791760533807327459983364) (lf 3440987) (lf 891797394520850458) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 85770363158556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1035945575865442498) (lf 954868681635692608) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16711999717) (lf 1103489671851704356) (lf 16711999717) (lf 16711999717))) (node (node (lf 11879456905) (lf 85771236130844) (lf 891809489148756016) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 864785694911365164) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449862223) (lf 9150548943038434689100) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 1103492971728814136) (lf 2007251) (lf 2007251))) (node (node (lf 101715094446217) (lf 1117018061242564708) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542169) (lf 963869283820683316) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553951430) (lf 1026943867859796064) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 925793) (lf 765686709349597192) (lf 925793) (lf 925793))) (node (node (lf 11476983971) (lf 864774698855563288) (lf 11476983971) (lf 11476983971)) (node (lf 106115691389105) (lf 1026920778115612726) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025162959) (lf 1130507969470382092) (lf 123710025162959) (lf 123710025162959)) (node (lf 3457325) (lf 8781532961585907662860) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3440955) (lf 6789140490831622602772) (lf 286731)) (node (lf 15369412773) (lf 8043744270026546003992) (lf 15369412773) (lf 15369412773)) (node (lf 8338874188302428700867) (lf 105560632983610) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772459235) (lf 1103492969312894996) (lf 15772459235) (lf 15772459235))) (node (node (lf 42334217674757) (lf 3441003) (lf 6789149506826970382372) (lf 42334217674757)) (node (lf 95119232770189) (lf 8412670146501176623132) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646729) (lf 1026926275673751616) (lf 1646729) (lf 1646729)) (node (lf 9224444023324234498218) (lf 1130512369261789222) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 46732801187861) (lf 98965375664180) (lf 999906875724726340) (lf 46732801187861)) (node (lf 12282388627) (lf 9150620983040286703660) (lf 12282388627) (lf 12282388627)) (node (lf 113263389507728) (lf 1008922872280514644) (lf 113263389507728) (lf 113263389507728)) (node (lf 8121147479) (lf 134703328460868) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 7895909108658213191704) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 864791188308705334) (lf 16711688377) (lf 16711688377)) (node (lf 66526426767385) (lf 1117019159881777254) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 6272559594774731063308) (lf 3195149) (lf 3195149)))) (node (node (node (lf 873787397950750852) (lf 3211591) (lf 909808494495481876) (lf 873787397950750852)) (node (lf 11879637157) (lf 9150638986443679940632) (lf 11879637157) (lf 11879637157)) (node (lf 125908377215173) (lf 1053962166686400570) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789637) (lf 1130534358689366042) (lf 15369789637) (lf 15369789637))) (node (node (lf 7527046286980976582794) (lf 3539321) (lf 7453313359374526644262) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 1026906484464451612) (lf 3288719403) (lf 3288719403)) (node (lf 129207314800843) (lf 8265096218100487585864) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574799) (lf 1130512369530224682) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136283269) (lf 918839886428602432) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 819754096684089396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569923) (lf 981902374027870294) (lf 14698569923) (lf 14698569923)) (node (lf 8120901689) (lf 134706147213400) (lf 8120901689) (lf 8120901689))) (node (node (lf 8117414155484147122316) (lf 7822230218754297856024) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 8265006136212335362102) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 1130496974085505032) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162395) (lf 7305604284502109274124) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 7010528444612839030810) (lf 10000375941)) (node (lf 1515657) (lf 810733703289798684) (lf 1515657) (lf 1515657)) (node (lf 98531217785703672605851654) (lf 7896107289032050409536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 138002265882656) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695919) (lf 85765799510023) (lf 7305793452179133595690) (lf 1695919)) (node (lf 16040452267) (lf 8633895976193365557292) (lf 16040452267) (lf 16040452267)) (node (lf 14832738501) (lf 9150611991234194735176) (lf 14832738501) (lf 14832738501)) (node (lf 131407076245678) (lf 1130512369932877872) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1253401) (lf 116555749425159) (lf 1253401) (lf 1253401)) (node (lf 12819292327) (lf 900818889976905780) (lf 12819292327) (lf 12819292327)) (node (lf 1098999269653250196) (lf 1117010363788755030) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8523735135) (lf 891787497707929608) (lf 8523735135) (lf 8523735135))) (node (node (lf 87046200935750735069642768) (lf 954846689523875864) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819284142) (lf 9150539923744552026166) (lf 12819284142) (lf 12819284142)) (node (lf 69825498701911) (lf 1130525561388253192) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162407) (lf 7453250294686092181516) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10268778629) (lf 3211615) (lf 90165859352608) (lf 10268778629)) (node (lf 8633859947400709554314) (lf 8265006121918684200988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 963875880890449984) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892553) (lf 1130514568150859812) (lf 1892553) (lf 1892553))) (node (node (lf 1812111379) (lf 963864887586111532) (lf 7305766438277950718008) (lf 1812111379)) (node (lf 12953460911) (lf 900814491930394668) (lf 12953460911) (lf 12953460911)) (node (lf 1958095) (lf 1035940071998275660) (lf 1958095) (lf 1958095)) (node (lf 2023635) (lf 1103503966845255736) (lf 2023635) (lf 2023635))) (node (node (lf 50029859676187) (lf 128652189499498) (lf 50029859676187) (lf 50029859676187)) (node (lf 11511308769138242404376) (lf 981883682330198068) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 48934106603545) (lf 1035951068054077536) (lf 48934106603545) (lf 48934106603545)) (node (lf 3187075) (lf 7453313342881852227592) (lf 3187075) (lf 3187075))) (node (node (lf 15235113123) (lf 7822320290746845429784) (lf 15235113123) (lf 15235113123)) (node (lf 106115624304816) (lf 9150620988537844842550) (lf 106115624304816) (lf 106115624304816)) (node (lf 123160269373646) (lf 1130514566540247052) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244337) (lf 6051225691885624573972) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548899) (lf 3211583) (lf 6789167512429386874900) (lf 548899)) (node (lf 125906229436549) (lf 963853891597418520) (lf 125906229436549) (lf 125906229436549)) (node (lf 55530505183301) (lf 1008916274136809530) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 137999044313114) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 3309935) (lf 792723700276658212) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 954848891365916700) (lf 130304007577765) (lf 130304007577765)) (node (lf 58829979623499) (lf 1035933474928508992) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726117) (lf 137999850078246) (lf 15906726117) (lf 15906726117))) (node (node (lf 117108257235091) (lf 1008906381418037302) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638464533) (lf 1053936879261270060) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 9150611997831264501844) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 1130534361507938372) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888187405) (lf 9150287705672744402968) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 1008906378532044854) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 136347898544240) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 7231790286609372577804) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 765696601867157530) (lf 2483101701)) (node (lf 11879637129) (lf 1116976278928293912) (lf 11879637129) (lf 11879637129)) (node (lf 125907840311429) (lf 123153758814266) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 137999849668640) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385041) (lf 3359103) (lf 7231979452087373643814) (lf 385041)) (node (lf 3154468903) (lf 1035913683719208988) (lf 3154468903) (lf 3154468903)) (node (lf 8634058124478226456714) (lf 954873080621727816) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438324303) (lf 138000118513706) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7822230218758660702340) (lf 981890281211904064) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638441930791) (lf 7822284277342989189172) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972369477) (lf 1008923971792142422) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056411) (lf 630578720528236552) (lf 2056411) (lf 2056411))) (node (node (lf 6375612447) (lf 8486313005409049673752) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956079) (lf 864791191529979958) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832853205) (lf 1130504670667014152) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 828739301008474124) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 7305703371390492999706) (lf 13221666949)) (node (lf 32438613270563) (lf 864776894657544220) (lf 32438613270563) (lf 32438613270563)) (node (lf 118211393167559) (lf 9150485886046581620800) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 138004682096672) (lf 15503777959) (lf 15503777959))) (node (node (lf 2214731789) (lf 900805696709787676) (lf 828759094365454384) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 864785690750566444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906480269) (lf 1035937873914544200) (lf 15906480269) (lf 15906480269)) (node (lf 974931) (lf 1130525564072607792) (lf 974931) (lf 974931))) (node (node (lf 31338296188937) (lf 1053962166686400519) (lf 31338296188937) (lf 31338296188937)) (node (lf 9076653869361651925158) (lf 918833288486420532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856315822162) (lf 1035947768579670106) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 14093884494345342271550) (lf 7453223270889304653832) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1335331) (lf 1116976278525132824) (lf 1335331) (lf 1335331)) (node (lf 35738356162593) (lf 963870383332311094) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451407) (lf 1130484879725854732) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309863) (lf 7010591487311040937996) (lf 3309863) (lf 3309863)))) (node (node (node (lf 900803498022609028) (lf 3375461) (lf 96762929217568) (lf 900803498022609028)) (node (lf 1417261) (lf 864776898818342940) (lf 1417261) (lf 1417261)) (node (lf 12101460469257547055112) (lf 8412697187890150195264) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2040009) (lf 1103512761596231716) (lf 2040009) (lf 2040009))) (node (node (lf 14161191059) (lf 1053936880133685292) (lf 891813887195267128) (lf 14161191059)) (node (lf 12953460881) (lf 963864885774172204) (lf 12953460881) (lf 12953460881)) (node (lf 14966972615) (lf 112158642667596) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 1103489673596534846) (lf 2056371) (lf 2056371))) (node (node (lf 50031738740763) (lf 136347495825415) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526455) (lf 1008905281033994292) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882121) (lf 1117015861346893920) (lf 66526426882121) (lf 66526426882121)) (node (lf 3252619) (lf 7305766411889671651336) (lf 3252619) (lf 3252619))) (node (node (lf 10773132750418740527108) (lf 900803495874592792) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4765294659) (lf 1116992771199991862) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 1130488178797658132) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391797) (lf 7231817312605183361044) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 7231952420594004721684) (lf 1335429)) (node (lf 10846928735012479320070) (lf 1008889886931681304) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926090784102505085681668) (lf 1117004865827602490) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8634112179769926238370) (lf 1130500273828397082) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112711552868493) (lf 3473779) (lf 7305793448880598712356) (lf 112711552868493)) (node (lf 130303739076749) (lf 8265123215508996046876) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291179273090748661770) (lf 1053947874377547840) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 1130534359494672422) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339658901) (lf 105562444922938) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387137825643986964) (lf 7084369478396991160372) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107586627) (lf 9150621005030519259220) (lf 6107586627) (lf 6107586627)) (node (lf 16712130791) (lf 1130525565549002822) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 7822194189957278826520) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414162721943142426) (lf 100063074795574) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 1130488177992351752) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260687) (lf 8191020978444014092300) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 891797393312579610) (lf 4630618117)) (node (lf 12416589989) (lf 7822194192156302082076) (lf 12416589989) (lf 12416589989)) (node (lf 8412634141899923931268) (lf 126451354222650) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808136231) (lf 134702522892320) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647199) (lf 810731505138958360) (lf 6789194546121779052586) (lf 647199)) (node (lf 7449468967) (lf 1053928083168247836) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 9150548940839411433544) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361578709332299202606) (lf 1130534359763107882) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14429659283) (lf 1116998270033264704) (lf 14429659283) (lf 14429659283)) (node (lf 12416639155) (lf 8486367063997741006900) (lf 12416639155) (lf 12416639155)) (node (lf 1531270608053633044) (lf 1026938371241181270) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 6051225685288554807304) (lf 2007277) (lf 2007277))) (node (node (lf 18144022470681) (lf 7084369463003828371480) (lf 18144022470681) (lf 18144022470681)) (node (lf 96114251527134608856825886) (lf 9150485880549023481910) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305037) (lf 1130511267736879112) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 76971719786508) (lf 3522845) (lf 3522845)))) (node (node (node (lf 319495) (lf 3277145) (lf 8781478926086960513050) (lf 319495)) (node (lf 58827831861283) (lf 1008892084880883740) (lf 58827831861283) (lf 58827831861283)) (node (lf 963883583378350274) (lf 9150503900445091135552) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 135805726941383) (lf 1130500274499485732) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288604689) (lf 1008892087766876188) (lf 855780692129726512) (lf 3288604689)) (node (lf 62125695672337) (lf 94566456180780) (lf 62125695672337) (lf 62125695672337)) (node (lf 6375989323) (lf 109959619412040) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 1130507972423172152) (lf 679987) (lf 679987))) (node (node (lf 10330573028833030774804) (lf 119856096591962) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 66524279136309) (lf 8486457135990288580660) (lf 66524279136309) (lf 66524279136309)) (node (lf 14430134471) (lf 1053962168028708954) (lf 14430134471) (lf 14430134471)) (node (lf 1040449) (lf 7305658325498614562824) (lf 1040449) (lf 1040449))) (node (node (lf 3422871587) (lf 7896071238244798824472) (lf 3422871587) (lf 3422871587)) (node (lf 4362543153) (lf 981884782781349942) (lf 4362543153) (lf 4362543153)) (node (lf 105785658228184424395685918) (lf 1130494775330652172) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244331) (lf 8781478918390379118604) (lf 3244331) (lf 3244331)))) (node (node (node (lf 614411) (lf 3506533) (lf 1071957873766367264) (lf 614411)) (node (lf 26941055082509) (lf 8412616103305648078876) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 9150566950839874437184) (lf 13490512069) (lf 13490512069)) (node (lf 58830516477995) (lf 1130500274633703462) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161240211) (lf 94567329153068) (lf 7305793463174249873470) (lf 14161240211)) (node (lf 3959857203) (lf 8634058105779951190060) (lf 3959857203) (lf 3959857203)) (node (lf 15101190349) (lf 963886876006727764) (lf 15101190349) (lf 15101190349)) (node (lf 9224480056518695862450) (lf 134702925807678) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957989897477251082) (lf 9329164400) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622839) (lf 1035926877858742324) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 1117018059967430756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 891787498916200456) (lf 3350935) (lf 3350935))) (node (node (lf 15369281699) (lf 7896161310237346398232) (lf 15369281699) (lf 15369281699)) (node (lf 13624713411) (lf 918839882200645690) (lf 13624713411) (lf 13624713411)) (node (lf 15101313244) (lf 1103473178103300116) (lf 15101313244) (lf 15101313244)) (node (lf 3522869) (lf 738671705165398036) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286725) (lf 3277113) (lf 891794094777696276) (lf 286725)) (node (lf 11611185285) (lf 954846691403137048) (lf 11611185285) (lf 11611185285)) (node (lf 15235342531) (lf 1026926274868150330) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 1103486372243030036) (lf 7181492323) (lf 7181492323))) (node (node (lf 1155085) (lf 3457383) (lf 108857557303328) (lf 1155085)) (node (lf 103915728511147) (lf 7822338307344378200092) (lf 103915728511147) (lf 103915728511147)) (node (lf 1646789) (lf 1008911877164236864) (lf 1646789) (lf 1646789)) (node (lf 131407411962027) (lf 1103489671985922086) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 29139004497941) (lf 1008905281906409524) (lf 1071961172301512766) (lf 29139004497941)) (node (lf 12148170915) (lf 1026915280557473836) (lf 12148170915) (lf 12148170915)) (node (lf 15101141137) (lf 981901275455766612) (lf 15101141137) (lf 15101141137)) (node (lf 2023543) (lf 1103490773510832196) (lf 2023543) (lf 2023543))) (node (node (lf 119857237680266) (lf 7084252369413516525592) (lf 119857237680266) (lf 119857237680266)) (node (lf 16711622837) (lf 1116991671688364084) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769417) (lf 1053968765098475622) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 666609712812425228) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3260741) (lf 7305793440084505690132) (lf 1335443)) (node (lf 12282355879) (lf 1026904286380720152) (lf 12282355879) (lf 12282355879)) (node (lf 125908377182403) (lf 117656200593466) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 1130514567479771162) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 7010591501604692099110) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 1008892085954936860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120410282221763) (lf 9150503904843137646664) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574827) (lf 1103489672254357546) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516339626117) (lf 9329049658) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 8486322028001467220020) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 1117009263874408532) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 1130534361910591562) (lf 16577650871) (lf 16577650871))) (node (node (lf 990878240020267148) (lf 810731499703140376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 7822284278442500816950) (lf 12685058205) (lf 12685058205)) (node (lf 122610245001371) (lf 1103473177297993736) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 6789095450437302304780) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 6789149501329412243482) (lf 10000343173)) (node (lf 1351817) (lf 8486313007608072929308) (lf 1351817) (lf 1351817)) (node (lf 56630687899719) (lf 8456634426) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007367) (lf 138001863180320) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695889) (lf 774704907143184412) (lf 8781478934883053535274) (lf 1695889)) (node (lf 16040468655) (lf 819749694074175532) (lf 16040468655) (lf 16040468655)) (node (lf 13758980237) (lf 9150593976835685220424) (lf 13758980237) (lf 13758980237)) (node (lf 131407344877742) (lf 1103489672657010736) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117659959230610) (lf 1117004867103031372) (lf 117659959230610) (lf 117659959230610)) (node (lf 16577405111) (lf 8265042163909842763828) (lf 16577405111) (lf 16577405111)) (node (lf 1098999269653364884) (lf 1053959969005453398) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1810621) (lf 7305604282303086018568) (lf 1810621) (lf 1810621))) (node (node (lf 35736342700049) (lf 9150404799263056248856) (lf 35736342700049) (lf 35736342700049)) (node (lf 12886466742) (lf 918834387998048310) (lf 12886466742) (lf 12886466742)) (node (lf 1826911) (lf 134699301928968) (lf 1826911) (lf 1826911)) (node (lf 3293473) (lf 6789149493632830849036) (lf 3293473) (lf 3293473)))) (node (node (node (lf 9740205138888510980100) (lf 3490139) (lf 8781541976481743814682) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 7379562406379015110684) (lf 129204361732267) (lf 129204361732267)) (node (lf 1646665) (lf 9150539929242110165056) (lf 1646665) (lf 1646665)) (node (lf 15504023753) (lf 1103490771363348516) (lf 15504023753) (lf 15504023753))) (node (node (lf 1187977) (lf 900814492802809900) (lf 999895880608448560) (lf 1187977)) (node (lf 91882494649641645491191824) (lf 7822320301741961707564) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1695947) (lf 9150593979034708475980) (lf 1695947) (lf 1695947)) (node (lf 2007219) (lf 1130514569493037112) (lf 2007219) (lf 2007219))) (node (node (lf 101165338624136) (lf 125353654730852) (lf 101165338624136) (lf 101165338624136)) (node (lf 66524816023605) (lf 9150548929844295155764) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287348821) (lf 9150612004428334268512) (lf 53332287348821) (lf 53332287348821)) (node (lf 925761) (lf 7305703361494888349704) (lf 925761) (lf 925761))) (node (node (lf 12013854883) (lf 9150449835259330035736) (lf 12013854883) (lf 12013854883)) (node (lf 106115557171377) (lf 9150611981338590085174) (lf 106115557171377) (lf 106115557171377)) (node (lf 122610245099727) (lf 1103489670241091596) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522861) (lf 891789697939456012) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548875) (lf 3473723) (lf 738671708655091732) (lf 548875)) (node (lf 15369281669) (lf 8265105198911463276568) (lf 15369281669) (lf 15369281669)) (node (lf 1613893) (lf 1116998268757737530) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 134700107235348) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217805837) (lf 3457387) (lf 6789167521225479897124) (lf 42334217805837)) (node (lf 103915460059277) (lf 8486457122796149047324) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663051) (lf 9150611986836148224064) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1103492970520854566) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83417800140907063963435012) (lf 864791193341919286) (lf 1071964470836396100) (lf 83417800140907063963435012)) (node (lf 819754100241744018) (lf 1035922480751755308) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123159128408208) (lf 9150593983432754987092) (lf 123159128408208) (lf 123159128408208)) (node (lf 8121147447) (lf 138001863344196) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236565) (lf 8412417942723020161048) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184537) (lf 900819985864540214) (lf 136902151184537) (lf 136902151184537)) (node (lf 103971162662587912732344344) (lf 1117021358502314090) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244301) (lf 6493920523659648335884) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3227975) (lf 999880487445659668) (lf 1089541)) (node (lf 12416508069) (lf 1053925884144992280) (lf 12416508069) (lf 12416508069)) (node (lf 117111478853765) (lf 119855223881786) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789605) (lf 134701180551200) (lf 15369789605) (lf 15369789605))) (node (node (lf 7527046286980775231620) (lf 3187075) (lf 828753596807315494) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 9150611967044938924060) (lf 3288719399) (lf 3288719399)) (node (lf 129207314768067) (lf 8486457146985404858440) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324327) (lf 1103492970789290026) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6641530511650192507012) (lf 954868679756480519) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 954862082686664756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569875) (lf 9150566962934502342742) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264353848) (lf 138004682096728) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 990895282651824268) (lf 7896017195049270280216) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 35738356244535) (lf 8412580088802280210486) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224362949183415074970) (lf 1103478674856214536) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195163) (lf 693631314334793740) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 7305676349792728727578) (lf 11074117765)) (node (lf 828759099600830600) (lf 7084369465202851627036) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821732469624815622) (lf 8043681241621995257920) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 16442392608) (lf 16040911015) (lf 16040911015))) (node (node (lf 113261375783050) (lf 85771235573788) (lf 882798991359115306) (lf 113261375783050)) (node (lf 12819226791) (lf 819749697698054188) (lf 12819226791) (lf 12819226791)) (node (lf 15906480325) (lf 1026930674659786824) (lf 15906480325) (lf 15906480325)) (node (lf 1076488969238724782) (lf 1130514568956166192) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 18143619751945) (lf 1117009265149542484) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322663) (lf 7822338320538517733428) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 8412724223781565628506) (lf 1761367) (lf 1761367)) (node (lf 8523735103) (lf 74772696530952) (lf 8523735103) (lf 8523735103))) (node (node (lf 87046201075363972919820304) (lf 981868287690752024) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1581121) (lf 954863185017077814) (lf 1581121) (lf 1581121)) (node (lf 69825498701903) (lf 1103512759717183496) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211559) (lf 765688908372852748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13490004101) (lf 3277151) (lf 828753594659684384) (lf 13490004101)) (node (lf 1053937981860438154) (lf 8633941003393546321948) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 48933166948361) (lf 9150548936441364922432) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711983305) (lf 134701180977188) (lf 16711983305) (lf 16711983305))) (node (node (lf 1220755) (lf 981879282806915079) (lf 855785090176237624) (lf 1220755)) (node (lf 12953460909) (lf 954857686519414828) (lf 12953460909) (lf 12953460909)) (node (lf 13893198023) (lf 9150621000632472748108) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 1130525564609478712) (lf 2023603) (lf 2023603))) (node (node (lf 32437539397651) (lf 1117021359777448042) (lf 32437539397651) (lf 32437539397651)) (node (lf 11511308769138242387992) (lf 981883683269722164) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 53332287348809) (lf 9150639026026098540640) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 828737104132898824) (lf 3195139) (lf 3195139))) (node (node (lf 8338730055520019054755) (lf 7896107267041817853976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115624272048) (lf 1035927978309894198) (lf 106115624272048) (lf 106115624272048)) (node (lf 123160269340878) (lf 134699570364428) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260721) (lf 6272586620770541846548) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 765693306419363860) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 8265123213309972791320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 109958679560250) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 1130493676758532122) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017453136398098442) (lf 3482023) (lf 7010591500505180471332) (lf 81000834017453136398098442)) (node (lf 103915728511117) (lf 963856089681149980) (lf 103915728511117) (lf 103915728511117)) (node (lf 58829979639883) (lf 9150620994035402981440) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726093) (lf 1103503965637296166) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516339626131) (lf 1116992772475125814) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387139475112869924) (lf 1116987273641852972) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 5839167571) (lf 1026937271729553492) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 1130514570432561222) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279039888305635348) (lf 702645113209454616) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 32439015923739) (lf 1026920777309962294) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 1103458883646619656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 7305577262904345001996) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 828746997589868570) (lf 4630585349)) (node (lf 1450151) (lf 6641602571436743295004) (lf 1450151) (lf 1450151)) (node (lf 125908377182341) (lf 125351842578490) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 138000118136864) (lf 1892455) (lf 1892455))) (node (node (lf 647185) (lf 3383707) (lf 7305793449980110340134) (lf 647185)) (node (lf 4228243499) (lf 1035913684658733084) (lf 4228243499) (lf 4228243499)) (node (lf 8634058123378647646346) (lf 8043744296414825070664) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438291535) (lf 1103503965905731626) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7822230220957683957892) (lf 1008911878976176192) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11437512784544570728498) (lf 7896071253637961613364) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 48933972254741) (lf 9150593984532266614870) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056429) (lf 5682263782215928414216) (lf 2056429) (lf 2056429))) (node (node (lf 4228112411) (lf 810731503327019032) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148511) (lf 9150449851752004452406) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832853197) (lf 1103486371437723656) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 855760899175350284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 792718202718519322) (lf 13221798021)) (node (lf 58827831877675) (lf 900805692213379100) (lf 58827831877675) (lf 58827831877675)) (node (lf 118211393151171) (lf 900825487046672448) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143526599) (lf 1130494776941264932) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 918820095219302428) (lf 8781478938181588418608) (lf 3288473613)) (node (lf 1450033) (lf 900814488306401324) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 1053952271484534856) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 1103512762401538096) (lf 974899) (lf 974899))) (node (node (lf 48930482233353) (lf 1053962168901124186) (lf 48930482233353) (lf 48930482233353)) (node (lf 1515577) (lf 8043735278220454035508) (lf 1515577) (lf 1515577)) (node (lf 12618104419557713788998) (lf 1035947769519194202) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1040505) (lf 8781388844198808289288) (lf 1040505) (lf 1040505))) (node (node (lf 2617548835) (lf 83571339903000) (lf 2617548835) (lf 2617548835)) (node (lf 4362592305) (lf 9150548930943806783542) (lf 4362592305) (lf 4362592305)) (node (lf 69825364418639) (lf 1130488178260787212) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326247) (lf 7305739392490930634764) (lf 3326247) (lf 3326247)))) (node (node (node (lf 106507) (lf 3391845) (lf 855785088431357984) (lf 106507)) (node (lf 26941055131685) (lf 7822320292945868685340) (lf 26941055131685) (lf 26941055131685)) (node (lf 1477229061188665352) (lf 8486484164185122619456) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 136354878750920) (lf 1130534359360454692) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1269907) (lf 94567329038380) (lf 909828285704781880) (lf 1269907)) (node (lf 864788446912544912) (lf 9150548925446248644652) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714439) (lf 1117004866230616140) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 1130511271360757822) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707987) (lf 136347495825419) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115288719513) (lf 1026919678603984948) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106505241) (lf 1035953266137808996) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260675) (lf 855758701897170952) (lf 3260675) (lf 3260675))) (node (node (lf 10773348923200854310916) (lf 9150485864056349065240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033730115) (lf 100064014762038) (lf 5033730115) (lf 5033730115)) (node (lf 6510338081) (lf 134700106776596) (lf 6510338081) (lf 6510338081)) (node (lf 3424565) (lf 7305604288900155785236) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 7305739396888977145876) (lf 1597573)) (node (lf 10847144907794593103878) (lf 9150593950447406153752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115943859833552900) (lf 1008922871206674490) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 1130504671874973722) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 3506547) (lf 882795692824231972) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 8634058096983858167836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99740291233317385855918090) (lf 1116998268758130752) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 1130500274902138922) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525703317) (lf 119856096297018) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387139475112755220) (lf 7527091336166825705524) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6107586579) (lf 1035944470984310868) (lf 6107586579) (lf 6107586579)) (node (lf 16712130775) (lf 1130534361642156102) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914386186389) (lf 774702706307989528) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559221) (lf 1116992771199549494) (lf 12953559221) (lf 12953559221)) (node (lf 1558297154224209946) (lf 134699301470216) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293455) (lf 8781316788803793485836) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 84668301180954) (lf 2483200005)) (node (lf 11879620745) (lf 7084360458003596869660) (lf 11879620745) (lf 11879620745)) (node (lf 8412670170696942895236) (lf 126452293746746) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13208400242012121219142) (lf 138001057775648) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 647215) (lf 900803497686532120) (lf 792726998811541546) (lf 647215)) (node (lf 7449600047) (lf 1116978477548830748) (lf 7449600047) (lf 7449600047)) (node (lf 182524098199564) (lf 963880279876485192) (lf 182524098199564) (lf 182524098199564)) (node (lf 110621361574202983892762670) (lf 1103483075587145776) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14429905049) (lf 105561572507655) (lf 14429905049) (lf 14429905049)) (node (lf 105015777091751) (lf 864790092018352180) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531272257522401300) (lf 1035945569556414550) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007261) (lf 6272586614173472079880) (lf 2007261) (lf 2007261))) (node (node (lf 35736342749213) (lf 7379517368183718068248) (lf 35736342749213) (lf 35736342749213)) (node (lf 96114251527134608588390430) (lf 900819989488533558) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101304989) (lf 1103490769484300296) (lf 15101304989) (lf 15101304989)) (node (lf 3178785) (lf 6789140486433576091660) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3293529) (lf 7453340374375221149722) (lf 581639)) (node (lf 90067113590792198824411146) (lf 1053928081825677340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1035941177416278210) (lf 7896161332227578953792) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 135805726941351) (lf 1103483074781839396) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9731940489) (lf 1053928084040663068) (lf 8781505959779352690736) (lf 9731940489)) (node (lf 62126769446929) (lf 8043645201829859950636) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449731147) (lf 1117002667207360584) (lf 7449731147) (lf 7449731147)) (node (lf 1666396739890462770) (lf 1103489673193881656) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10268876937) (lf 123154631360608) (lf 10268876937) (lf 10268876937)) (node (lf 35737953558553) (lf 954862084565925940) (lf 35737953558553) (lf 35737953558553)) (node (lf 14967038151) (lf 1117012562409291866) (lf 14967038151) (lf 14967038151)) (node (lf 991345) (lf 747672310840082440) (lf 991345) (lf 991345))) (node (node (lf 11476967587) (lf 8043645190834743672856) (lf 11476967587) (lf 11476967587)) (node (lf 4362477601) (lf 1008906379606097974) (lf 4362477601) (lf 4362477601)) (node (lf 105785658223678075989245982) (lf 1130496974353940492) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260715) (lf 7231979437793722482700) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1155211) (lf 3539301) (lf 891817184522125344) (lf 1155211)) (node (lf 1351106279510458404) (lf 8633977032190565351452) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 110514274869385) (lf 981890280339488832) (lf 110514274869385) (lf 110514274869385)) (node (lf 1630363545429098570) (lf 1103483074916057126) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1220629) (lf 819754097556504628) (lf 882809986475393086) (lf 1220629)) (node (lf 3557187619) (lf 981879285223211052) (lf 3557187619) (lf 3557187619)) (node (lf 15101190345) (lf 9150548947436481200212) (lf 15101190345) (lf 15101190345)) (node (lf 2040053) (lf 138001460691006) (lf 2040053) (lf 2040053))) (node (node (lf 85232590957989897410068490) (lf 136347898544139) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136901614297241) (lf 9150620987438333214772) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287332377) (lf 125352782200932) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 8781541966586139164680) (lf 3178761) (lf 3178761))) (node (node (lf 99517413499043) (lf 8043735262827291246616) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 954868679756480570) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1130494775867523092) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 765693303332274196) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 81369766297620) (lf 548869)) (node (lf 15369347237) (lf 9150539907251877609496) (lf 15369347237) (lf 15369347237)) (node (lf 14161633475) (lf 1035933474257109050) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 1103489670777962516) (lf 6913024067) (lf 6913024067))) (node (node (lf 42333143965709) (lf 3359083) (lf 1071965570347876384) (lf 42333143965709)) (node (lf 97318390292621) (lf 9150503880653881835548) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490495625) (lf 9150593972437638709312) (lf 13490495625) (lf 13490495625)) (node (lf 131407411765419) (lf 1130511269750145062) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46731190542357) (lf 98965375549492) (lf 891820484265033796) (lf 46731190542357)) (node (lf 12148170899) (lf 8634112148975479734316) (lf 12148170899) (lf 12148170899)) (node (lf 123159128408264) (lf 8486511196778003169364) (lf 123159128408264) (lf 123159128408264)) (node (lf 8523817079) (lf 1130512371275055172) (lf 8523817079) (lf 8523817079))) (node (node (lf 981870491076804746) (lf 7379400274593406222360) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 136901614280857) (lf 98964503134260) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332287234073) (lf 1117019159479058534) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326217) (lf 6051198665889813790732) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3342661) (lf 882786896731209748) (lf 1597587)) (node (lf 15503646887) (lf 1035911484695953432) (lf 15503646887) (lf 15503646887)) (node (lf 117111747322053) (lf 1008926169741606970) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603336999258325028) (lf 137999044771866) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 7231952430489609371686) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 9150593952646429409308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129206375243971) (lf 918844283602698312) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929871) (lf 1130511270018580522) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117108525670533) (lf 136348770959418) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759972) (lf 819754095744565300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698602707) (lf 116556689178708) (lf 14698602707) (lf 14698602707)) (node (lf 1117028512710705334) (lf 134705073340504) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 990895282651873428) (lf 7084360455804573614104) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 7896071254737473241142) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675210) (lf 1130494775062216712) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277077) (lf 7010456379322219577356) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 747682206444732442) (lf 11074084997)) (node (lf 1515697) (lf 810733702350274588) (lf 1515697) (lf 1515697)) (node (lf 56630687948871) (lf 136347898544186) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007335) (lf 134703462531104) (lf 15504007335) (lf 15504007335))) (node (node (lf 1433739) (lf 810733704162213916) (lf 855777393594843178) (lf 1433739)) (node (lf 11745452199) (lf 7084369473998944649260) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849541) (lf 1008916276150272072) (lf 121509793849541) (lf 121509793849541)) (node (lf 1076488969238724782) (lf 1130511270421233712) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14362787992) (lf 112159515197516) (lf 14362787992) (lf 14362787992)) (node (lf 105015642841255) (lf 900818889037381684) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098995421161226388) (lf 1117010363386036310) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1126034063100707004) (lf 7453178234893030866952) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 53330676293657) (lf 819738703521300504) (lf 53330676293657) (lf 53330676293657)) (node (lf 12886466734) (lf 8265096208204882935862) (lf 12886466734) (lf 12886466734)) (node (lf 53332690034775) (lf 137997836812296) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178789) (lf 747674509863337996) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205143286557491204) (lf 3539291) (lf 909811793030365210) (lf 9740205143286557491204)) (node (lf 129204227498147) (lf 7822284264148849655836) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933166964805) (lf 954868682575216704) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892581) (lf 1130512369127571492) (lf 1892581) (lf 1892581))) (node (node (lf 1450129) (lf 954857684640038919) (lf 1071953475720118320) (lf 1450129)) (node (lf 11216124835161333678096) (lf 900814490990870572) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1695943) (lf 1026932872743518284) (lf 1695943) (lf 1695943)) (node (lf 2056439) (lf 134702523154488) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 126452293746699) (lf 1269787) (lf 1269787)) (node (lf 66524279119897) (lf 963869284760207412) (lf 66524279119897) (lf 66524279119897)) (node (lf 48934106603593) (lf 1026943868799320160) (lf 48934106603593) (lf 48934106603593)) (node (lf 794689) (lf 792708307113869320) (lf 794689) (lf 794689))) (node (node (lf 15235080355) (lf 864774699795087384) (lf 15235080355) (lf 15235080355)) (node (lf 869299194305118384) (lf 1026920779055136822) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1008928926708973774) (lf 1103490769752735756) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178801) (lf 8781541968785162420236) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 6789149498030877360148) (lf 286739)) (node (lf 99517413499013) (lf 963853890657894424) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530236715075) (lf 105561572507706) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789603) (lf 1130525562193559572) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 3244399) (lf 765702102512386084) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 954848890426392604) (lf 103915728511141) (lf 103915728511141)) (node (lf 58829174317131) (lf 1026926276613275712) (lf 58829174317131) (lf 58829174317131)) (node (lf 9224435015574619766954) (lf 1130514568285077542) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 83418980732527781374738436) (lf 954863185889493046) (lf 999907975236354118) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 1053936878321745964) (lf 1482805) (lf 1482805)) (node (lf 123159128375440) (lf 1008922873220038740) (lf 123159128375440) (lf 123159128375440)) (node (lf 8523800679) (lf 1130525565414785092) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236557) (lf 8486204919017992585240) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 954863182198292534) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297584074776) (lf 128651317084266) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3260685) (lf 6789068428839538032652) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3260743) (lf 1071938082557329428) (lf 872488965)) (node (lf 11208532105) (lf 1116976278525575192) (lf 11208532105) (lf 11208532105)) (node (lf 125908377247941) (lf 123152819290170) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 137999715434528) (lf 15906676901) (lf 15906676901))) (node (node (lf 139275) (lf 3219847) (lf 8191183122324250886182) (lf 139275)) (node (lf 4228259887) (lf 1026906485403975708) (lf 4228259887) (lf 4228259887)) (node (lf 8043708269824413548682) (lf 954873079682203720) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076833871) (lf 1130514568553513002) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7822122132367603810436) (lf 954868683447631936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424645268) (lf 98964502691892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8043744303020015894674) (lf 981902374967394390) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905708437688) (lf 1130534363252768862) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214846491) (lf 8043591147639215128600) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956091) (lf 8486367065097252634678) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956382669815962) (lf 1130500272620437512) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 738667307118886924) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 765696604954247194) (lf 13221601413)) (node (lf 1400875) (lf 819740901605031964) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848774) (lf 8265042170506912530496) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577781959) (lf 16845045792) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187857) (lf 864776894657298439) (lf 891806190613872682) (lf 1187857)) (node (lf 16040452263) (lf 9150404810258172526636) (lf 16040452263) (lf 16040452263)) (node (lf 13758931085) (lf 8634112164368642523208) (lf 13758931085) (lf 13758931085)) (node (lf 7584210993) (lf 134701986283568) (lf 7584210993) (lf 7584210993))) (node (node (lf 48930482233365) (lf 116557561708628) (lf 48930482233365) (lf 48930482233365)) (node (lf 16577454263) (lf 918833287546896436) (lf 16577454263) (lf 16577454263)) (node (lf 52232775721031) (lf 9150593986731289870426) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523604031) (lf 6125057697579801018376) (lf 8523604031) (lf 8523604031))) (node (node (lf 87046201075363972919787536) (lf 1008889885857628184) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356228145) (lf 8412679167994082541622) (lf 35738356228145) (lf 35738356228145)) (node (lf 52232909938767) (lf 1130534357481406472) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227943) (lf 6789194529629104635916) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10268844169) (lf 3318163) (lf 93464394285088) (lf 10268844169)) (node (lf 1053936882281627786) (lf 864776897878818844) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1477229061188665412) (lf 963875881829974080) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2040037) (lf 1103503965503078436) (lf 2040037) (lf 2040037))) (node (node (lf 10403094675) (lf 981879286095626284) (lf 8781505964177399201848) (lf 10403094675)) (node (lf 11879686289) (lf 9150539918246993887276) (lf 11879686289) (lf 11879686289)) (node (lf 14966972619) (lf 1035940072937799756) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 1103512762938409016) (lf 2056419) (lf 2056419))) (node (node (lf 50029725442067) (lf 128651317035015) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115288719541) (lf 1008905280094470196) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769431) (lf 1117015860944175200) (lf 66526963769431) (lf 66526963769431)) (node (lf 3219847) (lf 8781478916191355863048) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 8265042148516679974936) (lf 1351717) (lf 1351717)) (node (lf 106115490054320) (lf 1053942375879884854) (lf 106115490054320) (lf 106115490054320)) (node (lf 122610177982670) (lf 1130525561656688652) (lf 122610177982670) (lf 122610177982670)) (node (lf 3309873) (lf 6789095454835348815892) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3277119) (lf 792714904183635988) (lf 1138821)) (node (lf 1368103) (lf 981868290106933272) (lf 1368103) (lf 1368103)) (node (lf 55530236715013) (lf 109959619084346) (lf 55530236715013) (lf 55530236715013)) (node (lf 15772442819) (lf 1130494776270176282) (lf 15772442819) (lf 15772442819))) (node (node (lf 95118293082253) (lf 3359091) (lf 8781478931584518651940) (lf 95118293082253)) (node (lf 130304007577741) (lf 9150548916650155622428) (lf 130304007577741) (lf 130304007577741)) (node (lf 58829979607107) (lf 1035933475868033088) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726061) (lf 1130525563401519142) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108525670547) (lf 100064887291958) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387139475112869908) (lf 94566456623148) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6107603027) (lf 8634112170965712289876) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 134703462678598) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279038238836817932) (lf 6641602569237720039448) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814629418) (lf 1035927976698921014) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 50033349713947) (lf 1130480481410842632) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 7453151215494289850380) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 855768595756744730) (lf 1409392645)) (node (lf 1515687) (lf 774704901707366428) (lf 1515687) (lf 1515687)) (node (lf 8412670172896167502018) (lf 125352782102586) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808365607) (lf 134701985955872) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 385031) (lf 85771235328007) (lf 882796792335859750) (lf 385031)) (node (lf 7449468971) (lf 1053928082228723740) (lf 7449468971) (lf 7449468971)) (node (lf 8634058124478159274122) (lf 8265105225299742343240) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438291503) (lf 1130525563669954602) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230220957885309060) (lf 1053947873035026443) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11437512781245968695334) (lf 8265006135112823734324) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1531272257522516036) (lf 1008923972731666518) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056413) (lf 7305577260705321746440) (lf 2056413) (lf 2056413))) (node (node (lf 6375596059) (lf 9150395792063801491480) (lf 6375596059) (lf 6375596059)) (node (lf 69823216705591) (lf 864791192469504054) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853149) (lf 1130507969201946632) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 882782497342226444) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7231862348606289805445) (lf 3178841) (lf 7010591495007622332442) (lf 7231862348606289805445)) (node (lf 32438747488291) (lf 954848888547131420) (lf 32438747488291) (lf 32438747488291)) (node (lf 127008023044291) (lf 7822338327135587500096) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526567) (lf 1130496975964553252) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 954848892238331932) (lf 7231979457584931782704) (lf 2214731785)) (node (lf 35737416605713) (lf 981879282807029804) (lf 35737416605713) (lf 35737416605713)) (node (lf 1695823) (lf 1053952272424058952) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 1130534360165761072) (lf 811091) (lf 811091))) (node (node (lf 48932092911641) (lf 119856096477274) (lf 48932092911641) (lf 48932092911641)) (node (lf 35737953558581) (lf 8265096207105371308084) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856315822150) (lf 1053962167089184858) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1040497) (lf 6789149491433807593480) (lf 1040497) (lf 1040497))) (node (node (lf 2885984291) (lf 7379562404179991855128) (lf 2885984291) (lf 2885984291)) (node (lf 4362592289) (lf 963870384271835190) (lf 4362592289) (lf 4362592289)) (node (lf 105784551419033653416149022) (lf 137998104789004) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162411) (lf 7453313345080875483148) (lf 3162411) (lf 3162411)))) (node (node (node (lf 221195) (lf 3424613) (lf 891813885987192864) (lf 221195)) (node (lf 26941055131661) (lf 8043681221830785957916) (lf 26941055131661) (lf 26941055131661)) (node (lf 1477229061188648968) (lf 8634058116775067467840) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1925227) (lf 1130496976098770982) (lf 1925227) (lf 1925227))) (node (node (lf 1466515) (lf 1116987274916986924) (lf 999900278654959672) (lf 1466515)) (node (lf 1466419) (lf 963864886713696300) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 8265105231896812109908) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 1130512370872401982) (lf 1859763) (lf 1859763))) (node (node (lf 85231410240267290920763402) (lf 136348770959472) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184567) (lf 9150611980239078457396) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882073) (lf 1035953267077333092) (lf 66526426882073) (lf 66526426882073)) (node (lf 3285391) (lf 8781505937789120135176) (lf 3285391) (lf 3285391))) (node (node (lf 11611185315) (lf 900803496814116888) (lf 11611185315) (lf 11611185315)) (node (lf 5033746499) (lf 1116992771602710582) (lf 5033746499) (lf 5033746499)) (node (lf 6510288929) (lf 137998641659924) (lf 6510288929) (lf 6510288929)) (node (lf 3473717) (lf 693635712381304852) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 828743701202665492) (lf 1204363)) (node (lf 10847144912193109417990) (lf 1008889887871205400) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111478853827) (lf 1053958868151468090) (lf 117111478853827) (lf 117111478853827)) (node (lf 55531981545509) (lf 1130507970409906202) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 112710479093893) (lf 3539315) (lf 891802892078989348) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 9150566931048665137180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99740291233317385788735498) (lf 105561572900928) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1067481769849749676) (lf 1103483075184492586) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516071190661) (lf 128649974464519) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996995749) (lf 7822239241346715402292) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430150867) (lf 1053958868554301524) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 134703731114058) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914386137229) (lf 9150359763266782461976) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 100064014319670) (lf 12953559213) (lf 12953559213)) (node (lf 1558295504352788506) (lf 137997836353544) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 6051225687487578062860) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 7010501423015074758682) (lf 4630683653)) (node (lf 1450149) (lf 7379508363183486566428) (lf 1450149) (lf 1450149)) (node (lf 8412670172896167501956) (lf 128650377510970) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13208400242012121219110) (lf 134702925594656) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81605370723245044590002182) (lf 954846693215076376) (lf 7010591503803715354666) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 85770363600924) (lf 11879702699) (lf 11879702699)) (node (lf 1495237412451287052) (lf 8265123239698251857992) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411994831) (lf 1130504673351368752) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14429905043) (lf 105561572507659) (lf 14429905043) (lf 14429905043)) (node (lf 12819308727) (lf 9150449850652492824628) (lf 12819308727) (lf 12819308727)) (node (lf 117112149942421) (lf 9150621006130030886998) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007229) (lf 6493947543058389352456) (lf 2007229) (lf 2007229))) (node (node (lf 35736342749209) (lf 8264961083723387158552) (lf 35736342749209) (lf 35736342749209)) (node (lf 96114251522628260181950494) (lf 7822338321638029361206) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832804045) (lf 1130512367248523272) (lf 14832804045) (lf 14832804045)) (node (lf 3211553) (lf 7231862344203410636812) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122313) (lf 3359067) (lf 855768597501820954) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 85769423634460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035945575462789314) (lf 8043735284817523802176) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 135805189808295) (lf 1103486373316771876) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 85771236016156) (lf 7305793455477668479024) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 8633941012189639344172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989319) (lf 954875278705459276) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 1103490772705525816) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 1117015862219309152) (lf 12416393365) (lf 12416393365)) (node (lf 66524816023607) (lf 9150539922645040398388) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577716439) (lf 119855224062042) (lf 16577716439) (lf 16577716439)) (node (lf 991329) (lf 6494019600652427411464) (lf 991329) (lf 991329))) (node (node (lf 12013838499) (lf 8412580072309605793816) (lf 12013838499) (lf 12013838499)) (node (lf 106115691421881) (lf 9150593966940080570422) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025195735) (lf 1103478675124649996) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309867) (lf 855760900920426508) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1269899) (lf 3359079) (lf 104459510726688) (lf 1269899)) (node (lf 1351104630041640972) (lf 900805694897848348) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1646791) (lf 8412724209487914467392) (lf 1646791) (lf 1646791)) (node (lf 1630363545429098538) (lf 1130504672680280102) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 15944596496403) (lf 864790093830291508) (lf 8781532989073698357310) (lf 15944596496403)) (node (lf 3557187603) (lf 1008900882047959084) (lf 3557187603) (lf 3557187603)) (node (lf 15101173961) (lf 963886876946251860) (lf 15101173961) (lf 15101173961)) (node (lf 2007269) (lf 1130525565012131902) (lf 2007269) (lf 2007269))) (node (node (lf 120407060603027) (lf 136348771008632) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526453) (lf 1035926878798266420) (lf 12953526453) (lf 12953526453)) (node (lf 66526426865737) (lf 1117018060370149476) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 909801897425715208) (lf 3211529) (lf 3211529))) (node (node (lf 125905692565667) (lf 8265096191712208519192) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235326147) (lf 963875879145439290) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 1103478675661520916) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 828743699054985236) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p37702 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e413991ed078a0f3416f87e70ed6133c26287690fae3c4c792825d006a0fd40b6801491df23bc3e548fb9ca6478c1668e9b11f647a46e748fba3b61ddc1458ebb23c60b3474d81d905223b5c155807923da0f141e688faa3db476c3bb82911dae0a2c75d81d900b6036c15582730662086c3e5876b067e1f9c77891eb87b20b7a8f4d1db0eee0a2c75d81d900b60a4476b80db055609cc1208ef123860f6419891e785be456410d51e5915a1f2a8f1d1db0eee0a448f0c73923bf0f2c8de83c6a3bb22bc3d651db8eee473c16183c70eee0bb48e7c7390e6a1cc415182a701020b248e751d98eee1ce439a87310182030c1e382f101c20a8c8eac2a7239f077413851cb915a20a28dbc0bf235b1eb48cfc8af0f2d465e3de81ca8eef394c8db8739232e1ddc0c591cb23920fbc71583c70186467a8cbd1b71ca63bc40ab8f2c919b1ce48cb4777a3763aec8db91c306963a6c15981d900b60cc472991ad0eee030c06783c7079a47523bbd1bb1d761ddc46691b723860d2c74d82b303b2016c1988e53235a3bc403c91cf23ae474c1618ed6919b1ce439b873100fa01fc0d488dd04aa23328ebc05b07b2475610d81c90f9622b43de51d3878e03341e684d70392474605f91a10f79473e72987390e6e034c06b80db1be2373c76b807d00860b0c06691a7014a02a40d384f9239b057403951cb83164724715919f031e037c6f851c98e66061603f8184a33f467c0c7807d1be1470e39c83c507960b0c1f751b7a36e470619f83caa36f1ddc8dd8ebb00f2030c06382a9059a0b0c74d8ed703b209d413b8e751be20134052818b067e0f141e68e5311f609046e748fb91f6052c0a68e1115bb03b40a048fb81b646b402d81c90f7a1f043b587730f2a1f2c3c080bf043a01a40308635088600d478e91391e2523be456877c91db22bc3d147778e661ddc57e88ed0eb62b72476c3cd23763aec399877715ae1cc457d825911de23b48d78079236e1ccc3bb88ef234e38ac8dd8ebb15ae1cc457d825904b623b48d7807907964704198834b1e5e3a6c8ce821b0f9a1f3c3b787730f5a20f43cc80bf019e033472980d301ae467c6f88dcf02f2010c272801101523c9447cc4b909311dde8d791bb1d7601e4398877711f223ec56d8b1304b247241e691c3236f030c06591b6a39346ec75d8777078a0f1c57182c31dae0cfc77883d91ca5471645a8896a38746ec75d877711f6471417980cd234e38ac8e084e523863cba8e2c739079646f61b983eea3771cc48d8c08123611dde8dd83cd235e01e48de8f2f2382030c06380cb05520b341618e9b1dae016c3bb51c187960cfc8e082f3238a471e27480cca38b394c39c873700fa01fc6f881a91c56063c46251bd80f246ec1e691af233a46f41e5833106963a6c02d81d90566086c3e787730f3202fc0678e5301a637c403e91a7019a38ac27291c38b2a3c928e0c73907dd46f68ce87330e62031c06582a9059a0b0c8d38e9b1dae38ac02d91a50b2a03548de8f24a37f131425951bb878a0f1c198834b05520b0c1648e9b1dae3aec02d81d904361f2c3b587e7237546f625984c51be146ee3ad875705c1452e041914aa3730c4c01e81f2a36f0b0c76b87778eee394a8dac7790fa522264588888a3671f4c05f87790f39469e39991a6a3630b2413651af9ca646b639981af1c5646ae03f91a6a353076410d51a781ea06228d2c2df234702fc3f391a1915a1e523bbc73301b60b7c3f387ed0ed61ddc3ca87c3017e467479785eb0be207340c5919f030a38aa8cfc18b031a063c7088df1009602928cec7330e62137c26d919b9e3a4584792519981860f2a8cbc0c301c646561f783c6a327462c4d051918eae2c624d0cb190eae2c524cec9a10eae26728c7c733231b01fc0c4518b8eaa1d7458b51898e02109c2df8542a2ff45fc40351878e021cba0f2c1e503ce1bea8b5c3a122d546160b881948fe722c43f945518e2a11142a843778e3e1bf41bb872ea307077c01547fd916a1ff28c0c7010a3e170408e8544a2ff22d43f8517d8a2e14e28bdc6fd22f52136453884ca2f70e2c397517990ca21c4407485f916a217a8bbc55122eb212442ac8b510a945ce18b91718f6e1fd645387f4a2df14642cd516d804a009c30d516b8b8602640d451278dde1b84893516987421d1a288c2c904d1141e28380c50a21459e2b391658a2a14da8b1c019004e10e2144c1dd051209a28a0c4012281458604184ed080212da8afc70306fe0e74193515d81da04b28adc2e322b31f2c8abc8ad0fcd4556279855d0bcd454e1cf8746a2a31174322c6450c9e1bea8a7c0c90055077e0ef81e10df54536276845aa29713bc25b514989ee0332434c8ad10d1451e274850ea28b1cc462041fd83fa00aa8a1c2c50d95450604184ed095d44fe2fc8746a27b13a42f5513b9b8616546e5512f81060fec897513989ce44de23c913587f21172109c4e7042544ce0729131890e01ca897c4c309ca12ba896c4e70902116a109c4810a1d08061098201005544ae2e183a70e8d44a637886e3224f0e842e18746a24b0b2c136512383c609a243ac8b110e944862dd8746a23f124c2cf511d89fa141406648b3916a22ca0c1c0fb0305446e88d8d0b0ad234ca88dc56f0af633ea88cc5230a4a00aa88bc1e3058e08a288ac5190b31444e2b6844508dd) (ReplayFast.packedGroup 6 0xac4273921d1e46138c0db9241017d1de69058777015e478c37786e70cc22be49048779187609d4139807924360ac439c87330e62492416c82db04aa32446c28d510d5603848df9217017e05cc70a824307dd485e03e807924361e5c3cc876f0ee620f43e791a71d163a3c72a83f7093601349124c3b8e62485c6c04779a4122be403c91e32436482c3bb80af05621de470b81d9234e1f343b787d904be19e48df8e24960f1a946aa47798e721cd457c824f160e0a7c90480790ef2478c90d86e70dde19849058777015e0ac407091bf242a495474781d9234e1f343b787d904be097492b8c3b248a494a92bc7330d4a355412281731b8603648f452558e6219e43678d80a4a73a3c6e191a701b2456a583d1e30dce1bbc3308b070eed491e8f4924181b6392a904caf923c6486c37386ef0cc2482c3bb80af0562473c920920900f2376c6ea8dd7234e036c0d791b2a48313846f4920984ee2c1e3988b07161a1a949044af9a3c6486c3bb80af05622be491d8e771d5636ac27080d9248237749269246a4a306bc0c780bf0122493e3ca88ad0f1149069278af923c648ec6d58eab00fa49042348ea701c2133c02780a8a49f2be48f1923b1b563aac8e79241249b11ac759523b8e620204164826d2476473a57cc73923be1de48f1921b0dce1bbc330920b0eee02bc15887390e6a47c473b8e191d561384072924515f2091414f8e5703aa08743e5876b0fce492c6ee80d504f60b8a925c07d0086029257cc2b10e721cd43998731048a0a7c72b81d5043a1f3c3b9879924922be455886a515692be60b48171017e0b6c57c52498e6230f43528c3898771ccc6a98c3b02e22aca922c7390e6e4914039815d034d491639c8737008601140d54779a3c6486c3bb80af056211943bc91cf237649146ee8e771d5603542709247091636aa923c02f23e6019410e877d00261dac414844aa48b1de48e7846523c61b9c37786610eee02bc1588731248a122c9238277160e2c343528b08a48f486c6ed8de91b2e469c27091f2a48b036c06a8dd68ef311948f186e70dde198490580af0eee122c91d91f124821de48dfc4e5237d1de615892150ef2490e06d80d91b3d485626e84e11e291de690d87330e621de47458e231e2a469c33c87cf187235443b9817324791de692191a70fa647cc3bc8dc310624852921c7330e62385c747867907ee30e46a8844b02e620cc05f877b0f3d47ce3e587d30ed61de43be883123e549068f1923b00fa486c3bb80af056239dc7558dab09c203640709241019646fc75783f7089620a4418876b0ef21df43e98065000a0872920d20b1c3247c41e580cd066213a410f8eb70f9e06dc91fc773247b1e6405f523b80fa1cc4164826d07960a2c19f824ca47302fc3ca87990ed61dcc3be882d23e747cc0325237817e112c3cc9235914220b2919c28b04d948c60128142a4471f4c4378830a437016c02e8e8aa41f0874906c1d304e1469e0ec821c815f478c3bb8e7b241a469c05780cf24363a74911824b241d48561fb844aa41f010c0ec920b1c3601f415d92150f9a1f4c3b78779241e20c4769922f89d2484c02d8733237e3b34916c5ef243a1534765922b8c7648a61fb8450a42b0aec90a91c38662470a913c48b00e5483e03e92130fb220f490791bf1d9a19e42ca825f093a09cc912c4b9015146fe03e87330e6246fa911cdaf2443035c71c521784aa30ea8d3d20d00fa478c73d8777242e486c74e91e10196076415d805b0e661cc49058e1b234e087431d8ecb22c23b3433c921d1da6165490fcd5b0d52355a90ec7332431469e90982bb00b61f3c3b98799234e02fa90dc73923bf0b248ef52178e6201dc03c8e1b1d3a463c164802504e1485602d8731043646a40e98e9d059209c2906c7772426478c73d82bb00b6473c6f091bb00ea3a749069215242e02fc1e580c7234f38e40d791a71c3548662ae85eea42f076403a82bb00b61ccc39887950f2e1e643b5876f0ee61df43ec87cf043a18ec76591611d9a19e412f82791cb6090c1228ebf1b5e00bc03081591da1485690a8de0a41b478c3bb8e7b239e46ec74e81d90576016c198821b0f9e1dcc3cc8de100ea484c90680bf242b034c71c52138e661cc426e84e124233b348b08ecaa41f138c27284e71d9a3b2c33c83f70b2a127a906d20b1c3606bc71c520b80fe469a904c73116122c3c3568b16a40f458478d52058e720fbc901c34b0789480671191611c4947fe33c8ee4a3fb023c16f91fb8f161fa645787e8a3f3020c8fbc4e5019947d645087988fdf1de43f751f3800e112a8f8c07700f238628f1c2cd0e72478a8edc83d0935476603091a1817e46843be47b191221ec247dc73123e11dde39c87350e621ddc8ed807d11f646bc16691d9053e47c60f18270a3b31ddc8f8834b235f46bc8ec51e786620f348f351efa2b20b7a8ecc77723b247bc76b51f185da0f128f7c2c323db0bb41e351d991f639d474d81d523b601f43bb82730e721cd439882d5053e0b241388025231e38ac03b91d923d2036c72951d98592476c03e91d909ae03328f4c2ad00b602fc8d28799079a1dcc1e287cf0662086a47dd1db0eee0a4439c88fb059a478e1e583c7067a0fba47dce5323b61ddc1488ed7048a373c06c828b1d763a6c0ec805b11f6062c8e48e2b009a476403e80a70556)) (q (ReplayFast.packedGroup 6 0x49961d5873117e2499470a82751c36091c37986e724cf08d41a9526587561ce437986e70e62090c1a98e1d0456386c1f383cf1935457e9058731076e0eb464d915f0486498e1d5873907ce387411583331c2d457e37987311c2a457c13a8b831c3607c46bc82470cde38741ad8d90847708ec1f55261a416387a92fc2d1058602ba92ec301076e0e6292dc73124b30b4492bc4eb0d911e8e3d188af0efd495670c86791c4944ee89d8d9aa4a7192c36652478e621b22920c4eb0199395e90d8e77043607541228e56a47713dc2f5522581ba492a90fc0ef231d37de6fb921f1ba606346ea521f8326063c6f94df79bee384c0c88dd6a42f0b5405751fb867e0502403c2fb100d47d605f919f0fb1356645687d6872b35641ca8ddca3d31ccc3988eaf22c23aaa8efc08105921cc4136827104e6074c8f451db8e661cc425986b9097200bc04851cf80b646a410f863b1d55470e05f89692351468e45087ce9ab309ec13b8e5699231f043c0c8a10f010b6e02d82da97b319e47474afd8e661cc426e84e11d1e45847454807862a45fc1cc477b916a201a3b5c46b1e411ae639987310106458425984c51bd1165e1258d9e872b09d46ec42db80620182057c73923be02ba129ce8f0c763c52057c2db24161ddc05782b123c61ccc39891f117b2094c16e83951d1e458490d8e8b09c21ae42cb86a30d5a1daa3b9d1fb01251dbe457878a8ed71ccc6af8c4504aa05cc31cd1a305c5165e8f180af0d721ddc2cb86388d73035435746398eee478c398873322c23a2c270921b015e0ac435c82e30fce1dac31c8d568d7309dc357d1bf1bb5165e39886a9237e473c6ed827716250e563bb91e324160b6c12982dd17b247c405782b10e661cc402d839522c230ec35c8f2304ea138c0db8e6b048a090c6e180d9017e1e643b987cf238646a21cac7770c76076402d80af05623c542cb86af04be1f5c3ec876b0ede1f9c3e691a906620f141e682df01aa0e52357c7770c7602bc39986af0d5a46fc8e78de915fa2b6c06a817323d1165e3bb863b015e09dc1cad1bf1bd10b8619891a885bb1ccc3988e171c4a18ec8b08e2284a72f6490591f105b618d405791e30eee137433c82531c2e016c31d8e2305ba09cc13a82771c2a3754122804d1b36036403e847f01c2139c89c845d015238841f884b9006a389c24d846d108601943bd878685bb482c0ec805b05621cc412f87d70fb21dac3b787e70f9a46a419883c5079a0b8416f86a901b22c4c16e8d9a84a71ddc5ec80af23c60e5490591f10cf21ccc3988c910d9e19e439987311d2e30ec90d8d570d9e19e426e82b104a618e43b587e705c21d6c2cb46398f2a1f5c12f826103ae05cc72a80bf048a03646d342538d9e19e426e82b10e6209d472a82450486369c73f80d907b60b9c3f3876b23ea094c61f43958eee2f6433c84dd241647c416d80af05621cc402d81d90c7635641ca863923b647d43b587e70d9e0b9c3ad8d8ea3eb1e543eb80bf02e6098a8edc7330e62487a31cc2732416033c06d80d901aa18dc6cf924b0916491231bcde9187637ba2cbc7311b1d0e5631b863903b2016c33c82b10e721cd4399873104be1f5c3ec876b0ede1f9c3e691a906620f141e682e10d522c4c6ad9145053e081c2cb839503de35e48e2c623232b1b748e288729ab31ddc5ec86790e661cc4648c5950e971d2c6ad4bd9a41647c416d8777015e0ac48f187330e6239dc70c805b0c763aac8b08c3b19223abc75b84dd036e165405f87950f2e1e643b5876f0ee61f9c41e87cf17b2086c19883c5079a0b9c35486a31ab52f6639887330c763aac8b08eaf09ba004c24f86a30d5a357a5b4c0e10ef3013405242dba4161ddc05782b123c61ccc398877922c230ec16d8b691cee3adc70c8eaf09c601ec648805b18763adc0db8bd9017e46943cc83cd0ee60f143e78331043d324606d8e3497b330ec75b8595036e01ec02d920b04e62f6405f80cf01b203546d58ddd249612049224bd984e601ec02d87970f321dbc3b987ad107a1f3c10f821d0662003c0099199079605e424c80c7031612e404680ab1bb92da63988081059209b491d82dd8e721cd4122824b053e0b248ca42db8ef230ec9058777015e0ac48f182db0d7219e457d8e1705ba3a5a57dc07900b607648d38af984be254e3e6888f915e1f6216ec77723c602bc3bc82db0d7219e426e824f00f20ac439c87350e661cc40db859512a6354457d8669053e080c1218d591aae09145b482dd017e46943cc83650ee639fc3e791a685bb1ccc3988955019e036416e8db318ee139c1ad80cd07822f6235cc07918761cc43999161241638947478f23036e0764271924685b701e461d87310e66458490582b104e609d413b86b905b20b6c4478e251d1e3c8c0db805b234e138c8d94969a3ea1f3a447c7330e62137433c888f12d2016c648895292d3137433c888f00f21ce4399873112d21dcc3e791a71c2e39542ca824307de31da4b4c799017e06dc0d98e12911f01e46f78e711d2e01f4026805b01c202a48d384b9099e1f34787876f07ea476a35ccc3b24160ac457c84dd0cf21ae444787730f9e25a474b920980b6469a4b4c7330e6225a46ab91a71923165470b4af980f21cc4399916105623a3c02d91a70f9e1dcc3cc8af8987713cc90e4af98e621ccc8b0920b1c4a) (q (ReplayFast.packedGroup 6 0x4ba631a91b2a5cf0e4c26f859500ee0164399873109d64b8c7578e3525ba020c25980d7005e12e492892e585521b22971c4eb0e620b2c36452e1a37e37ba96fd1bf1be14b0e77f8de30b2a4b0a96eceb71bba16548df8eaea5b7392490a818f0d714a3e3a8928e8f3f1e7c05f523987261cc491c519b8e661cc48cd52d98e661cc477b8eff22c2165477c52d7a3d2165475b52d5817e1e54456877d00c94b4e25c84b2a5a308ac92a8e2aa59f37ac6f88595259b19e424f52cb8e661d442ca8aa0a51b0ad494652c98f2a22b43be8059258f00d4234806494ab063c52a52398cf21d346204497856a0e4c008801302fa125c1314c9b80b248e2355d1611e451a9e39886a70d56326a90ad2151e3a136479252c58f2a02fa961d1bf1df14b061e9839315a54afe94882af1d454806399873109b6137c90052bd8c963b2a95dc7330e62136c26f8ef922c23bda95cd2b905760af474152b99d360ae47815207a40e3c8a95bc3d318f94a963be92a4a56b1ccc7518eaf0ea216546aa52b380ee3a1c6ed8035031e0242958c63b234d4a2631d9288a55f1d441c983d707754ab633c8c2aa36746cc10e474b8cf21d2a955c86f0fa60872941c7330e6213742709282a55319e475152a78d4202ba952c45d08ca019244cc8b111321b72942c733250a0eb41d88c2c97531ccc5d48c7d076e300294bc059252d4a8e1c983b8a5431d54606529f8f021faa94ed1a100d14a6e2368efca533016403452978066018294ac6350d994a4e75d926b1ce94a4615a82ab1d854a3e33c8f22a51b0af475d528b87a60b9a944c46908954a1e32686cca33b138c8ce496992d2087a942c73317b60ebc5c852839c96458472452819122205a717ce3524d638ba8cfc015017e467c3b647df90de1f7a93fd27f1c5549ae0ee926aa4ff0e4c75d48239142208a93ec1dd054549ee15f8e76a4f303b48fd4833903620ca93bc07d0e620a1c1365275858a1b223d9c86f0f65493e92780bea4e31e5c05f51ad817e46b40bb526f9d3a0e4c761526d81022c3a935c73101020a0c137526999220722933c7551af948163c0878ca3a30b0c1e351af80f209728abcaf9017d451615f8270961f1cc45874809916220225d8c7551a891e463ef886f0f212e663ab8c9a8ef301f406f82910ef12c3e0f182c704e12bee8e881cc95f322443cd48619162218249bc47f0a1524863ce80be91f7482c70e484b9162212a400c2fb062d1f5e17d83988457482c1154251849636da115c8010e62387c1158251079a24845cc91448d6b1f5c8ab82de84a31ce412888011c3e08ac1f58731176108ae35a82511c36200470f82af04561bcc37387310662089470b835300b60dcc47d82cb1c56384c0d883d301b624dc64d91a50ea213847148adf9876388a47dc05b1c3247c40ec8af923511ad64008251045623ec35a8e1691f7387c57d87390e6223ec58791af15b22c4c1d78adf06e60f9a8d7c7390e6a08c414f4b0f9c36387c39c87350e622c3c14f822d1c3a0f9c1e78bb192423022587c73117622b6235ac25110021ce410b83eb0d692bee39c87350e62020403e82a311e51ad635a8e129597016c39891a90436483470c46b59002385c02d82511c36387c157822b0e6206c41e980db181224dc64d82df234a0edc3f584d711421f3c10f92470d6a38aa400c80104a3482c1158acb04a2497c398920505da46ec5878e19046a1cc470b82b315f618d435486c5235d4816115825123db497c1e34acb84a2497c39891ed1625094612886f30dce482c70f8acb05da24841239266a3c3091c1a94acba416387c12886f30dce1cc458983af076e2b7c565837324cd2ec658983b7159524863988921075a0edc64d49218e622fc41d78bb0923f1d946c742518e622b6417682e918120f1c9058247240a387a115d20b0456497c13991bb23c21cc41288921123e386411a8e170566076413183cb0fb60cc4931c8a10f9e46a2115d1e104a2482c123822a97330ec45cc422b9c3e1cc449182731c3a481460482eb04da38641159263066638549388e1684571cc413989231c3e481460482eb04da386437986e7173249a41158352a40b451437986e70e620ec49338b98a3c3482c70d825110021cc439c8c3f05b20fac604497184c61f6c45087cf12df469c420c6350d85200692f91e084a3482c9358e1d04a249bc70942518e6249b44b8896f04e621048dd8e1904a249ac70e925f240a385c8d487cb078e22b41e6880106d649ce3ae8d8ea40b08d4902527184ea08d470d526d84e621048dd8e1904a249ac70e925f12e2384c8dd8e1907960f1c1a583cd1c2e016c8d487cb115a2004936926f82ae389a936c75506d549ae42091c1a4be4702932c2fb06292106420926092e3482c4b8515f9df2137478149718662210470f925f0795210613987390e620eac8af884106620edc1d689711936482c70c826f04da009415f83e707120502420d15f241609cc3988e19108202040e9826e908309cc39987311c320204137826d003600a40ee81e30186032c15482bf059612dc70a8e171c3638ac712827b00b6086c03d84dd1baa1f4c054886f0972210424d83f5099e38828afc3ab2416457c93283af24d2090c934823f24d21ce437986e70e620f9c5d8823106a549a637986e71c2a09d470d824724ce1ce439883e91761) (ReplayFast.packedGroup 6 0x3bd21dfc0830e661cc406584b707f60fc415486e722c21bbc330824f233a06dc03b805907560e4c16983bf017e034435c92df0ea230f431d86ae877f0aa437386ef0cc206dc39892ff0f36224440b8799114220b48ce80591d363c7478983bf08d2174422452b3a4be4acc9649306a567025412b92d71e060adc398873324be4584041919d036e01dc02c80bf0f2a1e6445688a10f124c3498991bf225e139425984b709720fc4982863b256638ca989c0af1ded4c36964925ea6030cc41e552d784ae1b9c398873324be45843778661012a06dc03b839325ae4bfe3a8931698834c5462052d7a5ae034496f52d79d36076415a87310e664584041919d00b202fc3ca8797115a22bc3be87d904ba4b2476b92fb04ee0fec6f884c909694b2604184e5255f039c06643bf877e0ccc91fc2471de1025604a923f24da3a8c924c2cd262548fe12b80951e06497c041919d036e01dc3998731247e492406582a905920afc25b92d91d063b0c1fd863b01b24bfc77a5249a47e497c399873101064c62558c7310d4a1aa4924817115613c0e3bb8f02a47f0254398873324be458412b919d036e01dc02c8ebb1cee3a8c15d92c9263648fc95752c984ae3aec73b82bb24be020c3998731019612dc1fd9300a55f1f3c15d83cb0662473a04ad25f0106095c8ce81b700ee01643998731255e032c15484b707f6025493682c125ae3a9c74e803508d2036496a4095a4be020c3998731255e032c25b802905524b2415f826f012a4c1e8df9306812b09cc12b86e70e621ccc92f91610dde198404184b707f646740db807700b202fc3ca88ad0efa4bec3a891bf262e01dc02c80bf0f2a22b43c4873101061ccc25984b902e202548ed8ddb1bc218ec98652fb80b23c749638f12a593095c75d92fb01a24b72957d25f04ae46740db807700b21ccc98d92af24da4b5c94680bf225e4b24753531b810647de06791f6a55f095c1d592b90e621ccc92f8083233a06dc03b8059017e1e544568789255e4bec98cc2710052139425b5317988230f498ac6a318894c460178092a5f71d4412b919d00ee06dc1d592b900b202fc3ca88ad0f121b9c398873324be4584377866101064b5c73b863b187a05c496e84e5005e4b4c04852af810601dc39987311d7609b413882730052077425a8e750972131401980931be1497e2ca92fb255e497a987c5f10bb54abe12b85951e4a4c3c75792fb055246740db807700b24c5c2ca81b70f36224440b92aea61f095c8ce8077036e4bec15480590b2a0afc76680d9017e1e54456877d018e2c3c79282c91df21d44986863504a644e4784803500ca11b4790530d817e1e7443788930d9e1aea97dc2570b2a3c948ce81b700ee01649868eaf056e4c4497d8ef907964c5405f87990f36228444887cf102e0d2c98752fb9d5e0e4c3a88929019a039c97d531184ae1654792930d1d5e0adc8ce81b700ee01649889317817e4c5606b8e4aa623095c2ca8f25261a3abc15b879911421f3c98a93111df14c563cd8891102e3c9415b81b707261d441dd93151d9a0f4c725531589ce08d479286ef0dce4c52986c2570b2a3c948ce81b700ee4c5c98692a4a62f03640688ecd24ee37aa92fd25f1df14c56330825318794c4e1a583caa61f0adc74793131df20f2c198930ea6270adc0db92aea54b01643988081161e09c4747802903a6077415d8e6b017e00cc3ca91b3115a18d49528252a6230f2c198930f06963a3a987c05923514abe9578e4aa61b032412b85951e4a46740db807700b21cc458782711d1e00940e981dd057639ac05f80330f2a1e6445688a10efa1f3c030821b12e3052c2e9c3310281095e03b80590e661cc412b85d312e2020c8b084f125d612dc78d8eb707f63c3c01a8469237e37bc068878b05520b141678ed31d2e09dc0ec825d00ca1e043ed49718ba6095c03b80590e623c8c27592e705520b1416782d105963b4c74b8eff1d6e03640ec81b5261a12544b8530d89d64c2e02c873125f90f563f383d4a60706bc72845d380ee1ccc39881b70b2a4b9c06380cb05520b1416782d10596174c75192d91df23b0c25984c3096e03641f888412611174e97382cb059e0b1415480cb018e16540db825700ee1ccc398930322c212cc8df84c3096e0fc4980930700b21cc4361863526123a2c2e98ecaa613016426f923f26094c1e06c80d11bc14c1602c882d0f9e112c23491a71d0d4c062ca81b700ee016496e91e91d4e034401784df26014c0e16582cf058a0aa406580591d5e3b3474780d90ba7076439886c30c6a08748d987cf0ba6228462287db102a097416c83baa60311a496a52ff88d2326a97ec84123650f561ea82e6a5f73b3475783ab0e721cd40708e4b07d64be66f582a325ef09dc96052ed8e721cd4398808104da09c406681dd25d94bd6074801100064bc622480630a9a052c0a152e789d6491a3c5c4f1248d095e39882570f16496477f478b8e620e4c75b82cb24ad095e973825724b64b6212bd2e70b2a05d40b8817300ee0164399873109be4bc4275925b25863be4068802f010612cc25b84b907e202443c6878b114222bc3b88797002a095c05f52f389e21b22978c73109d64b8c75192ef85a21b22973c5950e620e4c97392d705964bac78a84e70d914bb607082a6a5d7020439882cb04e200a439984f1096d)))) (q (q (ReplayFast.packedGroup 6 0x153496384488ee70164399873109d217bc2a6844908a211ac31a86cd1e590eee0da809500ee1ccc39883bb091a020c8b084ef096612dc25c802907f637643c592eb04e209bc15f82731d0e466c7658f07006a1ae43b9925e9d0f1cc4399916109c23c4c96f92fb006a4814049478b81061ccc39884ef096e0fec2f584b3091a0eac0b387390e6e47a475384e108d23aec8df878b09fe37740d482c51c6a0fac0c78e9d07a629926ecc73309de17bc2a680830e6212dc1fd83f1005245841d580591bb22c3c975827125720afc05f87950f3222b4450877d105a4bec743930d1d153a1e02c844908a211a431d8e869bb31ccc27780830e6212dc1f8848d00b247a46ec882d11421e6405f82a90f164a321ddc09523864b5c91982bd036a025403b8059017e1e64450882d077649b4757930524da0fdc2748dd980b21ccc2f7854d249a11221ddd233057a06d404a92ff0776376404a81b500ee4c4c98acc3b1d154c4e15e8059017e30ec986c0810f3222843e78795115a1f9c3be82bd00b21cc4765925f04e609bc01281d303ba086c7338331252e4c260a58140a4bf0af416f83d31c91376615e8077036a016405f879911421f3c4168795115a1df42208dd91d1e094c10e821f00260014198845100c2326e2a68c9a9bb301dc02c80bf0f322284416873307ee376498380cb0bde153492f8448a60f02043ca88ad0efa0164398827103ba3954019806524bf11ac7494dd987ee020402c80bf0f32228441687330e6218ec228854d0bde032c13883bf83a646ca1ddc08100ee016405f80950e620afc935879d04da09c413981d3077637641df8f149bb313cc95743bf8f2e22bc3b68795115a1e2403b80591cce37a401983be877701dc02c80bf0f2e22bc3b68795115a1e246ec80331cd63a3c6ed83f7077539ae02c925e9bb31e5c457876d0f2a22b43c4807700b239ac6ec83f7005e0eee1dd808ea5ff0af403b81b500b202fc3cc88a1105a3abc73b92ff260b30ec75552ff80b21ccc1fb863b08a24b862a692d989d217ba919c09523863c9491992d798764852919cebb01022c3c1d592b9036a01dc02c80bf0f2a1e6445688a10efa20b491992d398763c72919c3f724664b1e2358f2ca467020402c87330e621124032854d005e00cc2f78df11cea032c91952938f3222843e78795115a1df475d8081161e3a6c1d592b900b21cc494982bf03aa4a5c138821b029600942e951c38e6213dc8e192c3859e4a1a8e1c3d524ee470c959cc3b252b4a249718eaaa51313642485277855e0ae473d51c389ee06d403b80590e6202fc3cc88a1105a1f3c8e18c3b1d5647dc929c2cb2529483e39882cb24a547de02c87311d163aac04082cb241d470e39984f70bde153402c873109220fdc22884490c6a11ac36682cb1d6512469718eae87ab13dc12bc73124e90256399873104ae02541ea91611e3612448fb8f0f1dfe4c0c79791c3056e138403b805903b2497e31d91b29e1f47dc03b81b51e1d47de06892e09e1f3cbc15b87310e66458478d84e10106016405f8795115a1e247878ed3237e13943578dee9e1f1cc439991611e1e3cbc78d84e1056e016405f8795115a1df43cc88a1105a1f3c11a8f2f056e3c6c27080591d2e076431d82210896113c19880070a9a018c64dc14b028d124612b80951e5e1cc439983d522c23c6c270808300ee3adc5878e97057618ec8fb84911dfe06d464d51f7812a3adc1ea80d926360afc7694c9b9e1e1cc4399916119363c6a787c7310e66458478d8469225e3c3a1eac09507aa035c7284c398c7630e23cec2bf24ed0f5612b80951e5e3c8c26e83d51dfe1e748e1d2491d2d1e7612b80951e5e124475b82b7015e01dc02c82c30796394419881af2385124603b80590e62020458782c91d2e09c41e582bb03a60cc410d87d310de1e7498180be87ab095c04a8f2f07aa49b491c8eb687ab095c04a8f2f09ba01dc0da8059057a02fc3cb88af0fb23a5c1ea8eb70cf20e4c0ec826287ab025412b8f2f09ba01dc0da8059057a02fc2488ed30d9e0f52620c2bd076e1aa410f43d5857a02fc3ca88ad07a912460408797115e1db43ca88ad0f12025403b80590e620afc93b826d04e237bc13981d3005e0efe988808f09220eee0b78014812b095c92f8095077e0eec62080d125860b3496491e29883025412b925f077e0eec78182b7010646740db807700b21ccc39880bf0f2a22b43c48c4123c63b0c94492c28d5f09dc3574c41a4be0efc35dc2c125910eee0db8077072647dc160930701061ccc39891f7019612dc1fd83f105820ad41279161233a016439c8735017e4acc3cc879b0f3a1d44450889110de20b440b8893077646fc1518adb18821aec96382d91d9531063988c40a58f016435d844b05b211a476351f7810647dc15a824f0e621ccc8b08083233a016439c8735017e1e6c4488817046a4acc3a883bb237e44bc27282a3096603346228adb0a020b647638c1708d23b2a959d19d056a016405f8795115a1e2476b80830e661cc496f928984ee1394357d2d326210efe04a925f04ae4acc1df86af01a24b0c16193068d5f095c92f809525660efc78180830e661cc406584b707f60fc41549161233a06dc03b8059017e1e543cc88ad11421df441686af05864c4c984863b258e3a1a357c2571e06016496c8e832512) (ReplayFast.packedGroup 6 0x3341c9927a9d0f06d403b80591d26095c95c80bf0f3622444368797115e20f43ca88ad0efa0254399873125ca11048b092931d0e0e4c615928f18593a1e398873322c211040da8077261a3a1c8f482bf25494c3675b930581ce48ca743c1b5012a1d442ec85f101ce3a1c232850e9d0f17c404a80771d0e126425c850ca5eb063c9655293836a01dc02c80bf0f2e22bc41e87d90f5a025439992932336039c1c981d9092e126448e817b04ba12e4046818b04e602ac6f852e5812a1ccc37786e70e62198452f92e5241b18ec6a88d550d4a354a749c4eb257248342738e92a41b06d403b8059017e1e6c448886d012a1bbc37384410cc2483474b8e9b02df05bc2ee520d836a01dc02c80bf0f3222843e780cb01920254399873125ea18ec6148d5507260edc3a88eb7241a088297ac1b500ee016405f92e5812a1ccc797929307261d3e3a78c2ca54f22bc41e523381020afc06651e3810612ca6add2f502f928e651c8d5aa3b7016405f8795115a1df4032800523651d2e3a58ea28bbb1d442ee4e93812a297e39986ef0dce1cc478d8f1d0cc21d446ad8d5514731a8c6af42538882112422783f107ee4ba41298f2482df153c749416b836a025403b801107ee05f41c98490812b02540b7816b019e035c06c80d11c8238e46eb82c300fa471a0b5ca3914be4a9c52f816b0e66025491985ef02ce1ce439b82c301ce0f2c066855d027a01f47248f191bd206a40aa818f117128e6919816f1e0628e452f4ad5a4b63c0a52fc16b012a05bc52ecc3b1ded28e639892ee82d7025439992330bde15340b7807700b205ac51c92c31e06478c2708ec31dfa3904158846b035e055405f87950f3222b4450877d105a018c0038448947305ac919816f012a01dc02c8a391e0613843b58a5f105a22843cc80bf035e02bc7204a39a46605bc3988ad5246605ac6ec8a5d09b2025439985eb02de059c39c87370e6a1cc492380c705a20b2c7618ef91d4646fc2598de3054606a472084ff031e09dc51c4dd98e624b9252ed23302de1cc452e8ad588d64bbc77e4a5d812a1ccc91985ef0a9a01dc02c8a5d017e1e543cc88ad11421df44168dd9089129760b781af248e0b44720416b846a48cc0b7809500ee016412b8f0309c2476c3b5882d11421e6405f81af02d6392c72086bb85864b220b5c16f2466095c78184e100ee476c02c80950ed620b44508799017e05ac0b981af105222b43c481670e721cdc398848d0d760eec042802f0122124c0d48a5c8ed7138422087330bde153402c8ad507e20fdc97482530ed6113a974c7330e624b7e04184b6a3b70aa415b82bb1cee02049574ad589c21ccc2f7854d00b21124228846b0c763a4a52fc2b1057639ea0b7c09502de035c52f8ab19876392252fc16f01ae03446eb807d01b238e41dd8393019e48cc3b991bf0d751dce16080cc8d77110437786e70e62095c3308e4b1ca638cc33c8c38877738d43ce8dd682df025439c87330e6a1cc41dd824f07261dcc246916109de05bc56a8a5f0d763b2c35c92c325d2021413b919b0d660a8c56d4a5f8e661cc404a84ef22c2093c0b387390e6e1cd452f82571d961ae40428277054639240d4818f146d297e398873309de458424681670e721cdc37786e72336198435c808525b606a452f8ab114c52b560b780950ee60eec1c984e123b6295604187330e6213bc25b83fb0bd612cc1c9824f07561ce439a8257237e13fc15183eb14aa3c3460a8ad505b22fe252ac7390e6e059c0d48ec71bc238e42348a54a3b7020c3998731012a13bc25b83fb0bd612cc0b387390e6e3c4c26292df08d213fc72981a914a905be39980950ee613bc2f7854d01061cc425b83fb07e212cc25c916107760ad40da807700b202fc3ca8799115a22843c4882d260a3c1c01a816f262a1aec76586b904ee024a0b7c77301061ccc398809509de12dc1fd916107e217bc2a683bb056a01dc0da8059017e1e544568799114220b49828f07006a1e5c457876d0f12076400a816f23b54c1602c84491e1b11ac2348f0c8ee702543b992d71e2a02541dd877325ae0e4c26e849509ae4c1412b92d2a60b30ec974c3ab0e721cc47658e4907d64b9e1e98c08a5af1ccc26b85eb0be206d402c844109b248543b592e71c963c8416281551d9a0f4c0348f099922073a3b9c3bb012a1dcc78492391e2b30ec78a4f098ee6025478492d325ae4b0e39892c2a5af025478483bb056a01dc0da8731262a0764969928d8d86497e02c92e89e1313cc27b8f1c8ee70eec15a8077036a016405f8799114220b41c980950e661dcc91c92330bde15343b5844907e63c243a68485182d48ce27480949d0f01646ecc00700c91dce04a87310ee6376479284f7258537661dd82b500ee06d402c80bf0f3222844168797115e1f643d680950e66125c91980cb059e37642f747739d0e0eec15a8077036a016405f879911421f3c04a87310ee63c9474784f712dd1dce1dd82b500ee06d402c80bf0f3222844168797115e1f643d6824f075602543998731092e13a43b985ef05a615344208450a49b13dc364523387760ad403b81b500b202fc3cc88a1105a1e5c45787d90f5a025424b87729d0f02543988e871e4a13dc93a4e8787760ad403b81b500b202fc3cc88a1105a1e5c45787d90f5a0254399849709d21dcc2f782c51bb3)) (q (ReplayFast.packedGroup 6 0x1cc435686a924fe30aa583c74f00ee016405f8795115a1df48cd8f1d24f644e40328f1308da3cb2420c16f02d61d3c12980950e721ccc75d91e9091a4bfc4b4875107d64adc71a476b810202fc3ca88ad0fce1cc43bc91b30662074c942826f04e60b7a0b7cdd900ee01640b592b9017e1e6445087cf0f2e22bc3ec87ad0f2a22b43be874f088205bc3b583931d064ac4781476b8dce1bbc330809500ee1ccc3988c2b185a24740be817b1852003c075818b0d5a097470892fb04e609dc0298df10c730384052416f8dce05ac37784410cc24ae46ec874f012a01dc02c87330e6205bc7418ea31e06020431d8d51236635540e986a504de09cc31c416f812a05ac6ec807700b24ae405f879b112221b43cc88a1105a210474d8e77160e1dac0b78e96960f032c9834841812a094c0b586e70dde11043308dd900ee016495c80bf0f3222843e7884116d24bb406186e70dde110433080950e661cc46ab863b160e354a6abc095088201dc02c80bf0f2e22bc41e8795115a1df439992fb225e3c941fb848524192da622087331d76473c31d8c29076e3552420c16b0dce1bbc22086611bb201dc02c92b9017e1e5c457883d0e9e1cc406480cb09d2139442082711aae09b2420cebb12aa18ec95a416b9bb2094c03b873109d605ac948884123a63a0a420c07700b202fc3cb88af0fb21eb4275874f012a1ccc1c9891d02fa05ec007818b04ba09cc13b827526162da20b5cdd902d613ac4208ef7241e3a8a420cdd902d613ac3a7807700b20abc05f879911421f3c78c91e91cee2104232807700b202fc3cb88af107a13ac04a87310d921b0c061925f11f3142c00988f89bb306d40d78e4082d705ac12992910e9e025403b80590e6602fc3cb88af0f5a1f646ec8e83072624740be817b001e062c12e827304ee09d45b4cddb16d239526ecc79911421f3c275805909231cc44b7416b812a01dc02c87330e6213ac9718dd91d4606d405f88410f2e119423488af1d4e1eb441e912f02d61b2424880c3241b1264749c4b90a15355e0e9827324191d3e129874f015e496c3a7c25300ee016476181b50e9e3b5c15e80bf0f3622444368d571d96139c7618ed7036a025490e8ed31d261d4474e85d925da3c3e2f880c309ce11fc2874d5784a63b0c0da807700b21d3c76b82bd017e1e64450882d012a3c3c9368d569e1f3b5c78784e90ed51d3e12984eb1d860254399928f1d96483c90e926f0e9e3b4a947c2531d8606d49718d579d3a355c2358ed0a4231ccc3989210a4ff0ebc173527b80ee016405f8797115e20f43d68095005a001c0018005005e12640bc920d1be212e40c582730159483603b8059017e1e6445087cf012a469410d8331250947de90c8ef6a3a7076494648998c7a22644404f198e620b2c90786cd0c6a47da583cb071aa13c3e22086e70dde19843998ec31cf63b5c7698d5b8ea218ec6aa4d5780ee01641299291017e1e64450882d0f2e22bc3d68795115a1df4127809524de356a420c0770e6239dc42091da9aa71ccc3988d5f1aae1ab46a94e939d863b8476b4e8789d213ac7438e931e0e3b844b44f0789ce3bda770c73307261d446164e9389d6139c78e4e8789ce3aaa4b4c7330e623c6c75b8f2f22c20e4c9568f2292ab025403b8f2f1d6e3c3c791874b87ee4b32129c23504a61d2c26b825712a30b0c3bb919d09ba4b2490a8c3b1e451d2e12982c3012a1ccc39889690e96039c9648257019a3a3c3bb808112aa19e473b474b92d2094c16186e7012a1ccc3778f070eee3a1c0d7874b0bde15740738e490cc2033431d89509d0f094c04a89691e0e1ddc16183c707c601dc39987311d0e3a4c770916101ce3b94066808112aa19e47504f078586491a743c96904a60b0c04a87330dde1b9c22082570eee198431d8951255d25a64b484e90e9525a612984eb0eee0b0c1e383e300ee25a47438e9309ce3a2a749c2c307960cc402c82bb017e1e543cc88ad11421df43e78e671c5d3a1e2738ee09ccf0164749496984a613ac3bb80c905860f1c3988e6725923a3c1fb8e87056e25a473b4e6789d6094c73387769d27054c0308005043538be16183cb0662016410d91a903aa38ba743c2531c660b0c1e383e31cfe054c2758777018a032404a807700b202fc8e98797031e22bc6ed883d0f3a4b3473b4e6784a60b0c1e5833100ee016415d863b0ef125a6176826c8ef325a405f474b836e4c0a355c2b32351094e12980950d563bfc27482570ef22972355c25301ce025439987310d56095c78187791dee458477c8de9019a0afc3a54de98e661cc404092a912a91de67818e830e661bbc373873108823a4a355c2531d06025439986ef0dce1cc427384eb1dee19849068f0284a7025412984d70d56095c3bc8c119876297e39984d70bd602540b387390e6e1cc490a8083096646fc89784ff03523c1c96d8f1908da29da3bcc73309ae17ac04a81670e6211042709215010612cc964912f09fe0afc786927f18211aae39987310ef2467479784e109ba1aac52f477989ae095a129ce8709d206d403b805904ae4ae405f8799114220b4129876b0f2a22b43de877d0e6617ac2f88c3b1c923c640aa81cb252e062c0c78e670ef237a2129c7330bde153402c92d3258e094a749c66124193a1e04a87331d26095c7438e971d361d440738c2d12b6) (q (ReplayFast.packedGroup 6 0x86c2ed8e27000a161c032444180d2110435cd26d24161e2a25bc3d30391110603481892572482c2209215002238ac7128e17096e06c470944b78c7601ec0088e1b01b201648d9877903aa0ccc70a82431c3901a627592c300d213ac0c4920b24ee00443998e251c46385c90c80111c46483c70c81d900f6386c06c8731012a38a4900928c80d3482c27580111c4a4b0c1fb84d90312004470d80d9096e389c39985ef0a9a004402c846b089220a4456877d00d2055470944b78022385c92382cb1c32076426c807b055e036402c8731012a4bf21ddd291257e3a720c4c01124c205bc35c818924da0b041dd874a83131ae400887330e6220fc41e808322c212dc7118027031123e617780cc907f05bc95c86b9002201643998731107e17bc2a688f9091a020c25b8029004e0fc48c78e2b1c2e0b742708451106221bc3e99145002201648d38e1891f31ae4399883f0bde15340b792b9241621062209215002201647158e171c4a1e2c31d83f724d6114470a883103aa4aaa41fc6e702de1bbc220866125721ae400880590e661cc404a883d091a020c25b802707e20fec8c78e211c5638a416e846909c21d442258967105a22843cc80bf01a246fc6ea483d82de1ae490593050f150eee39c87370e660eea3c5c01125a11ae611a86b88e9700441158e2b2592495235cc01109d21ae490584e71c451ae606592c9002202540b792b92416135c06580c9002208ac3988e2b1c2e389492a807b0f3a09c46ea81d301a239aa1ddc07f2392062407783bb019912ce9058e228777037c0d642578892094e8e5877c82df13ac12b40958372482c71440118022035c06c8e3902de004406880d7016a02cc067809500ee0b0c35d83cb1c96375c03e879d019a38d427384eb1c921ddc3a5883f11421f3c717834b1c6505be00880d901ae38e411a801101ae05bc720417b8c7635420b7c011019e1ccc04a83bb072624740bd816f019a1bcc373825282df1ccc616873118561bcc37786e709ce198461486ad1d36091c1a9816f1de10eee00880d92442004406880d70775094e17591e10e9d05ee275825700220364910416f86662e42008c25302de02bc008816f0e62135c977416f8022094c04a87390e661cc40bd816f0c7212cc1c98c2b185a1acc1f58e530b9b0f4c60044b3802205bc8ce87330e62457c7818eff22c2138452f416f82de004426b87330966173495d91f71dfd173625986b902f6094c04a87390e660e4c2e683eb18020f4c55845cd8b9a1ccc04a817b07261ae412987390f161d3c1f38389139a05040768f2902a2383a3c5c393012a1ccc37986e706a60dcc60083d31ca117360bd8393012a1ccc61680110b9a309c2e287370bf512ce35c817b0022135c04a81670e721cdc399873109b2137c3c58eff1df217ac7208083237e44bc25984ff0352378c786818f14ed1e2e00884df09b2094c04a83930f16295496b478b849e1ce439987351e4646fc1518def04ee2b5a35cc2531d8605ec00886b91d96484426d8c3b1da51d3e9428ba88d73004412984d909be3b3452a8ed282f70044129809502f6467431c86b909c21374608874e8ed70f4c5d4474f8e661cc490346b98e721ccc37986e71e063aec0408b0f07d6394c79683d302aa2ea44ee86af86f20d4a31cd2131dad05ee008816b1d4605ec8f4848d09b6470c75b417b89be4a243c58eb682d7135c975920f252900461298011015e496c008c74f04a6025403b80590e661cc46ec816b24da4afc05f8797115e1eb43ec883d0ed62104357817b1e063bdc8b08ef91bd219e4966849d0022004c25c817904be062c13982771bc60384055417b9d0e4afc6ec80770e661cc41c98c2b123a05f40bd800f01d6062c12e827304ee09d435c86391dc219e478a89688d5f21043b58dd900ee01643a7825302d649b495f80bf0f2e22bc41e8795115a1e2404a87330e6223e4781874b1df2020c8df84e50d5e378a47cc8410ed6376403b80590e9e094c0b5926d257e02fc3cc88a1105a1e5c457883d0fb21eb404a87330e620e4c6158c2d123a05f40bd8011001e03ac0c5825d04e609dc13a88f90c723b84356895508a215342f746399c2237c473a80510c7123e63998095072624746168077018a13a42728955259e1d440528e1100a239d2420c76b1bb201dc02c874f04a605ac93692bf017e1e5445687e7012a3aec4208ea3257e1ce4399873107ce3a841e78c7718fa1a94173484182d649b47518253012a1ce41a1928507d62ea23b5c16b02df0b3c39884eb250d05ae6ec874f012a01dc02c87330e6205ac95c80bf0f2a1e5c3cc88ad115e22843be87ad0fb220f43e7816f0ed6210477b8e831e06458477c91a7259a18d41fa91391de9210604a824f1d0e4ae46ec80770e661cc41c98c2b02fa003c12e82770d7221045ec8e9a9083376403b8095072605f400180e900b246a44b880608ed705bc6ec807700b205ac95c80bf0f2a22b43be8253012a1ccc398876b1dee3c1c7418ea322c24bb477c80c3108244e477a803525360192420c0bf0f2e22bc41e8635236611fc47c476b82de376403b805902d64ae405f879b112221b412980950ed63a6c7458e77262a139c74b92ed0ea23c3c2ec476b82de376403b805902d64ae405f8795115a1f9c3a780950e661cc442080810ed618d45838a390e66) (ReplayFast.packedGroup 6 0xf4c0c787a70eb229ca16bc0110e62373c6d58d9f0cf20e4c973406983121ce41f585cd00d20b5a35cce9d24723b5a12ec18904ba1cd439c873101020b2c136827103ba0a9c139824f02d649dc0da80770f2e1ae40088da71b3e490c02d83d323491e5e0088daf0d73037492044979c664bdc6ed42d78f163a5a12ec18904ba3abc1c980111b863b3493b81b50e721ccc1f58e4b07a6036c60782d701ba010c24a84f70bd617c424580730296073c3e188910fda1d5c94544958e66300460787371e4617242fd8c0285af3abc76687390e6a4be212ec4eb031249dc0da807700221ce4399873107d609746d38e771cf638cc072839307a6036c48c8c091802124c24a859517f602fc74b87950bd622b42f884ff0f7a07340e7818d031e052c6fe8ddb009601ca12ec73903120fac2759277036a01dc399873500b601a42f585ef0be215341ca80e10f960e4c0ec8815102e1ae44148e4f0f2e125c3d683cf05ae38f412e87db11421f3c10d83b115b6090414f47ad89d61cc4604849317f6133c27f8e450d862fe4233864b1c911e5e26c8ab0892f07641c9805b036a01dc05f87970f3222bc4508c3b0f5a1f6441684971c9120a602d84eb0e620f4c06d8c09092a4bf240bc0110e661cc46cf8dc707a63024600849317f6133c27f8dbb17f230ec2338dbe902b062402d806924ee1ce41f584eb0e6617bc2f585f1072a1f2c1c980e100fa004439a8daf1c723b4402186b9102a0f4475f816100e6090427f829f0151205627587311812124c5fd84cf09fe3b1c3618bf908ce4af224bc49704ba11241398465248a492a3e5c73309d617ac2f885ef0e720fac93b80110e6236ac74e8e351d660f4c06d86b90f9630242498bfb1876133c27f8eab1d4e119c5fc46b9808601f437986ef0de21aec3a7813f027a30ec899840b04821ae23e5c1b500ee05c40e687c311221e6c95980be872b016c0da80770e721cdc39a8731054606a43d3839303b220543e583951bae09dc06a8ad904ba12548fa4395902e0e4c3e587390e6e06a439a873107a64b046048a53072a124c6fb804717f613540ae9132902f00446cf92f71b2d20561c980111b5e38e46f0818f146e294c13c83d11cb6090475f47a7836a01dc39987311d3a377471a818f01aa0f4c3cec1cd14da29a43e1849522ad1d2e3cd80be80d3016c39c818907d649dc0da80770e6217343ce87a7072620543a585951ca20f4c06d8c09092a02fc3cb879b115e22443d687d9102e01a49518275066639c41208eec902b1e2c76947a780860214072873907d649dc0da80771d3a38d475b92dd01b61dac26d86bb017e0cc43cc8161114201cc3e784811cad1e7639c87370e6a0a8c0d4879d07261e9c3e585951ca24bdc6f747cb8e66300456b83d304ee375a3d3c7331c723784769818f0b2a29623cec7331d3a377471a8eb7031e0f4c2ca8a688b9b00443998dab1b5e367c89d83930b991e2e2ca874b84961aee39c86f30dce0d4c1f3874e8d7307b401543d580221ce439b8dcf2276372c6cf8ee11b561e740d48257a5ea365a0c4c0110312095c04082bf07aa12ce07384e701990f5612b8081057e05bc12483d50883039c8e343d58dce1bbc33080110e66369c6e78dbf2276356c6e543bb8ac6052216ed24f0125095e12b816f05ba4b42170c2eb01990b7612480110e661bbc37387311b4e36dc6e18dcf072619e4615913b1876198461c8dbe85b7498c40a4257802209246d54189849236da034c25d001e07640be8e8f0b2a3a5a008c0692492095c0088069015e01a439882d125e500469058010816322443d3401184ae062405880b900d2004402c87311c2e386c16d808123760b241388273078e0f2c0e991e685b701a439892590f15095e0c480b900221ccc12b920b1c2606cc7148c3b1c460f549708840831301a4924920b0312095c03480111c2e386c15682db015d095e35d8068831301a492481892416035c0088e128313062490580111c2e0ab415d8e1b02de38aa0c4d20b031201a41d580111c36389470b825709ba2b5212bc0111c4a01ec0348059017e477c3cc878b1c32228416887cf05c20f2a0c4c0690022016416183c707960f8c198920b11f6389470b8e1300f6062405f84d7248e25420c4c7950f3222b4450877d0f9e399a034c01100d2498204ac4f7258501a60c4801100d2025493683bb04ae0b740d8920b1c250b76398873322c20044259801100b2482c70d91f11c56036427080bf0f2a1e6445688a10efa20b427292e9004e0fc41fd8e21006a11a4978425789e24b0a04ac7310e6601a48b0801100b20b7405880bb012a13bc2f792e90a9a0fc41fd920b1c42388c786803504ae019216ec7310e6601a48b0801109660624034920b24ee0b6c246801100b238ac70d8e1705ba138406c84e525d20fec710846923b647cc005821c85b71cc439991610022016427892eb25d2009c1fd918f1c42386c7118e171c3200d423480d900ca1df445687cb12dd01a603486b9088201a40c492b924160044715878b1c3638947118e1700f6137416d8c3b01290b6e06c8059017e1e543cc879b115a2284448877d0f9e21b406c8011187638a43a8874b01da37cc16d81511c4d1d2e040801100b21d2c94b80611c2a00b401a81dd00560fe4710474b802230ec7148059029605040a183310a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x366a31bc2d1248117ae35a825e8b9b05540e54597a4d2018224bc07701d606340bb44958c2e00aa248c4cf0a150f5634a8746877f1fdc1cac8950fc5069634c8746834706943a281a286e31a7414f42db855e036c1e982de85af1fa43ec425d8ec6073a12bc86f1031094615c805b036a0b6c951417b8f661f4a0b1d20b02c505be40d884282c7092403482c3078e058c17691ba82c701a4161816304a201f40b7844100d21ddc0088da705861ccc37786e70e6244ec2598dbf0cc205ea128c0690022367c6cd82c30e721cdc39881a91b2e09440c7913b11ba1102128c0111b3e08ac39c87370e661cc40d48d97031e2a720c4c8ad0f55058e0088dab0cf205bc6e74069a41601a205fd1a904aa47ba04ac07501aa09ec01c808e80d3004403480950472366a04ac069012a004411c8db6812b1ce405f83eb00d249b439881891d9a392c75783d30726303c6048495012a058c792418980d202fc39c83eb047249b40088daf0b9a025416b40bf80d2004412880690022062405f8069046649b40088dcf247236aa05fc06905821cc49268069002202fc128c2331b6d02fe0348011017e06261198dc2817f01a40b7823307a901a60348e1700b6389403d81891c3e49dc70d822b0e62384c0d883d301b6094412b92d11c56020426e80bf0f2a22b43f391a5251609cc35183bf04dd095e70f8e1704ae136456f425781b606c402d807b017e1e64450882d09ee1ccc39886c30c6a192c2f7825d1c4509460c480691c36384c06d8e1f07a606c439c83eb1c2e016c712807b24ee1bcc37387311c52480405f87950f3222b445087e70f9e09441a98e1d06664a2c5c58bb7121a2b2c3bc8c41019618d43618e2a84a300441258d9a838f0124899406980d23a0c0c48ec3055a016c77c80770e6639040d780db038e457c05f8795115a1ef412b82511db60f6489e85f11dfa055c0e742518022094212bce41035e01dc76180db1d06016c156915f017e1e5445687e71e061ce41f58ef9002236dc39987311dfe1654122824b1cc23b6c0ea83d923660b9c3518c76838f3b0c72080db035e1ce41f58e83055a016c03b82571db60f641b88eff038e0e5405f41c789ee1cc40e386c905963a8a1b8c0770e661cc426d8595234a24cc6008c7704e609548928ea284af3b0c7208e8304ae0dc41cac4d914b90dc60088db7048239840ea84f701b606bc156805b00ee1cc48d992531d46036c0d782ad00b601dc05f81c78f3222843e784f7038d09762a6922884af39040d780771dfe136c97184eb1d86036c02d82ad017e1e6445087cf1d46071e156805b092101a639c818907d6097493b81b500ee004439980691b863a3c7668f251c96016c1e980db038e02041b88f23072a125c2f582570f8622443cd87ed017e1a9c945449789ae18e21cacecd1c96036c03b87390e6e1ccc3988deb03520b4c0c780cb14e629b42f586b30be22bea1b8ce4b1e4a06d403b8733233a1d4405f8c7d181e1e540b888ad0f7a07342f98f20838f3b3472583d31e4a1ce41f587311d5e0e4c6048c0f02c71a9460540698e7206241f5825d00d20e540b181c706e2125c1e78e3d0022165a24bcc3b1ca638cc37786e70cc2125c7244371810249dc0da807700221ccc1e980db06e23a6c6d38afd09d217ac12b87c311221e6c05f8c3b24350dc606d83d3010206d403b873300b60dc426e80bf0f2a22b43de86370c72095c2f5463980b6020439880cb04da09cc8d24637836a01dc06d805b09ba02fc3cc88a1105a004439984e90bde153461d922b1b7d0dc602d80db07a602040da807700221ccc6e784e90bd6095c3e188910f3602fc26c92d284af17c406e8043039a073c0c5814b014e13fc03941c78b8a49dc0da80770e721cdc39981a905a6032c2f585ef0be215340e38e331ca64a0c6eb805b01aa02fc3cc88a1187620b49158e48838f06d403b83d301b6095c6ed818f119e071a12bc1b500ee016c0e3818f1be2137405f87990c6e22841fb863b105a11420e3c7330e621e720b1c73903120fac12e873302c6095c31c83d306e23a6c57e8e970b2a24c40e346398f1639421b8c0dd00861ce41f58371036a01dc06d805b24ee137405f8795115a1ef439c83eb038e0f4c31c848100e6052c0e785f1042518e637786e70cc23c6c24bc63b0e9a325a1b8c0db00b649dc0da80771e5e46742ca80bf0d761dac3cc833111421f3c120821b03aa39d212bc0110e66373c6cf913b1b960f4c3a88c7c82c71ce41f587370352095c0b183d30c72125c02d893d0ea23a5a0b1c7390e6e06a412b83eb1ca639442ca92cb0d761d3c6fb804502c603b41b8812c8c730f4c24b84dd038e37bc0c7874d14e5125e3998f2f1be216540c78a6884af00446e78d9f04ae372a1cac73907d649dc0088daf1cf638e431c8ed700b6071c7698395092e30ec765863b245e488c10e449781021cc40e981d504de0a2c72d421d80b608721cac05b036a01dc3998de101a602fc3cc88a1105a0b4c065922c85a7020439c87350e62475413641c7a4ee06d403b87330b2a1d4435d8c7d02c2285c0e381c50bb202fc57c886c80d31ce40c483eb04ba0b4c35c806905ae0e5403e80dd238d0e560c4825d0e720fac35c87370e6a0a8c0d48797092e01a439c818907d649dc39984e90bd617c41ca4797a4ee39dc71a8ddd00b6) (ReplayFast.packedGroup 6 0x1ec43c780909c9f21c43c64e4ba40a023a449c03f1125392604082c90199391629a858c8f4711b429a80630f46043a720c3f50eda1dfa71ec27703b246ba71cc055005538d630987230df538ce06280c30d910b5e15582df05ae46ba717c2ab03ae09d412f4e2b81ea0522714c4f308c137f62768dfc9c4f095435290c89c4b0b0c1e54e2392de0fba1c3c387065138862dc8df69c3f17fc3114e1b8f9e21ca70cc5ff2389385e2de85fa9c2b16e42a14e138a4e16a209bc0ef030104c609b80190261384629085429c1f0e343974dfd880211726fbc5fb07de25bc1f44df38fea200221fc6d90c4d10de21b801d087d37c607080a89bdf1fec18a4deb8bbe17ea6f4c5b30a4215126f1c84b10ea188436b85369bc314842a44ddd8a3e151a6edc51f0a8937661ce87469baf0e741944dd5885e18ca6e7d17f1001372e30586889b8f16d425485a69b87218c42685389b7f183c306802a9b7704a41964db7823a15126d9c395101936be08581969b571dec3da4da785920a226d1c2fb0735367e0ee826a9b370bb41f348318a2e167a005c05b106248d48da923d001608726cbc07b09ba20826adc5c322d60e840668d5780fa06a26aac5b50b59354e02780a69aa3112c63bc25300c931060c9808e987718443444c398b7a06b2616c03508d2112c1298062985730ac871846d21bd30ae234846b21c130a602180a68bcb179429385a6982303d40c04c098d3a13520c1c5a3030524f6047893d0395300e0af814098030f4c0d8859697f70de40a44bd98a4e16c42ef85a6975305940a04b9187f222be2ae88ae919f1a4c4674b8b8302061407d85a68cb7032c28544958c32125232ac6550cb61bea5b4c61b0df52c3e2e08746960f0b0c17a4afd880a100c37d4afb874a0c9a57cc3fd08712b7e273845c8543147c2a14297852e0a8256cd28107712b5e0ea929711de086a181c303064d2b56279846295971d8c4bb4ab187ca1d1a54ec06314ef4814048432380a203b41918a6d82be04b252fc6950d1d2976199825094ab17fc3134a3981a228de017806093bb0adc91e49cd819614220c4c393056a06246ac8177001e098a0bbc393036a05da4b7c2c3088125a636586c90c221a3a4b3c51f23112556076814892a3072c048893d8ede1efa498c3fd0879247627b889092330d3c1a486fa91f70b448a448dd89e6157423048cf8c161a3a45ac7a50f1922c664881ca915f13cc22d48ad8c6a22423c8c0db032600dc3c848a785f60e5a450c5bf0a891e4613b8790913f139c22d489d89ce142244dc0c3078d068607081a109a2029a44bc0290875201e37e8746821b201c08648959042465a449c535021d224616886ca911b1a3c30586190429221e23f845c910b16fc3a3488383be085243fc4f52269134e38186fd07210a8626980a8853b0a843a1829c90f30fe423d843c90ef0f341e148718f020182437c0e1099e02a2436c3f90879219634b82a28f23023c3c8825e8bd701e413a81d70bd5216e171876505bd0ff61ff83fd0df521663fe87f0908b035401c827b10891f6e3ed91a30d552146911844a817f016c05f484781b6475a2f5c2ab0bd5211603a91fc85bb01d416e484380b646ca3bcc05b0ef121060699250907f01748f9483d855e4a2a41dc07b2599177627185dc82d7093c0b5483980ea4c42032c05900c9018602c806080cf0164033406380b2018a0bbc07702ed086e02d821a812701d4049425f80f2097a0bcc07702f105f603b817c889b0174226444b80ba112a047c075011d126e03d849a88930174224445180ba1142227c05d089d088602d8220843f016c10f449980f6126224ec07b0939024603a809084c701e4131449f80f6127a130c07904c120de45388828fff229c3ff482d914e21da414c8b110891dc64508770904f228442c47c991421f223d2c8a10f49208645692c48ed322b43b4481d915a20ea408c81d10211fee40e87fa8fcb20743f247bb903a1eea3d4c81d0f51206e4388864903321c4428481790e220e23dcc8710f71205644a888c900b225444247e9912a211a3f1c895106d1f6644a88788eeb22d43ba47d3916a221a3e7c8b510fd1f2e40d88268f8721bc44947b3912221b23d6c89110b51eae44888048f4f22443e1476d915e1db23cec8af10411b7644f86dc8f37227436e479991361b723bac8970db900563ba80148ee31dc400a476d8eda00523b4c7690029165e06b80590b2d0ee61c981b5056a0ee2355c05b0d55125e0d784968f2f1c748c3451181021442144c0810511084e0728212895f020c25740ad80fa02b2054c07d01510cae381832a865b1c0c19644b1810612c225ac08309691a2e398868a84e302041384269810209a2135c08104d509b6040826c8f2b0204891426f810209ba2a2c7010a8916a639985a88d1f1cc434745ab8e6616aa2d6c7330b59169e39985a6814f01f405340a580fa0292055c07d015518ce37f86328a971c042a545478e02151a2a1c7010a85152638085488d1b1cc434646918e621a42344c7310d110ca63818328865f1c0c19743278e060c9a397c6fd0e5d060e03f8182830301fc0c0418780fe061a2d7c7330b5d058e24681628f17057c93c476b88024532008c0111b8d1d3e0088dc28d7700446d946b9802236ba35ac0111b4d1ace0088da28d4f00446cf46398022)) (q (ReplayFast.packedGroup 6 0x3b8639285629da7013c0564ed1a14242ac33c90b092bf1d8c4af4ecd8c02188c6f7cdef10f9154e42488550aa53b1e39780c9018e020c04086e90e362572416c82d10153b0e1fb919e9d6f0324041807f0dd617b42d74eb38dd61cba1c0c755070125260418081119e01f401180170d2a25223cdc79b1597206429b497b90321e6a4aec6cb0d21256e7ff8fef031e3e3a4a4c4d509fe10f24a0c623126b1f643fb493385f2041418b492f85f20c5a495c3a11db524a62dc8dda922f3fec0c78f86922b0b54480c3ab07d523fe300862291af020447f88d7031e06447fe48d791fe01f40408f8b031a3ec2463c75d12c122fe30082550cfd22ee249859886db020c03f85b306d922e645c88c71176042c45f48c7820e041448048b99172231c08488d692271c6419a49118a2a15ac29c49058e3215ac08388db8aa623268ba85388f57124c34043c38a720ed618b838d8ff6214a1b6c5210b5908ce1e180c71d6e244c11988db07960f3400f81410296052403e808100fe0e3475788e1122a0c04464890520963e9c1cc880b0fea0ed407e815d07da40dc7a180d3005e0184176878311ee1eac13c831b06d9241600f8149010605c44ac8bd91595232603e807f11910e361c6890511c10f0e46d82331226007c0a08149018e0f0c4888905071e2382321c6430df52446757890f92761d6c4bf490582be0ed246dc2331d6e007c0a0814911b62414486c38f1d5d241648a83ad1275236e75b801f0292050411988da901b205440648db8ffe24541db897e8fff0e3475742339d6e08cc46d87fe92071f6431048db87561d1400f814111b60e241f448ff80fa020403f8fa32066064c7f648fd902a19fa46dc905122e0ebc48647ff9226240c3ff8233018e0f2c00f8141076a1d140af83e88fff1ffc77e48c99d66415a3ffc9131df2031c1e1823312263adc00f81410292020c03e87ff11922f642d983b502be236c759835f1da5236e03f905f20ae0d7c77048d9921e236a3ffc70d0602007c0a0808300fa01fc0b88fa720ba0e6440587ff109a0cd41af88fd11b216e42dd88ff125e24ac07e8517097614ea46cc07d00fe3e9c49a903703263fc4091895b125d23463af875d12b908ce00f81491da2244c75b80c711a208cc46c83cb003e0524768891112520ed603e83b5121f3b0c80081911f6923263b08932846723444898eb7018e01f403f8233078623fc464890d02e2245c1d788da91ff23fc482c3ad076e250247fcef902e20ed603e807f11b508ce00f814911a2376c4898eb7018e08cc2fd85c5079623fc1da89038eaa238a1dac07d00fe05c41da894f076e236e7639036876b05c428b859b10ce204492e83818eba25ea119c01f029223446ed89131d6e08cc464890f02e2236a119c3cd003e05246ed8141029601f403f823302c20e04783817111b61d7c4a489050afe042c7c18f351dea3fa401780d100c60ed478448db80fa01fc4818ff68467059477883ab07da0fa41ce88db0466235c77b8ecc846701fc0b88eff06b60ccc480857b0466411a77fc07d00fe40d47d281931fdd236e03f88db129224140b8810b06b63fba778c1650e1a0c043af88db02e20e6440587ff066a0d6c77889049def0d6c4638ef1873a0cbc11e83ee9bb31c0c6ec495b80fa01fc28b857b0a72240e81e81931f59234606383cb003e03f40a48ed11d6e3bfc46889111de20e744818ef512530edc4ad48d191fe3adc4898eff11a205c477b801f0282057c4948eff02ba052c03e807f073a3c3481a8fa51e82415c0d880d3005e1d7c787c1cf10e321c43e04f0d86b61d7448348d181fa1d84468839d118e3bd41db88e29e0f1d7c46d4eff803e05040af83e91def007c0a0815f12263bdc77ec76112193bde77b8ef98ec2234277bc9291da53bc600f814102be244c48888d9125224ca768c08300fe149c2d64ecd8af63b32765c02f00c6481441c4913803e05047688ecb1de23b2c00f81411d6e031c03e807f07560f0c1d08edb034603f408d8ef70ebe244a77bcef50ebe241277ac70d06020d6c18b885990b20cd2778ced71ddb0e841f4490f921e15ec4894ee1925e15ec49a4edb80fa01fc2de81a89daf1d84769c755128123fe3aa891691fb23fc486836511f923fe1af835b11fd3b36040807f20b2430c1c990ec9d97007c0a08ed11d6e05240638ecb0e860e9c1d083a507863b32768c07d00fe057c0d14ecd810601f400b80811d5e245449d88f712120eb41ab90bf1fa6095413c896d111a4252765c01f0282052403e807f034606a40af85bd1d5e2b2e565895e9d7f1d141f74eb7803e052475b8eaf124e1d744924eb79d7e3adc4934ebf803e05041c48ebe9d8f3fc40c98fa69d8706340c78f909d7f1d8448d4ebb83223eea75bc01f071e0502757c71d0e5d24a603e835f1d5e24a4759cfd3031e41d2757c07f20ae24a61d683b112513aae02780a89d4f07a40f586fa9d4701e415589209d3b37c41d380a69d37016c0ea87689d2f13741fb863b08a13a3e25892df0b6a384a745c07b09b62082743c2b9037248f2741c11f065d39ee06f8287015139de27a84609ceb139c2854283857e0a0c738c1dd04d139ae02380729ccf1d743aa8cda9cc3396c73087570eb63272730cd930eca328272dc75d0eaa1d8464f4e578c02189a72ac0510265394e33c849a9ca3) (q (ReplayFast.packedGroup 6 0x348a554c75f15514bf63fd831aa5f70be418d52f99afe1d646b252f7809a029a975c93506354aa6975876125514bce43d887d0ff62064979831aa5eb081c14f52f38db614ea978c8190a79494692887590ebe34a2976c4190c414bae560875b14e14ba65c4875916e14b9e3f99284a0133fe4804818f1f3934c62b48d30a5cb16fc26184e50a86148c29092dea5c7139428752e1818a4b7a95fc39f257d4b7627292dea5b70d6c5f152d7873e201a969d2d30eb61d5463d52d398fa1d846b052d18b7617ea967d2cd0eae1d5469252cd9a4e1d746944d0ba59a1d5c3ac8d0aa59b349c3b18d0ea5974b2c3ad925ea597319c3b08d28a5934b2496587570eaa35ba965d2c91ae21d746b952c98eb21d8c3af8d9296e74b245b7875716e54b263ac8763170d4b1696292c78ebe1d843aa8c88a58b4b143ad87671ae54b166508759190d491e9628761248d4b165c4875b167d2cde962875f0ec22cda962cb710ece2cfa961c025004e09c406592de99331d8464c52c18a02033295fc2ed054d4af68bf88a6a57714ec95cc81910f54ade45287f310960c5c95ac6db0a71347e1768207054d345e68f86a91a2d4ace35286ad19a14ac635286ad1a314abe08581091329494e2be9252a55b15bc2c28ca8a55714a437d52a98eaa29ca952c7f510c54a8e36f8746a5371bf473042f185e20a9a94ad29518ce1d5c63152958eb61d9469352938d463472948cb610eae2d72947c4450c7949a61d78c22990b32143b2876724d1321694787590eae3212947cc9f0ec63222946cc230eca2ffa945c41522cd33563b2876716dd2e6659b87631679247e5cc875b123d333e6678cd497332e6464c528986aa1cba943c357125d4a161ad892ea50710cc108c2110c6537ce1aa8df2a5032af40858d24a4e749cc3ab87551b1949ce9398d90a4ff49fc3ab8765168149fe5c3875b167949ee3aa875d170d49e65c48757170949de92d926f8eae1d745c4526b9ace1d5c6b152699ae21d6c64252638af215ec66552618386065292fc75518c9078e0f182c704e1496e5c38755170949660778134a4ab15e42bd85651975494e2bc856513d90bbe17782a6a4a334343aa8d0e95531d54554524f8eaa2dca926c7551371492e2bc857b1691491e3aa8b40927b034c49e45558e1615528e2c0db2389457e387915e9e5b01d47964e8780b63a1a2e6c0d70b99491627485eca3d7036c8f5479185561e4290ac07d2429469e07591a6a31300e48c451b380b646ca792c1b71e493c263808f08a473039c73a49058a2a2412620c037188120f606d883c9077137441d45dd837217728d4c037235125262dd89489d6f1c7475b4e9d81c23a7214bc0e1052d20e606888389b971a4c6e541a1809606823cac2c70f2920fe31d883ea45f13dc16580cc927f1d5c3b2893ea45b07c413f491182122442915c40d1c2948a606c883ea44f05340188c00a4470fcc2265221828e48764aa8164a3ab03840554d5184ea0b6a363c4f105961a1c363483f9aa220fa110c1d90441232602881348aab14542aa8569119115562b485150aa93aee8ea8ebb2079486e2dc8544a4331c5438587111b153ca66678cd30d46335a667c6a90d4a333a725c02f1c9503ee07d8f28a42b037447d521383aa0ae410d4c2981ba30a2097c04501da057409752118a4216a2907c615005548361fc889ea413271c4dc835b1465481e3258fb4a403039491351fd85720ccc3bc4e4b81a2392c03051c382a6470a8fbc0f523f547d634a8617094e1a22362c0ed0676300a361c6c301961b12898c04922613ff631d8ffca3e7170c0d651c5832647128f8c78d0f9207d28f4c5bf0a9114de28b8536a3cf1f3410d51e1831606028efc5930bcd475e2d281869d4746bc3ef8ea2a3ab064c0c68faca3a7130c89791cf9bd210e28e2c27b011d470e06b8060a37f06f416f51a9832646a28d9c07903b21db28d4c0d30121469e01b8191021d46763d287ae916b00dc06988b4a3371bd42a451978d3219d28c4c27b0125461e1988778a2eb075410d515f8d5218f28abc5c50bf5453e0ec8842a29b07c418e9149926a18a28a2c2b3241144f61c4812ca2771fbc16f4f5f84f23d7a3a7c1630e9d22c64589296a26b199c21e484180ee210281dc7f306393ee634e91529c9f393c04848b5832622d27d5cfab207606447dc4fab832606347d5513389521a2281bc1d5206d44961fb8498a24707c431448b5812222d40874d51802600146a850df8bfe18822a8c5150aa142fe34d8746a12b042429e50758e3e0df43974c2d87e630b282ecdef1c3d0b8e94f82e2a0af1c7c3975047871a200281bc2ad108520fe41f821ca0670fcc2338448a00307547fec2bb04393fc622580bd04393fb602180dd00e53fa600e8023005244642a34fd3a29e11727dac4f508b93ec62648fa787f612ba797c0eb032205e2796c2b101aa48f2794c5a323193c962ca817c9e47102437d4f218b4a4502110c2b304413c7621a80510c653c6e0ce81369e3303bc8c64f158fa61fc2789c7fb16b322ac3964a8b96b228044c6810915152806082810b14012d664d88a43020e2d62786c143003e0332784c51f0e4a1bea783c71f06f61cba18cc4150a7a213c42987d90ff6189c36c83189dff105477ec6010c413be636986d507853bde20986209de31cc43bb82d10d89) (ReplayFast.packedGroup 6 0x9ec7e64fc39f8609dc8474ac587620ebc56253d782fe4f5aa02c2bf04d9500e15f82c50d15500615f8268a7ff09541cb49d797420d844eb53fd83ba09ba9fdc13d07954ebe07a81409a5b34b49d78d42a7f306a490f81aca7ef0fec01553f5896a18341fd8632a7e7032c13453f1859209c29f7c67904bd101e20384ae9a7f486469f53eb85a21b329eed05507a640f29c8d3eb16314c8e62383ad17ed340e9c893231a054d6639193e30df54d069ee9358971b0ebc5c649ed93da4d029f6c0f90df54fae6c88255188d4aae39292aaa7d3045401553e7860a0c1c01553e386124f8a437c04f10dd2c065748b010af22bba9f2c52727b14f8e185802aa7c313a42844589a7c227ac2c48caaa7c3160c2bd89eea6b330341db8bb4a4ab172c6964b5796ae49549ac8d0ca7bf1c94294830b0df54ee62e091190056045c2a2411b82360cba9c4d3df27724e245c453df93ce32841b38b40a7730d949dc5253a1da434c1e99078941b0f3c1e890729417282c50a85d1141932a69298ca8942f285c2e38a12974b2ff41db8ba4a7bb0ec41d78b9c900f16f440340f181e203cc37d53db8d2e1cc43a353978e0e4e5a604c5c318114f662db85a697270bec17c8b92a7af14b42d453d58e1235029e9cd590f794f469e993d10b02159c50953d399fe28242ba8cb2a7a332f42b589f6a79f0e2c75753cd9a9215cc66d53c7a78e1d943ad8a30a78f278c3ab89e6a78b4f1c9e285810ad632ea956d2ad0e520d6c58f4ae595ca15fc2c1899895cb2b942c5899aa74f007c9d34c49989215cc62e53cba7961d6c3ab8ae0a7972c5c3b28ae2a7931d5c4fb53c799fa281c2ba8cb0a78b27d42b38a10a293452418a53c38eba2fd29e0cb2b06c226e29dfc6011ded4ef6383870b1a914eee383870d17e94ee65a08369137132663ae8c9893471ca44d1836906c22c6a340c24f0d014ede2d685ee9a7f1c3c69f53b58eb62e22340c48d0d010f2606183c8a7670fe422f53b19376268c59f835d16514ebe2498ce2a75b22943964d2b8a2e145469553ab85f24daa9d4c07102c94e1e9c3832698d3145c28a8c68994b106465253a7802e04cc99f53a58eae2d2a9d1ccdb0eb63142947c6a3251d4e8658a81f117094e7e66e875719b14e669cc8d60a73b0dec757539b8eae351a9ccc7571ab94e5e388871317a94dd630081f105f24dd29cac0c50bdd4e4e3ad87651abd31e663e875718f1329620a8ca4a723145c28c8cfca71f140c27d80cc964717042a249c193822c8c1b089b08dab1b54311520f8e421bec309c613241d4e362108548a7171b6c2cd538999420d8c519538783f20824015445988b219829c2c85f26893a8e1558ea2a4d749ac3ac87631af94e0e3ab8bdca7030e3429d537fa6a61fc29bec5131115328e20c841519454dee17c83590f514de627485e692f725ec29d53778e961ecc2eb431982120c629bac77510e623fa04fc09f23e54dbe2e0936ea6e7059c0d35371902e21ea9b7ce0f0dd636da9b6c5c10541282e2e485cb141509fe0f8912304fe1f9443e536b83e23b32960c4f9258114be014852ea6d314ec95c8efca6cf07c4988536595fa118a9b1d2b90c514d8633792c88787145c1e1535f834e06a49aec04b02654d3e38a879b8a2a1e6a2a9c5150aa532a69a78ca90ae227aa9a8d351196e15ac4f7535b818a17b29acc58719614d5e07c8144a6ab13948f1482b91da20aa9a9c85f0b354d462b3858114194d3e2b6858713f51ea608487a8a69b13bc258534b8822459a9a4c38902c94d1e3d88014a68b145c2cd533d803600a421c52ad86ca2e925abcb5724a9492e2bd857f0b0627ba687c60f03f618ca5b8d1610ac52d5e2be858119892d26687858914112d165a28b4916e215e45af4b45968a492c2c28b42968b2d142bf8b56a4ab28744fa8579140d268e4dd89a3134e0d7c4db4bdf818203242874b1f96be2ccc1af8b1e97572eac5ef49c5938a49549569344938b4cf44e29346a67b33dc6868573195527162b4857f196d26ee4dd89c526794d1e66285671a694d1667e856d19614d0e30286a30cfd08ee11d83e893db16242b7858513d94d069a085770b1632da9a0c9ef0ae6283299fc07f00fa06aa4e2c36506ae0d8c4e2533d976a0d644f249bb86b60d9c1b289baa5bb4b7426a4bdf97be0d5c643426b857e09aa99dc42f26730fec258520986ce482299ac5c126691abe39186ae97570d6c1b28baa9bdf0fec25a46d58daa37ba99bc04b01494cd608e854aa66704149424e118b663842998c42f0a854cbe36c831aa65b1c8c30a86faa65717442e48d3493830d6c1b389c0a2e70be4082835922e6065a994c5b30a42150c6f483fb00a610ea553c767154d222e2068542906f1c8437d463f8666222c41b863ea64f015402885489597105477f8acb10f54c9620c8e56a647145469653218ebe359a98fc0fd06354c7666e875919894c6e92792e89bc710646f15319820e26e218cc58106310ed61da853c9caf042c9798e56a5e34bc443d531787120fba51eca4b0eb628f298ac2f90e2e1dd2989c6050d5a4a3a988c2f906294c3649a831c9dc3149c77049878212261a985c4150a791ea61da891082b7214c3d4815a8d5f089c3575307809a02b2982c2f906b60c52791c4071e454c0e58c8759160112fe04684bea49f1d7c92752ff8eaa)))) (q (q (ReplayFast.packedGroup 6 0x2e60c780d3005e3d14235905300c21e0c3c287a70fde073c05c82df04ee09ec8268da720813d16017818f01a6415403087830f0a1e9c3f781cf01725212787d29f05bd26662dc85fb03161c04172846528d2063c77a83e509d223644cc4a6d8796030c28548d987c229b21f2c2e5031616e41f283e907da0e7446c85fb09d23c3c02980e705d6033400f8233027a04b2787c18b026e13a429f80e708ca16e49db48d987ca064c0c780d328d202141e685f1125251f4a398f451e6a236401781b11e1d3d160c581838b7217ec0c1854487cb16e42fd82e508ca064c0c7818b28d216e41f289290a8a48340c18ff51e6a11ac7fb432380a60c8a1f2c0530e0216e4172846528d2062c0c78ef509d20f941f5839d01da44f21f2c3e514d93bd68e4863894db1d1c26688bc93931e9c0e748bd81ce142a172c2e50e8651fc45e83eb13331e2c1f748bd85ca13342dc85fb09d2217607384850a15102623c920c85cb16e4a3f8053031e062ca3481370c723764204848505c916461e09471019910260c5814b22b90b962c885b901a651a40c7947f0bf6062c38081370c7237648a9874709d2014c0c983cd0be214c417294830efe1e0c3b787a70f5a073c0d88323117a16342a6840907da039c919904b0a1612e441c8279047e40fa204c5b90bf6062c09b84e90a7e014c380885d022625541a4834f078217bca3883fd0df64e3c0158619081122f60c7948690bb22f44cc89c913524e3c77a83c113790c8e0768a6c85cb16442dc80d328d2063ca3f85fb03161c0409b863922a61d1c27483cd0be214c47a4885d075606c40e787c10f8a48d441387ef0b1a15341728f4507da3cfc13d83231e753d1639480e70a16108421784c3113e19d47a38f450c6a23961fb84d908950b9647282e51e870bac22042e5879a3cfc157875d05c921767a48f4307be1cac7a045918b72034ca34818f28fe062c38081370c7237643a383cd0be214c4a40814b290e164442e88270f5a1fbc3e08783039e02e40d894831e860f8479f82df291309dc13d8f3d1b4e3ceaa43c0d3079a3d2401780630f061e143d387ef039e02e40d8905f07c24154a42c2df04ee09ec8278da72085520e0178062a903014c0c5915ca8ff51fc90d499993d202344cc547fa8d251f44948525028551f649485b902ca15141ba947b81f2052299cc4e5267151e65198757145d51ae00c946aa8ef0c041cc547586b626d2a39d47328c23fbaa39c15328c23cd2a38c0c906da17baa37c34b06860fb2a34c0e528d10b5e0eb827505ad51b67c68f870bd63e2aa35c02708750c360148027061a0ff2a34c1c7071251a403f8e2107423042a34c5b9038e51a40ae8ddaa8d316e42fd84e9090e51a429085eea8d313a49dbd46709864edaa33c4e90a155196261850a8f271f2c3c954638ce63fb2a30c0f50285517e022915ca8bb0114099545b89da100423154598016112ca2bc00d28ab004c421534d87f64d32a18c6932861514e27186bc866f016c19b54518712366e1cf8d9aa89f3fb41264ba381da0512598c5e109ca169a58ecb3117460d9458e4b3186be0d6c598544d821624ba36ac6d10da90b8e06c82e300c9512e02a821482234f9c01581110651102637a85a90b5a10249a6544989de12baa23c5d702f247744355445a232150a181c39d060548a61ce820b060546b625685a6a2f30dd41f6430386de0c0a5b8d14b16e1325602a908e800745e42cd400180ee000400191ac97d70ab49144b7d97d632541ab8b7c802b0fd40208014a5ab016496a5443806203ac0c680d702f25044031544189be40caa1fc0e5238d50f604082c7019950ee26c83f7089150e623c8b90953b03ac0d7817884db11b425d8a9c83d709b413481eb0d1150de2f981b30b9950d607a91d68f4700c43d1543381c2139426280a7003a12baa18c60b0d1548462d99210906b212c41a542f81b20192a16d1710329214627081d510a150ae2e09168a8530bec3ba54278b66169aa12c0a7054d508e75382709a3f0e7c68f51c5806e4712604c0a31811046e1d2811a9b6f17046db52838d3a4a0a6eac6991ba9462606a9188a47311fc91c4c4181a63102709c5b11c254f5e2db93d6a8430b1417a40bf84b202fa423c2ad108d22c606b88b0a83f0ccc90948518c7621447fe541d8fa21e0c03080050439506e0228072a8330e8c1018326a82f042c400541587461d1aa09c05308714e268c2917110010bc617583ec812f025c1784d5780fe355a955c07d0106135286ec07f010616b2864d3e325553f86a098bb706b62d0249dd0c91fc209dc86e48c1a7121d54460893b06c624229d8cbf719420d5c5c440dd81ba02a2506cd4b19ba159c69449bb941a436c1ec907e8bcb16dc2f249a3a76226ec4d1541386be0d9459552ada55a2c7aa08d1dd0efd4f169e2875527a134fe3838d3e8cbb197437d4c39874230e2a07c5170a755026a0492ca8bcb17940664e55835a06a40778e54a81b014c099532b8616463292ad32b24aa353a991d32319414f5690c93d4a81704742fd81a301f61512a04cc530ace31b2625c25504f9312662485690afe312a709c5df1c253c5678a867e8f37181417d879aa80f11146a5508d884a148c2a44fc9a176423413d8fc8a7ef430c86982771fb1423e04193f69f873f0c85e8fd104f2424a7e1cfc304ea) (q (ReplayFast.packedGroup 6 0x158437d49819302265c51d81091469265e0828107158526064cd89810216265a4ddc9bb24a53b2e0688eca951b012c09a4a4980a604d2522c04f1491263e4c78a8d02122912957d2af2632292a895c0e109a24f826e1c5171b861662818c0e5283540264c2875b13292e361d88b8c8b432f3461083ad18cd131e6128bd7075a31ba0fac4c70b4207d27fdc1291ff52fee5fd81649ff70e942e0933e9f9714542b485389f47042c8044ebb8d323fea46bc07d00fe068c46f896b11ad248e12a808300fa020403f808d1f963e8c24981711245236675d88d89ff716fc21792aa9fd7184452f4faf88560a8268fc69b1a3d219603e808110c93b0e34e912a898302342604c4b92d21a3242cc71910b1245e48b8fea97bf3ebc81881911ff50efe26c8ec282db0efc625416982d205b48cf44298d322f7c21492aa9f5725dc3ab897e918b3eac4624eb7810601fc37594451d6d51a62f694458b6216b24b2c75712c9257606480c7010602044ae53fb831e072a4b5c8f512d60954492519b8b7e10bc8cd8dd49aab009c29581811aa94ede0408083119d084634d843504214cc615280df014d07fe30781ff1ba92f763af875d17b94bbe37f86e10dbe1bf433a82350cc14ab61439224a40b13c44484839a40a20e293cc369167149a61138674a4c7198433a524d8eaa2e1a8f8c75518dd076e0ea81db062946563ae8a94a2ef1b6418a5165a396215a829c7551525412e864904b20a604248b287552192412c829810906de4592129c2532875459637e9478a27b131407084e50a15414e37e870324f2160c82950f5936a1d5c4dc50c98dfa1c04967508fa32a1882829c7030dfa49344db504d8dfa4b22825d29b07121cfc81f929b071203f40b2503f84920fba81cc1d5206b0ab410e50058ede46a2801c4cf1aa52f2e37e92c4963f4ab458f8bcb06ae31927fac73d0bf52d160858a9696031c0c37e8701168a1bfc58081f11a26498c6b24a498dfe1c044364a179af61d5c6bf49fb86e60d4a4d6ca91021229224c5c9ad1316042c4fd4a0b9416285c50f439b85f609541cd4b0f8e020e9c5874ff38e024fb47848142912f006c44b4fb7809602b27d9c5bf26613ea6864802a9f4b13dc2778c3a9f43149c2034f7f85fa0c5a7bdc05901b20aac3a54f6b87a60abc4224f0f9e1e4a5a7b4c7010e6616cc3a34f5f8b6216f40c34f558e821d141514f538b82511206ec04301b93d3e0268df08647147c6ed83230a853d2649485b91e8f014c2a14f43a2ca14548bb4f41876e0c041cb4f1b89ee4bba45ecf1b117a064481a485b84f603548d187eb10b53cfe0258df09e7b17042a44f3b89fe4b1278dc19311793bd60c9818d1f41376615c821e980f325c60383b7175d20fe270883e9b4f139c2304a3798d649a46a44999933206440c68fb693333ea40c99038918b23147ca48e391c61d5c46f42f181ca120444f8023019a0f0417848d99f323fdc0c7900691ab3fcc0c79002918b40140c78ff4917b3ecc0c68fa490e3258c47b81f11211217601c827b23e24622416c03300c51fb63d387ec8887017422188208f930094096474f804610ea358c02f011d19ee3aa836f8eba28c20e8c755039b1d7455f41898c161a4c33d40b981e204b2045c5b928fe17ec29f80530172034ca348085079a17c438080ed011607443e087bf246a1e043b7818906de073404184c3225e0fec84793390bbe18644aa8e2127c61d0c37d834f07da19eea01844086df03b4029815f0282050c1b785df025a0a4e8d583e4839b16e429f81cd21ba16b478d8e20839b16e42fd80ed00a607341f483a1073a04b41f684e90bde04f41198f42839b16e40c485fb01da50e4274853f00a61c040e683a1073a0e7c1f0812d1b4e3d14149867b07820b441668955061a153401581df146e1d3c3588f528e9f00e404a8f5f011d1ac67a78f551d2e3d4233dc5fb09d203349fd939485270304119813d0b2107362dc85fb09d21c043a383ef099a21720c4c7330e7244bc03492490f161d3c1f7408b8bf603b42f8814b0286177c897818902aa055c04586bb0f1601a2045d12f01da050c2a68141287213a402980d3010a0f348d583e5025a0e741b78dd906063d047b48f6b07de0fa42668293035e0b0c22088d5039a2314045867a831317ec076814b0286177c897854d02821c94a1c84e900a6034c0428075079a17c48d58189005e054c1f2812d073a0dbc87983ef21ea19ec82c81af039919ee3e087bf246a1dbc04884b9117a1194a1d43e5874206a21efcea704d106262fd84e9079a17c47bd8f7f00ba0fdc26c8f49035e06240e686770f821ef491a882108a20aa431a86b10d9a3e020c4c011079a17c40d781cd0f7a208415481891ec63a9c13882690d2e454a0c4c18905663dd49248f5c85cb21c40e841f589de3e9a0c1c5b90bf502e60c5818f03260b9423280b9125248340fa81831fee11ac7fa41f5817251a40c5818f0326060c79a41f384ee0aac16f40b98e0216e4172846501a651a40c5818f1dea0f942fd84e911b214fc02983ab079a10342f8813713320e741cf83df287203b4096814b01723cfca448da71e8a3cf481f908f1e8e07d40f98f3a83eb18c4a2541f385560b7c3f587c9007217ac0eb82d703e607d433d87d7105a188281fc1e503be09327a2cea70a21369e1a7855f2441) (ReplayFast.packedGroup 6 0x3a5ca4b85dc800f3e7407a8f83036a095c7c4805b00ee19741dc84470e9648f43d99235000e15341a88f950c76515422843518a9a03d47c18027003e15747cd85dd0b2616547cb8adf25824502003c0f51f0601dc32e81b504ae3e2402d844712421f0c01380071f360d4431d88ef1f290d463a8865d28a619dc1a8400784ae3e2407a8f8300ee06d4223802715aa3e5431d800723fa3e3a003c2571f1218ec02d80f51f0601dc32e81b5247a1e0491a85af028e052c0b08c05000e3cc22d7c2571f1218ec07a8f8300ee19740da9186888f138c27084dd1f363e547cb855d28b50ee67ce82571f12016c07a8027003e18d41dc86e90e421c8c0a38351088e135c27184e11f363e542f6911d113d111e33b86351f3a3e0c0da80770cba0094490874b0f861ec43d386bd0ea23e6c22384ef1f4a1a4434b8268888f052c0da80e90bde17b42c985f102fa3e141d781ce86a303d47c181b504ae3e2402d865d004a0d421dcc6351f3a03d47c181b504ae3e2402d80f901ee19740128dd31ba21bec308835184e23e2c0ec839306a2098c33c8f97229e009c00f84d709c613842588f9b1f2a4b04457435180ee197407487dd111e1ec4938817d09c213742c98f9522c23e5a12bc657044e0d447ca865706963e4409f80f51f0603e400f8257019e033427284eb09d23e5c2d78f9d1f3616543a893191a5d095e07a8f830cae0cc41a58f9106863e3c1a88f9504ae3e7402e81b5027204fc03b865d003e13ac7c280cd07a2039c072946f1e62054c4f089db088e111494e425780ba06d403b865d003e009427089210e96095c3f787b30bb203340738f851f1a47ac1e88273077209a47c545d989c206d432e84e509d23e5c7cd85950ea20ef43b385d886a3195c07b80f91ba637441a886fb027e009c32c84e708c5195e07c80f7004a374c6e882290cae3e5432c865f0df5195e07c80f7004a08a407a8f830cba51c411c8f31296a195c0db94bd89d23e6aa5ac0d9291d44b6896849e8caf37446e9865704723cc47ce84e100ba01dca5a94bca8e351c400f80cd019e37446e980f901ee009411486571f3a138402e80f51f0601dc32e94b5297652f6a5c91d8a97706bc7c254b59ba2374c0a581470e42191c37d465d855219747ce8025296a52ec3268228a97752d411a8f8d055e522aa5cc0332935197632e94b4a96f194c114465d8562523a32bc6570cb952d67c482b31f160ae47c882bb1f3a0aa40128dd31ba20f2c138830b0d0a0d3c9f64e8f89e21a0c74754b383663e12a58cf91264706c47c2400d9f1207547ca8ffd0faa468c419800d2646052c364400d89c20aec31d814b00b6114400694b10d923e6aa58cf85036648f4a57c0db267152361629240a83f035c0aa8062a7df0adc9f749c9846a3e22364d339048a3e1c07284e9295e3e547c280db0472092c7c48f8f07b252347ce86c91f22143c0d8941f0be227243e8548d9f0a0f640ea80db1ffa1f448d187a70fd652847c5948d1c9217c47c881b1039d52be7c284f3115e009c1248f8d04963e3c7cc83d90aba0bc40a454ada31a3e0aa55c01d00e544de89b8f92800f018c003844aa40f11fc2009206a95308fc7c354a782ae3e62a52c0db1f09528e1ec8f84a9430aac13a91eaa93f036494b549d81b20f3c1578f0f04e609d43ca8f8aa93708c47c3549980663e1aa4bc7b3105d525611b8f88a92713d4231549187ea126aa47c2351f195236245850ea9170d2c7c8548986960524a43c0f727d921de155827510ee3c3aa42c465019e0394a04cf851e623e640aa9298a25b19dc138424184823e3a6e7c6350d952fee02f8bfa868b06c41578820817b0d1409e8dd31ba202f47c88349069e211c7ca84e11b9e0b447ce484795fa44b21a2c165067e3e4405ec13d027202f40728bfa817b04f40a583311f32374c6e888471e6205941a1834506763e2405e8f9515fa23be23f889e817b02d405e84d708d613642708f971f3a020c06682cb1f16076410d88ef2531211e7c2813d0272052c19880bb09ae3e640b08f8f07a20bc47ca84d909be13847cb8f9b1f3a020c06682cf05960b147c48f8b1f1a076442382510316475c7c142f189020bc4896920d1b4e3fa46248669281138e61fe8e38a903164c8d5547f848a3e1aa39c3d9039d373e26f8dcf1f3551c611c8f30a67309247c653239f364c662a78f98a61f016c3cf884302de004c24f514f80f2453a8acc63b09c248d48d1844b00263ff210fd159043d492e26193388d9313a40728e4905a223ec041848b12d2142c34a86c89b9f13647cb8083287d30f60dc81b51f3616947c14c3781ea301e2d2918c8887110c0a080191f3211ac9008f30888701dc6028f8f172e3cc47c281af01ca091427482491c923e1c11c8f8d1f1609d47c482ad01b647ac8a284430fcd30160b08bad9e622e5e2358f9896af0b441e5495b9ffa3e52324c54d0aba3e6c28784e30ea206e498746439b9e1f5a148c29110dd1626324864288f711ec903458596ae1624925858b0b0a27fa45ec8bd12b52e566038c3d075a2fb2571cbe7191e0eb461b4adb95b62eb41db8c0495b70ec41d78b9495a7301c1d883af172d2b1e5628ac715a60edc5714ac5958a2b441d68adaa4a74d049914c8998ce32242bd8ca0958736b41e98db4946b3194538810b167d266e9578a08932f))) (q (ReplayFast.packedGroup 6 0x522a19ec22d1f0e1e143f7833d1f220d0c88b8f8b1aa23e1219ec0c3045a3e1c067833d222e21dc7c544838066033c032417b855a5294003878123464a644b8817a88c711ac2368f9522723e4a1dcc60b0c650d4601994a500ca1df46ac82b11c5e20fc7c5943d1f110b06160949507723e341608f85294a016c156824b04863cc47c381d51f32055456b929706621df43c191e50f4e087423183510c6a3e4448e88771f363e2c24186c71f2d0d460aa835088c752941688f9106a306c41e985f7039d0b061dc84eb1f1e0d4407282c11f123e347c283d9000e3e640b284631f1613d42e986aa88c70d440728f9909d63cc41608f891f1a030c36586350c963e542358beb09b23e5c3438e328583030c16043519f1e3e342758f990b5e03340408f8b06a23e3c7cc85af09d6118ca5184f5855a529427a45afa94a0aa416882cb059e3e447c58f8906660f3c35584f5a34647943f5877d05be09d47c382451e62056494c846d08d63e4c7ca847b87f211ea1dcc4eb01ce13d431a82490c963cc47ca866b0a16091c7c78f9908d605641dc8f9309863e5c26c83f7089620cc3c38067047e52621dcc03507e60564033877d2396111c1dc844a8b13142c2dd850e89eb13ac8a144519ab2114427a8f8a88a31374228834b222d11468e58dd31ba218d432986470ca23e541fb84510a9a522227ac679291e38bca4d448383663a2a231cdcf2289111e073948c8773001c01080170046020c7cb84d91f2a192c23f8fd286a33e24160c64d0d95090631a941c8017002ca2b845082fb19347ce417ba85e001410d40078cba03a40138dd31ba203d407b80f91f0601dc003835104823e7416282d105960b3c7c68f911f163e24a52839300b605ec0be8f950b5e3e6c2ec8f971e4a136c8db417d800e09047ce82cf1f1205f41658f8b058a3e341688f910d560ccc7c7833101ea3e0c1c994a504863e1c14e8275158a0b5a0bec00704823e741678f8900b603d47c182d11f220b2c7c5839303b20b147c694a506a2032c03b865d01d2009c3e691a3111e477491e826302fa136433b83b882f7001c1208f9d059e3e241658f8b03b20b147c694a505a23e4406580f51f0603e407b865d1ba6374431a86551f2a19640bd821c8483001c1208f8d057e0b047c58f89088e1f3423186352289118e22387cd000e09047c682c11f120afc7c581d912b6001c0658027110d111e07a8f83000e09047c682c31f220afc7c5839305823e240ec8351019619740748027111e4774131817d0cee19e41dcc59325be3e5a120c2411f1203d47c18007059a3e441638f8b07260ee41e98f848773529416b949a848352941a88007019603d47c180770cba009c1dc8f9b09c6111c79884631f2a090431a848308b90906a529037229e3e1c7c582c91f2247f41204463a94a18ec81b947e888f0d4402d80f51f0601dc32e923d246a24848da84471f2a18ec7fe877900260014198845119364762223c35101ea3e0c03b865d000e032c07c80f7004e374c6e8844308ca4542221d1db25aa18d401a91368773009c1dc84e11f2a157447743b9842e529400380cb01f203dc01380191ba637441dc8f31048a122c9008f8722a200321dcc35100b603d47c180770cba48f400380cb004e0ee47ca8b9722b10ee62ae846308b618d423291da86a303d4a5d8f8284af2e5c41f40079f0a110c7ca83b91f3a007c013800709c63e6c2ae889f223a4912003c0f51f0606bc1a884431f2a009c0038635110d001e12b8f8901ea3e0c03b865d003e0d4406680cf000e111c7c8444387723e7400f8351019a033c0038f9104ae3e2407a8f8300ee197431d84e11f0a06bc22343b986a21b2c6e88dd301ee03e40038f9109ea0ee47cb86350caa110c7ca43b98d060ee437d44f586a2001c7c880f901ee374c6e8858927d5110e00f8351019a033c0038f9104ae3e2407a8f830cba136427a8f9b2976016c03b87791242516419891b5088513d603b81b7088f4c043bc43b9869e0f2a1a8c3b906a23e2c26b80c5000e3e4412b8f8901ea3e0c32e801f09ce18dc2748f951f3a3e6c31d81b7229d0ee61dc8f3101ae3e121dcd4af1f090d4607a8f832976139407a8f8300ee197426b82571f12016c3cf816f06a200941388f9709ae01dc32e805b0f3e05bc91e87810cee372c1dc859529790ee626b80270032127c24e83f707ea12e47ca8f930876119423e940886a3135c01284f509ee13c47ca8f9b1f2e16541fb912c800f095c7c4805b01ea3e0c03b865d01d200940da800706a2111c3d885dd09ae13d427b84f10f3e3e547cd8f9702de165479283f707260ee424f45dd888e1ec4003835101ea3e0c0da82571f1201dc07c80f70cba00946e98dd10bba18d432a8f950cb23e2c13886570cee1a1c7cd8f9709be16549874659836a1974074802703b20e4c8a7914502fa13643e685931f2e223c96f867704c5195e13886850d0e1bec39094690abe17ba2eec6cb000d1766a498e8f132d16be2ae9492888f009c07b80f9000e1e0c07a8f83036a01dc32e82571f12016c1a8874b003e135c06687d1004a111c7ca84d91f2e1b2c31a91451f161a1c13844479ba6374432a94851f690d4600f80cf2481001e07a8f8304ae3e2400f8f9d000e033c06684e709d213947ca8f9b1f2e165498c8350877319dc1388f8a86a3) (q (ReplayFast.packedGroup 6 0x1e7e17d9148802713740094779810a09dc7e4477795fa116a3a8c98f0ea2041c08589b28ea3280c0828b5a816b163442b882723961f0422480bb016a072a3a5c4df0be6153c22491650b191b261d683b718a90b5e06d83d307260b5a35ec07703ae4d1c0bb468589ca12ba341c47f1139175e26d85f30bad19fe23694371922507a32fc0eb0f45196623486588cbb06a402581a68cb331dca1d43bf80f60efa32bd0e30aba4392328c25526850e5e33f880d072d192607781868c8f012c05345f7a4aa35ca2ecc6952265174e36f86e71f7116be014826904de0b2c8fa45898076034c0c78e5102f115861c1811a89eb009c00e812c893b12740838109148d1276547810516b9120e2418a89020a2d52241c10702122902231c4e5098a478a228cabd020a2e12227c6ff217d11361d0818088871844305867487931a7428543518e623c6c3bb419185f607c41cd8255245a064418d43438a3e3eca19ec10b208e14f2178c70328290b1e34d863285830e946dd42578d2a1a22120c2551e8108b60b38da282fb12a452f412b841e04ac196417b81c202920b9c6f70dd20d4a0acc1931ed502f61d083ea80270fd4729400d8d861b2c278868e80171314055400789923aaa002c00501ce3e647c681591f120ab40068f31000a033c00580071f0a118c3d381550481002e0068f311f1a05647c4817b0f82001e05e80071f2a15747cd8f991f1a00347988005019e3e140aa81b30be617640e78f8f079a0f4c7c8833f0791001e7c681591f120ab405e854d000e1df48e591e50bee174c10e80130899001e0068f31000a033c003800b0282052c5cb9298801700347988f8d02b23e2405e854d000a033c06080071ba63744392800b1f3615647cc846b0906019494c8f87006a13d40ef8e391f25002e15684df2966001406785d3001505667c68173000e05041a18f8f06963e441188f871f3200347988159293905ce05e80050186374c6e8813d02e63e542ad856103ca52da0b9c14b000a033c0068f3102e61df494b949a82e702f40a58f8d0a9a0014067800d1e62472c0b98c05045a3e1c94b833d0c6a113c270817c82e702f409e800d000e2ea205ec00d1e62001c5fd8142800b0b0422882571f2a02f431a8da7000a1574a598f9a817b0d447cb8f9d04ae3e542738451000a52c47248f8b0cf20b1c7c481d9017a0bc41568007228a1f3444792a704c6142c25c849d0b2605cca56400586a23e5c03d800505e20b1c7c482ad294a0d447cb807b001a3cc405e82571f2a139c221863508c63e62002c0bd05e20b1c7c482ad001a3cc4a528059000e210c3bc800506624c248ec445184ae16ba1a8c2571f2a0d4412b8f950c6a11fc7ce84511f22095c7ca876b05e252941638f89055a3e642ad840109ce00347988dd31ba2454427a941d0f66192227ac00d1e62001c0a5815902820cec7c7445184ae3e54273800d1e620bc41638f891c923e2c23f8dfd0c6a19548a28f9323ca00d43be942f08da3e621a8c47f1bf90b3e23f876a817b095c7ca8007017a0b3c0a140bd84ae3e5400380bd02920b3e2ae8f9b09c6162212bc589001a3cc417882c71f120ab4a528256858f0d44178845108ca0b1c7c58079059a3e441678f9d055252940068f3108fe12147ca8f9309c200d499192d488a30d441638f8b059a3e441678f9d05e211447ca86531bfa13d47cb445186a20b1c7c58079059a3e441678f9d05520bc4a52800d1e62016427084510c8e3e5c92583fb098644bc33b9431087630f402a89211f0e1f7c717464786a20b347c882c71f160b3c7ce82f109eb529416a8679046e08c47c783cf28d911461a882cd1f220b1c7c582a905e200347988f93006a11a4a52800d1e6208dc11880651f1e3e1c3c283cf04ea44ea1a8d1f91f2e11441a88f9488a3139c06680230ca611fc56f435188a23e6c274943d1f160b047ce867905823e7427482f1001a3cc45cb8351293511460068f31172e136403d82f1294a003479882c11f3a0ac422894b925a911460068f31000e13d40dc8f9108a205043be814b25310bc67c6823505e23e222eec6691cc10bc62ee84e705823e749198f8b056e0bc40ec800d1e62091c11f821d1f1e3e1c8f280330efa470c7c245dd939217747ca800d1e6219447cb86551f2611a47ca85dd0ca23e5c32a8f9307e60b043238f9c8cab1214a3246519f2a0b047ce83f70bee191e42894a88bef00345d645dd9f2a0bc406580c9047e08d47c38f8905823e7480087d5106611042728f9b1f2e4c6474b42f1846a3e241788f950ba718ec2c4c2c11f390bc617882470c6a11fc91c91391b4e37f426a8eaf232d0bc611a8f890b12032c1784589846a3e241608f9d0b1218ec2d7c47f1f290bc631a82c11f3a18ec7ca84e7096611fc011845c801b3e641608f9d05e2122c072824b1f1e16bc7cd84e30ba609147c3854d1f0a055c2f9800d09ce09247c685d90f8a1ef43f788692942176c7c587511c923e42006cf8505e2122c1258f8f0b5e3e6c2f9815705823e7427185d30a9a3e5400680491f2640cc41787a726721766a529472801b0b047ce82451f0e122c072800d00e516be2d78f848ba73e140d98f9b0b5f529c36442f1800e050c0b08f8f05e20914160848b1f0e3e74006c23900190bc600381491f320d547c284e705e20f6499c44f58372) (ReplayFast.packedGroup 6 0x420c1fa84d903ae03648cf4161835e063406b81ca82030404000802d077e03ac1cf87bf23ba120c0c6813d02c20f147998f75051a05dc7b141018be2000401683bf0296120c0d7818d0396036c0b08100890705847a641019e660a547b3402d82d200040a585f104e600b4080818f035e24f401b802f077f057c0b08f38861b458c5244101810a059c0a5816102be3d3446c8e4a805b0e8c757814b074e0e7c139813d02760f140168a8f061a040483f430d831e4aa2016d079031e06bc49e802d006e04d480f416980020e9c1d1873f0e72147c49481830f62044c728813d0abe08cc1868e3d1b563a9c14e82e90881040e3b98fc682031d549a040ff876e2932000c3a707463e3c00089cb074e0e8c1398131136e178c0c2855d01fe3fdc814807700ba23648039433051a0a6414a8e51035e40ac80a900d202e409c26c83f70556075c02080db02d23a8a07fc3a7030a0e8c3db848302e2418c02e83a3074e1edc241817111720614098839f11b250cc1468299052a038406682a9207a419c82a904f2086036c01e81d7020206ec07f83be8203017408089a7135606f408183be82030174085810113b206f41df4483890627f408589ae8f6f1edc4c189a485af403480a82d7202d1ede082810716591ec628f8e1487674e4c63e415b832a1edc3da87f510be4e2c18b4001874e0e8c1cf8a3d13960e9c1d1839f153e00041e2815b0eaa4e74530415b874e0e7c1d189cb153e00041e2900902b60d8c3aa83b312524e7454843b3874e0e7c1d18001078a04c40e2ce53037f04fc096415b874e0e7c1d189cb20123e3c503400193960e9c4db8745073e0e8c54f900900021d543ad832314e100060c285c50262056c5508a5914a6232c52b898306c606fc0e285170a72408c7fb8dc30aba214c1d990290ff6136418b8f7f00020bfc1df415ba0fe401c0ad83af0f61056e52c8a5314ae260c1b1851702b614e2550c75b140f29a453392a90f623abc1aa8a06953f40245508a6314e60d8c54f8a931f1f394c8ae8928953f4abc5034a91953e264c5488a61140f411c8be49b78e8a17ea4d6c801038250b24c9c993135a041c0828b5e9327281c4c9810b136d3e36082899a967f28d44008b3e88a31144517409381a6024a5e1c3ad28ed2d461d783ad14a1272e1d389cb1822384a4e5c39f19090cf620a833c9307272c52b81091305272e085810513952c761aa8eae86470c8c3cb4ae3963a2d4462d835717850ae615c82b521410e361c6831a95b72b6c5714f8b875e1f5a4efc36506ce277a7c4c75f0eba34ca7c3c0f702913e160c085ac8e0f1c343838bd69f074e5c38c8bf69ef749546b04e3d822604840154d9f835e367a6aac2ad1c791ece0d787b28cff00d433f465589ca1952252c4a51aa907ce06a81f29ed701e47bd4f498b622cc204bc3a1012d3cc626c91249483039c52045d38b76174a2fcc5f9225504ae1d1812a9e5f039ca104f258b7e4e3274bc15d28bd3a3e06894829d17153ca204a9d831a2a72660c7291981394e28f8f489ca303848014e338b72152a711c30b27d9374e39c93f89ba316f4a054cc18e0e4f52184c309265932d665a8cc10b9632fa6e7cf2f233a469a6ddc51f2302509c0c34dab80a2460a6cfc0d327f51ac613b86b09b0709248694d2f809e0fec264843a99ef1394a324cdf87c21d1a654c5a522951a1e16586871b3d328e0918dda993b4dc48894b83874220325c0cb831701326e180891298ef240c9454c058b72301483a814301da30f607c921a980b51ec4aa854497f70e847118eec97d7107c2a14bad81fa4dca38dc71b1c1d2e0e3ab8b829207240c4274b978d360e7c17692f496ab042c0ca4af18bfe0bec3a28af116aa2eb482e81f1172e200407e85451bb6152c289840d0c4221cc3ba871515320e9c57b4bad86aa0d8c1ac872f0e3e2edc1d08a50972f17fc3a287f70fe21fec3ec8621081a0a8470a85130dd64c5436e872f06f62f5a5aacb5506ee0e2c8bd8eaf0dd62e8c90d4b5b8c4624d44cb4b5585f61d94082874516aa20041aa83590e5e1c7c5db4b558bfe1fdc3fd87d90c4210341508e1518de144c36e4af185f61d1439f87390e862d540f88af122a64a525aac5ff20ba188c1b1887d18ce1fec1d08997020a2a4a56fcd5f02e22afa56bcd6102e22b0256ad0c51fb609dc86a4ac5958a2cf45c2835f164d2b165628bb306ca2fca562c35706b63272356cac51b0e1ab46c64ac58d4a1aa46c14a8f9fc24ec2544cd8b1b261a8c6c84a4189d6143a501cc67021629ca30ac6110c2a09c24f0ccff0b06284a4edc68f0d120b2c36549c999524d4465589ff0aea33da4d9c5bf0a8520de3048836932f0bec18d498fa61a387a4b8d0a107264292114c24d059a08a24adc17103820eb48c28dab28ed22be19386c58dda1cba1ffc51f1bb6150c029843b004e0ffc1fd815f23f6050436280691e110ee634983b8910f149c6e347938076106c3c9809090ef07c443a87f3265e188a421c1f110ea1fcc419d1770c450df61be8eae8fab0dd41f743c78faa0f1c1d082d107960dcc4064827994632bc2098cde901b0bcc1f747df8e524b221e3c2d1078d1f7683a8e608fab0b4447d807f078e0f9449585b724751f0e0a788928f670534a2147b1820a042453347a389ea186c8b6801b02591b762ff87150db9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0e6a387571a950efe3398e608727277c93c89b086fb16c42f085aa86f700c406b814d00c10cf6073850e864715344f68cc50ae227d216bc6ad15110b1e20c92f125d90a164f68a111976161c69a41c18ace459c41a846e836b081c16341698bfe3bda0b0c06f0499024e3bb866080ef3ecc37a8dd480030e9c00080770726024c553800100ee272c049839309e20e7c0b08c3102d20d8c5d5813d143905a63a28169038203f40da41c19a9e05c440087f10ff21dec3dc87d707ae46120b4cd4f02e2042ca0b87f10ff21dec3dc828482c31d9c1c9409387261d9c4e58001074e1d141d18323072613c41398093153634046138673197e05844868a1482c30d8c2c0833d0cde3532049c7450646024c4868a5b183a042c09889cf06c607047ff867306f6304c5c985810785024e0b08171012605a4082890d13fd05a616b8bc706fa27fc1b189ac812705c42a6851702162c740b49417037a1fc43fc885f0ef61ee440c88310b363e2c6d7853b09b612ec01d80930bb621a43c4439389e20efc03b800113960e9c1d1839f0e8a0e4c6388a6b190e32041918c610a2e042c241866f18fd120e2ff8673189e1054481853a8727272c1cf83a709e20efc03b83a30e8a0e4c63d8a6918ea0c8c62f848318e615f43398c4c8afb17fc0858579082a240c29e44838726272c1cf80770cde31ea1c9c39f07261d8c3a2839f07460e9c241832318c5120e27883a7073e1d8c2418a6f0ec6042c8be884910a6217c3dd8c0b02e246142fa934489071d8c27883a7073e120c757835514de302c0b88169282e17cc9c287f0890715f403b839f13ca04f41cf8077181a13c41d38a7102e214c41d18a3509061f5c0009341191113c600083a3073e2e641d1800119a9120e405880f109a1ee440d917d16aa17cc9a243bf873e19a41c9c00125890b5e943917f17850a167c592611ae506d66ed8d0c82c31d94552415b9e26200203bc39f00024b1a01ecb8d182d00b600b874e80030e9c1d1839f005a000401e876100ed040e27884ae80ef03f449492470eb634a40858ac0807b01dc0168285075a0c0400089cb074e0e8c08193b506ae0c5c3f8877b007a51da081c761005901de016810300021d6c3b08bf68003040c01689cb074e0e8c3a281b500022e7c03b815b0bf501de07e892900ed056e2e28b2b05f629445ed81711d5e0d54400815b0fe21dec1eb8398800306d47578355005a00044e583a707461d14142838f0cd219bc2fd85c5030a058416b8995157e2ad45578af10ce6160454142d7875a0b5c40087f10ef651dc3b28ade85af03f44948f8c82c326e45258b6d12b6041c07e8160853311b42338f3682c324a40b0428d80fa0a720b0c28d16c1040e081839f02c2398214ad2af13362a4c0828b6082c30e9c1d1874506460582147c01f025905864e583a70e8a0e8c00085fb030a1714142802d026206d43b28a3115be2afc5c381611abd0a366828a9302e20582142c02d036a1d9462241b58eb600b20bbc027003a04d2016c02d0e8a0e7c1d183a706463982016c02d136d05a60b8941722e22d520abc6c1187500b600089cb074e0e8c1cf85c5030a00b463c813102ae2ff45998a6713b205c49658161820a3abc1aa815b02aa092c79a415782ae26142c092a90ce629920abc16102ae1d5c60541578a2e05c42cd886310ce1fd43dd81690eaa264c4f28b3f02ae46120b4ceaf06aa505c3ab8b3c82c3145c4f392af181e2d042c181711942166c7578df310c500b6016810386fa0e7c730402d939617141d383a3073e040c486802c827705c428b937f1001000e0b88517000500b61d3839f02764aa492f802d25a504ee1cf92a0805b145c0b8859b10ce204492e802c82072edc5398c0f168231f46338a030a2e05c42cd88630fea24bc1aa8eaf151d000e001947681ff2cbc531810b184101de5958a5102162f3202ac0550c6221e201ec75b15ad00b63aa8bb480030e7c0008eaf1cc10006000837913960e9c0008185005a00f414a8fad051e410c01c814b0be20e7c13983c520be40f40d8893d02be236201ec001027a00044e583a7030a00b482a85f1073e0f1482f93dd04e60abc0a5903d03620402016c7450bf605a4000814b0be20e7c13985e3005a03fc03b81af007a3f640818fd107b2036c0e787c50fde04f41e282db1fbd040e1cf828501ce3f348e88fdf07a20e4c52e891b020500f60008169005a03fc03b81af0bc617140a585f1074e0e8c1cf827300fa0a3414c82951ca2038406682a902762a3409e83c51376040480b865721b642f484990e101d600f40c6805d07e61af2080c0db05be1fb40e7407793960e9c1d182731f7650cc14682991ca24224837906b2106075c02083f502023a5c83c8077200e157407591b9210a1f1c02e87688203059409d8a8c81ff00b42f1807702d200040a585f113960e9c1d1810100b203fc0b08fbb200e50cc1468299052a2a34728908920de41ac83980e92106075c0198e41293d05862f880010bc600b408080ff073e04f40af83c5000a408c1468299052a0b5a07fc14b13960e9c1cf80eb006204f42ae8233078a05dc0c680d702c21f043df878123ba018c24b80ff1fbe4404728846921f903fe5a880ff14e505de03b908520fe06d47dd8059074e50cc1468299052a394407080cd05524224837906b20e6) (ReplayFast.packedGroup 6 0x10bc4f34e419aaa27ca711c5331df938863ab8c54893b049c08b8dbe8907120c24e8a049be71b0c87c49a9815e01a24c3c9a9130e28fa136c0d104d937ae3858f829bc716c46f546b181a21ac24cdc99b25f108067fd820092670d644994dd38e6e374a6f0c3491f0d37462918f2490b70ab442d42e581ae0b92136c03b04d906de0db94468cb300d432c477985aa1de22ebc1b30bad197e0a8865e868b036c1a24b7d81b23c3a41fd1bb1e890aee15d883e802b01ec00a4a9395262df20c4d3b70311288e38a8a228d03298c3408c089b87103c301862099071d7c64140938dd6024a177c69d01360bba174c2a7054a0ba41384c0d8b6612c409b8c0c93f3105420989f89ae715fc2c58a0893c31d544f04c19882a104c60c4d6f8e521d5496785691a9135562bf858b1409326e3aa8c5d98ba32f42b48cb298bb15cc2bf8cfe90230edc64d438390223172088c38327ce044261ed11924350f962de8c3901de0f92088c111004a4e1a0a2c145174630f26a7c39f05da4c5a5e7c70b0e1a2f3a67cc0ed02c92e6e17c8b9a97d744645f5812d0056107c4334beb8a8a2fac71e4bd18af615bc67c474f8b2a1d3a5cac01b03ee5092569cad317291c263848bd0975f04244e348bb8a2e22ea592cd150b062892549ca9306b60d7c59d4a93975e0d9459249bd934e3aac5494125824a08240fc89bc9a9b0c1c0a043a597c215ec5e64125874a2bec197812527cd26f61d289bd27ce0ca2686c6d70c4d34163b091f097a31c2c3868bd09a03177c0c14cc582160ed2501c0c3198908062e08129211a280c2a28525040133562d98de899971a742be40df81be33161e580bc997f1d545fa45618416158265dcb2706ce270a1b4c70106d132de0898c4c994b2b744944ca182ce02141f24c89809e30e2643c1310009320617d838c98ff16c47c24a6ba82e042c53587f898fb10446734c7b8eb6322a63bd2db16e9302e3b08c0a98eb059c1cd4c738a4a3132638c729259d31962de916898c74f646084c6184aa05c48284c5fa4ee48a47304c5385da2762627c69b22a5313610681fb005530ee88c8c3a9893108c7d44c3b9c7a486a618c6ff0e62182c9ef416382c63b92613cf6d203e053483c4c1d8c1e38f260bc41f2771304e2d88746815300640544c0da42213bc2d9465d8cba02a41f24bfda6aa01a20f5c1eb0d1916ce29085b31f0a03bc2d64bfba2321bea5fcc7010df61cdc2a24bdf8e021ccc29086fa97b701142a44bc78b4e1cf437d4bc3859218525ddc04b054d2ed62df84310a8a150c2108e3c886316fc29191191c7a10c42a54bab9e8e15125d0ce5308761ec24f0c9e10ad215dc5044b998bbe3b824ebc9d710012e4e1b982f307d92e363ae926686eb0dd43644b8b96f20d946474b559c46050a1c6c51502160e3429c4b5187121b2259fc3891c41065649487b101fa0652596c517270220020cac1950116065a58ec10b2299172665a85c90ba232da578c3a70146170c0d44adf8eb2330a56bc2ed289e4afa178c5bb05e12a9e733939e8d9324ac5fd8e168d831afc36080cc807b00f45d0803d0d922fe201ec03d075a2e345de4aa1811a05c48b9415b820a056a54fc70128552a6e1c483ec93af05c49bf43698a3e483a196d1190a89083e1b489d718a507f61d18549065a1494291820f03f9196e061865a91f30ba447c4a938b8206b2548c2fb26d5125624a8690951346341f24a63874e298a53dc0e300e5024e37a86f90125273e2e08dd11b6e04744d385fb009e133c07d89ce930f26a44c349af935e4c72539c2f305c129c606f80aa9353042c08389a893d310644f442f18d3a0bc2535c8191f9529a65c585aa935f1d744d74a679bc64eb2532c69d25ad298e34e80a3054914be012852e94c305c4046819694bb10d478e854894b702b4769804d0771296634a84a902fa1a34308891c94af32c46528cca94a714b48d6802a949b28fc0f88a7a8647125437d428586460a124fac42113651f6e3ed8d54937b04949f4436986d227d41ae8bba86d30d7c1b489bc947b03b40a14a35a90e050a511c605251d28561f9841a90a30fcc4284a07873a0fa24ecc3a107dd0cb64ec832c940704a416086f90a8927fe20a85ff18ed27f637c921a93cf16cc6f049e5a3ca1df4a1749df8b2605e24ecc6f90a91273e0d38e9d0345272e1d380a30d3a0a9a4dcc5150e2a17fc20a908e936f17fc22286211c36457a4d8c0fd0a950646439887d0ef61f943fd8190935f1d7c66149ad873a0fba4d5c23124c50f7e344868f05960f7a4d3c5c10a95269638080f10a7e36aa4cdc7552641245e48b8bdf032606347cf49918e7e0fba4c2c08d0009260e13a8fbc92b73124636856718c924f63aa8cd892374a9c0094903910a1d5c465c38112ed22161c0897e8e0f1c2c3834867a2321522426c3b7181520d602e84e1246d206e29a874a9023146462f480b8eaa1d74679452d8a5a14ac01547ed98d61f1e3ad8d488f8b0e7c1f747bb8c16055c4ed435186a201a20dac60b03691ede2c58573141d1dce88d8d6f1a8e159469247679ac634e42e58d7c83b30764159825e8e9f2a74a08837a87270e4c6468a2306c62dda35ec6970c32099c34546578f2a46c41a945f5810248ba2edc5c90b8e32f22bec701110913c63ab8a4e890712744c8810b13690f5e56087571579)) (q (ReplayFast.packedGroup 6 0xdfc2ee832704160c9433a8eaf060e0f141228da7041d0496192803d064e0c7c104820b03f217741bf83c507461ce43a18703024a08047308eaf060e0914107c329041e3dd2100c931040210da192c327041600f419285dd1fc219d4759921a864f3f7c1938fdf1d5e255208ac32b0eca1d5c08a432b8fda159c94a4329a1f63dc423590fc864f1b14195430795b62b4c2d089ff14bd0c16a3385fa841f11b42338f72840741f486c83d921d5055e30881571ce21a3a100c43d0dd2102a092c45d024a185c7c34153a5c61352092cdfd08ba101422a89da822b31bc6478c6713fe325a01ec03d1fc2045476d8124822b0dfc1df81151d5e046e0138148822b00a42ee81150d8600f41bf8e5b078a3f842f8925305ae19d410085610236082c19386ed0df24264197856121de3c0c0c5869b140e0ba47bb819b20c242040d781531161046e72d9253078a43bc107802904de4b2c4cf85812209045601e8fdf022a3b1c0924115807a046c19481291fc23f7c3398afb04161cc44038695086e3abc0fc94190bba185c7c3852b1fc23f7c01e811b15f607e4a0c83290e62201c08a82090ce63abc34a85bd1f15046e08d803d0bba1bdc4ae8125003a0c1437c8fe10b7a0e1c101820b06420c1c7da84ad1fbe19cc90d8f87086e0eba08dc03d0dda1be47f085bd0c7a0c1c08d8d4c860f0c84183918d034d18f62de90dd17b2177c09284010ac516be2ff863d1c36188a1d6c3ad2562345a263c617081716bc7e343db8186031436543af8df21bdc205895d02490eb669392931a4500f601e8203070f22bc7ef43839a4a1a94694411fa6620a7a088cce119d2344a01ec37f075e30647f08383022227f44e9837f0bba3f7c75788af0ce61cbc0f793fd047e1bb41c380fd174e0eb436183c5007a4a549e5891f11fe21cc43d877b1032047c667893a823f10549459369251a1b6c9ff403d958e2b4c2d0803d1c3e21cc7fb891f0fa6159c9468651146d04464fe89d31f22252408f811103f2185c165438386fe0e0c1d7c66f1cc10e0e1bf8383075b0eb46be8765191d0eb63ab8c7a870730647f089fd06fe0f1438185dd07b61a7c3618e611d5e19cc3978bbf086e1bb41c380fd07064a5448f8ba526d243fc28a8f1d1a550e0e01e83ad0b4210542b3891f26d24a3426383af07050f6e1bf83bf0bba30644e980ad1fc227f41bf83c5029610dc7ef8eaf115e1cbc0fc8245046208fc37686e9070e3e1c07e9295171e2e9487e8fdd21d23dc487d90d7216600bc23583db055a38847bf4ba5904e105420c8ca6971f00f41d6856714bf131c3ab8a368b4316845d283af07622e3a2eec37f0bb927f609189fc93a7082474143ad875a00f208fc731065e0c9c08f86f90dda1bdc4e9452b895a14ac20542cb8d2a297c165868899d3104420a8ce899c3104c20a8ce09c4f23dc12a892693a71c0c7c8869507bd267e51589d3145e267c7138a329a0f341c68e4ffd86fe0efa62bc7650eb6336a60ccadd1a9a0ca2609d103218e19e488243d58e620f525dfc73318250eb656d8ad31fee17fc3108169082a30645df83ad18ad3fde43d881926164a524fec9fd06513e2e2fd93951f153f7e1bf8e609f17142c06582691f15281e3818a071fda038c06189ac9f6b4f9c2d78fde88bb11747da8dfd019607aa2bec7310af93dd67ba846922013f861bf8c849f0f11849f98f869fbf1bdc7e393e69fa709a40064c7f895a31fa348c4ed0d213f467768e2513b13f3611f83ec9f971cc4361823f015d3f1e2538a5e9f3b1d7c2c18a1e9ef710646924d078eb2341a2fbc7591451171e92a85f71ef6171c6a54c7d8ce64b22503ce6b00e6011419749ad853a0a9c34b9422873b31f4688437f873a0dfc1f7823f06fe26b450382eb1f39281e1bf8a069f7b194c1264fbb817a1ae45ab92169f7306bc90586389f5b17ec7d4c0e728cd3e9e510841514093e967d389da95cb2b945778581133d3e7e013843c9f3b0c0c1e54f9b8d924b2210ed001043a0ab48734f998c9a09327c3c76b1f0d28463b58e771b951f6e7878bf2817f02fc3ed428594220a12770c9b31d764462667cee1199d28464f68a109f2f16fc26a4f958b72454a7c9c2ed07dd3e4604184a702213d6e3ab8cfa9eb33d6c2338f589f1b1a5c95f4f8b8a1613ac8fc80c909293e1e73b8690801b003434542cb859609a27c1c05308793d768458fc504f242827a6cf4d1eb93dfe06c82e7253e01827b3ce7708153d8e7e1918a9e9b42dc23490b89e8f50fc2fd4cb589ce0cf22edc39d262d17262e48cb50bb6331a794c763198d3b867948ee0994f1d5c65343e781ae073a114c22907cd3d1627485fa9a6b1d5c67a4a1d9a8e35742e88d92942328742c3856d1421287650e85751a693cde217850690b7075442d90349e6b1a642be4f338ec634da792c76317c13c7635286a31a8134ce69987591a913c3e3ab8bf69def1d5c5de4ee58e224c4a770d2b319b53a8e3ab8cc69ccf032c1e54df385ae37ca6dfc41526c64a2a667cccf19ad070620881c09a7736fc9f18f0883ff466c75d842f0b7e1a6484692dd009a219c0ff817a8c27184c9ac4ba78a060292089cebb2336375408981211b7d0d961b28ba6854b020403e82a498d300047b445699a2a15a469d44319d7607fc2188fb2870731a41c14e4b8c0218849be877493cf) (q (ReplayFast.packedGroup 6 0x6260c48e5a8aab0e843ea449d8dea127479e444d8eba35ba0c4c67103110d067d48e1684df33546f48e1107f630320c4c7df04de248c0c4426f84de201c137844d027a326a0c4c3410aaa09bc226803d031217944f683731d7e0f922f2c03d04de06242aa844d038a1eda0c4c55504de062422687c5027a23da2aac729259211341378807064b0dcc3ea87450bf613a428580e5064909be394826f25910ce62e08127035909be2aa892304dd02a68c680a90671155613782ed0cce1ca42aa818904de113417982eb259224ac066865d0f3613942f2813f231919762de83a10cb91e6e66087290eaa1d7462f9273259e2a9c4058d891a923114208879a8aab199c2aa495d8eaa1ca44ae455584de15543ef89239f52060a2aac44d0aaa00f433d87290eba317c967848306ce248a2aac26f089a09242aa499f8e823eb22aac729269204f407e87550eba4b3c5538d890aaa35224ccc23502e525763ae9277259e24ec55f48d78eba235a137c66704de0d061a0844c923f0dcc1f6426f8e524b2448f826f089a00f40e28cc10eba1d545188abf170e31141b3815a923f0624226826f0e524b243e2c5b9030604f4274860f10fe4d34708460f8306335496c43e58a3e376c5d581be838b0714494426f84de1f7a1c3c373049909be226826f06830dcc4ec43398b7a0f94544426f889a09bc3a191bc84df0ce40c4844d0c661bdc374860f04de0e7c14f81e327e227ea137c33923aa0624319860f04dd0ce6226803d0dfe458c1c383a10b7a276405e87d526be0ce41a0940d231e322457c4387889a1f140c48ed3267a09be1378f62870b0dcc192d46f049906263ef860b07721a4c398844d0dfe0e1c2dc842b1f2a199c1b9891f0a423d241c285fb03120c94285491f8d26199c48f83b8870f11341c388af85da1f161b987c4870f1a4c39886ff18ca182c1dc93b7089a19c4333933d06e60e141c38fd3115e0bac024824c92a70d54364444d8e524b242268e5b1c2e13a42de86711f5a280c285494585da02ba06fceab0186037a29bcd5f0a6e349a49dc10b12473be495b872c900b1d7439492cf154e49dc2bf880481c7038c153487f8bde17ea41fce110bdd20a627a8c0c889b19c428388291cb6113434d92bf18520bb43338b97222e19c4126838906aa0e7c01e86ff177e1d74241887f27761cb445287f3109620fc4978317256a2f2241fcb5d22fa2daa414ce5b089a1f7c17686670d360e7c37f8f95177e1cc49fa86c313511136338844c900b1d544028abf17ea229408592e68ae700f493d444d8ae61134394870998e215fc5534573889a00f43ae87551a4e33cc55f8bf5170e336c20882f906b63312226c72925921d743848671089a396c414880b23aa1ca43aa8aa7231649cc3958abf1abe15cc2c5808d0926352451887b1071237bc7eb48298a4237a47a48e11267616ca384c7292592202c01e875d2776201472d844d0ce2199c38448058eaa1cb45fa835b170d1c264148d012776229445488050e122a5455f8a7f15664c4c55b47098fe620a468087290eaa2a9c8c5927717ea35246c4808d0e120d6c49984451da64ecc33d83891fa920a69dd87290eaa462c939880b24ee357c55f8bf5011a0d6c249872d114a20a425e47098fe616e44d8928489571ca490493c0889b1f7c25586670ce21a4c1dc8e5b0dfe20fc8b18709177e113470947098ce212ac1dc86670e1220fe680892289571ca496487290ce20ee49db8e5b007a12ac41f893b061a4f144578049269124ee4aa8de8907f199c49144ab8cce19c434983b90c1612ac99e865b1fa51c2699e86930c160e1a255ce5b0cce1ca439386930772182c39886ff124614841ef84ab0e120d5441f9431240a450c1f6483f9d4e20fca0083ec8e13199c384872d114a20a439483b912461bfc39887270d26182c29083df091a10343aa875d2316202c25f8abe92471a4c48fc60b1f4a13ac8978dca91ef1d7c3ae8f890ae6330a3dbc75d0f6e32e42bb89f291ab1d7c3ae8bdd06b62dba458c4a90bb216d44ed84f714d120e641c8a3882030abc1e98100915f458c99e84390a5a31fa44dc4a90fdb176427589da867f1c9437d833f00d10dbe3aa836f0b061fb243fce411aaa160c65748078eaa35cc659858313ed1fb63ae8d268fa715fc29b46db8eba1d5496786db0b0628c236dc75d1a4e299c40543238e620c8a362c5771a9118f61fe857c8aab11142aa45af8b5e1bea2eec0210046186a2d7c1ed223102b605685a1803206020ecc6ab12a607622bec1df16d115963ae8c3e8ac31234467452b8eba30d20ffc9e703fd12b66988d0888bb350c6b685651a4111566b28aad0386323201ec03d1e0e3f7a205c715075d1016a038cdc87b3217c88a4327886618ca117c22f064e01ca1d7c4450b5d0e8e67e8d1b088a32c2088c11114ad0e1e7e980cb1f490e1611182251fa50cbe7bd8cf0865725b4470892711ee251449189588653266446a8004864f226c1a9432581ca09320b0c16101990c7e27b89da860f1d74605420f8d2a15f201ec03d070a3f7a105c41925764bb2104cdfd10fe1a22100ca2b145e1a9451941f993d627a44f8403d9ffa0dfc01e8125a7461d5c08ac76518a900f62ee837f007a0f141d1832703f2082c1048325024a1b0c13786751d5e0c1c100843d07f6247c08a8c128403) (ReplayFast.packedGroup 6 0x24ac1b6875d0c3a005c010821500fe23d4483895711be24940f8817120851e7e46883388aef3b5c19cc03d0ad200f41aa861d1cb60ce43ef879f107e230c3a285bb07de0dbc11e8576918717ec274813d0bdd20fe1aa861d1cb60ce43ef879f0b6217ec2f08a7322f20f049c7943f06de15de2bb8164900b4b3c55f8d49190231123cfc183027a13a42f7878b830613a47088cd5098629cc994870d8b2245e219cce5b06aa1b243ef409d813a0ce2384c8c306ce242a10fc21f05bd129e00b8023087a4aaa210c42123ea129c7b3428d81020a3236dc09d040a01b4216812700ad1b5660b8f528b6f0a7c0f1824c8b5700f472d8d4f0ad112b60498e5a863f0c7c3444093807a024a04fc755013d0e965e884ac81bf16dc9eb85aa813f3e745a4409381fe027c4a98092813f2354049c3a50e0203fc06f87df012613342678dd318c9024e1d287df01fe1c0406f89cf074213fc04f809318ca1b5435d82471f75024e36d83a50fbe03fc06f87010e6a3f443d884ff046e091c05e8e6716ae024c70a46db8fbe037c27f861d14551b560728072813f049c04f469f85da0d021d2c3a50fbd125637392a2874b03fc06f85c3074a028c34e83a11a9e395495f43a581be1ca41d284ff0e110e9693d83a5114a210c8c543a58eaa1cb438686d515a10d061d09316839b20045d687d681bf1ca496480df039a20fc0c140df81be0bb41d241cd94ae037a0bfc78b23ee069a06fc0ff0c3a05fc34f81cd153e1bc470a80df1ba507360e680ff092a1b6a0e6c61d02fe1a7c07f83a106822a7c7b481cd17f90d0607f83410db505fe07f879f02fe1256175892b223905fe3cf80ff12560e8405e8e670db6060c28280a91c9219744de88fb02fe169409384948db703fc1d093170db51e7e07f8341074918e629089e8874b03fc05e81cd9cce29b207fc03d0eaa0d6c72d803d0e524b2407f81cd0e021e7c33b8755074a1a741cf8f95177e18e43ae8d4f14a518e68e48a4b165e2db40b88639049638721d2d27b0f3e1d543ae8bf527562c5a0e6c1cd0f3e1ca449d92510eaa0e944028aa89277493c0e6cc7124f61e7c3aa81cd0eaa03fc533880585f21c34300944d12761fdc3f887d91c461dd23cfc72924e620143cf80ff073e083a1d2ca51074a24ec5e6479f8fbe201493d875501fe462c42181f10daa1d744528c450e5a1e7c20687b109fe4f3236ac1f10da920163ef875d277603fc27f880494cf2f344f684ff177903fe01e80fe8fa710543e940ff81fe202a0c8c19111fd03fe72d875501fe0d6e93d835b278503fe3aa927b01fe1f7a1b0c2fb173503fe1b080fe880f293c91043618b720dbc0f7875d0e522fd41c082f92622417476687f71b1249cc3ec836113ce18a40c18b3f081a13a43a185431c22101c0ab49f9912e512a07fc36f03de1ca407f457799f22322255c00107510e1620c853a86cb01bc066435f86be0d6c1b2435f966a0d7c590436f9cb6056e3ef8577031212ac09e815b06aa0dbc4fc8385171927e6181892380e223de67c8165026a005c4918591878244721c2c189095615dc09e836f0b220e146a788f6870b353c538838491ef062421b87550eba202c8c58abf104e23da491d17905d6447247bc1f1011a3efa1c2cc2907091646255830324f515de255830302b615a693d83670cf507e64fc81f8864b2f646fe8b9882b712ac0ad813d06060624192856906df060c274860f0bde38442429328864b12ac0ad813d1a9e0c0c192836f0306183c28284e923f216441759178864b12ac0ad8d4f06060dbc491832486df1ca447b927682b70dbc25583031f1e49ec3aa875d146235242bb93bd188a28c40ad8abe86df12ac1b9830302621d5414a836f203d297e934824c8ad31d542b446d1871201c490e44ab831212ac3688389030613a4527947d244203f43d8840d171a353c2b9875d14be0d6c65f4a5f8eaa453458b4a4f80e228da368c1890956329401e86d10eba27045e78a2114ce34e43fd857716b11b46255875d06c300f41b089e70da21d5452946d1807a49321b0d24d06c21d5452f8b170fee1fec0f887d911561b42255c03d14d206245448a690ae60d6c2558d4f0eba2f245e08a4f159a1064563c10b03e22ab6979912295131d7463b4a6983122e3425585731a9e23de3ae87551a4e33cc55f8b1708322c72255c03d095623da529c5b92776297c6c78bf50fee1fc417c87d91c950d8665d836114a5299e5108aab16ea24cc5f14a5f94622e1c55f933317e9295e6a786da94a751d465d4a3781ca142a515c7290ce91b163aa875d0d8920fe2dc848509fa0a8441f48f783120dbc01e86db11ed12ae3aa84aa940f10bc77047bb8d261eea501c54d1bd527f630b8fc693eb148c4fa43df8e620f7a441c03d110527c63998bc68b5716ac529495b88ca256a3ddc0cb0f7516260d7858891ef1d5447b8d1493db15fc49d40ffa59e0c3c20c862910fa1fec07f49e9925616f459880cc8db71ca43ae93bb0db5279e38087310d2e3e52368c6290c46103436887b10e5a1b163628a3081ff499407f831c93a7162c7894569955e2de468a893b164a04f42b449b1926a448a4d4c4190c5123de557893b16f102a6054865c900f15fc96745ab80fe020c2d547d58eba120a3e2c6ff0df630742a247b7827a07123cdc519285117961d6857f199d)))) (q (q (ReplayFast.packedGroup 6 0x114634d839f05da2e5c68f8d9b101a2e546a981b527e110862ec83750cde0d540e085bb07b339841c9c69b040e1bfc5cb8ad724da454a1bac375032216cc1c9437583220ddc1b5c36b06ea35ea1ccc5b918764464212854283830e6472d81c087330e6409e83d90ce20f643878355038210844ec8b8305d61afc0c480a9041a07ec29689e888431c3c1cc81c107b217842108c9b031207bc2f0872918be1d543ae880488431c3c360839887b306445c681c0873315a40e0437596ea0d9c51043258c160e641dc41c18e2a1c3c1aa81c106ea19c4056c6c91d5e199c3db813d132604c421083d7064a11440028a5b015a0b5c361939907b23fe2228c9a1011a10ce69a8cf088431b2433387b7027a04c47578993064a0e8c16b86c3030a3fe49cc83d707b305c448743a38d32182c61884fb0866276c2618d0e86eb07041aa8eaf08a1083e1d08eed0cde083c31c41c1838219c40e086730e1e06441aa8d7b07460dd403883d911ed0e8e339819106d71d5c21041c18e1e0f3419883a3029641d41b58803254e16ac37f86670bc20704384849f8e621a4c63241c1a0ea178433386c10382336458a8d47170a2af46c98d8719e234946218711088a10442b3934b05f63d0c9a7884f0ba2175430286070fd2127c25f41c18eae33746a58d2919ea10140e0470985ae1c2416b8b891a96362c6948c471b22101490c851505f6181444c47099a7e1d5c58a8d47170a361c6c68d251886181412a851505f623f43cc46c189f623d22f0c6ff167e16e40c187391186178429086c114e61ba448c8a9a8b570e8c83a84518322285a1ecc5b90e110e8e38783550f8a19bc33384510d9204c49e2899311362844814840507460f6452d800513422a9c1eb808d0b55226e16b86c3205d0f6634c860b09f6226c4ed8d03091a14e43ab88491a8e357450e83d888a30d543e286670e1e19bc228820f1dda0e8431cc63905ae3bc479a44518f8a19bc93b870f0f8a28648ea86670cde114466e8b191a9628cc6c58ac119ea11142ba81051455114650c91d50cde199c3ab8cd9162a351c5178abd08a2361c67884450aea28ae046800509ea117c7f24a19885e28f471947c583220ddc5bb8d7b0eae1f1219cd225067126f6305800c88431f145bc43438cce0d0c21049778322266a4afc1130311256640a86508843182c21785bf0226343c106911910ce108471e44c78eaa2e2a219c4c70056313421983b8911727d403b8c731f651f1651283671afd1b062908e11175610949f187c4893b18ac24e46918eae2a520d2c5c303490e6699e8fd2872b2abc5bc810b1a290ce67db816482a7054c28342818c221b0406686910cc1064638a85d906aa00f419c85b303222764776895705aa0eac1d085bd24ee268448781f105f60e544cb80fd1872069c0428167050236cc1cc43958fee1fc41ca877b050232843eb41918e2a0d544ab819086cb05c43eb42f79a6a0cba0c8c5b306ca00f419c82f724ee222c0c8490f921e311a0c8d277134207c4939860103222d6c487c75718850bde2d98365007a0ce493b82f7111711443ab8a33020a2b0217bc03d06ca17642d992770672268417b92cf111619ac0f88aa7082a2ab2445c03d0672243a17bc03d24ee26840f8873112b21c8c3088ff305ee0c6c3fb87d90e621c8c3088ff30df216e4445862892b300f4487d277134207c44ac87571886361c2ff890e92b3311c41f8d8a92af0e7c7c945d98bb21c5249dd2eb1c3d249e3ab8f328bef17dc50c49258e860fa2491c6cb03d612bc01486171fa5245e3a183ee921f2e149d08b5a8dab1b54093842d1e7911663608458921700f40e24191963236445608b890322311a107c9e70742083c31cc9d917060bac31c80a8838b1b240e2490783e20eba46bca1313ee28244ff8a288f3f1bd45aa471f882a15e238ace610b671c7c94445778e2a3bfc70d93128817104c64e816886fb228421d854686cb0d94041807d003e005c010807f007a0ce430e837d081641d44958d4f1212249c4708871042a245c17d80fd026a16cc5ad831b0306256436b87f10b8a05c49a9440b86fa102c38f8e0e88170ce41b2897706ca0ce44af437d86ca0ce483a890e86cb04f41aa83390aee1c3c3ee83651a9e41d401e837d06ea248a1bec339007a0df493b8aa711ae07c43cf8dbf27350df66948d1b1a4a32c4354840a86cb04f483a92cf06ca16ec1be88c291bf2b2c939437d8272237c0c0837d11eb29cc8bc83c1271d237e4ec86bf85d64e3a1b2c723044e04e430e866b20ea353c01e81110d92060446f836506fa340c35f9277154e49cc46a8b4526d11afe30886bf09ce19821bec4e506f90d965399179049a0f041b248df8c3a044421b81ef11924c1c1948aa71b7e2a5a0c8c1f10321102e68d8b5f15de102c67e48d795d22bd44ff8b0a91ab14542b38aca91a307c41c6483f8bfe2d6a3cfccdd1b7e352a3c5c9ff1a6d1c3e2ec8c84881707c420545cb95d607c45a545798af21c3c22285cb1e851cae3b5920d09a915de30e83550aee16e43ee87098d921e2c46145778aee17661bb92c8823f3a9c08f417b82f63e5a0becdc70bb205f49ad85f4880b10146c545ab99c611146764577a0ea4b121b6c7550e110ce63cf85ab067215dc395861d002e008401e821512560dbc00f836d026a252446b436d807a) (ReplayFast.packedGroup 6 0x14b61ef8d4f044a0f04223938f223a267c0f543df844a0d3c1ef870d06e6264439883491e4604e41a58555007a41d41e084e5271e293c257824d08862f7c464934887bf08941e082f323f108961b98b931b3608941ef83e922f21d0c175852d088e47e40f5452d8102020c4cc868e87bf00f4398852d00ad08961b9813d07be08945c983ed05d647e21efc03d00420dcc6cd93b7002e085400f8eaf1dda064448588b9025a2524805836f10e1089639283731b36089437c86e50dee24941ef422586e6366c3928eaf06a6089c1128795119e1ab688e8674824b049455345cb9d76222a092c1250b96181c1bf93a48b970d542e58eaf0bb1172e33486070ec6181c360854d0b964f241aa81250322181c751936f0e5e1bac2dc8e15030613a491080e510fe33dc66a45cb8c0e1ab430381250d821b2c17c87190a2a1d5c1bf8cd313ee19bc6a78ccd0b963862365c1911ded1b060c883591ded1ab63ab8cb28c0f336c303893c8cc3095431cd2bd1001181e66d8adf0cde332466d8c5718a20dfc7838b4717720be438986070ffe383c38d85d90dd633446a78ae703e2386470f851510fa32bc3fd931f2435181e3308a7f18ae31441bf8b471e0e2ee417c863913e6181c49987f10ffa244c9e785d88cc34e8c1c586c88c73336c7838bb9076e3052303c19106b22ee22f0c2551e2a20022ecccbd0eae32e22eac759137d174615691748b8f06444d145b383222a4a2d5c6951161164646787bb1ce115a60858171132e4a94418445183e2114226fc1f114a912fe28a86dc84a31bfc1284451807a2ca219ec001067a0a9a04fcde3013d10d62ac855f03bd01360268e9d1e9e0a6c89f43d98c9639da1ebcc5d14190e4e2ae8e2a82a3054451c436d8a2a082a1a6ccc90eae33321a3c0191f3d0a1606189cc84a31a64890420f940a159c507417d88c2117c06294aa82e727dc5148445142503e627586ca80af01b43388373032203e410780570d9205f202bc20f00da03e402b86ff06f60a142dc8251206205ca142c6311c2905ce37f8373049a062434c8dd519be05ca107d36100d905f609885aa81f30dcc03686ff06f605f40c8866f01f2083a134c0e51cd5083e9e286c90262264c80f40f980da1bfc1bd817d01f216e4072836c82fb19bc1b98191050a199c28384bf1be6182c0be40f986e601b402b80f90cde16e41c98667041e28641eb826903f608343188a3d10cd09a61b98667041e475433785b90dfe0dec12682eb068e0d34a028268869b182c3498fd314ba1f221a3c19128c222f202bc239147a015a134c8290c921142110c693137903e6445850680af01b4338806d0cde0dcc0c88057278a407c07c8f9b0fa903e633793c5044e089411183730322264c3648df30c161a4c7e9850705da081c4e54057844601b407c85b900ae0884128d19b0311015e1b9806d01f216e41c98227041e0dcc03680f90b720e4c1118235123e0d1c1a685b90dfe08c48cd91d500ae18ac21a8bfa80af015c4334221841a0cb207cc66f06e60644142888b1bd212fc118818880db0dcc13484df0b66088407c806d2401088626f80f904d215a42c883730ce60f3477694610442171c1ec81910662403c80c8fef04a2404a2e3c3731b3648c4a00422186e6366c110456984d215a407c45b38d9204c22d5c7d513c2407a2b4c2252239137e13480f906e61b2451e85b9243638cc292842d24622faa25fc5e90b8e43da1bdc6eb0f3d09a663e80f883e70dcc6cd40f981f2092407c826906e607cc1e083ef0e8a3d1a140c4b30cc103e61b9837b03e6255c113826907821c8c918851106ee12fc17982810322050c51e80f90d92486c92b93c521f22574613820083a307441eb44bf86e6255c9188227049a085400c814286f70ddc33a426983e60dcc1f683e905d61d1422085fa844309340a180250032085210fd0a909be42ba0f9c377050a0dcc1e6819106620dec7f68fd9097e0f0483c80d30cea18d41139231215a07cc13982ed21a60ab410f41f386e60f340c8833104d2430c11091a30fd607cc6c144bf850a12fc33a437b86ee0a1433a819106e63b9c39184bf06f6430c5e18a3486f70dcc0c88227215a3db419886ab23ca1df483c837b147a407a25fc3730322089c85692310c6a0f3419890ed07da3764a3082ed28021f4482c8ad921850e0624182950d521d421b6c07322622f6a0c8c03d03221c520e0ce2712d906461b683810cce07041c086690322231c4b14381827a07042b493b7097e24ac1bb80830c1e0e0400f8017026a032406386cd00fa01fc484897f129a1ab47d188e08ad312fc6a781c112560ddc00b80210322258c10a815b09fe19d225fd36106ee25da1b6c03d06da070425f866f11810db61b68667097d0db601e81c100fe12fc0408b970cde15a42ec8e1312564edc1b6808100fe11422b4c1c10a5b030406380c91e1912fe0e0819112ca25820e0c03d0381114616b86c313420f5c487927318c24e62210c3ab00d1069637f81a486530ca446c846711890f663ea899286eb13d47f441b588a2081c338869b036a04f456b41b5972e088c11282710dfe1cc430581b5250631221b5cc8d0eb60dd20e0c36b0382353c3ee4375971635fa1b5c3750ce20dd4339819106d50dd62ec81c106aa0dd433784210b7a0f62210c1c106ea108433783551cc2)) (q (ReplayFast.packedGroup 6 0x27140de9057244103c62a680f1215242b42138f570852053c26784c31f8a10d4855442981e242a42358123029e01d4a0983fb215610d4a1d8fc5105e354c3d3906d031650dc9f090ae884f014c03a91cc87bb333c36190b081e3048c07880ed034300f452440f18246014c1fc843910da170c21481a10246014c436862b00a621b41fc84390d3239f473f80f10c9e11ec22f820921621c7485685e505ad0686091805310da0fe421c802b0342074c30e8cb5211612e4851885d099e3f120d0c3f91899048e03a83dd084e429c2ac90ab07ea048c44e93e1215e42a4298814f215a119c3a5906c8247109c853855921560fd41ee8531029e01d423281a1024604743238fc5007612ec20d87cb0f0e3a3c74b8f568343109c2ac90ab034238442d141a188ca429c1fa8531029e153415081a11f8a00ec25d841b103e1f2c8e5878728763a3c85485e989023d5a2d1c14f0bd2282c857455987ba14be03a84e50a19109e242850707bb01d41ee90a909ce14bc213850e8a5f27d44d9851f11dd0f764fa90ad0a62053c836852f214e26cc708846707e6147c3a583dd215e13e42f3452fa0da42b4298814f099e130c7e290ab07ee11247ab846b086a1d2c2a69245215d11260ae81c6886b11ac1f3c2531d1d0f7644f90a908ce17642a79379215d053e0a7906c83c304c409680f30a85053e0f0900f029e42b20f0c14b03c23d5c03a913101da052c0f08f57008a00f4096945d26da28f21edc03d026104ce01e8132868b42ac03d8344878f00f409a42778aba0f620dec15d147903be0c785930c924112072d4812089033e2a790ac80eb03840728fc51eae10d451c81bd216203947ab8075215a0256236846b214e11ec8544075837a42c4070906d00ea06cc0d881af215e429482283c7182101d63bf876f01ca3d5c83680e11f8a039c85180c300ea403c0c991c518821ac4224908a80eb42b43bf876f0efa472c0de90b101ca3d5c0708fc5005e41b407390a3019e01d41ed90a904ee12148538e8b215e03bc04780950d6209cc29740ef8316063c82280ef23ad09de07390a301c23f140728f57037a42c421a877f0ede01d413b87830f4e41b425c85070be20f741f342779d96462413982770a5f422c34390a087b706f490390b080eb42ac03a83db215101d6856877d239606f485880e51eae01640708fc500ea41b407390a309b250ec47283450a9e18d4852891d215d0f6e0de90b10c960f6a21ac0e51eae41b40f0c155215906f685681e1214e039c85182b101ca3d5c02c80e11f8a00bc03a906d019e11b4a0f877d037a42bc27181b3104106f606780e701ca03847e2906d03c2429c7ab802f08da507c0de877f0ede428c0618435208a063c358808f089342841398e70886b1dfc3b781e1214e03947ab80e11f8a00bc06780f5086a12ec61b90aa886b478404841bd8f0a1fbc3bf876f0f02428c1588f5700b2422c8e29189012a09ec80784bb0316063c16f90ab208a06f40778f2d23ae138c85741e181ce428c15880e51eae01640708fc5005e01d483680cf1cfa39fc35690a909c242b4235941f0efa1dfc3c291cb068a20843b787ef214a06cc0d790af208a0784845809504f646fa0f0c0f501ca03040f08165175251843928349086a38e20f0c0f5018207842a6855f0ab211241f88daa83c303d407280c1244237841a78e3907fa07840ef89a50b4614ba356c40908f22e440728f5720da42b40aa854d01ce428c158805901c23f1403a80cf215e17cc27181b3112a4ddc0c5818f0b261a9e0c29044845b12a434a87ec82db05b493241ab8356093c1164561930e27ac53a8105168515462b3855089a319bc2aa869b0dfe39841cf8d1f09a21d1a144c5670511155637887310dce1bbc3798667040e1b0c1ef8555098601a22aac94523d907f67dc86a68253170409481fc832b1ee40ca449f8dfe127a296c24f0ac2167a22ccd870eae362a1f0c0d711290f7e37f86330e6a1bea1d1c3b90cce1b0a1afc191163d0a0e2a78282864b26d41ab89e2851306441af8b6517aa0d5c636428388ce3a2c41787ad0b1d08962d2944883d701e44ee41b7832231dc6bd415b87120e8417982eb07d225bc495815a836b09247b7863b046a3d5a0b0c54d2441056e03f80c91ab614320abc66f001a4b22062ca7302c102b60758595036d00361b9803d0e6208941e081eb07be015c757800d05e629cc0ab86ad044a0f7c01e873103d6015c00682f314e6055c1b982ed0d920f841e086930ce202b412889bd0506056a006c03d0e6207ac1ef8057044a0f041b989d91216031430586930ce2199c0da800d074639c419240c586e6255c06241578e4a0a22062c03d0e6207ac1ef80570e4a08941e080c5019a055c144c611044e11620abc373044a0f040f583df007a1cc402b8eaf0d59031601e81eb06e6276439883df00ae08941e0880d018a1c94757803d271e44740728a5f0e7e1d0c398828902ae22347d0888282af006400e81811c26248c342815687bf24ac00b803d03d6007c096807d00fe0dcc0c888bd11c507ae11283c106e600f483a8d4f07be008400b808312564edc10a852d0aaa07ac34a836f1f55155606480c1010602048a189690cd61a54285452d8192020c040891712d207aa1efcd4f044a0f041b983df0a5a245c0f584eb019a01bc1ed81571f31) (q (ReplayFast.packedGroup 6 0x18a0bcc19320d9057621b88971879050e09a8465211609ec851802f201e00dc0a782490a0e3d5c25c80d11c9d04d6845827b214600bc8078037029e04d424282490a0e3d5c25c83e6826b422c13d90a3010a3d74858802f00ea121415f82730c0e33dc17a803d187229346e58a7d0d4a2a0a097c3fb239e4502048c02f201e0634075814f215a02444498f57024703c4853411980ea47e4272802f201e1ebc24b8119214648cc1618970823300bc80780eb035e1ebc0bc859300ea47e407990b1029e036c0e590ad0be244bc853802f201e03ac272814f112617cc3d090af2396179c8aa854d2152138481940f3829e0b1416890a300f24292078c3fb0092121c8e94091805e403c06b94370cbe42bc8539439225e42a42c9846b0f6501e606d84b680cf3a2c4158892807700ec02e90a300ea208415882ab009b42c485080810c6d00ee03a807900f6428485582c923f1001e017900f029e01d40ac83d302023f140e78273000e0d143de402f809a42a401d90a701e239f473f84e7012200bc2dc87b10a861bac37c88470eee3d5c232803500cd00be076803b214e42b4017812f1eae11b40794091809a42a4273803b214e42b401780f10be2053c3c187ad0232024422d854d0f6204bc7ab846d0b1e00ec01780f1009a42a422d87b10ab615740768e7d1cfe45440de92d106dd024602690a9007600bc07884031c2a024208cc04d08fe42a207dc03d025903ce01780f1029e01d473f8e8f1f8a4cdc07d864681df00d4a0f404d81e201342dc803b0a8603cc70887b10a62429c8568467005e17c40a78075030a41b4822814302ba3d5c01a80d700c61dfc3c1879d0f4e28546cf84b90505013601780f100ea39fc077804d1f8a4cdc07680fb85e22a32026c0ef01e213fc01d80850b7642b48538467005e053c097804d1eae42ac26a80d109b21a54616863507b903be856803b214e119c017814f00ea191c7e280fb215612ec0978f5704da3a3c3be881d1e6203bc83640fb80ea00bc3238fc5009b42b401d90a708ce00bc0a7812f1eae3a3c3be91cb1d1642bca1a80fa807700bc07885f1029e39447e2803b08923d5c74787830f4e41b46cf8137208900ee01d90a9215a11ac0264091807a05da01dc05300ea00ec7ab847d239900ee01d8fc501da0fe4029802f029e39f473f840922721c840d0853f012212e47d9883904e6220c7ae8645010207a4015409188f2139c03a850a80773944017c03b214e00bc7e2906d033641140d780f1031617c40a780911eae00d406b81cb0f821e04031846d215902460178fc5009601d40488481239902460178fc5009603c403a90a9012213fc8e640918076429c1f990ad08ce00bc7e2906d033641140d7819f0096062c078814f1cfa39fc0488297227e42bc08c874a812317c40a780752146036c0e587c1246a3a2c85784e90916142a01dc02f1f8a41b40cd9045035e062c0788075099e024401d804d88923d5a01dd0a90be2053c06b81cb0f821e9c3c0803b211620b423590ac807721bc2678e7d1cfe0a44145804d2146428410f8f6a805f04d4822819d20da048c7ab803b214e03c4856807f01a2062c2f8814f00ea00bc04890a908d63a3c3bf87830ede1e9c0e59437036242bc85284e91c9225bc85086b12145024623c8e74805f00bc0688e7d1cfe12e42668091227e1e3c85787a7286d04d683681231eae00bc06880f10b7a062c2f8814f00ea367c3e087bf0f021dbc747809108ca12e4182412380761124853403b885242b420680f10b7a39f473f803b01f63d5c099815d0f6205141bd854281f7411407885f1029e11b474787830f4e367c836403b81da10340c580f120da03ec854846707e600ec25d90ab02463d5c33f8c07215d048e099815d0f62518201dc03b029e0f9c3c98f57023314c409940fba0da01fc076803b031603c42f8814f1cfa39fc09184b901221e3c3d381cb036606c485790a50aba13cc1c98a3d1bc20d3c08c936515fa03ec3094123a0da01fc01d818b01e217c40a78075024602443c4878f103a1e9c0e580bb036606c485790a509e63c8472488fb21563b44a484123897642ac273818b00ea3c84857906d0cfe17a428540f1829e048c07884650642429c1e3813503160f6c25c84c51f8a00ec1f381331ead10a6069906c87cf3a3c0688a7687b714bc1e34135878e01d409a84c50c8d04d609a8f5702460f6c03880f0826b03c42328fc5029e3a3c3bf876f078e139403a81352116143425c8ecb23123d7491990a2826b03c40a783c709ca048c03a805108ca00f433881350a1a009425c821504e63b2a1e3d0ad024604cc7ab8321214e42ac1fa80f108ca053c23f90a909b20f1c7e28e8f09760f9c3be854d0a9e2074857849909d2477a1e3d0ab01e211fc85484d90642429c03a812302663d5c01a805900f6119403e83c70316066c836904501ae507c33f81af0efa42bc41084e9084f0aa406643c78096048c07683c680cf3d5c0a7806686431214078413381da01140ae81328507191c7e241bd86422322078c0f1214e42b40de82831eae11b44d74283824606f4856815d0b0906f603a9147215e3abc39490ad20da03c4853814f00ea17cc14190a90ed642ac1fa84db037a3d5c01a846d01ae018c2e4877d0b26207424c84b9113906f6091815d139103c609180f1215a) (ReplayFast.packedGroup 6 0x42ac857800909b242a40079439214d003e85780612156002426c90a909ba42c400790ad005e403c01b8f570062507c3c187a70efe1e743be8d590176135c03a853507ea106c25c84bb091e3f1403e85f5019a111c85080f32146062c71792f7211500de85780612156002426c90a909ba42c42408276801f119413b4009801242c4856800f012a3d5c06e8465011e42940d890af00c242ac03d8075006e429c5c885f52152428415c805d12421fbc1228249211635448514037801242c4856800f08ca42bc23382772151003e00490b1011e42940d890ad215e0184855807b005e403c03a800f1eae00c406b80b50bea0ae2007c08f214a037401b800f055e05e201bd0af00ba42a42ae90ad005e403ca1c8481113e429c7f485351285003e8578009216213dc04790a503620184855807b00ea49c449088210ede1fbc3de800f1f8a01f402180370316029413980cd058a0b6c851403783620184855807b10421ef40a7807902f1003e0d8802f201e053c0c98c4100f2072413990a3079a3cba004c08f214a06c485690af00c242ac03d802f201e053c35082bd0012429c0078fc5006e034c0c980b1016a50e4854805d07ee20d46cb81b50f7a01e485140b580b20392058c009214e42b4857846501623d5c23580b48163003c7e2802f201e064c0698009214e023c85282bd0d4206c48578061215601ec0a794392152017493888950ede17c412281431881003e00490a7215e01d473e8e7f01621194274886f1ca2133c00740b1811e429415e81b1215a0184855807b005e403c0588f5700b200c406b80e5a342507a058c009214e42bc03a8e7d1cfe13a44378e51099e121c007c3a7079244fc2844009811e429415e81b1215a0184855807b005e403c0a7840d0a6a03447ab800f00120174854810d1f8a039405884b91852269c24089428163018485583f5005e403c01f814f0836207c412881d0162126408785930316063435340e5881a0392086c4bb1169003e03090ab00f642b404790a503620af40688f57081a00bc807800f08ce42a40728fc501a612ec802927081cb119485290ad215e00bc2fc82490a96428c1f6855d11ba0f4c334895a801f0184855807b215a023c85281b1057a03447ab800f01bb036c0bc400f80c242ac03d81b1057a03447ab83f5005e403c29a803f029e48f49388d970f4a208c44787bd083612e425d8fc5008630a406e818b04e601e444990a3001e39ec9f790a081a3016423680d7234203ba047d0ad215e0184855802f201e01d42748e492142023c853803f0a6a0fd40688f5700b211b406b80ef0efa1dfc3c0881d0f3a106c25d8fc500fa23ec85881eb107606bc07240d1805e403c856808f214e14d485780612156053c03a80d12162485447d8fc500fe12ec45a80eb20890346017900f011e429c01f90af00ea13a472490a100c242ac15b80d112de01fc03e9045034622f47e288b709762102068c0612156428433c90a700ea428c2458245211638bc3f0816f1d26004a047d0af011e3d5c243807509d239248508061048a092484590a301a242c416892570a163fac48e40d183ae0184855802f201e01d433c879109223f12047d0af215a023c23594392151023e06b802f201e00c4857807509d2392485090ad283e1dfc3b780d11f8a064c04786b11eba08fc85140d18efe23b43be8d590f02035c017900f0062016403a84e91c9242841d580612156053c03e886f1ca223ec8e3896f04e6062c8588ed10552428c9f781eb04c238bc00781af021902d65c890a88123164c96f4061805e02447e28061008602d406890a7099211f409740d1823202447e28061008601d406840b581223f14030804300ea02d4068c4c5014d02d606890af215a42a4030802f201e02d482280eb029e062c033812280c30344857848d00c103460488fc5098a00bc80780d1214e13bc05a904501223f14856819d003a010c2578f570b2611b43d9906c833b034485380911f8a01d40538119831641b4017900f215a02d482280eb029e224c3d2811881a302447e280751cfa3aac0fa934d1aa60e9c9ed40b581223f1424684c501a242bc05a818b185201867ab806101ae41b205ac07501223f1426291f9016a168405340b5833a02447e280d1215e131427290ad010612349eb906d036602d4258819f1eae035c030419f8cee0aa402180dd005609cc13281d30d7a428412f93d301e502d62f9802f201e053c1f883fb0802429c854853508ce153c05a419d81223f1406890af098a1394856802f201e053c7d89141095e429c85483f120da14d4233874a81a313142d28225004e4632048d06d01a242bc0488c3720890246836802f201e064c85680eb035e04643d287c30122429c3df912f23ba277a08cc7c10231034624680d1005e403c01b90ad029e01d406981b3032617cc4a881cb097203c43e090a7246a3a2c8548481033903467ab80d100c10676276850a82f309248514061a15642b4017900f1eae00c40a7807509ca01840bc850908ca018c3be91cb090a01d485690a71d161a0c8544179805e403c018814f097213142618fc5214e11b40bc83e680c317c4856802f201e3d5c018814f00c21df43c191cb0f5a0674853846d0a6a3a2c2c690a90a9a0b3a0cec0750ca9066e017900f0062053c27284e7215642a4235854f04a6))))) (q (q (q (ReplayFast.packedGroup 6 0x144443f850b14b21d5c55586070aee2ada026c07b0d9201340858eaf0d21013639786ed01fa375c757804c80f71cbc37680fd1bae2dcc03d8eaf021604243ab8a9503ea283a03dc75700f6042c08481f90ce619bc0fa8607154a1c7c55541f98a6219cc0cf866f14363e9c2bc407b8e5e1bb407e8dd716e500560fc83770426005403d810b09e101ee0ff81f906ee01ea109c1ff0d92342c36481f5002a07e41bb81090ba907fe39786eb01fa0ddc90d81f90eb24e0a00ac3770e5e1bb407e8dd7002a07e639786ed01fa375c1bb8b2b0dd62fd40fc8a5102162f3490d8f2483f31cbc37680fd1bae0ddc59586eb164607d45d78bcc83eb0e847578377207e48720f5c3770291078622681d30d8a396c090cb5103064b640bd92e504dd00de2df89f503fe10bc34c81211c2200da0e9cf890ade1d543ae8d70839700f402b41c9900203d20e3cbe9088a2f4a0decac901262b3a0dac8ff170104a67fd81288367009400f8bb5068d068601491f504d501de21781ff00ee01440d041ab807a0e420d1c9d50eae27420d0c1e10a95067e0a189f6833b01dc0c4419b95161194209841503f22a140828b4c832f139c49b409d874e02720c9c19115c506360c88a8e8017038400540438e52010a077c46d01dd0616023822e82f72d44307417983aa08720b7c04b174d05a62328ae482bb00cc4f285d0829f081c268818882871d5c303413593da342a097c5c50aa1048e4ff8d0a8113147c36a4087892605c49c48643100206c43fb87f10ff2205442f877b0f72447c2ce8da3032e1b5c28d851d04b2096c04480870cfa138c8cf411985f607c493287f70fe220543bd88bf0e9a4ffa087ca210b023442086c10b1a1503d607a8c328203042416340f58eae30ba079c2f910b224ba058c0b1159d03961cf93da81bb00f497440d39baa0622067ca2d0d4628a203cd28b257205a2021c079008502ee05d8f4b01b63d9205dc0d901ae41c205bc5610ea211144c540b58c1a18ca059c6ff106d02c62288be4815b1c4428a897a812b00f493b408f84aa0c0438b86050d46194431f839680ff00f4593407b8eae2f2203cc1910126270203ac5531221019e46b8a2480c301845f940639326321a030c1911e1d01363ab8b62808700f42e3403f864a270a01dc6ff189d00de96e80a525c205ea018c191158900be2e183a7014606ac53140158eae2c9a007c3a508b9001e003906c801313dc9f54007801e01848558007214e002426d81b300f600bc80790ad0a6a03447ab8015208a00c42c9803701ea06144d3803b08ce42a410990ad000e429c03090ab005e403c29a8009002a411401b807b09b606cc00780d11eae03d40188593030a269c01d84672152139c0c585f3029e01d436482490a16428c60480db112a252c49682d911cd00ee00490ad0be617146558f5f0bf500de03090ab00f6001c853800909b606cc00780d11eae00bc807853507ea053c23284810e9642a2018c061215601ec00390a70012136c0d9800f215a03447ab802f201e14d42f9814f006e215c01d84650062163201dd0ad006e215c017900f00c242ac0048007214e005482284db0a6a17cc1fa814f00ea00ec2eb858d10d6119c95390a90932139c749403b8b8a018473e8e7f0a9a153c71590a909ce227c23084031c6a318c995403780c242ac03d8007214e002426d81b3001e03447ab83f500ea472c40e88691d1612642eb90a9097200c473a401581d606342ca87c3233a2a72007c00900ea0aa4007854d002a3d5c01880372152139c44f8023019900de0678008806312040184015801e002400a847f0063033c8544015800e017c018400f8166001c0078f57002a00c67ab90a7001200bc807814f215a05942f9853508da27bc71989ea802b00bc8078007214e00fc004814f08ca018c3c187ad215a17cc722400f80c242ac00390a707ea0024017900f029e003c23284812152206c856400f801e428c1548007214e00242e28061005e403c00a80eb208a01fc25991ab182242a49f285d908ce42b200ac00f214608f484580b70166001c853800903660184855802f201e053c03a803121420ae415b81d7214a42c400a863714821e9c03f807d0be23bd40e54031801e428c1548007214e0024017900f029e020425990a90062019c8564031805e403c0c58193255a3f12007c075055e0aac158804d2149001e00780071eae00c4822807f215a035c02c80612156002426d81b300f6053c03a85f30336109c1f040319eae00bc807806121561d3c0044007801e0184855800909b600bc80790ad0be600dc00380ad2089001e0e380490062119400485c500c201fc07a800721520fe420491391b7644d2003c009215a17cc00780612156136c0d9807b029e01d402e82450492422c85180db000e225485282b10c6e42c201bc54d0a9e10248544031a15a003c00481b3005e403c0a785f300623d5c01b80dd039500de3df876f006e133c017900f001206cc00785f300623d5c43782730f7a071c03090ab09b6053c12490a3149e036c08084e7214a00ec8544037805e403c00481b3001e17cc0188f571f8a46a425c8037034601fc122802f201e3104007908b026a471422390a2806f121c024802f11a629e40ae82450cde062454040318062507c64885cc801f00bc807818b032639447e2400980c2) (ReplayFast.packedGroup 6 0x67c66385710175033e08d8249011e01ec17c8067002a1cbc37387630246245c96b8b030cde033a091c2491d7d046e3b1807b00d6023c757872f002a019c17c8f290dce19a41bb811b0cde359c0b2893b03e215040f78b03073e0bb45328897045104360d9946a819f359c0f8893a81772e8c80f902906b205ca047c06b1d5e0ddc3378107068e052203dc66f1d5e0ddc5eb806b081a019c5f385ff0c4221ec40b8673177a01ec8898be080f7019c1bb8be70bfe01ac206862110e61f3c39787051d5e2f5c3398bbd088a190410b8a2317e221ec40b807b00ce3abc1bb8bd7088a017c05b84730aea271a03dc06706ee2f9c2ff801500f62d6c5cf407b83de07c412682ed15a101ae033872f0dd63abc1bb806b0eae2f5c3378be700f619cc5de407b80f62f8470a89ff179901ee2058bc513fe26cc5e6406b8ec619cc187807b06b2033c3ab80bb024a019c00a872f0dd619a4757810d02361b24035813102fa4f440b9902880d7091411c82490d920494033872f0dd21bb43348eaf06ee013405b8d4f00d62a6c714818f122e3afc91284e9046621fc52791b10b2612e425284d503da32a401580e9024611146a28af7011e3092091d10920ca421c2c48fe6819f19a4397806700f60d6405d812505f21bac75786a90d46043408d86c902460d6417c80cf0cde518c5048a2527a2265450982451f1a0e340f8899c824719a4757866f12ae02dc1d68d451af22aec589856711a1046e69b81230cde359a086c249021902ee0928067002a19a4757837703d606bc35486a3023604940d780bb03ea18ec0a480ed204a0a6481440bb879a445c118823503f207fc7a88f651ec202ec2f541ff82e625549a441f9846a08c40fc8c2b08d611a406c90cd0bd642720fcc231046a30ac06c81f908da432c2f5909a83f3433c2f5909e83eb3d347ac846d08d642d20f5c66901f20b4416283ec835f046c0d79111221a11a47c041af835e44242358f78835f119c2368f7c8237046c22f407b80f603c67578377244101ee39786eb0cd2019c337830f002a3abc1248239048a001c10c810d035e01ec35486a301e2351466b8d7913fe0eb203dc10d00f640840378b83026106be3348377031f0fb47338890821b3afc2a140f18cde0be400a831700ce1aa475787f70ff61f8c078834d0bb212fc65940f180ce08e4003863b0d52017c757847527a202dc6b3878b1a1502de0cd804d09d2293a03dc3cd2042435484b80452836255c75f907b068248942a192591fb6416c0c7884480cf019c334807b01e1019e0838669021a346408680670cd23abc1bb80b71a7a2fa49bd8d4f144d02de0868067002a19a47578d3d161214540d78ceb0cde35d40f880b6835f19a41bb8be900ce1cbc382819b1b0219bc9ba8d74821b19bc03380150e5e1c143348eaf06ee1d5c6a08bed1a3a35dc28a82f926f628a408686011b0a066c67780b703e2353c586419b9d5e1b2439786e90cd216ec2d584fb10fd0436105908f19de105427f8cd2820f1cbc375921b1d5e0ddc4aa40f19ad61d5c6b44067807a019a05bc41926c60e1203dc75900f5019e3348066809b3abc1bb85fb1d7e092490e4015802a1cbc37680fd1bae19a40268067820e2dfa026c04d002a19a40cd806703ea06ba033c04d00ce342c085819b002a19a40fa80b680cf03c40cd80fd00cd03c60cd804d002a03f439786eb0cd23abc1bb81f5035e07ac08684ff0b7605942e98f451c5648946d3887f288a03c405b810b065232b20f5c669002a01340cd81f50eb206be55a810b1a3904360868aa28337013400a872f0dda03f46eb86690ea21b242fb81091a0d041e3ab8b7a816f1d5c559404d81fa1cbc37580150cd2486c0268d6b00f71d8c6c4404d81fa1cbc37580150cd2486c3ab87591ad100567578015009a1cbc07e86eb00f6486c4938d3280f73d6c67f4015809a03f400a872f0dda375c375929124362dca00ac04d01fa1cbc375801500f62284685407b802a013468580fd1d5e1cbc37586730cde151ca3581ea802b19bc339872f0dda03f46eb86eb0d92486c00a806709061584545819b136e0a5200ac01501fa1cbc375921b0d9219bc339804d0dda375c38286690ba601ec1c085611516241c4c0407b8b761cbc2e986eb24361b243348eaf06ee05947a28e2b00de0924912887f07da22f475b94450952392431b8a3b075a2b5200ac0fd0e5e1bac90d86c90cde19cc02680150dda375c38286691d5e0ddc09283590626111405b85d30b7601ec0b28f451c5609149128da710fe41047e090690b2606bc6e740b7862600541ac8673024a03f439786eb24361b24337804d0dda375c382866900ce01ee4c48381075e2802033c67302ca01bc1248ebf06090136026807b021604240338eaf153207d450940678a6201ec084810b009a1cbc37680fd1bae19a475786730cde02dc0fa8066816f14c454189ff072901ee026872f0dda03f46eb8eaf16ce19cc3378b4b13fe2de2026c0b7009a01ec364872f0dda03f46eb8eaf06ee19cc33781f9020e43d40b28d4f1c56489445e88d90ace04920fcca47147e290c20a89b6816f013428a807b0d9214c400a872f0dda03f46eb87050cd23abc17c810b021219cc33781f9131a0e0405b85ff113107e633786730d923abc1bb81651a9e01bc12483ed1d7e05247a285fb004a)) (q (ReplayFast.packedGroup 6 0x1c9428f8701115e02242be863d007a0dd2044c7250486013e0c881850d75012e004820500960004665851f02461c040258e350e4a002409e816f000210ec027854901da36ac6ab80fa809f04f42e0804f01da03ea027c51f02461c040258e3502de10ec6ee404b8322002412282430d75002609e81070096259c0b78123021a1c94000851f0e02013c0048f090112376c0938b230e82047a044c10d0012012c091804f02de3c242ee83030f4602240f3936d09120bb41c34009809e0c0c02589670246043439281910002147c38087350dde1ccc39b82a517f2150c5d58def037e01a404b83c1019a114c2b1833f069600240b180ae809f19ac025c04b02de0644000851f009e1cd439b8549031e0a9c12482470d75063e198818f1a5e47b4034418f8e6a09cc1e682ed053e0a9c9368fed0d6a1acc35c85d1055a490c8f7404f831e012c0b781230e4a000428f87011c6a066c3a0869d0a9210ec027810705da07cc1e089ac83370004025939d03360a7c17689292589066e00082a5031e048c784851f0e020c24086813f06d2066c14382e88337063c000804b12520a9c05082850c29012e0c7816f00961a7428f81230e6a1c0471a8ba1273a4b220c7c16f273a19d2025c001054a05bc091810d0e4a064428f8701027e012c02980e3031e0ff421d802b1d4e298c0be418f8e66063c1fd8b70831f1aec8fd806880974db4000810d02fa006c02582e882fb04fc07d416f8ce205bc000844f02fa394c2df850682fb000434d8207054a048c0b78f090c1a04fc69d416f8e6e3ebc37782110aaa1ccc091810d0a3e150c6f780690322147c380813d02de1aec466807282df1bbc19f411f8c3615f400d811e825b0c5492d4123915e05bc730410d827a05f4086830b0d2e00f40918731161e04b20bec1230d2e014c028804b1ca605f44b38f9709460cf20bec123021a014434b86f7009605f400082a7003a005c34284470d11040e34581030d1d05f634b8c6882e71a5c3988b0e82df0cec3cb40e39fda038c0394127883e3772091c10d06761e5c1a4892900020fa4962411b862a2dca087c0d9055a456c2e8410d821a1cc478486170c321a5c39280010e02377409f810f054a00ac2168f070885043e3988e39047e2192086c1070e4a00f43988f090c32185c09f82ed0002147c38088651c7a0c8c093869710ca1cc427a8dab177604b2083d39d1cc103de0988541007a0f9409840f1a1a243ac1e99076819f01ec96440bb8a96012419640b7a72e280c6a540ad8a424b62053c9b126cd01ee1c58014809b050407b8529004e00640268ddc80f30294053800106e101365fc862b06f9005601e804d16e6019c02680790cda01ec5bc85ff1d5e2d9c00a810709fe2d841b68b5280f71d5c035407980d61d5c337804d16962dcc0268b791d5e2d9c033810713fe4a42035c03d0ce601343378b7500f22e045c3806b00ce181c2bb8b73020e2d7203cc04d00f200f43378b7480f300f403c804d16e501e603385ff00d6013400a810703362d741b68b4e80d70134757803d16c50136757806b011e02ec339866f009a181c69c8cfb082a01e43648d4f152a2b1c57940799d5e01ac699804d8176023c03580670e5e1c1433486730cde181c02680ad0ace342c0788d4f016e2bb41d68906809b19cc05d808f0cd23abc03c807b1c520134685407b80d602ec33780791a22019c3398607088a01ec3348377220e209c68580f1033609240c783ad222101e6033806b0ce6181c222866f00f20be405d808f002a26e4086839d019e40a493586c901e2353c2dd816f0492091403783ed160a3d147248fc2819f01ac3378d7d0ce6023c3348eaf1c520134067410d811e01ec03586691d5e441c714804d0ece442a03cc0bb00f601ac033872f0dd219a4757837717ea2f4c5e486730cde181c5f181c70ace105403c8577220e2f045f78dfd1cee095a05dc07b00d61cbc37580bb0ce6181a05dce1513661194283408f80f61cbc3758673011e38544d98506811f01ac33986070cde01ec18780151d5e0ddc05d89c9011e4f443648131021a406c1ac820e821b181c0878fa7082a15d47ad40bb80d619cc303866f00f60c3c00a837701761b24098901f204e048c7d3835917c502ee03586730c0e19bc03d830f002a3abc1bb811b021a1d9c05d8123a03e409c7d3841506b22f2208dc67326b6451a086c01506ee40b405dcfd10261023e5e989c30ad62f2203dc08f00f601ac1878067002a19a475786730cde4ecc1a68d391afa11140918a21021a02b481480bb019f1d646b140bb8d92041c52440ad9d5e34e42b685671ac6041c688408f80f601ac1bb866f17c501ee206806b00ce005439787050cd23abc1bb83cd0bfe01ec5fa8957159a21dc0f8912316b6220443e87fb06360bf4891887d0fca07c45e985ff0ce6181c0e389071dca190435b821b0f9a468c44787eb04c609fc13e80d505cd01ee17c80670bfe103400a807b25d6189203dc06b05f2019c2ff840d002a3abc0f8895715e62c5c0568aed020e1d6457f406b8eae19cc03d806b00ce00543348eaf06ee4ecc04780cf023602ec69b8a1f088a048e1ac857521e502ee1bb8eaf0cd2005403d806b2766023c067811b00ce1cbc37581231426161c05d4123888a15b48798507098649141ac84cb0b4e282c887411b8bb2) (q (ReplayFast.packedGroup 6 0x1bf423f812c802f08d400b801d013e1bfc37e8247049236c46d2819101ba008417681bd066607fc6da4021802e04cc08a86ff0dfa1c04381810706be10546dc83470322027c0a440178042139c00b823f11f20292010c0170266111c977401d847e09cc099809f00420924024889f0ed610246d3801d0c6a02946ca8da11b7237046f884b9046a0f646d28dcd034240046d4891b0f99029604f80490812044404f8133113e007401384e701ce1cf437e87010e761c0c1238235247232d439580a5027e052c00a93c51dcd04fe0c585f101ce005c09f82e101ce1b7c37286fd160e396c1a992531c7d04fe073809f0dbe1b9417283cd160e0d4c0a44111806a00cc7314049802e04cc39e873f048e4bbc0888f2e8043008402482bf002e12ca088cdf71481012607382bf002e04cc92092ee80431cf4099809f010a1c040108017022a1cfc37e8703031a0d5402489c51bee0a241af404982221bf437f8703009235fc3ab81b680930d5406e811100921cf4099809f0e761bfc38084370e5604fc0ad81330dfe1c041a384370e7a1b8c7c284a124ea4bba0adc0dd0322005c099873d0dfa1b8c0738cf70b4e056c4b792531df504fe0998701022a027c37e8d030dfa237c864404982661bfc380843713fa3e0c21e804902c904460c886ff042900860428133013e1cf439d81c102221cac09f8020822304cc37f86fd0e0204440c68191042b12b45c6418d831a09e41238e9e831b091c72e413f838204cc08a84671d6209e473640219cca09e4754401782661bfc38087030042020400b802300fa10f409f8215031a085c0e08de4842f04cc38086ff0e761cf425381150dfa04443aa894f0822251a0e0ce6304f23a920c6c13f0e0204cc37f873b01021b84041868f022a027c47888f311d62354474413f8e761cfc0c641338e7e1cec099813f031b08fc152413f848e04cc040873b0dc2020c34786fd027e064474f81c10eba25aa09fc233026704cc88e904c82670bac123866b046a04cc72d8218826744745e540318e061bf401887570319027e94d86fd0266027c1aa82168267027c0c8823281bb1c0c00a86ff0dfa010ca3c409fa5361b7c372821b01ba27ec94d83e3013e04cc6d8409f84364a6c1f1813f027a38ec39e86fd0e021c0c773814502aa04c49ae9479013e0a4a06ec21b044e037210dc23525360bac06e821f0192086a10fd29b046629ca10ed04b1bf1086e37086df088e0a0210cc6e10dbe1b9437e873b0586500c162835324a60b5c78040dda5361bf437f82470cea1cf439f87010e060bac06e82190086051409887df274e447210cc6fd0dfe0bac11a8247047e19d436f86e3027a08cc06284530882158a06ec2ed05d6091c11f80dd027a08cc37e8247042d037637f86fd0cea1c0ca3c80151cba21c488e92f90e061bf437f8871223a03740f8930281bb1bf488e80dc842f4b2439e873f1bed04ce38081330289050e6d28dbd0c76373208ac6070286045403d8aa68427035413d82de83d708340f542118afe342a107c5bb09fe129a102cd7b157a4e841c642039af6496c62193a1107d054e7e4815313063f3a0ffc3e3243907e61218fcc824b1fcc3ae8729024907d6349823f0c6502661d0916b01323c648f941f382b60d02092c12524f501c61c48c4d00e233e2078c20301e20f3c1e8907083db109405a41eb864e06220e6c7f3100203f42e188090742094461c84c90842073201dc5bb0aaa00ea0e2c755184105f672d8729259205f409e875d032207120bec75d032205f40e2d3bd03da1cb20bec3730eaa1d7451881c50b061b2469389291ca605f20e2c1910eaa1d74518872d007a49ec0f581c51a4d07b600681e083d7042477c4087838e479a035c06b010d034603580d083cf01ac96a41df80d63a6a0e4c06b1d0d071e035876c838701ac3b441bf80d61dc20d9c06b234905160a28ee6835f13dc2f6419f830613a4203419b8ef6217c0b8852d1b45063e4268c9e830b1d5c0b1412b825644620b7c20712bd058e6af81630eba35820b1c07b0765054e7e4877904f242420a2d04b1c0104b63258674824f00f4004806c801f1dcc351800e824b0d840964123957a2ae43528ac0813b028c61c402f81fa00ba047c75d24b64ef4789831c80d701ac3aa875d12f101ae047806b127e25e2047c75b00d624e449f806b80f625d43ab897c805714942908523009e02740154067802e0a3a030c3c1019900560a5835500c20d6404a8b731d5e0d740c886730cde0494033801516722cd40a289ff1665005603083590029019e0308359012a19a41aa835d00ce2cea030c061024601ac1b18191176e052c1aa808e80d70d541b181910eae01ac5d9406182460d9c0c880608247048c00ac355002a0252091c19116361d9403f411f83922dca063c0810106031c0648c4a821b2a1c62d81c319c9041e263836a81f71c8433a40ed8146054a067d27d054d025e24283bf0f62033a027c0290d2e186402740898102040a027c2670205012e2dc92c880130434004813d0096259c027841f01121ccc25a80690cd63f2a044c04b021a048c0b78009027a013c392851f0e0219ac31e404f9bba4db4028817c809722bc0048243011200240b7851f0b824c9c3808725024604f402781df021a012c31e8f090bba3d4a044c04b027a00240b78123021a) (ReplayFast.packedGroup 6 0xfcc91181c30a9a03a41a5814880ab119406c82ab04ea01943c287ef05be0f34901405388fe004a01ac23706964872010d04d003a002c009800f090a01044568465002e1b8439f873b09fe14147fa8e49053e1a2c01091c70552014c2ef803506de02a472d405385521cec370868b03c200d639d86e10d16005c39f829f0c6a1bf416b8ed51ce63ae413a919105c5003e009800b08fe014c01a863511221bf4009847f00a600d431a84851b723714005873d0dc21b7c380873b0dc637340a182cd046e36c40c88049222e13fc28092ab0d16471c2b1800e80a736f46e286e10dbe1b9437e873b0dc6139427584e909f213f46e086891b92158c4f881d30a9e34b201ac01308fe121400e800b08ca005c39f86fd0e0619ac4488dcd00aa08dc6d883ef0b65004e005801d002e1cf437f86fd022a19d431a80351b5a37146d080531b72119c6de84e70c96194c6e68da52072029442d87cd1b2a4a9c03e80e1227a142c6e084b9002636a416491c70bf5014e6d08dc5002e36b439e86ff0e7e1c0439d8437099e12e425382a71b2a027c8c484fb0a061e348d180cd20720b346d240358dfe1bf400e86750c6a045402e80ef1cda11b4731803500a60872077c6ff0dfa007400b86750c6a0174329864b0016041c0778035148a014c82581111bfd03be08a800b0dfe1bf400e86750c6a01743258653020e11b4370873b02663a140869039227a4794344877d01dd041e27380171d9e3cac748817910b61f346f692a701c244f4522850b1e3e3c2c25c80131c923ac202ec115002e1bfc3808703020e04b402e4039802e3b2481c8e888017002c3358038827f119400b941f1c6d03562328635002e37147678f17090a00cc06c8f0b00ca0fcc3be91cb23ca112c2708f2b0c9a3a44068c1d51fe100e6068800b0c6a007400b86ff0e021c0c08a81070072371402ececf1e2e11a47858437099e12e46f6827b10720054773885b046e3a4201cc115003a005c37f8701025a36b46da8dbd055e01742338db9086e130c26784b91b82365426c803901aa09ec16e81b11b3904b608a80170dfe1cfc37e87010e7611b42358f051d9210dc26784b9054e379c13d8839029605a2083cda11cca11ac73640d1803a1bfc380847f022a03446d08e6d08da398c1fc8f830439034600586ff08fe0454329864b09ce18d438080d1020e142c21b80e1025a04ce00b8dad08da3b12083c115001618d400b86ff0e02041c6d68ed51cf211b48008ec523ca133c1fc8f830efa377c0a88dfe820f12e400581150c6a1cf437f87010e76041c3958457209604447c1812d821a11b46d2885b1b2904466fd885b00090436742885b1bc9041e00b801d1f7a045489e8a450082041c742846d1b49041e39d86e10d1218d437287010e06016c0ea90350f9a4794953879d0efa03bc6dc8dcd1b820fd426e81c7093603a4083857f083a412c2568d990d5e4d72083c6fd0e020e0c29a85811b32057c10040ef8dfa1c04236949f1e22162c2c080e787063482068c017001611fc32586530c6a37147678efb1e563a4406c900110b61f348d18ded254e038489e8a45032e3c7c78584b907ea137424c81c90b263c9c2ae92d8814b005c39f850f0a0e0bbc070809f1d9e3a4442d8dec813f04543808211160101566dc8dbd1b4221446d240218e7e005c146873d0dc6437437f86fd0e021cec1078edb06de0caa005c055002e1bfc39f86fd0cea0fac79d801d00821bfc37e867508ca11fc04f80e7002e1cfc1f580a5001603446dc8d9d1b6a36f46d08021158601741f98db1046e36940ea80ef0fd6468c0df921301d20cc460140ef855e0b6c10982731e7e3652068c6fd0dfe19d423280d900ca1e0c3c287a70fde034472f8e2d03620f4c41e815504b9034637f86fd0cea119400b873f07d6034472180211c7608dc0778e3081a31bfc37e867508ca036403287850fde1e0c3d380d11de6008476c82371d0203be0ae833102be134a068c15501b21bfc37e8701055e06c41e98c01039e4a54109818b0be215ec0688455021a14cc30f820a81cf39b46e28efb1e2e393406c82af036201940f3878509c213643f78f2b1e3e35443638eb0814b412c7368dc51df6393415783d302b2489c0a68b7d014a37b2068cef31bca300416d80a5831609cc8ea400b808237e47038e091c0a37d46cc8e0d055e06c41e9815501a22df42cb84d904e609ec0c58e0b0016001204fc0170e7e0fac00e8ec51b5a3b3c71b8ec11cb203bc3be91e5013e008475e82371cf2484c19884d32096057c6ff409f8dfa3cea020c1111b7201046d0403185a244740d7401d8486007404f803080ab1bfc37e84850ce900d637f870110f1007600e8edd1b621c042428055022a3b7c2358ee6803b1bfc37e87010e06027c00e80a5004100766d8801d0462001c01a847f022a11b47734035802e3af406c8eef0dfe1b8436f86fd13563b7c23282ba803b007404f80e6803b005c118801d0dbe1b9438087031d7a36c40038edf006a11a41f98115285e19ac3be877f1dce472c7458eeb123a0d4c76c81070d8e3a7c8d980e90282052c0a288c90316300471d41079b62005c75e80d91dc6058432c40e78dfe1bf4380870300920296083835f082a3cec08a409f802e2642024c0170e7e0fbc010c6ff0dfa1c04381810706be10640c9401d8dfe)))) (q (q (ReplayFast.packedGroup 6 0x126c9538812803f15cc256817d114a1fcc00c8809012600bc00b801f00124654256857302fa229440481710fae0eac3aa8573095a05f445287f3100204140498009142612b4049800928a2341200fc4ad02fa22943f98573003220044048093005e212c04c8115002e1f4c82981050eaa282409e8cfe803315cc256817d114a009c07e903b03de0444049801f0012006434e8761008a2ffc1b9810c808b011401380fd095a007c2b9817d114a21d477e840d0c0240ec02389b2808b04442b24027895a05f4452811110ea009c022801f022247a42b28601095a024c00480470eba308a023c6f10a2615cc18784ad02fa22943f988a301261c2c3ba83110ebe047c0548306808b12b40be88a5022221d447f8564803302642b984ad02fa22943f980930d3a006407e8045207620040f7801f008e0e9c08e80e2808f15cc00c830f1d2d009e2068efd0ac9007e256817d114a212c04c8115002e1f4c0e2401982220264049869d0c3a011c0128019004e007c21e805b1fda29ec03992dd018609c47aa405b895a04e4023401f808e007c01285bf0175011e02f8047081a12b40be88a510ea3bf44258099022a005c3e9811101264bfc0be88a90fc600240f08476808f12b40be88a51096026408a80170fa604442b987f310ea024c34e805b03de011c0fb88ff24ca04b460f405b812601940518187095a0cc40be88a50fe615cc04c811502223fb41bc8249002e01e40f1800703b604f40f0805b062e0bfc043405b86f2001c08a833121e24164075805a810f43c402dc05b081e105c04382ad21a501e625680991fda0de4049809b014602840be88a5022a04442b987f310ea0cc4139807903c208e4003805b03b604cc8609013217641242078417055a03ac043413380b6076415986ab1dfa1f346e18417111e071c8d7817520b101962b9830f0132045409985c30b7616fc032413381260264088869d257e12b40be88a51096045400b87d30e524b746e892ca825b16fc955886682231ca47308731012602a43ef410d85da0e7c2db40d38742170c0694093a316396c049819102fa22944218572820f1c2c3cd40cf906606d2065c03d16f101a620881148083010412589568083010439a83a105da0a7c9368273079a1ae435a805b055a07f41f59243242e05ac0d940418d3e314c3998731020e01a4086846305da0e8403487330e6a1cc407780cf05460b4c96180cb192a01048f1410d8e661cc404c9354820f1cdc1d0817e81df314c34f83a10b7a0bb40bf80bc81db159c08a40e986aa1b2473040e5882a003a010c5670041030637987310322195c75040a98d3a16ec054401b80360302070c001013d03760f8831c81af035c635402fa4ca20040f7802e81af1d5c637400b80164f6a06ac00b0b5d034e00583d481a3002c63240cd8016337a064c00b1d85030600589308173002c55840a98016454a052c00b03c9027e0058746813319cc04c409d80f6321204cc4ff2591020e00580e48087010c00a9478806700f400a4029988e2e246bf8b1915223642011c7df00fa08540fd821500fa00cc0238083004630ec50380c10192142a011c02900460e62041c03304d201f201bc20700f900ce39492c9001601f410a81fb041a00dc0418059007a1ca42dc86310c5a090c33387b10d761c9c1198032811f172c10a4037842a023c34c8ebb0686023c0418215086200da047c7df1cb6085403e808f084a51f41198cb6811f026403e81ef00b200f410a87290fbe16e471987b101fa150c70886f50a4618bc04e81e1011d02769db810303ba0e6204cc07d041a0852041c115007a016403e8e5b03de1ca43aa875d24ee4b249dd8bf516a24c144e9867a80fb08540c4807d0106034c75d849c8107396c10a807d00b200f408a83a10312170c34c87290eaa1d7493b92c9259e069424a912722524eec2bf8c450de60f7c39681cd114901f610a819d00b200f408a8729100e2572032c729263604d4554405d8b6a005a02cc03d0eaa0d6a02ac00b264e220a029c00b013a3b0c90f8af080931a945c040418b8602640764039882a045201ac1f1131d00ce05c8866802f4e4c63c8185002d00c61c4819e804313fc08a401d883234341c2401780f635743aa81628017005c125800a802f005c4c8929a802728c40848d26801f19ac08a400b8016004c27e904c8017003c00984650016007439e86df0e761b8c0108e6d090a11fc78580d500623a4416682371dce037402485012556471c2b18034806300cc00b8ecf285e1df478b83f30dbe1b8c0ae885103be0cc479580e9123a0eea010c00f0026002c00e802100a61214020805508ca01743be91cb23ca0164232801700623b2473c8ec507e60342018c465207200e474283f311ca488c745844b1d1a153474a84e1010600c474c4055803a004c005800f0042014c242804108ca005c02a8081046e264402e877d2396019406b815500fa3b7c76e8c2d24463a2c270854d1dd600c4777407d8dfa1c0c33585b280cb390c7238e3b244606440b0405d802e507ca178e3680ab01543be8465285e04fa02ac2cd090a11948e5805900aa3a9475492231d160fcc472854d1d6a112c75684e1010644740d78eb880b311947328e6307e623949118e8b089639a42a68e6f09c2020c0188e7280ab472c02c8465002e075c02a8ec91d8a) (q (ReplayFast.packedGroup 6 0x25201ac07b016a00f4005927705da00f403d80bb002a030401a81270fee03748c941278fb2387c3ab809a806b00d403240c180f600f493b80c1024e042c0e8412f808a042c0114127824e4b3a096c5c5025722ec9394129820617ea060ce1701fa16f41d081a702ce04a40f980ef125606441b989d914e613bc2f181cb0dce08ac1a891ff018104a60f980fd0b7a0e849d781a6824f03f4056c183125202b490d412588563cda02ec0dd126a137a012c10500ba0b2c0838025030104562388114824711bc08a411f8b02045208ec5750229046e22281148223164c2f7410d8b26463200bc5a9002d041e2d68016820b12a400b41038bbe005a07fc5b1002d03d6293801681d71ccc00b403f832200fa073c0ef0cb9038e30581f480eb15ac03a403f802a00fa070c48d0979037ea18927281b30bec17c804681ab4bcca07862710a61b6497e400b8016285a014c00b0051033e00582028197002c3ed40c78016081205fc00b024502ee0059478816f002c05b40b1801602c2031c00b00c502d600584588147002c21940a18016101204fc00b121d026e00593a08127002c940408f80160cba044c00b05ad021e00593908103002c4b9407d8016351a03cc00b19e101ce0058abc80db002c58a406580162c6202dc00b1b2501660058cf480af002c6a5405180162fda027c00b183501260058c42808f002c5ce404580162e22013c00b17e5008e0058ac0801f002c01e802305da011416b80e7004e285c0f88047008651e418c800e808f002c01e802305da01140138a1703e24b2407383890d92048c0059273264a395c20a811509fe0bda022c00b162a2c443528b188083002c9bd87da806f002c1e140278016199c16b402380162e24024925a803f1a6421180b48033148400b400b9cb61f7c023800b0032172c5c64019804e045401183730d9200340be88a50fe60cc400f83cd007a00641b791d503de4ff401b80410b163f648618245046208fc7b6800727ee434c06c80bf03b100de011800d008e00be09e81208047011c01180278ce2011200fc00b0e52007c01b802701de266a013c01f008e008c04b8707011e00f400c836f03de009c0f0872d024a2292013c047003e002c01b872913ce266a00fc39f05da05f4452880900a2007c0f78027005e0dbc1b8824f22f20eac4538056805f007c0f7804f005e011a013c04f004d007e027817d114a1fcc00c800b00ae499400f4057809e002c2954051808e002401e80510e621a5c063805680a3013c0238009001607844638373008e002401e80191dd201b2027c373008e19c40b7869b040e2e5c0ab804e808f011c0a78044808f1f7c3aa875d008a011c02881ef18e215cc00c93bb17ea2c5c1b08c45260a1fc43fd877b1156016472d8d8f0e5a4ffc0b6858307560b5454d8a3080b30114622804700a207bc6388573003216442468e5b093e2afc2b48a6b002e378c6a4404798e201142b9801902fa229445187f3109621543ae8c4505f6505c9328801157e07bc00986710cce0de408a8d890afe01641dc840d027a14dc6a4812f008d016658b88090e52363c9ff83ab1dda3982028c67100f9013e0f18ad6806f19c401b40478d26182c0f580df03f6199c1168188808b002c5c640418032068c93290f48057221c00b40278016007e3aa80ca8033064402c400b80160644256400b81261ca400c802700161bd437c85230a4212b40be88a510ea1fcc00f836f03de18a4311840d0db201040158697008a040c040812b2232014418a8e33166d00ae256817d114a21d400c801f06de07bc31186d90fe600f40154041807a12b40be88a510ea006400f836f03de188c36c87f3004e024c02089e702350106256817d114a21d400c801f06de07bc020402b862a06d200fc4ad02fa229443a80270016006404983a70b8200ac02d801f0c52103409481b5207603f499f804f053606b200fc093004e12b430e81ef005e3b5c0f7804700ca12b40be88a5111221d4013800b0a42005c37c86f50de21bac00f80930c024efc3d58115049e1b6c88c822301a901960058027012600640158c98808f024c34f804680b7024c00586f1161e009a027c00b0df2009c1608093003200ac256817d114a21d447f8629036a103481d876101fa4cd47198c83008f12b400586f1004e024c30e81268057148429186f50d2e022401540459c22013a005c0270032024c30e804506de12b40178027003201141b785c101260e9c0be88a510ea002c0138c990fbe48ac77e404583de0114049802702e607bc01380ff02fa229443a8629081a385407f817d114a21d431186d90fe600f408d4045807a12b40be88a510ea01063f980ce805f0bb4020828d0d3e049a013c4ad18e205f445288750032024c3948e5b003e26a40f7836f01de4b2200fc80b003300642da873301261a740708027003e04445d84027803e00642da87330ae60c3c256817d114a222443a80930d3a180477e88ff081a07bc3408761013e0e7c25580d6803f1d5400c8093003e1ccc3b0875f01ea02a4607401f895a05f445287f30ae6200407e8099022a212c94580190b6a024c34e8733013e0e7c6f49294803304442b984ad02fa229443088090fe6228c19884b90126005c00c802f003e041c28c86010c061d543b08abb02e245bc6d187d70b3e173c0dc82b5077a) (ReplayFast.packedGroup 6 0x6043874303da000439c80090466012c04b851f007a020c03291811c7a0ea403b81831e8a196c2af80a50189021e040804d0096020c0048233024a37dc73040838012057c56e40818542012e026804a80d701ac0054077809a4b22035c09b24b64bec013406192524b22026c797071e0184339804c80cb002456e40618012243456e404d8e3a0134004c03d273a012c9ce8ddb00c2045c0048e6107424b243d88183020621bc08681a880c3376c09e80f70541013e1cd9272808f01e40398093130a01b2011c0232591011602285fa8047008c73040459e8a0442014c5150a75009600792c8802b003c6a7803d016a0304067803d016a005493b402396a2003a00ac0c10016003c6a785ff002a01148c94015801e353c00585ff01820644023800f1a9e030417c8757127607c4032400389d2018471283411c4a176c1d585c5002a040c93b80cb03a2027c0b883650006203c0ca92ce802b17141d58e250bb6044406580250046015c00a801902f638542618030804b032c03191930182013c01492ce803703ac30880250596199c37586f90032006a033c33100c71b44007404f8662006407f800f015a00c409b85031c2a33dc0834035813e0edc1bf80c101fe455c014c0b7006e1d5c93b80ed0a2a0d840248539018e2124459877b0ea63d0412086a1049e037a00ac0b7259a145448280bb1cc2030436880ed11b5003e0078005800a4b42007c07b000e00a48ea8015001e00f403d8029000a060c0314029800a385a00ac07b03a1001e003807b01de0742003c007000a060a003c03d00f649dc0778007017600540608131006a00a44008317007a49dc06080d9009e0dcc70180a8805300f493b87f10ef60e7c05180a9005203aa01ac8af00f602ec01e9277002a030403387f10069019e03d80bb000e001401e9277073e0054060803500ce03ac07f844f0016010428993af002d019e3bd839f005300a404f40418ff220641c292ce805324041b2400580f600f493b807b0052028c03d803d0176001c00283730082032c17c839f018201ac08180770fe21ff4480806680ef0054497406b807a01ec05d8015000a0dcc06580c1125e01ec05d8041007a00540028373019601dc939849301de0be42e280c10fee1fc440a885f0ffa166436b86d30cfa0cdc05f806b013d01de01e80150182279c04180ff125e1fe440c92cf0a2e02541c280758ce2002a022c1f112820372020c07b007a49dc03d8045017600141b980290082032a033c01500ce244c02b4041807a0054060892f0fee1fa43f883730146464c0e8809f011a2a848b980ff0206059c03b805700824b3c00c80e1020d0116014800506e6001c01e807b0176005401e80c1017a0eac8cc80e702ce49dc321809e80530014003803d00f602ec00a8045074203bc06980bd238206940144047801602c45ad8046808b01ec0028373019600f403d8045000a0dcc2e280bb002a030493b8035010e1fc43bd80150182074404f89d702e2145c28c917324ba4b3c02b808b0f61019e00a875724ee03cc03e4045800a0dcc08180eb0152171401e807b0182019c93b80cb0176005401a87f100ea01dc02240758176005401a87f110aa02dc02b8075259e026400c811d004a155c30880a080ef1ff4408875700f9019e03d803d24ee00141b9807b007a03ac054810301b216ec05d801500ce00a2002c007000a0fb2033c077259e1ea401b403581b20c5a002c03d000e01ec0028067006a49da033c5bb0152020c78d80ae806b001403d800713b202ec01e8015018200d41d583cb01b20b4416483170fe21dec04f919303a24ffc1b292730d2a041434640358756030400692732326198404f400580f602ec003803d002a030400280c312ae0fb41d592772326027c1e58639001a0954939400580f600f493b895700f600f405d8015000e0fb44ec80c1079a02ac8c981d1014602340028fcf006a019c06d81bb11f63f6c15886cf024e0b9c04087f70fce1fa46cb84bc806b27648c981d109d2276405580c11c92054c0f7831d0ff21ee40cc800fa32602340514007807a01ec93b807b05da001c16a803d0176005401a8331001e01ec0668757119602e2066c00f00f6221405cca730bc6051a01ad1930196003404f927302da199c0f8800a801f01ec05d8007030600d4176803d002a03040068667232649cc0079277001618040994035807a01ec01a9276812b047c034853c806b00d401e807b017602543ab8026812b0054060871305f224bc3f887fd066a0edc022c757009100d6003803d0306091c01a82f305da01ec05d801501820114032805100b24b3404a83ab1dda02ac031808d0045025649787f910321fc43fe82f9066a1b4c77c8385023e1994005408783a24e2404f403585d601ec481938e8053002c014927724e6464c08c809e800f00d403d82eb05e6001c07c8087012a0222043c0870d3216e43388fac810f0bb403d80e30b720bcc01e80bb002a0304a02923f01a202e40669021218a07e499b8087212e1d5c7ed827900d9038e17980958ce2038c67b8dca800f00d403d80b505d600f405d80150182025424f800d0d26182c07182210262091c88b80070ce2082480e863b01f2408204ac07b011249cc05a8605012a0bb401e807b0176005406091930267178404f41278182200404f409580f6))) (q (ReplayFast.packedGroup 6 0x4e000801b002a008c41382f90076001c3ad8d27002600b2011c7570076005400d803f001e1d94011403f8002005c01c90df10f6206484a800a80770054019811f001500ce00080168017001c022400180860004003800a800b001402e402f800a029a016c0050769009e0028cc48007092c00140218486000a00ec2470005003611b8002800f0104001400586aa000e00a8043003a00140068009000e0064006803b0006005c0769221048a25540048da7000e00f408d875721e640a484f8313005900663ab8020801b1d94003c03d001a009c01f801d0092001c0258033137609240234007807a009c01f800500321bac00e8007139e151474b9220804f00140048027003e0032013c01d001a00bc00e80091b4e009c026800d21e6012c6a483b1006643aa026cbd300ca2f22013c0190dd6002400e8da7001a003c00385430a8a3d1420680fd004e2f8c03f8bd3229a046c56690f3023a270c6db92211ca201bc1228249053a39240784027803a0034013802f82361f1a013c03d0036001c00c86eb0a8a03f42a1840d003a003494387f70fc6045402f9220801b002401e802b004e00bc006801d0032369c01d86eb023643cc0768017000e150c2a29221081a03f402f892f00aa0452006c005001a00f4004802b003a369c024811b00664404001804a801b0034013404b81da005a024c03b17a60d5c5b1404780824882006c00d031d00fe006803e800730140014045801a4f1a021cf07000501061c780028077003406b4037801a316201ac00d14dd00ce00683c480630034645402f801a2cf2016c00d168100ae0068c928053198c0014027801a2eca012c00d15c1008e0068c8e8043003464b401f8eb6362200eceaf0005006e006927e80331cbc0014017801a4a5200ac6730005003e3378002801b01ec001400b800e2e8c9ab8544801319a40014007800601ec2dc8c84800b0274001ce6100064b2400480750006001c00c92c9000a0004007800d1c2a2d4403180310986006a004c00f00020482003c003259216e40008044800b4b2400280030002003c003802f006100160028671002a4b22002c003000a172c33a40078006172c00a40058006000401292c9001a00c2001c03d000649bc00b4003813e005c3ab8023061e398496492cf03a2001c0019193000a0024005801503e2039406a400982e2145c17d80430f6a1fc44248a611b5e0c6c29d8059010a07bc20685bb0d32007a002c0171cc24b2400e87570006464c0c8805100460c3c00381d1259e0bec002806700ae02dc1eb8515071a14e40f781f1109e002c3f187e90012016434c80610cce10340508122803b005c3ab8023061e398403b92cf259207440039193282e1fe43dc8819003a028c5308005006e14540148041005900762dd802100ae17ec2e2813b0205005e964801d259e398406085bb007a496c019803b0d3201b40248017093e0e840d29127225249cc24a86f301d609544a98b2d0c7210341d5823b07bd005e7308699009200ec036803d24b616ec06092cf00e6005c0c884ff004e05c402187b50fe221246d78997281e02140f7840d003f135400f83b91e8a0242013ce61004e01b4967805b025200d200bc699009200ec03685bb018220043f8877b004201f4021802b01ea040c9398c75002d010e3bd851702e2066c0274021818220043fc88190a2a008429c4033803a00f473092cf00660124023807d0016496c17d804b0322010c00186d101da031a025c515018220043fc881909fe00e429d40478016496c0608053074203a4069806d01360124939825502da245431c4033801600f492d8e6101824b3c02480331c2e03a40818b2d09fe00e2019c5bb0066040c02640339cc24b3c2dd8049007a145c8ab807302e2496c060859b13ae218c0c887f5000601aa00ec03d1cc24b24001925b003a398496480c1259e01e403680810db2011c05d80330f520c5c03e87f10ff2217c3dc8049000a29840e8849f025a385a023ce612592020436c86d724b6007406092cf00f2232c025804703de0c6c3fc88190a7601a49d486c902ee01c2023d25b1cc2199c05a860524e6127c1dc867114b60c340234081803a4b2404081ef1cc2003c025806d24b601e496786c9067201cc023808d0ce201a418683b90cce0e8c0448fe28103496c04082fb0091020603c92cf00da496c00e8e612592030402d831b0fe21fe442f87b9010201f400280490a2e2984a1481d10e92127c09540818a2a1c443ba401d9cc24b2406092cf00f2002c0478077007a496c04d801d25e610fa03bce6100eb000c964406581da046c87940618c660ee42fe860924e61e644ac80b48053042c014404d81ea304400b402b8c161cc4082802b119e0b2c18f81e90099015640b87f8809b03d4059401d88320c6c97987f910320072025c389001d00b603a8068801301a42604007825e4b32002c0ff0251000602692c90002013473080039a9e001a000c0050002025c02680090a3e01dc2dc8003017600cc00781ab048a1aec07d8054800701dc2dc87b1000a000404b8ca3000627e2002c04d0002025c73080050a0e196c3d885b90bf600b47a28441146e0ffc126924907d90016001804d1cc2001496440038b7e01347308009259217ec2818d4f04661afc0018a9a8003013403080810c620024000811315b9) (q (ReplayFast.packedGroup 3 0x401480030eca0062000c0090016000c002875b00010016021800b0eb6001c00d80031aee2fb40028a288003000468e400b8012002c00180188017000c004802a800b042408f82f90059000e000800f0086001c00d801500060074006802100760044011800b00262f8c5e485ff021200e4163800517822b340648131202e403479c810f2021004e000800b0046000c01d8011002a003c00d82f9002600cc00b8031007200bc0138025019200d2019c2f90eb635f40198109005b00e401640138002006c17c800b004600ec00a800f00263444673810900d200b2009c0010016008c01d801b0bfe004c00b8101006d) (ReplayFast.packedGroup 0 0x2a00f400180010052001400f802a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37702 : (runProg 6 (evenMask 217) (s37702,get4 s37702 0) p37702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h64 h75 h79 h80 h84 h93 h104 h108 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s37702 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3581,(R Z7073 u80 80),(R u1 Z3 1)⟩,⟨Z899,Z4862,Z899,Z899⟩,⟨(R u65 Z1698 65),(R Z5513 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z6130,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3786,(R Z7460 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5000,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 Z1851 104),Z5633,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6414,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z446,Z4276,(R Z7778 u108 108),Z446⟩,⟨(R u57 Z1248 57),Z5296,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2069 104),Z5761,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6598,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4734,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1432,(R Z5412 u120 120),Z1432,Z1432⟩,⟨Z2257,(R Z5863 u120 120),Z2257,Z2257⟩,⟨Z3353,(R Z6880 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7136,(R u65 Z29 65)⟩,⟨Z943,(R Z4891 u120 120),Z943,Z943⟩,⟨Z1743,(R (R Z5550 u93 93) u127 127),Z1743,Z1743⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6264,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z292,Z3854,Z7568,Z292⟩,⟨Z1125,(R Z5035 u127 127),Z1125,Z1125⟩,⟨Z1899,(R Z5652 u127 127),Z1899,Z1899⟩,⟨Z2825,Z6456,Z2825,Z2825⟩⟩,⟨⟨Z481,(R Z4407 u93 93),Z481,Z481⟩,⟨Z1322,Z5318,Z1322,Z1322⟩,⟨(R u121 Z2115 121),Z5784,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),(R Z6660 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z696,(R Z4783 u127 127),Z696,Z696⟩,⟨(R u126 Z1542 126),Z5431,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2323,Z5974,Z2323,Z2323⟩,⟨Z3412,Z6919,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,Z7313,(R u1 Z45 1)⟩,⟨(R u84 Z1010 84),Z4944,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1765,(R (R Z5583 u93 93) u127 127),Z1765,Z1765⟩,⟨(R Z2637 u52 52),(R Z6316 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4044,Z7644,(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z5056 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5686 u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2864,Z6498,Z2864,Z2864⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u79 79),(R Z4468 u127 127),(R (R u75 (R Z540 u67 67) 75) u79 79),(R (R u75 (R Z540 u67 67) 75) u79 79)⟩,⟨Z1374,(R Z5351 u127 127),Z1374,Z1374⟩,⟨Z2180,(R Z5810 u127 127),Z2180,Z2180⟩,⟨(R u126 Z3207 126),Z6769,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z770,Z4807,Z770,Z770⟩,⟨Z1584,(R Z5461 u120 120),Z1584,Z1584⟩,⟨(R u126 Z2393 126),Z6006,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3471,Z6952,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3735,Z7369,(R Z162 u20 20)⟩,⟨Z1047,(R Z4977 u93 93),Z1047,Z1047⟩,⟨(R Z1816 u67 67),Z5610,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2665,Z6368,Z2665,Z2665⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4116,(R Z7708 u108 108),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1204 u20 20),(R Z5244 u120 120),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u7 Z1996 7),Z5715,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),Z6544,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u75 Z580 75),(R Z4684 u120 120),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1404,(R Z5381 u127 127),Z1404,Z1404⟩,⟨(R u75 Z2235 75),(R Z5837 u127 127),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6822,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z847 65),Z4833,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1634,(R Z5493 u127 127),Z1634,Z1634⟩,⟨Z2429,Z6060,Z2429,Z2429⟩,⟨Z3525,Z7008,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R Z7081 u80 80),(R u1 Z9 1)⟩,⟨(R u84 Z904 84),(R Z4867 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1704 65),(R Z5517 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z6142,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z265,Z3803,(R (R Z7475 u80 80) u108 108),Z265⟩,⟨Z1107,Z5013,Z1107,Z1107⟩,⟨(R u116 Z1860 116),(R Z5637 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2766,Z6422,Z2766,Z2766⟩⟩,⟨⟨Z456,Z4308,Z7802,Z456⟩,⟨(R u121 Z1276 121),(R Z5304 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2078 104),Z5770,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z3020 57),Z6608,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4741,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u84 Z1437 84),(R Z5417 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2261,(R (R Z5867 u120 120) u127 127),Z2261,Z2261⟩,⟨Z3372,Z6888,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R Z7154 u108 108),(R u65 Z33 65)⟩,⟨(R Z969 u67 67),(R Z4897 u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1750,(R Z5561 u93 93),Z1750,Z1750⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6284,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z296,Z3862,Z7590,Z296⟩,⟨Z1129,(R Z5041 u127 127),Z1129,Z1129⟩,⟨Z1905,Z5663,Z1905,Z1905⟩,⟨Z2830,Z6466,Z2830,Z2830⟩⟩,⟨⟨Z485,(R (R Z4420 u93 93) u127 127),Z485,Z485⟩,⟨Z1337,Z5325,Z1337,Z1337⟩,⟨(R u121 Z2125 121),(R Z5788 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,(R Z6692 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z702 u80 80),Z4787,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1547 u93 93),Z5435,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2344,Z5982,Z2344,Z2344⟩,⟨Z3439,Z6924,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,Z7333,(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4950,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1787,Z5588,Z1787,Z1787⟩,⟨(R u116 Z2644 116),(R Z6324 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4064,Z7659,(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z5216,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1957,(R Z5695 u120 120),Z1957,Z1957⟩,⟨(R (R Z2875 u120 120) u127 127),Z6506,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u79 79),Z4564,(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R u75 (R Z545 u67 67) 75) u79 79)⟩,⟨(R u75 Z1379 75),Z5361,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2187,(R (R Z5815 u120 120) u127 127),Z2187,Z2187⟩,⟨(R u64 Z3217 64),(R Z6775 u108 108),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z779,(R Z4814 u93 93),Z779,Z779⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5470 u120 120),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2404,Z6018,Z2404,Z2404⟩,⟨Z3491,Z6972,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3750,(R Z7404 u80 80),(R Z166 u20 20)⟩,⟨(R Z1070 u93 93),Z4983,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1822,Z5617,Z1822,Z1822⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6378,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z387,Z4216,Z7733,Z387⟩,⟨(R u84 Z1209 84),Z5256,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5741,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2955 121),(R Z6556 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z602,(R Z4709 u120 120),Z602,Z602⟩,⟨Z1413,Z5393,Z1413,Z1413⟩,⟨Z2245,(R Z5844 u120 120),Z2245,Z2245⟩,⟨Z3317,Z6841,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z854 65),Z4838,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5500 u120 120),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6076,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3546,(R Z7053 u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R Z7103 u108 108),(R u1 Z16 1)⟩,⟨Z909,Z4874,Z909,Z909⟩,⟨Z1723,(R Z5524 u93 93),Z1723,Z1723⟩,⟨(R u121 Z2544 121),Z6168,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z269,Z3823,Z7512,Z269⟩,⟨Z1114,Z5019,Z1114,Z1114⟩,⟨Z1876,Z5643,Z1876,Z1876⟩,⟨Z2771,(R Z6434 u108 108),Z2771,Z2771⟩⟩,⟨⟨Z469,Z4340,(R Z7829 u108 108),Z469⟩,⟨Z1296,Z5308,Z1296,Z1296⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z5776 u120 120),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u57 Z3030 57),Z6626,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z657,(R Z4748 u120 120),Z657,Z657⟩,⟨Z1443,(R Z5423 u93 93),Z1443,Z1443⟩,⟨Z2268,(R Z5871 u127 127),Z2268,Z2268⟩,⟨Z3378,Z6892,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R Z7293 u80 80),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4902 u120 120) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1756,(R Z5570 u93 93),Z1756,Z1756⟩,⟨(R u116 Z2602 116),(R Z6298 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3875,Z7596,(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5047,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1920,Z5670,Z1920,Z1920⟩,⟨Z2838,(R Z6478 u108 108),Z2838,Z2838⟩⟩,⟨⟨Z489,Z4437,Z489,Z489⟩,⟨Z1341,Z5341,Z1341,Z1341⟩,⟨Z2136,Z5798,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6713,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4793,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1560,Z5439,Z1560,Z1560⟩,⟨(R u126 Z2377 126),Z5990,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,(R Z6934 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,Z7342,(R u65 Z69 65)⟩,⟨Z1025,(R Z4965 u127 127),Z1025,Z1025⟩,⟨Z1791,(R Z5595 u120 120),Z1791,Z1791⟩,⟨(R u116 Z2648 116),(R Z6340 u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4072,Z7690,(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z5221 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z1965 104),(R Z5699 u120 120),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2939 57),(R Z6520 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z561,Z4632,Z561,Z561⟩,⟨(R u75 Z1387 75),Z5371,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2210,Z5828,Z2210,Z2210⟩,⟨Z3231,Z6799,Z3231,Z3231⟩⟩,⟨⟨Z784,(R (R Z4823 u93 93) u120 120),Z784,Z784⟩,⟨Z1612,Z5476,Z1612,Z1612⟩,⟨Z2413,Z6030,Z2413,Z2413⟩,⟨Z3503,(R Z6988 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3763,(R Z7437 u80 80),(R u84 Z187 84)⟩,⟨(R Z1075 u93 93),Z4989,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R Z1841 u40 40) u52 52),Z5625,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6392,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4232,(R Z7744 u108 108),(R u65 Z421 65)⟩,⟨Z1222,(R Z5276 u127 127),Z1222,Z1222⟩,⟨(R u71 Z2019 71),(R Z5750 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),Z6568,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z609,(R Z4720 u127 127),Z609,Z609⟩,⟨(R u84 Z1422 84),Z5401,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2249,(R (R Z5851 u120 120) u127 127),Z2249,Z2249⟩,⟨Z3321,Z6848,Z3321,Z3321⟩⟩,⟨⟨Z882,Z4843,Z882,Z882⟩,⟨Z1659,(R Z5505 u127 127),Z1659,Z1659⟩,⟨Z2454,Z6100,Z2454,Z2454⟩,⟨Z3563,Z7059,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,Z7128,(R u65 Z21 65)⟩,⟨Z935,Z4884,Z935,Z935⟩,⟨Z1729,(R Z5532 u93 93),Z1729,Z1729⟩,⟨(R u121 Z2551 121),Z6248,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z288,Z3835,Z7538,Z288⟩,⟨Z1119,(R Z5028 u127 127),Z1119,Z1119⟩,⟨Z1893,(R Z5647 u120 120),Z1893,Z1893⟩,⟨(R u126 Z2815 126),Z6446,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z477,(R Z4369 u93 93),Z477,Z477⟩,⟨(R Z1312 u58 58),(R Z5312 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 Z2095 57),(R Z5780 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R Z6640 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4772,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5427 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5958,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3385,(R Z6897 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,(R Z7299 u80 80),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4925,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1760,(R Z5577 u93 93),Z1760,Z1760⟩,⟨Z2631,(R Z6308 u80 80),Z2631,Z2631⟩⟩,⟨⟨(R u7 Z314 7),Z3976,(R Z7614 u108 108),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5052,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1924,(R Z5677 u120 120),Z1924,Z1924⟩,⟨Z2848,Z6490,Z2848,Z2848⟩⟩,⟨⟨(R u75 Z522 75),(R Z4459 u120 120),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1368,Z5346,Z1368,Z1368⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5804 u120 120),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3199 126),(R Z6744 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4798 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1574,(R Z5451 u120 120),Z1574,Z1574⟩,⟨(R u126 Z2386 126),Z5998,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3456,(R Z6939 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3727,(R Z7358 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,(R Z4971 u93 93),Z1038,Z1038⟩,⟨Z1808,(R Z5605 u120 120),Z1808,Z1808⟩,⟨Z2655,Z6358,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),Z4092,Z7698,(R u7 Z340 7)⟩,⟨Z1197,(R Z5231 u93 93),Z1197,Z1197⟩,⟨(R u7 Z1990 7),(R Z5705 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6534,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z566,Z4644,Z566,Z566⟩,⟨Z1397,Z5376,Z1397,Z1397⟩,⟨(R u75 Z2228 75),Z5833,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6810,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4828,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1623,Z5484,Z1623,Z1623⟩,⟨Z2425,Z6048,Z2425,Z2425⟩,⟨Z3519,(R Z6997 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3780,(R (R Z7449 u80 80) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z4995,Z1082,Z1082⟩,⟨(R u104 Z1845 104),(R Z5629 u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2735,Z6406,Z2735,Z2735⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4249 u127 127),(R Z7765 u108 108),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u57 Z1239 57),Z5287,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2057 104),Z5757,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2963 121),Z6580,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z621,(R (R Z4727 u120 120) u127 127),Z621,Z621⟩,⟨(R u84 Z1428 84),(R Z5407 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2253,(R Z5859 u127 127),Z2253,Z2253⟩,⟨Z3326,Z6862,Z3326,Z3326⟩⟩,⟨⟨(R u84 Z892 84),Z4849,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1689 65),(R Z5509 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2482 104),Z6114,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3569,Z7067,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3582,(R Z7074 u80 80),(R u1 Z5 1)⟩,⟨(R u84 Z901 84),Z4863,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1700 65),(R Z5514 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2515 57),Z6132,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3787,(R (R Z7464 u80 80) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R Z5001 u127 127),Z1103,Z1103⟩,⟨(R u116 Z1854 116),Z5634,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2757,Z6416,Z2757,Z2757⟩⟩,⟨⟨Z447,Z4284,(R Z7783 u108 108),Z447⟩,⟨(R u121 Z1265 121),(R Z5297 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2071 104),Z5766,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6600,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z647 u79 79),(R Z4737 u93 93),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u84 Z1434 84),(R Z5414 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2258,Z5864,Z2258,Z2258⟩,⟨Z3355,Z6885,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R Z7141 u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z945 84),Z4892,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1744,(R (R Z5556 u93 93) u120 120),Z1744,Z1744⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6268,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z293,Z3858,Z7578,Z293⟩,⟨Z1126,Z5037,Z1126,Z1126⟩,⟨Z1900,(R Z5660 u120 120),Z1900,Z1900⟩,⟨Z2826,Z6460,Z2826,Z2826⟩⟩,⟨⟨Z482,(R Z4408 u93 93),Z482,Z482⟩,⟨Z1328,Z5321,Z1328,Z1328⟩,⟨(R u121 Z2117 121),(R Z5785 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),Z6664,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z699 u80 80),Z4784,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1544 126),Z5432,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2334,Z5976,Z2334,Z2334⟩,⟨Z3413,Z6920,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R Z7316 u108 108),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4946,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1771,(R (R Z5584 u93 93) u120 120),Z1771,Z1771⟩,⟨(R u116 Z2640 116),(R Z6318 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4048 u127 127),(R Z7648 u108 108),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z5198,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z1951 104),(R Z5690 u120 120),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6500,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u79 79),Z4473,(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R u75 (R Z541 u67 67) 75) u79 79)⟩,⟨(R u75 Z1375 75),Z5353,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R Z2183 u108 108),Z5812,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3208 126),Z6770,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z774,(R Z4810 u120 120),Z774,Z774⟩,⟨(R (R Z1600 u79 79) u93 93),Z5462,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u126 Z2394 126),Z6008,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3472,(R Z6955 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z163,Z3737,(R Z7379 u108 108),Z163⟩,⟨Z1049,(R (R Z4978 u93 93) u127 127),Z1049,Z1049⟩,⟨(R Z1817 u67 67),(R Z5614 u120 120),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u116 Z2694 116),Z6370,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4120 u127 127),(R Z7714 u108 108),(R u71 Z366 71)⟩,⟨(R Z1205 u20 20),(R Z5246 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1997 7),Z5723,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),Z6546,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z586,Z4688,Z586,Z586⟩,⟨Z1406,(R Z5387 u120 120),Z1406,Z1406⟩,⟨(R Z2236 u108 108),(R Z5840 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6825 u108 108),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4835 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1637,(R Z5496 u120 120),Z1637,Z1637⟩,⟨Z2432,Z6068,Z2432,Z2432⟩,⟨Z3531,Z7015,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,Z7085,(R u1 Z13 1)⟩,⟨(R u84 Z905 84),Z4868,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1706,(R (R Z5518 u93 93) u120 120),Z1706,Z1706⟩,⟨(R u121 Z2538 121),Z6146,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z266,Z3805,Z7491,Z266⟩,⟨Z1108,Z5015,Z1108,Z1108⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z5640 u120 120),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z2767,Z6424,Z2767,Z2767⟩⟩,⟨⟨Z459,(R Z4312 u127 127),(R Z7812 u108 108),Z459⟩,⟨(R u121 Z1277 121),Z5305,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u104 Z2079 104) u120 120),(R Z5771 u120 120),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u57 Z3021 57),(R Z6614 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z652,Z4742,Z652,Z652⟩,⟨(R u84 Z1438 84),(R Z5418 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2262,(R Z5868 u127 127),Z2262,Z2262⟩,⟨Z3373,Z6889,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3644,(R Z7159 u108 108),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z997 84),Z4899,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1752,(R Z5562 u93 93),Z1752,Z1752⟩,⟨(R u116 Z2589 116),Z6292,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z297,Z3864,Z7591,Z297⟩,⟨(R u7 Z1132 7),(R Z5044 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1911,Z5665,Z1911,Z1911⟩,⟨Z2833,Z6468,Z2833,Z2833⟩⟩,⟨⟨Z486,Z4428,Z486,Z486⟩,⟨Z1338,(R Z5326 u127 127),Z1338,Z1338⟩,⟨(R u121 Z2126 121),(R Z5793 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3090 64),(R Z6698 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z703,Z4789,Z703,Z703⟩,⟨Z1553,Z5436,Z1553,Z1553⟩,⟨Z2345,Z5984,Z2345,Z2345⟩,⟨Z3441,Z6925,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,Z7334,(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4951 u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1788,Z5589,Z1788,Z1788⟩,⟨(R u116 Z2645 116),(R Z6328 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4065 u93 93),Z7660,(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z5218,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z1961 104),Z5696,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6508,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z546,(R Z4577 u120 120),Z546,Z546⟩,⟨(R u75 Z1384 75),(R Z5362 u127 127),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R Z2188 u108 108),(R Z5816 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 Z3219 64),(R Z6786 u80 80),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z780,(R Z4816 u93 93),Z780,Z780⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5471,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2407,Z6020,Z2407,Z2407⟩,⟨Z3498,Z6976,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3752,(R (R Z7407 u80 80) u108 108),(R u84 Z181 84)⟩,⟨Z1072,Z4984,Z1072,Z1072⟩,⟨Z1827,(R Z5622 u120 120),Z1827,Z1827⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6380,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4220,Z7734,(R u1 Z392 1)⟩,⟨(R u84 Z1213 84),(R Z5257 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5744 u120 120),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2956 121),Z6558,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z603,(R Z4712 u120 120),Z603,Z603⟩,⟨(R Z1419 u20 20),(R Z5394 u120 120),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2246,(R Z5846 u127 127),Z2246,Z2246⟩,⟨Z3318,Z6842,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z856 65),Z4839,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5501,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6080,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3547,Z7054,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3608,Z7108,(R u1 Z17 1)⟩,⟨Z910,(R Z4875 u127 127),Z910,Z910⟩,⟨Z1724,(R Z5525 u93 93),Z1724,Z1724⟩,⟨(R u121 Z2547 121),(R Z6236 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,Z3824,(R Z7518 u108 108),Z270⟩,⟨Z1115,(R Z5020 u127 127),Z1115,Z1115⟩,⟨Z1879,(R Z5644 u120 120),Z1879,Z1879⟩,⟨(R u126 Z2803 126),(R Z6436 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z470,Z4344,Z470,Z470⟩,⟨Z1302,(R Z5309 u127 127),Z1302,Z1302⟩,⟨Z2083,Z5777,Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z6628,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z663,Z4749,Z663,Z663⟩,⟨Z1461,(R Z5424 u93 93),Z1461,Z1461⟩,⟨Z2295,(R (R Z5872 u120 120) u127 127),Z2295,Z2295⟩,⟨Z3380,Z6893,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R Z7295 u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),(R Z4903 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1757,(R (R Z5571 u93 93) u127 127),Z1757,Z1757⟩,⟨Z2611,(R Z6300 u80 80),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z305 7),Z3880,Z7597,(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R Z5048 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1921,(R Z5671 u127 127),Z1921,Z1921⟩,⟨Z2839,(R Z6480 u108 108),Z2839,Z2839⟩⟩,⟨⟨Z490,Z4440,Z490,Z490⟩,⟨Z1346,Z5342,Z1346,Z1346⟩,⟨Z2138,(R Z5799 u120 120),Z2138,Z2138⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6727 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4794,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1562,(R Z5440 u120 120),Z1562,Z1562⟩,⟨(R u126 Z2380 126),Z5992,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,(R Z6936 u80 80),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,Z7346,(R u65 Z70 65)⟩,⟨Z1028,(R Z4966 u93 93),Z1028,Z1028⟩,⟨Z1796,Z5596,Z1796,Z1796⟩,⟨(R u116 Z2649 116),(R Z6348 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4076,(R Z7693 u108 108),(R u7 Z336 7)⟩,⟨Z1177,(R Z5222 u93 93),Z1177,Z1177⟩,⟨(R u104 Z1966 104),(R Z5701 u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2940 57),Z6524,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z563,Z4633,Z563,Z563⟩,⟨Z1389,(R Z5372 u127 127),Z1389,Z1389⟩,⟨(R Z2212 u11 11),(R Z5829 u120 120),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3237 u61 61),Z6800,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z811,(R Z4824 u93 93),Z811,Z811⟩,⟨Z1614,(R Z5478 u120 120),Z1614,Z1614⟩,⟨Z2415,Z6032,Z2415,Z2415⟩,⟨Z3505,Z6992,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3775,(R (R Z7440 u80 80) u108 108),(R Z189 u67 67)⟩,⟨Z1076,(R Z4990 u127 127),Z1076,Z1076⟩,⟨(R Z1842 u52 52),Z5626,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6398,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4240,(R Z7750 u108 108),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),(R Z5282 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2021 71),(R (R Z5751 u120 120) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2960 121),Z6570,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z615,(R Z4721 u120 120),Z615,Z615⟩,⟨(R u84 Z1425 84),(R Z5402 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2250,(R Z5852 u127 127),Z2250,Z2250⟩,⟨Z3322,Z6849,Z3322,Z3322⟩⟩,⟨⟨(R Z885 u20 20),(R Z4846 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1663 1),(R Z5506 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6108,Z2461,Z2461⟩,⟨Z3564,Z7060,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7129,(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R Z4886 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1734,(R Z5540 u93 93),Z1734,Z1734⟩,⟨Z2556,Z6252,Z2556,Z2556⟩⟩,⟨⟨Z289,Z3839,Z7539,Z289⟩,⟨Z1121,Z5029,Z1121,Z1121⟩,⟨Z1894,(R Z5649 u127 127),Z1894,Z1894⟩,⟨(R u126 Z2816 126),Z6448,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z478,(R Z4372 u93 93),Z478,Z478⟩,⟨(R (R Z1313 u30 30) u58 58),Z5314,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2100 57),Z5781,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3046 121),Z6644,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z683,Z4774,Z683,Z683⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5428 u93 93) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5968,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3386,Z6898,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R Z7300 u80 80),(R u1 Z42 1)⟩,⟨(R u84 Z1007 84),Z4927,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1761,(R (R Z5578 u93 93) u120 120),Z1761,Z1761⟩,⟨Z2632,(R Z6310 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z315 7),Z3988,Z7633,(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5053 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1931,Z5678,Z1931,Z1931⟩,⟨Z2850,Z6492,Z2850,Z2850⟩⟩,⟨⟨(R u75 Z523 75),Z4464,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u75 Z1370 75),Z5347,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5806 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z6765,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z759,Z4800,Z759,Z759⟩,⟨Z1577,Z5452,Z1577,Z1577⟩,⟨(R u126 Z2388 126),Z6000,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3458,(R (R Z6942 u80 80) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3729,Z7361,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,(R Z4972 u93 93),Z1041,Z1041⟩,⟨(R Z1813 u67 67),Z5606,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2656,Z6360,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z342 7),Z4096,(R Z7701 u108 108),(R u7 Z342 7)⟩,⟨Z1198,(R (R Z5234 u93 93) u127 127),Z1198,Z1198⟩,⟨(R u7 Z1992 7),(R (R Z5706 u120 120) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6536,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z569 u11 11),(R Z4648 u127 127),(R Z569 u11 11),(R Z569 u11 11)⟩,⟨Z1398,Z5377,Z1398,Z1398⟩,⟨(R u75 Z2230 75),(R Z5834 u127 127),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6811,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u1 Z825 1),Z4829,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u64 Z1624 64),(R Z5487 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2426,Z6052,Z2426,Z2426⟩,⟨Z3521,Z7000,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3782,(R Z7452 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z4996,Z1088,Z1088⟩,⟨(R u116 Z1847 116),Z5630,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2738,Z6408,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z431 65),(R Z4252 u127 127),Z7769,(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),Z5288,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2058 104),(R Z5758 u120 120),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2964 121),(R Z6586 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z623,(R (R Z4728 u120 120) u127 127),Z623,Z623⟩,⟨(R u84 Z1429 84),(R Z5409 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2254,(R Z5860 u120 120),Z2254,Z2254⟩,⟨Z3328,(R Z6865 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u84 Z894 84),Z4859,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1692 65),(R Z5510 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6118,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3570,(R Z7068 u80 80),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3585,(R Z7075 u80 80),(R u1 Z6 1)⟩,⟨(R u84 Z902 84),(R Z4865 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1701 65),(R Z5515 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z6134,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z247,Z3789,(R (R Z7470 u80 80) u108 108),Z247⟩,⟨Z1104,Z5002,Z1104,Z1104⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z5635 u120 120),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z2758,Z6418,Z2758,Z2758⟩⟩,⟨⟨Z452,Z4288,(R Z7793 u108 108),Z452⟩,⟨(R u121 Z1270 121),(R Z5300 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2074 104),(R Z5767 u127 127),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3018,Z6602,Z3018,Z3018⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4738,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u84 Z1435 84),(R Z5415 u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2259,(R Z5865 u127 127),Z2259,Z2259⟩,⟨Z3357,(R Z6886 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7145,(R u65 Z31 65)⟩,⟨(R u84 Z948 84),(R Z4893 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1746,(R (R Z5558 u93 93) u127 127),Z1746,Z1746⟩,⟨(R (R Z2584 u52 52) u58 58),Z6272,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z294,Z3859,Z7588,Z294⟩,⟨Z1127,(R Z5039 u120 120),Z1127,Z1127⟩,⟨Z1902,Z5661,Z1902,Z1902⟩,⟨Z2827,Z6462,Z2827,Z2827⟩⟩,⟨⟨Z483,(R (R Z4412 u93 93) u120 120),Z483,Z483⟩,⟨Z1331,Z5322,Z1331,Z1331⟩,⟨(R u121 Z2119 121),(R Z5786 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),Z6672,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z700 u80 80),(R Z4785 u93 93),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1545 126),Z5433,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2336,Z5978,Z2336,Z2336⟩,⟨Z3415,Z6922,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,Z7322,(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4947,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1773,(R (R (R Z5585 u93 93) u120 120) u127 127),Z1773,Z1773⟩,⟨(R u116 Z2642 116),(R Z6320 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4056,Z7651,(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5208 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z1954 104),Z5691,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6502,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z4548,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u75 Z1377 75),Z5356,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R Z2185 u108 108),(R Z5813 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3209 126),Z6772,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z775,Z4811,Z775,Z775⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5463 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2401,(R Z6014 u108 108),Z2401,Z2401⟩,⟨Z3473,Z6961,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3739,Z7382,(R Z164 u20 20)⟩,⟨Z1053,Z4979,Z1053,Z1053⟩,⟨Z1818,Z5615,Z1818,Z1818⟩,⟨(R u116 Z2695 116),Z6374,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4208,(R Z7727 u108 108),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1206,Z5248,Z1206,Z1206⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5736,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2953 121),Z6548,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4692 u127 127),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1407,Z5388,Z1407,Z1407⟩,⟨Z2243,Z5841,Z2243,Z2243⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6832,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4836,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1643,Z5497,Z1643,Z1643⟩,⟨Z2438,Z6070,Z2438,Z2438⟩,⟨Z3534,(R Z7018 u108 108),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,(R Z7091 u108 108),(R u1 Z14 1)⟩,⟨(R u84 Z906 84),Z4869,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1712,(R Z5519 u93 93),Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R Z6154 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z267,Z3806,Z7502,Z267⟩,⟨Z1110,Z5016,Z1110,Z1110⟩,⟨Z1871,Z5641,Z1871,Z1871⟩,⟨Z2769,Z6426,Z2769,Z2769⟩⟩,⟨⟨Z461,Z4320,(R Z7814 u108 108),Z461⟩,⟨(R Z1282 u93 93),(R Z5306 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R u104 Z2080 104) u120 120),Z5772,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u57 Z3022 57),(R Z6616 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z653,Z4745,Z653,Z653⟩,⟨Z1439,(R Z5419 u93 93),Z1439,Z1439⟩,⟨Z2264,(R Z5869 u120 120),Z2264,Z2264⟩,⟨Z3375,Z6890,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7167 u108 108),Z35⟩,⟨(R u84 Z998 84),(R Z4900 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1753,(R (R Z5565 u93 93) u127 127),Z1753,Z1753⟩,⟨(R u116 Z2590 116),(R Z6294 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z298,Z3866,(R Z7593 u108 108),Z298⟩,⟨(R u7 Z1135 7),Z5045,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1914,Z5667,Z1914,Z1914⟩,⟨Z2836,Z6470,Z2836,Z2836⟩⟩,⟨⟨Z487,Z4429,Z487,Z487⟩,⟨Z1339,(R Z5330 u93 93),Z1339,Z1339⟩,⟨(R u121 Z2128 121),Z5794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6700 u108 108),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R Z704 u80 80),Z4790,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1554,Z5437,Z1554,Z1554⟩,⟨Z2346,Z5986,Z2346,Z2346⟩,⟨Z3443,(R Z6928 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,Z7336,(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),Z4953,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1789,Z5590,Z1789,Z1789⟩,⟨(R u116 Z2646 116),(R (R Z6334 u80 80) u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4068 u93 93),(R Z7663 u108 108),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u71 Z1172 71),(R Z5219 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z1962 104),(R Z5697 u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2877 u127 127),Z6512,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z557,Z4584,Z557,Z557⟩,⟨Z1385,Z5363,Z1385,Z1385⟩,⟨Z2189,Z5817,Z2189,Z2189⟩,⟨(R u64 Z3220 64),(R (R Z6789 u80 80) u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z782,(R Z4818 u93 93),Z782,Z782⟩,⟨Z1606,(R Z5472 u127 127),Z1606,Z1606⟩,⟨Z2409,Z6026,Z2409,Z2409⟩,⟨Z3500,(R Z6978 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3754,(R Z7413 u80 80),(R u84 Z183 84)⟩,⟨(R Z1073 u93 93),Z4987,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1833,Z5623,Z1833,Z1833⟩,⟨(R u116 Z2706 116),(R Z6386 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4221,(R Z7737 u108 108),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u84 Z1219 84),(R Z5274 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2016 71),Z5745,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z6560,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z605,Z4716,Z605,Z605⟩,⟨(R Z1420 u20 20),(R Z5396 u127 127),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2247,Z5848,Z2247,Z2247⟩,⟨Z3319,(R Z6844 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z859,Z4840,Z859,Z859⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5502 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6086 u108 108),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3548,Z7056,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,(R Z7114 u108 108),(R u1 Z18 1)⟩,⟨Z915,Z4876,Z915,Z915⟩,⟨Z1726,(R (R Z5529 u93 93) u120 120),Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z6240,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z271,Z3830,Z7522,Z271⟩,⟨Z1116,(R Z5026 u120 120),Z1116,Z1116⟩,⟨Z1885,Z5645,Z1885,Z1885⟩,⟨(R u126 Z2806 126),Z6438,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z472,Z4364,Z472,Z472⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5310 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2086 57),(R Z5778 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z6632,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4750 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1464,(R Z5425 u93 93),Z1464,Z1464⟩,⟨Z2310,Z5954,Z2310,Z2310⟩,⟨Z3382,Z6894,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,(R Z7297 u80 80),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4921,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1758,(R (R Z5574 u93 93) u120 120),Z1758,Z1758⟩,⟨Z2613,(R Z6304 u80 80),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z306 7),Z3881,Z7605,(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R Z5050 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1922,Z5672,Z1922,Z1922⟩,⟨Z2842,Z6482,Z2842,Z2842⟩⟩,⟨⟨Z491,Z4444,Z491,Z491⟩,⟨(R Z1364 u11 11),Z5343,(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨Z2151,Z5800,Z2151,Z2151⟩,⟨(R u126 Z3197 126),Z6732,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4796 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1565,Z5441,Z1565,Z1565⟩,⟨(R u126 Z2382 126),Z5994,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3451,(R Z6937 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R Z7349 u108 108),(R u65 Z71 65)⟩,⟨Z1032,(R Z4967 u93 93),Z1032,Z1032⟩,⟨Z1802,(R Z5597 u127 127),Z1802,Z1802⟩,⟨Z2651,Z6352,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),Z4080,Z7696,(R u7 Z337 7)⟩,⟨Z1182,(R Z5223 u93 93),Z1182,Z1182⟩,⟨Z1975,(R Z5702 u120 120),Z1975,Z1975⟩,⟨(R u57 Z2941 57),Z6530,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z564,Z4636,Z564,Z564⟩,⟨Z1394,Z5374,Z1394,Z1394⟩,⟨(R Z2213 u11 11),(R Z5831 u127 127),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6805,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4825 u93 93) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1615 64),Z5479,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2418,Z6040,Z2418,Z2418⟩,⟨Z3506,Z6994,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3776,(R Z7444 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z4992,Z1077,Z1077⟩,⟨(R (R Z1843 u40 40) u52 52),Z5627,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R (R u116 Z2713 116) u120 120),Z6400,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4244 u120 120),(R Z7755 u108 108),(R u75 (R u65 Z424 65) 75)⟩,⟨(R Z1232 u120 120),Z5283,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2022 71),(R Z5752 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z6572,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z618,(R Z4723 u120 120),Z618,Z618⟩,⟨Z1426,(R Z5405 u120 120),Z1426,Z1426⟩,⟨Z2251,(R Z5854 u120 120),Z2251,Z2251⟩,⟨Z3323,(R Z6852 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z887 u20 20),Z4847,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1666 1),(R (R Z5507 u120 120) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 Z2464 64),(R Z6110 u80 80),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3566,Z7061,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z7130,(R u65 Z23 65)⟩,⟨(R Z940 u20 20),Z4887,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1737,(R Z5544 u93 93),Z1737,Z1737⟩,⟨Z2560,Z6256,Z2560,Z2560⟩⟩,⟨⟨Z290,Z3840,(R Z7542 u108 108),Z290⟩,⟨Z1123,Z5032,Z1123,Z1123⟩,⟨Z1895,(R Z5650 u120 120),Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z6452,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z479,(R Z4392 u93 93),Z479,Z479⟩,⟨(R (R Z1314 u30 30) u58 58),Z5316,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2102 57),(R Z5782 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3047 121),Z6652,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z684,(R Z4781 u120 120),Z684,Z684⟩,⟨(R u126 Z1539 126),(R Z5429 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5970 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3388,Z6900,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R (R Z7303 u80 80) u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),Z4939,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1762,(R (R Z5580 u93 93) u127 127),Z1762,Z1762⟩,⟨(R Z2634 u52 52),(R Z6312 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4004,(R Z7639 u108 108),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5054 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5679 u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2851,Z6494,Z2851,Z2851⟩⟩,⟨⟨(R u75 Z529 75),(R Z4465 u127 127),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1372,(R Z5349 u120 120),Z1372,Z1372⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5808 u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6767,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z761,Z4801,Z761,Z761⟩,⟨Z1578,(R Z5453 u127 127),Z1578,Z1578⟩,⟨(R u126 Z2390 126),Z6002,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3469,Z6949,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3730,Z7364,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z4975 u93 93),Z1044,Z1044⟩,⟨(R Z1814 u67 67),Z5608,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2657,Z6362,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z361 71),Z4108,Z7704,(R u71 Z361 71)⟩,⟨Z1202,Z5239,Z1202,Z1202⟩,⟨(R u7 Z1993 7),(R Z5707 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6538,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u75 Z574 75),(R Z4664 u120 120),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1400,(R Z5379 u120 120),Z1400,Z1400⟩,⟨(R u75 Z2233 75),(R Z5835 u120 120),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6814 u108 108),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4830,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1626 64),(R Z5491 u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2427,Z6056,Z2427,Z2427⟩,⟨Z3522,Z7001,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3783,(R Z7454 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4998,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1848,(R Z5631 u127 127),Z1848,Z1848⟩,⟨(R (R Z2740 u54 54) u61 61),Z6410,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z440,Z4256,(R Z7772 u108 108),Z440⟩,⟨(R u57 Z1244 57),(R Z5291 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u104 Z2061 104),Z5759,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6588 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z625,(R Z4731 u127 127),Z625,Z625⟩,⟨Z1430,Z5410,Z1430,Z1430⟩,⟨Z2255,(R (R Z5861 u120 120) u127 127),Z2255,Z2255⟩,⟨Z3351,Z6868,Z3351,Z3351⟩⟩,⟨⟨Z895,Z4860,Z895,Z895⟩,⟨(R u65 Z1694 65),(R Z5511 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6120,Z2507,Z2507⟩,⟨Z3572,(R Z7070 u80 80),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R (R Z7078 u80 80) u108 108),(R u1 Z7 1)⟩,⟨(R u84 Z903 84),Z4866,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1703 65),(R Z5516 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),Z6138,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z262,Z3801,(R Z7473 u80 80),Z262⟩,⟨Z1105,Z5010,Z1105,Z1105⟩,⟨(R u104 Z1857 104),Z5636,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2761,Z6420,Z2761,Z2761⟩⟩,⟨⟨Z453,(R Z4304 u120 120),(R Z7799 u108 108),Z453⟩,⟨(R u121 Z1271 121),Z5303,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u104 Z2077 104) u120 120),Z5769,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u57 Z3019 57),Z6604,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z650 u93 93),Z4739,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1436,(R (R Z5416 u120 120) u127 127),Z1436,Z1436⟩,⟨Z2260,(R Z5866 u120 120),Z2260,Z2260⟩,⟨Z3359,Z6887,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z7148 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),(R Z4895 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1749,(R Z5559 u93 93),Z1749,Z1749⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6280 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z295,Z3861,Z7589,Z295⟩,⟨Z1128,Z5040,Z1128,Z1128⟩,⟨Z1903,(R Z5662 u127 127),Z1903,Z1903⟩,⟨Z2828,Z6464,Z2828,Z2828⟩⟩,⟨⟨Z484,(R Z4416 u93 93),Z484,Z484⟩,⟨Z1336,(R Z5324 u120 120),Z1336,Z1336⟩,⟨(R u121 Z2121 121),(R (R Z5787 u120 120) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3069 u127 127),(R Z6690 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z701 u80 80),Z4786,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 Z1546 126),Z5434,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2342,Z5980,Z2342,Z2342⟩,⟨Z3417,Z6923,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R Z7328 u108 108),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4949 u120 120),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1782,(R (R Z5586 u93 93) u127 127),Z1782,Z1782⟩,⟨(R u116 Z2643 116),(R Z6322 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4060,(R Z7656 u108 108),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z5209,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1955,(R Z5692 u127 127),Z1955,Z1955⟩,⟨(R Z2874 u120 120),Z6504,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u79 79),(R Z4552 u127 127),(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R u75 (R Z544 u67 67) 75) u79 79)⟩,⟨Z1378,(R Z5360 u120 120),Z1378,Z1378⟩,⟨(R Z2186 u108 108),(R Z5814 u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6773,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z777,(R Z4812 u127 127),Z777,Z777⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5466,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2402,(R Z6016 u108 108),Z2402,Z2402⟩,⟨Z3488,(R Z6967 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3741,(R Z7384 u108 108),(R Z165 u20 20)⟩,⟨Z1056,Z4981,Z1056,Z1056⟩,⟨Z1820,(R Z5616 u127 127),Z1820,Z1820⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6376,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4213,(R Z7729 u108 108),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1207 u20 20),(R Z5255 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5740 u120 120),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2954 121),(R Z6554 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z599,(R Z4707 u127 127),Z599,Z599⟩,⟨Z1410,(R Z5389 u127 127),Z1410,Z1410⟩,⟨Z2244,(R Z5842 u127 127),Z2244,Z2244⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6835 u108 108),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4837 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1654 u128 128),(R Z5498 u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2449 u79 79),Z6074,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3545,Z7021,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,Z7097,(R u1 Z15 1)⟩,⟨Z907,(R Z4873 u120 120),Z907,Z907⟩,⟨Z1715,(R (R Z5520 u93 93) u127 127),Z1715,Z1715⟩,⟨(R u121 Z2542 121),Z6160,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,Z3821,(R Z7508 u108 108),Z268⟩,⟨Z1113,(R Z5018 u120 120),Z1113,Z1113⟩,⟨Z1874,(R Z5642 u127 127),Z1874,Z1874⟩,⟨Z2770,Z6428,Z2770,Z2770⟩⟩,⟨⟨Z462,Z4332,(R Z7827 u108 108),Z462⟩,⟨Z1288,(R Z5307 u120 120),Z1288,Z1288⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5773 u127 127),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u57 Z3029 57),Z6620,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z654,Z4746,Z654,Z654⟩,⟨(R u84 Z1440 84),(R Z5421 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2267,(R (R Z5870 u120 120) u127 127),Z2267,Z2267⟩,⟨Z3376,Z6891,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R Z7169 u108 108),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),(R Z4901 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1755,(R (R Z5569 u93 93) u120 120),Z1755,Z1755⟩,⟨(R u116 Z2599 116),(R Z6296 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3868,Z7594,(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R Z5046 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1919,(R Z5669 u120 120),Z1919,Z1919⟩,⟨Z2837,Z6472,Z2837,Z2837⟩⟩,⟨⟨Z488,Z4432,Z488,Z488⟩,⟨Z1340,(R (R Z5339 u93 93) u127 127),Z1340,Z1340⟩,⟨Z2131,(R Z5795 u127 127),Z2131,Z2131⟩,⟨(R (R Z3120 u108 108) u128 128),Z6708,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4791,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1557,Z5438,Z1557,Z1557⟩,⟨Z2347,Z5988,Z2347,Z2347⟩,⟨Z3445,(R Z6932 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R Z7339 u108 108),(R u65 Z68 65)⟩,⟨Z1023,(R Z4963 u120 120),Z1023,Z1023⟩,⟨Z1790,Z5591,Z1790,Z1790⟩,⟨(R u116 Z2647 116),(R (R Z6336 u80 80) u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z334,Z4069,(R Z7669 u108 108),Z334⟩,⟨(R u71 Z1174 71),Z5220,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z1963 104),Z5698,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u64 Z2887 64),(R Z6518 u108 108),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z559,(R Z4588 u127 127),Z559,Z559⟩,⟨(R u75 Z1386 75),(R Z5370 u120 120),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2194,Z5821,Z2194,Z2194⟩,⟨(R u64 Z3221 64),Z6793,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z783,(R Z4819 u93 93),Z783,Z783⟩,⟨Z1611,Z5475,Z1611,Z1611⟩,⟨Z2412,Z6028,Z2412,Z2412⟩,⟨Z3501,Z6982,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3756,(R (R Z7430 u80 80) u108 108),(R u84 Z184 84)⟩,⟨(R Z1074 u93 93),(R Z4988 u120 120),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5624 u127 127),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6390,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4224,Z7740,(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),Z5275,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2018 71),(R Z5746 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),Z6566,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z606,(R Z4717 u127 127),Z606,Z606⟩,⟨Z1421,(R Z5400 u120 120),Z1421,Z1421⟩,⟨Z2248,(R Z5850 u120 120),Z2248,Z2248⟩,⟨Z3320,Z6847,Z3320,Z3320⟩⟩,⟨⟨Z864,Z4842,Z864,Z864⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5503 u120 120),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6092,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3550,Z7058,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3610,(R Z7124 u108 108),(R u65 Z20 65)⟩,⟨Z917,(R Z4882 u127 127),Z917,Z917⟩,⟨Z1728,(R (R Z5531 u93 93) u127 127),Z1728,Z1728⟩,⟨(R u121 Z2550 121),Z6244,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z287,Z3833,Z7530,Z287⟩,⟨Z1118,Z5027,Z1118,Z1118⟩,⟨Z1888,(R Z5646 u127 127),Z1888,Z1888⟩,⟨(R u126 Z2807 126),Z6440,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z473,(R Z4368 u127 127),Z473,Z473⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5311 u120 120) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z5779,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z6638 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4768,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5426 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2313,Z5956,Z2313,Z2313⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R Z7298 u80 80),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4923 u93 93),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1759,(R (R Z5576 u93 93) u127 127),Z1759,Z1759⟩,⟨Z2626,(R Z6306 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z312 7),Z3898,(R Z7608 u108 108),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),(R Z5051 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1923,Z5673,Z1923,Z1923⟩,⟨Z2843,Z6484,Z2843,Z2843⟩⟩,⟨⟨Z492,Z4455,Z492,Z492⟩,⟨(R Z1365 u11 11),Z5345,(R Z1365 u11 11),(R Z1365 u11 11)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5801 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z6741,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4797,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1566,(R Z5442 u127 127),Z1566,Z1566⟩,⟨(R u126 Z2384 126),Z5996,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3454,(R Z6938 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z87,Z3725,Z7353,Z87⟩,⟨Z1034,(R Z4969 u93 93),Z1034,Z1034⟩,⟨Z1805,Z5598,Z1805,Z1805⟩,⟨Z2652,Z6356,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),Z4084,Z7697,(R u7 Z339 7)⟩,⟨Z1196,(R Z5227 u93 93),Z1196,Z1196⟩,⟨Z1977,(R Z5704 u127 127),Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z6532,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z565,(R Z4640 u120 120),Z565,Z565⟩,⟨Z1395,Z5375,Z1395,Z1395⟩,⟨(R Z2214 u11 11),(R Z5832 u120 120),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6808,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4826,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u64 Z1616 64),(R Z5480 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2423,(R Z6044 u80 80),Z2423,Z2423⟩,⟨Z3517,Z6995,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3778,(R Z7446 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z4994,Z1079,Z1079⟩,⟨(R (R Z1844 u40 40) u52 52),Z5628,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2719,Z6404,Z2719,Z2719⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4248,(R Z7763 u108 108),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1235,(R Z5284 u127 127),Z1235,Z1235⟩,⟨(R u71 Z2023 71),Z5754,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z6576,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z620,(R Z4724 u120 120),Z620,Z620⟩,⟨Z1427,Z5406,Z1427,Z1427⟩,⟨Z2252,(R Z5856 u127 127),Z2252,Z2252⟩,⟨Z3324,Z6855,Z3324,Z3324⟩⟩,⟨⟨(R u84 Z891 84),(R Z4848 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1672 1),(R Z5508 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u64 Z2473 64),(R Z6112 u80 80),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3568,(R Z7064 u108 108),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R Z7133 u108 108),(R u65 Z28 65)⟩,⟨(R Z942 u20 20),(R Z4888 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1740,(R Z5547 u93 93),Z1740,Z1740⟩,⟨Z2570,Z6260,Z2570,Z2570⟩⟩,⟨⟨Z291,Z3841,(R Z7548 u108 108),Z291⟩,⟨Z1124,Z5034,Z1124,Z1124⟩,⟨Z1897,(R (R Z5651 u120 120) u127 127),Z1897,Z1897⟩,⟨(R Z2821 u120 120),Z6454,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z480,(R Z4405 u93 93),Z480,Z480⟩,⟨Z1319,Z5317,Z1319,Z1319⟩,⟨(R u121 Z2112 121),(R Z5783 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),(R Z6658 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z695,Z4782,Z695,Z695⟩,⟨(R u126 Z1541 126),(R (R Z5430 u93 93) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5972 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,Z6918,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,Z7311,(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4940,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1764,(R (R Z5581 u93 93) u120 120),Z1764,Z1764⟩,⟨(R Z2635 u52 52),(R Z6314 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4012,Z7643,(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R (R Z5055 u120 120) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5680,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2863,Z6496,Z2863,Z2863⟩⟩,⟨⟨(R u75 Z535 75),(R Z4467 u127 127),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u75 Z1373 75),Z5350,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2171,Z5809,Z2171,Z2171⟩,⟨(R u126 Z3206 126),Z6768,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z764,Z4806,Z764,Z764⟩,⟨Z1579,Z5454,Z1579,Z1579⟩,⟨(R u126 Z2391 126),Z6004,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3470,Z6951,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z7366 u108 108),Z141⟩,⟨Z1046,(R (R Z4976 u93 93) u120 120),Z1046,Z1046⟩,⟨(R Z1815 u67 67),Z5609,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2659,Z6366,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z363 71),(R Z4112 u120 120),Z7705,(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),Z5243,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1995 7),(R Z5714 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),Z6542,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u75 Z575 75),Z4668,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1401,Z5380,Z1401,Z1401⟩,⟨(R u75 Z2234 75),(R (R Z5836 u120 120) u127 127),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6818,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4832,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1633,Z5492,Z1633,Z1633⟩,⟨Z2428,Z6058,Z2428,Z2428⟩,⟨Z3524,(R Z7005 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3784,(R (R Z7457 u80 80) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4999 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5632,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6412,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z441,Z4264,Z7775,Z441⟩,⟨(R u57 Z1245 57),(R Z5295 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u104 Z2067 104),(R Z5760 u127 127),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6592,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z632,(R Z4732 u127 127),Z632,Z632⟩,⟨(R u84 Z1431 84),(R Z5411 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2256,(R Z5862 u127 127),Z2256,Z2256⟩,⟨Z3352,(R Z6870 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z897,Z4861,Z897,Z897⟩,⟨(R u65 Z1695 65),(R Z5512 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6126,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,(R Z7072 u80 80),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37702 ok37702)
