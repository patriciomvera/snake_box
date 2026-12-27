import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s27959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 963856088607408156) (lf 1318945) (lf 1318945)) (node (lf 140200551866527) (lf 1103496267847827476) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690018385) (lf 720658410730946582) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1400971) (lf 85771235835932) (lf 1400971) (lf 1400971)) (node (lf 3288653833) (lf 7822257256844736544822) (lf 3288653833) (lf 3288653833)) (node (lf 48933703852101) (lf 6124994647185017716744) (lf 48933703852101) (lf 48933703852101)) (node (lf 15973564586) (lf 7010591498306157215776) (lf 15973564586) (lf 15973564586))) (node (node (lf 14161191059) (lf 117657073090646) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 1144026463994478656) (lf 16040468655) (lf 16040468655)) (node (lf 1827023) (lf 6272559594774731063308) (lf 1827023) (lf 1827023)) (node (lf 2089087) (lf 828759095439196208) (lf 2089087) (lf 2089087))) (node (node (lf 50031738724379) (lf 112156629106712) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841239) (lf 9150548947436481200212) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384919) (lf 675621314945531924) (lf 14564384919) (lf 14564384919)) (lf 3522845))) (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 8412535047308448284716) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 1103489671851704356) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 7453367393773962166294) (lf 1859779) (lf 1859779))) (node (node (lf 139271) (lf 954862082686615563) (lf 139271) (lf 139271)) (node (lf 10920940896786177097736) (lf 9371846809433940754486) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 14564270217) (lf 7010483398720960593928) (lf 14564270217) (lf 14564270217)) (node (lf 132507192058063) (lf 8191102056431446442020) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117110136283283) (lf 918820090991050776) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849709) (lf 125351037239360) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579145) (lf 6125012663782550487052) (lf 132505178579145) (lf 132505178579145)) (node (lf 794689) (lf 936853183077679166) (lf 794689) (lf 794689))) (node (node (lf 15944730714125) (lf 6443188248) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543157) (lf 1144031961552781398) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332425) (lf 7453205263087864905748) (lf 53332287332425) (lf 53332287332425)) (lf 3506477))) (node (node (node (lf 4630683653) (lf 85771235328007) (lf 4630683653) (lf 4630683653)) (node (lf 6778429477) (lf 819754092523339828) (lf 6778429477) (lf 6778429477)) (node (lf 117111478853827) (lf 134702523285560) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798886) (lf 6789149501329412243482) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433759) (lf 102263910252602) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 102260621705274) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 7674593206973476683784) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175186096) (lf 882795693897973796) (lf 16175186096) (lf 16175186096))) (node (node (lf 84023517546408279848181766) (lf 1080962874132037656) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550856883) (lf 9371864833728054919240) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 6272640659568023879692) (lf 14295916691) (lf 14295916691)) (lf 3326221)) (node (node (lf 121506840682645) (lf 1144050653250650136) (lf 121506840682645) (lf 121506840682645)) (node (lf 1414164371814629402) (lf 1117019159478976608) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136903762043081) (lf 747678908983590932) (lf 136903762043081) (lf 136903762043081)) (lf 3277119))) (node (node (node (lf 1677860873) (lf 6442647563) (lf 1677860873) (lf 1677860873)) (node (lf 3691372583) (lf 954862083492184116) (lf 3691372583) (lf 3691372583)) (node (lf 7822338331541218279556) (lf 7453115184498247565320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642341) (lf 8191264180520473935898) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715085) (lf 131950724382784) (lf 10805715085) (lf 10805715085)) (node (lf 846771849111306380) (lf 1080966172667281466) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 7674728314962298044424) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007269) (lf 828753597881057318) (lf 2007269) (lf 2007269))) (node (node (lf 31338296188951) (lf 6442975256) (lf 31338296188951) (lf 31338296188951)) (node (lf 101716973625493) (lf 9150611991234194735176) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 7453367388276404027404) (lf 121510599237781) (lf 121510599237781)) (lf 3293463)) (node (node (lf 2080595991) (lf 963856087936139292) (lf 2080595991) (lf 2080595991)) (node (lf 12685058221) (lf 1103464381473275916) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701915) (lf 7453367392674450538516) (lf 69825498701915) (lf 69825498701915)) (lf 3244369)))) (node (node (node (node (lf 548869) (lf 3539291) (lf 548869) (lf 548869)) (node (lf 53330676293661) (lf 1080949679992864796) (lf 53330676293661) (lf 53330676293661)) (node (lf 1144019321196298414) (lf 1103489670912180246) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332287299617) (lf 6789149499130388987926) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000833945388945089052676) (lf 1144000076588236828) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7046750217) (lf 8486340043499488362550) (lf 7046750217) (lf 7046750217)) (node (lf 48933166948361) (lf 7674521149379438624776) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574823) (lf 855771897110446112) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013756563) (lf 9328918618) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 1035944469373550656) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 7231790286609372577804) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114710206) (lf 855780693203468336) (lf 17114710206) (lf 17114710206))) (node (node (lf 85232590957989897410068490) (lf 963886874261880856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855785096552530070) (lf 1080980466318442580) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14967038103) (lf 6789095454835348815892) (lf 14967038103) (lf 14967038103)) (lf 3277089))) (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 918828887084367916) (lf 11476967587) (lf 11476967587)) (node (lf 1859779) (lf 1103503965503078436) (lf 1859779) (lf 1859779)) (node (lf 1603338648727339076) (lf 8191327228716233981974) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 647179) (lf 100059853537291) (lf 647179) (lf 647179)) (node (lf 10994520702001000833034) (lf 963870382258569270) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 119311039013001) (lf 6125057697579801018376) (lf 119311039013001) (lf 119311039013001)) (node (lf 17114718439) (lf 6789194542823244169252) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283269) (lf 1026906483658555416) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961229026328720) (lf 139646433230912) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 941365585509941392) (lf 7453178237092054122508) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3514795) (lf 7674755369545411149892) (lf 3514795) (lf 3514795))) (node (node (lf 1279038238836817932) (lf 126450683084824) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8120639541) (lf 125351037239386) (lf 8120639541) (lf 8120639541)) (node (lf 48933972287513) (lf 720657311219318804) (lf 48933972287513) (lf 48933972287513)) (lf 3424565))) (node (node (node (lf 13221568645) (lf 94567328481304) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436579) (lf 900818886352961588) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 1103492972534120516) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911015) (lf 7010528444612839030810) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 109955995140107) (lf 1187857) (lf 1187857)) (node (lf 1351106279510458380) (lf 1080966172667019322) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495237412451287052) (lf 6789194527430081380360) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 6789167522324991524902) (lf 974931) (lf 974931))) (node (node (lf 118209782145171) (lf 100059853537304) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824083) (lf 9150539933640156676168) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 6789167508031340363788) (lf 1744981) (lf 1744981)) (lf 3260687)) (node (node (lf 121506572181645) (lf 810733699129049116) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015911276715) (lf 1144050653250650208) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354006221012) (lf 7674611227969055965204) (lf 136354006221012) (lf 136354006221012)) (lf 3178821))) (node (node (node (lf 9664798852) (lf 139646432641035) (lf 9664798852) (lf 9664798852)) (node (lf 127005875298467) (lf 9150548929844295155764) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172896167501956) (lf 5903624711100845686792) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8121032805) (lf 6125057710773940551712) (lf 8121032805) (lf 8121032805))) (node (node (lf 11879456905) (lf 954873077803057159) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 9371981919621785370682) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 909801898499457032) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 8191210143922015158310) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619751945) (lf 136347495432216) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002857884217955877012) (lf 9372026963314640552008) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 909804097522712588) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3490073)) (node (node (lf 6375596055) (lf 1080949679992602652) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244535) (lf 1103475376589717516) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451415) (lf 8191291198819703324692) (lf 69825364451415) (lf 69825364451415)) (lf 3375445)))) (node (node (node (node (lf 286731) (lf 3490145) (lf 286731) (lf 286731)) (node (lf 87046201075363972919820304) (lf 9372062967922403770396) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9371806279240076607646) (lf 1103472079396962336) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6913040483) (lf 7010555464011580047382) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293049477) (lf 94564442800139) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825508361) (lf 963870381587300406) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874249) (lf 7231817306008113594376) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584177088541343790) (lf 8191291205416773091360) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 29139004497941) (lf 131948912312331) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622125) (lf 117654187327552) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553310987325458780586000) (lf 8191020978444014092300) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1040497) (lf 1071953475720249392) (lf 1040497) (lf 1040497))) (node (node (lf 6862900449933387776138) (lf 1117009263874179096) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515577) (lf 9150611997831264501844) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 7969687075554907602964) (lf 48934106603593) (lf 48934106603593)) (lf 3309863))) (node (node (node (lf 1089541) (lf 3539315) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 1116987273641459756) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 1103496269055787046) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603338648727093284) (lf 6272613645666841002010) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 81605370723245044590002182) (lf 1026920779927552054) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 1080963973644025910) (lf 102815948431523) (lf 102815948431523)) (node (lf 99739700883462732043010058) (lf 7010501413119470108680) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773452463) (lf 8781442902787499622436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087049461892) (lf 810742494416699416) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466419) (lf 1080990361923141696) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 6789122472035066576908) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 999906876395864132) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682651) (lf 1035953265466703896) (lf 121506840682651) (lf 121506840682651)) (node (lf 136901614297269) (lf 139646433230938) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769369) (lf 7010501419716539875348) (lf 66526963769369) (lf 66526963769369)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 102263909990424) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 1026919677798383668) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 1103512765085892696) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498697) (lf 7969759136447480545306) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957261) (lf 116557561364544) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 9371846811632964010042) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 792708308187611144) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 8191147093527231856678) (lf 2007267) (lf 2007267))) (node (node (lf 117659959222418) (lf 102258876825624) (lf 117659959222418) (lf 117659959222418)) (node (lf 1387139475112869908) (lf 109957605965896) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531272257522515988) (lf 8191120057635816423436) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195157)) (node (node (lf 8117414157133615939724) (lf 9371756723147742019612) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 855787295844221098) (lf 9372026978707803340900) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558297154224275482) (lf 792714905257377812) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3342661))) (node (node (node (lf 13422952585) (lf 819740903416971292) (lf 13422952585) (lf 13422952585)) (node (lf 126456052375714) (lf 1080962874132398132) (lf 126456052375714) (lf 126456052375714)) (node (lf 15503909065) (lf 6789068426640514777096) (lf 15503909065) (lf 15503909065)) (node (lf 7584161865) (lf 738678306798600224) (lf 7584161865) (lf 7584161865))) (node (node (lf 14027202705) (lf 1026932874555457612) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 109957605818432) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 972852293282758664) (lf 7449862223) (lf 7449862223)) (node (lf 13872496543862660726840) (lf 936839988938145830) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 48929945329673) (lf 963880277192015896) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104730989123407855654) (lf 1117004865827766348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 5903633724897170210836) (lf 52232775720983) (lf 52232775720983)) (lf 3244315)) (node (node (lf 12819112095) (lf 8412616103305648078876) (lf 12819112095) (lf 12819112095)) (node (lf 34638576148527) (lf 1103496267310956556) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202699579599) (lf 7010456384819777716246) (lf 140202699579599) (lf 140202699579599)) (lf 3539285)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805821596) (lf 9150395803058917769260) (lf 10805821596) (lf 10805821596)) (node (lf 1597507) (lf 1103473179177041956) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 7231979443291280621590) (lf 15369789603) (lf 15369789603))) (node (node (lf 6346382602072256233604) (lf 1144008872681259052) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7046897713) (lf 1080963973643763766) (lf 7046897713) (lf 7046897713)) (node (lf 14564270277) (lf 6051252706886319079432) (lf 14564270277) (lf 14564270277)) (node (lf 17114734831) (lf 6494001601647080685604) (lf 17114734831) (lf 17114734831))) (node (node (lf 83417800140907063963435012) (lf 139646433230859) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7583703085) (lf 6443188288) (lf 7583703085) (lf 7583703085)) (node (lf 101553901350691461164236816) (lf 6272568601973985820684) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 991329) (lf 855785091249979448) (lf 991329) (lf 991329))) (node (node (lf 837756402512576650) (lf 1026938369496236056) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35737953558553) (lf 1117010363385856086) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526963769431) (lf 6272613642368306118676) (lf 66526963769431) (lf 66526963769431)) (lf 3162411))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 1026915279752134700) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 1103489673193881656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099004218327990436) (lf 7674566195271317061658) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695889) (lf 918836587893719098) (lf 1695889) (lf 1695889)) (node (lf 12550758563) (lf 900822184887844922) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 8781388844198808289288) (lf 13758980291) (lf 13758980291)) (node (lf 62129856716849) (lf 7674701308757696561188) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832447000599) (lf 819754091852234776) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 1144046255204073536) (lf 12282405043) (lf 12282405043)) (node (lf 6107586627) (lf 720652913172807692) (lf 6107586627) (lf 6107586627)) (node (lf 3195149) (lf 999913473465630800) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186381) (lf 1080990361923141656) (lf 103914386186381) (lf 103914386186381)) (node (lf 16644513972) (lf 1080989262411497568) (lf 16644513972) (lf 16644513972)) (node (lf 103972048137830297584074776) (lf 6494001592850987663380) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3506491))) (node (node (node (lf 73735) (lf 112159514787864) (lf 73735) (lf 73735)) (node (lf 1026919682161262724) (lf 900818887963639860) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 6051162634893771505672) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584161895) (lf 828747000811290650) (lf 7584161895) (lf 7584161895))) (node (node (lf 3288604689) (lf 6442975243) (lf 3288604689) (lf 3288604689)) (node (lf 103915460010125) (lf 963872580879171642) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 7674701293364533772296) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 7453313359374526644262) (lf 1859763) (lf 1859763))) (node (node (lf 13745439023113) (lf 109955995140120) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973740197) (lf 1117002666804510792) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530437) (lf 7010591487311040937996) (lf 119311307530437) (lf 119311307530437)) (lf 3162391)) (node (node (lf 2214846491) (lf 837755296893321244) (lf 2214846491) (lf 2214846491)) (node (lf 855786745484361882) (lf 1103489669972656136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832738461) (lf 7674701299961603538964) (lf 14832738461) (lf 14832738461)) (lf 3342667))) (node (node (node (lf 352267) (lf 900805696709787676) (lf 352267) (lf 352267)) (node (lf 3825524773) (lf 9371972909123995729972) (lf 3825524773) (lf 3825524773)) (node (lf 126458200129730) (lf 8191020976244990836744) (lf 126458200129730) (lf 126458200129730)) (node (lf 16040681643) (lf 747685506053357600) (lf 16040681643) (lf 16040681643))) (node (node (lf 1812127763) (lf 1144030862041055243) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 1144024264971190336) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 5682263784414951669772) (lf 16040730831) (lf 16040730831)) (node (lf 2007261) (lf 7453313361573549899818) (lf 2007261) (lf 2007261))) (node (node (lf 48932092846089) (lf 1117002666804314136) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107957911) (lf 9372026965513663807564) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384979) (lf 6789077440436839301140) (lf 14564384979) (lf 14564384979)) (lf 3375389)) (node (node (lf 14966579355) (lf 954848889352650780) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309487) (lf 1103464382010146836) (lf 105015911309487) (lf 105015911309487)) (node (lf 139652943757470) (lf 6789122477532624715798) (lf 139652943757470) (lf 139652943757470)) (lf 3211609))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 90117) (lf 90117)) (node (lf 35736342749213) (lf 9371909845535072895004) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200551833775) (lf 134700107366420) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018337) (lf 7010501420816051503126) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1663115) (lf 85768349646859) (lf 1663115) (lf 1663115)) (node (lf 7046832167) (lf 7896044233139708969014) (lf 7046832167) (lf 7046832167)) (node (lf 57729796874309) (lf 6493929528659879837704) (lf 57729796874309) (lf 57729796874309)) (node (lf 15168258218) (lf 828750299346173984) (lf 15168258218) (lf 15168258218))) (node (node (lf 10403111059) (lf 1080981567642140758) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 963886874261880896) (lf 11745452199) (lf 11745452199)) (node (lf 1958095) (lf 6493920523659648335884) (lf 1958095) (lf 1958095)) (node (lf 69826438225983) (lf 7231979457584931782704) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85231410240267290920763402) (lf 1026932871938015256) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 100617327796375) (lf 9371909876321398472788) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038163) (lf 5903651739295679725588) (lf 14967038163) (lf 14967038163)) (lf 3178785))) (node (node (node (lf 1204363) (lf 3539303) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 9371765739143089799212) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 1103492970386636836) (lf 15235326147) (lf 15235326147)) (node (lf 1859747) (lf 7674728322658879438870) (lf 1859747) (lf 1859747))) (node (node (lf 385041) (lf 954862086377865268) (lf 385041) (lf 385041)) (node (lf 10920940896786848186376) (lf 918834385984782390) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 119311039013061) (lf 7674566185375712411656) (lf 119311039013061) (lf 119311039013061)) (node (lf 132507192058031) (lf 747687705076613156) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626117) (lf 954848888546885656) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030833297) (lf 126450683084864) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 6272586616372495335436) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162371) (lf 8191327250706466537534) (lf 3162371) (lf 3162371))) (node (node (lf 18143888187405) (lf 136347495645208) (lf 18143888187405) (lf 18143888187405)) (node (lf 35737953542169) (lf 9371972927815693402198) (lf 35737953542169) (lf 35737953542169)) (node (lf 66526963769429) (lf 7674566191972782178324) (lf 66526963769429) (lf 66526963769429)) (lf 3309873))) (node (node (node (lf 9463472261) (lf 85763786211335) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 8412535051706494795828) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 1103489673596534846) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911075) (lf 7453232287984164061210) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695903) (lf 102263910301754) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 102261024358458) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 8191102041038283653128) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124760752) (lf 936838889426518052) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 84023517546408279781031942) (lf 1116991671687872536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 7896161336625625464904) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 6789149493632830849036) (lf 14430134467) (lf 14430134467)) (lf 3162383)) (node (node (lf 103914654638221) (lf 7527046286976412385308) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414164371814563866) (lf 1144040757645852768) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136903762026697) (lf 6494019607249497178132) (lf 136903762026697) (lf 136903762026697)) (lf 3309887))) (node (node (node (lf 4899151881) (lf 9328918552) (lf 4899151881) (lf 4899151881)) (node (lf 6912598055) (lf 8855392017465150701620) (lf 6912598055) (lf 6912598055)) (node (lf 8412634141899923931268) (lf 7674476113383164837896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 936833391868379162) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879456909) (lf 136347495432203) (lf 11879456909) (lf 11879456909)) (node (lf 846773498580074636) (lf 1116994970223116346) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989720716) (lf 8191237149027105013768) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007253) (lf 8781478932684030279718) (lf 2007253) (lf 2007253))) (node (node (lf 48930482233367) (lf 125351036977176) (lf 48930482233367) (lf 48930482233367)) (node (lf 103915996881045) (lf 8855473093253559795784) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 7674755338759085572108) (lf 119311307415701) (lf 119311307415701)) (lf 3326231)) (node (node (lf 4228112411) (lf 85767947288604) (lf 4228112411) (lf 4228112411)) (node (lf 12685058205) (lf 1103469879031496716) (lf 12685058205) (lf 12685058205)) (node (lf 69825498701911) (lf 7674728321559367811092) (lf 69825498701911) (lf 69825498701911)) (lf 3260753)))) (node (node (node (node (lf 155655) (lf 3162463) (lf 155655) (lf 155655)) (node (lf 53330676293657) (lf 1116978477548699676) (lf 53330676293657) (lf 53330676293657)) (node (lf 1144019321196298398) (lf 1103500666028621846) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6510223393) (lf 7010510428015306260502) (lf 6510223393) (lf 6510223393))) (node (node (lf 81000834017446539126980612) (lf 94562295316491) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825606693) (lf 900819985864589366) (lf 3825606693) (lf 3825606693)) (node (lf 57729259970569) (lf 675614717875765256) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438291503) (lf 8191237162221244547104) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161240211) (lf 139647305891930) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 1080980466318344256) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418185) (lf 7453151215494289850380) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114579134) (lf 7969930285327948841008) (lf 17114579134) (lf 17114579134))) (node (node (lf 87421711769747) (lf 116554675683352) (lf 87421711769747) (lf 87421711769747)) (node (lf 828762948696850582) (lf 1117009263874277460) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 999917878962176150) (lf 7010456383720266088468) (lf 999917878962176150) (lf 999917878962176150)) (lf 3326241))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 94564442964012) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 134701181108260) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339044) (lf 8781623039076013375510) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 385055) (lf 100064886784054) (lf 385055) (lf 385055)) (node (lf 10994520702000933650442) (lf 9371909859828724056118) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 972891882211803272) (lf 6272631650169745866760) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 17114718415) (lf 7010555471708161441828) (lf 17114718415) (lf 17114718415))) (node (node (lf 810733704834072708) (lf 1080949679992307736) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1080961229026328720) (lf 1080989262411497536) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1080978823360118928) (lf 7969687071156861091852) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3547567) (lf 909834883848290372) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397525) (lf 131948912312344) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362543129) (lf 126450683084890) (lf 4362543129) (lf 4362543129)) (node (lf 66526426865689) (lf 6125057704176870785044) (lf 66526426865689) (lf 66526426865689)) (lf 3473717))) (node (node (node (lf 10000375941) (lf 98965375057944) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 954862082686713908) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 1103496271069052996) (lf 117111747322053) (lf 117111747322053)) (node (lf 130857387704486) (lf 7231889373497756303386) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1140957193) (lf 112155286831115) (lf 1140957193) (lf 1140957193)) (node (lf 1351104630041640972) (lf 1116994970222854202) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724082885) (lf 7010555456314998652936) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 6789194543922755797030) (lf 811091) (lf 811091))) (node (node (lf 118209782210711) (lf 100062001020952) (lf 118209782210711) (lf 118209782210711)) (node (lf 6863008549520194945170) (lf 963880277460566088) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972369429) (lf 7010528436916257636364) (lf 48933972369429) (lf 48933972369429)) (lf 3293455)) (node (node (lf 6936696433977169445004) (lf 810733701276532764) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105015911276699) (lf 8855473108646722584676) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354006221000) (lf 7010555462912068419604) (lf 136354006221000) (lf 136354006221000)) (lf 3195205))) (node (node (node (lf 109960827576452) (lf 774704907143184412) (lf 109960827576452) (lf 109960827576452)) (node (lf 127005875364007) (lf 9371909858729212428340) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052547) (lf 6051198663690790535176) (lf 14430052547) (lf 14430052547)) (node (lf 7047258185) (lf 6493992592248802672672) (lf 7047258185) (lf 7047258185))) (node (node (lf 14026940553) (lf 109957605818375) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 954873077803057216) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 7969930263337716285448) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 855775195645329446) (lf 7986798647) (lf 7986798647))) (node (node (lf 31338296188949) (lf 139646432968728) (lf 31338296188949) (lf 31338296188949)) (node (lf 9002857885867424645268) (lf 8412670172889455689804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 8781559983183671934988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3522841)) (node (node (lf 6375858207) (lf 1116978477548437532) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956091) (lf 1103483073171226636) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364418639) (lf 936830093333495828) (lf 69825364418639) (lf 69825364418639)) (lf 3424597)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 87046201075363972919787536) (lf 6715425585324827770924) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356228129) (lf 1103483074513403936) (lf 35738356228129) (lf 35738356228129)) (node (lf 15504023779) (lf 8191147084731138834454) (lf 15504023779) (lf 15504023779))) (node (node (lf 112710479093893) (lf 94567328907308) (lf 112710479093893) (lf 112710479093893)) (node (lf 7046897701) (lf 100062001102902) (lf 7046897701) (lf 7046897701)) (node (lf 57730333745161) (lf 7453178234893030866952) (lf 57730333745161) (lf 57730333745161)) (node (lf 110621361578709332299202606) (lf 936836690403262496) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46731190542357) (lf 136347495694343) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362477615) (lf 1080981565829988416) (lf 4362477615) (lf 4362477615)) (node (lf 101553901283135817486237712) (lf 666609717644263436) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1040481) (lf 7674701319752812838968) (lf 1040481) (lf 1040481))) (node (node (lf 711654513434574986) (lf 1144030862041055256) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35737953558581) (lf 9150621005030519259220) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882133) (lf 693635713455046676) (lf 66526426882133) (lf 66526426882133)) (lf 3408169))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 1144008871808335916) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 1103483075587145776) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 6789122479731647971354) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187979) (lf 1080963975456096310) (lf 1187979) (lf 1187979)) (node (lf 11611234467) (lf 1144014369366736950) (lf 11611234467) (lf 11611234467)) (node (lf 12175202411205714526218) (lf 7674584199774221926408) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1974385) (lf 7010591500505180471332) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957683957892) (lf 94562295316504) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691421747) (lf 1117019159478976576) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 7010483400919983849484) (lf 5839167571) (lf 5839167571)) (node (lf 3260681) (lf 936859780147445834) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 1080989262411497496) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416630964) (lf 1144039658134208602) (lf 12416630964) (lf 12416630964)) (node (lf 66526426767385) (lf 7453223277486374420500) (lf 66526426767385) (lf 66526426767385)) (lf 3408183))) (node (node (node (lf 13221666949) (lf 4295163911) (lf 13221666949) (lf 13221666949)) (node (lf 810742502000967812) (lf 1080962874132135988) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 5460866824533992112136) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274597) (lf 8191120065332397817882) (lf 7047274597) (lf 7047274597))) (node (node (lf 2214731785) (lf 117653516058635) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 9371864826031473524794) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 8781442887394336833544) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 792724800862027814) (lf 2007251) (lf 2007251))) (node (node (lf 117659959279767) (lf 102261024309272) (lf 117659959279767) (lf 117659959279767)) (node (lf 11363446580124630417428) (lf 1144024264971337800) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531270608053633044) (lf 8781415867995595816972) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227925)) (node (node (lf 8117414155484147122316) (lf 6863008536317934354460) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855787295844221082) (lf 9150666050922397696102) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558295504352788506) (lf 7010591491709087449108) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408201))) (node (node (node (lf 1138699) (lf 837755301926486044) (lf 1138699) (lf 1138699)) (node (lf 126456052433063) (lf 1116991671688233012) (lf 126456052433063) (lf 126456052433063)) (node (lf 15503909059) (lf 7010429355525432049672) (lf 15503909059) (lf 15503909059)) (node (lf 8121032777) (lf 6494001599448057430048) (lf 8121032777) (lf 8121032777))) (node (node (lf 1204243) (lf 963886877818667092) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 1026930672914726976) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 999873891047030792) (lf 14027448523) (lf 14027448523)) (node (lf 16712106200) (lf 972868785957175334) (lf 16712106200) (lf 16712106200))) (node (node (lf 48932092846101) (lf 109957203165208) (lf 48932092846101) (lf 48932092846101)) (node (lf 93696104730989123407855638) (lf 1144026463994642508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856315822162) (lf 6051207677487115059220) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3277083)) (node (node (lf 14966595743) (lf 9150485866255372320796) (lf 14966595743) (lf 14966595743)) (node (lf 69823216705591) (lf 1103500665357533196) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699579551) (lf 7453178242589612261398) (lf 140202699579551) (lf 140202699579551)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 1138821) (lf 1138821)) (node (lf 88521290514576) (lf 9371756731943835041836) (lf 88521290514576) (lf 88521290514576)) (node (lf 5033730115) (lf 1103475378200330276) (lf 5033730115) (lf 5033730115)) (node (lf 1892579) (lf 7969849206241004863510) (lf 1892579) (lf 1892579))) (node (node (lf 7526974222789667537028) (lf 98960341893131) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7046832137) (lf 1116992771199598646) (lf 7046832137) (lf 7046832137)) (node (lf 13490495625) (lf 6125039683181291503624) (lf 13490495625) (lf 13490495625)) (node (lf 16175194319) (lf 6789149506826970382372) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980732527781374738436) (lf 139647305891936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446957) (lf 131948912263232) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858317001) (lf 7231799293808627335180) (lf 114912858317001) (lf 114912858317001)) (node (lf 991297) (lf 882806689014251576) (lf 991297) (lf 991297))) (node (node (lf 1286173) (lf 1080981565829988376) (lf 1286173) (lf 1286173)) (node (lf 66524816023607) (lf 1026938369496318038) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348761) (lf 6493974571253223391252) (lf 53332287348761) (lf 53332287348761)) (lf 3195179))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 1080958476085887020) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1103496270263746616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134155788124324) (lf 7969714100451206758426) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1302667) (lf 954865381221548043) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 918836583665762362) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 6494001586253917896712) (lf 13893198019) (lf 13893198019)) (node (lf 62129454063665) (lf 7969849213937586257956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84022336846697872777953286) (lf 98960341893144) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 1144050653250650176) (lf 12550840499) (lf 12550840499)) (node (lf 6107586579) (lf 6272631652368769122316) (lf 6107586579) (lf 6107586579)) (node (lf 3244301) (lf 999917871512141912) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 1117019159478976536) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531963) (lf 1117018059967332448) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297449857048) (lf 6789149498030877360148) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3522875))) (node (node (node (lf 188423) (lf 116553869885451) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 8412616116499787612212) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 6272523563778688778248) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755017) (lf 8191210137324945391642) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436088337) (lf 9328918592) (lf 5436088337) (lf 5436088337)) (node (lf 846773498580123812) (lf 9371909862027747311674) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769924) (lf 8191210127429340741640) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1728691) (lf 7674674288259443916838) (lf 1728691) (lf 1728691))) (node (node (lf 31337759301653) (lf 116553870213144) (lf 31337759301653) (lf 31337759301653)) (node (lf 101716973740181) (lf 1144024264971386952) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530389) (lf 828739304229896204) (lf 119311307530389) (lf 119311307530389)) (lf 3211543)) (node (node (lf 2214846487) (lf 837755299040804892) (lf 2214846487) (lf 2214846487)) (node (lf 12685107381) (lf 1103496267042521096) (lf 12685107381) (lf 12685107381)) (node (lf 121510263619740) (lf 7969849205141493235732) (lf 121510263619740) (lf 121510263619740)) (lf 3457357))) (node (node (node (lf 614411) (lf 918820095219302428) (lf 614411) (lf 614411)) (node (lf 2617548809) (lf 9150620987438333214772) (lf 2617548809) (lf 2617548809)) (node (lf 126458200178888) (lf 666607518621007880) (lf 126458200178888) (lf 126458200178888)) (node (lf 15235375275) (lf 6789167519026456641568) (lf 15235375275) (lf 15235375275))) (node (node (lf 10134659219) (lf 117657073041494) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 954875276826345536) (lf 11879702699) (lf 11879702699)) (node (lf 1695947) (lf 5903624713299868942348) (lf 1695947) (lf 1695947)) (node (lf 2007229) (lf 7674674290458467172394) (lf 2007229) (lf 2007229))) (node (node (lf 84628054252200188107210772) (lf 1144024264971190296) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 105015777091751) (lf 963886874932985940) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 7010438369321756573716) (lf 119311441748119) (lf 119311441748119)) (lf 3440925)) (node (node (lf 12819095703) (lf 8855392004271011168284) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309471) (lf 1103472078591655956) (lf 105015911309471) (lf 105015911309471)) (node (lf 139652943691934) (lf 7010483406417541988374) (lf 139652943691934) (lf 139652943691934)) (lf 3227993))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 85768350154780) (lf 35736342732825) (lf 35736342732825)) (node (lf 140200551833759) (lf 1103472078725873686) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332689952801) (lf 738672809240461334) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1155085) (lf 85771235885084) (lf 1155085) (lf 1155085)) (node (lf 3825524745) (lf 837769592691966006) (lf 3825524745) (lf 3825524745)) (node (lf 44535120437257) (lf 6789077433839769534472) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857051963562) (lf 7231979448788838760480) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12013723795) (lf 1144031961552699403) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 116554675683392) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 6789068428839538032652) (lf 16040845519) (lf 16040845519)) (node (lf 140203773386943) (lf 7674701315354766327856) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85232590831888008332066826) (lf 1080976068271767576) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642742935) (lf 116554675732564) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631447) (lf 6125012668180596998164) (lf 122609976631447) (lf 122609976631447)) (lf 3211553))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 837764092986343468) (lf 2886000675) (lf 2886000675)) (node (lf 1663171) (lf 1103496268921569316) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 7674755344256643710998) (lf 1876069) (lf 1876069))) (node (node (lf 253963) (lf 98962086723595) (lf 253963) (lf 253963)) (node (lf 90067113590792198824411146) (lf 9371864823832450269238) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 8191075019440519381000) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735759) (lf 6789167521225479897124) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525670533) (lf 963856087935844376) (lf 117108525670533) (lf 117108525670533)) (node (lf 97318457409680) (lf 131948912312384) (lf 97318457409680) (lf 97318457409680)) (node (lf 132505178546321) (lf 6789095450437302304780) (lf 132505178546321) (lf 132505178546321)) (node (lf 3318163) (lf 972881980096708670) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305635348) (lf 139646433181720) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 66524816023605) (lf 9150666042126304673878) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287332377) (lf 7969714097152671875092) (lf 53332287332377) (lf 53332287332377)) (lf 3375413))) (node (node (node (lf 10000343173) (lf 85771235328024) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499043) (lf 837768491032854580) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 1103500668712976446) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 6494019610548032061466) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695919) (lf 1026922978950807610) (lf 1695919) (lf 1695919)) (node (lf 26941055082509) (lf 1026922976333267002) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 747672311913824264) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124760752) (lf 999889284209819684) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 100615985488019) (lf 1144013269854748696) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388627) (lf 954873078608461896) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 7453232280287582666764) (lf 14430134419) (lf 14430134419)) (lf 3211535)) (node (node (lf 121506840682637) (lf 7822194192156302082076) (lf 121506840682637) (lf 121506840682637)) (node (lf 1414162721943142426) (lf 1117024657037197408) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1117012018962530504) (lf 6789167512429386874900) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 131948911722507) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6912663591) (lf 9150539922645040398388) (lf 6912663591) (lf 6912663591)) (node (lf 8412670170696942895236) (lf 5534689829625983565832) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584161893) (lf 8191327230915257237530) (lf 7584161893) (lf 7584161893))) (node (node (lf 14026940557) (lf 136348770959424) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 1144016568389992506) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 882780300735184904) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 7674701309857208188966) (lf 2007221) (lf 2007221))) (node (node (lf 31337759301641) (lf 126450682822680) (lf 31337759301641) (lf 31337759301641)) (node (lf 9002857885867424759972) (lf 9150620998433449492552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 7969903243938975268876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3408153)) (node (node (lf 6375596059) (lf 85768349941788) (lf 6375596059) (lf 6375596059)) (node (lf 12684992669) (lf 1103472078054785036) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701855) (lf 7674755343157132083220) (lf 69825498701855) (lf 69825498701855)) (lf 3293521)))) (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 87045020344130017658339344) (lf 1144000075715575836) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1144019321196232862) (lf 1103472078994309146) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12986944728738332016672) (lf 7969741119849947774998) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 81000834017453136398098442) (lf 94567328645164) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288637449) (lf 918834384642506806) (lf 3288637449) (lf 3288637449)) (node (lf 57730333810761) (lf 5903651732698609958920) (lf 57730333810761) (lf 57730333810761)) (node (lf 13503584177088541540430) (lf 7674755349754201849888) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 7748434236364146507923) (lf 125351037239307) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 1117009263874179136) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192781) (lf 7674512144379207122956) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203706269886) (lf 936845486496284720) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 102815008792731) (lf 1026937269984591896) (lf 102815008792731) (lf 102815008792731)) (node (lf 855785096552431766) (lf 1144030862041153620) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1777753) (lf 7453178241490100633620) (lf 1777753) (lf 1777753)) (lf 3227943))) (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 1026915279751872556) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 1103512761596231716) (lf 15235375299) (lf 15235375299)) (node (lf 13134550210374361710628) (lf 999881587628425238) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 647199) (lf 100062001020939) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 1026920777310273590) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 6493992579054663139336) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 7674638258362913259556) (lf 17114718383) (lf 17114718383))) (node (node (lf 954848892909928580) (lf 1116978477548142616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 131953275027600) (lf 1117018059967332416) (lf 131953275027600) (lf 131953275027600)) (node (lf 1080978823360086160) (lf 6125039685380314759180) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3178761) (lf 8191291225207982391364) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397517) (lf 136347495694360) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120705081) (lf 131948912312410) (lf 8120705081) (lf 8120705081)) (node (lf 66526963769417) (lf 6272631656766815633428) (lf 66526963769417) (lf 66526963769417)) (lf 3506485))) (node (node (node (lf 11074117765) (lf 100059182202891) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 98962086821940) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 134703328591940) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243941) (lf 7453250302382673575962) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731789) (lf 112159514787904) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 1144016568389730362) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 7674638242969750470664) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 7010555472807673069606) (lf 811059) (lf 811059))) (node (node (lf 100066162565266) (lf 1116992771199516696) (lf 100066162565266) (lf 100066162565266)) (node (lf 1482805) (lf 963880277863219272) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 7453250294686092181516) (lf 48933972254741) (lf 48933972254741)) (lf 3326223)) (node (node (lf 8117288054694580748428) (lf 8855247889082935050268) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105015911211163) (lf 9150621013826612281444) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354006204616) (lf 7453277320681902964756) (lf 136354006204616) (lf 136354006204616)) (lf 3227973))) (node (node (node (lf 109960827576452) (lf 810733698323546123) (lf 109960827576452) (lf 109960827576452)) (node (lf 100067236438178) (lf 98962489688116) (lf 100067236438178) (lf 100067236438178)) (node (lf 15503794371) (lf 6124985639985762959368) (lf 15503794371) (lf 15503794371)) (node (lf 66528037642313) (lf 6789140497428692369440) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879587985) (lf 109957605818379) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 963880277192015936) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 8191291192222633558024) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 882796793409601574) (lf 7986667575) (lf 7986667575))) (node (node (lf 48930482233365) (lf 918844280247222296) (lf 48930482233365) (lf 48930482233365)) (node (lf 1499191) (lf 963882476886474828) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 8191327223218675843084) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162395)) (node (node (lf 10805829787) (lf 1144000075715313692) (lf 10805829787) (lf 10805829787)) (node (lf 35738356211759) (lf 1103489670241091596) (lf 35738356211759) (lf 35738356211759)) (node (lf 105784551419033653416149022) (lf 999880488116797460) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473749)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 88521290514576) (lf 810742495222071340) (lf 88521290514576) (lf 88521290514576)) (node (lf 35738356162593) (lf 1103489671583268896) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876195) (lf 792716004769005590) (lf 1876195) (lf 1876195))) (node (node (lf 112711552835717) (lf 1026915282369413164) (lf 112711552835717) (lf 112711552835717)) (node (lf 7046733833) (lf 1026920777310011446) (lf 7046733833) (lf 7046733833)) (node (lf 99135754527527676485861384) (lf 7674539163777948139528) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13503584176538181550126) (lf 972865487422292000) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 46732801155093) (lf 136347495694347) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446959) (lf 1117010363385823296) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298487312) (lf 8781316788803793485836) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1040449) (lf 7969849224932702535736) (lf 1040449) (lf 1040449))) (node (node (lf 837756402579759242) (lf 117653784674328) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 3825655861) (lf 9150666041026793046100) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603545) (lf 6051252713483388846100) (lf 48934106603545) (lf 48934106603545)) (lf 3457321))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 918828888426643500) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 1103486374122078256) (lf 55531042054213) (lf 55531042054213)) (node (lf 134155788370116) (lf 7010483408616565243930) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1302673) (lf 102258876825611) (lf 1302673) (lf 1302673)) (node (lf 12550774955) (lf 9371972910223507357750) (lf 12550774955) (lf 12550774955)) (node (lf 12175256455500821782538) (lf 8191093033839028895752) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 62129856913489) (lf 828752498369429540) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087519248516) (lf 1026915279751708696) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3959857203) (lf 1144040757645852736) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 7453205258689818394636) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 972891875701358672) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 1117018059967332376) (lf 103914386186389) (lf 103914386186389)) (node (lf 136351858475188) (lf 1144050653250650202) (lf 136351858475188) (lf 136351858475188)) (node (lf 103971162662587912732344344) (lf 7674584206371291693076) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3522871))) (node (node (node (lf 13221798021) (lf 4295163915) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682631049378) (lf 1116991671687970868) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907571875973) (lf 5682227753418909384712) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642343) (lf 7453277323980437848090) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473609) (lf 117657073008704) (lf 3288473609) (lf 3288473609)) (node (lf 103915728511141) (lf 954865382027067450) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 828737105206640648) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 7010591501604692099110) (lf 2007219) (lf 2007219))) (node (node (lf 963870386419851410) (lf 1116994970222805016) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1387137825643986964) (lf 1026930672914923592) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522401300) (lf 7010555458514021908492) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3277077)) (node (node (lf 8117414157133615890572) (lf 819740898383806492) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 855787295844155546) (lf 9372063014101892137072) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832804045) (lf 828743702276407316) (lf 14832804045) (lf 14832804045)) (lf 3162443))) (node (node (node (lf 106507) (lf 85766202163211) (lf 106507) (lf 106507)) (node (lf 1035927981531652258) (lf 1144013269855109172) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117661570236610) (lf 7453151213295266594824) (lf 117661570236610) (lf 117661570236610)) (node (lf 16040878283) (lf 6789149504627947126816) (lf 16040878283) (lf 16040878283))) (node (node (lf 1543675923) (lf 116554273030155) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 1080973869248479296) (lf 4228243495) (lf 4228243495)) (node (lf 1712335) (lf 1071931485487693832) (lf 1712335) (lf 1712335)) (node (lf 16712106168) (lf 999890383721447462) (lf 16712106168) (lf 16712106168))) (node (node (lf 31338296188937) (lf 109957605818392) (lf 31338296188937) (lf 31338296188937)) (node (lf 105015777091763) (lf 9150611993433217990732) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104419557713788950) (lf 6272568606372032331796) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3293467)) (node (node (lf 10671579287) (lf 918820092333621276) (lf 10671579287) (lf 10671579287)) (node (lf 96111964126363120197550110) (lf 1103503963892465676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 139652943757518) (lf 8191048005539336503318) (lf 139652943757518) (lf 139652943757518)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (node (lf 10805821584) (lf 6863008545114027376684) (lf 10805821584) (lf 10805821584)) (node (lf 1614019) (lf 1103483074781839396) (lf 1614019) (lf 1614019)) (node (lf 15504007363) (lf 8191210135125922136086) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046280383705464964) (lf 98965375156276) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7046897673) (lf 1144014369366474806) (lf 7046897673) (lf 7046897673)) (node (lf 14564335817) (lf 6493974564656153624584) (lf 14564335817) (lf 14564335817)) (node (lf 16175194287) (lf 7010510435711887654948) (lf 16175194287) (lf 16175194287))) (node (node (lf 83418980840614172431630340) (lf 774704900767711256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7583834161) (lf 136347495645248) (lf 7583834161) (lf 7583834161)) (node (lf 132505178595533) (lf 7453160222693544607756) (lf 132505178595533) (lf 132505178595533)) (node (lf 925793) (lf 882809987549134910) (lf 925793) (lf 925793))) (node (node (lf 18143888236565) (lf 1117010363385823256) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825655833) (lf 1080981565830070358) (lf 3825655833) (lf 3825655833)) (node (lf 48934106505241) (lf 6789122476433113088020) (lf 48934106505241) (lf 48934106505241)) (lf 3309867))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 3557138469) (lf 9150611975841031946284) (lf 3557138469) (lf 3557138469)) (node (lf 97926681115941660810297348) (lf 1103500668310323256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 7453223280784909303834) (lf 1892455) (lf 1892455))) (node (node (lf 1433739) (lf 963872580610506763) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 954865381221597242) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 6789149491433807593480) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507191877809) (lf 8191210142822503530532) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517438318590189256710) (lf 98962489376792) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 8412634141893413404744) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 7010501415318493364236) (lf 14430150867) (lf 14430150867)) (node (lf 3260685) (lf 8781650096957661364312) (lf 3260685) (lf 3260685))) (node (node (lf 88521223348365) (lf 1117024657037197336) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576050203) (lf 1144039658134208608) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441764553) (lf 7010510426915794632724) (lf 119311441764553) (lf 119311441764553)) (lf 3162431))) (node (node (node (lf 319495) (lf 116557561364504) (lf 319495) (lf 319495)) (node (lf 1026919682631049348) (lf 9150485879449511854132) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377182341) (lf 6493884492663606050824) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032807) (lf 7674728324857902694426) (lf 8121032807) (lf 8121032807))) (node (node (lf 5436219409) (lf 126450682822667) (lf 5436219409) (lf 5436219409)) (node (lf 792728653582860428) (lf 102261024571450) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 936861435992506508) (lf 855758702970912776) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 134155586912434) (lf 7969822193439333613606) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 48929945346069) (lf 117653516058648) (lf 48929945346069) (lf 48929945346069)) (node (lf 103916265447589) (lf 8486529204579442917448) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 7453340366678639755276) (lf 117112149942421) (lf 117112149942421)) (lf 3227927)) (node (node (lf 4228128799) (lf 9371783744745506291740) (lf 4228128799) (lf 4228128799)) (node (lf 12685107373) (lf 134699302060040) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 8191210134026410508308) (lf 1826911) (lf 1826911)) (lf 3178833))) (node (node (node (lf 1155211) (lf 954848892238331932) (lf 1155211) (lf 1155211)) (node (lf 7046750245) (lf 7379535399074901999670) (lf 7046750245) (lf 7046750245)) (node (lf 126458200178882) (lf 5903633718300100444168) (lf 126458200178882) (lf 126458200178882)) (node (lf 15973761226) (lf 7010555469509138186272) (lf 15973761226) (lf 15973761226))) (node (node (lf 10403094675) (lf 117654187327495) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 112156629106752) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 6051198665889813790732) (lf 14966972619) (lf 14966972619)) (node (lf 1810621) (lf 8191183124523274141738) (lf 1810621) (lf 1810621))) (node (node (lf 84628054252200188107194376) (lf 954875276826345496) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015777091735) (lf 8412679184486756958292) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967054551) (lf 7453160227091591118868) (lf 14967054551) (lf 14967054551)) (lf 3473693)) (node (node (lf 14966579351) (lf 9150539909450900865052) (lf 14966579351) (lf 14966579351)) (node (lf 140200551866551) (lf 1103483073708097556) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144036915261587614) (lf 7674566193072293806102) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3277145))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 286725) (lf 286725)) (node (lf 53328528777241) (lf 1026906483659112476) (lf 53328528777241) (lf 53328528777241)) (node (lf 860289795624386718) (lf 1103483073842315286) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338081) (lf 6494001593950499291158) (lf 6510338081) (lf 6510338081))) (node (node (lf 80999653353768227677749252) (lf 1026906486276390940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046897703) (lf 8412553067204515938358) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745221) (lf 7010438362724686807048) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 8191210140623480274976) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 6443188235) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 1026937269984591936) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 7010429357724455305228) (lf 1712209) (lf 1712209)) (node (lf 17114710238) (lf 7969849220534656024624) (lf 17114710238) (lf 17114710238))) (node (node (lf 85232590957989897477251082) (lf 1117004865827602456) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855785096552530086) (lf 1026937269984690260) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14430134423) (lf 6272586620770541846548) (lf 14430134423) (lf 14430134423)) (lf 3244321))) (node (node (node (lf 1597579) (lf 3309935) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 9371783753541599313964) (lf 11208532131) (lf 11208532131)) (node (lf 1728707) (lf 1103500666968145956) (lf 1728707) (lf 1728707)) (node (lf 57731139018789) (lf 936831192845123606) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385035) (lf 98965375418420) (lf 385035) (lf 385035)) (node (lf 10994466657705893576714) (lf 9371900852629469298742) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119310502109321) (lf 720650714149552136) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203907735727) (lf 7010528450110397169700) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136348821) (lf 85768349646872) (lf 117110136348821) (lf 117110136348821)) (node (lf 131953275027628) (lf 136347495694400) (lf 131953275027628) (lf 131953275027628)) (node (lf 1080978823360118984) (lf 7010456379322219577356) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3350935) (lf 999903577860980798) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305635340) (lf 125351037239320) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 3825639449) (lf 9372062999808240975958) (lf 3825639449) (lf 3825639449)) (node (lf 66526426865737) (lf 8191075026037589147668) (lf 66526426865737) (lf 66526426865737)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 94560952975371) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 837768493180338228) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 134702925938750) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007335) (lf 6789167515727921758234) (lf 15504007335) (lf 15504007335))) (node (node (lf 927837191354318986) (lf 1080966174479351866) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11068262641749675245580) (lf 1035930175722225722) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388872717) (lf 6494019600652427411464) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174940336) (lf 1071946878650482724) (lf 16174940336) (lf 16174940336))) (node (node (lf 118208171532435) (lf 837769590141796376) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824099) (lf 8412670170690432434248) (lf 12550824099) (lf 12550824099)) (node (lf 963886882651390098) (lf 6494019602851450667020) (lf 963886882651390098) (lf 963886882651390098)) (lf 3244303)) (node (node (lf 103914386137229) (lf 9371720694350722990108) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399583387) (lf 1144046255204073568) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311374647496) (lf 7453250299084138692628) (lf 119311374647496) (lf 119311374647496)) (lf 3547567))) (node (node (node (lf 110510650499205) (lf 131950724382744) (lf 110510650499205) (lf 110510650499205)) (node (lf 88859811120685952352403462) (lf 9371900851529957670964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 5682263782215928414216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738633) (lf 999883786651680794) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715081) (lf 139646432968715) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 9371972912422530613306) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 7674755336560062316552) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 7969849215037097885734) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945346057) (lf 131948912050200) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857885867424759956) (lf 9150666034429723279432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 8191264172823892541452) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3424537)) (node (node (lf 4228112407) (lf 1026906483658850332) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 1103473177566429196) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 7969930269934786052116) (lf 52232909938767) (lf 52232909938767)) (lf 3342673)))) (node (node (node (node (lf 155659) (lf 3342687) (lf 155659) (lf 155659)) (node (lf 87046200935750735069642768) (lf 9150611967044938924060) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1144019320927797406) (lf 1103489671180615706) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1859683) (lf 747680008495218710) (lf 1859683) (lf 1859683))) (node (node (lf 95118293082253) (lf 900814492802809900) (lf 95118293082253) (lf 95118293082253)) (node (lf 7046832165) (lf 954863182198341686) (lf 7046832165) (lf 7046832165)) (node (lf 48933703852041) (lf 6272586614173472079880) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503521126143398363182) (lf 7969930276531855818784) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1220629) (lf 126450683084811) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 1144030862041055296) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 7969660049559096819724) (lf 62128917192777) (lf 62128917192777)) (node (lf 1040505) (lf 8191327243009885143088) (lf 1040505) (lf 1040505))) (node (node (lf 102814874558611) (lf 1080980466318344216) (lf 102814874558611) (lf 102814874558611)) (node (lf 855784546461073558) (lf 8486529211176512684116) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348821) (lf 7674539170375017906196) (lf 53332287348821) (lf 53332287348821)) (lf 3260711))) (node (node (node (lf 873787397950750852) (lf 3391859) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11476983971) (lf 1080958476085624876) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1103483074916057126) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 6125039693076896153626) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647215) (lf 100064887046198) (lf 647215) (lf 647215)) (node (lf 11745468587) (lf 1035927976699232310) (lf 11745468587) (lf 11745468587)) (node (lf 50033081294923) (lf 6789140484234552836104) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203773452495) (lf 792723701350400036) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954862087519248530) (lf 1144000075715018776) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 131953275011216) (lf 1144039658134208576) (lf 131953275011216) (lf 131953275011216)) (node (lf 1080978823225868432) (lf 6272613637970259607564) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3211529) (lf 8191327254005001420868) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638235) (lf 139646433230872) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639513) (lf 136347495694426) (lf 8120639513) (lf 8120639513)) (node (lf 53332287234073) (lf 6493992585651732906004) (lf 53332287234073) (lf 53332287234073)) (lf 3522869))) (node (node (node (lf 13221601413) (lf 100064886702104) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 98962489475124) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342661) (lf 134704133898320) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500755045) (lf 7674611231267590848538) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 116553870213131) (lf 3288473613) (lf 3288473613)) (node (lf 103915728511147) (lf 900822186498523194) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849541) (lf 8191147077034557440008) (lf 121509793849541) (lf 121509793849541)) (node (lf 1666396739890462770) (lf 7674638259462424887334) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117658348609682) (lf 1144014369366392856) (lf 117658348609682) (lf 117658348609682)) (node (lf 1387139475112869924) (lf 9371909869724328706120) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522516036) (lf 7674611223571009454092) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3178773)) (node (node (lf 8117414157133615939732) (lf 9150395794262824747036) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 102816351084699) (lf 9150666049822886068324) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 7674638249566820237332) (lf 52232909840411) (lf 52232909840411)) (lf 3260741))) (node (node (node (lf 13422895236) (lf 810733704162213916) (lf 13422895236) (lf 13422895236)) (node (lf 126455515504802) (lf 1026919677798645812) (lf 126455515504802) (lf 126455515504802)) (node (lf 15503843529) (lf 6493920521460625080328) (lf 15503843529) (lf 15503843529)) (node (lf 8121098345) (lf 8191093047033168429088) (lf 8121098345) (lf 8121098345))) (node (node (lf 14027071633) (lf 1080973871060746312) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 109957203165248) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 936823496263729160) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 7969930279830390702118) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 954873077803057176) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638307581975) (lf 9371909871923351961676) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 5682272796012252938260) (lf 1761367) (lf 1761367)) (lf 3195163)) (node (node (lf 10805829783) (lf 900805693824106524) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956087) (lf 1103492968776024076) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424395685918) (lf 5903651740395191353366) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 88521290514576) (lf 810742497369554988) (lf 88521290514576) (lf 88521290514576)) (node (lf 4362592289) (lf 1103496268653133856) (lf 4362592289) (lf 4362592289)) (node (lf 15369789635) (lf 7010591492808599076886) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552966797) (lf 1080958477897957420) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825606665) (lf 1035927976698970166) (lf 3825606665) (lf 3825606665)) (node (lf 14027399365) (lf 693629116385280008) (lf 14027399365) (lf 14027399365)) (node (lf 16175194343) (lf 999887085186564128) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801187861) (lf 136348770959456) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477613) (lf 1144031961552699456) (lf 4362477613) (lf 4362477613)) (node (lf 101553901350691461298454544) (lf 5682272791614206427148) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 991345) (lf 8191210153817619808312) (lf 991345) (lf 991345))) (node (node (lf 837755303000948874) (lf 117654187327512) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4362543159) (lf 1026938369496268886) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348809) (lf 6125039689778361270292) (lf 53332287348809) (lf 53332287348809)) (lf 3522857))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 9371909854331165917228) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 1103486374658949176) (lf 55531042086981) (lf 55531042086981)) (node (lf 134155788370084) (lf 7453205266386399789082) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1433745) (lf 102263910039610) (lf 1433745) (lf 1433745)) (node (lf 12550791339) (lf 9371981917422762115126) (lf 12550791339) (lf 12550791339)) (node (lf 12175256455500754599946) (lf 738665112659066888) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856913457) (lf 7231979450987862016036) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 1080958476085461016) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 1117024657037197376) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 7969714092754625363980) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 8781623070961850581072) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 1144039658134208536) (lf 121506572230805) (lf 121506572230805)) (node (lf 16644513974) (lf 1035953265466703968) (lf 16644513974) (lf 16644513974)) (node (lf 103972048106303450790821912) (lf 738671709728833556) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3359035))) (node (node (node (lf 7231862348606289805445) (lf 9328656408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 1144013269854847028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 5903588682303826657288) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243913) (lf 7453313352777456877594) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5435957257) (lf 6040322059) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 9371900854828492554298) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 7231979435594699227144) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 7231952430489609371686) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768341) (lf 1144016568389681176) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387139475112755220) (lf 1080973869248675912) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 121510599237843) (lf 7453277316283856453644) (lf 121510599237843) (lf 121510599237843)) (lf 3326229)) (node (node (lf 1302559) (lf 9371765730346996776988) (lf 1302559) (lf 1302559)) (node (lf 846779546229620890) (lf 1103483072902791176) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832803997) (lf 7231979442191768993812) (lf 14832803997) (lf 14832803997)) (lf 3195211))) (node (node (node (lf 221195) (lf 85771235622940) (lf 221195) (lf 221195)) (node (lf 3288653861) (lf 9150611980239078457396) (lf 3288653861) (lf 3288653861)) (node (lf 126457663258818) (lf 7674512142180183867400) (lf 126457663258818) (lf 126457663258818)) (node (lf 16040878251) (lf 7010510433512864399392) (lf 16040878251) (lf 16040878251))) (node (node (lf 1812111379) (lf 116557561462868) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 1117002666804314176) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 5534689831825006821388) (lf 14966989007) (lf 14966989007)) (node (lf 136905573990584) (lf 7010555475006696325162) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 48930482233353) (lf 1080973869248479256) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107957927) (lf 9150666036628746534988) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110882003) (lf 6493929535256949604372) (lf 122610110882003) (lf 122610110882003)) (lf 3326235)) (node (node (lf 12819095707) (lf 8855355975473992138780) (lf 12819095707) (lf 12819095707)) (node (lf 96114251522628260181950494) (lf 134699570495500) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122609909481630) (lf 6493974572352735019030) (lf 122609909481630) (lf 122609909481630)) (lf 3178841)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 10805805200) (lf 819749694476828716) (lf 10805805200) (lf 10805805200)) (node (lf 13624713411) (lf 1103486373316771876) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 855766399552307222) (lf 15504007331) (lf 15504007331))) (node (node (lf 139275) (lf 918833289358835764) (lf 139275) (lf 139275)) (node (lf 10920940896786848202788) (lf 900819987475267638) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 14027399305) (lf 6789122469836043321352) (lf 14027399305) (lf 14027399305)) (node (lf 140203907735783) (lf 7674593222366639472676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339626131) (lf 85766202163224) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494649641645491191824) (lf 139646433181760) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178595529) (lf 7674521151578461880332) (lf 132505178595529) (lf 132505178595529)) (node (lf 925761) (lf 8191291221909447508030) (lf 925761) (lf 925761))) (node (node (lf 18143888236557) (lf 1144031961552699416) (lf 18143888236557) (lf 18143888236557)) (node (lf 66524279136281) (lf 1117010363385905238) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882073) (lf 7010483405318030360596) (lf 66526426882073) (lf 66526426882073)) (lf 3457325))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 6778363941) (lf 9371972904725949218860) (lf 6778363941) (lf 6778363941)) (node (lf 97926681115943860034904068) (lf 1103503966845255736) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616103) (lf 6272640667264605274138) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695883) (lf 963872584167505978) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 963872580610555962) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 7010510420318724866056) (lf 1679437) (lf 1679437)) (node (lf 16175186128) (lf 855774096133701668) (lf 16175186128) (lf 16175186128))) (node (node (lf 84023517546404981246148614) (lf 1026919677798285336) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170899) (lf 9150503904843137646664) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 7453223273088327909388) (lf 14295916739) (lf 14295916739)) (lf 3293453)) (node (node (lf 103914654638229) (lf 1144046255204073496) (lf 103914654638229) (lf 103914654638229)) (node (lf 32439015923739) (lf 1080990361923141728) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762043093) (lf 7674593213570546450452) (lf 136903762043093) (lf 136903762043093)) (lf 3211583))) (node (node (node (lf 1122313) (lf 6442647559) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 8412634130898297126964) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 7231754255613330292744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274569) (lf 882790196339834906) (lf 7047274569) (lf 7047274569))) (node (node (lf 9731940489) (lf 131948912050187) (lf 9731940489) (lf 9731940489)) (node (lf 846773498580123788) (lf 1035930175722487866) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989769868) (lf 7453367386077380771848) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2040053) (lf 8191183122324250886182) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768329) (lf 6040322072) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916265447573) (lf 8855464086054305038408) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510599237829) (lf 855760901994168332) (lf 121510599237829) (lf 121510599237829)) (lf 3277079)) (node (node (lf 6375612447) (lf 954848888547180572) (lf 6375612447) (lf 6375612447)) (node (lf 12685107357) (lf 1103463281961631756) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034775) (lf 855765300040679444) (lf 53332690034775) (lf 53332690034775)) (lf 3211601))) (node (node (node (lf 1269899) (lf 963856091493089308) (lf 1269899) (lf 1269899)) (node (lf 3825606695) (lf 7527109351664846848054) (lf 3825606695) (lf 3825606695)) (node (lf 1646665) (lf 6051207670890045292552) (lf 1646665) (lf 1646665)) (node (lf 15973761194) (lf 792721502327144480) (lf 15973761194) (lf 15973761194))) (node (node (lf 12013707411) (lf 117654187327499) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 1026932871938015296) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 6124985642184786214924) (lf 16040714443) (lf 16040714443)) (node (lf 16376365244) (lf 7010591507102250238000) (lf 16376365244) (lf 16376365244))) (node (node (lf 1269787) (lf 963882476215304216) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 8855401042256591503444) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 7674521155976508391444) (lf 122610110881943) (lf 122610110881943)) (lf 3490077)) (node (node (lf 14966841503) (lf 9371900838335818137628) (lf 14966841503) (lf 14966841503)) (node (lf 140200551866543) (lf 1103489670777962516) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144036915261587614) (lf 7969714098252183502870) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3342681))))))
set_option maxRecDepth 524288 in
private def p27959 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20b43674fc581f2016c7e2507b83b241ea297c0810a5d3d2e0758f4a897b020c25e409d80fa027231bc6e10c6d0da637283688577020415d4f4181023d022b3c6e30acd026e03e809a813301f404c46358dc218d231dc6e10c7518e637086388adb1b8c2b645698dc615a22b2c6e30ac915ae371856a86cf1b941b3436b8dca0daa1b2c6e506c93cfe03f8f3e832701fc0c9419180fe06420cbc07f032d3de63728f789ee710947b94f5f808e3d7a565c04915950b6616c86fea1030c347fc507f82ee083a83ec1ef0f1d41ee03b80f7033a060a3cfc621005d0736415879e8397073437e81ca8de7170437947c18f82067c0ce8d0a8f8334d40d08da08bcf17a42f387c107ed1f0e40687c28fb31f143ec476d90721db283cc0f502ae04ea83bc71f042541d61708324a0e707bc0635071805a119a837cbb10e2a2c62836c22704ad41ae023806c80d7007c035506981ce0872833c1f304394196070821ca0c707bc10e47498a06031a058c749016141860218f629f07011c7c1505f81e2411a82ec0f120b713dc0635033803e01a27f0cfe10115274e4e983ef13b13eee24d806c8ebb010c7dd4755904a1d523a3c059016201643a388330eba40cc09d420d882a0832410c82f1041416607890568faf20ec3eb505781020bec06350558b02053a829c323018d414605c821c9f9f02c47e7813ca09f0bf4063504d890a1442825cff10425412605c80c50649411e27a80c6a08b02e41965043810613cc07880c6a08300cc045503f8fba144a81ec30d081940ee3908b1e8e9b1d34058503980b2057c09e5037816a0304192503587d20832819c36d04d93d6e3028f5a907b1cc43f047438e8602c23e0c7c1016120be41e882f0d9d40c620e8474a05f016401c848b00c940b630285168f831d2441287c09f7b02c47de8212a0570af4192479d901a1e72814c1fd0afe053a3e6c8330f993f867f080b0a04f013416990258452094a3a2c74501613f0e1de80b11f86060a7adc0b10a2e3d6c3a15023806a0164069819d00ca1d4408c502181c60c927e6c2271f99407e02c80cb010e019480ec7310e750a961de82a4a0370ee41c450198bbe2ef280bc079054940567e88786a02701147b150118fce1f143a0473f8f3a203439f500f81c60b5c192500d86c20ee27f2c07d01c60b5c7f2500b81da0872393c7270fcd4026024806ea00f0bf4136479590561e52802c0b51fad400e17e8fa88e971d2c0585001866a0d427ffc33507813ff60748fd69ff70cd41a7441183ee10423a8c75110761cba7fcc4f9018d3f7e06f8fde84bb07ec12e4ff781ce08527c8c3351f211e6641c87989feb07fc2fd4ff3893e01c23c6c8330f193fc63c3873190661cc27f7c045094201ba7f6c15f04193fae02d80b11f9e050a7c8c34f1f220f023dbc83f0f6d3fa6077821c9fcf07c410e473990761ce27f2c04d01311e6e41d879a9fc707640cf80b101123f863a188390e6d3f7e03e804301311c9e05887270e993f763a380b09fb7039c7d94fd98ade17d27ebc04500d13f5604184f3018d3f4e7e780b08f471e8c0584fd190661d727e7c75d10661d1a3d1c7491ef604ea392c7250f451d6641c87589f5f02c47d7872c9f9b0c241bd826c8ee720943b94fcb892e118a7e4c1f708193f1e182840c9f8b078409d476f90761dba7d2c0b51f493f0e3b7883b0e893f0617f840c9f7f1e0c1074fbd9f5e1e0a0cac07f03293eee06f80688f1f03ec0a6475f8ebe20943c74fb98eb220e43964fb78f0a3ed641d87509f67011c034486b833e21aa3c8c7250f2109761be814c84ab095400f825c9f63129c037419980fe040c0cc4faf90721d0a7d6c0b5016e10427d5c3091f53089c1364fa7844e09ba7d2c0b708193e8e024806c9f43008401682529ea301247a8440b80fe0662204c40b018210227cfc0c308191ed634f87088e571cac3da4f919f221eda7cec23104661b727cdc6df0b861bca7ccc18103491e9e41e87a69f2f1b9419c83669f2b3dd40174f93809a095a3d8c83f0f613e4641f87a49f1f14d42a8437382720dca400c77b0fd720d43f54769900220fc3bc46f58dbe1bd2394c7290ed13e3640388130f713e2e3f48f89907e20023f9c0ed06491f2636f86f28f5320fc3f947238ef614ee41a87a88a5f0c1415d40198a6a14ec21c80190f9220e439145278a4e02e42974f878a66153a7c2c01d005611827c1c0e900d13d662128f589f030f741eb4f7f8a0207f42c485f68f7b20e43de4f7d8172030c10b4f7b904a1d7a7bcc3db06760d927bbc0bf005d3dd6115822d0db93dce27d84749ee30c047b7c505018d3db608085469ed71b5c2c54f6989ee3d9e0f985f69ecb039c0f782169ec7039c0344acb81ce129c035480b9072202a10fc0fb0259086610f80b5043128c651883dd15951bde36f86f69ec3030410d4f5f81d201b27aec0ed06593d6e41c87dc9eb3020c27d84bc9eaf07cc10b4f4f8106107c7a74f5589ea125c2fcc41d08ed17d62fc80c30be93d2e27a8f4a9ea713d424f84769ea303ac252806a9e9f132c27984bc9e9b13d424f84749e97127c2964f4984a209240174f478bb23d161f286fe9e87176437f4f41845e0aea40bc83d102d3cfe085819296ff2dfc5c4859317392dfe2cc85a316fd0e5e29f8541005d0a7e1328397053d2dc6285850f16e1) (q (ReplayFast.packedGroup 6 0x16542a851ab8a6a169408a855123530d448d3c7af0fe1436603e8023003601fc86c81ca9a2f46941b78d6f1bde068c68b50c78176431a8d2c07d00fe38bc6c281a31a41468e87f82e0a3432064314519f847e44ea8cec07d010201fc6918e310346361a8cdc083010242ca8ccc07d00fe349e6998d26a32313142a94d33a322367c0d08d329a4f349c71a51978fde154246dc71911b546562f085d0a03b00cc032901d0ff5245e4728721122d464e39088c29a4f362c0d18d26a32306740cf8d069a6f068469b518f860608bc137518da05e462e7dc813aa3130bf47d35187809e02728c2c235046e1b728c1c0f10a55460607c8fcea2ff01ec2768742a2fb0a6c8b38ee0a2f7033c06c8c56a2f3161c213847ca2ef059c0a0517581c60b4404e517381da45c60f880c6a2df03b48b6c1f3018d45ae281847aa2d30bec16682290575459e8b38cd1050a3b4a8b3c29904fe0a5c6624b638cce19845b146558caa196c3278b5e97ab459c5ea87110e2a2cda5eacbd50e3e2cea8b3c7170e1e1c6c59c51658986130468451639a1e059c67b516181de0384686515f8afa10a4383864308ed457601984c30111456e2e784b0a02f0b0480b515980a204c280bc0870e7e405a8abc64904e9224e17f8406911b22343908892a0f3010483c515581020c1406351538a9a16d23a8c4890a9a1d44032515182120f2c205514f81ea03e467c47518ea2046a8a6c10908153f3e02d8fcea297015401751498c3a1b728a3c2e704460afc153406b818a02e4035826ea28b15f48a1c50108f511a627d84689fa7076c7e98140a2830f34297513f87621bda197c0e301390c9e19780b7064d44f62ec809703a944ee308862aa27314cc2c78550903f207c40a413581fa0642097c135003a04ba89bc3b1071144d6182840ea26703942954469884a11da123c619048e18da22fc45f004211a2898c0e50139201620f84608fb70ccc3d7834e899320143ed84c8a25f0cec1eb43c387d60f0a896c24d06d144ae29e856888431b5c31b863500aa108423051298a7a159a893c2b51f01449630a867ca2471864017512180ee01ec88a853510061fac2a8511f8c32185c01750538642414a88ec3dd0dfd243e0938368900f201c487511b822e06a288cc2b50cfd445e30a863691bb0ad41e848078e4223721e2c33507891ee63dc8807222b14d42e94411860a0f34208511380f613bc3a1511180fa0384063510f803a094a886c41d093211d2410c8210c81442e027809a87ef0ef41fb510986c2014412c4df59bea07848844df59bea37c40f48e5a9beb079c0f181eb1be944260f281e31c39441e28081ed220b160c2fb48278076016c0669101104e440e3ac8736a203068c04350ff8dca1b8412c50fd8c3619f23e1c2eb082a1d2c3e183f4a1f7010c04d50f983ea040c0c850f782120cec0c850f583ea0532879c1e706de04ea878c41d0b124262877c0d1007e131c04550ed895201c2875c6bd0a591e7e311879ea1d300ac07f810108fa439e32186dca1cb030410e50e38bae1bfa870c37921bf10a421386dca1bb06f410c4fc380f20bc47e1436587c60d9286dc4f508ed436609885d703a1435e24e847aa1ab010c7af82d7013a148419750d38d4a1c1a868c2ff0fe5433e19c8364a19b128403650cb8a0211f2864c4e90e85431e011814ca18b07ec06350c38066121426390c180ca42fe80e8088a17b07f40a650bb8d561c1a85cc7050bf942de0fd821c9f7f1d647df50b58c2a18d2859c6990d0142c60f8900aa15f0bcc7ee50ad83fe101a82ec2ff03fe4172855c1ff1edd42a630d8682a14f1a6c063508183f64202852c63d08ed428e0a7802b08e91e1610780890e721e12850c42308c93dbe1868f6ea13f1854341509d8ea61cea84dcff1041d426628084749fc31cc43a98fd11fc2019284bc4c7011142562ea8566a12713d423a50918c12083a847c4d7211b13d4294508b838e1bfa844c0e50392136404d5087883a1182842cf7504ad420e36f86fe9f233e4408c50158c0615c41079015027940fe3a1903ea0f3153408d504d8ade18f423e50418baa1bfa2fcc5030bf140e6203830d0e0d40b627a847ca047148436346cf8e561b3a80fc0e509ae02727f1c41d08c93f8608d8591027920fe0e181c50dfd108e21184210db920ee0f28742907303bc294483582be3f12419c0751fc114e60668fe2803314e400c42a580f20a92418c0d7209920b6274902c905703dc811482980ea407a413c1db20f1204e0ed90388ff701d4820406580b201920c1c0770305022e03a808a854f01e4153418580ee06120c4c0770311021e03a8086896701ec259418780ee061a133c05d04cd050e02d8142827b016c09e413f80b604fa0a0c05b028104ee02d813a896301ec25844b580f612d2044c0750111023603a808c855701e415544b780f612da154c07905511bce36f86f28ecf20d43b347d590661fea3a9c8330ea51d0e41c87428f8f20e43ea47bb8f8e1eea3d7c7c70f5d1e5e3e387968f031f1c3c0476b8f8e1daa408c8131021201e40988068fdf204c3f7477f90261dfa3edc82b0fb520664158818904b20fc416481f907e207a3e2c7c51051203e3e2880e8fff1f143ff47e78f8a1f9a3e8c7c50fa1203640688268ffb20943fe4789904a1e223e5c83b0f951b3e41886ce905b) (ReplayFast.packedGroup 6 0x2f1238bcb370e321c5c5924b37966e1c745934b3b96764ab638c871b0e1f1c3c5944b3b96761c543908bc896772cec3898b26a55716343e452a9a5521c6438d8a4ea55329cc3908a54a54f03ac03652a58056008409852a380420962950c3b918394a7e3f7881a885b10b494ec41f0c694a6e22691baa53307d40818192a52f03bc29652958dbe1b72949c117022a24ba4b8c5a512e14a4601783491f17151436e454f8a6a44547c5854ea51f045c08a891ea07f037481f47698ed2446a361c4ff0d854a3694687150e422ef2946cb2f0e262c82945cacd0e262b0a53ac71514e94a2694487150e422e32944cb05250f1c4c5875277a50e1c7c3909276a50f4a1c389871116494a1e59c871d16514a163898b10a4db49b453a8715149d4a0e941871f0e4229c2941ca4f14a71c74529528180aa138a93fc2411b6d49f60f680c6a4f72b9438a8ac2a4f32e2c38d8b04a4ef2f1c38a8b24a4eb045408b8926a4e7081c4b15271a4261552937c7210e322c32936c7210e26295a935c0fd026525c62d0858f12e149a62cc8988a4cf1b8437f524983da085a3bac2eb0ee945f602f917ca02b077c80a4fc383c63f0a86ac0e321a90476020811ca43b035c92451f9819a48728edc0e700e135568fc91da91473554451507f81a641fa932c1ff22a10fde17883f6a1d3140c8744f6f80fa3dba85bc0ed216d486601e9218a3db0a148f6526385fa47a20c4c1e5031140b6371902c96c7193c5b1509781a2425a8b9c2ff22e5492e0f985fca20300ec88050c381a2430a152c2f1054920b606d882c905705a44154829806620a2118c231249548fe273923ea47707e491d526183f2064a91bc0e3246d488e01d9222a40b1764902525f83de053a8f3c10323cd45ee06a917aa2af0c2c8ab50f5820643d23fdc0cb0ff5493e19d924ea4bb07e491e4d1f87c2347a92dc1f91e7d422602590889e830c0c7a052598c0e083a1e2c07700f20f1292bc505060e031a92ac5010afa4432929c6f50f92192c184837b0a0215f48868fa90c7146b608a91aca4a316f42b2524f87b60f428cfc653233d493617e82728f27194c11f82a12276205c3c9411d8a9a047290ac029003a09621ecc3d9242a0f42925c37704e1473611382709c770cec1ed83d29a6f14140ff87050bf5089611291cc9a570144099466d9a5634dc71d46578cc6195c3368bcc94b703a419649f194b62d1c08b89f08cc319c43378b608c9b1934331866116c919565b0865516b93dbe06f8f6ea493123c3048516a1f7037c87d52478452095a09ac1f90269491606884eb1065490e30f802ea4831074849523f88361304258523d8216102a91dc4fd0bf548e631084b90cf948de168804f013148d62ca859b0b3e2e2a919c07100de02e40108474a46317640ea522f8baa15aa916c1ad013548ae29a854ea43b00ec90e522983b603647e752278a8e1b72695c1a3033a34aa912c1e90275488e0d180cd0111488608d921f8ea61dc290ec1a30f09427601d80cd2139486e31a86d70ad54866162808aa42f17b440787628e4f1c9c28a521587be064a909c7f10f5e0d5a908d1af0c61483e3548708a41b339c2628c62a41715bc2fe52098c2618da900d20119893d0e3728f428a7301dc29c52078baa44a284ec1a321393f4e1b782f51fa5481604b84e2a30307848c04c8d84823fea62bcc5518d2314c0cf8c6698ab315462b81a1191931560d1819d18a94276044909d023537e625f8466887700e4032843b0f961cba6cec7cb087135e60b08c64990b055c6424d719ae205d40af81691af135c66fc8d9d02ca35c26fcc15902de37e2901c2670ebe050a644cc8902ae31da900c27719a144f61f2913ca3ff057c0b48d7ea3fb0a0c6564f4387c63d0a8fdcc9b050632728fcc289053639ca8fbc2cd064947d608a90010f5a1fbc8d651f39ba231bc1448db8a3e3469c80051ef9d3e0a2465951ed850209ec75451eb84f633ba8d1c6fb234547a6034801f04d9479e0fa9054a393010c8e44fb180923ec28f2c021004e00b48f1c3970ad147867bb8476a3bf140c23b51dd8c361a128edce7f050239e2828c0c320a1476626891d7883e12f280bc0f7034206123cecf9d04d91dd61de82c10eea060c0028013202d1dd63ba87730f3a1cf41528007010d475604c809d23a70f7c7a141898b9e062280bc2e7202d474602d81e90e95473e21686dca39b0bbc13351cb83ce050a8e4c0df00d9471e38c87170e362c928e2c26f004a031a8e1c5d123831da40d351bf8d3e1c1a816c53d0db91b3681684aa8c5f01140374353886a15543f687f110321ebc31786cd06a546f60f89154a377184c31a48058c6e18d402a8804a3731854157867ea36f0cfc0908368a36b0f9404b82dea153110c22a802e9c47020c04090a89a3f01f4040824d05c1346e09c890a9237044c8d6490b9216347c2608d1a9217130c2628e229213246c48485e31215246e2ef85e9123546ce012826c9b1336746c4819f1a09465e8cb87aca3631b8c37f519990fa46641de8d16a35f20643d5519d8d2620343a54d1780fa01fc68b91989aab0b0c15f8d54914734f41608eaa90fb02048ce887d033e06846cc487da33a01f40408d01033a34ba42ec5bf0f91212e43e88a31096045c42e48a382260444451487d908a21bc08a887c86e71bb41b951ad8a66))) (q (q (ReplayFast.packedGroup 6 0x439605b90e4a75707b4205538380a604c2972c34508152e2e9728b8b175d29560f881ca875b00bc0c7930c875329541d683a884a309449c153a98356321671d81f12269223e1f181d503a2047c4474c7180a2094a41bcd71193e321463846f18f5e20dc3784ef788923a9e29f856a9a971a5c33f488f80fe00ba424c84900c6223a451c8a31dee352c1628ea6a733020c9cc53a78bf648ec0ff83d2943b0fbc1f58a1ca74b02cc05e8324a7470bec180867ea65f02d499753a183ea053a9bbc6150c6e4e6c9bb5097807e425a5a1c6d904562d0a9cfc33b06cd4e760fb840aa21f00a4887539b80aa18d29ccc41f005d4e5e36c8636a72b04f49c9c00f0e854e4607a813ca71f118430b8636885710ac25e538d87160e1c0fd814ea7070f8c9c143af861209ba1d4c3a9075e24ea9c5c50108ed4df630a91250d0608a49be538986721b729c3d0db23be1b129c1cf4926ea4e0a9c2d36f0db94e0e08f836694fb0fac53e5381806a01929add37d22493326664935aa6ff041c36e537d8d061a7415d537b8c6e1b6430b861906d24de608f802ea6ef185434190250c6d4dd619e833f005d2e661f1844917314dbe1a19374a03f013c80f437986f21b72664d36f19914dd61a2802ea6e713dc2945331a6621b1a768cf0919ba0a047754ccf999e3b4414d8cc2999f0a0c1448ccea6e30c2c1375367a6ce25bc2d88b44a6cf16ac2d18974a66314a427c86c09733049c9b34b8b8bc62e622d3c5a71e764cc45c54b1f962e177c58f5367a36e0da419e802ea5df4d9c977536f851a09dc65e4b1589461f222cfc59f16294db666a8f0105023b828f6c18b03952a0e2a283450db926561f583ef1505255e1f48956931326544d085e9132d25c64b88988934b26948b3c5df133d332676591ed1991295652a83a1074e25a25bccabd07e62a3a5b4cb690a122de2080d167053a0a641438cba81ff03fc08086dca6d70d141c3439b87363b2c1448cc8a6d308740e5536787420ea459352ef94e60eb4527439b85060a6c65e439387360e4a94ed2ef0c2a0ad433f868309fe4a7425e53658f321e0a1cdc3a907352e960dd86fe962b2c54586459f8b3e164c2cf85ab12b92c0e17d83288b3f2c0c2cf895a972b2e544de859517492c5658a859512d14846908834ea6c71f9c28953618d721c9a52aca550756250a9afc0b7016a103a9aec41d08f14d6e6578e9b05023aa2328c65117a54d6617f840e86a704541a9535787be10040c683d28d4f1a9c38453558bae159a7c9c2291f25490e36e861d8c3a490a9a9c4450ad524e63f3878a87270e4c49c83ab14a944a62de9128a293150c8a45351a02214429a7c69f237e1b0482e86bea69b1f1c39b494d8b4616944a6534787be4d1a97ed2fd0e154d2e0499230a69316fc894522b886e48aa50dc24114354d1e2ec9082a68b0ec437a49958bc2178c4ca479384ca1e4a3d3c7a70ec919061328640a6871c24282870aa68313f42fb533f8a0217da99ec02d0a8d4cee1ff8709060e493a3f5c7eb263944ee328913aa673437c23e533795fa1c545b9533592c21c7c4d5533387661bd25a1c63500aa094a4c4c9891686166c4b745918b222d342ca8974a66316bc5a4532f818614a2929c61324a54cb60838150a657150c36e45918b2216a44cb49898b2e16bc4c45329824609441b452c79dda3ec466247eb90061fac9154333866608f496353278bba0f9c3855325a15218d289ac3d7226a0f4a8d4c11523511a96352851f0d7d4c8e3098638a64310c4578531f822a25e298ec5350ba14c6e00f802d08c1465637086130db9290629a91948b4f4c6c79d439f8b46169c2d58974873729041cd839e94830eb4520531b8b4a16a45ac4f3b935a25e42d0899092730e4c49c893b0736250a74acf351d2a181479d4395a60a0f421c9c3a907260e5298cc14f07194ade27e92b6a62f14fc98ac5411e914c4e1ef906507a607c40e7531185f64c3e0718328a61b0f4c1ea808126094c2e03f808107a94c2605980bb043a4362983c0b90bed4c161a38349005d2a6e03f807d03a50e9606280b906510e4e1d28393074625321cac39515354c0e2eb9266a0cb073c83281d2a6031384072852ca5ff0ecc37b52fd8bee141438452fb87a24be633b86dca5ef046c7db820ea5eb15643e452f38c964bc62818474a5df1b848e952ed86820ff41e952eb86820ff41e84b978bc22e5a974c2fd0d814b9e015802102554b962f485e1173d4b8e031817ca5c317a45cd52df8db20f4296ec72114154b6e02a80510ad54b6638d8593162140ee38c871b16412ec681d8bb0a5af015423249458226251296ac1111315498e0749262a56f13fc383481ba56e206a412c3330dd620921cfc39f1275448e31d863708b6448a969c34107154b462e387c8a59f03b47b08324a59b1c4c54951a9a35246b20bdc1390fe21dac0bd52cb840a24f2964c5210d7d4b1e1ca834ea58b1a1c35f52c387221bd28e7c42b239d4b062d18b9aa57f03c419245318a62154295ec04d01354aee31a8258a5731c6438d89e4a56f1fbc2aa529586824a52361c4f30d854ad6120913aa5670ff43854f87886e3e1a958c34122914abe1a083fb07a1239e390871311cd1da63b49114a4f3082410289a6a4e749cc4f3526f8186103a5cbc5e3172d2cde93792788e2f1c5c38f871b0e42) (ReplayFast.packedGroup 6 0x32ac1628cc69483148437e844d09c618ec7f2902294731bcc23e4a178c2a00ac15a9119213e270627f84bc93770204041909e936b0b84071809a93533de49cf805128a926962458491263e312a4aac05504b1253607a81e90279209611393d49047413c325481584822e42395ca6f047e285a369c241047a28e2227c72b104505ce0b9844e8a971b8437186e5170e0904530417382e205b40ae81730dbe1b941dc8c07182650445eb444f934a1b7c37289a9133a0ea436f89ad129a1b7c087858d14f61b8c4c8854d0a961b944a18117125a26b479d86e1136a090423889bb0c2218b440a881d0f5e3fec4aa88250da60ee4828844e937b0ee4620444f8dc21b8c3728c39183a095490a805504b200b4233844f08c926a64d486e30e32262a4aec71b12b926a62d194489347511c4d4494d8e3a26f2412cf890dbe1b844da8611286205fc4d185d1148220942ee89c12566253298fc05516f94b0639c9222a1a713442334bc189ae442a507c6e10dbe1b9453b8117141d2e4e0f3939094bb035c9e749f38dbe1b8c3728b4914ba045c4f94b8f8be2434a5bec6e10dc63f8a4fec5030d7d1b4e36981f303de162a4e7c9fd022a273a53dc10f0df21bec37186e5172529a63908bc0934b29ec53486df0dc626945c04a698dc21b7c3728b7d14d204544ce4b7d8cd24b0253dcb7d171e194c334866b263e11c436f86e51376045453d531f8dbe1b9498f8a5c971f2df437086df0dca2e3c53b811513692e3e5be85a30b562e3a5c9ca9b10952e3e37089a696fb1b8436f86e3171e2e4432e867316f92e3e36f86e30ca619a43358b9308e22d225bec6e10dc62d1c2388b8e934b1b84371866916f926264c489a5135d515615a82b904ad19063758640a86f1a6435f94370d814bee9ff924d0d81496e1e7925b25f5514e30d86a90cfd514637183e521c5513e2be8f72a89b0c243ce544b81fe00baa24c71b12c1511e431934f2669494e38492530e0d4ede9db802ea77b14149de54458d521c1a2f9c5f30e15510e28284fd21f95106354864a86e3099419b8370a87f1b8441f52019d5e480465b4eafa87e0a0413d8eaea87f3a8c1468ed284231814108543d80b2035417380b0a8770f7c1eb835b069204c2a1cc02d004a007c1ef8394a86f1c1c82e8708a5ef03d40ed92f6a76b1bf416f4e3380864ed26a5c04d2261348630d8d4a97a734845e981a11c6550d62eb856aa4a314f492854338d2e43f2a18c6fb0df2073a690c1a317a52b1e0d1819d1a412a5e59a8ac707e62a5a780c30904d928a616184c514513aa627a847a84ff50c4754827f1e0209dc7704ea99d520a3c13e8eca9d533aa41418e9aa86350c414c8293050e3a62a18c27f04f20a2c7694cc98202332213fceaf1d4609fc75a542f8baa15b2698cd3119fd36968498d91804201b26c2cd0f1b22067c6d24d319b0a067c6cb4bd39a6206746924a43a85e2f4a510c23d047e29da509ca13148608f45104a13848208fc509542f8cba19a43378bca97a72f4c5e7865917992f4e329866517a550b63358bce912b221c44a82c310f946ce8d980c6a85700dc03254299f3a09baa13c0f9027950968c282baa84713f48eb542182be3602a0fd1850a5d50761758fbc9be307746f8541b892e4902a0cc03300c9505600e94149af307f40a94d7782d635e2641cd77190631ba6b7cd6f02be319a6bcc2011ae235e441b541780f201dc69154158056118aa09c7d10e8143b607590eca577011c95d541181ce418a848c0db2121503e117830304d9503607d90050299502e7d48047281302dc034540781d20bf41965065a0ca07bc0e753a182064e82a02c0450261500e27d842508f9278614a8c6c924b27841058209124927864ae820713c124be4978b2912d6081c4f6492f925e283410289ae925f082c104892e8d2b13c434a540181f605429ffc30b04e54ff60fd8152a0e30154838825aa7f7139c28953f984d2094a51ac3db06d128a6514872114694fde27e84bca36b186c32545eb8bd602c2361c6c30d3619f2227c52120a646d4902809707ca113c1718229005d4fd602a9398a2671334899530da61a040c01753f38b9e39029d8c1b30325061601a80f7033a034c0c293b100c94fc60f485712721416e0ff905aa7df125c87853ed81ee07640c250c18912131486053eb857608dc33e53e98c06077c83f4751806a1d429f3c54d087135de0b4815f1aed4f9630a867ea7c71a6433f5139a34e44e29f0c72303494f7e1ef83d2a7bb05640ab8ca6a7b704e470753d98dc61b742ad836891bb0f7446e53d7856a493a96fd119056a4b7a9eac64926e10fde0f183f6a7a3055c9e8532987c64ca27b7c1ff1edd48660679218a2030334880539f87b64e7a9e9c0fb24bd3f860ae8fe09fa701747e947a380b61e8a3e1c1dd0f854f460ed9390a79f121401c8064a30301dc8c053cd808e3e529e5c707061a1c2a9e4c04500d918c640b8630a78f1ac4384534fa69e1ed29e2c11720014f0e1f086fea7833e649dfc7232001200629a81130aa220047cc53bd860245ba9ddd3a306514ee60a4838aa76f4dbc7c5536980fe01f405980bb26d123061de85cf11814ed606f809ca767185c2248634a71f4e3c31d533181664cc2641c16902ae320a9d8c76f0e5d251e1f58946a75f13cc2944b9988ba2e629d6c5410815)) (q (ReplayFast.packedGroup 6 0x236c8e488e1189a12445ec48e1809e2df246dc5070d7e11fc37c86e10df61b8c19188e108be236c478c4df0cf20b82470c47f189a12440388bd891b71be437086e308be015426f841f08c9235634b91b4919b231c75a8ee104f63352463c8c7051209f465748c79d360a5465e48c5a49a503c69048c191823a8c14e8ca891830a441498cc4820304041cd936c90f321e43e4857d0b8d22fe0fc81949173251c4a448af9aaa47ec65348aba52625144e848a7a1da21da44fc0e509b24dca44cc88f112b39a41448c98911f0a5413e8c9a911b0fac1f78a8491130d741d9488781de419a3e0d1f30f8231ec1408dc08f831f041418c6c90ef480443b8897118d221607593c89103189c5a3487f87de29f243ecaa715ae0fa4587487b95b62aac1f48b1690f31dd43e485bf0be921de900828f052a09f465d48738d3a1b0241bcd71106e35dc634815b18f921c64388af90e422d6a438c7150e262bc2437c15f01a600cc0cf886f2056021a437c0f90e761cdc39e8fd10eda1e247e29035030521ae0748fa290cf03a40384857899e508a3bad19b286d1c461048f988cdb049c1f185d715350d4604180810d050afe3368d84804f009c12dc71b11b5090e22892508437006c0128258804f245c05f80270046006c012821b1472478210dc6f5048602cc10d801b017602fc0138475043a01f4012807f0396008c3e485bf0262223c2ec908d268a0f8c2be806d017a0204a1d8361080e09b4170870b064a1b1c38888c5057d086e05f8027048611d442e801b004604b412180b300da02ec10d80bd00fa009403f825b18c60d449a2814d04da101c3ba83251a3e221c433866b18aa21e23bac7c9017a096c63180bb080e009413683510036090c059806d043602fc013847500fa01fc2be870b10ce333c62a888511021784444435184b6318c00d8023025a090c059806d0176086c05f802708ea0d449a280bd0176101c012826d0046053400d812d0f9215f44338774909315e43e4425b8dea006c011812d10960d4412180b300da02ec10d80bf004e11d405e808300fa01cc03f83b306da096c19683250f9228a42c0857d237e10346fa877510ae034c4248cf71a163444683914f02be13b442cc2f10f45215e041807f1b3e369c6c188c11b41212605e80bb081a02cc10d807f125e21246c58cad19560fac4284849990e215a3bac08300fa01fc63a8c6718d2314c6328c7918e613b4066819f00b603e47e1425b8766006c011812d10960d4412180b300da02ec10d80bf004e11d403e802500fe096c12c87c90b0215e42be919506ea0ddc6fa87c118ce31a46378b8718e61dd462947c185120a6c6dc425b803602cc036807d01020b7412d88491ade240a1a8c0bb0166086c040887d1b32211443b820b1109096e040807d05ba01fc6338c69057e21ac629424388e202fc05e80b300fa0204012824304b61f2424e85c3094244341a886fd0dea0ec413687c126d20d841708325111a225c15f47c1817a02ec20380230166087400d812d10b21f044558721115d1f06041807d09ba02ec011814f1a2e46643e088bf10a2346c45c4859817a02ec2038023029e02cc10e884510ee21fc439888510e2082c1f481391bf50d46238824304b61f2405f910d09421bd41df80bd004a0ec413687c9003602ec059821d00fa009c4478023029e170c2c680bf10b217f41a88cce90b3006c05d80b3043a01f40128027111e0ec405e8407004604b43da885890cf0a2444c4859877e02f401283b104da02ec20386df0dfe46ec1ae8887112e219a1dfc0bd01660c941f0908286a324244c488fb117e21fc4808925100223ca12dcf9b048611c49618351017602cc10e801b004604c403e807f0396212c12d9193066a229c437820910fa0efc6c14857833e21ca1a8c89d11aa215c46891f5116d096e05d80b3043a01f403f801b004604c40e5884b04b621641a887ad0e421fbc43188f7235a240242cc721114d096e44e88d510ae46a446842438486318c4468a292665090e6318471017e02ec059808300fa008c00d802500fe0af466386430f9212742e1910d043a04c426e81cb109618d412d889511c223c4466885910f6227c1218c589adf0b0c1608dae9a67127435f4d2d84da192a663c08301024772655c05f195605640b48dee995b215c44e80bb0166008c00d807f0256085443b8111195735bc6c14c87990e0ef46554c87810221f46cc8c871ae932ae03e8d331b3e35ec643c15f1089317603e808105bd316610281111b29231605e80b300fa020483a88969133008c00d812d017602cc10a807d00fe231405e80bb080e431c43b887310e221141f48e0b02b236f244bc28905360a5474c4711912e1c4444c4a7b87ca4362514c08100fe0d047c048c5a34a34c40ce88b1834234b215fc07d010229ec4588c59057e3172458c2c1058632b2443c07d00fe072c45888872332231244ac07d00fe072c0418db31bc2189c44a8d0a91c301f48b288e0920701f40408d0119fa0afc68148ef99fa189c68448e1810601f426e80811b6a37246868a291bc5231e8fe8ca89167067c1074775833e1dd2433c0bb00460534332866b11c222cc43388c711de0fa43798c870272240a631c08100fe0f6c8974b87817601f45c38c5d22f603747f48c62970f033c06880cd199a3fa464e4a7b98b6) (ReplayFast.packedGroup 6 0x60e02a8466812b060c099816f059a242437086e5043602542c9832306420af435989f30ff6131c1f8c6df0dca0fc23fdc0d70dbe1b8c372901d0ff61d041dc83a922b223ea4f9c0d70dc21b7c37186e500aa119c25f901d0ff61d041dc83a9270623ee40a87e702b2144c60384e520e52386065901c91b71b7c37283b907522faa0c1c18302dd0fc61dc83a91871060e16686d11a4219fc8c486bd18620a24627416f8dbe1b941dc83a9183904ce16b88db026611fc24288e1184104ce46d88fb05ae0b4460d8079012a0c8c1908133033606b40de8c0d17f600d407b850700fa016435f8c2b0a064ef40b7911120e645cc614872d03ae301460f84e90eb21db43a1818302b20fc409d413391b623ec16b82d1183601e403e809500b2164c37186e5064204cc5fd803513e6007c5398503277a4f546159111185230640b781d709d20bbc7d749f385ae0c8c04d8c2b11b6141c47d82d700fa02542c986b314721afc27493bd185104ce025813293e31b8437186e513e619a44f84a398dc61b9425f80970a2604cc3f08bfb0e6200d40b74a0f89822a6c4d2c7df0fae12ca46dc2d705a21b4446d48fb85ae0b4436880d711b7309435e867e812b0c8404a80d3019630448078be2812b20cc04a88db0b261b843718321057a23ec6128c4b182e403c166805514722fc44848df9203923ee04a85930dc61b9415e89a5141e23ec60a8bed147220a40cd81a31a562ffa47dc6df0dca23ec37086e500aa096411382210dc60b344848467097e164c15e8a3914fa34ac80e8be917ce2f7c177803500ca1cb43cc82a694fb0af40cd882917ce0a245fb4a0f8dc61b946088c2117ca2a14414819b03462fec0298132934b025437086e305ae308402789a5083e434a4d2c09505ae30846088a850b261b8c37286b31846283c03280351349283e27387350fce20b490e8c2924aa309a04ac8db0d6610bc01c8a0f14fa0b5c6128485150a019439887350fc2025454d8c22812b0b5c54280650e5a1db461282d11836164c37186e50d661f9c4168c291eb212fc90280950a2604cc93084eb17f63034616907b1a6e0ef460f4a858dbe1b945424a7d91b6283c01c842f0b261be435984e314fa2fc45f28485059a28e448480650e6a1f9c4168bf514e6141454d84bd17dd2a6e26093fa94fb164c15e883300721b7c3728a7d184a43bc39d873100ca2a160ba92a094fb00e437186e514720194414872f0336068c39c8d2b21de300251cc6e30dca05a48ac8814941f1b7c37288fb87720ea460948db8da21af446d8a391821236e46d88330d7a164c3688321141e192c27a89d111f611b424e86d114fa0b4433f4a7d8da228e405d805f0df61b8c37282bd184e0b845f28177045e20a4017819b025e015a47dc6d111f63dcc33e4a778e062d0247dc1d7057a15bc53b900f044e400c87f836d029600c402888fb00ca1cb439787590e722a140a08a7d18112a165fb9101180523ee0bb88fa94fb40bc396872f0eb21ce40a08bf922022f8253bc56f03ae30ac6108a73281e0db40a58c0502be05047dc902e94e71b4433f4a0f8d7a1b44507918f0cfd283e35e86d1141e28e6166867e941f30ac1448c1891b71b8437188db092e117a4e8c6e10df61b94191905320ae01f410d82e091b720cc2c986e30dca0af425f852109ae236c1668c2b17ca00cc3fd873b0e6205bc4d2d38317f5251e37286df07520ee414a8c40920707bc7f448f38dbe1b941da83931879205636f86e507720ea45fe45938b261b9437092150dbe0ee41d48c41052a30722ccc0d7091e145c41e80648a97152c0b94593803a0c8c47b454b8dbe1b8c37285930a96163c2cc8a648a97164c36f86e511e6152a2c9c6e10dbe20542a5859304822eea40ac6e10dbe1b8c2c785991029240636f86e5076a0e4c5eb48f780d22512479c59314e505be36f86e500ca05bc14a92a091e3404428948db8dc21bec37182e112124b5a419c94708fe1b4436f86e50642236c35e8833076a0e4c61c8b7d1eaa007c69648db93a223cc4a388db08fe1be437086fb0dc61afc5ed8c4b134a117c47088f090672744479894708fe20cc16b88e118420a545ec483391e6251419089d1004e417c1b6894708fe23dc9208f7317da3124481883291ef274424981d706da251c23f856f029623ec48088f70281240e4e884930642009c82f84f5128e11fc19190c503ee23ec48088f712063f14607483393a2124c19086bd128e11fc36f86e306460af441985cd18a120ce01980cb00b2009c82f81d709de283c4198a29897e4232507c6d50dbe1b9417c8c43188a49042c0901a93a3251c46d847f0dc21b443718c4d189e117c35e84cb0cf9251e36f86e50772251c24586df0dca0ea4620494791e6251636f86e507720ea45eb49178dbe1b941da83931881242601680212345240e0eb80c3083a2df423a805500a615bc9c8829517f5240636f86e30b9a302a47dc6df0dca24041dc83a9180d23de15e847f0eb61ce447b88fa92031b7c37186e502ca0ee42e68c3c91f71b843718c4d08be238425f87fb17ed23de23f82bd092623ec47b82d711c20a5461048fb89261d6c39c86e10dbe1b8c37280cb0066021c0cd829d0cd619cc14a8a771722283c93848f78dbe1b8c2e68bf291e711fc191807091b711fc46d8483090a219c5ee48db88fe)))) (q (q (q (ReplayFast.packedGroup 6 0x14045fc8cfb271611d42b7857d0b12343c67b8ab519fe192468a8d13004e300c5ed8ad71a192f6e2758bda9807018417282ed18052b5e689802700c203ac835904f15ad2f6e0ed805b01f2182435a848d17b6145a601cbd91a052ad6689827d050633f47af8d0295131244689482582c6343a030c0610b4f33fc2d382938526314a07cc0d701b603e23e2ccff05270a246894233816a01c2118c28919fd03e667d8bf918a5018605a80c100c203e48f4806101f208c467b80b506fe34140348047052633f2030c23119ee02d4060806118a601a400f804704da33f41bf82931a0908c6119823118a603e4030c0611a2a20940eb4233816a0304136801f044e01a40eb8c52846308c405a8269026e344c4d38d03051e3ecc67e4231816a030455a40f99a26314c05a80c1052a0a7414d8cfd1a0a340c7d48fa706fe33dc07c8cfb0fe60cb41668d2083af33f414a8d1280c3344c0eb8cfb03de33dc8b1816500c234120ebc17502ee3414687806181820a2467f806119ee0dfc2c08c0280c3057c67d81651a0a04dc8b1805b00c207c468382f903e6344427881ed19f201dc0eb874d0f8a344c0f88d0705f207cc688870309e202d406082310d261acc35b832d1a0508c606180c117be18f41378231285208cc4808a8881f3314c07c8d15052a209467e40f998a603e43a3c29b1a0503e662980d301f233e40fc8d1109e230340eb80c1017601645ef8295053a33f468282271f5246241b683770c8e1b740858b2f1a1240bc8c693930e5903e662980f9044e303a07cc0f9181a314c3a384eb09de34346858c0f084a075c06180c1004e314c5ef8fa906da463468480551eaa125c9cc936f0c8e3e2c23a474781f201dc0eb80c10e8d303662982f305f20bb46808d071a063034607c29519f9303680183fb22d1302e281847c98130bac17c8d031a2a03c427c904e980b079c5c849a781d20bf4137806919ee344c023804911de4c8c6028bf901d201c42508d0d19f6343c3048163134d30160748ff2980709b40148150980303b48394bff8d6a344a149c2931a252fe62d38d1301ce3f6c7b1807119fa007c24f828f27aa2fe46814bfd893e36447a945a799fe344c51985a71a052fe635f940697ef437c23b43038606340403c82fd1a060c2c68a805b05ca031406080dd09d61ae43a687c50d261c0438185ff1a212fd60f3805b06de00447ee8feb0f1a004c1334011801e00449014bf38d7240fa5f8cd15018a02dc2758d0d08e234842964bef83b6077467b83851a0d2fb6082937e97d72f7c08486dd00520c24322826e97d313a47ad4be798a62f9614d8d1297c707fc85c4be18c8e1b725eec0e91a06344c1418299051e33fc6828fcd19f92f6e3f087dd1fa24e525ecc0e9018d2f4e1dd819b03212eee0ee82eb0e852e4603c82f11fb928e627384e909d6342c6888d150106500c9de8a391a052e1e17482ef1a0641646804b7da1be3d325b5c4251e992d1e148827b1a0a0dfc67f4b41853a344a597c42322952c3e682837f19ed2ba60fe814e95cf13ac68a4ad799fa2b161478d02956f03a4681828f1a252ad6819826e954f037435d8516952f11fc7b94a898db62f7c31e9338950f126c7d14a85804e344a52fc80d0fc928e63248cff14670a0c6894a2787be48c22d6cd130b4f09f47c18cfc873f169c9b3839f0b6616b44c54a258c0a39ea50fc923124e168c4964a1d80a204b24f9c9ad0e4225a24f8cbd31b11274654b8ae907d22ada4c1cab5165e0fa4573495792ae2a541f98ac492af0fbc1f58a86922f2a5c1f783eb151124062bc86dc91f723ec50f8a2507e628ca47dca1d14460fa451348f79172255c4b548b99172253a479ca9307e62b0a46dcc251842131c5f2483381a63fb2413c0b500d1171604a90368b2722ac4c9454b8296162a1f8c5d909b50e4e8b28de286430c846f284c51a190c8626384c11a1505060af8140812b02544a283210dbe1b941f883b50726304c9318fdb02de245c13e8c2e87e31b7c37283b90a960c8437c86e10dc61b940998c1317fa3e0c60e8593187a2b2c876875d11b60fc46208c3b09c6189c2638b6b1306045452f45938a9604cc5fe83211826164c0b9856f24be0c8460986d5180e0e242b881f1187e14044e8454b8b2627ca190c0950b261b8c372832106da2404a02809506420db448086e50dbe0e4c1da82010df21bec5fe854b03aa17144198917093e27c22e2c6e50dbe0c841b68393076a2ff415e854b17d6025448085931876171451c8c068b8b440439e87890e763f440d186df0dc6076c0ab93d1212215bc47984a10b89152e190836d012a23ea190c8270a960254191832111ee007c13789098d2e1afa2a5c54b21da24222a5c59312121b8c37294050a9529ce2818a7294fb1b84372822704b129ce9ea8649005a11f2413c095128a209c2c983231fae28e651c854b8dbe1b941dc83a91f06205461e854b183928e610086f90df61b7c372902910b20ea4876875d1f6220541f88c3f17d630ec0ea84e30346131c30289f493e71b8c3729404921302544a2482792121b7c37283b9104d251e0108476904f02542c986d50dbe1b8c37282bd07160e4c4808beb180e209ca028bfc9213025436a8859071623ee3ae890090b31b9436f83b88ff701e442c41338dbe1b941d44095928e20cc099809511b5) (ReplayFast.packedGroup 6 0x33f40768cfb01e23434177c2750522341213ac36d06fe0dec67b81411a0d00de01b8c1119f60a340768d0284cf053c0a6857b06f108c617e826d070a0dec6828d13134e0a74629422583be45fa09fc0f11829041e27e8f66815f1c1c20840118212042c5f04007800e33fc0088292800f0044629800706da00a480387468023004431e800706da041c67b802917f233ec0ed813f1a0e0dbc67f80af04da11c424f83031a1904fe0578011004601842378bdd1a26031c17f83091836340a057c01d00dd0046015801108ee02bc686849f027d050e5f38d02815f02bc09fc13f18a502be015801108fa050c688857d1a1e11dc23f856f020e33dc05780f317f2126c1128cfb1a2634240ed860917b604f468a8763182e1f9c6818c211831050e015801108ee11f42a281070bba04fc62984a10b1504fe003836d1a2608c401482708023001c1b6810719ee02bc079801d0052031405c84e50a0213ec27a82751a22342c6868cff03d201ec07c836f1a0e00447e7813f00da3f9c629815f19f504fe67b82250525004627a8d0d01f2041c67b805b09ca140468881e9015e13ec685807b0e861cb4003802b0ade04e42b884791a1e12642508d09279e314a003c10719ee016c05780f30056001c272850109f613d42818d111a16343468a81e900f603e43a68feb0fce15bc2b88d0f002211e423f84991a12344c35a8a9a8023001c2808d11020e33dc27281e909ea343407c80f3015e13ec685807b1fd6016c3a687e70e9620342818d150172007431e846f00da314c68984910d6a145c2f18692800f007425b80071a1a00449538c5280231d1c0038d0d005612dc23b8475004601840a180f120be305482b8bf0800f00ac25b84770c7a11d40838cf7015e03e40088d110afa343c2f68c5317ca04fc8b1848f1a061d847bd82ef0f221ccc67f8065000e099a2f6cbf9156a058c67d401181f200ac25b84770c7a11d42a2856f020e33dc05780f317be07a42748feb00ee004467c8cff02122f8225bc4b718a617b467f82ef0e8f2f9468142ef805201840a182fd05dd17b614984b7896e1d8c3f3847f17f2127c24d84a119f634346848d0f0c1230646108d030286305c57344b7820e33dc3af8d070e8e02b40ed814319f6340c5fc8c530bda12da09fc10719ee03cc2b7857d22c604fa2f6c3090bd91d1e3af8d07020e33dc079802302760894629815f19f6344c8b987468ebf041c67b80f303ce472c09d856f044a314c8b1815f093a33ec6868d131472050c3a3422597f212844128cfa8287041c67b805b015e03cc015878d06020bf417f82fb1a2a33fc6838d0103ce01e40a18fdd01f234343af849d1a2618fc1128791093e1d84629916321e51d7e23a84770ade18f48e5875f04491e360838cf7015e03cc0118061018e417c5ec80c901da34346298cfb02be076c09d87a31ef6000c3998a888bdb041c67b802917be07a40ed81e11a2233ec67c910702122f8413742ef985217b468a41439fa21e340a1904d0449041e17781071a060bf467f85ad0525041e17780c5020e0414015802917be28cc67f8be108fa052413844b7850233fa0c4c3bb03110bbe01184b705de203e67f8b871a2512de25b80f9101d12de0818cf9096e07945f144b789f6040c67c82ef19fe140c68584e500ee02bc02e874d0fb2449425b85cf17c7140468844b789ca00ac00e84b7096a106c25f8d0908c6126c1494b8780c20a0c1448d0317b2314a41bc6750db9203e27a8d0c85df04140838bdf0dba00a4323826e815f0bbc5ef880f1a1620dc68a82f9015e341a41bc02b0052455c3248675068a2e1a057c2e505de00a4136802305ca01841768d0320be34344078d0b09f645cc1798d010cf6300c17780af0156028c079802b17be0db41a2838506f63e2c67b883708ea04ec23f8f590ec62ffc25f9362901f0bbc1728029095a203c1a28be31a0e0e145f590fd04dd2fae0158649181615145f5810c97c70d14177802b17be0be41788d151a02192433b8b879f16302a407c2ef05ca00a413645ed8c9209ba17bc6450db90bbe67f82ef1a020bd46838c3d0056008c00e8c3b05ee34540148bdf0cee17b4688929117c517b667f82ef1a020bdc68a86791a160bd46838c3d079a33e41dd82e91a06018401182e518762f64629917319f62e1c68680af015603cc01586050b9e06243b887770e621f6440784b7096a17b400491650ade44349788d0f08fe304261eccff00c20b9417a8d0705de340417b8d1500562f7c33b84071f8e0d147c586a9181530ee67f82f70a0634525c3c2f71a2a018427c8b869873314c247860117ce340c68980f9187250ac67e8289231233fa61cc4e901f230c639a87e7183e1442616c061029d269627585071a160c8460c841b13492fa60ef8be8985313ac2778d0d2086342a0a0c1e700b603e40af8c29185a1cb43988759028204ec2b7800f184a29cc68a4c2d81f22a2654480649853079c02d80f90006001401b813b19fa3f448c486491a2a309627582f91fb9308e1a2937e984311fc30480f91a261aec28c8c1f897e3d6260dc28319fd306607c85071a160c842738510982f140c0308301150a2f6260ac3011ff130460698c0f82ee0192606c2f3054d2b5e0758070956b344c55a8425083a342456b8d0d09ba0c84241896c95af2ad40758d90956b)) (q (ReplayFast.packedGroup 6 0x209607e81ed0325203e07088078096026a3afc3b11f2d199e86f84788cb71b943af86f48caf1b949ba86dc8ca32654548462597162f22143c8cd050e2302035c06b0cae1894333865b1795189632b8625179d09e646688c1050a09e465b46258c4a195c32847fb805a0aec18392388c9b090432683568f8b0f3492e47c38052007412b47bd8bea07fc3da47a3856a0f741704791a22e015485a478d8f1a1e4444a87a30c0a47ba3d1cea1051232d23c8c88f052a09f4661860519811e363c68e711d8a1814761478d8f1a1e4413d8e790c0a3bd23c8cca70c0a33ca3c6d1eb1de116c609185b08e9b1a6438447499eb250ca34ec69d214d1d1e1f0937506d118a621b862888b31164917465582460da20e7c3e5039d19368d7862c8c7f0f8489645b1849600da2d6c113022a272a2d5c5ab022604544e645ab93f6044453145a3a46a168c2d585b116f5169e04184fd22d9168e91a8b9f246a16945c0458b83da3fda208c411135a26442c7899c8af707e49a044b783f2102a209c34125c9104620892d9131510462d1926887eb1b949e14379889650ba1b7c3e3121d0c0e3a9811a85df42a485a42979ea23e0c3634293856a1a0a148c24b02520da213ac3df04c71b8c87142618db20e1a118c30d22e108be07e93b083af22e447b83ef07e625420bac0452199050e0fb8a5482830c0435e832a81f3036c864406b8caa2d8c3268b66800f03e405c80b70166001c4074061859a0c9a003c14319f6001c07c80b300d6314c03081751a0e0bac6048d031a1a050413a837882eb01ac0eb8c528287001c07c806b18a603b468182e905d633fc6838143051a08bc67e4007800e03e405c80b70166203c07c806b18a608c467e817500d6314c27484eb1a22345432484108463089c07c80b700d6314c137874701f202dc0308c2904c508be113806b18a60dec68282970462340a003c06b18a6001c1498cff03af050c1bd8d05052e0a446818cfd044e08c20a1c06b18a63eac0eb4037867628d2003c06b18a61f1401b8d03000e05060358c532006075a01bc00700d6314c1468281006e33f41138cfe806f03e405b806b18a60a041368cfe800f341c07c806b18a6001c1498cff028201e403d8d011a1608bc01b8d0927ea33f40a181759a1a03c40ba4143800e01e4680822f00f6342c9fa8cfd00d6314c0a18175851a340a0a1c0f900d6314c07682ef19f500de0a0800f00060db401b8cf703ce03e4064806b18a612dc68180f101da343467d848502be462c032414186da00dc67b81e701f203240358c5300b21d0c7ee87831fa2050c0a08746828700dc67b81e701f203240358c5300b2001c0308d0d22c203c467d8d03106a10543e18cf917a620ca0a0c0f900d6314c01b8cf706da03b40a08cfa806f03e40358c530e9a050c0768cfb006e05dc2c540378b4e05d41b680370f7a03e40a180ed19f601ac6298303070a0dfc5f78d071a0a104c13083bb07ea0be4131c6491a2909860358c5301f2050c0768cfb02ea0e14683836f1a0245a45a38cfc82eb09840ba8cfe84c303e40a180ed19f61d342c48d1103be03c468684e90b02343c304806b18a6123c01b80c900b2098c2bd8471153e23b4130457b955e201c130c2610e85098e07c814301da33ec0788d0d0e9a160468785891a2200dc064806b18a6016431e8c391a16098c112417581f21d3405b8bdf0b0e1e7201bc1430e9a2f7c1498cff006e343c2bd8f9d200e03e40a180f11a1a03b467d874d006e343c2bf8d110c0a0a4c67f8783019201ac629838506fe05d45f78d071a0a104c109403781f201ac6298143052633fc39680ed19f603c468680c90166001c5ef848f02ee00dc9e78cfd1a12400c1138383165d0a4e03582928b171604687414380d6050a25bc06b17cd03e60358c531a260a6c68180f91a250c2e17d91f6853b503c80182e081f3009c0358c53000e01845ef830b05120a5414e80f919fe33f4682904f2006089c7e68377165e34242458d091a0e345428084fb09ea11bc688870d09ba0c8453b430b804e018414cc3010e9103e60358c5305120a5467f918919f901ae689806b1a2a305c68184b70532344c0358d15182e340c07c80b71f4e306a14ccd1300d6345460b8d030c92306a07cc06b1a2a305c68185031a26009c03080c70616306a035cd13004e001c14c863d0c7e33fc2c58d0d01f213ac35a85ad19fa011c1138fa7005e02dc20c841d084a01ac6848d0b08fe283a2d6cab71a260a6431e858b1a1a18fc67f802717f233ec030806b08fe126c2508d091a1e18244d284fb209e2b12035c06d00d6251a2c5c0eb17f90a666898299017213d427d8d0d1a16162c68185ad08de3d7c7d18d0909ba459499188ef09062cf22d6c2991a2613d468686b517f233ec2808d110c0a2efc14c84f52589162e14c830f017203146898283051e33fc67e858b08de41aa14ccd13004e001c5ef85ad1a060a0c147829919fe33f46828047044e00bc20e842708524aec3afc3590db916b6689802700c203a482785ad19fd1d360038c2c8bdb011c037458b9a0609bc11384b7851e33f2208c0610a021d1c17e830323890dbe1b78379968234121b7cbe51a060bf40ba8bef01a60db4030837f04ea33dc686836f0ff6453c03f905e86df03c403084e5150a413a0bac15f02ea2c3a181d24d2312) (ReplayFast.packedGroup 6 0x1e5430389d90ed64a3c4e7476b874e247a303c1171f1e1fa43f88f890f02181c51881171f1e1fc43b586f31572254410383a706a9181e0c08f990c0e4c723cac58d0f92169412d89688e53197c6d442a187ca0f8415086f18de2293c96589ca8de31bc4103820b13910a8653383e107ca0f743e4885d0b1a1ca43908a4713960a84536472993923194522470f832e065401580c308ed1bc6390893a85432984400893c84bf0f8415092a904b60a8412f88e518e5097e12d82a107ba1c3c12f83e504b60a843788721175e26b439483a320011c3e3908ae28de3096c150825f02221c844d643638e3e2e22150d2ab0de20d8c12f82a10dfa1c3c3ca810f022e04449a4895a8f2b1e5442e86f514ca2c123cad2c3139e40043d6877f1f32081c42e895a8e1f0a8412f86f106c60f9438787210e520e84800472983021e943d687b70efe30fc7cc892f040a511a387c25f06c61bf4087811702224d24390898a8de30f74378872111861c7c570934f189d1bc656188b70e3a2b249a787131599153e38f8ae086c70f841ee8363148e1c8452243638de60f841b18a590e4229221b1c25f07c20d8c527885d0f92163449d820718c90d8e1f083e504be0a842a786f30e4229bc904885d05aa0d8c2f68219127a20bc1028c4c8a9f4aac0c0854f149e227442e8a4b086a1fac2f08a57269e294a2a7c85d03021c8453084350a9e12b4a19871f14e10a8612f83e107ba0a845608a4d163216ce2d983a712bd16ce3798aef12be081c151c11120021e9c1aa42a18de6097c1f083dd25860a841518111040a1c8456e8b512002018c3d68729255605f21aac5af25c50a8e39089a085431c84536425f87ca097c4f187211409097e12d83e507c20f742d986f113b6272c50586f313de249c1d1806304be281c90491bb10ba1f2411d842f13f216342d6835484bf09043358ffb0f561e5415182a1063a097c46a8a088de30f741f083e504b61c842d9c9d9139227ac4f283350b651b2638e89e88b67272448f83a723560f0642e89de84b70f9495c87190e36096c6378c6913fe0f8458c81810ce62c6438783c10b6625821e0c6ef25de0cd480086f10f4a1b247c487b70ba24c9c1e046f18de24002327c41d0be211da12dc71904b61c6c5788b190dfa090c582853518de0f944f2818118d227fc377871714822bf432790010f4a1eb47c4877f0fde44548c881a88c9f1bbc1f092ee84b740ec32786ef16761c5c12d934e8c9f27fc6348c6f0c9e1c6c5918611170309045c0464f8c9e31e438d8b2298f31bbc0138c7396764d3c38b4c6f87ba1c6438d8ac295a321fc5684c698dde299e1f092a8905f29842d6893c8c1f183c41749ff87ca1c6c1f086ef0e324aa495c811112c122ae63486348b2722ac2c989ff0222299a391c149021906960c093c50e460692634d11f049e18ea633c2472649315633789e893a7274c4eacc5513da0fcc4ea4c65949a24ec4008a4a94cb0e444e7d1f11f1d2646800820527c1250e4a189cf022604445324943932224b408b894298b3043430e408b819a022a62ac3eb07d2275a629c3a3135d31469908afc989f4a2c38a872115c931366d48c690536366a625cda927ba3802624c96b188b1c4c4b04c439c8a38fc1408c8e9307374c74081571c2d0bc617a82f11d9115564d58967041224aa1aac555234e0d524abc957130530fe1f58ffe8be317c485d45738a6e17a42b94bb597162ed2459c1d9116506160ec8184912f225c7574c3d80f250f25fec28117f930ee24e883897971b445e54b7b81e22dea61cc2d1262130b61698f9285230f84148414181e20502614c5d526a5308630d94409837032ca0c4c1989e644ca60bc15d27e130560ce93ec901f06f4407488589522212412c1ab10492f0603a9416833307d40cc40e581ca2f02604c3e326f5300e07a8fe097ff13f49d343ad87be0eb25fec30f22f92fe6372938896a71074753483989ea20e25a5cb4b16a6178c5a84bf1a42e4e4226fcf732482137a5f7c25504b208a49da4beb81c2442a5f3c49721192f96070922c97c711a47b9857917c2192a5efc0511f2922ce06688b297bb0784a134bdb83ee45525ecc16320292f4e24e908c979f07ac381919c97971b643334273861209ca5e4c41d1f950e661cc83e906e50dc63758370973f0f948414373866e0dca320c6110c811fb621b87ed1f0d2e1e22b91ba8fdb46843f6436386c604ba0d2c11703492e0631591af06a92dee27c90ea96c70e1c0a64b478d5243f25a0c6df08561b724b8c44d0c6916464b88591168a262c2ce8b7a8acb17542b24b3d837e086211cc2b904710d5619a8354961f0e241c5830928512be673a8e0902be32f2573cec9077a3b52562c3b1219d2ade01f843928260222130c2610c952ad62eb81d503960f7c9d6428784f60a547764279850e09e2548c57f27412a260ed820e950b05b483c418582d2061253bc57f1af1298e36c834506864c9252ac111022a277a51cc335242128d667084c319bd28ce4858e2093f7437c23a49cd803e00a409649a7861242b24d2c0b71ec1243e014802d2636448c23248f78246047c30e48ef80a64282476c36122b1233681c870a91830fa41f98af8917313cc25e4895a7d23fc4608488f82da42447db90788ea303dc3a8483589da456a227c371089e1902419c0fd0325))) (q (q (ReplayFast.packedGroup 6 0xa7e11f919f062e20743cb829e94831dd45204a658bb6420a530c33b07fa44da1d1d1ad0746484a52fd3a1071129663cf911894af1b941f186fe94a70df49fe4a4d89d21442524d34f0d3e4e94360495992b21c844ba4a478e3a25d2520ca41148b2bd43908b5694831c745204a05a16628149f14a418e3e2bc251ac029267928ce7ac8b4694633cc479585cf1cbd287e9d1930e94371e7c36e4a11886e2baa1ffc3ff0d5a1c22502c62127ed27fe9d581d4835707b40d58214888b11142b2473f879a0652152c03d0586088c043873f0549278e091937884d309a432549df81f6053a4eecbed029d276e51a8c5e93b3093417149d5824e0dbc36d943493a7049c1b786db0acd273e1408e0e913322647388ca704f639e24e5cfb917b927260ef820e86cf049c1f194350db60d9a495c6dd079e5092472c8e5179a19ac5b248e58cbe194c5b047bf8cfa1a0c18394248e571aa4929472988ae175490d429f8ca60a7a388c5d70ad91c3613886198c32089c31b45f3880a17ca369c3fd0e991a4e369872a8cc301fc93e46478c8e19a4330867316bd191e323942d16cd191e33286608bff126c80445d18b46481c90484628b4748242324137826e17b22cfc07500f634a2209c6dd09fa10aa1ecc41307b2102a206c0bb18c6103209bc1370936089c0238069016e3e9c388836113950e0e49d8a5f09d60bb435c8692857f1bd42e44137844e011c49587bf044e126c4e5835d06b23f340238a7d026e4c2c4e483d283c32ddc3328b74826f502c0238383026e1efc7e682270936272c03480b9016a02cc3ae83b11f06167c2e88fdb00b611fc53e93d508e21284323846d0e5200bc9c281e1039617fc2a0870d08220afc2d18b8b14211e0603c807500f63532394c07f1391167e38d87bf044e126c4e58359008e29f430d8e230eba167c1cb86dc8b3f011c24d90b520da1efc11389cb06ba167ca07900305bd167e023849b1c46186c37785d10a0e1efc11389cb06b23f347ed8383026e016c23f8a7d0f023e0c03485c90b3e02d405c85f711ca4f540f081cb057e1b142d189e518aa1ca24c8c3970ad525061f98ac88ba3011c7c1806901d611c42e886490d891746023806901d602cc3df82270936272ca0583b10eba3e0c7ed838314fa12849ea864708da272432b81cb072e104479a8de71d1e17440ab85548f034cac9db45a39e46399479e8f0f1e5e35b403b82f90f0110462d1841091cb264420547bf8936089c02389cb12820ce413680bd08da4dd21fbc1e307ee0ef43df876f030d10f62a68041087922ae0cd9260870722aca05838311ca011c03480b71f4e126c4a08471123d22aea05804700d202dc7d3849b044e22ac9a289cb808e272a455c04700d202dc7d3849b044e22ac4e5c2590c264aea455c04700d202dc7d380b314fa089c45589c988da004401748ab808e01a405b8fa70c92011c03480b3016e3e9c38883610eba3f6c0e58fcd01d602e405a8f83044e128445549a18dae3162455c6c50c8e11b42388657072e17dc38689a10b3e22ac2d18989063a384a4d0cdff1c5638a470d8703125d2646015810b0cad242e4858a331a3a131c7124711a816011c03480b71f4e02cc24d8a7d044e191c236936f0e2225068dd894092bf168c50f45ff8e1217fa4a9c1b10dfd2506113906d04b20f841b3493b89d61ae428b492ba81209ba48fc0fb200a053a472c37f2815230e076832a916f0a4c27f911891572dfc5ca489d8c460acc33f41e1913a07840ed81e71c69227644e81d903c637ea44ecdf11bdd20ee1ee82b505bd20be0409256903701dc41d480b8ae22f72400c9d313aa2772101c6110482080a3f5d2e117791ede2f085df169d1e9e37190408f2b4e2c7b54781898e181a3b5c05b00ba383a394c6011d291c46022944a8c5b08fc50d46298b5624ac08b89408c0f13ac5f945ef9ade001a2e8cf370d6e3c2a2d9c709277a1c2a20bc19903950f069ce81ca854722ac12390a8854310dc40d862884bf510c2fb425b8482199451c424388064f1a101c6530c5906061d08c8c81170f9412d824301164b7412d808b04860a841f083dd04062b8c9778181022226b20c0cbaf030240043d287ad0f6e1dfc7ff84171f31080e39082428117090c390808a834b04441d193bf0e21022e1f283dd07c2097c42e824305420af40458bab140a2e1408b8219025e268410287290de62d42045c85d01162b7c4ed8ad5022e08640978953040a1bcc3948ace8117022c4fc9275124e0e8c4e785a90de627ba045c18101164b544c583a31321022e0c0856f0a6a045c1d081a5278a080c3d287ad1f121edc3bf87ef222a174461f911b0aa613b4262803f011617bc405873684870a8412d83e507ba1bf41218ac316322794593818110ba2c1437982a3278a0e9e1d389608547045c29a87a50f5a3e243bf87ef222a446c2a984ad010a10bc2708c508487090c1ee83e504b62c7456089e30b660a82121c25b0ed6181c58686fd0f02090c57b82bd14620f9415183c08f031dac12d8b2d0ed6096c3038b0d0dfa097c599878115ee44a4087865304be096c5998611057a28c45c082a08f03096c3b583e50c0e0f0415e8a3105470a8415189688ed7181c1ee83e510ba0a8455e825b07821bcc575895b0547081c1d382a287830f044f546078542096c1f283dd057a) (ReplayFast.packedGroup 6 0x15dc17b4145880a05141c749d38eba3e0c16f4747816a4c1a340c46923be1a02355c6ad0d56031a30fc747005d0cbe026832e8acf1c1c238870903fe274a128cb9704a2159c30f835916e9207e40f919e83072fcc0c1836893431b644d04c73849a445a625c26527b530267388e0502be32da5d9c0f10a511c5e3ba8716911b22346104b8b8c3a4f62209c61b288a104c5a34b798e3e0d9c2aa4b7191ca24024f2c71f0e422822428c8510e3e1c845dc46c98d9227924fac50f0a1627d2428cb210e3a2caa427c71f0e3a2582422c84f108a46644284b4b94ee2332599d1ff19112c9e45c86be94d329a4599425da17a0972572c67f0d02188425e425d84ba1c2a56fcc831b3632740ac8df6850f059c1434abf82b2001a505c44915e127ae0af8d7293b717bc6d648f38846489a3fdc79f0ff600ba446c6a9288a269c384487b90f622344794969964e25a41058a0a92d325a459389ea921743d489a81fb07a5103e1e88abf081d0c8619089db02b2242a55fc3d103ee0f5a55dc4690bf219f2546cddf1c3e055c744492d976624b24b6cadf12da31ea540ccdd1d1205a46ef4983a2d63aa435f482b954220aa0b5cb4b08c9058638a8b2282b7260c0ad816b02c235ea0adcd9f02b637ea415cddd1d0e396c4158cda94ff255c21a887c87e729fc1f983ef157529fe53f83eb151926d637b8410932b031493747fb8ff62e2a43dcae516520fa4559465190f619441f98995157d0b6e4da82da90fb21f45bc83eb07de2a02286cb710a192ed64b58721135d2c9e1038205164d2ece4d6820912d1291e0eb8989148e059c78f4ba7a0322eca5c5c4b90d0518965c58625176a177c5d34ba98bbe2dba4c3cf0d1de209dc76149859c4626124c0c9810e32261a5acc24d1811295e9ef81b714ad2cfe8a681ca8c7f18fc1269396965b173c6744adf989605a4a1049858c360e4e7c58adf005d0c8619083931bc125de30d902c8a1b2d9c59f850d16b125b69ee8c8a91831a5c4608d20850f25dc4b6850d12e905e61438ec082cf059c4d5850b1301059e284850f130905960b28edd02ce38220b2c17902ca3832342cf7325e21a12529ca5316590c1e18382ba916309944584ad580a62ea2232c05308c925e656a897896b703347de42c39d36350c1618ec8969700ac010812c8a631b94087835b0a612a865508b4b0f6e2d6a637c0350066001a634c0d3042531960628fa898bf18bc2f6836a98b3450c8b5870698ab4ff46bc870a96ef14245bb4c5180a2087a627c3af0715268e88f936f20591b2e4d189ae8aa71b2c2a94a55810201f41704a11886628423a3c2450e8d19b604586fe86cf08144f4425186ce19b42248250942b4a3c52a895a931f3eaca07924e8c53090411f8a148b5718a42d5898e9813347c31b86d9181130a64d291109573036c55c4c09a65230224f4c9e904162822494c92924f249cc5904bf581962fd2472c5f122bd098617e82608b63318c2d846738ce6239249dc0dd1275193e327935c8ae71ba42b9490f804a243a108c0db04212e662239122972f2e6430fc66d172d159e336856684d3187c134473f83ee1cfa461c2ff1185111e30b84468b3f01dc2cf4c038a7e30a2437c1e310dd1bae1e6925a889f1bac2274a0f89ce283a303c2ed0c0d2fd601f90c097db00d4601490f803e243a3a8c1710ea12eee06c8bba81f3077c07c42f585ea2fd2108c1df0421279e985930c872b4c2c1ca425184a22fb2494c9e71252082c5034b998cda2e6261fc15f13112fce0298466881b02f420645318a621b725cbc12713aa4c5ca1a432f85ae0cba563c6b10c9527462de912a8f7b2e5c3de4917922e2742458cd31158e22c47174ad396020fa45694bed87c60d941b5812326e92f3e4f18368979b09247a489e323d90e0e06e838289e313c45e74a67867a299a4e9c46f0bed159e2eb81271dee274c98a85668d431a843624ae981f62ba25bac6e10c662dd25d7c3e524cd2eae60590cb0e0d09be8c7826e975303fc09646a78c261074979465da38e009c956934f0e361c6432e8b228807100c353439788920e5a5cac4570c692e2606080b5065109be13782fd05b52e1605b80c50a550e5e309845d072d2e0634d91d68d4709bc9b892e884d71a8c135864a96ff302c35f4b758ab21b725b2c1f720792d0e36c8b4296bf009c5af4b618bda402431d4b5f805e447c223c4470c692d0e5a186368fd71b1c291c5230a3a031a3dec7eb175119ce33486730f792d769f58680872f1b8c1cb938496af147c29280c687f30fe41fd80c696a30e1c1c583f921892d3e04582e0965b4e8471d4af182522bc258ec41d25e12a4616d8a9105bd2bde27a89fa95e30484017426185fe0c041304aefa7420e3a571c0fb07152b861ee92de95bf150c9214ad181fa04b255cc15725ed16c619d85b1224e063c52c4aa1969617842f48b4c95170f9404b85d903a12306a07864a90ff21fc545887f11822ae243fcad107d221fc5504a91809a0962530d2b307fa44fc5308a911c752646a0a899095bb17dc4664ad58e3225d23dec65d16b9097e3de825e8ba747042e94acf86b22cba566d415165d2b060f7815293b7276c90684c1098e3182523ca4712ed27fe4ff81d294fb0d041fe935725f929be46681430e1529b6071832c94cf27341b44797a0a61b1a101d1af0405)) (q (ReplayFast.packedGroup 6 0x1ef675d816d1b610b8637e82e105c60bec52d46cd9b62055c70146cb948e3aea34fcf2502da377a34dc8270b8201c403780b5003a0532292c52502ae058c6ed45259af605b470d451f9e4a05dc0b6816319ba377ca068e1e86cf27a4103836688ab126c8dd436786ce2c921b5ce7d050639da12ec58102a1015e02b825d0e0218f436583e114921c7419ec72112cd097601b87170dea1f2402b83e11492183402b83e1064e1c5c1f180370f92086410a896d15be0a6c1478c9918fe055c635421594ee2b3438540578e2e00dc1b583690db20cfc19e825d08aa08543e4851f0c962b1c34f860d0a4a495402b8a6d10ed149601b836b0e2e1f241b4860d0db20cf428f864b0d3e1492306c4a1024e01c42be8b4b0e151496385882b10ed147e8ab8128842b0cf419f93751eee02cc05d80bd004e4da410a80692366101c422445588da11cc093434f84161a4a101c203069e148465492470c2a25c21e9c9370f7a2e8a1a7c87304ea080c22a924700a2013443982b700421dd41ef804700aa08ec0408b3b251a4a243798b2728661b345bf858d0a0e2d5c0c68143039638ec1e9820124da0cc437a8391069e1eb43f788110a3e4cdc915906e8a3f1c4c3908b1f0c1911561018229010242d402a84430d36352c292851f10e60adc22a8b57237a2f34129469b840642d411480810d3611548b48cc70d891a6e1018081045242d4221805522821afc34d86c7065e45cc0e589e304a51b0e82486c294c3477c86d86be8407080c5304b278cf22c9a530c7751675080e36f820310e6474c13a8615216a1e44402846128663e8419d8a611795080e101825490e708a415d916910e52e2e3898b348407491c028802107c61d7ca078203171602e446a847697170c2c3634203a48e01441f1875f281e008446a90da8303080c0c044db9ee63aa49ae84da9353186c33f9169059a26a412a4257809a0b6412b4b4b816e02d42034acd83f62d2a523c16302da05dc7018db1281a32c2418c4e7098220c251ac7c7247d269e51a8f74926f1ef45d3482782a2054c00e882683071b9421181829267269c49b893293ff07c40f9870a8d0b03043424937863a0c5c49b49d5935e252c1f78960934f0c6418b8966921f437c5d548c197421c545884893924a265a415c89305fe1a1605a832c86df26bc184c71512c1049e1db8d030d0a049c12886131056243c3e44127824e1a149b48d0319f20c2401b836e86134da41ac88c100aa2b3412b906d045a0c22460d4350dae20aa1b7c3e306de27548db833d083a00bc02789fe877f0efc75f8f09051a33721dfc3bf19960a5475546859a061a1430d882b86b21b941848fa9018a27ea342cd032466482467c8cf7024e340c37286850db61b64415841d221a4bcc062879c90573dcc19f81510db600dc1a6922f105623045a38527043210242fa8a4712da19ac338892917a21ef465248c18db22302342c6e506d20f84342855913f62f8482488768d0b0da437e856b0dae109c184940f0d09243e31d86a7121e09b4062910c82531c244d38706824f04a40938cf8877f0a3c14d8cb086131b9436e842725e504b6a07840f0612493a094c62f06c20edc09480250036008c05e812d04da1f242b083bf10ed04a61af836106b6340c67b85c7236e04a45c54aa1818a4112422c96d108920ae10c8a4110fe20ac55084090bea256487a8e1d1bba055c743482b948221fc204882a9a07260c67d482b843217d44154d01881e0bfc9274acd86b21b941228f47159933fe80580c11eb92cfe1f1862f0eba01c401b8369016a039c59f4871948221c267ed1cf0979336e7748cdb05123c9a67dcc5924ed320e3ae8c8300e132967378ca5052a3a5a67cc5c719ef1f241db4ce985fe1c22139c27327fe1c22651cadf12da1f04457829b0506055c6404b999b46328c0ac8dfc959f1b945674ae3995e11e2504d2e702564dbc57149f5a68a1c5a16fcfc71f820b7a1d7d18f075e0f42127c247005e093c5cc49ef93de27d45044b0fa6de2c3c0174ce18dbe3d1a391c3450e45331e33b867926b5330e9b78b7497972f2c9ae8634940308145004a5f8682297c1e94cbb956a50d2629d2c3172d24f638092768bdf314c59445a18e2a2e821d5d29f12350e9e2d785a112b50e861d383ab074224f21d3c3a7149d0d9619c8364858b001c2f782c51b8532d638e85aa926308fc1208930995f4b9c5a94cad868a4ee25e2d2e718052d9e9b59318909f213c5b3896696ef1c7c5274b678e4226aa26fcf7309be13823cac6210f2914362868bc516ee2d9a1c5c38b01f64e32391c5450e4532ae07584e28a4717cc2018b8f0a461e5a34ec69d0d7d32a62ec8093250112e625c802e993b2f7c64dc02d25450d1e1d682b9072908e61a38238874704541d146418ca61902530c6df265508e63118238828b0d140a249d994c21c5a375c3e113b1111629f8444878f0f1c3754bcd81762f32278c2f909e12fa606d8be8941f106c50748b7852622dc25e4c8f85da4d8252bc33b14ad32361ef92ea99171d1c4174b0f82922c3a577c34115de0f4a5c0c6150d062e049f24c89818a3e7a4d1c45d0892268a4ffc5d7003a04944ff4c8788e600ba22ac45508860eb2641c0e905c531e67598ed504ee3bfa5f9c6ef172d2fc60f48bf0972f1c5c59d4577a1be00ba17bc7090e16) (ReplayFast.packedGroup 6 0x66c0d1819f158e36ea033c0df1a8603ac76d8a511dae131c39f8edd01ce39d430480e91d961aa406490970e821f9c033851894a303a4765800d0d5203ac76d80b9185e107424d938b08ea160c77090e70d761b145224913a8463b6247ec0671db503c673a80f1197923ae07181008e7f00342be873e902313ac408473f8e8e00360758edb1dbe00343028e7501ce03b457940ab8d6a3b82033c6bb1dc1003676f800d00ce3b640558d4301c61cfa055cedf001a019c76c80ab197a03a439fc8eb1d9502ae0338ed901561aa406488eb1d9603b473a873f1b7605a40d1909b183523ae17682e71dc619e4764473f80ce3b640758edb09d21aa40648c310e7d217e0cf8e408e7f39d4019805f0d5202d442f8c1a80cf03ac76d84e90d5202d403387e10fbe1cc43eb87390e7e3b2c07180ed01d2350c73a8cbd0986488c0198c1b1b76217e6088af9151a3b7239fc0eb1db630bc17582ed05ce3b547718ec910be350c26192191d3608a439f8ed700aa2ff465e80e711d6294473a473fa47e425c2e7819b0e7e3902475c0b90166107424d802f08ee190c07f485f861e037c08040678d5203ac76d80c90a22130c6a180e300ce3b2a006c0eb1db63b7c27486a9001a350c06f80e301c23b2c0338cbd00b239d40758edb09d21aa406487dd04fe206c0bb8af91c82479c76e427f80b21f843ee873101f2000c032400d81d63b6c76f84e90d52032403a800d1c12016c0f4827e801b02e405b80b3001a39d40738c0115e511ae3f38067954e3b82006c07501d63b6c76f84e900ce15bc23587c701f2003442f8ed9098612ca42fc059197a3dcc2508ee10dee1974489446b8d5203ac76d80c901721cb43ee8511098e130c76b8ed9221a3dcc76e849b197a00cc60740679dbe077c03a80eb1db613a435480c900ce09fe3a187dd167e1442033c6a9016630bc02c8cbd01d223ac25080671dba217c47e816d04fe11c423585871b763dd4587940c8d5303ac76d86a91dba12362468ee0969b2b346dd46a988fe03ac76d80b9016630bc7708491090632f476b80e901be039c024841d221a49547658d431cea11dc2c085791dbe1aec30281df1c12016c5a682eb05da0b9c76a8ee31d92190c87383c9270a1aa25a6c0eb1db613a403a80c90e4e2cfe25f84c31eb23b62354c2eb1daa1aa47d64b2783463efc9e84b1fa0123b5a579ca771d952bb62458ee095d3124c7704acd8336067c563c8331c812a362c089de81e32be40b4857f15d236ea075c0f11d9603ac53bccbd05363b82528d2231b75262e73a8cbd15f205a43c78dba8c3318648ab4923931608244914a478fba1e0c06a860904260c7490e4a3da35e3fea516c1f3201526967be89a50cc241cc08645559b6e31ec13d8dc086cf0d9c2aa4a21a6de0e1a50cc5d9175d1fbe3ae88768aa71fbc2a949e98676103a4edc33b1a012616066925892e3106c2628835269a02224a3c6d70db2043249bc5632705247e480890e858b0b144ed484580f242ba408c6b50a251ef63c38fd11fb22f72366c19f1ab51b2e12a8c2b0d3f1a7c510824114311a7e5108a3c8d3b445c85a80550dc209244c2847326e916b61d881268b471bd438b451f8a3e2bb2292c111040e4f0228fc7211699116e3098447170e18d422d92f327f2168a216cf7328650dfe041837f085a12f405c80c30d390ede07a922486ff42d427991d685d33b44174829b05123b32174cccb050632fa0adc3e307c24b3a02ec52500ba0ba41bf862f076e056c250851e876f0ba402e837f1fae02e4059862f188e0edc2508f251022058c70f80fb21c245e49e6437f85d214941db805d04021a7c546837f1dd616b40ad42e98a4a0edc02e828f05060ba436581370b5a251a365ce9d06fe1b32174c52505060a3c02e82e90c5e403425086ca82b709dc0ad451f8a3e3baa365c6cb1d391a6e2118bde8a4b211434d8ffd1f0601741db852506fe251c3de827d0d3d1a6e42283b700ba30d434d8f0706fe05b47668dcb1fae03ec48f80b30b0e43847848bdf04fa3aaa422c4a110ce18bc038806f1b9602d400e815720aa38421dbc05d05d20eda34dcf0702c638420adc2831d7d0176629820100ba3fbc0ad84a100e201bc05a801d20a901763ae8f1502da058c6e98e170c5e247c7eb80b7017203a40758f1308fe30dc238858922f23c64a14805c85d30ba437a405d9dfe356476a8f170d7601d402e42e98d360ba2408cf2508e205b40b18ddf123e387a34dc7c90b5b12842f642e98eba16b43e490ed1f621a6c422881110ce18bc037801d126e3ae469e8eab1d6e1b3403a86bb09060dfc8148e9d1d7a017602e82e917d124de313828f1e0521163e484a1108a16b43e48fb1264643b4433862f00e201bc05a801d126e415436689e909060a3c782493796aa082c579469b8f921a6c4b886cd0b5a3ec44f48627108a4c8c4948937076527a670c81571bad25c67f787c88d973aec365816306fe380a4a3cee702da36f22d6c2011d7e16b478482771dd6147c25092330c5e1604546451f9e4a147c0b1837f1c3d16b63ae8d5f04023ff40748a8d1bbe01c4034816d0346007479290ed0d3640a42e085c31e420ec479393a10c0a072c2d689f8926f1284439c5ed167d2116408882780e201bc05c8946902312843e441d183aa074407e94048c5318a4528823d1459))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8058e7482e3000c73a817103c607bc0a990b716cd05c60018e7503de05dc76b800104ba05343c7801d1b76160476e81711f7632f212ec1e3000639d48588ee1004e05dc76b825d1b7632b40018e7503de2d8c20e838d14423b74024817119790a9618084ff20e509760bb8ed703c6000c73a8ee1004e107402990b11441086e10d8c9c846b124477041e3800205dc76b8a870201061e06888f1011105de000817708fe12140388cbc82ef350c0018e7502ee061c0f180bb2015078e0018e7501e2131c06881e3057a43bc3a087e70a261acc67f41e3800639d48588ed501e232f402c84c701a201d400082350336425c39b87410fce144c359832917120b9417d874303ce078c7048e4102060f6487a423580064b3c73a418795e605de6a180eb008e011474d8dbb1dc2189c04684c7007e05dc3e684a1087e153476e4177800639d439d909702db066c0d0858b1c8104d692f8e0881e313ac2748ee3277a3b7a075c00100d100f62638ab68007000c65e803d1b7605b476e80e7894202360008070807b000c006ccbd00023f5a001c20100be05a40bb8af91b763b7407d80030b020e2c12e400380be08040bb8edd01e23b7c0b48dbb15f203ec06986db0db2000c6a18033001a0e0419c8ed5126e3b5c07d8c2f0b02053c9d080bb1c82067c4b88ed9084a500c5ef864b1d3619e41528ec8801b017c10081771dba05a46dd8af901f60972001c05f040205dc76e80f102d236ec57c80fb01a60164001825d03ea39040fd8ed50182012c03e8edf03be03ec1b6834106860ce49b7814b0256066c0068ec905e20ef401e8ad90b9e109476c403d877a01dc2f383bd00ee061c1fb87730bd5003615d82d10469000e36c8af9185e16044ee4001816602d400680e71cea00046a180df197a00f40cd800302d2262c6dd833900962822001c0011a86037c65e80e31d96000c76f80e71cea03ac76d86a9019204d4764808d046b0b4c664413580b2077c30284e900f20b9c61e8be90f120c74109408d8002350c06f8cbd00b2038c76580031dbe039c73a81df01d63b6c30284e9001a1b6436d80c9016e30bc11a82bb12560f247208ed500ee1054a0e403d8002350c0718ecb00063b7c0738e7501d63b6c30284e90d5200f4235878a807b00046a1813501c63b2c06f80031dbe039c73a81df01d63b6c302800d019202d4108820f082a3b541c0898a8003000c76f80e71cea03ac76d860509d21aa40648075078e14443ef87dd0fc61ce43c4838304220224000803d006603e474d8cbd1f063b2c188808c87070e0c6dd80e71cea02d456643c781d63b6c26383c71dad0e0e0758edb00063b7c0738e750c0a13a435480c90076068c1c18ed7078e4d4404443c781d63b6c05c84bf0986475c76c40e781ce03b4080438d820a160492f4383898e4d4484b41638b023b7209ac0eb1db6000c76f80e11cea181406f80c91c122be454487870e620e0a001c0030e8d019e0c28e40800700340758edb0ade000c76b8067026a32f452e872d0e661d643c4857d0b123b74704885317ba3b547208b9303ce04246dd8163104a39d20b1c609115641fa09ac06700063b5c2b7800d0d5203ac76d80c9016a03a406f80e71d96350c73a8075098e15f42c48edd1c12182402d81db164e181c6dd8ee3008a04d439d873d1fa21f543c48bdd0b6a2a247208549033643dc935413581d63b6c617909721de066c0cf82c11c823b241e3813480cf019c0738e750afa162476e81631c11019e65e857d0b120592001c56f000602b492a85891dc23b747048067071a146465e8165079d146676a841d001a1aa40758edb016603a4073804909363b2c73a93052716105435d887f0f6a2bd21e7c0b9016e02cc1e78e7522de04021e7ccbd01d63b6c30483830e5a1ccc3ac878910262f7483f80f3115639021c1ccbd0d52306c28c406781d63b6c2c48e0924aa3b74770856f0d520e0c65e8165079e214c73a87630c121ffc32e85b88007000c2be8edc8007000c006858d070632f4033817702ca05c473a838120fa36ea1c1c00d0d5203ac76d80b301d2039c0248ecb1cea182420e849b260a4dbc9c58fad0c7a1c0438283831dc5019e001800d197a22cc0338e08916703ac76d83cf1cea182406481db10a61d8c7e887e70f0e41dc90e48538ade00345ee92651c810f3e2b7800d0d5202e405a80b72222350c60d872d0eb20f3c7048bdd22a239021e7c00d00cf0e0408290bc800702e405b80b3000639d4073916f15e5000e76a8067197a000c7d88edc8007019c65e80e91d96105417581dd0006350c0758edb0c120f3c0b185891c110f3e03a885316b5019e0ee80031a8601d42b7800d0d5203ac76d80c900b200cc2be8edd0c1205dc4758c110e5a1ccc3ac87430f120bc41f688b320fe45dc720819b1c120f3c87c40038d5203ac76d80c901be038c0708cbd1d9639d420a81dd0afa3b74475800300cd23ae304817720963042033c17700b207745dd8a46801b019c006851991d6350a006c0b30172003405b85191cea45bc765806714ed1cfe2738ed88a33019c65e80330e7e3b7400686a901d63b6c608872f0e72146476b8a51097e130c4894a51819202d49118b4d011114660338cbd0e7e3b7401986a918221cbc39c80eb1db602d4263909724462d32033c0b501be039c6a18e7500ce) (ReplayFast.packedGroup 6 0x350c034800d039200140de8d43211230bc84541c98096087a0decee1000201a40068fd7001205d465e8ed71db2106c23f800317ea032c262819b0876189c6288e9a83570b94063400d82623b74006804500a209e2098c005093a05d2006c00d0ade163403489b4801b00140ba849f1c123b640ba847f00d2000c65e800d00a61cb43ac8bdd15a23902029ccbd0006306c08082791fca350a006c0091dae00e40ba847f0006066c5fa8d43037a06cc73a8e4113963042004c005092e05d2002c0011db6072476e80051dbe002430490671ce900260028edf001a3b5c76d817500d2000c617800900a638240d584e71db2126c04180f10201014e02980fb043e41f49e9813110c60ce41b285850d3506ae0028edf0012003476b8003035615bc20e85012196511c92541ab8012001476f81f3001a3b5c76d81750006000424d85011dc232f401380d7018e0b948c081ab1c8100260068ed702ea126c76d8e75001a3b5c02981c91dba05d423f8cbd062200241898d428013036c0008807097e134476c84e70a221f843ef87310fae304400484b2862332f476d8e75000a3b7c0068ed703923b740ba847f0006066c0198d43036639040ec90910f0e3f441888e0917ba1ef42b79447083a432a019c0db000600cc60d872f0e7202248ae84bf12250c4600281779efe3b7a002c1c91dba3b6c0ba847f0006000430084e90622066c7eb8cbd01ae001473a93e90f0e1e2c39887e7183650ac2888d431d3612fc1978100800b00040bb831103363b6c0e48edd02ea11fc00181e90ae20e0c65e83150eb20e0409e8e75000a22521c1c00d1dae126c0ba43119db6072476e800d1dae014c0ba8069062239d410f8e0907020c5424d8cbc862b15c423f8003062a3b821c0c0030eb2202c4128e40862b035c27486010fba1fdc28b866f0b710c4e034800315a2217c493431183be3b6c06d84e903923b74300800d1dae05d423f800300023f5c65e805904fe20b428886b3097e442c6a180750066306c475872d01f20b9418a832d1d9509fe0ef80db00061f843f1827f0e621e2460d942b18d2350c1898e9b1fca3b2a15fd10317b9003600681c9085e05d402f84aa83933b6c000831102ca0e0476b8e7501b605d423f800314ba1cd43f381c907060afc76f860514990e0e00084bf098e201c6a142bf80d215f415f41c980060e0476b819b2186350c0e381c905f50e0624c81748653403c13c43119db605d418884991dad0c46188901319790c4610c8003033606f418841758dea05d2188d0c31a850bee61786fe85a7000c0e141e38e62070e8178ee082eb05d403485cc82eb3b7403486f7073d05762b7857108ea140476f40ff8006297439a87e70e661ff42da88310ade070a036c6090c0239d476f85011ecd01a677080691dba01b476d800300021bdc07f86090c0239d48338ede81ff19744d6406980da3b6c2a480010ac6156c76b80ff0b7a01a425f815d02cb3f5c65e415d82ca000c61780d70072297439787350f961f9c21c843f0832106c76c8ee1010620443138ee31d3643a45ef40ff80da3b6c0ba80ff0b7e05720e1cf731db105d60368edb0ac63b5c0b28549000600044ba93c9197a00e452e872d0e5e1d643e58439002a106c76c8a411ee6513c4bd856f0b023b7c2f2813d1c110596000848502ea32f20aec5631dae000c2638d43239232f4242897880d301a400185bd0b8625744ce406980da3b6c001856f01fe170c4c085631dae00042638d43101e012c4038e75033606cc720815d00d232f20aec1d901b6000c52e87330f12182c10740ff8ac63b5c0368edb0a92000c00081751ee632f476c848500722974260841b1b3a1cba036c00100da423407f815d1db2070c0368164838711fc76b841b0a92000c92890891a8600fc26284390fa21cd460d81bf893e32f20b2c16500021dd427a852a82cb000c2fa89891dbd05760368f5881ff01b40008be680db000461780ff02ba112c029855d08ae506c3d3808b210a01b413c415d89ea11140008c2f1dae159436b86db0a7a1bdc57b8b7d08fa32f4770864b004e05747bf908102c9057637b853d0db61b5c70481bf02ba39d20dfc0011ed208c40b2cedf0e162fcc31240ff897e15242b180ff167a1e9a07fced7110a32f473a8aed01fd057628d847f1dba12fc2a48c2f00723044396872f0eb21f2c21c801508364ce44098ed90c9615c433c8edf28a617d207fc0d3093a00e400180650e5a1cbc3ac87cb0872106400a84f508ea15bc2c088131c11000e0ae8cbd01fe000c73a816503de000410e40ff800639d407f821882e313d429640ff8386000c73a80ff1db605c40ae8cbd185e30ec2ec84df0b0238240ac8dbb037e1bfa0e1c0ff093a3b6a0aec0ff1db643b40018e7502ba404c6dd415d9dba000c73a815d282238220b8c0031cea05c40de8dbb038632f40ac8e0901fe240c76d41c3800639d40b881ad037a36ec0e181c501fe3b6c8e484a91dba05748328e0882e3000c73a8001042e1d7465e80031cea07bc704815921ba36ea07fc0031cea086407f80031cea00040de8dbb02e232f40ac8177a0c63822075c04301d505c63ae80ff985e05dc76b81711c12078c05d80c305a632f40b281591b76014c2b1841d0932443423284770af2184c32b80ff126d0b4e0bb8ed704bb000454341e383c6)) (q (ReplayFast.packedGroup 6 0x2e120bbc0ff1cea046476f80051b76068c0068edd062207f40b387530625059e3c3817681ff12b40b380ff1dbe07cc0008cbd1dba020c00281871c82221c006819b1e7e064c08489a4830f032c0028dbb03421d441cf81651dad059e0b3808d893e02320b3c25d1dae13ec76e80051b76000476d800d098e066c0d08e4103da3d943308e0902ce3b7c2fd83ff117d059e06884e90ae20e3208cc4ad01fe00146dd803b1dba000c00080cd03be068c3018785001a12fc24f93ae81ff32f4065804881ab000426680ff093e3b8465e80d51d960cbc46340ff899a4eba044c49d1ee60e6c3ad873909f61274234800117a60ca473a88d5252d012676e8ed9000a36ec65e80350006012476d848f0c0213a42cc80ab01123b5c2a680fe81573b6427f80aa81133b740248edb0c0232f424784e9000600146dd803500ca1cd43f38511097e475a033c0051b7607bc0fa80671ce9012676e8cbd1eb200146dd80350006000425f84cd0996350c76b84890262066c0d181a11cea4924720403d891200ce2a6896e802b0034034800d000a36ec01d80030262306c41484bf0e5e3ed400a8ecb00aa00cc5e486330c963d52019c4f90d7a460a00ac2bd00aa00146dd803b00060b047649025248e08a41a6939f0c66046418380f3273219f2006c049020201240028dbb007a03d470480150112061c15e803308fe003420e83a508e900ce0248187057a32f400a816700aa00146dd803d01ee390403f80f51c12002c07980891db6034401d8003000204c460d84bf09861cc476c841f27324fdc1148edf1d9213a40198e75054a230c7718ed503d621120b3c01504ba02246648167030f32f40028dbb007a03d470480150112000c414847f001a10745508474807b00146dd803b0006005401e8165009232f460d872f1f6a04641a6811b0a9220a415e8131097e02240b3805520e218cc0c38ecb05824094764418780024eea0b3c2bd010a00046648b030585012612e8014807b00f400a8003000a36ec01d8edb1dba3b64261804904ba32f2024c48f026100f676d80051b7600ec00182351f6200560448edb010a000c76b90c3197a005423f84811dba01247b984dd02cd005676d8ed70006430c65e80051b76061c76e80150a92128402485c6802b425c39d875301a200ec01e80150235061e84b873b0ea603442a69079002a00f2044cedb01a200146dd803b0006022476e81871dae12042a69097007a1cec00a8302830f022476e86b31db600146dd803b078e3b6426184e7091a061a1e3c16500020e7c5438cbc873f00146dd803b0006307c09840899db60e7c1e3804981a200146dd803b000612842be85811dbe38241cd80f50eb61ce47da90970112046c76b84bf0a92012484343c7873e1acc76d80d1000a36ec01d808509423dcc76c84c309ce022439b87410f8e1f9c28a83c71596495473a86051dbd0f1e2508f731db23b6c0018ed709ba48fc12f8edf0bbe25fa12fc25f22890e7e76d80051b7600ec0018235997a430c76b82350262130c76c82bf857e12647b942359db608d465e439b800a36ec001856f0b022534704438b89a23d6215fc4990ade00146dd800302ca513c2c08edf1c1207a49c88f7b0e66306c7d88cbc806700146dd81a30c0a00ca0b2c47f00020afc1c58164857f11fc0008edf07363e8c15f439b9eb211fc7b9856f09f6000425f84cb09a23b6c6a180d109d20e347048fa300190e3603a80051b76000c00080f503d23f3c9c882e50eb6198439c92231ce90afe65e847f1ee615bc0028dbb006a000c7208f59097e132c2688edb001a350c0688e0903420afc044438b88fe0004a278edd091e3b6c2659372870700146dd8e41034232f4065800300023b5c86187511db62f4c76e4381a532289c0cc436583b600146dd81a3000600049e8875b1fa21ce43c39223097e131476b84a526e6261476f4313800a36ec0ce80f700063b7483c8312865300146dd84bf099a488c6a1417780023f5427980051b761dc483d81771d96415c17f8ae682ef07640008fd5062a000c06c820d041e3b5418281771dba109424e867f0c36436a0bbc3110c0605da18ac00306020c34765820d1da90c460028dbb062232f4069875106273d3c76b4311800a38246dd80f700063d4476b90790e9e1d645ee856f16d5083606c820c85b3173c80b4299897e130c230804f1a85098601380010a2e2a9c35a8ecb05323b8a10fc0051b76000c0fe81f303f2382473a8e41033a2a220e4c261020106f625090a2833f297441e883081ff12ac07f4175890e3b8201cc039182102ae0558ee282cb3e8c65e416389a23b64273847f093632f477080d7007e1f743a182e506520e6a07dcc2f05b101a67a88cbc807f12fc268873f0a2100ce0658003183600cc3998edf0f122722006cedb197a123c0b140099ea23b5a002c00302ea11fc00280091dae0034034819b01f612fc2668d43007e06fc098cc1b019642fa07dcf59001901a60068005000201a4266880680d300040b28d4300d203f4720817508fe000c60d872d0eb203ec7048bdd0ade017c002800d0012040413c8131216a1af44d49402826303f4720817508fe000c60d872f0e72032c0048ed7007e001400684f3000214ac25f88e101120af40cf8b89042e39d2034c05f00d2287413c400d801a04c476e400d837a) (ReplayFast.packedGroup 6 0x21410080171db20bcc079905d00fe01f472081cb13e2350c42084c50a7103ce76586871dba3b5c77084870d6e127c3608a44802b00fc03480851dba2ba406980051b7600d476f81ff000200fc27b9155010a3b74608872f0e7203cc6a181a3010e005416140f38e5e3ed439687990e62034c0028dbb006a01640ff800109ee455476483e7000601f480f80e52156416c82e82bd03363b8c1728ecb181a21141549147002607647c8403f810a3b7476f80171db200146dd800300023b6c00680db0c12350c03e90ab1dc603cc65e8035033e123c60885991dae1cb439a86b9009e1e643f38ecb007e02748ba832f057a3b2474d8223181903ce0428edd1db63b7c0068d4301e2036c304800100fa42ac77181ff002e3b6428080c705ca0bfc765893b0d721f94507880d1dae1a3c20e849b214903c623f91c8810b021476f400d800a36ec0d1800c81d7472465e40d5a392350a050ca410be9026e01380010d761ad47658f711dc5021600b8ed90006000492a8ed70836012476d80db0982021423f84a1197a3b8452e808988761cd43f386651535021637a857d0b9501262be8501093a097c2964017800a36ec00b80491cea02146a181a3001a1274044944f1dbd02260248e75010a350c0028dbb034602240064085809239d406a8edf03be3d642668edb01aa134c0428ed7000630bc04d819b01d602843968a5d197a19b47ef40eb9eb2133476d80491cea035476f860509d2036c25f8017152e3dcc28884a104fe32f206ac0170afa500c61085f48137012473a80db00063b7c04d8605041d02ae00188428137021476b801700061e1c3c187310142297465e84a11ee5012600b80491a86026c2668c3a8137021476b80830006000476d809b197a016406b8a5d0e5a13ec05580c70b4e19840f88edf1c823b54274881b05f20bc433c8ee28157000400180831db602ac04d84fb2806035470480851dae32f452e873101ae016408080c1000203c417f90571daa301476440dd81823b6c65e80d700b2000406e8ed503ce0404078905717223b2206ed173020103560f78153039241ca068c0051b7603cc07a81348157021476b800301421cb452e809b1979028600b87590afa0e6c76f409b809203ac6a14049802e00146dd804921da05b400640498092021476b8017000632f4065857d1dbe0e6c7bd87330385012654b8005002e02146dd80491c82068400690ed197a3b5c0208003026212fc1c14049820e3b7c02480898112005a024c017009238240838edf03d2016c03a80011db60034068819b09d213ec7b9866108fe12841728faf00a5021600b838b057e350a024c10324bd005e0428d43002e0e2c76b40178136066c21284fb0092005c72080a11dbe07940028dbb01ee02146a18edd097a133476d888f01a9026e0428d430092010c0508edf002e390476e80051b76000c000809b099a1344a178edb1dae1204300854d015616d42dd856f0ae21bbc704895f1eca067473a40ab800a36ec07b80030ff23ed483c819d01a901260508edf010a350c256804902ee02aa06ad0611ce9028605080851a86035404b80051b763b742688ed70a9a01042668edb090212fc00b8e4101ee000c06e8e9b01f641e43ab87d11dc2189c21f40fb800a36ec000819d1eae39d206ec0a1010a350c06a84d301f503560028dbb010a350c05084d11dae133476d84bf002e390407b8001185e035404c819b01ba20fc73a40d5800a36ec76e854d008212040018043009a32f474d8a5d0e5e1f2c7da843f04820472050c4fd010a350c00080a101aa0272050c4fd0142035601084bc8157035476d40a181423b5c0428d430002026c0cd80dd1cea071405540dd800a36ec76e80171c8203dc00190790ea607644478edb02ce07f418840ab87ca0bea050c0851a860004617918710ae3d14885401981ee0674910907a802f02146a18083000a000400c8edf09fa07e40638017033649840ca8029003a04249cf809911ba0ab41ee90ab05fe46e4548401781fe3b6c76e80851a86006476f84fd23b23b5c24080051b76153402081f90002020c06380030142382407a90790e9e1d5c3cc87d11eb212fc21c8017015622fc0d68e750c122ae2055c2e507760adc1558ec88143006476f84fd010600040818199217a0d045a8401981fe3b6c0428d431dba12b40028dbb000618040bb8019014206b473a81df084a036c10787870f163f443f38c171c1207d408180dd1dae13440b2882d0156020c0008119018d037606d86010006077c107878b0fce1e1c3a98783010612b40028dbb00021204542882d0016003c05581ab01f1028600c80851a8612b407f8edb02ee3b7430080051b7643ec2688ed7285e15344fc4019810a350c25680ff1db605dc76e860109d200146dd8003033643ec25f84d11dae153424080190a221f843ea8bf30b75006607f8edb1dba02146a1819b095a05dc87d84d11dae12040028dbb008212fc7ef860109d205fc00180a1013e036c06e8e751d963d941688fe51c123b2474d857104462fc400c85d282ef32f406b804882330b940218e33005e0af41578221113a3b241539365062903fe0428d43099a3d62042cedd000a36ec0018001010a03fc73a81a30232003476f81771c8207e47a78fd51dae15340c38e0901ea307c84e41878702066415b923b140a))) (q (q (ReplayFast.packedGroup 6 0x5c76c800b1dae002427681df00f600146dd8edd0a9a00e465e80431c82019c00992990e2205d40048edd0c062d12033c0171db201ec0058ed7001213b40ef803b007206fa02fc7d7145212c2021c0f7033a173c542803fa43e305201dc001007e15bc01d8cbd093e369201dc2e5001200ec02f847f000a36ec000849d09ea3b747708c17004e382402180c680bf002c02f8081007e15bc002800109ea424c2948c030b8d010e00b8ed903ea4fcc033403f8146002c76b803f1c12010c65e806901021604576851e810332f476b800900063b74301848912e901a60028dbb00163b5c0208009000611fc03287330ffa127476e860322a5010e24f803f1c12010c76580691d920bcc5bd8ee280d300fc70480431d960b940408b7b1dc60be476a81fb20bd010e00082eb05ce0bb476a8ec91dc60204840403f802e3b640028dbb27a200ec65e83651a86127c8e4403b9ef61ccc051800b05a63b5a005c009000a36ec001800b007e11fc0218e0901ea00ec9e8875b1f6a01a40518bd91dba3d4465e80350236152437a85cc80d300240218e09007600146dd80f5007e11fc00b8ed909da077c03d80031f9e48a40698ecb10d632f2021c03f1ea232f477084931dba1604a0d403f8086390403f803f03ea01a4042c0171db200240028dbb0006000402c803501a60194396822505ca411a01fc0051b76000c7048f51197a00d406980650e5a1d6401f40438012005c76c80051b76173c0c28068807f4f4401dc56f2835005601a8c111fe241fa005c0051b76066c0d180e51a85002600b8ed9000a36ec76f80851dba00242738edb0016005465e803518221cb43ac803b1dae125c878841d1c1205749e8403b9dbe021400b8ed90012139c76d84ef1dc6002c76e80051b76005465e803518221ccc3c4872f0f961cb43cc80ad09ca00042a6841b087212fc26284af1a86061403e8e4103f220bc063813f1d920c54765819b228e4af474d40159dbe021400b8ed90012139c76d800b1dba00146dd849f1ea23b5c2a680130b12424c37b91e51dc219745a44013800a36ec76e854d002e3b640018e0901ea472407f8d4280173b745748cbd1ea205d476b4009810a3b740058ae9197a002400680f11a8500260428edd00162ba465e8009010a3b740ba800b80263b8c00a8ed503ba021476e8edf002e3b6403d80051b7600040058cbd006a034c608811d0e5e1ccc17582f10e721e24765882f0076087c0fc8d430c1239041688edb033a1d4480f8ed68017004c77180151daa021476e8edf002e3b640028dbb0002010c005803f05d60bc4765882f1f0607e474d8e4101ee06740818f511dc23b5c313841b150a10f43e88756820700146dd8edf00263b8c00080151daa010c005803f05e220bc0fc8e41033a03dc0ee80851dba3b6c006888f0212350a005c0851dba3b7c00b8ed9000a36ec02d800b1c12046476d800d1a86041c76b854d0982040a08cc05b1c12162476e80051b764fbc24f90931dae47942a688e880873b7c28280851dba00146dd800301b6033406c8edb1a863b2c35e8ee121aa3d4474d863b23923b5c8c1862706f215344c6403f9dbe004c7718505002a3b540ee80851dba005c76c807b000a36ec00180010e8a1d2c3a187390e4a1e0c01d8d4300fa010c01f819b033a026472082bd03f2031c1808ecb082a084c18f86090d663d2c76d403f83ba005c76c807b0e8a1ce43a187830076350c7ee87cd000608348488ecb1db62dec2528ee1007e3b5a01dc1dd000a36ec00181a3001a440410682bd02823b2a009c0151daa07740428edd002e3b6403d80051b760be40098ed70232350c01d80cd001a04c4034811d80b20472098c0051b7604646a181a3019a004c76b80151daa0be40ee80851dba3b7c00b8ed900f611fc0988cbd00b23f745f690f11c1104c623f8013163d04660098ed7010a3b7408c813101e232f2098c001091e3b6c26b8be68233005476a82f903ba021476e80171db201ec0028dbb023232f402c803501a604767d78c108233004c084ced7020f126c8e44013802a3b5417c81dd010a3b7400b8ed900f600146dd8003085e153401c8cbd0026016c0058e0901fe350c0788103097e130487d8edb0e22127c4744103802e3b6420d80051b76010400184390f9e1d5408d819b033a4a6472040ff898a4272009c0171db201ec0428edd002a3b540ee82f9007232f40028dbb002603c46a180cd098a03ce96087448027005c76c807b010a3b7400a8ed503ba0be401c8cbd000a36ec2a6842f1dbe004c06d80cd01b23b6c6a18ecb1dc2127c7af889f1d3618ec2b68880807f005c76c841b000a36ec2a68041087a10e431384bf065e3a6a009c0171db201ec0ee82f9007232f420d80051b76153402080031fba1d1488987530f9a1e6c3c18439097e13146a1804321f638cc0cd82bd041a41e4765801322ea3034764403980b212240698faf007100560428edd1dbe005c76c80051b7600040ff803f09ee455476480151dae01042a6841b01e632f402c848901a600e439787310f9610e42628d4300fa42ac771884503b2076c7208e090332040c1fc90bc81e700146dd80851dba005476b854d1dbe005c76c8003000203cc7718f6f2156350c03f84c5213a03ee07b8e4081e700146dd80151dae010476f81ff000200fc27b91551d92) (ReplayFast.packedGroup 6 0x7cc04d4001801611fc0068cbd001239d40018c2f00021cbc01f4001800a36ec0098edd0a9a000c0068cbd002e3b6420d800b006a11fc77082951d36002473a80010f963ed421c84bf098a350c95e819b035a03ec83c4013801611fc0068cbd002e3b64001849d09323b6c7708ed701ae2974260841b0111002e0068cbd00263b5c57680151dbe002c0068cbd001239d40018c2f00660e6c7bd8733007d00ce00580131dae00146dd80031dba44ac01940158016004c76b800d197a00146dd80030afa160c76e85690079002e0048e750002005423a842700723b6c020803b1dbe07cc024800b042d01060098ed7001a2bb465e403b801a32f40048e75000630bc01d803f9836350c41f80528077147c00b8ed909da00ec0098ed70836000c39687c7096217a4520897a807700e476d8001145100e600b8ed900263b5c0068cbd0006121452e819f0e5a1f1c0508a41247e1edc76f401580263b5c0068cbd002e3b6400184f50a023b6c76f848514ba067c28f872d0bbe28d2009c41d002615bc23a85011dbe506c76d92f126ba003465e80091cea005c76c800301a200549d08e410b9e3b842488972802b140476f800d0ade506c76d84e50c7a382401c8015020100e60f4800d197a035c7718059002e3b6403d80051b76000c764884505e61cc48e88745270220343eb86950d1e17a428584b4802b140476f8e0903d2003465e80d71dc6030c0628059002e3b6403d80051b76000c00a872d0e621d643b68c25076e3b541b680af080e062472040158a023b7c70481e9001a32f406b863d000a36ec01a8059001239d400b8ed900f6000c9c080151daa0be427886b30a160e9461c82bd248a350a00ac0c3018a43447ae82cf05a246fc16f92d31329004e0068cbd001239d400b8ed9000a36ec0008ee100263b6c27a941b002a38248478d43019600e42498edd009230ec76f84bf09da07a41cd838d0eb639043b782d8807300146dd80f51dc2009c0068cbd0006306c3968759027a2e4c0f48ed51dbe417408040159eaa3b84013800d001239d40f791b5027e0402009cee1000a36ec0068cbd006a002473a80171db2000c27380d70922019428f87350fce004c70481ef21e216041308edf0c023b72009c003001a32f47708491000a36ec01a80d700ca1cb43ac87310a0e009c0048e7500024e445ee81e91c823b7c28080dd0cc1003612e80e71dba023476d80171db200146dd80031dae010420d84810982153421c87cf0ffa3b8432e85bb0b6e15bc036400b9dba00149aa85908013002c76d800d1a86005476b8001001212fc885804f013a0f9400980171db2107414c930308c50026005800d1a86004c004805901d50026004800b1db6181406d80171db213b40ef807b000600e407c87270f0641da01cc00b001a350c00a8ed7009e004c03e80091db6181406d80171db213b40ef85dd000a000c0008c2f05ca00e4704803b1dc60bb41798ecb1d92010c91b86b30336145449c820e807710742fc850325e2190c06385810b0e195c36e854b028e1744982822b069500e600580091db6181406d81df000600e4765803f0d66010c771803b1fa21e1c83b403b800a36ec00a8ed7002600ea021c2e5001600346a1800105e63b24168832a807f00146dd80f5002a3b5c009800b00123b6c30280db002e3b6427681df000614543f087e50fc63f44406878927a204ec60b82130ade0db476e83ed221a4d7476a8503132a18f477187010d1900e60028dbb002a3b5c009800900163b6c30280db002e3b6427681df00f6323c77180390a2a1f847e8803ba7a215bc58e4039801623f200ac013001600346a180091db6181400b8ed90006067c07540138012002c76d860501b6005c76c84ed000a36ec001847f00263b5c020841b0982067c2888cbd0fc212843e693e71db9004e23f800b001a350c0048edb0c0a077c00b8ed900f600146dd80010932126c76e8cbd00b200540b1819b2215002e009849d002600ec0058ed70012077c00b8ed9000a36ec001803900be00fc6a180cd098a488c021873b0e6e177c7e8822527a201647048cbd09ea0e6c0fa81bc807f00e4009803b002e3b6400484ed03be01ec0008c2f007e16041cd8e091ef6016c03380b080bf00e400980171db2002c76b841b000a36ec00484ed00d2350c00b8ed909da0004617803f0736017c3ad406988361314911934d096100fe84980210056423426c86ff0372065c88e8098807300e400b8ed900163b5c20d8009000a36ec72085cf182a1ddc3ec8835098a10c46a1818501d500e60028dbb00163b5c0208009002e3b6400180391c8203dc0ce85cf007e046a021c4c523f100e6000817100163b5c00b8ed9000a36ec0018039018607d49978e0901ea03fc6a18067000a36ec07a805b097e00ec00b8ed900163b5c20d800909da077c2ee807b00063f3c3a2856f0fae12c4849847b0bbe17a460191bf171900e601d800b1dae005c76c800909da077c03d80030072010c6a1806700d232f402c81e31fb901a602180d480cf034c07540438076002c76b80171db2002427681df00f600146dd80cd0346131405580f2807301fc0058005008600e4a1a82752759010e0058ed7197a2bb4042403980163b5c00b8ed9000600e428e91c91a8613144be40398016005c00085290bb2472427040138076)) (q (ReplayFast.packedGroup 6 0x3c202bc775026a04ec38b81470b46046c4fa821900ae0d9c44c815d0239059e7568ecf04fa261a0b2c30119d1015e1398057139a09b478093c682c704ec4fa875d02ba0b74a07811c82bb1dd40b3933b14b5054e09d89f50eea27fc8348cff043a21dc070940f05b9047643b8141023904fe5988b2b15321e4c517413b8e2e168c4fa835902521bcc37280f1121d04d638e80fe826327fc7f4412993ea168c093814702620cec0944131826227d42d18127028e1dd4372857d0af21834385882b289a21da098c9f50b46049c0a3835902531b945b840ff8e2e4d1438b80f104e604a407f81470eea2c94590896115262c8c0b2839d04ca000408d8033026229043798b1118aa4f6a098c063086a4b1a094c71713ea04c492986b102523ea488b41298262184c38b86f513ea04a40a386e5026a049c5b0890106b221da09ac7170262494c35781470de6010a098c9f5025203fc3ba8273164a2a4c591865904ca05747698319145504a63ba813081ff1dd409480ff026331cc19340ff8e2e4d140948135028e1dd438b8215026209cc07f86f502ba058c09d887706c22b7c99a413b9f6242d207fc717028e04d409489ff04320874828825101662b742e080fe826304a43958716825304d40a387750e2e168c1d8821502524cd409f81310c1a054c1b0871707621dd44b6802719460c9c55086851fca233445f816d02ca04ec3298bbe82db092c122835906c21c5c1d886e513420e4c56e41538e2e0ec47e68273278e3ea209fc775026a028438b81470b4604a499a8361076208544ff8cff20d2087405b8b4b1f520ba41f48ab1155a0c7433280cc82631c5c2d1812906c24da409a814702360d64098813f0dca054c4d3822d1201054e02686e50aed04fe09a85a3025204c43ae835906c21c5c0a383b1042a046c37280290f86095c16b81bb128e04342a2891f0b8e511c2b38a73194504c61b08717028e0ec4537813f0396062c2be850115b904a638b85a3076204d4094813102a61d740a0816d07c604fc19f836882db1c5c2d183b1025209cc0988153028204d40b3811d0eea2de20b3c77514b620ac180870882a71c5c1d88273026a1dd443b8cff064e20ac44c83e10e120da4356833f14da04fc5bc41318e2e168c1d8812904e6051c09a8131024e18bc0b388768263168c1ad871702521b940984129828e1c5c2d183b1026a18342d187170762015ca238147023600cc09a80a10b1a1dd40a98a410de605b409486450a621fa43d8871f15620e645ce416d8e2e168c09a815314821bcc1d8877510ee11bc3428adc82a71c5c1d8805706b6051c08d86e508fe049c0b3887705ee054ca2641678e2e0ec43ba86850afa233209ac717026a1bd20b2c6590cca2eda0aec6eb049a1fba09ac7170dca0cec0ae813113b20cec09a812682c70c7418b8a3a82bb276407841538dae1b9421389011ed9051e3e48716828b1c7c5df414193fe41a209fc1cb096e29ba09ec775109d04ee5db8a0711622ab209ac6e50be22fda098c6f3121d047608e81311ce60a3c73c413184fa09dc73f411d9cd639a41418e7082370ec47cd85bf024d0376372835908460d7406e8f9b14c9037602a80dd08c10466491895a82130154842409981320d3497f4099952602642e185c10066252c1d18aa881332a7c2c6894b18a602642df8353006502666298a9f0b8e02645598109154610cc51c8275014104269a380a11ff61eac40c888d22762aba04cc7151525009604c81ad1ef9006e012801b04a5041e5c785f30806031a081c9510e42028207fc615010a445c370865b049a09242a2854308424a443fd40fb8e2a164a07bc24106ae19342a987ac81eb1c7401940f3848218c2078cc21281e514a075d45122b24e0c31c409983da0262073c61b0f2903960fb915081970ce41c38389044e032c4f340dd8762217409340db82b2389a06bc0410f92445c85a84a317020b3436340418de6010200bc4030546051400b40d581aa2ddc53840d5949e1dd453a40d1888646ea067c96d06fa2a02066ce1519a205646e840cb86760f6c37283af070a452452f40b1888e093a057d1c900e2402465540ab822a0a82050c0ab014102b67cd885d179502ae3ba927a81471a5c46a88c50d8102862a78ac28083113494d85210081027638f85aa81370ee46274099835a30a2046c6ab14b102262e18b96810b4e6c31b40819cb21b34741407f80da3e8486d406da1b63d5430b863880d3012c026803680cf18b451f823d14f1017e6d5828918d50056498801480b70ee41c34059817201c2029d1c903a1012606680cf1cfd010e309910d0c69010631a842916fd00fe3908032807b412481b905680770f6c18589da807346ec9048055210d00d69a7928880672c141b187150eea2e3200bcb570f2d005649a823d127d004e1f18654801b00343798b3a801b1bcc38b400ba70a1e72004c009001633d41468ec680170a6c1478cb880133c4466982951d6100161b58e88800702dc18088228003002473a8013097e000476b800b092e3b6c00b8ed90986350c5f5841d009e000c0068cbd08fe00146dd803501ae01943978fb503362f9472080f702361524a1f84668027000c0068cbd001611fc0028dbb006a000476b84971db6035c03287350fce005c76c84e71dc2004c76e80091cea144428986011dbe) (ReplayFast.packedGroup 6 0x2a4053807500f202342bd81f924ba066425b914d19fa15bc36e8d1901fa176437f8675000e06bc6a98d2f27a2055c3b08fd1101a1e1c348871d1511023636f807500f21c2c38393cb03ee101c91e8c531a920dd441b405180961b7c028808d01ca012c03b807b00f239341828b5d00f601dc03c8e4d0096039429782291c7a08dc7a08e4300a21a6450f81248293237c38e88d881cb012c028807700f601e438480e51c9a3d0418386771c861d341148a1f1c7a049613b8e5481cb012c028808f8dbe02360dc8ba480a31b7c03d807500f235342cf80510e161c2492e86770f7d014603a807b00f235342cf852f00524e72025c6df00f601d403c808d009601440478d4d0b3e04943858707273a039408592f8824b052c046808f0b3e01d403d80791a9a012c0928d5d1f4a2f6a092c07b011e01d404681251ad601440a48d66824b33840a5804b011a023c2cf805100f601d45b28d5d024a15bc03d80750b3e066468e8d6707ca061c84186f3036e06c423b80071a6a00ac0ab840b265e358c3028860830f027c054807b00ea18f432482f51a890496046807500f6023c025859f16ca35740a581991a3a01446b381250ae235948868d61032a061c8dd83d2832b167c03a807b07ca45ac84184a1036e262455f8c60830f01d403d80791a9a19246a28d690c4e34fc8b482831aad052e025808d011e014485d807500f601e46a680c50b3e030c205810b229a1b7c7e48d5d25f201ec03a8d671ad60526381814a811f33847ac408394fe21fa028c08d00a207e40f9859f15163d62028c04b0a0217dc2fd800100ae023a025d347011a1b7c028804b256e33f415a814907962f02025c0510096023436f807500f2020c0c382b5178235440728cfd011a01d400383e500f213cc82889951a9e0754697875f0c0a175c0198861022a03520c3c08d00a205263d1929d15c24f5c33a8c9b116d020e03b807500f248ec0a44051811a01d403d8079056a3532025c04b011a020c2cf404b811a01440254083836e2e7a028c4ff0f464a7425d85b100a2020a025c07500f212f421587a31076012c94e82b50c424a548018f8318b6350414291091a91052615a8d22824b234c48283eb11790236046814900ae5144047c07700f6023c48380a10066035488a8f8d0789023e092808f02ff1c8446b408f80ee01ec0479114824b1c84467408f811e1c8444d408f90121eec1e28721116902360a48125011e02441f28073224e0ad41a483d5080202320a4c09728a205240a5929d02fe1c54465417fa51a01dc03d80750e26241c0199115086e13220a4c1490297239c48c4149a8a2239c03b807b00f2236448380a100661ee41e1412d91b204ae38a8918824b06ec5cf4121822a169489040ff867604b2040c5d907e2138c049808081cf04544d740d981fe0352069c713125d026e5998b98800316fc37b805700020eca025c02d0c46012a041c259045a012e159806a808b034c06c8cd08003011400083450242012ca28812a8103020c25c404590ba012c028812517e6314c0908045077208640c38e6d193e0a54741404b8002012c36c853d08b23d64040845315762d1ca19885d17a9020600086d90a7a012c22c8f590cfa140c010912b13a216fc23b874914662f52035c67f13821a0a025c00106860d14045804b14aa00bc20e800106860d14045804b14aa00bc0358c03024214f48f194350b7e0b6c037847302fd012e00086d906a2012a035c44113a1012e00086d90242012c31a834304b1012e0008343068a04844d18258800340b44bb8621009616f400082b50d010006035804b0b7e16f4000902d0c2a25dc0908c53013617542eb855f04321c3c073804d008e0ee433980811baa3c6c66a8e8302d224a44ac84331241039e30a862304b1026e04591b080d7012c2df85bd205a25dc090808b190618840bf86808097000481686210c2a188c4bb8121011614f49aa912b212a012c0a4814b2532449c4aa8a5517e600bc229804f05c601ac829826f0be23f0442e805a80d7086430a85270f92061c035819c809740b400680e6800340b44bb8121013600042df86210c46022c0ca8051008a012c0bf8b4e833b14347494195805e4c240954001824240b4311809b0c2a25dc629808b0a7a1b8c10d826f14aa286c02281250f922fcc10c83b9030e0004736827b193d026e04d8121832a14f45fc86210c460ce44bb82910116015c0908af11eee02cc05d80bd14aa10348e2836116c60e220cac05701161d7c59d417f8772463c13c409b90ba1b8c04d83b902fd008e015801d004600a43708633276d026e0a483450052026c80d41898b822e5a0c3c96912590616494866506cd05fe2a2834517c232b20bbc9bb269e2e3c006864f08ee185c31a417582ea194c32c89b282eb26c433289b882e309f44f0416d98da09f463541638dbe243a0aec12f0eba404c0e84153877a040a0a3c20706a904fe90a88ec827b1c4c06a413b8e2600ca09accaf08e904a68b985b2823b0f7497683fd25d64acc0fc8c8b0e1103fe80080a081e305a400a40578eea1c5c07f89f502521bcc62a813b026a04f402b80f104e604740a98b59027e082c0b18898827f2cac5898a991662194c625411d93ea03c4139813d0eea04d409d81470b460e4407f832710ee047444b8fb1041618ec09f40f193ea)))) (q (q (q (ReplayFast.packedGroup 6 0x15c999407380c619ac24a80f30fa501ae0358073175a1c8458d40738eea2ec200bc2470d4a1a8c00b406b8e3e1c7458c40699e1a0a2476740518512381a027ca3d0089013689c83568097082c019404980ae0eca022c653256900f602280491a71003e0758fa08003000438d800e805f4ecc45b400f91b21c64000c04d001e215400081111136015c0544001801e2364007803d119e21540268001111600bc03b807500f206a43bd877d0ece073402582cb05163e6c0a388c88097003c000888b00ea01e4164403d801e013403b807510aa044c0d4877900f63e2488a88d6801f003c00087211121003e03a8079062e003c01e82c8801f003c11e804d0412047c06a403d809a1e843bf807700ea069a007c04d00ee01d403c8317058e1e84390877f009e069a000c00f009601a4028802f007a000403b807500d6236446985df0a6e470c103885480d70144017803d000201dc03d80750e4223fc29b85d3009f0814430403d80a2015c380800f00ee01ec03a804f114a226c43680d5007a14d410485d2809f014402b800f00f2013410c812f009e23d401988cf10b6082462981110a4a366415a88ba809f013c034c17f120d013e03b807b00ea1da2025c04b10e901360078883001e1c8443a404b8e42220a01ec8f900ae2282007c00f005f238c3908914801f038c01e800f005e01a4071804b0e4201dc03d8891115a035413a80e5006500f63908906805f003c1ef804b009a02041e6803d0cf601ac36f8341239e013c15c8073005e02349a58cfd0cf21c243619276811b020400786df07be254a01ec04d001e02041e68069009e038c02583df0dbe01ec03a808d000e357401e89531a6900f603d8075082a355c193803d01d2080c88b8c6101e234fa046c00f01020f7c0954081809a003c1a08c5300d201dc03d93df0102167c72b837b204e1d747218e3d04f6324a040c04f001e0d041ef86df0102074c0e585d920a233f2040c06b0dbe003c1a091cf009a0ae4039802f01263d62035c04f001e013415b834100960f7c36f8073003a00ac0c78723068e4bb41fd85f5031e01cc03b807b262617640358cfd018e36342cf8e6101be03844c48c9302d238da035c18f003a02e482891d50395013e025800f009a0ae4034804f18e20adc1ef806b0b3e06dc841406b80ee01ec0d990210eba3954649828d1c79013e36f804f001d0136007834107be1b7c1eb92af009a08bc3c0804fa3a63d62026c00f009601a436f804d1f42095430a91d300d5013600783df06820f440258069009a0dec1eb818f0dbe01cc11c804f0f3e00bc8e78682809f003c1ef834107a2012c034804d06fa4abc1eb86df00ea01e40958d191a76013c80590691a8e0a3462d404f8f0201d40038079269634bc67e815709fe4f9400a404d86820f7c1eb8c8d18a61b7c03d807500f23be46a491cf17fe06ec0d981ad1dfa013475280810126013c45c863b013e243411f88908103314c03c8ea500f63be403a8d49011a027c448823d01a9013662980791b8a01ec77c80751a920134046809f1232035448385e911fe4d244308115006501a600783df00ea01e419d806918a61d7c1d880a50246032c1fd808107ae08bc6a4408187be0ec4052875f0246032c629807700f60f340538e5680d3003c090803701fa063c0c6805707be0cec48580e300961b7c039807b00ea023c03481ad2016439410e905120d227a407782b904062cbc0408cfd1a3a355c6308159126501a61ef833b00ae242c0348125025706ec841412580f601d403c8d1d1a6a35340ab83cd109a21a41f78d5c80d30f7c36f807300d248c47ac40698676473c02b83df00d20d1c8e9899519f9023e0078121006e03f40c7805707be0cec485804b0dbe01cc03a8007035a01a43cf808f239e04ac1a3408f80ea001c3ae807b00f235f46e38da118ea0adc101815f2042023c6e64121801e03f40c6805707be0cec07186df02464ea41178121023e082c092412b932a474c5a0412180e601ec03a80791a5e34d415c83cd239e0eb208fc057025503f602b800f07be0cec485804b0dbe01cc71d8c8507ae44d44ca8ff526be0ae407e811f0246278c8028120824b1c54434412180e601dc03d8a1b239e150c6f98c931c6e30fc73040fd828601a48ea40e391ae038c45488d90096222c00780fd00ae239a07ec07700f6226c13a88cf01cb4454401853b0665038e37a88d9001e0ec442a889b11ae048413a88ce8153239c46c40a798a61b7c039807700ea0f8c3af811f07620ce40528d25239e3d2461640a587c62b1204fca251df5023e423885506362192046c4cd2261003e007805191ce04b2007c04b00e601dc03c8051256e0234007870b0e0e4f2c33a86791ca6023c5a582311c622f0403b80790d32306450f8e4f1c8a181446c889106362442047c40500e6031c629807700f22f0472380df01c60dec621400f811a014402586df011e003c384807900ee39245e0874d0cea20fc50f8e311c8a10540a4400f80a2012c046808f0e0a003c33f861b2805003e0478bc1256e1b7c0cd800f014a01cc03b807923b2392c41f867f15ca38c431185d90dfe024c26687fb038e393c4a38d87111e15fc728408fa56e1b7c33c870903fe4414a0f408d80a2012c36f808d0cf21c1c38487c5283d0236028808f256e1c0436f819b013e) (ReplayFast.packedGroup 6 0xd8409f40038182000a0bbc9bb0d39050e02b8176824f049c0a1416f80ae05ba07fc05701fd05b602b816c82fb314c12d417b98a60dc205ec4f521ad000e05e800282ef0f6c642417398a6113a0b7c3db13d105b61ed89da82bb314c63c41578e422f0a0a5c43310e1052644c896d029205a40ab8c7f04fa32020a4c16d052a27aa056c0ad0265051e284887082872fcc5344133a5b60962096c36d07e62b4a095c07d16e9049e5db8021177d049621888708247044c48d859502f504860148990823f0f841228a66822332442e78cde8213042458992850eea2c5a084c71d1621005600a8108801700540054107802a2bda080c015082503f600a866681f3005456a40f5802a308a078c01521c103be00a89fa81db00544774011802a0042075c01517c1039600a90e681c7005448040e1802a4a4206fc0152849037600a883e81b7005454140d7802a4ce2066c015256102ce00a91848163005486f40ad802a3dd2054c0150dfd029600a86dc813f005488e408b83de072a03fc4f5026901f6224845d26dd01de2d7887080e700547a3406d811e049a035c01523a5019e285887080b710d4438405380d601da00ac06d0dc21bec3728015008e095487f822913a50056029805b00da005437c86e10df61b7c37280730952129c363875d05c6138c045869f11b6019a039c07d00fe05cc2b7807280ff016c03680150dc21bec36f86e5184e1a7c3ae82e280fb01b437c86fb0dc61b940ae80150df6027c171805b0dc21b7c372807c80a7029402d806d002a1be437086fb0dbe1b8c37285ed2392014c171894300fe01f2052d1db00d9027e3ae806c812b00cc93a80d480ff1b8c372812e80e71b7c371841080db21640998bd71882005414d8c32802b005402dc6df0dca0ea442c865d1881005636f805b0dc21b9400a806d0d3d005602d801500db025404f832c802b1b7c37280150dc21b8c12a84110b92309a02dc0ed01d202d436f86e50752005437083b91882016c4f9806d0cd226dc38a896280b71b7c37283b9182625140b4805b13be2052033c6e10dbe078202dc07f180d005600a805b012a01ca02dc05b0dca1b7c1da83a90dc2095460e869f0c52284c036935900ce0fbc61b405b8b8a1a1200ac6d50dbe1b9400a82ff05fa016a00acc5300e602543f986e10dca095436f83b902de304c314834f002901ce62980730dc21b7c37284710c8e26f204fc6d12745022e37086df0dca1b2a039c13300e61b8436f86e5148626f203fcbd702be304a03ec69f17f501ce36f8c53012a1b84372825502de0ee400a862900e603b41a78c1280e71b449d183248027092c009406d8dde1c5a020c7c102b2273c066402f81b633ba011c69300e50086011802f268a1f245a180410b82008453086e100d9010601787c900464d145a186e1222e443c7d08615216a1e4406f88f2807f1c845d0402f805e42d201cc3610de900be0178023206e02949ac93a50072445c3c8804126ee4df401f824914ae282c5684039805e008c9d28615222e1e44020937726fa09249cf803901ba1b842268447252216b2020c37f099e1bd44449266807f445c01193771c764df201cc203213d00be3e486c7007e008c01c86c7008200bc03f802316861b8422d806d8c262402020d33300731b1c87686c1268a186401c804100da128c093810080db18ec933835d0de9010601c86c70b821bd4933835d241201b201cc6c7008217042df86f500fa00e426a91ba80fb26ec03e84d51f0a4c6c567911680fb027c31a40418d824d1430c86c721da0404093803f894642d2017c02306fe4dda010c0211f424ecc223938e8047008c30987c90c2e02a405680e10b8d008e017863700460b5431a808b049a00fc99980850dc24b4436e93b3172a4cc49b7403fa5ea4b42017c63700460b543638b150c69008e31b824d266600fc06b802325a20104841402381ae1bd410c803f0c6e09340978635052e1f240178085048e1b8401180e302ee2d7c0cb80b100fa02cc05d80bd18ba212c16f8267000e36046d48c7b1bbe21bc6c9403fa10618d42af87c8805f1b8488e803f0baa00ba06bd4511432038c06b92d081c718d404286f3210d03866058d328153184c30b80a8807f1b8488e86150c6a26ec01f84cf052502b606380ac81bf26ec66140cb806614cc93a9197200102a63798a60813f185c9c340419f3601042ed407381aa3fec050404f822205f201fc615142e0ad484f8c67100900d601f8017802e03d45854017a512005c03a8b36802f013c5839289006a2c2446880a9002e01cc59b404fa512015c525824118a600d45848653009e2a3c01a8b090c224a243158057103a1f6c525404f8196027c5869345149600d45848c53009e2af2065c0330da64a1a01ac8d10069031e30d94331a421a5c36f87c90dea2354484940f06ee12745f1407391a22bac32f80c700ae292c583824112b6018c31e807315f6100c02b87c90b8e17cc08385230fd609540748cb6818f1f240bb85c680e72bac01983a712b6142402b8a4b00e62c1c0bb8c5880e7284403940a982ee015c5a186e11492243a053cf5f10d618ea052c9bb286d027e38c80328003000407c409380023f4a047d345172d02364a08b388103015c204935f007501ee06a8057156501e62f085e9155101de5d8871320dd01ae380806a80eb)) (q (ReplayFast.packedGroup 6 0x19642388bb680d30a0c14d828f1b7e31dc09b8db480ab2e5c7cd800a806f2e8c2f08b9a804b17a42ef8bbd0cca2f1a005cdeb0016373c0128de3033a219c63b40258016373c001886b18ee009402a82951b69009620e8fe303864bc481886bf1541000e5cb80210005002e1478db50016378c14d85ff18ed002e0ce85ed18ed000e6f580370c26000c3258dbf0602296c1448c768007000c01b86131bd6009c1938aa1048e18d48188085200e036c6434003972e00dc3098deb004e07847cd832715421bcc31b8c6700061154068808505aa00947ae8c771b920a246df8fcd1f52002c6ec839501ea072404d81531b1d00de5cb80371bd6009c1938aa10de618fc9998a6301ad00de0538deb18ee06746f1864f24ed0076389801c804b2e5c16680610042491a00ec70101aa023c073801d004a01a420480ed006d01a60348eb91dca09f47904069811e00bc2048eb901e6498c07c402f811e0f6c07f4025803a023c0128fab026e400c66c8f0505363c82012c01d011e1c040348025081200ba034cfb31f064d7c7728f0505063c82012c01d011e0094040802f9dca33641448f20804b07841ae8701011e0d644858361003a0ba4012816f061a4394362809b1356258418e80691999009638081e105d2023c4ca935f06ba0d644858361237a026c184401d972e0384047870103c20f9c07b835906ba0d8408681111216493c71d8229023217044ea84a10136086482881ed201600940358053031e007492587c1030600bc6678f590bd20c845b641199dde3cd4144828319d63e0c78541118e02023c43d410d811e263c43d40f787ce023c07b940f249e21ea07bc08f10f600dc07b8e9f1d860a0c1448ead1ffa32ca07bc0f71de20a541478cc11ffa059a07bc27d04f609dc6778ffd1e1903b60f0836101da03dc66c8eb91ffa03e6782828f1e4103de07681e106be0d84047840926be03fc7eb8cc1196609f467740ed83c20d7c1b0808f01da102407f80f71d3e0a2476140f784f60a5477840f399b203b675c82951e41039e9558b9681c3023c3808029007a001443d8cd900c60c22057c19716d101b603681e080ef1c84027cb9724ee00845de81a1172e49dc0108bbd009e052c5b980af0baa070c06384da809f2e5c05781c301c203542f7927700422ef44d7807701e603b40318765014209d4506892f009d02be5cb80e101aa49dc0108bbd0066039c05740ed972e00845de8b290302031c5e140e1811e0014014803d10f626bc06fc06319b901de03b899f031a26ba03bc19500ee2e82062d2830eea49b205bc1c3035902ce7cd8b96815f314c02d80f680bf15540b8805e80fb01f45cb40a5a602149a03fc1c300fd017604d801f00b901be0378093014a02bc0ce81bf192902be79485cf1cb902960d3819f0221024e04981a7033e338a049cced033a3cb2037c18b146206a40e2405d9e5a3ce40ce8cec809709041d1403d80ae00a4204401f803e459c4d7401f8bd2077200ec02918c60bba002c03d2392023c02b8029081201b42f688730c5e01bc03891db10ce070c00f801d016e02d4136819101260da436d82e301be012c69388a3123a0174002409380de0074014887300e202d40c880b7003e01b40e188672012476c31785ed2392023c02b84090dfa0f8405782bb0096349c451891d1386271402e81251d09012e0eb887d100223ec08982c4807b472404780570052102462f85ed0c5e01bc03891db10ce0f8c00f801d016e02d4136819102ba200462989f0807300e45cb403b802e012c08c4029811e0f6c07f833b03c201b407c81c3005200dc01d8093014a02cc44c803d0096005a059c1e100da06dc2bc833b01c600a401b80b118c6023c02b813f11ee02cca1c899508ed0296014911681272e5c0f0806d067606dc071803b005200dc05881c301f2023c1ed80ff18c621dc44c816d046e278c08c803d004202945508476807b03b449481a100b605e4672403b805200dc19d808f104a050a014cb9706760784036802900762124072403b811e0f6c07f91b480530cec0f0806d0162318c0148f4906c2077c2b780f907b6023c02b890b01fe11dc8ef90db018a13944ca905120921b142078ca3126630b40ba8ed31e123854457803d012500a60f0836100da03e41ed833b011e015c48580ff0a8a04340c78219005202e427a8503132a00ec3628ca3115e0ba41b3871d13a900a60f0806d00520cec0588c63003a038430d847683c31bd45cb41df8496187a07cc62f0bda00da052c613264602942ae80f883bb17844cb41db8e2a267a0ecc65312ad074e5cb8f9b0042149a0e6c5d9015107260858546829b0dd43854105921604140a641c7903e19020e2ce631e72173c79941c390ba2e5a0dfcce70b9e33b20dec9e50d9106ee7488e8d0b9e38e20d5c1ab10a105469968151020a02920c5ccf3165a325a03ec07d0892114442e86a708ea3194904407d804e4bd403e9194811718740c5808b134106e697a8b96836f1f245cb417f925205fc1b341b3972e1bd43e4811b076506be5cb885d283506b638a810883571dd4946406588fe01920d4c48510e1069e248887080c7018c43841a38cbe21c20d0c66b10e1067e2418870833b122c43841998b5221c20cbc50f10e106562ce8870831b165c43841878ce221c20bfc66310e104fe1f18bce8183) (ReplayFast.packedGroup 6 0x3544b08afd0c22194c055401d803a023c966401d8d1218f4380836d0e2a029c0178029007a00140468265034602bc38181d700c6007467940af9dd649348e683be811b00141b6803d0052068c4b3808d01bd00be053871506da1a2431e87010d0e02bc132802f08120234564817b0f66205c05a870d04e22cac44e919f145d02d631e868701763baa017c96706da0cec1ed802f1216099431e8687016a02ee3298b2b001a500c89240b59c1e04e408481c30312005c77985a51649029e053813c815f1a1c35f863d015a12740db40ad89ea11a423b84290cf9029e1a6809d86da002a003c01b000d019603281e0812f314c091408b81820782042cc5301b1009601281e08103033c0f0407594a60782039cc5306e5017e1bd81e080a30ddc0f0404d98a60d5a023c37d03c1010e1ba81e08083023c01e4013802604c4023403b8bb2025c26f4013a1ca004c3f986c7015e439400987f30036013201bc7c10082056414d8050802708640098037011e0cec0a181b1010900de0f0821900260ecc1a080370362449a01bc0850431004e10c83e504c6086406e803b00ae49dc01d81b7043241440478057014e01cc01b80131ec6010c1f2818300ea0fd436381c100a628b4805829d26d207bc04580e300be02041908cdb010f4cdc2f08ba88103007c66d403783c208641f2835906b64da401b9375016a012467f403788e600da03ac425097900ee024803b03c1018682486a080bf13740eb832100e901363639276808f012493b4043836e4144023804302ee01b2021c00d0085011e0f0802100770ecc00d9276806f11b4036401b836e078400d81890afa23940a680e28037006c01b801b0abe158c044803b1f6210bc023804d268640c2026c1e10eea023c1fe837b06fa21dc1938cff010a22640a483670de202044944047a22e00ee0f0801b011e00ec2ac855f015a04ac5ba80bb06ea4bf201dc01b006f12642e3401b81da00dc01d808f003603c412a403b81da00dc3ba8327094203d443b4037823a314c07680890b1a023c023805f047600dc01d80e10de2018402680cb01410186047809c806f018431a86d90c2600da030c05f011e011c3ba8c9b010e0184a298baa810f023c0768089025e08640438da9189a366c09b82831b2d017e0768089011e011c09782190c76017c04380e501e6366c6ca828f1b5103ce3ba808f0de2061493f892881cb1dd40b28a5a810f023c3ba808680bf023c09782190eea03d444c805f00760d9c378871f251d011e0768089008e03cc07a887703c21dd467f868500e64bf41ba80e5011e4a940808baa81eb07841bd8a730e1103960f0877515421a140b28a6d25fa17dc0e5837507821c1c08580e5006d03ce076808f07ca4c240398f5901e2326c5a38baa81e3298c8dd8036808f0f943ba808f0eba05040e882e1008e3e0c85a8bee813b1bc404e8a1481db078462c80e901de0dd490740e98d5e1404383409d813a1dd407d40b581220b8a038d1c91f6201c48ed862f016a32ea070c1091126249450040db8bd2014a06bc06f00a503460fd81050811032638a8c44818f1dd43908144815f001c93b40a7a6be3f9a04cc0c3032502564f78147032e27da043ccb5012902060be810280eb04b41f98aa480470e84011406b815e013a034c5df0bd2013a007c00f026501961bb80ea80ab005c02d812515fd01260638b96804300845cb403782c62e5a013c099172d009608d8b96803b21e45cb400ba6662e5a003c04903c1000e5cb8deb0006001c01080691b9e002c63b8289052a36fc6da82fd04aa023c7d4400b800637ac0348dcf209240dc01380e9209e36fc13e8f831b69001e0018deb064e0152001cdeb00aa2e5c005802500ea0204121801d00d60af401b856f1bd6009c001812914b629b41968da318ee001c0648c6f030a066c53e8087082e1cec04d873100c9009600e806b006e15bc6f580691b9e000c34285fd1bd20094029408587ca02a2040c01d1bd602140348dcf0d0a0204035920b006d021600e80a700d637ac01380d11b9e000c0b2812914b60212068c0691bd5029e040806b006e15bc0f081fd014d020603580370ade37ac0f080691b9e1a1404080a788fa00ac0788154810337ac0348dcf000637a401b800b1afe15c46f384a10102021604d817480d737ac550805580d2373a00ec775003a01ac1f2805480d708644978da280ab1afc36380371bd601546df827d051236d463b82cd13a501562b78a72803b2e5c01b856f00aa07841c8801d02760d34299893d00420ecc3e4858d0aa21fc43d7871301b201ac1a083dd0d7e02141e88aef05624f52042cb97127a015400e834d004200dc0f087c90b1a04ec29985510e2601ac363832307221fc43d780d9076637ac01389fd07f101ae12a86931b6900de5cb800b0de606b45cb800b0de637ac0348dcf000600dc6f4806b021201a46e78a2d1b46082c5cd8ba10cca1dd45ce406b9332267c3328775133500de5cb800b00d61bcc08487751bd601a42d08b971b9e002c37980210eea01540429051201608640f690371b1e01cc02985e1006e173c5c18b6f1bca10dc8eb8de2810b04246d1820b03b501ae5cb8deb001601a46e7800300d602046d186031bce1704084820b133219944cd408180d233fc6e7406b80d6194c3328bbf08e22e72035cb9b1772))) (q (q (ReplayFast.packedGroup 6 0x4e00980570b41004e00f8960800b00ac0088013002a001c047802f0e262c8454980050061008643d80a1066e1b3c03940158e2a004e01581ab000606dc00887750312004c0848b2900a6177c2fa8cf30ca6012459a40138016000c0db80110eea062401f8003002a06dc00887750312012c062808f0e4201ec09c802125921a1c0028bc30026190c0a88f43125e31f2010c01500960314047872100f614cc008877516e63e1c3f487a9002a1bb409c8574802b00443ba80c91769001631e865304ca33d49ff8cc4800700e4008801700a200a402b808f00420154001800512c62594081896b002a2522002c0510082001400b80550006008401283e3039a010c027806319ad009600b805500b2000e01080510052001402b808f122e07640eb800300c63394021805b10020114012405b9e86014202ac02100a200a40028057011e004c02d895703ae000c43d81a100c6329c672820700aa010a02dc0510042005c02e805b009e258c7a1805880bb01440108041000a01741f181cd0086335c78e80630342258a02ec05100ae312402cc02100a20104002806300b208640d08929194101660288041000a037a02acf4310010056000801480a3001c01cc0110eea00e2001c0030105013e0018054809b000c08f40478006022a019c00300650116001816a8087000c22f40178006005a01ec003132500ee0018b8280731c5403b40358d660042003c011001e001c018c0491645001e00380491716003e0078027805606aa007c00f0015006e0019288801f003c00d80c5006204545da401b818a00c408a80c8801f03140188117022a194c04e87750036031412081bd004e1dd4007833c8063031402280c5048220743d7804c805b1c5454a402b80420042012c11318f5008e047840907b6034200fc003002e165408440198f8200e443b40158ca618440b94011800e49da007c01b0e3e0042005c035000700f40e180b300da003c0118003018611d4066800a8007008c0218003245e00f45c3800f0baa027c00a8459038602cc036803b178a013c81880bf01720e949828fa301d621da001c043007a02cc011800f038600ac2b59031083a02fc00186a708ba4c140754003807a06dc0598023008600ac2b581c3206202e47d1803b221603a420e805324aa3dcc0278047004a003c1dd8549282a118c0a78193006200b40dd8003013605fc00c801f1ccd00b6021803b01660094143809512da069c62b402b8056070c05992328057014c02881c301663dcc0db855f009e011c0218025005601bc38393a1005901460e1933e8057070c0598047036e157c7b9805300764bc4281802b0bee064c037404f807a02cc0274047807a02cc023804f838610b2023c03b038602cc036805f0a4d010e02181c3016601b401d92e708ea030c4194043836e02cc0e1806d0ac200ec09a81c3016601b401d92e701724f2484981c3016601b401d81b725ce158c7b9909901ad00f60e180b319f602cc0e18982804b070c00981b70112011a011c1c30db606dc0448023002603f2011c1b70aae0224012803b00fe00ec01181c3000e17d40db80890a8206e436d8f7301de026406b403b84ea003a016c05d050e01ac02185e1010e01a40338b9c8047008c0db80890465008e0db80892392156c55a81c30aae009409a81b701120162008c71d1525003e00380b30366003c008802d00461e943d481b70b1a013c02981c30ae62302011c08f010a008c087872903a500b60d9808f002200b401d803d00a2017e2ea807e80a300440db81c30a4e012405e403d811e175c53d83e5227a073c0ea81d3265e0244090840a807700440e18219007620e2016c00f0366023c08780850f4a1ea40db858d009e014c2b9802c8023014c0e180110026011a016c00f016e013a008c1c30bea003c02780b700d200440d99009001e013c05081c3036e06e42b1802d00d2007c08483eb0102068401e807d173500b6804808f01aa028419a85f5009e44349ae8065005a322408483eb19b500f60d081a3030e049a016c58d0a6e1ba4886935d00ca15cc281864b0c1e1fd2008c011005a3ce2008c011005b48cc04940119e6206a401e400f8366023c0e1805f00a617d40078011005a0184069805080c301a42f0801f02122b6c53581a5140501467488e97033e3a2a016c08f03862b5c06984f52126041c5e28051176622ba008c1af036e157c0d990090ab2017c00781c30bea023c5718135017e140c1348065072e04cc3c6400f83863dcc00881b3036e175c0e1808f017a506c27a9093005a00ac29f842916a60294a28800f00ca09ac95f88a6802306dc03885d7038617d404680110ac6035c0da80a8802306cc2eb81c300be2d4c23c84750186322400881cf00c249da008d3a1081600441a2838e811b070c7b9405f8026070c023d05108f5010e049896c805f0004051801d8e260582000c7150d1218f4343802f0002259c05686be800300bc31e8827003a002c0468017005e066403181a30d1618f4678914519e61c0c66e805f0086011c058876b08ee436c8288cef0102329c000812f0f06066c108408d805e1a2431e81c3011a260c4b3408d805e070c31e89830c7a00bc0d181c30212018c3448b250bc6450c01ed23319e500be00e86890d0e00bc3898b24805f02cc96481b70b1a008400b87131642) (ReplayFast.packedGroup 4 0x377c6f6801381b61942005c00300560014007800d0016004c13d801512da011c60440158006003c002800d011e1c04828924b002a014c03c8ded02b238b200ac21907c60052009c003001a3b4c0098e0f02be056473c8dc10432056c00ac1c10151004e0479401158237040b48e788017023c002830f05360a0400c810f02d200dc5608e788003000c015800f011e001c37380010e02003400482650e2a005c0848713001614cc09c8b2107c2184432988210042383c198890a801700ac00087150e262c840e38a2a8013003c0478007000249348e693ff0011001e0138003000e003c02b808f0026002c00a896b153a27b40068109125e025a00ac0350026001c00780570ca6023c00a89bf129e099497d801a802b001c0078013011e0d3400a804d04e2007c390807a803f003c02b865304ca006e49782191cf10056001800f00ae002c00a829f138e08140068097146d0056001800f00ae002c04789d7144600348cf83ab1555004e003800f002a000c02b800d0026006c01e858f133d006e2d2859b007500560018007001e0f8c02b86530c22005400b800d039a04243f68b00802b1c84003800f07c6015c3298611039a006c001800d17421fb45b94007800e015c0ab8b34800f001c0638156800b039c002401380ae00cc009859506dd)) (q (ReplayFast.packedGroup 1 0x3c047800700020014329802c800b000c002800700020024006800f011e1c04005802328022b0403a8d79002a05a474480131d2d0056007808f0e02) (ReplayFast.packedGroup 0 0xc00084a1036d0006000804900210006000801d000d000600380c90056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27959 : (runProg 6 (evenMask 217) (s27959,get4 s27959 0) p27959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h96 h99 h109 h112 h116 h117 h118 h123
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u53 := (R u117 Z2719 117)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z758,(R Z5022 u112 112),Z758,Z758⟩,⟨Z1595,Z6150,Z1595,Z1595⟩,⟨Z2459,(R Z7200 u116 116),Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4092 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z976 20),Z5421,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1829,Z6751,Z1829,Z1829⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7444,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4596 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R Z5607 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6889,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z3211,(R Z7695 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z609,(R (R Z4852 u76 76) u112 112),Z609,Z609⟩,⟨Z1379,Z5759,Z1379,Z1379⟩,⟨(R u99 Z2224 99),(R Z7051 u116 116),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z5216,Z811,Z811⟩,⟨(R u65 Z1694 65),Z6370,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7266,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4275,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u20 Z994 20),Z5453,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u99 Z1853 99),Z6784,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2857,Z7498,Z2857,Z2857⟩⟩,⟨⟨Z476,(R Z4740 u76 76),Z476,Z476⟩,⟨Z1212,(R (R Z5632 u96 96) u112 112),Z1212,Z1212⟩,⟨Z2068,Z6919,Z2068,Z2068⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7789 u116 116),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z657,(R (R (R Z4876 u76 76) u109 109) u112 112),Z657,Z657⟩,⟨(R u20 Z1405 20),(R Z5801 u112 112),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2253,Z7076,Z2253,Z2253⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3898,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z879 20),(R Z5314 u96 96),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1740,(R Z6562 u116 116),Z1740,Z1740⟩,⟨Z2635,Z7322,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z330 71),(R Z4392 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,(R (R Z5513 u96 96) u109 109),Z1079,Z1079⟩,⟨Z1925,Z6813,Z1925,Z1925⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7544 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z518,(R Z4796 u76 76),Z518,Z518⟩,⟨(R u121 Z1274 121),Z5662,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z6959,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3380⟩,⟨⟨Z691,(R Z4903 u76 76),Z691,Z691⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5845 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2276,(R Z7105 u116 116),Z2276,Z2276⟩,Z3610⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4023 u76 76) u112 112),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z922 20),(R Z5375 u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1760,Z6725,Z1760,Z1760⟩,⟨Z2677,Z7385,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z362 71),(R Z4460 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u118 118),(R Z5569 u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1975 u118 118),Z6858,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7595 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z552,(R (R (R Z4831 u76 76) u96 96) u112 112),Z552,Z552⟩,⟨Z1328,Z5696,Z1328,Z1328⟩,⟨Z2175,Z7010,Z2175,Z2175⟩,Z3428⟩,⟨⟨(R u7 Z716 7),(R Z4982 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1544 126),Z6034,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2404,Z7146,Z2404,Z2404⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3741,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z774,(R Z5039 u112 112),Z774,Z774⟩,⟨(R Z1601 u96 96),Z6202,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2472,Z7217,Z2472,Z2472⟩⟩,⟨⟨Z269,Z4120,Z269,Z269⟩,⟨(R u20 Z980 20),Z5426,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1833,Z6759,Z1833,Z1833⟩,⟨Z2830,(R Z7459 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4624 u109 109) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R Z5612 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,Z6893,Z2041,Z2041⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z7703 u116 116),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z625,(R Z4859 u76 76),Z625,Z625⟩,⟨(R Z1390 u123 123),(R Z5771 u112 112),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u99 Z2233 99),Z7058,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z5236 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6390,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7287,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4319 u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1047 u53 53),(R Z5474 u112 112),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1862,Z6793,Z1862,Z1862⟩,⟨(R u117 Z2862 117),Z7512,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z486,(R Z4745 u76 76),Z486,Z486⟩,⟨(R Z1231 u84 84),(R (R Z5637 u96 96) u112 112),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2078 u112 112),Z6926,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3337,Z7803,Z3337,Z3337⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4884 u76 76) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u20 Z1409 20),(R (R Z5817 u109 109) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2257,(R Z7080 u116 116),Z2257,Z2257⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3984 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z899,(R Z5340 u96 96),Z899,Z899⟩,⟨Z1746,Z6606,Z1746,Z1746⟩,⟨(R u99 Z2658 99),Z7334,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z334,(R Z4423 u96 96),Z334,Z334⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5518 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6829,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z7568,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z535,(R (R Z4800 u76 76) u96 96),Z535,Z535⟩,⟨(R u121 Z1280 121),Z5670,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z6972,Z2136,Z2136⟩,Z3386⟩,⟨⟨Z696,(R Z4939 u96 96),Z696,Z696⟩,⟨Z1484,(R Z5852 u112 112),Z1484,Z1484⟩,⟨(R (R Z2291 u76 76) u112 112),Z7113,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3632⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4047 u76 76),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z958,Z5388,Z958,Z958⟩,⟨Z1764,Z6733,Z1764,Z1764⟩,⟨(R u20 Z2681 20),Z7398,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z366 71),Z4473,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),Z5580,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R Z6872 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),Z7602,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z557,(R (R Z4836 u76 76) u96 96),Z557,Z557⟩,⟨Z1339,Z5706,Z1339,Z1339⟩,⟨Z2186,(R Z7025 u116 116),Z2186,Z2186⟩,Z3437⟩,⟨⟨(R u7 Z723 7),(R Z4988 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1554,Z6054,Z1554,Z1554⟩,⟨Z2413,Z7164,Z2413,Z2413⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z782,Z5056,Z782,Z782⟩,⟨Z1605,Z6294,Z1605,Z1605⟩,⟨(R u57 Z2509 57),Z7239,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z290,(R Z4227 u112 112),Z290,Z290⟩,⟨(R u20 Z984 20),(R Z5434 u96 96),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1837,Z6771,Z1837,Z1837⟩,⟨(R Z2849 u53 53),Z7480,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z452,(R Z4663 u112 112),Z452,Z452⟩,⟨Z1184,(R (R Z5618 u96 96) u112 112),Z1184,Z1184⟩,⟨Z2052,Z6898,Z2052,Z2052⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7732 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z646,(R Z4866 u76 76),Z646,Z646⟩,⟨Z1394,Z5777,Z1394,Z1394⟩,⟨Z2244,Z7064,Z2244,Z2244⟩,Z3505⟩⟩,⟨⟨⟨Z35,Z3841,Z35,Z35⟩,⟨(R u65 Z851 65),(R Z5245 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,Z6430,Z1723,Z1723⟩,⟨(R (R Z2586 u54 54) u58 58),Z7295,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z4348,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,(R Z5491 u112 112),Z1054,Z1054⟩,⟨Z1893,Z6797,Z1893,Z1893⟩,⟨Z2869,Z7521,Z2869,Z2869⟩⟩,⟨⟨(R Z490 u76 76),(R Z4768 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1235,(R Z5644 u96 96),Z1235,Z1235⟩,⟨Z2083,Z6936,Z2083,Z2083⟩,⟨Z3353,(R Z7815 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z682,(R Z4889 u76 76),Z682,Z682⟩,⟨Z1424,(R (R Z5822 u109 109) u112 112),Z1424,Z1424⟩,⟨Z2261,Z7086,Z2261,Z2261⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3996 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z910,(R Z5346 u96 96),Z910,Z910⟩,⟨Z1752,Z6698,Z1752,Z1752⟩,⟨Z2669,Z7339,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z338 7),(R Z4432 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,Z5531,Z1105,Z1105⟩,⟨Z1957,(R Z6837 u116 116),Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z7585,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4813 u76 76) u96 96),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5680 u109 109) u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6979,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3413⟩,⟨⟨Z702,Z4951,Z702,Z702⟩,⟨(R Z1495 u125 125),Z5861,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7126 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3641⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4064,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5400 u112 112),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 Z1799 99),Z6738,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u20 Z2685 20),(R Z7409 u116 116),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z370 71),Z4532,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),(R (R Z5591 u96 96) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R Z6879 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3095 u58 58),(R Z7625 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z561,(R Z4840 u76 76),Z561,Z561⟩,⟨Z1363,(R Z5736 u112 112),Z1363,Z1363⟩,⟨Z2196,Z7038,Z2196,Z2196⟩,Z3445⟩,⟨⟨(R u71 Z739 71),Z4996,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1564,Z6082,Z1564,Z1564⟩,⟨Z2444,Z7179,Z2444,Z2444⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),Z5206,(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1659,Z6350,Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z7257,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z294,Z4252,Z294,Z294⟩,⟨(R u20 Z988 20),(R Z5440 u96 96),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u99 Z1846 99),Z6779,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u117 Z2853 117),Z7490,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z461,(R Z4671 u112 112),Z461,Z461⟩,⟨(R u20 Z1195 20),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2056,Z6905,Z2056,Z2056⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7739 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4870 u76 76),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1400,(R Z5794 u109 109),Z1400,Z1400⟩,⟨Z2248,Z7070,Z2248,Z2248⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,(R Z5292 u112 112),Z859,Z859⟩,⟨Z1734,Z6538,Z1734,Z1734⟩,⟨(R Z2611 u118 118),Z7302,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z322 71),Z4380,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u117 Z1067 117),(R Z5509 u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z6805,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2888,Z7534,Z2888,Z2888⟩⟩,⟨⟨Z503,(R Z4784 u76 76),Z503,Z503⟩,⟨(R u121 Z1265 121),(R Z5651 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),(R Z6944 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3373,(R Z7846 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z686,(R Z4895 u76 76),Z686,Z686⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5840 u112 112),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2267,Z7096,Z2267,Z2267⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4008 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z914 u84 84),(R Z5356 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1756,Z6717,Z1756,Z1756⟩,⟨(R u20 Z2673 20),(R Z7360 u116 116),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4443 u96 96) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1119,(R Z5551 u109 109),Z1119,Z1119⟩,⟨Z1965,Z6851,Z1965,Z1965⟩,⟨(R u121 Z2962 121),Z7591,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z548,(R (R Z4826 u76 76) u96 96),Z548,Z548⟩,⟨Z1316,(R Z5691 u112 112),Z1316,Z1316⟩,⟨Z2164,Z6992,Z2164,Z2164⟩,Z3422⟩,⟨⟨(R u7 Z707 7),(R Z4966 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1499 u125 125),Z5998,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2394 126),Z7140,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4076,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z972 20),Z5407,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6745,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u117 Z2761 117),(R Z7421 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4587,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R Z5597 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),Z6885,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3205 126),Z7646,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z566,(R Z4847 u76 76),Z566,Z566⟩,⟨Z1370,Z5751,Z1370,Z1370⟩,⟨(R u99 Z2217 99),Z7043,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3451⟩,⟨⟨(R u71 Z746 71),(R Z5014 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1590,Z6102,Z1590,Z1590⟩,⟨(R (R Z2450 u109 109) u112 112),Z7192,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z761,Z5028,Z761,Z761⟩,⟨Z1597,(R Z6162 u116 116),Z1597,Z1597⟩,⟨Z2461,Z7206,Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4095 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z977 20),Z5422,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1830,Z6753,Z1830,Z1830⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7451 u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4612,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R Z5608 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6890,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z3231,Z7697,Z3231,Z3231⟩⟩,⟨⟨Z620,(R Z4853 u76 76),Z620,Z620⟩,⟨Z1381,Z5760,Z1381,Z1381⟩,⟨(R u99 Z2226 99),Z7053,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3792,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),Z5221,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z6378,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7267,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4276,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z996 20),(R Z5457 u112 112),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1855,Z6788,Z1855,Z1855⟩,⟨Z2858,(R Z7499 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z483,(R Z4741 u76 76),Z483,Z483⟩,⟨Z1224,(R (R Z5633 u96 96) u112 112),Z1224,Z1224⟩,⟨Z2072,Z6920,Z2072,Z2072⟩,⟨Z3317,Z7791,Z3317,Z3317⟩⟩,⟨⟨Z663,(R (R Z4881 u76 76) u109 109),Z663,Z663⟩,⟨Z1406,Z5806,Z1406,Z1406⟩,⟨Z2254,Z7077,Z2254,Z2254⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3973 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z882,Z5321,Z882,Z882⟩,⟨Z1741,Z6570,Z1741,Z1741⟩,⟨(R u99 Z2651 99),Z7326,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4396 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,(R (R Z5514 u96 96) u112 112),Z1082,Z1082⟩,⟨Z1928,Z6815,Z1928,Z1928⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7559 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z519,(R Z4797 u76 76),Z519,Z519⟩,⟨(R u121 Z1276 121),Z5663,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z6961,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3382⟩,⟨⟨Z692,Z4926,Z692,Z692⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5846 u112 112),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2282,Z7107,Z2282,Z2282⟩,Z3611⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4024 u76 76) u112 112),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z924 20),Z5379,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1761,Z6726,Z1761,Z1761⟩,⟨Z2678,(R Z7390 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z363 71),(R Z4463 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u118 118),(R Z5570 u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1976 u118 118),Z6860,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7596,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z553,(R (R Z4832 u76 76) u96 96),Z553,Z553⟩,⟨Z1331,Z5699,Z1331,Z1331⟩,⟨Z2177,Z7022,Z2177,Z2177⟩,Z3430⟩,⟨⟨(R u7 Z719 7),(R (R Z4983 u96 96) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1545 126),Z6042,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2407,Z7147,Z2407,Z2407⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3750,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z777,(R Z5040 u112 112),Z777,Z777⟩,⟨(R Z1602 u96 96),Z6218,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u64 Z2474 64),Z7218,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z270,(R Z4203 u96 96),Z270,Z270⟩,⟨(R u20 Z981 20),(R Z5431 u96 96),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1834,(R Z6762 u116 116),Z1834,Z1834⟩,⟨Z2843,Z7465,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z431 65),(R Z4648 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R Z5614 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2042,Z6895,Z2042,Z2042⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7723,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z626,(R (R Z4861 u76 76) u112 112),Z626,Z626⟩,⟨(R Z1391 u123 123),(R Z5772 u112 112),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2238 u123 123),Z7059,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R (R Z5240 u96 96) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z6394 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7289,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4320 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1049 u53 53),Z5480,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1870 u116 116),Z6794,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u117 Z2865 117),Z7513,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4748 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1232 u96 96),(R Z5640 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2080 u112 112),Z6928,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3339,(R Z7806 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z679,(R (R Z4886 u76 76) u112 112),Z679,Z679⟩,⟨(R u20 Z1411 20),(R (R Z5818 u109 109) u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2258,Z7082,Z2258,Z2258⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3988 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,(R Z5342 u96 96),Z907,Z907⟩,⟨Z1749,Z6610,Z1749,Z1749⟩,⟨(R (R Z2661 u116 116) u123 123),Z7335,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4427 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5519 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1951,Z6830,Z1951,Z1951⟩,⟨(R u57 Z2945 57),Z7578,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z538,(R (R Z4806 u76 76) u112 112),Z538,Z538⟩,⟨Z1282,(R Z5672 u109 109),Z1282,Z1282⟩,⟨Z2140,Z6973,Z2140,Z2140⟩,Z3388⟩,⟨⟨Z699,(R Z4945 u112 112),Z699,Z699⟩,⟨Z1485,Z5854,Z1485,Z1485⟩,⟨(R (R Z2293 u76 76) u112 112),Z7119,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4056,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z961,Z5389,Z961,Z961⟩,⟨(R u99 Z1793 99),Z6734,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u20 Z2682 20),Z7400,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4485 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R Z5588 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z6874,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),(R Z7603 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z558,(R (R Z4837 u76 76) u96 96),Z558,Z558⟩,⟨Z1340,Z5711,Z1340,Z1340⟩,⟨Z2187,Z7026,Z2187,Z2187⟩,Z3439⟩,⟨⟨(R u7 Z725 7),(R Z4989 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1557,Z6062,Z1557,Z1557⟩,⟨Z2418,(R Z7165 u116 116),Z2418,Z2418⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z783,Z5193,Z783,Z783⟩,⟨Z1612,Z6310,Z1612,Z1612⟩,⟨(R u121 Z2535 121),Z7245,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z291,(R Z4228 u112 112),Z291,Z291⟩,⟨(R u20 Z985 20),(R (R Z5436 u96 96) u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1838,Z6773,Z1838,Z1838⟩,⟨Z2850,(R Z7481 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z453,(R Z4665 u112 112),Z453,Z453⟩,⟨(R u20 Z1187 20),(R Z5622 u96 96),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2053,(R Z6899 u116 116),Z2053,Z2053⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7736,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4867 u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1395,Z5781,Z1395,Z1395⟩,⟨Z2245,(R Z7066 u116 116),Z2245,Z2245⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R Z5246 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,Z6494,Z1724,Z1724⟩,⟨Z2596,Z7297,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z318 71),Z4360,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1056 117),(R Z5493 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1894 u53 53),Z6801,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2878,Z7522,Z2878,Z2878⟩⟩,⟨⟨Z491,(R (R Z4771 u76 76) u96 96),Z491,Z491⟩,⟨(R u57 Z1239 57),(R Z5645 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),Z6937,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3355,(R Z7835 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z683,(R Z4891 u76 76),Z683,Z683⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5827 u109 109),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2262,Z7089,Z2262,Z2262⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3997 u76 76) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z911 u84 84),(R Z5349 u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1753,Z6713,Z1753,Z1753⟩,⟨(R u20 Z2670 20),Z7340,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4435 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,Z5541,Z1108,Z1108⟩,⟨Z1959,Z6838,Z1959,Z1959⟩,⟨(R u121 Z2952 121),(R Z7586 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4819 u76 76) u112 112),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R Z1312 u58 58),(R Z5686 u109 109),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6981,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3415⟩,⟨⟨Z703,Z4952,Z703,Z703⟩,⟨(R Z1496 u125 125),Z5866,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7128,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3653⟩⟩,⟨⟨⟨Z194,Z4068,Z194,Z194⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5401 u112 112),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u99 Z1805 99),Z6739,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u20 Z2686 20),Z7412,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z387,Z4556,Z387,Z387⟩,⟨(R u7 Z1145 7),(R Z5592 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),(R Z6881 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R Z7628 u116 116),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z562,(R (R Z4841 u76 76) u109 109),Z562,Z562⟩,⟨Z1364,(R Z5737 u112 112),Z1364,Z1364⟩,⟨(R Z2210 u35 35),Z7039,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3446⟩,⟨⟨(R u71 Z740 71),Z5000,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1566,Z6086,Z1566,Z1566⟩,⟨Z2446,Z7182,Z2446,Z2446⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z808 u96 96) u112 112),Z5207,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u1 Z1666 1),Z6354,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7261,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z295,(R Z4263 u96 96),Z295,Z295⟩,⟨(R u20 Z989 20),(R Z5441 u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u99 Z1848 99),Z6780,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u117 Z2854 117),Z7491,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z462,(R Z4672 u112 112),Z462,Z462⟩,⟨Z1197,(R (R Z5629 u96 96) u109 109),Z1197,Z1197⟩,⟨Z2057,Z6909,Z2057,Z2057⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7746 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z652,(R Z4873 u76 76),Z652,Z652⟩,⟨Z1401,(R Z5796 u112 112),Z1401,Z1401⟩,⟨Z2249,Z7071,Z2249,Z2249⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R Z5295 u112 112),Z864,Z864⟩,⟨Z1735,Z6550,Z1735,Z1735⟩,⟨(R (R Z2612 u116 116) u118 118),Z7303,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z324 71),Z4383,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,(R Z5510 u96 96),Z1070,Z1070⟩,⟨(R u117 Z1909 117),Z6807,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2897,Z7535,Z2897,Z2897⟩⟩,⟨⟨Z514,(R (R Z4786 u76 76) u96 96),Z514,Z514⟩,⟨(R u121 Z1268 121),(R Z5652 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),Z6947,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3375,(R Z7849 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z687,(R Z4896 u76 76),Z687,Z687⟩,⟨Z1447,(R Z5841 u112 112),Z1447,Z1447⟩,⟨Z2268,Z7097,Z2268,Z2268⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4011 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,Z5357,Z915,Z915⟩,⟨Z1757,Z6719,Z1757,Z1757⟩,⟨Z2674,Z7367,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4444 u96 96) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1124 u118 118),Z5558,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1971 u118 118),Z6853,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2963 121),Z7592,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z549,(R (R Z4828 u76 76) u96 96),Z549,Z549⟩,⟨Z1317,(R Z5692 u112 112),Z1317,Z1317⟩,⟨Z2166,(R Z6999 u116 116),Z2166,Z2166⟩,Z3424⟩,⟨⟨(R u7 Z710 7),(R Z4972 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1533 126),Z6010,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2396 u109 109) u112 112),Z7141,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4080,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z973 20),Z5410,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z6746 u116 116),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u117 Z2764 117),Z7424,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4592 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R Z5598 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6886,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 Z3206 126),Z7647,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z569,(R Z4848 u76 76),Z569,Z569⟩,⟨Z1372,(R Z5754 u112 112),Z1372,Z1372⟩,⟨Z2219,Z7044,Z2219,Z2219⟩,Z3454⟩,⟨⟨(R u71 Z748 71),Z5018,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1591,Z6114,Z1591,Z1591⟩,⟨(R (R Z2451 u109 109) u112 112),Z7193,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z770,(R (R Z5029 u109 109) u112 112),Z770,Z770⟩,⟨Z1598,Z6178,Z1598,Z1598⟩,⟨Z2463,(R Z7213 u116 116),Z2463,Z2463⟩⟩,⟨⟨Z247,(R Z4096 u112 112),Z247,Z247⟩,⟨(R u20 Z978 20),(R Z5424 u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1831,Z6754,Z1831,Z1831⟩,⟨(R (R u117 Z2771 117) u125 125),Z7453,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4619,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),(R (R Z5610 u96 96) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),Z6891,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3257,Z7700,Z3257,Z3257⟩⟩,⟨⟨Z621,(R Z4856 u76 76),Z621,Z621⟩,⟨Z1384,(R (R Z5761 u109 109) u112 112),Z1384,Z1384⟩,⟨Z2228,Z7055,Z2228,Z2228⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z5222 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6382,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2560,Z7278,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z308 7),(R Z4283 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1044,Z5463,Z1044,Z1044⟩,⟨Z1857,Z6790,Z1857,Z1857⟩,⟨Z2859,Z7502,Z2859,Z2859⟩⟩,⟨⟨Z484,(R Z4742 u76 76),Z484,Z484⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5635 u96 96) u112 112),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2075,Z6922,Z2075,Z2075⟩,⟨Z3326,(R Z7792 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4882 u76 76) u109 109),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1407,Z5814,Z1407,Z1407⟩,⟨Z2255,Z7078,Z2255,Z2255⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3976 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z895,(R Z5327 u96 96),Z895,Z895⟩,⟨Z1743,Z6586,Z1743,Z1743⟩,⟨Z2652,Z7332,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z332 71),Z4400,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1088,(R Z5515 u96 96),Z1088,Z1088⟩,⟨Z1931,(R Z6816 u116 116),Z1931,Z1931⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7564 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z531,(R Z4798 u76 76),Z531,Z531⟩,⟨(R u121 Z1277 121),(R Z5665 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),Z6965,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3384⟩,⟨⟨Z693,Z4927,Z693,Z693⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5850 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2289 u112 112),Z7108,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3613⟩⟩,⟨⟨⟨Z163,(R Z4039 u76 76),Z163,Z163⟩,⟨(R u20 Z926 20),Z5380,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1762,Z6731,Z1762,Z1762⟩,⟨(R u20 Z2679 20),Z7392,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4464 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,(R Z5571 u112 112),Z1129,Z1129⟩,⟨Z1977,(R Z6861 u116 116),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7600,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z554,(R (R Z4833 u76 76) u96 96),Z554,Z554⟩,⟨Z1336,Z5700,Z1336,Z1336⟩,⟨Z2183,Z7023,Z2183,Z2183⟩,Z3433⟩,⟨⟨(R u7 Z720 7),(R (R Z4984 u96 96) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1546 126),Z6046,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2411,Z7158,Z2411,Z2411⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z779,(R Z5041 u112 112),Z779,Z779⟩,⟨(R Z1603 u96 96),Z6238,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2476 u46 46),Z7223,(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨Z271,(R Z4204 u96 96),Z271,Z271⟩,⟨(R u20 Z982 20),(R Z5432 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1835,Z6764,Z1835,Z1835⟩,⟨(R Z2846 u53 53),Z7474,(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨Z436,(R Z4651 u112 112),Z436,Z436⟩,⟨(R u71 Z1175 71),(R Z5615 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2044,Z6896,Z2044,Z2044⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7725 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z628,(R Z4862 u76 76),Z628,Z628⟩,⟨(R Z1392 u123 123),(R Z5773 u112 112),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2242,Z7062,Z2242,Z2242⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z5241 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z6398,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u58 58),(R Z7290 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4343 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1051,(R Z5488 u112 112),Z1051,Z1051⟩,⟨Z1871,Z6795,Z1871,Z1871⟩,⟨(R u117 Z2866 117),Z7517,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4749 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5641 u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2081 u112 112),Z6933,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3351,Z7809,Z3351,Z3351⟩⟩,⟨⟨Z680,(R (R Z4887 u76 76) u112 112),Z680,Z680⟩,⟨(R u20 Z1412 20),(R (R Z5820 u109 109) u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2259,Z7083,Z2259,Z2259⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3991 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,(R (R Z5344 u96 96) u109 109),Z908,Z908⟩,⟨Z1750,(R Z6622 u116 116),Z1750,Z1750⟩,⟨Z2667,Z7337,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z336 7),(R Z4428 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,(R Z5520 u96 96),Z1103,Z1103⟩,⟨Z1954,Z6834,Z1954,Z1954⟩,⟨(R u57 Z2946 57),Z7579,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4811 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1288,(R Z5673 u112 112),Z1288,Z1288⟩,⟨Z2151,Z6976,Z2151,Z2151⟩,Z3390⟩,⟨⟨Z700,Z4949,Z700,Z700⟩,⟨Z1487,Z5855,Z1487,Z1487⟩,⟨(R (R Z2294 u76 76) u112 112),Z7122,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4059,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5390 u109 109) u112 112),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 Z1794 99),Z6735,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2683,Z7401,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z368 71),(R Z4487 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),(R Z5589 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6875,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),(R Z7610 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z559,(R Z4838 u76 76),Z559,Z559⟩,⟨Z1341,(R Z5718 u112 112),Z1341,Z1341⟩,⟨Z2188,Z7031,Z2188,Z2188⟩,Z3441⟩,⟨⟨(R u71 Z733 71),(R Z4990 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1558,Z6070,Z1558,Z1558⟩,⟨Z2423,(R Z7170 u116 116),Z2423,Z2423⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z5195 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1614,Z6318,Z1614,Z1614⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7246 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z292,Z4232,Z292,Z292⟩,⟨(R u20 Z986 20),(R Z5437 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1844,Z6774,Z1844,Z1844⟩,⟨(R Z2851 u53 53),(R Z7484 u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z456,(R Z4667 u112 112),Z456,Z456⟩,⟨Z1191,(R Z5623 u96 96),Z1191,Z1191⟩,⟨Z2054,Z6900,Z2054,Z2054⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7737,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4868 u76 76) u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u20 Z1396 20),Z5786,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2246,Z7068,Z2246,Z2246⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z5261 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,Z6498,Z1726,Z1726⟩,⟨(R (R Z2607 u116 116) u118 118),Z7298,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4371 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1058 117),Z5498,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1895 u53 53),Z6803,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2884,(R Z7529 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R Z492 u76 76),(R Z4778 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u57 Z1242 57),(R Z5646 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z6940,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,(R Z7844 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z684,(R Z4892 u76 76),Z684,Z684⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5837 u109 109),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2264,Z7090,Z2264,Z2264⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3999 u76 76) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z912 u84 84),(R Z5350 u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1754,Z6715,Z1754,Z1754⟩,⟨Z2671,Z7347,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z340 7),(R Z4436 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1113,(R Z5544 u112 112),Z1113,Z1113⟩,⟨Z1961,(R Z6846 u116 116),Z1961,Z1961⟩,⟨(R u121 Z2953 121),Z7588,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4824 u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5687 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6983,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3417⟩,⟨⟨Z704,(R Z4953 u96 96),Z704,Z704⟩,⟨(R Z1497 u125 125),Z5872,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2391 126),(R Z7135 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4071 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z969 u67 67),(R Z5402 u112 112),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6742,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u117 Z2757 117),Z7413,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4559 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R Z5595 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6883 u116 116),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z7630 u116 116),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z563,(R (R Z4842 u76 76) u112 112),Z563,Z563⟩,⟨Z1368,Z5741,Z1368,Z1368⟩,⟨(R Z2213 u35 35),Z7041,(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3447⟩,⟨⟨(R u71 Z742 71),(R Z5005 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1574,Z6090,Z1574,Z1574⟩,⟨(R (R Z2448 u109 109) u112 112),Z7185,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z5208,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6362,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2547 121),Z7262,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z296,(R Z4264 u96 96),Z296,Z296⟩,⟨(R u20 Z990 20),(R Z5442 u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u99 Z1849 99),Z6782,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u117 Z2855 117),Z7492,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z464,(R Z4734 u76 76),Z464,Z464⟩,⟨(R u20 Z1200 20),(R (R Z5630 u96 96) u109 109),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2059,Z6911,Z2059,Z2059⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7774 u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z653,(R Z4874 u76 76),Z653,Z653⟩,⟨(R u20 Z1402 20),(R Z5799 u112 112),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2251,Z7072,Z2251,Z2251⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z875 20),Z5301,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1736,Z6554,Z1736,Z1736⟩,⟨Z2613,Z7314,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z325 71),Z4387,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,(R Z5511 u96 96),Z1076,Z1076⟩,⟨(R Z1919 u109 109),Z6808,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2914,Z7536,Z2914,Z2914⟩⟩,⟨⟨Z515,(R (R Z4792 u76 76) u112 112),Z515,Z515⟩,⟨(R u121 Z1270 121),Z5657,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),Z6950,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3376,Z7850,Z3376,Z3376⟩⟩,⟨⟨Z689,(R Z4901 u76 76),Z689,Z689⟩,⟨Z1461,(R Z5842 u112 112),Z1461,Z1461⟩,⟨Z2270,Z7098,Z2270,Z2270⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4012 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z916 u84 84),Z5361,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1758,Z6720,Z1758,Z1758⟩,⟨(R u20 Z2675 20),Z7372,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4451 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1125 u118 118),(R (R Z5559 u109 109) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1973 u118 118),(R Z6854 u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7593,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z550,(R (R Z4829 u76 76) u96 96),Z550,Z550⟩,⟨Z1325,Z5693,Z1325,Z1325⟩,⟨Z2171,Z7003,Z2171,Z2171⟩,Z3425⟩,⟨⟨(R u7 Z713 7),Z4978,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1535 126),(R Z6022 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2401,Z7142,Z2401,Z2401⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4084,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z974 20),Z5419,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6749,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7435,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4593 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R (R Z5601 u96 96) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),Z6887,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3209 126),Z7649,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z572,(R Z4849 u76 76),Z572,Z572⟩,⟨Z1373,Z5755,Z1373,Z1373⟩,⟨(R u99 Z2220 99),Z7047,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3455⟩,⟨⟨(R u71 Z749 71),Z5019,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1592,Z6130,Z1592,Z1592⟩,⟨(R Z2452 u112 112),Z7197,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z771,(R Z5036 u112 112),Z771,Z771⟩,⟨(R Z1600 u96 96),Z6194,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u64 Z2464 64),Z7216,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z268,Z4100,Z268,Z268⟩,⟨(R u20 Z979 20),Z5425,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1832,Z6755,Z1832,Z1832⟩,⟨Z2825,Z7458,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4623 u109 109) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),(R Z5611 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z6892,Z2030,Z2030⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7701,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z623,(R Z4857 u76 76),Z623,Z623⟩,⟨(R Z1389 u123 123),(R Z5768 u112 112),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u99 Z2230 99),Z7056,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),Z5234,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6386,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2576,(R Z7285 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z309 7),(R Z4288 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1046 u53 53),Z5472,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1859,(R Z6791 u116 116),Z1859,Z1859⟩,⟨Z2860,Z7503,Z2860,Z2860⟩⟩,⟨⟨Z485,(R (R Z4744 u76 76) u112 112),Z485,Z485⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5636 u96 96) u112 112),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2077 u112 112),Z6923,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3328,(R Z7794 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4883 u76 76) u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u20 Z1408 20),Z5816,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2256,Z7079,Z2256,Z2256⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3983 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,(R Z5333 u112 112),Z897,Z897⟩,⟨Z1744,(R Z6594 u116 116),Z1744,Z1744⟩,⟨(R u99 Z2655 99),Z7333,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4412,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1097 u30 30),(R Z5516 u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1937,Z6818,Z1937,Z1937⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7566 u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z532,(R Z4799 u76 76),Z532,Z532⟩,⟨(R u121 Z1279 121),Z5666,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u109 109),Z6971,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3385⟩,⟨⟨Z695,Z4936,Z695,Z695⟩,⟨Z1481,(R Z5851 u112 112),Z1481,Z1481⟩,⟨(R (R Z2290 u76 76) u112 112),Z7112,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3620⟩⟩,⟨⟨⟨Z180,(R Z4040 u76 76),Z180,Z180⟩,⟨Z943,Z5381,Z943,Z943⟩,⟨Z1763,Z6732,Z1763,Z1763⟩,⟨Z2680,(R Z7395 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z365 71),(R Z4467 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),Z5576,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z6869,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),Z7601,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z555,(R (R Z4835 u76 76) u96 96),Z555,Z555⟩,⟨Z1337,Z5705,Z1337,Z1337⟩,⟨Z2185,Z7024,Z2185,Z2185⟩,Z3434⟩,⟨⟨(R u7 Z722 7),(R Z4985 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,Z6050,Z1553,Z1553⟩,⟨Z2412,Z7163,Z2412,Z2412⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z780,Z5045,Z780,Z780⟩,⟨(R Z1604 u96 96),Z6262,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2507,(R Z7225 u116 116),Z2507,Z2507⟩⟩,⟨⟨Z287,Z4208,Z287,Z287⟩,⟨(R u20 Z983 20),(R Z5433 u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1836,Z6767,Z1836,Z1836⟩,⟨(R Z2848 u53 53),Z7479,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z440,(R Z4655 u112 112),Z440,Z440⟩,⟨Z1182,(R Z5616 u96 96),Z1182,Z1182⟩,⟨Z2047,Z6897,Z2047,Z2047⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7727,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z631,(R Z4865 u76 76),Z631,Z631⟩,⟨(R Z1393 u123 123),Z5774,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2243,Z7063,Z2243,Z2243⟩,Z3503⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3835,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z849 65),(R Z5244 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6410,Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),Z7294,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4344 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1053 117),(R Z5489 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1873,Z6796,Z1873,Z1873⟩,⟨Z2868,(R Z7520 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R Z489 u76 76),(R Z4750 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5642 u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R Z2082 u112 112),Z6934,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3352,Z7812,Z3352,Z3352⟩⟩,⟨⟨Z681,(R (R Z4888 u76 76) u112 112),Z681,Z681⟩,⟨(R u20 Z1414 20),(R (R Z5821 u109 109) u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2260,Z7084,Z2260,Z2260⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3992 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R (R Z5345 u96 96) u112 112),Z909,Z909⟩,⟨Z1751,(R Z6682 u116 116),Z1751,Z1751⟩,⟨Z2668,Z7338,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z337 7),(R Z4431 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1104,(R Z5525 u112 112),Z1104,Z1104⟩,⟨Z1955,Z6836,Z1955,Z1955⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7583,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4812 u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5679,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6977,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3412⟩,⟨⟨Z701,Z4950,Z701,Z701⟩,⟨Z1490,Z5860,Z1490,Z1490⟩,⟨Z2310,Z7123,Z2310,Z2310⟩,Z3637⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4060,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5397 u112 112),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 Z1797 99),Z6737,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u20 Z2684 20),Z7408,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z369 71),Z4504,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),(R (R Z5590 u96 96) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z6876 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z7623,Z3071,Z3071⟩⟩,⟨⟨Z560,(R Z4839 u76 76),Z560,Z560⟩,⟨Z1358,Z5724,Z1358,Z1358⟩,⟨Z2189,Z7037,Z2189,Z2189⟩,Z3443⟩,⟨⟨(R u71 Z736 71),(R Z4995 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1560,Z6078,Z1560,Z1560⟩,⟨Z2426,Z7173,Z2426,Z2426⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z5201 u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u64 Z1616 64),Z6330,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2541 121),Z7248,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z293,Z4244,Z293,Z293⟩,⟨(R u20 Z987 20),(R Z5438 u96 96),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u99 Z1845 99),(R Z6777 u116 116),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u117 Z2852 117),(R Z7486 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z459,(R Z4668 u112 112),Z459,Z459⟩,⟨(R u20 Z1193 20),(R Z5624 u96 96),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2055,Z6901,Z2055,Z2055⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7738,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4869 u76 76) u112 112),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u20 Z1399 20),(R Z5790 u109 109),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2247,Z7069,Z2247,Z2247⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z5284,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z6534,Z1729,Z1729⟩,⟨(R (R Z2608 u116 116) u118 118),Z7301,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4372 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u117 Z1064 117),Z5502,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1897 u53 53),(R Z6804 u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2885,Z7531,Z2885,Z2885⟩⟩,⟨⟨Z493,(R Z4781 u76 76),Z493,Z493⟩,⟨(R u57 Z1248 57),(R Z5650 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z6942,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,Z7845,Z3372,Z3372⟩⟩,⟨⟨Z685,(R Z4893 u76 76),Z685,Z685⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5838 u112 112),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2266,(R Z7093 u116 116),Z2266,Z2266⟩,Z3589⟩⟩,⟨⟨⟨Z87,(R (R Z4000 u76 76) u96 96),Z87,Z87⟩,⟨(R Z913 u84 84),(R Z5351 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1755,Z6716,Z1755,Z1755⟩,⟨Z2672,Z7356,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4439 u96 96) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,Z5550,Z1114,Z1114⟩,⟨Z1963,Z6848,Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z7589,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z547,(R Z4825 u76 76),Z547,Z547⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5690 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2163,Z6986,Z2163,Z2163⟩,Z3420⟩,⟨⟨Z705,Z4965,Z705,Z705⟩,⟨(R Z1498 u125 125),Z5990,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2393 126),Z7137,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4072 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z971 20),Z5406,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6743,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u117 Z2758 117),Z7414,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4564 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R Z5596 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),Z6884,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3120 u123 123) u128 128),Z7634,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨Z564,(R Z4846 u76 76),Z564,Z564⟩,⟨Z1369,Z5750,Z1369,Z1369⟩,⟨Z2216,Z7042,Z2216,Z2216⟩,Z3449⟩,⟨⟨(R u71 Z745 71),Z5009,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1579,(R Z6094 u116 116),Z1579,Z1579⟩,⟨(R (R Z2449 u109 109) u112 112),Z7191,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5209 u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u65 Z1692 65),Z6366,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z7263 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4272,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u20 Z992 20),(R Z5447 u112 112),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u99 Z1851 99),Z6783,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2856,Z7496,Z2856,Z2856⟩⟩,⟨⟨Z472,(R (R Z4738 u76 76) u96 96),Z472,Z472⟩,⟨Z1206,(R (R Z5631 u96 96) u109 109),Z1206,Z1206⟩,⟨Z2062,Z6912,Z2062,Z2062⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7788,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z654,(R Z4875 u76 76),Z654,Z654⟩,⟨Z1404,(R Z5800 u112 112),Z1404,Z1404⟩,⟨Z2252,Z7073,Z2252,Z2252⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z877 20),Z5302,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1738,Z6558,Z1738,Z1738⟩,⟨Z2620,Z7320,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z326 71),Z4388,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,(R Z5512 u96 96),Z1077,Z1077⟩,⟨Z1924,Z6809,Z1924,Z1924⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7537 u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z517,(R Z4793 u76 76),Z517,Z517⟩,⟨(R u121 Z1271 121),Z5661,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z6953,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3378⟩,⟨⟨Z690,(R Z4902 u76 76),Z690,Z690⟩,⟨Z1464,(R Z5844 u112 112),Z1464,Z1464⟩,⟨Z2271,Z7102,Z2271,Z2271⟩,Z3608⟩⟩,⟨⟨⟨Z141,(R (R Z4021 u76 76) u112 112),Z141,Z141⟩,⟨Z917,Z5367,Z917,Z917⟩,⟨Z1759,Z6723,Z1759,Z1759⟩,⟨(R u20 Z2676 20),(R Z7375 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4459 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u118 118),(R Z5567 u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1974 u118 118),Z6857,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7594,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z551,(R (R (R Z4830 u76 76) u96 96) u109 109),Z551,Z551⟩,⟨Z1326,Z5695,Z1326,Z1326⟩,⟨Z2173,(R Z7007 u116 116),Z2173,Z2173⟩,Z3427⟩,⟨⟨(R u7 Z714 7),(R Z4981 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1536 126),Z6030,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2402,(R Z7143 u116 116),Z2402,Z2402⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4088,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z975 20),Z5420,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1818,Z6750,Z1818,Z1818⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7442 u116 116),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4595 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),(R Z5602 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),Z6888,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7688,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z599,(R Z4850 u76 76),Z599,Z599⟩,⟨Z1375,Z5758,Z1375,Z1375⟩,⟨Z2222,Z7048,Z2222,Z2222⟩,Z3456⟩,⟨⟨(R u71 Z751 71),Z5020,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1594,Z6138,Z1594,Z1594⟩,⟨(R Z2453 u109 109),Z7198,(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27959 ok27959)
