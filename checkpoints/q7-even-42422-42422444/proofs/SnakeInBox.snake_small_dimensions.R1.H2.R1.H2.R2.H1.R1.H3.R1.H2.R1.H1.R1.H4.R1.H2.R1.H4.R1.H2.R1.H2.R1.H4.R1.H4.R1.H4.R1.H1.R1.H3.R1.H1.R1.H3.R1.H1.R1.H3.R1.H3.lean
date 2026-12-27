import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s41000 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293463) (lf 8191102047635353419796) (lf 90117)) (node (lf 55528894341157) (lf 109960223506504) (lf 999907975907491910) (lf 55528894341157)) (node (lf 105015911309487) (lf 131949851967528) (lf 105015911309487) (lf 105015911309487)) (node (lf 1794139) (lf 1103500668712976446) (lf 1794139) (lf 1794139))) (node (node (lf 9740205152083120300038) (lf 3342661) (lf 882787997316579350) (lf 9740205152083120300038)) (node (lf 10994520700901422022666) (lf 109962706092076) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 56629748359235) (lf 8855355989767643299894) (lf 56629748359235) (lf 56629748359235)) (node (lf 1603338648727093284) (lf 6272586614173472079880) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 11879456909) (lf 3408249) (lf 972885277557686304) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 117661435084876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15906480331) (lf 1026932873683042380) (lf 15906480331) (lf 15906480331)) (node (lf 1974509) (lf 855758702970912776) (lf 1974509) (lf 1974509))) (node (node (lf 120409073885339) (lf 100059182333963) (lf 7969849215037097885734) (lf 120409073885339)) (node (lf 105015642742935) (lf 9150566931048665137180) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531272257522516036) (lf 1103472078591655956) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130775) (lf 7969732107153134878732) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597573) (lf 3227941) (lf 7969876226739257507860) (lf 1597573)) (node (lf 25841275035683) (lf 1035953267949748324) (lf 25841275035683) (lf 25841275035683)) (node (lf 12953567408) (lf 8855355984270085161004) (lf 12953567408) (lf 12953567408)) (node (lf 1810651) (lf 1103503968992739416) (lf 1810651) (lf 1810651))) (node (node (lf 1155085) (lf 3440973) (lf 6493992588950267789338) (lf 1155085)) (node (lf 11068262641749675245580) (lf 117659824472116) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8486466154191170060422) (lf 954865384040333370) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143526567) (lf 74773770272776) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12013723795) (lf 10470121500) (lf 747687705076613156) (lf 12013723795)) (node (lf 3691421747) (lf 126458199326806) (lf 3691421747) (lf 3691421747)) (node (lf 6375989323) (lf 1117009264277127252) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332299202606) (lf 1071931485487693832) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 86321998758028) (lf 8456044555) (lf 792726999885283370) (lf 86321998758028)) (node (lf 66524279136297) (lf 1080962874132037672) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002018649834291348) (lf 1103483074110750746) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905573990584) (lf 7969876222341210996748) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 7010456384819777716246) (lf 4630585349)) (node (lf 1035927981061849222) (lf 136348771008632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8338874188302428700867) (lf 8412535051706494795828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913288357382309134366) (lf 7969624018563054534664) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 253969) (lf 3440987) (lf 828747000811290650) (lf 253969)) (node (lf 1062944631225090188) (lf 131953610063926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13490512069) (lf 1026926276613275712) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642343) (lf 7010510420318724866056) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117110136283269) (lf 13691314252) (lf 828752498369429540) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 136355548954736) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1695949) (lf 9150666050922397696102) (lf 1695949) (lf 1695949)) (node (lf 132507124990128) (lf 8781316788803793485836) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10671579287) (lf 864791193073483830) (lf 7305766438277950718008) (lf 10671579287)) (node (lf 136352328261812) (lf 105561572507688) (lf 136352328261812) (lf 136352328261812)) (node (lf 122609976631447) (lf 1103489671851704356) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227907) (lf 6125012668180596998164) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7231862348606289805445) (lf 3522871) (lf 6789149499130388987926) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 10470015004) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 954862085505450036) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 666607518621007880) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695883) (lf 3539301) (lf 90166933094432) (lf 1695883)) (node (lf 16040468655) (lf 119859653066816) (lf 16040468655) (lf 16040468655)) (node (lf 12175256455500821782538) (lf 1026930674659786824) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 108807456308923179341512744) (lf 7305703361494888349704) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 819742003734659206) (lf 16644104312) (lf 7010555472807673069606) (lf 819742003734659206)) (node (lf 65424633159703) (lf 7084369465202851627036) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 1103463281961631756) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 7969687071156861091852) (lf 1728691) (lf 1728691))) (node (node (lf 2885984291) (lf 918839882200645643) (lf 1071957873766760504) (lf 2885984291)) (node (lf 35738356244535) (lf 1117009263874179112) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426865737) (lf 134701583761450) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 972858889278324756) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3244315) (lf 7969786154746709934100) (lf 155655)) (node (lf 125906229436579) (lf 1117004867103031372) (lf 999917871512141912) (lf 125906229436579)) (node (lf 864796144299327646) (lf 8855247897879028072492) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 122610379350219) (lf 1103500669115629636) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 109960357789828) (lf 3260743) (lf 1071939182069088278) (lf 109960357789828)) (node (lf 12550774955) (lf 119858310889516) (lf 12550774955) (lf 12550774955)) (node (lf 98530627489893313900199942) (lf 8486466144289054965814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820260004) (lf 7305604282303086018568) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1450129) (lf 3506553) (lf 999907975236206624) (lf 1450129)) (node (lf 132504104607919) (lf 131955086458956) (lf 132504104607919) (lf 132504104607919)) (node (lf 121509793849485) (lf 9150666036628746534988) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177957) (lf 8191237149027105013768) (lf 16175177957) (lf 16175177957))) (node (node (lf 8043492070650799079562) (lf 109960223064104) (lf 7969876236634862157862) (lf 8043492070650799079562)) (node (lf 7010591510958326464662) (lf 1116978477951549468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531272257522401300) (lf 1103486372243030036) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577650871) (lf 7969741114352389636108) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597575) (lf 3260711) (lf 8191246162823429537812) (lf 1597575)) (node (lf 30239724199971) (lf 1117018061242564708) (lf 30239724199971) (lf 30239724199971)) (node (lf 4765294659) (lf 954857687458938924) (lf 4765294659) (lf 4765294659)) (node (lf 1810645) (lf 134706147213416) (lf 1810645) (lf 1810645))) (node (node (lf 81000833945388945089052676) (lf 3375445) (lf 6272640667264605274138) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 131953475846196) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933166964805) (lf 900825487046672448) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143297191) (lf 6789140484234552836104) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7748434236364146507923) (lf 11543863340) (lf 7231889378995314442276) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 125358956118106) (lf 12550840499) (lf 12550840499)) (node (lf 7449862223) (lf 8855464095949909688410) (lf 7449862223) (lf 7449862223)) (node (lf 16175194287) (lf 6051198665889813790732) (lf 16175194287) (lf 16175194287))) (node (node (lf 120956816359564) (lf 1080958476085461003) (lf 7969822198936891752496) (lf 120956816359564)) (node (lf 66524816023593) (lf 864791188308672552) (lf 66524816023593) (lf 66524816023593)) (node (lf 48934106488855) (lf 134701180551200) (lf 48934106488855) (lf 48934106488855)) (node (lf 16376496348) (lf 972854492306014220) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 693636812966674454) (lf 4630683653)) (node (lf 31338833174565) (lf 100066027552796) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 837768495193604148) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 5682263782215928414216) (lf 14967070879) (lf 14967070879))) (node (node (lf 385031) (lf 3162463) (lf 7969876230037792391194) (lf 385031)) (node (lf 3288719399) (lf 109963645616186) (lf 3288719399) (lf 3288719399)) (node (lf 13490512009) (lf 1116998269160849472) (lf 13490512009) (lf 13490512009)) (node (lf 66527500754985) (lf 8191102041038283653128) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 954862087049461892) (lf 14362402902) (lf 882795693897973796) (lf 954862087049461892)) (node (lf 99517816152213) (lf 810733698323644444) (lf 99517816152213) (lf 99517816152213)) (node (lf 1974479) (lf 1103463281693196296) (lf 1974479) (lf 1974479)) (node (lf 811059) (lf 6272568601973985820684) (lf 811059) (lf 811059))) (node (node (lf 14966579351) (lf 1026920779927552054) (lf 7305793459875714990136) (lf 14966579351)) (node (lf 1414164371814629402) (lf 1035937872303685672) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135804653068439) (lf 1103503965503078436) (lf 135804653068439) (lf 135804653068439)) (node (lf 3350935) (lf 7231817312605183361044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3506491) (lf 6494019608349008805910) (lf 319495)) (node (lf 57728186064937) (lf 12885426216) (lf 57728186064937) (lf 57728186064937)) (node (lf 125907571875973) (lf 1026919679543509044) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 6272568599774962565128) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433759) (lf 3309929) (lf 91266444738592) (lf 1433759)) (node (lf 12819226791) (lf 136352327729216) (lf 12819226791) (lf 12819226791)) (node (lf 14698520779) (lf 9150666034429723279432) (lf 14698520779) (lf 14698520779)) (node (lf 16040960203) (lf 792708308187611144) (lf 16040960203) (lf 16040960203))) (node (node (lf 7896026205551422750854) (lf 1032203) (lf 792724800862027814) (lf 7896026205551422750854)) (node (lf 105015777091763) (lf 8486367050803601473564) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698586323) (lf 1103475376589717516) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 828739301008474124) (lf 2007253) (lf 2007253))) (node (node (lf 12013838499) (lf 1035933476472012864) (lf 891817186803892286) (lf 12013838499)) (node (lf 69823350956063) (lf 1117010363385823272) (lf 69823350956063) (lf 69823350956063)) (node (lf 1549304248486510664) (lf 1103492971191943216) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3260687) (lf 7010501419716539875348) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286739) (lf 3375389) (lf 7231952420594004721684) (lf 286739)) (node (lf 125906229436549) (lf 1026937272601968724) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 8855256905078282829868) (lf 1581121) (lf 1581121)) (node (lf 122610245066907) (lf 1103492972668338246) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 106507) (lf 3457353) (lf 828746997589868570) (lf 106507)) (node (lf 6862972516324592599178) (lf 136350985551916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217821735768159698950) (lf 1026920779055136822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 693629116385280008) (lf 1892455) (lf 1892455))) (node (node (lf 3422724115) (lf 3416479) (lf 6272640672762163413028) (lf 3422724115)) (node (lf 132504104607889) (lf 119860995244116) (lf 132504104607889) (lf 132504104607889)) (node (lf 13758931085) (lf 8486529211176512684116) (lf 13758931085) (lf 13758931085)) (node (lf 15906676909) (lf 891787499989942280) (lf 15906676909) (lf 15906676909))) (node (node (lf 1286173) (lf 116557561364520) (lf 8191246172719034187814) (lf 1286173)) (node (lf 9076653869361651826838) (lf 1026915279751708712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510599237829) (lf 1103512760522489876) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121032761) (lf 765688909446594572) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1335443) (lf 3457321) (lf 8191327227616722354196) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 126453166358630) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624713411) (lf 8855464070661142249516) (lf 13624713411) (lf 13624713411)) (node (lf 14832803997) (lf 630578716770140168) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293049477) (lf 3490133) (lf 7453232287984164061210) (lf 95118293049477)) (node (lf 130303739125901) (lf 105565330604086) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166964745) (lf 9150539929242110165056) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071983720075411622) (lf 7453223270889304653832) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10182981046450943836164) (lf 12214919222) (lf 6789194542823244169252) (lf 10182981046450943836164)) (node (lf 12282388643) (lf 14630764634) (lf 12282388643) (lf 12282388643)) (node (lf 1958095) (lf 1080983765792981082) (lf 1958095) (lf 1958095)) (node (lf 1080995317645164718) (lf 6789068428839538032652) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 4228128799) (lf 94567329153068) (lf 7305793455477668479024) (lf 4228128799)) (node (lf 136901614297269) (lf 864793387331960872) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311441748167) (lf 134703462531104) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040497) (lf 6051207677487115059220) (lf 1040497) (lf 1040497)))) (node (node (node (lf 11074084997) (lf 3375413) (lf 6125057705276382412822) (lf 11074084997)) (node (lf 26940786663433) (lf 112160655638556) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926090784102505085681668) (lf 9150449850652492824628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099679) (lf 6493920521460625080328) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 81605370723245044590002182) (lf 3318163) (lf 7969903251635556663322) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 126456320278586) (lf 4228243499) (lf 4228243499)) (node (lf 119310502109321) (lf 918844283602698312) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454227497) (lf 7010528434717234380808) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10256632915856606773254) (lf 15301640203) (lf 1071946878650482724) (lf 10256632915856606773254)) (node (lf 9002839869819446395028) (lf 1116978477548240924) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1974477) (lf 1103478674856214536) (lf 1974477) (lf 1974477)) (node (lf 2007267) (lf 6051225687487578062860) (lf 2007267) (lf 2007267))) (node (node (lf 10625612834976808796176) (lf 900822189384204346) (lf 7969885253729721565240) (lf 10625612834976808796176)) (node (lf 105015911211163) (lf 954875276826345512) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002144061571222) (lf 1103489671985922086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227913) (lf 693635713455046676) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1368199) (lf 3309887) (lf 7969786155846221561878) (lf 1368199)) (node (lf 89464347826474012186542088) (lf 14362001448) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 125908377182341) (lf 1116991672091082804) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859779) (lf 7305586267904576503816) (lf 1859779) (lf 1859779))) (node (node (lf 1187857) (lf 3260783) (lf 96764002959392) (lf 1187857)) (node (lf 1450033) (lf 117661166649416) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 8855392030659290234956) (lf 1679437) (lf 1679437)) (node (lf 16040878251) (lf 7305739390291907379208) (lf 16040878251) (lf 16040878251))) (node (node (lf 85232590831888008332066826) (lf 900805696709787676) (lf 7305739406784581795878) (lf 85232590831888008332066826)) (node (lf 105015777091735) (lf 8043681221830785957916) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134467) (lf 1103490769752735756) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 972854491231813644) (lf 8121147495) (lf 8121147495))) (node (node (lf 15235080355) (lf 1116998270033264704) (lf 8191246189211708604484) (lf 15235080355)) (node (lf 96114251527134608856825886) (lf 1035953265466703912) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14564384969) (lf 1103486374658949176) (lf 14564384969) (lf 14564384969)) (node (lf 3195157) (lf 8191093040436098662420) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3211553) (lf 7305766418486741418004) (lf 1106053)) (node (lf 1026919682161262724) (lf 981902375839809622) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 35737953509409) (lf 864785694911365164) (lf 35737953509409) (lf 35737953509409)) (node (lf 999920078253867162) (lf 1103512763877933126) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1155211) (lf 3244363) (lf 972862187813208090) (lf 1155211)) (node (lf 24741897609229) (lf 105565196386356) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023044291) (lf 7822284280641524072506) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 765686706262507528) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403094675) (lf 85771235328007) (lf 7305658340891777351716) (lf 10403094675)) (node (lf 8855301943827497320592) (lf 136353669906516) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 130305886822541) (lf 9150621005030519259220) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856897103) (lf 909801898499457032) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 18143888187405) (lf 131948911853579) (lf 8781650069469870669862) (lf 18143888187405)) (node (lf 31339772813353) (lf 94566456066088) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406084) (lf 1103490770423824406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905708437720) (lf 828739304229896204) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 1089541) (lf 3244331) (lf 6051225692985136201750) (lf 1089541)) (node (lf 127005875298467) (lf 131949851967499) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161600707) (lf 1080958477025542188) (lf 14161600707) (lf 14161600707)) (node (lf 69825364418639) (lf 6493884492663606050824) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7526974222789667537028) (lf 3227993) (lf 7305703371390492999706) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 117659958689846) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 9150566950839874437184) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243941) (lf 8781388844198808289288) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117110136283283) (lf 12885426187) (lf 7453277329477995986980) (lf 117110136283283)) (node (lf 1482805) (lf 15301853284) (lf 1482805) (lf 1482805)) (node (lf 14966972615) (lf 1035953267077333092) (lf 14966972615) (lf 14966972615)) (node (lf 16175194349) (lf 7453151215494289850380) (lf 16175194349) (lf 16175194349))) (node (node (lf 6375596059) (lf 1116991671687872523) (lf 891809490222497840) (lf 6375596059)) (node (lf 1116998273120780468) (lf 1026926274868150312) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804250415303) (lf 1103475378200330276) (lf 135804250415303) (lf 135804250415303)) (node (lf 925761) (lf 7969669061156398088212) (lf 925761) (lf 925761)))) (node (node (node (lf 13221601413) (lf 3506485) (lf 7969732112650693017622) (lf 13221601413)) (node (lf 57727112241161) (lf 125354795368476) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907571876035) (lf 9150503893848021368884) (lf 125907571876035) (lf 125907571876035)) (node (lf 1827033) (lf 7305577260705321746440) (lf 1827033) (lf 1827033))) (node (node (lf 1433745) (lf 3391845) (lf 747687700647411744) (lf 1433745)) (node (lf 7449600047) (lf 109964048269376) (lf 7449600047) (lf 7449600047)) (node (lf 50033081294923) (lf 954873080621727816) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 8191120055436793167880) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 84023517546408279781031942) (lf 15436177510) (lf 7453250308979743342630) (lf 84023517546408279781031942)) (node (lf 34638441930791) (lf 9150359765465805717532) (lf 34638441930791) (lf 34638441930791)) (node (lf 1646737) (lf 1103490769484300296) (lf 1646737) (lf 1646737)) (node (lf 2023635) (lf 7010456379322219577356) (lf 2023635) (lf 2023635))) (node (node (lf 1297071879269629968) (lf 1116994970222805003) (lf 7969903268128231079992) (lf 1297071879269629968)) (node (lf 104466155389082) (lf 112158642372648) (lf 104466155389082) (lf 104466155389082)) (node (lf 1777753) (lf 1103512761730449446) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 828743699054985236) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740061023700435124228) (lf 3178821) (lf 7305766419586253045782) (lf 9740061023700435124228)) (node (lf 32438747504683) (lf 16643981352) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412670170696942895236) (lf 8486367065097252634678) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603338648727339076) (lf 675614717875765256) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 2214731785) (lf 3482023) (lf 101162049536032) (lf 2214731785)) (node (lf 62126769446957) (lf 131954818023496) (lf 62126769446957) (lf 62126769446957)) (node (lf 1495237412451287052) (lf 9150566957436944203852) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 130857723248810) (lf 7305766411889671651336) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 102815008792731) (lf 1116978478823964700) (lf 828753597881057318) (lf 102815008792731)) (node (lf 135802102669463) (lf 918820094346887196) (lf 135802102669463) (lf 135802102669463)) (node (lf 8043744303020015894674) (lf 134699570495500) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800631) (lf 6789140486433576091660) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351717) (lf 981894679258415176) (lf 999906876395864132) (lf 1351717)) (node (lf 106115691405487) (lf 1080990361923141672) (lf 106115691405487) (lf 106115691405487)) (node (lf 16711885013) (lf 1103500668310323256) (lf 16711885013) (lf 16711885013)) (node (lf 3162391) (lf 6789149498030877360148) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155653) (lf 3326231) (lf 747678908983590932) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1026932871938015243) (lf 8781650087062056714310) (lf 88255274378863047984037892)) (node (lf 105015911309471) (lf 136347898544168) (lf 105015911309471) (lf 105015911309471)) (node (lf 52232909840411) (lf 134702925938750) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 79174032212100) (lf 3162439) (lf 8191246163922941165590) (lf 79174032212100)) (node (lf 10994520702000933650442) (lf 112161729380396) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 47834058006599) (lf 918834387998048310) (lf 47834058006599) (lf 47834058006599)) (node (lf 125909316706469) (lf 6493947543058389352456) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187981) (lf 3424633) (lf 999906875724562464) (lf 1187981)) (node (lf 91882494649641645491159056) (lf 119860458373196) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 13758980237) (lf 8855473095452583051340) (lf 13758980237) (lf 13758980237)) (node (lf 1941733) (lf 7305793433487435923464) (lf 1941733) (lf 1941733))) (node (node (lf 120409073901723) (lf 100064886702120) (lf 8191210143922015158310) (lf 120409073901723)) (node (lf 135802505322663) (lf 981870489130188828) (lf 135802505322663) (lf 135802505322663)) (node (lf 1531272257522515988) (lf 1103475377126588436) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130743) (lf 738667311682322444) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1138823) (lf 3162407) (lf 882786897804951572) (lf 1138823)) (node (lf 30239321546787) (lf 1080989262411497483) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115624272048) (lf 8412670155297269645356) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832853205) (lf 134704670769240) (lf 14832853205) (lf 14832853205))) (node (node (lf 24740957921293) (lf 3457357) (lf 7010501423015074758682) (lf 24740957921293)) (node (lf 1351104630041640972) (lf 119858847760436) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8486466157489772093574) (lf 1035930177333149754) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 127008828350631) (lf 6125057697579801018376) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161207443) (lf 1105960) (lf 8781397866791225835556) (lf 14161207443)) (node (lf 3959857203) (lf 131955757547606) (lf 3959857203) (lf 3959857203)) (node (lf 7449731147) (lf 8412697199984778100822) (lf 7449731147) (lf 7449731147)) (node (lf 13503584176538181550126) (lf 5534689831825006821388) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 120956816408724) (lf 9329164328) (lf 828755796904312874) (lf 120956816408724)) (node (lf 35737953542185) (lf 1116991671687872552) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 1103489671180615706) (lf 1761367) (lf 1761367)) (node (lf 2007277) (lf 882782499758440460) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1409392645) (lf 3506477) (lf 7305604289999667413014) (lf 1409392645)) (node (lf 1035927981531652230) (lf 10469310492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1613893) (lf 8855256909476329340980) (lf 1613893) (lf 1613893)) (node (lf 105785658223678075989245982) (lf 8190984947447971807240) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 385041) (lf 3473755) (lf 7305766421785276301338) (lf 385041)) (node (lf 1062946280693858444) (lf 136351656640566) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119310502125765) (lf 1035933475868033088) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454243913) (lf 7231871349203642138632) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 810733704834072708) (lf 14228185172) (lf 8191210142822503530532) (lf 810733704834072708)) (node (lf 1387139475112755220) (lf 16107159664) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16174932173) (lf 1080990362862747750) (lf 16174932173) (lf 16174932173)) (node (lf 974947) (lf 5682272791614206427148) (lf 974947) (lf 974947))) (node (node (lf 12819095707) (lf 963870384875814966) (lf 8191210153817619808312) (lf 12819095707)) (node (lf 1531963) (lf 918844280247222312) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 1103490771363348516) (lf 118211661586583) (lf 118211661586583)) (node (lf 3252619) (lf 6272586620770541846548) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3277113) (lf 7010510428015306260502) (lf 1105927)) (node (lf 57728185999397) (lf 11543085096) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840344261) (lf 963869284760207412) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023779) (lf 5682272789415183171592) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302663) (lf 3359079) (lf 792724797103849504) (lf 1302663)) (node (lf 11745452199) (lf 125357211287616) (lf 11745452199) (lf 11745452199)) (node (lf 12175256455500754599946) (lf 8855473093253559795784) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 108807751456828358694338600) (lf 7453277314084833198088) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 963857191810515078) (lf 16644137080) (lf 7305703377987562766374) (lf 963857191810515078)) (node (lf 93696104730989123407855654) (lf 819740902544556060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167571) (lf 1103464381473275916) (lf 5839167571) (lf 5839167571)) (node (lf 1108019663920054450) (lf 738667307118886924) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2886000675) (lf 963875882433953856) (lf 7305793463174249873470) (lf 2886000675)) (node (lf 69823350956091) (lf 116556688949288) (lf 69823350956091) (lf 69823350956091)) (node (lf 1549287205854937160) (lf 1103483075587145776) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3162383) (lf 6125057704176870785044) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155659) (lf 3277083) (lf 8191147083631627206676) (lf 155659)) (node (lf 99517413499013) (lf 112159515197516) (lf 1071975465952804952) (lf 99517413499013)) (node (lf 864796144299262110) (lf 9150395803058917769260) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610379350171) (lf 1103503967650562116) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 109960827576454) (lf 3293511) (lf 738675003700281370) (lf 109960827576454)) (node (lf 11745452195) (lf 125355869110316) (lf 11745452195) (lf 11745452195)) (node (lf 98531217785703672605851654) (lf 963870384271835190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099004218327990436) (lf 7453178234893030866952) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1204243) (lf 3539321) (lf 108858631045152) (lf 1204243)) (node (lf 106114751766673) (lf 136353133035596) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886871693) (lf 1080976069211586636) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177933) (lf 882780300735184904) (lf 16175177933) (lf 16175177933))) (node (node (lf 8043618172539944263818) (lf 109960491499560) (lf 8191237165519779430438) (lf 8043618172539944263818)) (node (lf 9076653869361651925158) (lf 819749693805658152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307530437) (lf 1103490770289606676) (lf 119311307530437) (lf 119311307530437)) (node (lf 1117028512710705334) (lf 747674510937079820) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1204363) (lf 3309863) (lf 891794097059708948) (lf 1204363)) (node (lf 56628540203047) (lf 125352782102539) (lf 56628540203047) (lf 56628540203047)) (node (lf 5033730115) (lf 9150548925446248644652) (lf 5033730115) (lf 5033730115)) (node (lf 1810637) (lf 5460866824533992112136) (lf 1810637) (lf 1810637))) (node (node (lf 81000834017446539126980612) (lf 3391829) (lf 6789149501329412243482) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 136351522422836) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259987013) (lf 8412634137495366893632) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805189808295) (lf 7010501413119470108680) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1220629) (lf 12080701492) (lf 7453250307880231714852) (lf 1220629)) (node (lf 12148170915) (lf 126458467762266) (lf 12148170915) (lf 12148170915)) (node (lf 1695947) (lf 9150612001129799385178) (lf 1695947) (lf 1695947)) (node (lf 132507192058031) (lf 6124985642184786214924) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302559) (lf 1116987273641295883) (lf 828759095439196208) (lf 1302559)) (node (lf 11511056563710617616424) (lf 918834384642424872) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 52232641372183) (lf 134701985955872) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 1071933684510949388) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 891795194289324054) (lf 4630814725)) (node (lf 22542605918217) (lf 102265050841116) (lf 22542605918217) (lf 22542605918217)) (node (lf 55530505183301) (lf 8412580087702768582708) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967038159) (lf 666607513789169672) (lf 14967038159) (lf 14967038159))) (node (node (lf 385055) (lf 3211615) (lf 882790196339834906) (lf 385055)) (node (lf 4228259887) (lf 116560715481146) (lf 4228259887) (lf 4228259887)) (node (lf 119310502125705) (lf 8486421118188385828936) (lf 119310502125705) (lf 119310502125705)) (node (lf 57731273269289) (lf 747672311913824264) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7822230220957683957892) (lf 14630469643) (lf 8191246171619522560036) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 819740897712603164) (lf 101716973625493) (lf 101716973625493)) (node (lf 1679561) (lf 1103464381204840456) (lf 1679561) (lf 1679561)) (node (lf 679987) (lf 6493929530858903093260) (lf 679987) (lf 679987))) (node (node (lf 14966841503) (lf 1116992772206690358) (lf 7969876246530466807864) (lf 14966841503)) (node (lf 1414164371814563866) (lf 1080973869248479272) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 135804116066455) (lf 134701181108260) (lf 135804116066455) (lf 135804116066455)) (node (lf 3547567) (lf 7305604288900155785236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3162431) (lf 7305676347593705472022) (lf 581639)) (node (lf 57727649128457) (lf 13422362664) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377247941) (lf 1035926878798266420) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892579) (lf 6493929528659879837704) (lf 1892579) (lf 1892579))) (node (node (lf 1695903) (lf 3342697) (lf 882798990016725024) (lf 1695903)) (node (lf 16040452263) (lf 12885934144) (lf 16040452263) (lf 16040452263)) (node (lf 14698537163) (lf 1080973870188331080) (lf 14698537163) (lf 14698537163)) (node (lf 16040960171) (lf 8781442887394336833544) (lf 16040960171) (lf 16040960171))) (node (node (lf 1269787) (lf 1138814) (lf 8781442903887011250214) (lf 1269787)) (node (lf 101717107957927) (lf 9150449837458353291292) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916739) (lf 1103478675124649996) (lf 14295916739) (lf 14295916739)) (node (lf 2007221) (lf 855760899175350284) (lf 2007221) (lf 2007221))) (node (node (lf 15235063971) (lf 1035933476740448320) (lf 8191327250706466537534) (lf 15235063971)) (node (lf 69823216705591) (lf 117656200593448) (lf 69823216705591) (lf 69823216705591)) (node (lf 1549304248486494280) (lf 1103500667773452336) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3293455) (lf 7231862348601457147924) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548883) (lf 3490077) (lf 7305739396888977145876) (lf 548883)) (node (lf 810742502000967812) (lf 1117009264881107028) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 35738356228145) (lf 819749698637578284) (lf 35738356228145) (lf 35738356228145)) (node (lf 122610245001371) (lf 1103500669249847366) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 221195) (lf 3490121) (lf 855768595756744730) (lf 221195)) (node (lf 1417261) (lf 11543756844) (lf 1417261) (lf 1417261)) (node (lf 127007083520195) (lf 1035927978309894198) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029942616135) (lf 8781343808202534502408) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1812127763) (lf 3359103) (lf 6494001601647080685604) (lf 1812127763)) (node (lf 864788446912544912) (lf 125358553464916) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832738445) (lf 8855464092651374805076) (lf 14832738445) (lf 14832738445)) (node (lf 15906480301) (lf 8781541966586139164680) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143888236565) (lf 119856096297000) (lf 891803992664358950) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 1035922479140667432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510599237781) (lf 1103472078725873686) (lf 121510599237781) (lf 121510599237781)) (node (lf 66527500640313) (lf 7010555458514021908492) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597587) (lf 3522857) (lf 972858890352525332) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 1117024657037197323) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14161584323) (lf 9150611975841031946284) (lf 14161584323) (lf 14161584323)) (node (lf 14832738461) (lf 6051162634893771505672) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552835717) (lf 3539285) (lf 8191102050933888303130) (lf 112711552835717)) (node (lf 97318390243469) (lf 109963377180726) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 954868682575216704) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108012517094375590) (lf 7969732104954111623176) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10182981059645553156100) (lf 12214255627) (lf 7010555471708161441828) (lf 10182981059645553156100)) (node (lf 12282388627) (lf 126459138850916) (lf 12282388627) (lf 12282388627)) (node (lf 13893198023) (lf 1117012562812010586) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 7010429357724455305228) (lf 1974385) (lf 1974385))) (node (node (lf 6375612447) (lf 819754097288069172) (lf 7969876242132420296752) (lf 6375612447)) (node (lf 136902151184567) (lf 102263037575208) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311441748119) (lf 134703730999328) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040449) (lf 6493929535256949604372) (lf 1040449) (lf 1040449)))) (node (node (node (lf 13221568645) (lf 3391797) (lf 6272631657866327261206) (lf 13221568645)) (node (lf 57727649128487) (lf 116558702215196) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 864790092957876276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1004422578034032798) (lf 6789068426640514777096) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1187979) (lf 3342687) (lf 8781559990880253329434) (lf 1187979)) (node (lf 7449468971) (lf 131953878499386) (lf 7449468971) (lf 7449468971)) (node (lf 14564270217) (lf 8412670170690432434248) (lf 14564270217) (lf 14564270217)) (node (lf 66527500738633) (lf 7305676339897124077576) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10256777031044682629126) (lf 15301959780) (lf 6494019617145101828134) (lf 10256777031044682629126)) (node (lf 1098977826827436180) (lf 85770363011100) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1679505) (lf 1103483072902791176) (lf 1679505) (lf 1679505)) (node (lf 2007251) (lf 6125012663782550487052) (lf 2007251) (lf 2007251))) (node (node (lf 1297054836638056464) (lf 981886982677020730) (lf 8191246182614638837816) (lf 1297054836638056464)) (node (lf 102816351084699) (lf 1026932871938015272) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076770979996205891734) (lf 1103490771497566246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260681) (lf 738671705165398036) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1630343) (lf 3326271) (lf 7010591492808599076886) (lf 1630343)) (node (lf 89464347826477860678582280) (lf 15301640232) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8412670172896167502018) (lf 7822257256844736544822) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859747) (lf 7453160220494521352200) (lf 1859747) (lf 1859747))) (node (node (lf 1140957193) (lf 3285391) (lf 855785088431357984) (lf 1140957193)) (node (lf 26941189365801) (lf 119860189937736) (lf 26941189365801) (lf 26941189365801)) (node (lf 42336231399437) (lf 9150539935839179931724) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040681643) (lf 7969822176946659196936) (lf 16040681643) (lf 16040681643))) (node (node (lf 85232590957989897477251082) (lf 1035913685531148316) (lf 7453313359374526644262) (lf 85232590957989897477251082)) (node (lf 135802505339063) (lf 8855337961075482624028) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134419) (lf 1103492968776024076) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 6125057699778824273932) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013887651) (lf 105562176995392) (lf 891820485338775620) (lf 12013887651)) (node (lf 96114251527134608588390430) (lf 1080989262411497512) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16711885015) (lf 1103489673193881656) (lf 16711885015) (lf 16711885015)) (node (lf 3227925) (lf 738671709728833556) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3244321) (lf 7969849205141493235732) (lf 1138821)) (node (lf 8412526040113556504708) (lf 117656200593419) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691389105) (lf 9150485875051465343020) (lf 106115691389105) (lf 106115691389105)) (node (lf 999920078253801626) (lf 1103500669518282826) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1269899) (lf 3260747) (lf 84669374922778) (lf 1269899)) (node (lf 26941055082509) (lf 109963242962996) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023109831) (lf 8486367067296275890234) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 792708304429383688) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013707411) (lf 112159246352395) (lf 7453232293481722200100) (lf 12013707411)) (node (lf 1080969475564880016) (lf 14228111444) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8707854107422429315212) (lf 1035944470984310868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291535) (lf 8191327221019652587528) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1279038238836817932) (lf 131950724382760) (lf 1071947978162110502) (lf 1279038238836817932)) (node (lf 66524279136309) (lf 819754091852234792) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002018649834406036) (lf 1103500666028621846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437688) (lf 7969849200743446724620) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 872488965) (lf 3260715) (lf 6125012669280108625942) (lf 872488965)) (node (lf 127005875364007) (lf 131950724497520) (lf 127005875364007) (lf 127005875364007)) (node (lf 15235342531) (lf 1116987274044571692) (lf 15235342531) (lf 15235342531)) (node (lf 69825364418591) (lf 6789032397843495747592) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 7527046280383705464964) (lf 3277145) (lf 792718203792261146) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 119858981978166) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 57730333745161) (lf 981890280339488832) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755045) (lf 6272640657369000624136) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516339626117) (lf 13422878792) (lf 7969786163542802956324) (lf 99516339626117)) (node (lf 1387139475112869924) (lf 131956831289446) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16040714439) (lf 9150666049822886068324) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107185) (lf 7969660049559096819724) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 4228112407) (lf 98964502642699) (lf 972874283515314224) (lf 4228112407)) (node (lf 1116998273120780468) (lf 1035933474257109032) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 119311441649815) (lf 1103478676735262756) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 8191029990041315360788) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3522869) (lf 8191093041535610290198) (lf 11074183301)) (node (lf 31339370061861) (lf 126454307012636) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111747289283) (lf 918833288486420532) (lf 117111747289283) (lf 117111747289283)) (node (lf 1810649) (lf 7453151213295266594824) (lf 1810649) (lf 1810649))) (node (node (lf 1695889) (lf 3424613) (lf 765702099425329184) (lf 1695889)) (node (lf 11879702699) (lf 112163071557696) (lf 11879702699) (lf 11879702699)) (node (lf 50032947060803) (lf 8486529204579442917448) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642281) (lf 765686710423339016) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 100615985488019) (lf 16107044871) (lf 8191120071929467584550) (lf 100615985488019)) (node (lf 34638441930775) (lf 8412526031313100505116) (lf 34638441930775) (lf 34638441930775)) (node (lf 16174882961) (lf 1103492968507588616) (lf 16174882961) (lf 16174882961)) (node (lf 2023603) (lf 7231817308207136849932) (lf 2023603) (lf 2023603))) (node (node (lf 1297071879269613584) (lf 102263037575179) (lf 909828286778523704) (lf 1297071879269613584)) (node (lf 102816283967642) (lf 1026937269984591912) (lf 102816283967642) (lf 102816283967642)) (node (lf 48934106603593) (lf 1103478677137915946) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 855765297221861396) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205138888510980100) (lf 3195205) (lf 7969849206241004863510) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 1032232) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412670172895966150788) (lf 8855301946572114755638) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603338648727339044) (lf 693629111553441800) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 3288473609) (lf 3359091) (lf 891817184522125344) (lf 3288473609)) (node (lf 62126769446953) (lf 136352864600136) (lf 62126769446953) (lf 62126769446953)) (node (lf 182524098150412) (lf 8486529206778466173004) (lf 182524098150412) (lf 182524098150412)) (node (lf 130857723052202) (lf 7453340364479616499720) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 120407194837147) (lf 85771236130844) (lf 8781478932684030279718) (lf 120407194837147)) (node (lf 105015642841255) (lf 9150539909450900865052) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 1103464382010146836) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 7010501415318493364236) (lf 7986798679) (lf 7986798679))) (node (node (lf 29140078370853) (lf 1117002667811340360) (lf 1071964470836527172) (lf 29140078370853)) (node (lf 106115691405471) (lf 1117019159478976552) (lf 106115691405471) (lf 106115691405471)) (node (lf 136903762026697) (lf 1103503966845255736) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211543) (lf 7010510426915794632724) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 7305676346494193844244) (lf 286725)) (node (lf 99517413499043) (lf 1080976068271767563) (lf 972888577166475338) (lf 99517413499043)) (node (lf 7084410014100092207262) (lf 6715425585324827770924) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1558297154224275482) (lf 1103490773510832196) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 900799099506311300) (lf 3211591) (lf 891795196571336726) (lf 900799099506311300)) (node (lf 11745468587) (lf 116559775957036) (lf 11745468587) (lf 11745468587)) (node (lf 56630151028807) (lf 954863185017077814) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307497435301) (lf 6789095448238279049224) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11879456905) (lf 3449251) (lf 107759119400992) (lf 11879456905)) (node (lf 106114751783085) (lf 125358016593996) (lf 106114751783085) (lf 106114751783085)) (node (lf 121509793849541) (lf 9150621000632472748108) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941709) (lf 7453367386077380771848) (lf 1941709) (lf 1941709))) (node (node (lf 120409073868947) (lf 102263909990440) (lf 855775195645329446) (lf 120409073868947)) (node (lf 135802505322647) (lf 9150611967044938924060) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544182333624451366932) (lf 1103478675661520916) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781975) (lf 6494001588452941152268) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1204359) (lf 3211559) (lf 7453376399873705295892) (lf 1204359)) (node (lf 30239724216359) (lf 1080989264223535204) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953518256) (lf 8855392013067104190508) (lf 12953518256) (lf 12953518256)) (node (lf 14832853197) (lf 1103512765085892696) (lf 14832853197) (lf 14832853197))) (node (node (lf 42334217805837) (lf 3490125) (lf 7305649328194964455450) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 125356405981236) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8486466157489704943750) (lf 1080966173606936634) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941383) (lf 6272631650169745866760) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013756563) (lf 327691) (lf 6494019616045590200356) (lf 12013756563)) (node (lf 3959873587) (lf 136353804124246) (lf 3959873587) (lf 3959873587)) (node (lf 6375989319) (lf 8855419057754612645974) (lf 6375989319) (lf 6375989319)) (node (lf 16175194343) (lf 5682263784414951669772) (lf 16175194343) (lf 16175194343))) (node (node (lf 120956816408716) (lf 837764098019508268) (lf 972870984980430890) (lf 120956816408716)) (node (lf 66524816023605) (lf 98964502642728) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232775721031) (lf 1103490770692259866) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007261) (lf 7969885229540465754124) (lf 2007261) (lf 2007261)))) (node (node (node (lf 2483134469) (lf 3522861) (lf 7969687076654419230742) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 94568469331996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336097181763) (lf 819754096684089396) (lf 42336097181763) (lf 42336097181763)) (node (lf 14967070935) (lf 630578721601978376) (lf 14967070935) (lf 14967070935))) (node (node (lf 647185) (lf 3490139) (lf 8191210137324945391642) (lf 647185)) (node (lf 1433647) (lf 12214845494) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 9150666030031676768320) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454243881) (lf 7305658325498614562824) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 954848892909928580) (lf 14227767307) (lf 855774096133701668) (lf 954848892909928580)) (node (lf 101716973740197) (lf 16644030584) (lf 101716973740197) (lf 101716973740197)) (node (lf 1695945) (lf 1117024657439916144) (lf 1695945) (lf 1695945)) (node (lf 974899) (lf 6051207673089068548108) (lf 974899) (lf 974899))) (node (node (lf 14966579355) (lf 981884783653765174) (lf 855785091249979448) (lf 14966579355)) (node (lf 34638576050203) (lf 954873077803057192) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804653068487) (lf 1103492970386636836) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260675) (lf 6789095454835348815892) (lf 3260675) (lf 3260675)))) (node (node (node (lf 73735) (lf 3359035) (lf 7305658333195195957270) (lf 73735)) (node (lf 57727112224777) (lf 12080021544) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 9150566944242804670516) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876195) (lf 6051207670890045292552) (lf 1876195) (lf 1876195))) (node (node (lf 1433735) (lf 3457383) (lf 828753594659684384) (lf 1433735)) (node (lf 12819226795) (lf 126456722931776) (lf 12819226795) (lf 12819226795)) (node (lf 13893214411) (lf 9150620998433449492552) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205353373736) (lf 7969786148149640167432) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 963870385950048390) (lf 1032199) (lf 7969786164642314584102) (lf 963870385950048390)) (node (lf 93696104730989123407855638) (lf 7084387479601361141788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107603027) (lf 134699569905676) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 747674506507845644) (lf 2040053) (lf 2040053))) (node (node (lf 11208532131) (lf 981890281211904064) (lf 882809987549134910) (lf 11208532131)) (node (lf 69823350956087) (lf 1026938369496236072) (lf 69823350956087) (lf 69823350956087)) (node (lf 1549304248486510676) (lf 1103489672657010736) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3211535) (lf 6493992585651732906004) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286731) (lf 3293467) (lf 792714905257377812) (lf 286731)) (node (lf 125906229502117) (lf 963886877550231636) (lf 1071978764487688286) (lf 125906229502117)) (node (lf 864796144030826654) (lf 810742499382820908) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 121510733373595) (lf 134703328591940) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 109960827576452) (lf 3342663) (lf 747682203089240090) (lf 109960827576452)) (node (lf 12550791339) (lf 126455380754476) (lf 12550791339) (lf 12550791339)) (node (lf 98531217821732469624815622) (lf 9150566945342316298294) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 7969687068957837836296) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1543675923) (lf 3187075) (lf 118754235842592) (lf 1543675923)) (node (lf 132504104607917) (lf 13691240524) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832738501) (lf 1117004866230616140) (lf 14832738501) (lf 14832738501)) (node (lf 16175177901) (lf 7969885227341442498568) (lf 16175177901) (lf 16175177901))) (node (node (lf 8043618171440365453450) (lf 112159514787880) (lf 882796793409601574) (lf 8043618171440365453450)) (node (lf 9076653869361651925142) (lf 864785690750451752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307530389) (lf 1103503964429336596) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 7010528436916257636364) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335435) (lf 3326247) (lf 8191264177221939052564) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 125353654730852) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5033746499) (lf 963864886713696300) (lf 5033746499) (lf 5033746499)) (node (lf 1810589) (lf 5534653800828964536328) (lf 1810589) (lf 1810589))) (node (node (lf 95118293082253) (lf 3424597) (lf 7010510430214329516058) (lf 95118293082253)) (node (lf 95119232770189) (lf 12080627764) (lf 95119232770189) (lf 95119232770189)) (node (lf 40136939708425) (lf 918839885556187200) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720846534) (lf 7231862342004387381256) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 46732801187861) (lf 12080021515) (lf 7969759141945038684196) (lf 46732801187861)) (node (lf 12148170899) (lf 131956025983066) (lf 12148170899) (lf 12148170899)) (node (lf 1695943) (lf 1026940570264436826) (lf 1695943) (lf 1695943)) (node (lf 16040911055) (lf 6272559594774731063308) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214846491) (lf 1116987274916986924) (lf 7969849220534656024624) (lf 2214846491)) (node (lf 11511308769138242404392) (lf 1026920777309929512) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 103367511432038939215151174) (lf 134702522892320) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884494345342271550) (lf 5682272796012252938260) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9463472261) (lf 3260721) (lf 999881586956828694) (lf 9463472261)) (node (lf 57727112241189) (lf 105563585773596) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042054213) (lf 8486367063997741006900) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967038111) (lf 6051198663690790535176) (lf 14967038111) (lf 14967038111))) (node (node (lf 647199) (lf 3277151) (lf 7969885237237047148570) (lf 647199)) (node (lf 7449485359) (lf 117660227125306) (lf 7449485359) (lf 7449485359)) (node (lf 14564270277) (lf 8855355999663247949896) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642341) (lf 8781397851398063046664) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 954862087519248516) (lf 15301640199) (lf 891802893152731172) (lf 954862087519248516)) (node (lf 1098979476296319140) (lf 864776894657396764) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16174915785) (lf 134699301470216) (lf 16174915785) (lf 16174915785)) (node (lf 1666396739890462770) (lf 7969669056758351577100) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 999903581552459926) (lf 1116992771199516683) (lf 882806689014251576) (lf 999903581552459926)) (node (lf 1414162721943142426) (lf 1117002666804314152) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076798002144061571270) (lf 1103512761596231716) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178761) (lf 7969687075554907602964) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122439) (lf 3244351) (lf 7969759134248457289750) (lf 1122439)) (node (lf 57728185999369) (lf 13690830888) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747289221) (lf 9150666023434607001652) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 7010438362724686807048) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695919) (lf 3162479) (lf 891806189405683744) (lf 1695919)) (node (lf 16040583343) (lf 112163608428616) (lf 16040583343) (lf 16040583343)) (node (lf 14698504387) (lf 1117002667207360584) (lf 14698504387) (lf 14698504387)) (node (lf 15906463915) (lf 7010591485112017682440) (lf 15906463915) (lf 15906463915))) (node (node (lf 50031738724379) (lf 85771235426332) (lf 7010591501604692099110) (lf 50031738724379)) (node (lf 101717107957911) (lf 864776898818342940) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916691) (lf 1103483073171226636) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 882782497342226444) (lf 2023543) (lf 2023543))) (node (node (lf 11476983971) (lf 1080969472745799744) (lf 972881980096708670) (lf 11476983971)) (node (lf 69823216705583) (lf 1035947767908483112) (lf 69823216705583) (lf 69823216705583)) (node (lf 14564384981) (lf 1103503966308384816) (lf 14564384981) (lf 14564384981)) (node (lf 3326223) (lf 7305649324896429572116) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548899) (lf 3522845) (lf 8191183112428646236180) (lf 548899)) (node (lf 1026919682631049378) (lf 1117009263874179083) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 35738356228129) (lf 8412580083304722071596) (lf 35738356228129) (lf 35738356228129)) (node (lf 120410684874907) (lf 1103503967784779846) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 352267) (lf 3162443) (lf 882790193923620890) (lf 352267)) (node (lf 26941055131685) (lf 100067638165556) (lf 26941055131685) (lf 26941055131685)) (node (lf 127007486189767) (lf 9150666024534118629430) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616103) (lf 738665108095631368) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3422740499) (lf 3383707) (lf 6789149506826970382372) (lf 3422740499)) (node (lf 1080969475564880044) (lf 126458065109076) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15906480269) (lf 9150611997831264501844) (lf 15906480269) (lf 15906480269)) (node (lf 1957999) (lf 7969903241739952013320) (lf 1957999) (lf 1957999))) (node (node (lf 18143888236557) (lf 125353654517800) (lf 972868785957175334) (lf 18143888236557)) (node (lf 1515577) (lf 1080958476085461032) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 1103483073842315286) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872496543862660726840) (lf 7969786150348663422988) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1597603) (lf 3162411) (lf 999880488116797460) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1117024658312331376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235326147) (lf 1026915281496997932) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 6124949611188743929864) (lf 1826911) (lf 1826911))) (node (node (lf 112711552966797) (lf 3359063) (lf 6789167515727921758234) (lf 112711552966797)) (node (lf 130304007577765) (lf 112162400469046) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745221) (lf 963875881829974080) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720617126) (lf 8191093033839028895752) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 99516339626131) (lf 12214951990) (lf 7231916400593078714404) (lf 99516339626131)) (node (lf 12550824099) (lf 131956697071716) (lf 12550824099) (lf 12550824099)) (node (lf 14966972619) (lf 8855473108646722584676) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913457) (lf 7231790286609372577804) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080595991) (lf 864790093830291508) (lf 882802290967740464) (lf 2080595991)) (node (lf 136902151184565) (lf 900825483422728232) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610110881991) (lf 16442523680) (lf 122610110881991) (lf 122610110881991)) (node (lf 991345) (lf 6789077440436839301140) (lf 991345) (lf 991345)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 6493992586751244533782) (lf 10000375941)) (node (lf 31338833174537) (lf 117658213859356) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 900818889976905780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967087321) (lf 7010429355525432049672) (lf 14967087321) (lf 14967087321))) (node (node (lf 1187975) (lf 3514795) (lf 972862188887408666) (lf 1187975)) (node (lf 4228243495) (lf 136351925076026) (lf 4228243495) (lf 4228243495)) (node (lf 972888033719779464) (lf 8855392028460266979400) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500738601) (lf 7453250292487068925960) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10256777044238822162438) (lf 15436144742) (lf 6789167522324991524902) (lf 10256777044238822162438)) (node (lf 1098979476296204436) (lf 6641602571436743295004) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16174915729) (lf 1103486371437723656) (lf 16174915729) (lf 16174915729)) (node (lf 2007219) (lf 6272586616372495335436) (lf 2007219) (lf 2007219))) (node (node (lf 1297071879269629980) (lf 1026922978950807610) (lf 891813888269008952) (lf 1297071879269629980)) (node (lf 104466155454634) (lf 1035940071326973992) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076798002144061472918) (lf 1103500667102363686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293449) (lf 747678904554356756) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3350935) (lf 7969822184643240591382) (lf 1122313)) (node (lf 1400875) (lf 15435874344) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 8486340043499488362550) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 7969669054559328321544) (lf 1876069) (lf 1876069))) (node (node (lf 2214731789) (lf 3309935) (lf 891813885987192864) (lf 2214731789)) (node (lf 35737416605737) (lf 125357748158536) (lf 35737416605737) (lf 35737416605737)) (node (lf 182524098199620) (lf 954875279644983372) (lf 182524098199620) (lf 182524098199620)) (node (lf 15235375275) (lf 828737105206640648) (lf 15235375275) (lf 15235375275))) (node (node (lf 85232590957989897410068490) (lf 1080949681804935196) (lf 7969822193439333613606) (lf 85232590957989897410068490)) (node (lf 101717107859607) (lf 9150485866255372320796) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569923) (lf 1103500665357533196) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 6272631652368769122316) (lf 8121147447) (lf 8121147447))) (node (node (lf 15235113123) (lf 105561572507659) (lf 8191327254005001420868) (lf 15235113123)) (node (lf 96114251522628260181950494) (lf 1117018059967332392) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 136903762043081) (lf 1103490772705525816) (lf 136903762043081) (lf 136903762043081)) (node (lf 3277077) (lf 8781388850795878055956) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 855765300040679444) (lf 1204357)) (node (lf 1026919682631049348) (lf 1117012562409111563) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 106115624272048) (lf 900814491930394668) (lf 106115624272048) (lf 106115624272048)) (node (lf 990912328639266970) (lf 134703731245130) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1400971) (lf 3293515) (lf 6125057707475405668378) (lf 1400971)) (node (lf 11068262641749675245580) (lf 112162266251316) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7896134315035445444742) (lf 8486421110491804434490) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214755541699262988326) (lf 882780298318970888) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161191059) (lf 10470088732) (lf 7969741127546529169444) (lf 14161191059)) (node (lf 1080969475564863632) (lf 119861129461846) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1695823) (lf 9150666041026793046100) (lf 1695823) (lf 1695823)) (node (lf 13503521126143398363182) (lf 972852293282758664) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 86322065875085) (lf 136347495235595) (lf 7010555475006696325162) (lf 86322065875085)) (node (lf 35737953558569) (lf 864790088797028392) (lf 35737953558569) (lf 35737953558569)) (node (lf 9002984002601856041108) (lf 134700241584150) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521802424) (lf 855760901994168332) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1409359877) (lf 3309867) (lf 6493947550754970746902) (lf 1409359877)) (node (lf 819750800901554310) (lf 136348502573176) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14161633475) (lf 7084369478396991160372) (lf 14161633475) (lf 14161633475)) (node (lf 12913148743045081579550) (lf 7305541231908302716936) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 7527046286980976582794) (lf 3342681) (lf 7010591495007622332442) (lf 7527046286980976582794)) (node (lf 1062946280693907620) (lf 125356540198966) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12101532535098123534404) (lf 8486529200181396406336) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 57731273498697) (lf 6494001586253917896712) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117108525670533) (lf 13422362635) (lf 792723701350400036) (lf 117108525670533)) (node (lf 1387139475112869908) (lf 136354877866086) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16040845519) (lf 1080989263351119972) (lf 16040845519) (lf 16040845519)) (node (lf 16175194289) (lf 8191020978444014092300) (lf 16175194289) (lf 16175194289))) (node (node (lf 6375596055) (lf 98965375664180) (lf 1071953475720249392) (lf 6375596055)) (node (lf 136351858475188) (lf 1080969471201902632) (lf 136351858475188) (lf 136351858475188)) (node (lf 135804250415255) (lf 1103483074781839396) (lf 135804250415255) (lf 135804250415255)) (node (lf 3187075) (lf 675621314945531924) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 6272640665065582018582) (lf 13221666949)) (node (lf 26940786647049) (lf 131951865233436) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840311491) (lf 8412670159695316156468) (lf 125907840311491) (lf 125907840311491)) (node (lf 14899970264) (lf 7969660047360073564168) (lf 14899970264) (lf 14899970264))) (node (node (lf 1302667) (lf 3457381) (lf 792723697592205344) (lf 1302667)) (node (lf 11879702695) (lf 116561118134336) (lf 11879702695) (lf 11879702695)) (node (lf 99739700883462732043010058) (lf 8855464086054305038408) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129453998121) (lf 6789194527430081380360) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 118209782145171) (lf 16107233392) (lf 765703203097755686) (lf 118209782145171)) (node (lf 31339772698647) (lf 9150395794262824747036) (lf 31339772698647) (lf 31339772698647)) (node (lf 1974417) (lf 1103500665089097736) (lf 1974417) (lf 1974417)) (node (lf 1859795) (lf 7305604284502109274124) (lf 1859795) (lf 1859795))) (node (node (lf 1335331) (lf 102263910547514) (lf 8191327247407931654200) (lf 1335331)) (node (lf 855786745484361882) (lf 1035944469373550632) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426882133) (lf 1103483075184492586) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 882786895388737556) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 8191210135125922136086) (lf 79791760605864921497911300)) (node (lf 10994466657705893576714) (lf 98967589650476) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8412670172896167501956) (lf 9150449851752004452406) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13134550210374361710628) (lf 6051225685288554807304) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 3288604689) (lf 3539315) (lf 972881979022753824) (lf 3288604689)) (node (lf 62125695639569) (lf 13422805064) (lf 62125695639569) (lf 62125695639569)) (node (lf 13758980293) (lf 8855464088253328293964) (lf 13758980293) (lf 13758980293)) (node (lf 129757540335786) (lf 7969849198544423469064) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 102814874558611) (lf 94567328481320) (lf 7305766428382346068006) (lf 102814874558611)) (node (lf 105015642841239) (lf 8043744272225569259548) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972369429) (lf 1103466581033435156) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798647) (lf 7231862344203410636812) (lf 7986798647) (lf 7986798647))) (node (node (lf 55528357437477) (lf 1117002666804314123) (lf 8191327255104513048646) (lf 55528357437477)) (node (lf 106115691372719) (lf 126452293746728) (lf 106115691372719) (lf 106115691372719)) (node (lf 16711885001) (lf 134702523285560) (lf 16711885001) (lf 16711885001)) (node (lf 3227927) (lf 7305658332095684329492) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 548869) (lf 3195163) (lf 7305703368091958116372) (lf 548869)) (node (lf 125905692565667) (lf 1117004865827602443) (lf 1071967769371410506) (lf 125905692565667)) (node (lf 864796144299327662) (lf 7084360466799689891884) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1558295504352788506) (lf 1103492972534120516) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 900799099506311300) (lf 3227975) (lf 972859989864153110) (lf 900799099506311300)) (node (lf 11611234467) (lf 117659287601196) (lf 11611234467) (lf 11611234467)) (node (lf 56630687899719) (lf 8043744286519220420662) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820260036) (lf 7010456377123196321800) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1187977) (lf 3473785) (lf 909835981346619424) (lf 1187977)) (node (lf 132503030849709) (lf 126457528238156) (lf 132503030849709) (lf 132503030849709)) (node (lf 112713566560397) (lf 1035940072937799756) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941677) (lf 7969876220142187741192) (lf 1941677) (lf 1941677))) (node (node (lf 6862900449933387776138) (lf 105562444922920) (lf 7305793449980110340134) (lf 6862900449933387776138)) (node (lf 135801968320663) (lf 1026906485403975708) (lf 135801968320663) (lf 135801968320663)) (node (lf 1531270608053633044) (lf 1103483073708097556) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 6789149493632830849036) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335431) (lf 3227943) (lf 7969885233938512265236) (lf 1335431)) (node (lf 56628540153895) (lf 1117018059967332363) (lf 56628540153895) (lf 56628540153895)) (node (lf 1597507) (lf 9150539918246993887276) (lf 1597507) (lf 1597507)) (node (lf 14832853149) (lf 134705073422430) (lf 14832853149) (lf 14832853149))) (node (node (lf 80999653353768227677749252) (lf 3539277) (lf 738675008263716890) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 126455917625396) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 9150485886046581620800) (lf 1646665) (lf 1646665)) (node (lf 135805726941351) (lf 6493992579054663139336) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161240211) (lf 1138728) (lf 7010528450110397169700) (lf 14161240211)) (node (lf 12282405043) (lf 14362329174) (lf 12282405043) (lf 12282405043)) (node (lf 7449731143) (lf 1080981566769725526) (lf 7449731143) (lf 7449731143)) (node (lf 16175194319) (lf 666609712812425228) (lf 16175194319) (lf 16175194319))) (node (node (lf 990878240020267148) (lf 918828887084204043) (lf 7010591507102250238000) (lf 990878240020267148)) (node (lf 66524279119913) (lf 837769590141796392) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232775720983) (lf 134700510019610) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941725) (lf 891789699013197836) (lf 1941725) (lf 1941725)))) (node (node (node (lf 4630618117) (lf 3178801) (lf 8191048005539336503318) (lf 4630618117)) (node (lf 26940786663461) (lf 98966515908636) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734143692867) (lf 7084387492795500675124) (lf 46734143692867) (lf 46734143692867)) (node (lf 14967070927) (lf 5534689829625983565832) (lf 14967070927) (lf 14967070927))) (node (node (lf 253963) (lf 3539291) (lf 855768598575562778) (lf 253963)) (node (lf 3288719403) (lf 105565599039546) (lf 3288719403) (lf 3288719403)) (node (lf 14564270279) (lf 1080969472141819968) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755017) (lf 7969741112153366380552) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 954862087519248530) (lf 14228217940) (lf 7969876235535350530084) (lf 954862087519248530)) (node (lf 101716973740181) (lf 774704900767809564) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174932169) (lf 1103458883646619656) (lf 16174932169) (lf 16174932169)) (node (lf 811091) (lf 6124994649384040972300) (lf 811091) (lf 811091))) (node (node (lf 12819095703) (lf 1026920779659116598) (lf 8781505964177399201848) (lf 12819095703)) (node (lf 1414164371814629418) (lf 1026930672914726952) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122609976533143) (lf 1103500666968145956) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 7010456383720266088468) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 3391803) (lf 747680008495218710) (lf 188423)) (node (lf 31339370061833) (lf 12214255656) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111478853765) (lf 9150611980239078457396) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 6124994647185017716744) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695879) (lf 3539303) (lf 891803990382395424) (lf 1695879)) (node (lf 16040452267) (lf 131954281152576) (lf 16040452267) (lf 16040452267)) (node (lf 13758980291) (lf 1035937873914544200) (lf 13758980291) (lf 13758980291)) (node (lf 16040960227) (lf 8191147077034557440008) (lf 16040960227) (lf 16040960227))) (node (node (lf 963870386419851398) (lf 1106046) (lf 8191147093527231856678) (lf 963870386419851398)) (node (lf 93696104703966975552176150) (lf 837755301054070812) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430150867) (lf 1103472078054785036) (lf 14430150867) (lf 14430150867)) (node (lf 2007269) (lf 765688905285763084) (lf 2007269) (lf 2007269))) (node (node (lf 11476967587) (lf 1026926277485690944) (lf 7969885257028256448574) (lf 11476967587)) (node (lf 69823350956079) (lf 1080981565829988392) (lf 69823350956079) (lf 69823350956079)) (node (lf 12691900403601495457864) (lf 1103490772168654896) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3244303) (lf 6789140490831622602772) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548875) (lf 3326235) (lf 7010591491709087449108) (lf 548875)) (node (lf 125905692565637) (lf 1026937272333533268) (lf 125905692565637) (lf 125905692565637)) (node (lf 860289795624386718) (lf 8412535047308448284716) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245066955) (lf 1103512763743715396) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1138699) (lf 3408201) (lf 765696601867157530) (lf 1138699)) (node (lf 12550758563) (lf 131952938975276) (lf 12550758563) (lf 12550758563)) (node (lf 98531217821735768226848774) (lf 8855464076158700388406) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099008066820014244) (lf 8191047997842755108872) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1812111379) (lf 3219847) (lf 130849266532384) (lf 1812111379)) (node (lf 132503030833297) (lf 117661971955796) (lf 132503030833297) (lf 132503030833297)) (node (lf 15906480325) (lf 8043744303011894837332) (lf 15906480325) (lf 15906480325)) (node (lf 15906676941) (lf 8191246156226359771144) (lf 15906676941) (lf 15906676941))) (node (node (lf 8043618172539877081226) (lf 116557292929064) (lf 7969885243834116915238) (lf 8043618172539877081226)) (node (lf 9076626847213796245654) (lf 954857684640038952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 134700107366420) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121032793) (lf 7969759128750899150860) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1597579) (lf 3408169) (lf 909808495569223700) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1117019160754192486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277955) (lf 9150566939844758159404) (lf 13356277955) (lf 13356277955)) (node (lf 14832804045) (lf 5682227753418909384712) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552868493) (lf 3473749) (lf 7305658335394219212826) (lf 112711552868493)) (node (lf 130303739125925) (lf 102266795671606) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745223) (lf 8855392024062220468288) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720846502) (lf 7305649318299359805448) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10182836931262867980292) (lf 12080734260) (lf 765702103586127908) (lf 10182836931262867980292)) (node (lf 12550856883) (lf 136354072559706) (lf 12550856883) (lf 12550856883)) (node (lf 1827023) (lf 9150666044325327929434) (lf 1827023) (lf 1827023)) (node (lf 16040911023) (lf 6493920523659648335884) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214846487) (lf 94566456066059) (lf 855780693203468336) (lf 2214846487)) (node (lf 106115288719541) (lf 100064014286888) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110882003) (lf 134703328296992) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040505) (lf 675621310113693716) (lf 1040505) (lf 1040505)))) (node (node (node (lf 10000343173) (lf 3309873) (lf 82470351667222) (lf 10000343173)) (node (lf 31339370061863) (lf 109961632350236) (lf 31339370061863) (lf 31339370061863)) (node (lf 55531042086981) (lf 8855301945472603127860) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099727) (lf 6124985639985762959368) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 647215) (lf 3293535) (lf 891797395594592282) (lf 647215)) (node (lf 3154468903) (lf 125356808634426) (lf 3154468903) (lf 3154468903)) (node (lf 13490495625) (lf 9150503904843137646664) (lf 13490495625) (lf 13490495625)) (node (lf 62129454227529) (lf 6494019600652427411464) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1237015) (lf 15301927012) (lf 972867686445547556) (lf 1237015)) (node (lf 1098979476296319124) (lf 1026906483658653724) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 13758963857) (lf 1103472077786349576) (lf 13758963857) (lf 13758963857)) (node (lf 2023669) (lf 675616916899020812) (lf 2023669) (lf 2023669))) (node (node (lf 35736342749213) (lf 864793392365174842) (lf 8781532985775163473976) (lf 35736342749213)) (node (lf 105015911276699) (lf 109959619084328) (lf 105015911276699) (lf 105015911276699)) (node (lf 8191327264458147414166) (lf 1103483074916057126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211529) (lf 8191048004439824875540) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1237127) (lf 3277119) (lf 7305703369191469744150) (lf 1237127)) (node (lf 89464347826477860678582308) (lf 14227767336) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125907840311429) (lf 1080962875072053300) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 7231799291609604079624) (lf 15504007331) (lf 15504007331))) (node (node (lf 7600842271574581133446) (lf 3244399) (lf 891809487940616224) (lf 7600842271574581133446)) (node (lf 8781505959783715651750) (lf 116561655005256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8043708269824413548682) (lf 8486457149184428113996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040878283) (lf 7231952413996934955016) (lf 16040878283) (lf 16040878283))) (node (node (lf 85231410240267290920763402) (lf 819740903416971292) (lf 7231952430489609371686) (lf 85231410240267290920763402)) (node (lf 105015777091751) (lf 7896107269240841109532) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698602707) (lf 1103489670241091596) (lf 14698602707) (lf 14698602707)) (node (lf 8523817079) (lf 891789696731185164) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013854883) (lf 1116998269764829248) (lf 7969885260326791331908) (lf 12013854883)) (node (lf 96111964126363120197550110) (lf 1117012562409111592) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136903762043093) (lf 134701986414640) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178773) (lf 7969732111551181389844) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178785) (lf 828743702276407316) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1117009265149542484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356162593) (lf 9150449846254446313516) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253867210) (lf 134703462809670) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 614411) (lf 3195211) (lf 891797393312579610) (lf 614411)) (node (lf 26941055131661) (lf 102266661453876) (lf 26941055131661) (lf 26941055131661)) (node (lf 127008023060679) (lf 1080963974583681078) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 747672307484590088) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10134659219) (lf 1105931) (lf 7231871364596804927524) (lf 10134659219)) (node (lf 1080961229026328720) (lf 131955623329876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121509793800333) (lf 1026937271729553492) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574823) (lf 8191264170624869285896) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 15944730714125) (lf 126453166161960) (lf 999890383721447462) (lf 15944730714125)) (node (lf 35737953558581) (lf 1116987273641295912) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510330671253) (lf 1103489670912180246) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775325369) (lf 792710507210866700) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 1071938082557460500) (lf 7158066364012550996100)) (node (lf 100617059360931) (lf 131950456062064) (lf 100617059360931) (lf 100617059360931)) (node (lf 13624729795) (lf 9150666019036560490540) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451415) (lf 6272523563778688778248) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 6346382602072256233604) (lf 3178841) (lf 765696606027989018) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 116560447045686) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933166948361) (lf 8855419045659984740416) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870067985174806694) (lf 738665112659066888) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108525670547) (lf 12483387450) (lf 7305703376888051138596) (lf 117108525670547)) (node (lf 12550824083) (lf 136354743648356) (lf 12550824083) (lf 12550824083)) (node (lf 16040714443) (lf 9150621013826612281444) (lf 16040714443) (lf 16040714443)) (node (lf 7584161841) (lf 7305577262904345001996) (lf 7584161841) (lf 7584161841))) (node (node (lf 4228112411) (lf 1080962874132037643) (lf 7969885249331675054128) (lf 4228112411)) (node (lf 105565532897460) (lf 918839882200645672) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610110881943) (lf 1103473179177041956) (lf 122610110881943) (lf 122610110881943)) (node (lf 991297) (lf 7305586274501646270484) (lf 991297) (lf 991297)))) (node (node (node (lf 11074117765) (lf 3473717) (lf 7305649325995941199894) (lf 11074117765)) (node (lf 57728185999399) (lf 119857237147676) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853827) (lf 8486421107193269551156) (lf 117111478853827) (lf 117111478853827)) (node (lf 1827037) (lf 7231790284410349322248) (lf 1827037) (lf 1827037))) (node (node (lf 1302673) (lf 3375461) (lf 8781623041275036631066) (lf 1302673)) (node (lf 7449468967) (lf 12483280954) (lf 7449468967) (lf 7449468967)) (node (lf 1663051) (lf 9150539933640156676168) (lf 1663051) (lf 1663051)) (node (lf 57731139051561) (lf 7969759126551875895304) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10256777044239291965446) (lf 15435874315) (lf 7010528451209908797478) (lf 10256777044239291965446)) (node (lf 1499191) (lf 8412490002516081475612) (lf 1499191) (lf 1499191)) (node (lf 1974473) (lf 1103489669972656136) (lf 1974473) (lf 1974473)) (node (lf 2023651) (lf 6789095450437302304780) (lf 2023651) (lf 2023651))) (node (node (lf 10625612834976808796176) (lf 1035930178205564986) (lf 8781541992974418231352) (lf 10625612834976808796176)) (node (lf 104466155454618) (lf 1117004865827602472) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076798001593970114710) (lf 134701315325990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326217) (lf 765693303332274196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40134926016521) (lf 3547567) (lf 828744801788035094) (lf 40134926016521)) (node (lf 25841543503907) (lf 16107044904) (lf 25841543503907) (lf 25841543503907)) (node (lf 8412634141899923931268) (lf 7822284278442500816950) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 8191029983444245594120) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473613) (lf 3342703) (lf 972878680487821344) (lf 3288473613)) (node (lf 62125695672361) (lf 126457259802696) (lf 62125695672361) (lf 62125695672361)) (node (lf 182524098199564) (lf 9150548943038434689100) (lf 182524098199564) (lf 182524098199564)) (node (lf 130857723248842) (lf 7231979435594699227144) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 87421711769747) (lf 1116978477548142603) (lf 8191183122324250886182) (lf 87421711769747)) (node (lf 135802102669479) (lf 900805695837372444) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569875) (lf 1103503963892465676) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 6493992581253686394892) (lf 8523800679) (lf 8523800679))) (node (node (lf 8338730055520019054755) (lf 954873077803057159) (lf 972885278631592004) (lf 8338730055520019054755)) (node (lf 106115691405495) (lf 125352782102568) (lf 106115691405495) (lf 106115691405495)) (node (lf 14564368585) (lf 1103492971728814136) (lf 14564368585) (lf 14564368585)) (node (lf 3326229) (lf 6494001592850987663380) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3293473) (lf 7305793440084505690132) (lf 1335429)) (node (lf 1368103) (lf 1117012563684425818) (lf 1368103) (lf 1368103)) (node (lf 12953567416) (lf 8412634126500250615852) (lf 12953567416) (lf 12953567416)) (node (lf 999919527894007962) (lf 1103512764146368586) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1663115) (lf 3342667) (lf 6272631660065350516762) (lf 1663115)) (node (lf 1351106279510458404) (lf 116560312827956) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8486430125394151096454) (lf 918836587021303866) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 891787497707929608) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403111059) (lf 10469212171) (lf 8191102056431446442020) (lf 10403111059)) (node (lf 1466419) (lf 125358687682646) (lf 1466419) (lf 1466419)) (node (lf 5302214727) (lf 1080980467258097748) (lf 5302214727) (lf 5302214727)) (node (lf 13503584177088541343790) (lf 999873891047030792) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 121506572181645) (lf 136348770959400) (lf 7969786166841337839658) (lf 121506572181645)) (node (lf 66524816023607) (lf 918833285130780712) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002017000365523092) (lf 1103472078994309146) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521802424) (lf 7305793435686459179020) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 2483101701) (lf 3440941) (lf 6789095455934860443670) (lf 2483101701)) (node (lf 1035923583015338118) (lf 136347898544139) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15235375299) (lf 7527091336166825705524) (lf 15235375299) (lf 15235375299)) (node (lf 12913288357382577569822) (lf 7453115184498247565320) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 7527046286980775231620) (lf 3359067) (lf 7969822186842263846938) (lf 7527046286980775231620)) (node (lf 1062946280693907596) (lf 126456051843126) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12101532535098123534344) (lf 8855464081656258527296) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 57731273498665) (lf 6789149491433807593480) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117110136348821) (lf 13422911560) (lf 8781442902787499622436) (lf 117110136348821)) (node (lf 11363446580124630417428) (lf 15436071014) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 13893214409) (lf 1117018060370149476) (lf 13893214409) (lf 13893214409)) (node (lf 16175177905) (lf 666609717644263436) (lf 16175177905) (lf 16175177905))) (node (node (lf 6375858207) (lf 837769595577647158) (lf 7231979461982978293816) (lf 6375858207)) (node (lf 136352328261814) (lf 1116998268757737512) (lf 136352328261814) (lf 136352328261814)) (node (lf 122609976631495) (lf 1103486373316771876) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195139) (lf 6051225691885624573972) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 6494001593950499291158) (lf 13221798021)) (node (lf 57727649128485) (lf 136349911810076) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377182403) (lf 8855392017465150701620) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 8191020976244990836744) (lf 1859683) (lf 1859683))) (node (node (lf 1433739) (lf 3506533) (lf 891802890870751264) (lf 1433739)) (node (lf 12819243183) (lf 117660629778496) (lf 12819243183) (lf 12819243183)) (node (lf 12175202411205714526218) (lf 9150611991234194735176) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500509225) (lf 7010555456314998652936) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 118209782210711) (lf 16107044875) (lf 6789194543922755797030) (lf 118209782210711)) (node (lf 34638307581975) (lf 6863008536317934354460) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080977173958426768) (lf 134699302060040) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 1859763) (lf 7453178237092054122508) (lf 1859763) (lf 1859763))) (node (node (lf 2617548835) (lf 900825487650652224) (lf 972878681561825336) (lf 2617548835)) (node (lf 1564735) (lf 1080980466318344232) (lf 1564735) (lf 1564735)) (node (lf 66526426882121) (lf 1103500667370799146) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 891794094777696276) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205152082650513412) (lf 3260741) (lf 855766399552307222) (lf 9740205152082650513412)) (node (lf 10994520702001000833034) (lf 100067101294636) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1630279) (lf 864791192469504054) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 6125012661583527231496) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9731940489) (lf 3252619) (lf 891820483057057824) (lf 9731940489)) (node (lf 91880723694654925561987088) (lf 116561923440716) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832738507) (lf 9150611993433217990732) (lf 14832738507) (lf 14832738507)) (node (lf 130857051963562) (lf 8191210127429340741640) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 120407060603027) (lf 100064618266664) (lf 7453340380972290916390) (lf 120407060603027)) (node (lf 100617327796375) (lf 9150548916650155622428) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972254741) (lf 134700106776596) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 7453223273088327909388) (lf 16712130791) (lf 16712130791))) (node (node (lf 55528894308389) (lf 1117002668079775816) (lf 972886378143219782) (lf 55528894308389)) (node (lf 106115691372703) (lf 1117024657037197352) (lf 106115691372703) (lf 106115691372703)) (node (lf 1117012018962530504) (lf 1103489673596534846) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3277079) (lf 7969741118750436147220) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p41000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dc6084936ca6df221444bc90f112d4db604e82db01dd1f8e03280d10fc624343e6807d000a08729b5c30f01dd4da63d58642a5b3034496c8152910f03443f187e7121a23fc3e6888700f6001c244536780e20b74077535f836e024c9af536586be26fa9b1c52f0ca54d861af882aa6bf044c9aec35f25f14d6e06d831aa6b319d410b5357807602aa9aad2fb10714d2e07d85250d2e4d2a3f6c7ed01a10fd63d583f4a6a701940a9535188220c4a9a7c3e103a14d361ab823ca69709ac25987c380ca1f0a9a4c7e301a1087610e822e974f0f8c5d347f98ff2243440b81d8a4a3016c92853478fa223fc40d81d8a68b0194125803f00f14d0e97d884aa68303e412882c910554cfe479881d03a54cf60328041097201ea99dc41706054ac60d580d701d21eac39083f30e66104418d482b80ca4b8c468882b045a004400292b0a5c701943ea880125c54b5e96b823290df23cc43752bd81a24af40ec533985260c4a99bc2df185d4cd696d8808907b234441e533388420f02998c06f039216dc0b1487d91fe21f2997c1e7057d4cb608b92a4911b21d4446482390460342995c057055a4ca60f382128fcb1f940685327a5fa0742965c1e525954c963d78d3ca647019407980a700f64c8697d87dca63f044c0a8427b878a09ea94ac07125294c7616f840a9223025413d48679222219a98dc06501f206bc0e8815126334b6c40d483b91e620ea930c06d24c11f8641e88d10fc14c5e08082b306254bce04c810105664bca98ac2dd04794c4e42b883191f220c294ac2dd25294c461de841ea61f4b6c41c4903920a240a3f5c7eb01a122ae48888aaa61b0c8c19e530b86460f22930c10525c120d641a926105fd4c26191833a985f070c20747f18fe2243c3e74c2b985e18dc61553078a6203ba3e4c0ff0f914a9603781c725494c161a58212a5ef0c8c97b5303921a20d2980c7b718314bfe32c85d2904f23fc41352fd90364bee47f87d0a5eb01a412892f4a5f3019c06892d902b14bde19d88bf0791219648a8864909303ac2074837906e212418052f5807a01e23edc90f0fb523ee3a688fb11ad4bce02b80b6a5cf025403481e325ce09f441292f1921e20da96bd2d7104d4bbe03492e6a5a706b40ca80d10152208e3f1890d0fb11f2604c804d016d1f1e44680d10f921fb23dec82310561ef43e387cd11164b4a976c7e701a11f0e06887e30fce1ef43e187cd110e4b4e969807ca5d723fc44352e99056234444552e783c608ba972c42d0b561242971c07900060542424c90f10914b860278082a5bf027c29580eea5bb4b6406852d5a5aa034296dc8ff0ff94b663fe92d791fe1f9a96ac7e924b60542427c7c7109d4b4e003848aa5a324343fc52cf80ce00fc07c92cd80f24a7e068929f0f994b2e174807106de08f2964c8f310154b1e2608476a55b4ab441152c5836a0542961c2e9071d4b064868822a56f4adc3fc4807921e201a441c90d11054afe0688807121e1f9295ed29f102d062e04d818aa577035c18952b981a21f8c95bc7bd102e074a95ac0ff01054ace08b81608fff1ffc4798828a563054403c92af8ff24ab648687cca5572064954c90f0fe123ee48a88faa54f1f1c41552a586e2058210ec82b01a21f1c3f54215842a007c10e44d189a202220c7c09b031d4a8e0f1822c831f047c0c752a185fe0344423929f921a1f8a94ecb970f5e2e6294dc0d725330364207529780e20ba494ac1e5047902260368088a52701c417481e5047d4a460108035042548d60299234a51f30ec3d88c368813026c0c74407881203a4203528d81d6102a430c76908c218bc2cc47cb8f96218245fc8bf10c94a2e3b485ef0f394a260f781f10ec54a1e48088539222214a942c76b064e0d3a941c7830eca0ecc3ce5281a4aa00da93fc057042d217648a885c917f245442848ad920a22b2408c8bf122a20423cdc7650f3549f6454927b922a22fa93cc7650f3122d631681a48b5b16b44548915116921564828854a4ef108493ac311061203ba939c751245149c61728290a4df1de41f28362a4db176c935c5630b0149a600e803308e93e867d0829b236507a60f481e707b5499e2e385bf025149960368105010548fe21b923e9a13045c0a14d059a121ae43668d049a13342435d8d02a4c7050c0188218a4c32434423486b921a21aa92fc073093e1e1424e525d9112496e47987fea4b30ca41a6525781c2039c01b525583d207ac3b145cf8f0a173c0398533093d494e0398533093949461a58142a49f14f4077524d823a15e2925c7570eba1742818d0311f7616a4814479f8efe1e7a924c06d0105232648688c8a48f045c0a247a18bfa1e82922c7650f41490e0368105010d49061708730a47f027c29984ee8bab17543ac85cea47b195c3d4523b8ba2173c3c29238a467027c2189232a47314b403984c1085e127a91bc06d0a5a132424f523580da041c2678084a46713f429584eea46314b4264849ca45f15c42b987610ea60d34916c211041200da915c7130ea648a631987a8a44f07b414848d992222362912c713244718ac3d452218ec21d640e081c30719487e3b0875302760d3a90ec6a92425486e2a2855901dd244e48a8912a433049c0c452178eba1d6435986ad05d608f290ac56b0ada00da909c1ed05c60912908c227073a09ba907c4870979) (ReplayFast.packedGroup 6 0x6dc0b7542b881a50a619783daa84f1c34160542587f603baa11c2df03962d92a10c1cb249d507e0a2814d02360d32a0ec731283719ac37e541988521222a0bc72701dd50562d18162a8271c2c3d454118fa201e2a07c11702d1503602f8474a747071c03793a2a817074c05494098fb62062a03d37308f1501601d8195264d500e29e93d2a8030e141be8762a7ff0b2434a93fd8e6a1c72927c2ed249d4fee29c85c709454fe633286fca5d34ba424753f78fe61f729fac66b0d654fce38086fca7e306540e953ef8a7212721d5c3ab25454eae97d87f325b64eac03d53ed86460f1a9f5c477006a08629f4c52d09394f9e06c80d70815067e081819f0a2602e29f2c42f08e94f8e01a8476a7c3495410b53df8eca1ea29eed2f7025d4f6e0a992d10fdd4f662d58158840719dc10153d78062086a9eac57f02614f4e1768730a7a3054c99a8170a79f064c0e953cd878610129e5c3c3081d4f262d1869109494f1e31787a8a78b01f495692a2a78714ec217849ea6774cec41c53c18a5a12929dfc51501750eae414886307554ef617693bb8a7603ba41bc2c7106e09f29dcc2ed08194ede1e1841108094cfe053933f0fbd4ed6081851101754ece2178478a76310441db53af8e0e0afa9d6c0a70fc209f241ac095052a078441a53ab8262176c0a9538b86024df63dc82fea6ab4d5403e5373886a10cc3b1536980ae0ae428c80baa6bf0ae43d4535780f24abc962535390ba21429a5c04f24910e460cb83909017202c0b1534980a249229a0c11724a14cee41392a290171e241c54391821e202a1c4c3890eb60e42991c233260b4ba424543ad8f260eb23f3c0710fcd4ac629492b0906b0b1c41a48238122208a10ec06904394b5e03492d6a5a703d496952e785924d2a3dec06b0f794b3e0d792ce8b9f173c2e8480b85a2202a13dc09504f54b96165933aa5c3025c9b952638a524da248ac2d526bd243e29092e4921b0244991490580b6498a47fc1af271523f6039937c91f306bc9a948f7835e4d0247ac09126ad23ce16792e691db016c98247a18eca1e8203ec06500f901e6032807880ff019403f407b80ca01ea040c065010105be049816e845b01a411640ab812202aa140c095050109f604a827c82e3024c0b84175812605d2246c06b0919122e035848a814f024405344df812e137a244c06b091112460358490891f01ac2474173812605ca118c069046108d60348234845f01a4117423380d208ca0acc06702b1054e033815282ab019c0aa415780ce055a0a8c06702a1137604b84dc89c3025c27040a9812202a2141c0950505138e04b84e284ff025413f47998eca1e62475c06f25c1236e48288da8f8323fc3e048b991fe22e2410c8ff10411fce47f87f291ab24349a447bb921a1eea44ac90d11d921de486889490b721dc42d484590ee2112419c8771065205643b8814918b235446248b191aa22c2452c8d51149224e46a88929027235440948e591f22392451c8f91145224647c889091bb23e446e48e3922a238a43ac87511ed23a643a88ea91a721d446948bd90ea22f2440c8751101234646888f4919b234447448bb91e6233243dc8f31175218e4798862903b23cc40e47bf921e1efa3e2c90f10f51d3647e874c802f1f1400b47c18f82005a3dfc7bf002d1eee3dd8016a64f03e40329326a7530f140db82d107dd4e9e03281ad01f6094401e8193264d4a8e03492a2a58b044c03392c4a73f06b49cf531580e24c52945c781251549c604e92708f3f1d943cf523180e648c2277c09f09dd02fe04c80be8177026405d46898ece1a221a8c76b06a10d4e3b58352a43b01c490e423d80e208f2122c071048909060388240847f01c411f424380e2090a148c09d0521489e04e92268b371da42cd449f80e6127a0b0c06f02c1059e037816682d301bc0b4408b80da022a05cc099017102de04c80b6817b026405e416580de05920b1c06f02c51a1e3b386868d1f1d9c347468b8ece1a2a346c7670d1916863b485a08b3b1da42ce45998ed216622cfc7690b3d021e0368086869f1dac1a743558ed60d521a6c76b06991e763b2879ca433026c90c4189813606220c3c09b030d063604d818c894301cc25044a380e6128a24ec07309394e963bf9278a4b31dac92c5253886e494a921c0512485484e0389212a7470bb49834835906a09f23e8c7d111fe206c0e95327a64e01e29d0ce5b032e38fa959c06f25654e7e049810f032605ba9cec671006d4e6e38287a8a733215c420c8f910814bd607d92f4a72f1c3c3d453958e260af23ccc5f50f021e6298fc2cb01fa105c17f480b812a06dc1e2880b02dd20ee0db806906be4c7a252c0730949202e141883b10154e4e971887191a221c29c8c35d1055227e43a889e900b2434402538f812203dc14d8045014d4e361a583b6a71704340a85389806611ea9c3c09b038a2d929c2c03508f54e0e0f28216a70301b402880868fd323cc466863e810b01b404240d18fd2034295ac04d00da4ad2042c5f101094dfe0289264a6fb04249a6c52d01dd2d960848b5f8a5e03ba041c027003e020a411c82301551ff65af83e516c90236029808c8feb23cc3fa47e780ca034403287e711fe1ff49a68150a6f7105c0e85379812a4be29bbc8830f994dd64038884a6e710b427152d7a5ae0342951c2cf2545)) (q (ReplayFast.packedGroup 6 0x454a86dc24b048e3b3a7c9c299052a3e4a7bad5a31eea25ba7bdcf7b052e44ca7ebd5a50526037c06e80d30e020c5c7e1c40f08413d9e04e8fc31ece06540cb8fd69ecf3f0c04c809d1e5a064c7b34f75813202747ba819521b5569604f809d0f521d4437e4935876a515449a55a3a24e414c1af9110ab431b4433d55978bde25ae3c09278926f027c04d86232b2d24d649b8934928f2484497812d128d24de490896b126d3ebe7d68f23032a3eba4b5c02b00360ed40a180df01ba103c4b583eb1f8d567e015801b02895676316809901360692acdc33d2b33216c4595455813200ac00d809b28aa0682acbc5690c3942763d381a4a07342741af9038ab2b1b444cf544981ba5122ac9c03b00f1564604c809b211a3f040cc8f52ab0b523416054978e1a0afa849c8dd0cf1423e0fe94fa9f87026404e809b1eaa423c0cc8fc29fb7147ca4b4fc78132026c7b5cfc72b0a3f6c0cb8f6a90cf219c42f4fc79f8e424aac7c2b5062d56363e5890aab171dac3d45589807601ec99088f4ab0f1e043ce4fc79f8e06647ac5585832606547995583832e3dc2ac0c2e303da08faabfc677178d55f699e957ba55e0542abcc2dd2ae555de02c80ba97a32f6c5e8844b178907ce0f981f50ec555d604a82c70fd555ce0f2823ea6df147c216849126de138a3ddc06903be1eeaab8c523085a1a64248556f8d32123aab6c11325b155ae135955922f155a616a81bf25d9559e02a956582020aa405d556383860f440c35561a466196c30c555f8a76128aaaec2db054e556e0f38290aab35564774825522d15566134824f04ce3b2aaabc7af0f6e330aaaac7af2aa9338e36986cd19c555563da8d42998f1ed466355538d821b1c35d8cdcaaa31ed43d78ceaaa9f5534aa787b10f663312aa7cd450f723322aa6c7b50f5e331e3db8cc6aa9715c42e2843b0ec554fe037953eaa93017ca035547aa6603bc04d83daa36f46dc24455458dfe1c1427755438f0217cc93c55418bd222f645e87d6aa7f01cc2ea553d83c24142a9dc60309b954e602d8148aa6f1aa41225535836a044c0b753d580924f52a99c09d05ca03baa98d23f2a5f1c1437c552da4663ce2a95c57f0bc51fc625b857f0fe201eaa94c10d02263c923f8c7f10261549e0928408a5b3019c96c5525821a065ca91c1b502de4cd40a95521852e078c488551f80be00daa8ec1e105322442a8dc66d2a331e1c3b140af86161c4c05782beaa2f0b1c0f0829504f9545629386930915544e0e0811f02d154462da950f8a72128aa75c53329d54b760d792dd02ad54360e183d105ca1012a85c3d124e154263c183b10f39541e2f685f108e9541615b831d820202ea18ac31d01b20c52a81c3f7065e0f52a80c633016a06a2a7fc2df081d53f6a118424a9f7198433d54f98c521ea2a7bc6290b3153d63c1879aa9e715bc30c414d8232061a0a3c14d003a051aa78c2e5081953be2b48598a9db1c043d454eb886e127aa74c7110f51539e3b2847ca9cb1d949cd447d8e0e1ea2103c669040e1a22239c473004211f2a71c103017553862188474a9bf49e43ab8688a9bb216c19d54db8ebe1a32a6cc6450cb9535e31185690b35535619483daa9a722ac46c86790e8e1602a68c5690b3d533e1068352a99b1e242eb54cb8f120e32a64c75d0d121a1c02f843308e9531e2b3859aa98b22fc98654c385120f6aa60c6650ded52fe31284e90c2d23063348036915b024c04b86070aca23044568582a97b0b9420554bb8cd2199c01b54b98ad2185a9b5c30726d552de09f8352833704b40cd54b5861a1082a59c2890df152c63328688a95f0a241ea48c39146230aa56c323079952ae297855d01dd52a638687a88c0f15943034c2f85ca0f4461754a780d2222c97592a7294b4bb4006822ea947025c29188d4a9430074109549f8c4a1872a4ec42f09861272a04c1d12812029a862c059017141f61a5805b0431411e82381b520f9411e8239041037a4312823c1bb036e06fc823507d837206dc83e549b8fb62212a4cc26b292f10b4259949589164ddc03e549380ce16ac487925d02b152460cc80a6a91f0b2c20b83eea91b1dac3b38218a917010407d826b097201f2a44c66b0ded521e16584170fd621c41f7548581ee13cc02380aaa90718b40d45481808212b424591b7a6ee01ea8d8d481236e12dc8d85481895a12c48d9547f809a02e2327c64f0ade185aa3ec1c1023e061aa3dc7130a3551e63089218a8ef036c33593d2a8270b7ca098316a8eb04941948186a8e707040b0547183760d7c0a8546f8ade18843228616a8db085410b832b069d4fbe21785c727dd4eb616781e327594fe638193f8906f0a540f08836a8d70c5c076855ea8d3134c0455467807e01f2a32c73d28c74fd4398539d8ce64e72a30c69f0d4a1d8aa2fc6310f5151762a58086a8b710ec21c8762a55b4ab4117483b86be20ec3ff822ca8b34dcc23a54578a5a127aa2ac1490c620692a29c4c709454efe15b93bea61f4c3c141545185be0c4aa27c1df268a4ab411652e9a5d208c2a26c3270699512e29c84a4a89300ac0b0544780de071c077544580f6510e99080a8a88307240b0543f8e0a1bf23e8c7d1268950f6952943b803a4922a1cc01b249150de3328686a85750ac20554358992021aa19c73f0f5150c6330867ea85f0b4c976542d878a) (q (ReplayFast.packedGroup 6 0x12dc88196670cae129c03991f31c2e59a63d4956d81ce0354287956d0abd513e125944eaccf01cc8fe84bb2401599601480190b2e59863158474acaf1a644aa5637a20658dc25380e701aa01cc03696570abe5984b3284af096a3c0cab6806d00e6356491e5665acc25994253964d01aa039c2af956d24795996039806d2cc73c442548f0aacc3035425380e70abe195c0368d5d00e63c3425387a91e3a55b42558f06acbb0064a5494e2acaf440cb2b965c890b0b240ef829b104602ac24287dd104e08bab2ec07300da5974b2fd6451e195976039806d2cb63c0c25a8f10acb701b425484af1e15596612395eeacaf440cb1b84a70a1e593491e5655835e0762b29c29705363a92b28ce391d4e593e14c8eceac9b00a400c87690ece11e2b1bc06d00e63c3c78d84af1e3d440eb1f84a700e601b40148019220619647878f1f095658dc784564b804a00643b587690291440e88184ad097201cc32c9200a20758fc32c9102a3a700a400c84790e1e11d2881c4a7005200648e991032c6f1654b1b51d380e601c40378025003203e4b2591f123a646448418595035e05240a2834b03221f448a5564b894e12ccb25859523f1592e8fc8029003258dab24c7670e1e48a2b23cef509563bbab22cf0709563c72b1bc47908ea1c3cb1b5643897247fab1fd63f00da01cc72c9029205612ec32c9026ac7f58fc25984b12066196481a563f80da397c036963f2c8312bc730563f80da196472e563d91124bac92d92ed0016054ab1dc6630d1158e63ae87570ba5584eb098ecaac6f009400c8149028a24263b592289127224c48452d381264b4ab1ac2d526c158ce4b086b58f5e259a358c6b50eae1ac2b18c03b259958beb1784bb09624752b17d1d10966477a9fbd3f7097212b48ea53f7a39212cc8e6509783324fda7aecf5d212e065c7b74f5d8332064c7ae556d80520064385870908ed39ee21684dc9c9706d4ab64e319c62392c71581951c9138c6b178e31032e39eab17c199032638bab16c2010d014fde05493f70261525600a8005292958ae3848686ac53114c3e287ceac4f198433c5625861a1092b11c78307661e6a828c5a920a152062149480ac43446412e9162ac3f091c1258ee4ac3b5374a7d561ba6860c02b0cc32103fe1984a7d877d11f5585e2b385d2ac2b08d43ff8158a333096481a5197ac2a465c8c8869323315856b0a92010d2a480ab0ac6970d324832b09c2471dd158463138181034557e6afc8478ac1f14343d4560d92aa57e44a7560b84a63a9ab04ce9704a63a6ab03c25904d6438ab02c2a70625580e8068e5104b23fdab00c9551276121c4a455ff861a085aafec251049644c2afdc711041a536c1a6492b9262248c1cc892aabf301cc03895f78cc61acaafac60d09dd57ce924801f047957c637986f50d59523e0d8948eabdf0b2410e47bd8f7a08baaf6c75d0ec207daaf5c1c10b76058aaf4c6270351579e21484a9091157960ef95e385ae08baaf0c149028618c42cc55c7809a571a268c05309a1577e0108029005e00d490a859cabbb14ec24f50f1a1e2094487455db8a0e576621884eeabaf0b3407b92ec8c23184420455d5a51208f2ae9c60302e90fd60df82d907e957460da811302b1573e08d801f0656050aae6c613247d572e1678234ab9306ec0ac55c781fe021aae2c1a5290604642044fef954a29647f6c12d16253ec67f68fef0b523ec2ae1c06f02c600ac07755c180e208fc01680ee94ff29fc0528a48ab7f159cadec7890ec54f069e084d4ab77013c04455b9889a162445788b311ba216c33f8749067d56de2b7861729d6175aadac7a72b6706940d18055017556c6274851aab5f198c34355ad914a237aa70c6890d0e017ca7055ab8cca0a1437c55a98f121732ad3c32d02720d4a234c45908d200da9c4c01d2711569602c80bea837027c04e941aab473afc8b784ad22e15376a6e88e0ab3f026404e8711041a0b02956d2ad00f93e668d18f99052e46aaa4bc0e101be027c04e87570efe40e2a1cc1fd0d0150160d69404a2bb1dfc3cd511181be436e016823ca16f17ccac350a7926a037c06e90a3881e107a7ebc09f013a4fe404c802f00361c147eb509f8e121ea281cc6fd0dfe1c043984fc58e4a1d027bacfd91f8a0654798496f8e021bea49ac93512c625bc7ba87af13613f5e28d854b08f13dd63da8e991ecf1ebc51d4f598bee16627a1c67b1da3237442b4e99813202741869496867b0c8419e496f926a258c4b787af13b9264e31485ed298d1c86291872111a21faa4c6cfd3032a3ca24b7d4490132027404d959d1fae3d0c4b7896d1ece567c49b862f132626340b680a51ea925be016829312de23b47b3892092df25bc06f802d047a02748888e99224a094c8974e998136027484f80df005a08f420d8f7492df037c016823d013a3d647ce896f1d7609948ae496f8132027412590db1cd238dc20d8ed11d320d7c0ca896e9f3b034ca1c4f59813a026c854824d216d3d0e7eb87a7289224d44b180df005a0a4c069809f0132006c04e95a308360c5c9fc86fb042e1c947a183c51eb2288651089950d76265a510c6c90daa28827accf9d053245127a1c293005a006c10b80df047a026404d8f431306272436a81fd214d3d0e7a182992072428a7a1cf431ea60d7c7ac55a381be03747e1515384ba) (ReplayFast.packedGroup 6 0x4bd48d5822123b613f42af95070e7a1ac4b004221888a12cc1148a3700e245e40379077021a00f403c8063012e147c21682210ff643e447f81af2cba0894976422180de41dc038917900c61efc111822125aa06bc87c422980e64fdc3e692d10f9e28dc01e8445096204ac253807100de018c48b902721ee41d48ba8da511fe06bc08691d90a3e10b411487bea1cf196c3d450df837a412e2d58152845308a446a4da5805200644a0c4fd24662476a6b847492370a6c05347bb837a0542223c4b91c0911164a08a3700e6247487a844721de11143dd82b71236035400c80b900e636c46ccc62d0f51246e3dd82b700e636c4b4047bb80e6035400c80bb0f76442a222c07300de412c086807121ce00f42538063005200647b7809101e6366448d87dd014e02a414984f11b4a437c9a281df0f9e1efc9548445026243fc2bd84749b4b01cc037904b00e2439c07280d50032009c1098313075e106c498835f21f5246e0398f6f01e601c4873803d123536660398f6f01e601bc825810d00e2439c01e80e501c6035401281911eba061c1e18da521f606ec16a835f28e24d84400824b10e2437c1f7841106260a4c1538d9921d9369601280e3030e0f0c07280d500e6106cab190ed26723666038807321ce078c16780f3122220e448dd2fb00f209648854447946e01cc037891d2096043403890e71282038c01292f505921f3498192d128e243ec223819112363dbc7ae9563030e43b41e19520923728dc4a0891d00e6111c0c8807121ce4bd43ea884f0592094407d80d5003202dc149938a8f7712e428890fe888f01cc037904b021a01c487392f50f9a1f3c95487db01f600f42538063026204bc2bd83391b3243fc22484470152474c7b790ed2656437c3dd80971236140c8834d9980e600a400c847509e214440548f6e928715ec098491d928606bc03780730366420c6cc8a370256129c91e86571b4a59e40d4891cacbb4b6c08688ff04461f029edc2cd294546c612591369287250451b93db103659ec4a192fb01f200f403984a700e201bc8d890651ba604349d5967d231d46c64a180f90256129c07380d525ea4d14b3f967d123a46c4316965ca363039406a80732a0215442888317236159f632d967cacff01cc00c8027291a370ab3dca370256520c6d2891ca7b7250407c81d31b4b038c0c8802500e628dc4a089431eba06243108199094e3694ab68f9f09723e9a6d2c0731ae21ea24a1c193032201cc25380e301aa009400c80b90c5614444a181891b4a3814b3e4da581aa006405c85030c5601cc25b8da50ea6384c32c86169b4b035400c80b90c56129cb3e494380e6129c6d2967c928301cc0368a37094e01bc6ac8e71021a25044a18f0d1d3e06bc0a992db1036196c9ed80f52cfd4f6e32d806d00e601bc73881af1ab2074c0cc967e9e07066478151d3812a078c3df4f0381ea02a2506c7890725250e4a1806d00e601bc2ec80e3004a59ec4a48e890baa19140c44943928615ec039806d0afe3c0c2538029003211d431991d300e601b46ac87a8928701b4039812b141a4f6c71e8d5901aa00644a180b9016e1c4cb40c5130f5159ee03680731d3e064c48e49438bb204ac4a189492cc318c4a6353db80da01cc0378e71021a598474481b527b65832b30c04300da01cc0378e71021a038c0128189032204c43f792d102a606bc74f4a0d8bb201cc03794d7141a19142ea560d8086065c098558f8fe6202284bc029003218a4b304ef18332502a4a0ca370256425c03680731e223bc435a89610f2e17e44a0855112ba1b0c367960c9283250c253807300da00a400c894108ea1124781509780da01cc0378e711e1a169c2ef85db1e1e25844a1865724f21d642cd4e57808603d484b4a37946e395cac7865b2cf559fe71e967dacf21ea2b3dc4a70f521c0407380d50e0a157ab3cc0e701aa1454b2ed65d0abd563e036802500321dac3b481491a9139be037806d1cde12ac73c51039d8a3b0c2558eca946f01cc0388a37220612e48c99103097228dc72b958f0cb601cc70b87a8acef0d7c47b558fa20612e451b80e501aa01cc4918251049646e48a6873f2b1d472614d80aaa20701cc8e48a3700e2461c881966b84b2248ab2bc7092b5d440e8e48a3700e647ca51bd103239212b4259966b0b5606f42928a37122e01cc0388063231a59948da873d0d62595c8fd4a37a39212b425991031cae59ac2d589490be628dc4b0566b80de4202b34ce472ccf12cc7de51f583be08b28e4ce57204f129c32d964d2cd1407e459885b068528de3d787b5146d3bbe7778ef1096e4722777c4b109523bba72bd1f5094e00a401280190c5618b431484751cae05148134e57804a00640a2807300da395c72c84b7203d395e25884a91cad409e039806d1cba409c2569020accb03ec12882c911aa4b643e6800300f1590e25784b51e055906b208e5cac7f12cc2589032a3eb47d488151efac7e47bc25d91f2ac7f12dcb215637895a12cc25891f6a3eb18d432e5103894e58fc88196372cce12b4258966b2cca195c8fa567583c60872b35d1032c6e59acb335673840259c61a1966f9da21a02b35c4a7095a12c4b35966dac9a3822b35c4b1096612b425387a92ada47dab33d1032c6e599c25380730cae59ac70991ff097259a48f752ef859e4bbab35d6370976)))) (q (q (ReplayFast.packedGroup 6 0x5afe08180b8ad7b0e645df4b6b97121ecc5b556bb83fe53eab5cc44f24d520464088606915b04b445656b78dbe1b1c5f856b581d6103265dc1190285121607b8484997332ec3d987af197132ee65d87b71a655aceb5987b10f5e3472b59cd1f0f6a3482658d6b30f6632c2b59ccb30f6e3482628cc512c0f1edcb034c5198e21ecc62856b1806600840a456af804208622a7c54f01dd5ab62b88036a7db18ac9ef48bf917e4fb2b55c8b111bd5aa621f84310d0d5a9e1c696a58382047c0c456a38cc65a7a93ed27d0b0d5a86084831aad3f1dfc356569d825a2982b4dc037066e5a662b98762ad2f1ebc5b656958ae60574a665693825a2932408c81103355a463a787a8ad1f0c2c16154ada95a22fc9844cafad1e32cc3d88caead1f1ecc3dc8d1ead1b11349364d91872e0cf26c6cd8d1b121eac6c84c6f8f5e1ed4637568bacf21ec43da8c70a5bb019c96e568995be121c572568787360e9c5335685a03e1622658c7af196133063d78cc0acf331bc3d78c6cac6f1ebc5564c458ede1dd462256078f5e314aa08c0f92821561631695c4aad701d4ab554998a3e526299fc0f5267d088e07e82229de303d477853918f465612878c25527213e4eb0390f09ef73e4c7bd55d78122575aab4c0692ad1583607c81d2a92706f4a49483b85aa20ea927c099249d28de3838a36abfb043cb0651c9808a4722af5c2552bf9474e03491d2a3df58dc8f755d38372574aad8c6252b6156fe3b495beaadf149cab74ce38d76338aa91c1132a455246021949084f70b4413d52e581fa4b92ad5c52309c554de28f92e0a4c706fc931490f80d6243a486c03b12193d663148f5883df07bcb3c50fb838a43ea781c0431e05530638395aa9faf18ac7eb54b1823e57aaa3cc6b929f551ce1759536a773072c9dc53bf823e51ca913c7092961288e08193be91ff019c47f48f581e623d24dbc32907a926be38194c08c23071430849a9838a51e20cfc055033d269e171922689ef1c044d78703144626dc4d38091012e025438389a904020a8c42188a509ed5a0e34c87bcacff024c04a94acacf714f4502c2e701dd280e29c85b52939229e27c8845114d26be3818707136e280c45388450f6226ba501c9b7134e024404b84f6935f024404a89af1456240e10082a29143240c45049e183ca08f24d3c703134e1c1450149a7934e1c143808a04934f278438389a693c3024404a8201054620fc42a89e10e92198419d89570f6a0e548ae967a93c302540488201054620fc46d88552b4219ec35c86cd12ae59ec3bf879b072a0cec19087b913c2588c4c0567b8e0a281a4d3c705134d56860ff95a093c31c144f049b78e0259ec4db567d8eb249e2b3dc7b11375423e35f908e905f0b74121427184e253ec46c882ea36f00c400e8218910f221c000800f236d59e61b58240acdb0794120565d91aa003c244565b8ebe1acab2cc6650e061a22aa2d5450df1593607d87bcac8f4abc03d564586520f5ab17c4290919588608180bca92b0a5498f47bda92a1ef2b00c1df049208b2ae5c1e32b95560e02d814aa133294c52785e114bd3d867b09583213157e6314859aabc72cd4584844f162d5436367950caaa71e243c384a08db31b3c36186d91a6d54fe3c386630d595486a868cdf0db62f1aa86c6dd0db22fd25e1c44f089a2f0aa52c6b90d9e1b34672547f99be554c66d4611824e1842927c06d01fe493aa04c4d32b8d4fde07f947ea717013c923533983ce085a995c6210ad2186297ac1c50299476e3b19373236319bc01b518b885e4fa25adcac5155a0e6c5a24b5787b6103a5aac2d506b24b5a5a7d62104a246c25a3cb47169e2d540ff8b56969f07ec0fe8b5a968f2d1c5a78201169141d6189870d063539be31694a89b4b045c1b681609a971ac435683870f0a05a251bc2890579252616e823e9237016405b444580421272110c6992bc500a603784450052088448d84b10966421a48dc06f00da39d42c0c4af1cf1088e0cc891a844300a422284a7044212b425982230cb601bc3d4956d2101088e037964d1b2d0886037806d005211146a590e7094e55b473740638c5e167a014ca370b02111425984ad0052088c08684a700e2018c32c865b220a03e44a4918b1b4a088483a4949888a088c2d589490be658ca8ecc7530e9e175a2c0c0290446111403686b512c217cc4a486590b563c242558f1e81cf15942c040298446039c22284a700520064b1987970be617e4afc96009de3010c778510783be596287dc613031143e60d780fd25b143de109868ca1eb244441e9574a1df0d5ca8650ed81ea502283ac1af021a41d496d881b03a606647d14221835e03e407280d50032088483a92db24b6206c3e981d303b24d140c88411017202dc2a8831b1bca4d7c89a5075a1be47e2813c5a311f136960d780f9021a4bd412882c90f9a4bec96892c111f2121c24194a4922f15e43b142238446111425984ad096247dc2228223122e369425384b1095a59b4ab6923c9ec306640c98f609b4b111425984b12411245e31a85ab2a7e2522111c223088a129cb2d8221ac9a0882114c75d0d65088e0368d5d088a129c110964481cf01b407384452c8e01b407384a71aa60886ab690970f51039e07380771245039e03993f7094e08a422284b3146e039c06a807300e200a400c962f22f2) (q (ReplayFast.packedGroup 6 0x70c20454a180625282c13c05f0d0d60962188036b04710c4c10c52b09dd6076c0e8aacb03f1c7c43a8872a74f002c46a5101821a054a864c30d0585408688091891e0e46cc81093a7219160761d38a7ab03711d43338688b03310f42775817871e0e2c0e38162b02b1d9c87e97438ece5fe4ba1577d81ae5df2c09c55129c56046174823eb01f14e424f580da21a3c748dd908711ee4652c05c6650e1226bc37e81e72fe943f619395bca0f746048d68efd21fa23dc83d5809875229ea405c80b071156b61d4839f175d4d4e2b9812886cb56b49a98364b00f05ec30c5803a45a5fb4c0158058f0e5fa43b15803826a0d3ac00c03d00f5339e67386c9179d5f9e21797ecabd72ebc5d983e117812e9ebf38ba717513b7676e8ea92bd64452bffc1fb04dd5ff61c797fb82461d8abfcc7892d315fde344875f06995fd637e872905215fce344875f0cce19a41a997f1826a00dabf7c6650dfa4ca434457ed86560cb401b57e986625fa29dac05927695fae075849e8b7b16f42d98762afb315bcbe4572b98a61ebcb954eddafb23b72905d20b23da1eac90457e9866600da8b3d1af1e0209448c24ee79cf216ac7884ec99dce459c1358ec89dcf094c12c8ee6afcf0f941f58bb0931300a44c457e585d608fabf1c7670e123662bf0d1a523da0f1486a566580d25992befc35506a60c9c1df57dd82ee068abedd5a706a60cac01b57d984ba091c75f57d79dea46ac128917899931e242b983330ec531c6650930918c1314e5758c53199231c2629c3a518a50d961f2839706c92a8e551863715415f561f08ad69dbb457caf58edc910f01ac44357d380ba11d40a4832726e55cae555972b15d132665748ac3073a29e263bc39f0752299a500cc9907d631da4fdc9fb00521ebc5005559aab209b413482571d795f46b8c8a64af9f18b49ef57cd823604743b157cb86660e2abdfd7bf22be096476e547b8c6651eabe4c6270c2d5f1e3839228af8b02b40d257c381de02b4ac257c18aee1862bdfc25304d63afa623cc3d07d6311abded303102d50961fc9424af771c1c6cc57b9815a0c2c15f57b796362bf42ed8b26af6b2b7456c85db15bd5ece93e8604af635ec43dc87b316855ec657387b115d55e9ebd38b18af5f2a142f08a80af5b178458757ab8f0a1ababd4caf90f622bf2bd3cafb0bb62c92bd2d66f06755e8e1cc8a78af43174ca2085cc8edf1dbc3ba8c96af3f060430e579d81b2035c206579b840207fc5cb57998c5a068abcbc62d0cb95e5621784a0aa8f15242ae9546af271af46a057918da61b543668bca93f700a44fd578f92021e52bc6c4970be21352bc5c2df08195e2636a8bbcaef3113cbbc5787876e1e6a5c7c1ff171d5e163ad9278af0733b43d88ce8994f33b43d98ca69f433e848a348458f065b4a152c84505495e061da841eaeff1dfcb69577d81b6194abbdc7b1196d5de62268cceaeef113436b9438aeeb00a44ef45418aa6150407756fdadfa2a9293fc1e724fd5dce93a8424aee30ef420e54dda9ba19eabb7c7850ec646c633691b0aedb5bfc01b576b88b6167abb4c05f08ee5d9e01a8216adab1e148ed4cc9adaa33225ccc6d517315d96178829eaec715c4a8d576190ee1f6287ac2c721e95d7eacc8586adbb0804b6e4ccd889e113466653d780b64f5ab6ed6dd18195d763199754aeb7113467a57598f065d5e1d8879aae1f18c4b875719ae320e5c1d18a66aeab1c2c9ef4845908a2382ba9c1fd14c95d46113869a8a9f007c01881488a7f14fc2a753bb80e64eeaba7c2012db15d36a2d84a481cf113c073974bad561a02ba4c1a3034a5d1e02a8148ae8b0bacaea57438ae248b2ba0c12302c95cfe2b88762ae7b4aa4442573b827608441a956e5864207ecb72573986de0f52a78c3db29e20f5ab9bc1e50d655cd6224926cae67198c345436586420d92b98c7092c755cbe00f803508e954663b386632a315cb617b829eae570e8c53c4c7d98fa2a5454c839f15555ca6014893aae4f026c011971eae4b0cdc1ea5717893a1ac2b5ecafd0f5e2bea63ed7172d7a31f2b91c76f0eea1dc4649572185b6040418b4c5398a60ea45d2571f87ae0f6404e8336ae3b026c04e83d8866f0cd419b8036ae37026c04c81a6ae332ac41cc8a68ad7b0e941cb8ac298fb5af463e571787360e94558571582624aac0e9509f8ece427ab89c70927bd5c460fd833aae1f159c2f78598ae1b1acc357970b8a761272b84c2eb0d655c1e01b833523b553763a294dcae0b015405b570385ba1d02b80c0330042050ab7fc7870cde1d8ab7ec39b074e2eb2b7dc7690e164f1ab7cc75f07a95bde02e8476adeb32b40528c18ade71e143b156f1865e10041ea56ef8f0e476a21fc709087d5bb60fd8bdaadd70cbc1ee4b8d840207fc5c656e98eb61e6ab73c8d111155b961cc833aadc7017c23c54d3889e534ab70c74f0ea21ab2b6fc5ab1e79566eacd8588adbb07fc5cc56db803e4c52460c68f0d1211bc46056d986420ceab6bc787071d5b561d18c02ab5b0c841cb833a89f313e4ad6867eada717f493c56d1872a1e6ab67c057017d5b363c386ac887f00d4010843ead97042418956c98ea61862b63c85b068143de19783f707ad10fe21f843121ed5b1602b80b8ad870d8c9a9833c96d72dacb4bc7b72d2d5b0646f88e110b622c41a0874b0b0d) (ReplayFast.packedGroup 6 0x643cc7e850f0c5219742978195032202443b494330212157c22b846509820fc401d8ccf0fa6207c65d8411103a07640d88a1f0836642a50fc87b0af6107c16f8a1f208a412481f87930bd5287e85e9447217e435404f826d21a23f6c34886932806435a40fc411103a07640d88cbb21864334821841b21790fc61f88cbb1d110fc6314865d0a5e04242af857b07e20b7c20d87a119763a447468e631d0a42f4a2387931112027c49b8a35143e28245148e8b09b2136c35c848a87e3104440f83f125ea342473143f187865c9c1f880e3038a5c7a40fce871cda047c0a143f1821214bc9b381b103b2206c40f881d117221c41f882c505aa2d940378e6687e301ac06883f10a3e644c3d785eab2273a3473a989d1e29643e60d859500ba064491a84110af632ecc8759118b52178ac87c1af029e065407a8c1d03b2206c97d88b9199e178c2d185a91d126436260918ab1fb18a43b487a8a18f595440d92fb1172333c2f185a91d1142f60e484110af6207443d81d90bd6178c0d885a3281e42f40e483fd31fa511a85ed0bd0f26431ac85cd092081623e216851f0915333e01d807a983b03d47469045007606bcc4781d8983718a43b487a9199e57e42fb8c1b0a1e1c1c3d78c1c9f5f035c075855e999f03d491a8993033206540c880a1082218a42c5856d0cba26a4724803b00f61f4c40e965503b23ebc0d581629837264c0cc8195032218a460d85f9250619742cd98ff086626a49f48fcb1f5a3f342d48af098375e0c386870b183602946675909968a641e3d88b40983b30740528cd0b1f30074c7c59058066007438299038e0611da1e4c325079164069b689b72a060ef2c7fc1c902cd63f607089370ca5633602f803708be6332c7dc683319920d67978f29106a3cb2c7ac10d31e963e60198476b1ef297c3da8a5cb1eb06bc0cc804325574aac0ec47f9835e1fe40a858f3858e0c0a869c51f0a4e434ac78d8f122e20d7c8e058f186ba0d6c8be5469820e51a2c77c7072f9d63b60f682e3047963ae12180e902cd60c608f9830b1d3013c0a458e78a6610dc25258e5842a4e0cc71c327075e016c1a755e58d2a579441688e90dc16386a53848b31bf003c00a821cb1bb099472758db85c24d6c92056e7adce1c72c4bc703312d63662948722b1af1c3415e58d5822e0592c69c2eb048563460e38166b19f04b419e54dd8e865372b0dc0fb2c3601f210dc05f270a086ac66c05f04355ba6b74834cb19719b424c86b2b19314d427758c78ec21d6c2e8584d8ed66132465c63d02e2201c46558c58cd61abac61c52b0e4e1bdac60c5730ba562fe35484d4b17b0ebc94258bb875e5132c5cc05f30490d963bc8364b16f180c85558b58d321a548ea564d85925932c59c3d70eaa48a63829228802f10ac0258016b163027404c82bb12f9619601e810f032603e40b8986500f562be0f784a52e9a00d41bb8240b15b06f42d39100abcf1494af358ab820e01b40e58b5eb15310dca98866b0949629e04e82e301dd629628f842d0911628e26093eeb143043c0d68170a88b12dc2799444b13f06ccb06589d823e43ea3f8c03d0fe1626e0da8152a7b306f49ec5899820614ac28180b9004213ba7a7cf4f1c5a09647a358978cca1be2447c8ab111d591e07d807c91ff03e447f803d2c8d62563e9807ab12719aca5948cf90e2233ac48c0f903a2623e97e807ab11b1d7c3ab838eb1170c941f08362b1131c341868740b10f1da43b1858d06a55be6a5982892df152ce38394b2b10b1aa4bf242238086088a8cec701233951ee05a947aaf3f189cbcf572780365c9a927c1cb249d472607b91c8ab631c14ad8549181ea5242c25c621309505fe313817e840f1c4410354ef8c4653ba242c06b09094ac616c92b08e43025c39052d580ce4b52a43c1b1290d1f4607c87d0ac7b019cb1e53058d324c141105883835e4402c40c8290fa601e4002822e9c97024c725587f86160c14077587d80ba49a40a2587b809e021ac3cc8d90d0161de2fb865cb0eb04b4986587380ba11d2b47c0ad2d1d61c604c809f0a35597e8f7965eb0df05742e9980f0ba148260ae838ea3fb48248fe84b31e3561b6bf497f8b0d71d643ad812881ff03fc05d58698cce117c343581bb0361a3ac33c75f0eae0e32c32c8070f9d618e2f08af0b0c31a9c3b1585f87c62abac2ec1cb0815616e3c386b2aa4716aca915859a97a070c0d258578352069408c9538b0ab01740a45853806e05f4b8f573f8f125cfac28d14f1e3a092c8ca58038422600ac27ca6907422ac2c26c3272a35612e32294f2b0931ebc3db8aeaadab159cb6a52aba55604c2c23c3c12261242e42d890b0f295a6622f856b0b3d467639286f8a24f1e14b4c4f8d813602741ed4f7f9efe44e414b912a9ef73dec8ce8f8d0536449ac22c4090349609604f9824a33f072c1eb4f8f9f1e467c7ca829922753e3ec22829505363e3ac22cf81052e44b2c21d7e92b79610606980df062560fe06a80e5062560f635897ab24a55f0636f86c717f905fe0bf97c0ab7b15bcade5717af565c5ac1dc2db05c21be2c1cc6650e1258ec392955d0df160dea7089aeb06b0b6c148583380a60222c18c1c102c55fbe3328689304e5fba7e2c7091f894aee07492bab05f0d4c1968408a8a34f9ca28582d8e121a22c0ec7af303960ae194834eb053))) (q (ReplayFast.packedGroup 6 0x3f3a179c0f5246a0454050948304ee0fb4314803b09b619742fb85f916ea264c5b7918b0b161044241806501221da40eb881b1032205c97d87db00fa02a405387b516e615242c09831265655845b88641205a1e3c26c900b05e62352320c63716ed16067dd8fb70a4a1e3c46a82f31f65136e20884830cb2342460d8fad035a6242241c1af31210fb64c983ed0cb234245c18e590982293a1f6c9930c52197472f85f70b16462c5b78e590b56391cc188e492656558472d8b7084ef03d491a80a12906264c08a841104ee60c460d85f90cb20fb477181d70906205c7238e5f119214942d586410f5e2dfa241c3ed14aa12ccc1884a723160fc67728fbc87db60c4253918b1cb23edc01d81af2822295452f86df1dc909de4c984a7231603d491a80a12906045404884110c520fc40d681d71036206440b88070fb623241f68e59007602a405382770cba4cac81485f924664094290858084ef0a4c2788065035a18a432c852f1a12166ca6b8fb7303254d4089902514ae0f0c26d84d90f8223540ee8277058a0a4480243ed87da045431480a12906120c32e85f91d0b297c693c7af14c1120e4c986590a5e072ca6b865287db104407a8115246a264c1f881ad03ae206440383ed09052e0e72e8e470b522952241d669022605c430092331a4e1964b1f964087db01ac20880f5022a48d44c983f1035a075c40c8807102e129c8c580a129060244684932b246640646938b7d02e6120c46a83ed1705349e69384b31cbe396e3018e5a9a4f40d4301902e9a13264c31486590392166c2b681628b03180c5c087af0c7d0fc6253918b1fa104560c8819503320fc425385811326462c693811518363f342588fca822b349c1f884a70b02264c8c592351a1206540cc86290ed217642fc86591d0a0664c1881151dc706cc0d78fba822b60c4253918b033204547718fbb0a4a3eda771c4a70a3a1e3c01d918b033203d420881d910364bec03c8ee3164a1b7c81a852520553b8e2418ee504d6401a08ad8310076129c8c580f50822045477181d910364bec03c8ee5096609ac80e841b200d3b9681a85ab20550456c1884a723160f7c20881151dc7599c7db41158076019407a809103b22c9440d881725f64b6c46a807902a6055c36f8225022a1dd41d087952b1a0d8a693c3f1094e16044c9918b01ea48d46848191032a06642088e591c9260c40e18e47035e306c32c8e5f0a4a16ac0ec881b102e4b6c46481530c7a042c3008188983718a481e45819a1248d40c8819507e2129c20886290ed215ec2ca858f0cba14bc0e5878f18360f0c3d483f907ee1094287956d265a1bac04d81192ac606241e794ab21f61804a37918b143e3b9469385811ce1349e07a84112caa206c40c88b925e2225c6938ee32a6e3b82693cd270b523b4c14b82c72a3a244475781dd0d0a41f2693c5e50f5e1ed46934ee581ea39d47868f151dca3b5c03381af0a3e0a5c87a81dd03c608f47634a1fa65a03d450f903f03b206bc822907104d6421a822c4bb0962421281fc03b01ea40fc258965500f20764837906b0faa032c14b884f05fd40fe01d80f500f207643ea80cb035e213c838906d052e0bfa50fc03b01ea206c97d807900ba129c50f8e938e061bfc21a8476943f129ca0191db0e061c1c3538477006a085c5a784b109666142375d32d094e143c02e80f5207e019c0d781d91036206440b92fb25e21bac50f842f32051bae74190451d021bb43758e8b27b63a4a822c297058e09fa821c1f324e141069a182fe983718a42ca865d03224bd43b483f1094e03d491a81951a1214bc3c7805d012210443d48425265a40fc0d781d91036205c97d92db2082462c50f8c1b1d11287e60d803b00f242e450f8251259642ba820c0670a1e072c29784a70b461914919815706ae103c06c82c505da157c46a870921a611dc21790cf219a12ec744503fa08a398c25d9048a07b19744d4859aa03b3964809902b04da01e2684d23503220fc425386290ed2342432e85ed0b1616548c5903d08421ea43c780eb0a56185cc828188a033395480c84b3203940f60ca81991fa33924742cfcb09663f42684c7690c520fc4253852f0f1e108265dc4770066050a60dcc1b096212bc7484c1b9d1a12cc86a4a1f9d12429485c803b1363097403c481f9cc6411425890428f1f1ea42878a0a87e306540c89235082218a43b4857b1836165432e852f31fa143c1f881390f1e107c21083af2866042450584c11362510407a8c1d103e398c8208ccf03624d1a4d8c3b5038a0534c8089b701ca0aac18b478f98360fc4c7e850f0c52165432e852f0ed21e3c4d68a0b13621092505d433141304242af49b1876a2bea4d6c7af15f91e3e3148c1b0b2a19740e583f1027263f4287852f032248d42bd84650ab213043c7809b029a5094b1988bd876a49123c7c5570cba065407a84110f1e26b460e881f1cc6333c45e85ea935b072c03792a502c21e8421298bb28460ad450480a513591e3e32e81cb032a1ebc3c7806f254a058421298bb28460ad450580a513611e3e2088c1d103e41243c9903f08361e3a40fc0f5218d1e3e7319049207a09ac53b86cd14e50fc660d8595032a03d491a857b321e0fc42108425265a207c7319045199e1f4c43d85eb0f1e412240fcc1b00ba064465d43f181ea48d460d805d0b2a) (q (ReplayFast.packedGroup 6 0x158c2d64f5b8cd646725bbcf5b16ee065c8484fbd8e1e1a3a7ddc50300aa538a7dbc119023a18627d9c6310b3d3eb639294889ed31e940d14f5b83322dda7abc19903263d4a78ac7af15d53b963d88b4499371a5c16a932298f3330c64d83eb18f13b8e174823c9dbb149cb414edb8b52620a76bc041085613ccb148e9381e601f2746c77d044e622a134c52d0945093e1348e8d049e46ac12391789d1b3a3412f824d22bd3a368988253222909a6746826904c6095c8894e8d849e092412d91689ceb556476e424fa27a448412791409cb718bc2d04e49889619e2723c5f924f135066a0819703263db26a0cf5b03324252602cc051e6d2e8e5d18f2a98834fa460ec021010d306e79d8fcd032a3f82607cfc9032a3f72602cfdf032a3f2a5d1cfc1032a3f525c1cf351e563cdc29381df085212a49824b779ed2064c7ab4979936225e25b9c199032e426a4bcc97917ea2ffc35c8bfa96e32fd45d18201172d282e0fd81fd18cd26c64d88a0b17e61b045f84a1f943e31040fd8c0e943f07fc0fe8c0494171aec3668bf893631b2436a86db1a6925e64bc8d3b0d8a34da4bcc6bf0da235024bac6d71a75213686d80ee903f09447c547c186961092375c03f1361179613580808b1700fc03d4581a6be4ed2232c34b1209075e0eb881d10990fb6128988084ef3b5c76984af1db50456121823f06ee4a22088d8fd12ea17943e084650b16104408a80f503b620643ed880710364bec97582770c5204442ca865d0a5e163c02e92350ed2143cab6878f084a10840e583ed07860fdc1fc89790abe034c505881f271e2dc4a9a86eb02320f3c1e88a1f0b012dc68388e6b096241ba40fc3c3100e165407a881f185e1baca9a90591cca12c482b4a0b80ba0d2c34293ea903f0f0c40f87db25e2029c002803b05023a924bcd56d0a1e1c24a5584db805e11da1f6c6290b2a19743b4852f0f1e10840e584252ada143c2c7805d25ea18744bc855d0e121ce4386953308ee00d4017803329560ba432985a307da282c26d881f16df00ec0534a0b8696633240fc0a11f1e207c4bd43ed83f20fb24bcc50f0a5e25e42af43eda71e0fb42c0497b9d6e12c48a6497981b2072cbbe840f06e6174a4bac4650b1618a408885950cba14bc2c7805d01421da409b959d034a07143d4878f0a1e55b421084250e0e1c0c38084770abe00d406c950b1d264f4c4ba840f06d25bba4bac7692f3e0f3cb6a977c92b71ebc59c494f8f6a2d0a40fc4af0976594c77045e588ca18a408885950cba14bc2c780a10ed201cc217925f2472462c32686450bca567440f81a48bcb1da42f28465085e18a408885950cba14bc92f858f2472017407a81150822076c40c87db007602a427884770cc61d8cbe6807302862484bf645e582221654232918b0b46104408a80f503b6206c45c92db04ee48d42bd895b013656744bd894f0f5e17924adc6290222165432e84652316191432685a3247210bc297925f00e61f04208811501ea076c40d88b925b609dc2c7923501421da42bd881f034a253c2f2895b0216046c4ba81af02a525d63b186631cf21b4c52c495b81420694217807300ba00dc91c852f24be573c8ed494f9cea3a340d7894d8226054a40fc05d0232207a3e0c4650822045407a81db103622e496d92fb04ee18a408885950cba14bc2c7805d246a1da42bd8ccf0f8201cc217925f2472462c2d1864d0c8a178c73a81af02a6042c0898c1d0136207eb8384088f831f0423286290ed21ea43da870115f11f0607a8411022a076c40d92fb199e11942c588b925d6205c13b81110b2a48d4048857b0bd639d47868f1500ce10b428f897909160b143488afb25062acc11582431d8d11962c58411022a03d40ed881b25f609dc0888595246a028404884a708ca1304667857b0822076c40d88b9094e1f04314855725d6205c32e881f2b3a06940e2894d12ba256c59a921b058a25e42f586d514ed2536ace857b094e1f044ba894f129a486c16289790bd61b6c53949799cea3c3478a81af0a3e23524bac6cd0d7217ac786988f1e29207e52c8a5d0da2290a3e0ce791e3a6444788458b8c52044427e843100ba1da42c584770c831c0c3d4458b8c5204442ca865d246604540508613034a29842ab87b114b90fb60228ccf00f24d145a784b122c90a2e397828b0df109de31481110b2a19742c7811501421da41f681c9022e0174a208163075e0de4322814304ee06921f6c41f0c52165432e81c900de0fb226dc58109b63ac22c0c045271e593c05344db9d463ae4ab88eae87db18a42ca865d0a5e1da43d484250a1e0b7c5b28a0b286656744ba87a10f6a25e20f9c1f3052109de037809b031e0624a8183f7065e07cc9b9985282671a143d4411181ea48d408a80a1290609dc021857b082263d426d8581132629540ed8a5f103620643f987db026257f409980a70222162c2fb8a4f07da290a2c5c6290cba306c6848e628b03264c20886290af617e4941865d183663fc73181ad021e4aaa26dc57b082203d413b98f5008648d40509483132604543148a5503b6206c40c92fb0fe61f6c6678079026257f409980a7094e04441f68a5f0bf24a0c32e8c1b231663fc40f43ed8bbe1dcc36f83a70f2a4a1cb8842f38a6a576213bd2350142520c4c9811504ee0fb401d84db05e606b40d98ee33062) (ReplayFast.packedGroup 6 0x23c04e809b1d1226f4a248e8726ea411c3218e631c5a39a473b8e730c06149421684e305a2180c1e2889d1136227c41e92c90fda574c0b980a3002209ea487c0e101ba550c32946438efe26f48ae94491d0e1a4404c802b013a026c3218e431d1e3b641e282d1121e221497888072a3a54d475a8191032e494472f490f813e3c5c216851f005e006c24584a70956289478446438efe1a4404f802f0036027404d85250b56190c7458ed5078a0b444878491091e10a42538f05144b391c23c490f8136027c745809d1daa026471f888525e2201ca8e95351d62064423293a08c871a4404c809b121e221440386431d0638bc1e281132ba5190e48788891176496c2d585250376027404d8e810226180cae88a2507d6190a741c691121e4bac29281bb00d6038406f808f01360b449b292ed01ee3a0c88894650d613a1e348809f01363bec74393751cda4d9477f53758efe196493c53658b56180c9b749bd8efe1e6c04d809d2dd6588c1d89365137a39f44ea89850dae5dfc4e84e7d803600b410c809d01360f8c4f389b51cfa261a4dec01b005a086404e809b145a27744d189bd1cfb07fc73e5365803600b410c93651da73b4c4d15365813a026475580df01a6097c76f8995932a0c4a769c7b3130d3b3eb8e90a69c7b38f451a4e7d9cfa0f14752499b933628a2744ca291336267c36b8e3d8aae27fa71bc09d01365352512c09d01363a047348ed91393243c9ba95d29337565451a461b8c42186a4c5ce371d4a0a6c767497d81be037404e809b06de2d5a4acc95912c61dfc3cd809901be034c00d809d005a262cb1183b104323abc4be82bb132b41d4160497d813238f404e8ed3053261044be825f1dc1262e3bf80df013a00b404d823d0d661d7c4c583db1269262e06f802d047a3b1404d8e89013a3b4c06e802b07b605842028e711df20f149b2495992b258cc4cd89950d7e1af42ab898a932b525c06f801b005a265411f8ec5049a089c75789c9076208624cdca250d7e1ae44cd4a25944a1b144ca563394521afc4cf5497a92e1e6a460c70f118158a63ad834cac271c3c34355cf8e1a4f7aac6c3050a8155b604e809f27f155861448a370582527e08080b8a8bf4964c15805b218d1f2615487c8a7d74dfc21253e38a6e4f4a9edd32111e94c8e3d98b44a6272a5455b812d14914c1627286f6a5570e9c53952878f5e2d0a81ac05f04313b9608681bd02a5349e0f298848463077c125823091cf1d2419d47cb8f96239a4c7c883116d230e1e08dfc8afb26442ec812b0f4a1d943b4876b0afa2c645558961164a04b452f88c3072a5cac4c78f691682197420f8425038a0b7ca5548c38eca1da458c857f132217643b5876515561d9c59b8a7903fe25843d2898f16822844461498f8eca3b92461c7a50eca1e8c3b58549118640d41de92750cba10841fe94aa91871d9c3b4876b1be636f402f8219006a11ec2a684788afb1dacb1b857d0ed21ebc58d457d8afa618c3da8557164515f62f089ad025a349c2ec898f0afe4a1c32286350afa04ac3d78b310f4a152c0d48f69161a02840b584fb11861812943c74f0ea6285c2e651aba6ee62928cfc503020614ac2af519d95521ec4556516b8512540a8b4c74f0ea619440af85d091f723ec33c50f583be0b2411750db8fb63c0a86bc7cd00f141c69bb807e9a33141c23d4bc589aa2e1608185112189285e2608e0c94271d9c3b2876b18ce04b45c24a118c9a1972507c7670ed24eca360c6c11669264609587a50ed21dac4c8498f931e29c43b38765164a1b5458f498f8bb21d9c4c78a11142617845358a730d9a1aec53b8a0f14e9284e508876514f128462ec876514221afc36a86d70da2284c50b8b41141f1d3c3a884970d5a1d4c2e6853d0ba60724395855b141d285e3b28b3c94271d9457d4a118bb2263c3b387651422178459b4a118ece1d9459b876714222bd43648767092e2cca508c76715ea1d4c3a785d90b9a174c0e487510ab214bc50790710ece1d942ab8978941f01bc09587a50ed21dac0778991ae36251a4c7c7670ea21d3c3b287690ea6263c4c88a111a2a283c36486df0db6344466990d721b6344a4c8c7510e9e1d943b487530d7e1b5436b86d11a32284c50b8cd721ea34724c7c7670ea21d3c3b287690ea6263c5ed899117c21b3436986bb17be2f145ee90f5892e436e2e986ad0b9a072429e872b0ab603ba86bc7670ed2334c24b8d10a1a72a8452a812d161d43463c38392a19b1c1c33586f8a18f0a241478216a1871df4ba850bfb1a620bc3a05077a2f241dc1af91c4a17b4c4cbff50b9823243ea852c0ad0585426e3b4945ea12b16d49295091a93e4bd430b5071ae121ab2837c01f27c541b61bd823ca0d7015405f50598e220834b1d446b8c5e11ac2cc5057b0da00da826c1c5233d41262b79818a08b089c1928362a0834104b098eb6a0834104128824b22794106890825d22d140febef83c0a07b11ec2fb8476a06b1ea49ef876b078140be0da81ad03724132814c065205140b616982cf058e45aa814c06700d639c2812c06501f60b1c068501d806a00b4013801f2e4940660f2907ca0171bac12e9040a00f1da431187a8a00b04340d797149fab188431681889fa31e9c15f40ff809a03fa7e7c05729c53f3615583149f97264c31485ed1f8301742cc45ada4d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2c25387670ea21da43868e0d08e61cf427e86f69d171d943b5830d07823a2c25c830d0eca1dacb958dfc9d1f14a49674e8b861a39f4744c7650ed60f04b958d529d0f1d943b583b918fa37f2741c03500424e4247ac03b01e606ac07587670ed211cc2178a0f09e2127402f805d11ea168c3ee910125f6360413280789d031d9c3b48e7f1b2d319e14984a70ff61f6c63387670ed238342398e7309e223d46bc4c67a4b61f4c253829318ce3a041598e731b8200fc132807901f236ba633c4bb24b61f4c3fd87db0ece1d943b4876b01e600ec0538079032209b436b86df04ca319c68a8a132d093a063b387691ade39fe2a884729cfb129c187808a9cef267c6af4e7380b2283a731c2d30e3d390e3bf8e3f8e4a631271ed2d92c7a38e600984889c5f38bc8a0917904963bd2717ce2f04b209347544e2fa22a099475f4e2d9c5a44841368ea29c5b09841318eca99a70f6c0e183d4903f207c6698e3904a638d2669c25904d63e1240fcf97103e391260dd5592f7e5f5a602d85f156129067c996091d4128d6b4e8aac946351a44de4a2f97ee1af45e74a2d849a096475c4a299452436412c8e94945309941268e9693d71d7c3788b56913b580c44e8e6104a2400a4eac125030d227644e82531c9d26f682089d513d626f2512c23f0725288652985db14a9286633b8cd293ff29344fcc7b314c127c6bdb87b32f6927966428ca107c232ca4eecb9d171a2ee24ead04104be09941268ebc93a71c04c1d87290e8127463b294f8938b2bf43d98ad8937f0e6453549a3822603e401d81951346029c14993512635268e08987dd0fb21f7c96d8805103a4b149a7816e811b0414046499f820a022a304d4e108e50bce282860905e5265600f803508f1263653487b314f5261e87392449307159cb79497d89821a1a4b8c13f0c625c6a4b6c7b51ecd256604f809d27e5251e7b08c1a804755b44a38023013a3d6c510494780461ed47b38022926f026404e94269243006c0168218921f17dcafc48e99c6e429a44ec25904d63fda3e3c0df01a641d49ef402380460384017899f2a861274bbf84a48dcb25644ee461b847a1aba2fdc75b0ebe1ab2202c03b0dca3a4c47487d68147029427d40238146037c06980990056006c04e802d0136267c4d18023080a096430d9759131641d4160821928aa050c3e385fb128e2e8c49045fb880a096401187831346034c06f861b2eb2262ca2a801b0056050c83a9279005a027404c82c104321f1c44e89bf2bee274404d89370bf625c44e7816d096627e244ed59112411f1e06980df063600b411f873d2a7d186e20280230f06268cbab80d301be0c4c136826504d6019404f8099011e006c04e802d0136084c30d91312272428489b8f77224a08fc1ba836f0a3e10b425980f30d224154899848b036a0b443e3489b931a3efa426cf632116065c7e9440593463b4a011c9a3292e008c202884d1309101601189a3292e226c4b68983130e037c06e83c307c2101444e938d1f8d227606f89a301ba0f0c2028023130e260c1f080d30132027444e489b9306261c06f80dd01a6026404e889b076e38dc1a58405130a0f8444ec99513aa62c244dc62d2e35213671b83b68c37037c069801b005a186a011c0dd01be268c206971d0045186e189821313d5008e4d18023013e00b404d861b121e21344be9217274a195430e484d921e027c04d8691132e1d7444d461b813e026c30d89a30046037407080d301be213412c89f1081a027c04e809b113a42a48ac91570c06274c4f283e1138922764d1802301ba038406980df109a09644f89449013610348238065013e0264047889d216242bc7a9903b215a148425980f30b560b443e398a4913b51244d180df01ba103412c802301c2034c426809f113a45fc831917d0c0616ac25989f90f3228624f8c0df01ba103404e809b22b6460c44e90b29347588c853802301ba038406980df2c46213404e809b2e3a2d5c3af89a3113527ae12c826b04ca444a4c5c0990036027401682bb131608624cfc99f013a55b451486bf0da228bc7ad8a3492b33a644ac49d78d2e3c4a4e8c9d7130a1b2cb6989d093cf065c7b249dd946a1ec452049cf9eba30124c5c099013a273a4b9c98b12e638cc14a8e3892e70a5c14c8ea6814755b4051497192da25cc365897093ab026404e8f7a939f1c4415f495992b227c24d1c75b2cb5266e79486771e69265e310861c92fb266c51840a39f3a028a4acc7b31481028e4be80a301be03744e78959145e28c44eb9623081627ac1f1878301be006c0169757047e265c10c8ec1049a3aaa4acc9cf12fa028c4ac869713aa1afc35e86b91c7a037c06e802d2c461e0c2059757047e268c4c28e7d1d81275606f80dd005a28a451689d52c46102c4f383e3047e3b024e7c97d137f027404d9428937b582c751497d814625644be86971462037c06e809d0136226c3af8b571d9e266e3d989ea92fb037c016824501ba027404d8ebb1cfe226c3af8b571d823b3c1ee889d878a273c4df83e513b9226e07080df013e027481c40a381be037404e809b0146226c3ad878716ad226e44e93f50146037c016906d12fa226a44ec66b0146037c01686b320da1acc051897d0aae1e6c514899f0dae27fa44dc79b1335190e2b385ed0ba505ce2ca847881472564035809f0132) (q (ReplayFast.packedGroup 6 0x265c329515787a218440e582e5081e3584ac0878706f61a8c3b151398856137a898c6951e7d4496008822ea22701b408280eea223520cc4e50b3896242c632c8f3aa15f0f0c856c191030d42a60d882cb11a94286259826d09164ddc040508b812a0b44976507585920b3c79793711e5941b6a2d9230a0c710dc918504784da3cfa820d3732a3d40ee0388d610dd601e4794803903ca010401b93731e6940e60e48162a06b10640ec4fd38d2e3cfa7e3c10701052e467968f291e5e0aec14a825f17213efea1096de9ea714947a98f3c9f3b020c11f4f93adb6021a7c2c9e11e513ddeba68f369eeb01a43f6821d113e00542714f69812a59d27b2c11f2ac523be08388ef094e4e02477cf3f0e6a0b5c29386991ece3d94477871c9ecf094c79f4f658d32149c9758827091600541104f63a5ca3c9a479c247052a23ca7b0d4211ebb008c79f4f538a3e3ce404f98aa9e2f03f47934f138e6a1a5412982c91e260034117882d10ea1c72789c2c900d21fac468871c9b431a547828da09e1306cc7934f05800200349564eff83763c8c2e398309df74d847914ed9b1da3cb276ac1c702ce16dc79d84af1e7d3b4e91a8f3493d70bb44f54ecfa77e3b2e7928ebd835a3c9a75dcf3f1d6b09349bf8f289d63008c39a8f2f05be23f2753c6990852149c2484e8ba98a4c2a0ebd31f082e06c40eb4e8985664ed2741d5d1266a54d2056c0ad03513a0638595b49cfb0d349428e1980b605125bbcb771ee9324e135825d229d31e663c8ca307c2324a63acc7907ca0f8c63a45b98b7216c43b145c58b7e17149444e01980a5f545754c05980a2b126fdca930f5e2a4241dc83b0d520bacc7386ef29d610dc06e8071310a090c00f84c70a9a48fc8b498429bef03e40e84df5803e377606b92488a0b14143d44db79b6e0a6414a8f4a9b6f3d1414b9054946b28d458d45cb8b961d8a6d6d7e9299536a60af87890ba1365e5428a45025a29f26b2c627300d20ee380883a9a330f14141483bb10a07c437e461b88525452187c7670ed6079410c406180c20c34744830f0aae022a183c1af0b52055a030c7650ed60c341e0861b00c220ec3d287650ed21dac183830d2e565d1c6fa8e191a32155c32e9729270d346670080608c370c3468c861b061a0a4c48681910eca1da43b583c12e56051c6b28df49b2b38a470b86991bad35b62d4857c9acb06646d64d6380be11ea68cc7650ed60f04b958d6c97bb1d943b583c12e5636f25eac0550295283e02c87670ed2283a030c307061a018407c80f31b524c5c6b24a2f80ba052a507c4311a3123d601e88f480c31d44386873d00c22f746d44061941e186c39e883b0ea21d3c183830d0e1a2f5435786ad00e214b46ca8d6309261d44517875117ba037403880750ed21dac14982c11ace07b448680370322051c0304d638ea2358c6c9d2530ded358e0d582930b46364c98b81e5252a52341ab815f0072016c03d87cd0f9e4b443ed8db702ae358c6cb4db79af252446c74d63a67a1f343e792d10fb6055c6bd94911ac5364e2d181ab1b9637046db98ed06ae057c6c98157255e4cf26dbc7510df12f5639e87510e1a2f54ac086f897ab1cf438687510c36283c5ea8bdd854e1be25eac7670ed2372c6e68db71b821a5412c8bf117922f742a6844f17a9283e30d873d0ece1d443a787690ed60c1c507847309821ab46ec823f206a372c6e68dc31b6e0b5c12c8edc9bb31d9c3b4801f2709368616b82590fc536563b3876b061e1c349b5936d013224841604a0f8c361c3414984f10a9a144450782a72b12359a47ad8551b0120ee3b2876b061a0f043b58765061a5cac6ca8dd9022e04646d088f50ed61d9c8db8dbd00621e943b48307061a20ec0a381a5055250aa6cac0eb1bb2045c6ca81191b4206d43b58767236e36f447a8065021600cc00e80310f4a1da43a983071076072c6fd8619028e368404987a50ece1da40c881a5055202d46ee847b09de07846f98df7002e180c9648170907736543a78755071a37c411e8dcf0496077c41d4e199b421d9c3b4876b1b5a3da40c98fef148e07fc5214e01861a1dac3b2972b0782186c6fe82650ece29cc5358677099a37ca6fac7650ed60f04b958d869bb323d43b58767236e009401587a50eca1da41878307061a152407797dd07825cac6fe8dbd1b0e09946e9ca6514de04b452148f5803a0c3c18688f49adf2f6c5fa8c7d8bba2f92633cc670d2a1a5c70c4c679bb21a4c6e948f5a4923a2230dce8b0c3623d47068e05095e12cc70494691aad23d630d830d0eca1dac91a83c111e9283e3b3876905823a0cb7148f58eca1dacb958df51bfa12cc6a9461b9d16129c3a8874f0eca1dac183830d0e7a23d41dc8c7d1be6283c91c801f0c3523d63a8870d0e7a23d4517c2a90df123d673e830d1d120c1c753802311fa14b41ab8e8b094e319c8c59253093a35bc70388f5145e3a0a633c1ab06ae3a2c25385a302be3a04633815691eb3a9c183802311fa14b474584a7061e0a4ca2381c31d02319c47a92c51b4528be1538ea709760c1c39e8e8b094e1d9c3b4830d052628bc73f8e0e945f00ec079809100ca008c47e81ab06ae1d9c3b485231c02208c06887ed09e221bc43a84731c1237046ff865904ca382c95887ab145d38063aa87650ed60b646ff8e01231616ec1e094ca9d4f) (ReplayFast.packedGroup 6 0x54b47154f9d9f3a035c11c814f1e7e3e4c797825f26923ca27cec0d701d23e722e2cf3f1c5603a4132826d1e523cc44f0837506de1712747c0e9047e3cfcc428f370d22035c74795351c5612cc535955f1e7a149479380f92902133479a555f8392072c2e2cf230b8a3c9aa9acf3f249213440289733133629ca747d8851e6e03a411f8f3f1e7612bc11e83570d22035ca9a8e8f1e7a07247918f270b8a16a418392491006014c446962f1e693a3ec428f3701d208f429285a51d1e29c40af8f22aa6b3cec0e381cb1e46175479e85a714e120ee71581ab03ca3ca401f952d10763ccc0e381c303963c9c79195291e7a03e42d38079255e054a41dcf2703da3cb416883df1c560794a9680951e5200fc03281ab01f201e496687d30faa207442794951e5e20ec79e8f3f03921714791483b8356149479b81d90d5220ec20898daaa5b3ca41328f3e9d1f169c0d580e9047e08f4c42869106ae3cdc79f8157095e200c4468e8eaa3f18a42cf53a78a4e14a42918f371e7a3ce426390949d1f16ac247408386ae035c074823d31da07947968f29012a0b4c9d38e8f010638aa9d3c35701d208f400f80d724921f9a9c9c1ab05b2149c96e85ab1e7a0714792952901264b5296ed63d25ba025441ac00f1e5a124434895808fcf3cfc2e2ce2b01f23ccc0d580e901c603746b085c51e8220d49c9826504da3ca479881e513c255e4693837706d60d5c34886a11e6e1d8c25987e71e7a07147929529258a55f4401925b1e6a22343e9904100f615dc003848b0a3e54b29c9c8350b8a3d0471580f91e6606ac074806527260d5c94a8f29007e634c11e98ed00f21aa40ee8f2d0f9a4bec79b82d121164c0c2928f3d038a346479253938b8a3d0471580f903564e4c794803f26ae01e479287cd038a4b4479e81570b4616ac2d38f371e761aa4263955ea72717147a08e2b01f23ccc6938f3709661f9c0408f3d0f9a071498fd2d1258a3c9241ac5c51e8238ac07c8f33035603ac0748f2f0596105c13592b106ae4b8c438884f291e4c7c18183c305261ccc4d387311e5a1aa41e28f37106a3c943f381c51e794ac6715826b1e66105c16580f913c23ca401f900b052a3cb490e92131e6e1a443798fdb1e71171671580f91e6606ac074951f0b8a3c940e28f3d0f564ac4797873504d64e4c97283571096278497d86eb1e514ac671580f90b8a3c940e28f3d0a52547c79981ab01d2038c06e80651ac24ac4132826d1e523cc40f289e10fce55e41ab837706d63cdc3518763024e410479a933d2afa4e9c3e652b19e7a14a49588357252a3ca4967d2cf29ab63b404a8f2ca5633ccc79e87ab0a5203e40d592e310e2234495886912af226849678f28a72703e420b826b27260fca3f3c0f90356035c07484b30b56149444382d905960b447a08f2f1e5a1cf4307c2a7062d1716a8f81ab1c56024c2e28f370d26149c25987c30fce09940f28f288b8b053c0b581cd0126547c07587151c563584a6a803503e207940f685c51e52129413286ab259e4a24291860f1e715356089951f01d238ac3f385231e7254d4a6a55458e6a0c0aa9ac437035603ac07480e3004638ac6b089e106ae55f479a805f24721304c1297e90d465fe424e47e78226024c0d580e90fcd547e0748e2b01860b4c16c82cd1e5a3ccc79781ed038e070c7918f2528ca5356794803f04ca4d5ca4bc3570479519694a84032ab9515603282d70d2a4ffe10e90d791aa001486b538d80e6008c0779533058a0ba416f8f2d1e563cbc0f1938d045e20b443a93fea0e31a4c2599071091d3a3e0e58f271d1e3cf2307c60f2a894c2e9248e2a9f7f07b479681e51e5200b401394550d524c2c7df8f36a8ab168c01a94291e6e16aca24c5a9285742c479e54298a761292a13c2c724bb042479750a18046497479993f51e5a033c06182c502124d9c47e85310a563cdc7a08f390d2610b41318e2b31da0dbc8508f3084c707b4c7682631f25497616582d924b94fd616382d324bb3cbc7a081090a624d9a7c9c10505ba08fc9248f2300a63cd43488f27020a3cfc1ab94691e7612d404584c91e6e16a4183925d2c5d098e91a810905ba3cfc1ba8f31010608fc93280511e52266cb99826314e53b4e1318f3e84b70d6c79381af09a6096c79581df04920b54116882924b6055c2d586591e79096e769810706b63c9c20a83df029e0e5412d9867088607e479f868b04c612acabf425b872a3e4c797842304b62ea260ec4c9183a48da9dec35f254620b444685a92c5d4ede794899b2bc94e8625384b9093e10bc79a538d80461a5c34a8f37277a3d029bbc2e31e5a025416e8f2f00ce0b1446a881726ed4e1639a8f3ea6ef3c9c9bac41703b14dc60dd806706be4d9497692f9104e004411a536580160034b0a5361858a0b7416f8f2b1e66078c1af9351846a1ffcae8534f9e8203b429385291e6e3cf424c866b0c8a551299ac1af03624c5e79183811e654c2e98581071c554c2e3548f371e7e03c401f84b304ca01f43e693030212545c79752ad88364ee2488c2c7052a402c9db8910a3070ba46b08031024a460c3b197f90f0a09128c1c03105d21a8411f517f91064b448bf83570702055c791517fa43a484c79b8691091e45f62598f3e8f3b3cec798879d0f2629e28b4c4a701e2041c715915b8bca3cfa8acc1cb0de6))) (q (ReplayFast.packedGroup 6 0x4a42b9849ca7eb62147a05393901e0b149abc03104794d46ae98f38a68b1a84c30480f9e560b3c79682d51e664d441e880330056009400e8337268a0b5c7a0803101063584378880f1e7a45642b9969b0b9204a28acd1590aee194a407cf2b059e3cb416b8f410de63ce416a8f3326a20f4479283c305923cbc041802b058a4d148898e2b1e4e033c065810b0066180cae98809101e4bec44f88d309c618f4003842d0b463cdcb8584a719354d4679582c91e5e020c01582c5268a0b54799802501de0b3c796803124e20c2ca5e53459e560b3c79682c91e5e0b5479982d71e82030c162810b010635849a2840f08160d5c1998f270822106c37897fd070a1fe4791534585ae3d0429b8f390a763cdc216853d1e7a0b3c79682d51e66033c08583c307a23c9430195d3101e227c271507585ae3d04041853120e94c9e9fa82cf1e554ba69e595d2a5bb020c0b150ad835e3c9a825c2d70b561a649a84fbf8a4e148c79b8f39013e23f27cec1af0216000ca9490ad264d3e4e12896469da714ec04182e11eba444a75ac0831beb106c2064d1985c24c1a64dc0f900f51716169827c899758f42444445820e022a20ad2a72b950c1e04a809709963cb2119c2591e7d020e0418f2b088a38ac79f82331e5e3ad42228e2b1e4e3e4c79d8d19100637d479183071e6e132464d430781063cac18384150b8937d61198f2f088a38ac7698f3f01063cac06b81c726fe3ccc794924905aa077c0108df5045d3e4e1198f2f088a38ac269899e9da720b468cc88d19363cfc2228e2b01063cac25384d30992133c79d8f371e6a1a5cb1785a50b52346479e42339e7e11147158f2701063cac0d58253059203f464d84a709a613242678f3b1e6e3cd434b842931c208cc292882d1e7a22340e4848d0b523c8a6fac6910d2e48dc79b4c9b888a326c7154d1983923c8a64dc0d70115111679f84450fcf03e4793463f86be096434b84b30b56326c00a92e8888b11140418f2b04b206ac31f8f370d2e12ccc7082d51e66105495780808c7f1f9c79c809701063cac12c8df51e7a11140d580eb01c603746b094551e82346479d863f267a4d1403c8f351e5200e4002949d085e48e43c285b10d221a7c3b1821d2bde0cdc1678f2f2aba3cb231fc09701063cac0d587cd0fa64bec464881d2ad23ccc0e18f271e4a180c0ec87b30c7d34660418f2b04b237d479e84bb01021f3497d92d12ad23ccc0e381c31e463c942d3952931351f9e0418f2b04b211140d58d19094e130479a80411da63d043f382cf0de63cb23f3c0831e5601a40d592cd01263c940e081c30fcd3b4e12c82d71b41346621b80831e56096407594eb24be1a4468c8f35008212e403e87cd25824bbc7968e8f8cd61bcc3574d19a4a653ac07580d709fa157c4c987010cd61822222c0831e56096407580d7018a34647a08df51e7a14942908f371e72111425384b929d63cd427e87250abd111668c8f41018a37d479e85251e6e11143e680809beb020c79581ab0392072c79196351e65346606280cf01063cac0d585291e7a07240e587e79df63cca119c0cf01063cac34b852504663cf40e481cb1e4617161af8f32888b4b0496880cf01063cac222869125de08bc1198f2d00221714791835f1e66072c7938f3d11f214842d185a71e72494c2638f3a8b8b072479e852109971bcc79c4445a5a24c0c06280831e5606ac2658f33088a3cf40e496351e45132e0e381c303963c9c79195291e7a23e429085a331ce3ce2222c0c5019e020c79581ab0a423ce477d81c11e4a1bcc79681e31a3110560d581c70386072c791952920963cf21f9c2cd2a89096e07d86ea8107171406b8083038e07247998f3d04b638ac924801f1d1e3d043d58a7a84b7096c0418f2701f201940e48f3d03823c940e38f330b8a06ac06b80e900f21f343e987d525f64c0c40e884f07e608f4c7681dd03ca3cb47949495211609ec797852905260c5c39e8f4087e7020c79381c71e6606ac1ba8f31082a076212dc08301d2038c06e8d61007e01047948f3503ca08fc11e878706fe056c82040838b8a3c8c3f38f4104b611140418f2684b7096c2658f3684b73cfc76983571e4e1f9c7a08f230b8a06ac0748fc7047e3e4c3c386a31e5e03f4166873507e63cc412d841902ae0c0c427880087e73d041668f2706ae17140d58d6106de0dac7998763082e4b94423886b07e61eac79e85bf20d9132e76983571e4e1f9c7a08f230356149c6fa8f931e5e03f4166939325ba3ccc1b7825a888b3c8c2e281ab1c563c9c07c84cb1e7611140ab925b0fa6020441dc4bb1e7d1f9e2e28e8f01ae007c9248f271e46132c41d8f3a899738ac2e280f909963d0474781e51e5200fc03c87cd25a21f9c0d581c31f7e54a40a944cb9c5603e42e281ab274e020c2658001000600fc96a8f29059a0b4c3f38f2f28ca3cb2265c5c5010603e40d584cb00f2002cabd44cb80ca17140d580f901064d5c9668f2505b2070c79944459e76169c79e955f1e7d096e06b825b1e7616a404584c91e6d096e769814f1e62168c2e280e9088a3cdc2d58f3d03963cccc33825b1e520794ab98e8f2d99111607580d7099611140434ed381ae03a4af945c581ae03a42e295f30b8a3e7479180d706ea3cc492480511da63ca27ced5351f3a1712a9ac0d701d208f400f81e52492) (q (ReplayFast.packedGroup 6 0xd7c13d822d05ea4ea2091c80f021600cc6b0811f0242048c792809303be0e141ee8f4105c20bb417382eb1e5e3ccc7968f2b1e2e0f1403493570dde3cdc29f8f3d0b963ce4ae98521257d1bbe0ef83dd1e820bac79586ef05ce3cb40f1880f003a03641708f2f0e463f4c117472384a24c2a377c1df07ba3d041758f2b023e3c941768f3305ce3cb41e281e3101e4c1a1eec1df0dde3cbc16d82dd1e5a3cac391882507ba1a449778ebb046638aa1eec1df0dde3cbc16e8f2b023e3c9416f8f3305b63cb41e2812107ba2ec479b869915a12ec60ef86ef1e5e0b74795811f1e4a0b7c79982db1e5a0f1409083dd01da00cc25292671e7a3cfc3d5869519451c8e08f8f2503be1bbc79782df1e660b6c79683c505ba3cac0f1880f22251bbe0ef80ed0246048401980311ac21bbc79587231e6e1aac252815d04811c8e08f8f2503be1bbc79582e91e660b8c79683c51e2e1c8c7158121132e0f741788bed1e62104c2118bb097db047c79281210246203c01883751d9e09024cbc26b1e7d1c8e0ef80d928751bbe7b3838503be047c7928093101e1bbc79e852922623c9c0348f170fd6213c7b48f2d05ca1c8c799489f9e2e1a6488388ef1e511fa625d8f3a8ddf3c5c4078033003a00c437785270a46515479b8f390d22171c9f498a320c6129c79a8e2b1e7e1cd4a4593b70faa213c46683010dc20a4c9ac46ef870a1bba391d38525c91bbe78b84e19e263cfa1c2c11f1d950876041938d1e7d077e793821d1e6e0e147a0802b004a020c01981df0a523cf42e3921b27d1077e08f8f25035a3f3479583851e8244c47e68f2b00d2047c7928093101e00ac012808309c203bc07887eb11a2087479b83851e82077c799871d1d623cfa10ec3851e82227c01580250106138407780f103be3ccc7e68f2b00d2047c7928093101e042c34c85271e4e06b406887eb17da4b5ca53821d2592234479e8357002a12443918637279605d21c2c02b004a020c27080ef0fd23584041811f0242048c0ef8f33070a3ce43489461132e3cda1c2c6ef0de60e143b14997913e00ac012808309c203bc07881df1e663f34795811f1e4a203c085851f132e3cf475e8bed81264b5cc7083571da9265e034809303724b5c068835725924ba244fc02b09c23f34795861f96aa3cfa1c2c38516ad138627080db03be3ccc7e68f2b023e048c11a852f0a56187c44f8f250a563ce42978f3d0c0614b47a086b11e5614b479b869917d9227e1198e2b287a3cc412b8f3e89c3047c7928ebd0a56047c7928093101e14747e68f2b00d21fb444f88f11e721474049880f00d21fb444f92ed25f626bc27086030a5e3cf2270c51d0066007427184e1085a10ac2788f371e6a11dc25384c51c563cfc12c808091e3147429d853d0a6e3cdc79e89971e71077e7e68f2b00d2047c7928093101e06dc0ef823511e2147429d853d0a6e1fb479b8f3d1e72227c4cbc60325c123c60ef8235023e3c940db8fcd1e56024c0918121101e00ac0418d6111e21a44a308f371e7e2d54a148f2d132e1bcc79e8f390a4a180c7ba5429901e078c1e292ef260f2094889d2f105052d56041825304b23cbc8898e2a932f1bc43798763132e172432948f183be00ac01280830fd203ba2e5d4290dde172a3f4c55d0e6114fe2e39428846b0094015808301e24c1a0efc11f1e4a06dc7e68f2b101e009401580831e82077c07880ef0a5a14bc79b8f3d0d321eac11a88f131b108d62978f3d0a563ce430180c50fd1077e7a0811f1e4a06dc7e68f2b00d2024c407935728aa034497688bb25d6077c2d182351e6e3a9cab78f35094e60cc8be8e2a846b168c08f8f250066009401580830b8e3cf493186010c063ce4a2b853f247d077e08f8f250126203c0db8fcd1e5601a4a2a87eb11a2077c79e91310f56203cc6c41df9f9a3cac034811f1e4a024c40781b728aa4bb497587eb254e00cca258f370d32077c798835916aa08d4b008f6704aa00547948f2f1c56122c253924283bf63fc7e68f2b0d3201a408f8f250126203c0db87eb254e048c090801d1ac20d5c1bc95cb046a4b5c3b18f2d03be3d9c7948f2f0cca431caae54558242047c29485270a463cf479b8f3924ce639a9abc08326ae1e143c38166a6af048c0908d61264f19ac3b14fcd824604846b09357070e1d8c33593928d571a8c35587629d9f35849a28f410a4e1a440498f3f09663b3c3e1480f858a00c44078fcd0479460e08481071e5e38ac25985e49f9b3f347a091831e6e203c085802b010635841ab833328aa1a44350872d268a5fe409185771e46194c79e94931e721bcc9938f2ca8ab203c1629393806208fa7e6c80f058a00c438a82d905a60b347998f2d1e5e4e4c11e823f29121c043838fcd07ee0a429c9c80f058a00c411e82d31e5a1bd416c8f330e2a460c40782c500620e0c356823ea307203c6b091831e7251549c98f40a8ab00cc01894730d521bbc1999464a72700ac1628083059a23f47975183901e0b1401884d727260ccca9a8f33070251548c18f4105a63cb49388707291208fa8c1c0330d5250a42b99183025154d6199880f0066358416c82d11e823cb435486f128cb5fe4a14534d804a00ac083934ca8ab4e4c40783811e460ccc1ab80cb058a042c01980250056020c0a8925b0fa64c9c47e852d1e5a3cbc07783d122d2) (ReplayFast.packedGroup 6 0x3bc797835f06ba14bc2958f331e623cf479c841b279a2722110c1551e6e149c13d8f2b02463c8c0da809300ce203c3f592a70fc63cbc7b3889f0442435c71547e382463c8c13d8f2b0dde0d74798835f1e6614fc75a46ef82aa3cdc29386a08a7f055479b852704f63cac34c81231e4606d4049880f02160d5c96a84e182aa3cdc0918f2302160094015808301e203bc297852b1e7a524c79c427b806209ec2708f1712923cba270c16b04f6138401886ef05c60ba416e8f2d1e663cbc29f83dc8ddf09ec9c944e182aa3cdc0918025005600c4041851d0a4e14947a08f3d05d609140778333025215dc2b9977c84f705ac0aa8f37024600940158031010609ec17484e1047a0d5c19981290aee15cc350851d0a4a03bcbbe8f3c8d43048c79181b50126203c08592d489c31a440aa8f3702463c8c0858025005600c404180f11e2e03bc797852f0a564c5479e8f3906ae524a13dc27b1e7d0f760918f230126019c1e294871e4d09ee0b581551e6e048c79180250056020c13d82eb046a0f7428e80ef230604240838f270f9a3cbc96892c506ae4ac21eec12302aa05ac13d82eb046a1a8479181b501263cdc033880f021600cc00e8025005600c40418d6101a2496c1ee93d92ba23cf42d1853d0ca615dcc02823c84f761ac2fd86ad0eba04a20aac1231e4642b413d8f2b02463c8c0aa835f1e66203c37786910fd21ffc715882906ae020c1ae8f3109c237d479744e182463c8c3ff8e2b0fd21bbc348880f021600cc78b825109c214ecc40925b02a6168c24e84a71e0a1f8a270cf170fd213847a0482985be0b947978f2d1e2e09447b4427b8ffe38ac3f486ef02aa0d5c0918f2300ce00c4354931531da08f47a08f3f1e5e3cb417487351e2e09ac79981bb04f655d41f0884f31e51ffe264801d01111fa63f488291e651fa63f48e2b0dde05541ab81231e4600cc018835f1e561aa4c7687ff047920a63f48e2b0a3a1bbc01980250056020c08380ef2a660bb43ffd34f24611fa63f4851d02aa0d5c015803101061ffc06c8f3f04d6096479793671e551ffe11e87fe8fd320a406280cd0a3a1bbc34881231e46203c08580330102129c24e85a302a6496cc408f2b0d523d0479f93a70fd120a6019851d021603340918f230f9a4b440a985a3093a05542638f3b1e7e169c79e88251e5e09ac2ac87d5109e1f3496080c50a3a1bbc0aa80250056020c07788291e561aa417498a71e823ccc79683f307c209ea414c6ef0d2205540918f23004a020c1af92ef1e6654cc796482582463c8c012802b010620a2377c1231e46042c019852d094a127c2d184c91c561bbc06680c502a64abc40646ef806614b424f84c91c56130479a804102463cfc25384a50b463c8c08580250056020c4128f3d037a054c377925b01e203ec3e980ef1e5e01fc16e82591e552096296815502463c8c012802b010620947978829a8460424799936706be3caa412c0330a5a127c2648e2b02463c8c78b90ad0ddd1ffe1198f2a8ddf00cc296849f094e12942d181231e46203c085815325b2496c000989482ab14b400e87ff02aa022471541558dde3cbc01987ff093a15cc2d1849f02463c8c08581550b6a3cf40de815924b63c5c34881231e46203c6b083ed1e561aac35481251e823c942948e4a82ab1bbc7978f1700661ffc24e8f3b02aa496c3e98f3f097617923ffc4a70ffe496c3e984c91c561bbc7978f1722b520362608f3f267a3cd23ffc1231e4642b43ff415582463c8c08585a302a91ffe0918f2302160542377c1231e46042c37782e105ba0b7c16d8f411e563ccc7968f3f0d2a572c953880128e11c8e3ff95ca8ddf00ac141c08311f909ee04a81231e46203c0858031010606ec13d8f2f05063cac16e85cb25aa3efc7a086a9047d172e16e83dd8062525a141c1231e4606ec04a8067101e0d7c141851d0a7214ec0688f3d1e8221bc1fa43859e7e2d54415427b82463c8c0dd8067021600cc13d8f2b06be0f741c2886d0ddd0f7628e85390a7655d479e85cb1e8109ee13d8f25024e04940918f230376019c0188d610d560f74076851d0a7214ec12295751e7a3d041ab85cb90e20fd21eecd6104f63c9409281270d560f7479c8095006600c425285cb0b46148c3918f4106ae51ca1eec27b1e4a049c09280330062358429983dd1e561aac25285a30a7e1c8e0918f230216572440088710ddd0f76299828382463c8c0dd880f021600cc0f1835f070a20e41414385a5b6209c0ac93c92b9509ee08581231e4606ec1c28175101e18041ee827b1e560d7c0f180330e4612942d1930f2ba11c8e34895cb105221bc377d48f1e4d0f7629c85331e7a180c79c427b812a203c0918f230376019c13a816b07ba034492d957511a200cc018827b1e82172c34893fd1e7d172e0918f230376203c0858033006212942d192f90a7f0d5c120427b85d61aa413d43dd824600cc018851d07ba51cc354833326a612921eec51d1e8214a42918f3d1e7262a4a98875f24cd0e160918f23037609d404a8067101e00cc40492c925f64b6c06881df1e560e141ee9239246e3cd4715948b1e7d0f76175851d00664d3c79f9231093a38ac25385e4870b14740918f23021600cc012802b010603bc8b4934d1e4e12748138e2a84f7091425283570b4657420efc80d10e220f4404882703c6)))) (q (q (ReplayFast.packedGroup 6 0x9ac20a87d310c6176406c839504860d5c1d684131e660e0c3ce441581b21054ab98f28882b00fc64d8f2687d3094478b92fb01010f7679181bb1df50cde315855e860f1f9c715423585ba08f41b78f31046a3cdc11f8691010610a42568041060e3d047df848b111a1f5c823807e860f01c40418f3f0046055211ac2dd01063cfc01188fc83bf12cca8a4175810601c4c538f2d0faa213c3e6889500ca008c077936705d60ba47978f411e663c5c13587350a46528c1f983e91cc5056625c8a6a82ab042468c41239e4e38ac06280cd019e048c03881551e563cbc878873d1e6205647998233255a0d5c4154159818a033c0388f2b01ca03546b0835f289e3ca418b82b52479048e7ae808302460b845b24155818a033406780711e5643c447b967704a200a41ab8f3301024ee43e98411103a0762091cf271c563cbc09180c5019a147404181551e560564799841702ea0d5c32c94ab0ff20764398800310361aa497d8f372c7e326a0bace2b02464ac479f41599e4e38ac0aa8f2b024638ac0a7851d010619642a0921b29563ceca0186a90d4e3cdcb1f851f0b522bc479c90490ba5055609180c5019a033c04188f72cee0d5c79993b9082252ac0ec9403103a1a441f6412385d60bb479596771e650456041802b004a00cc0918f2302aa3cdc0ba8f25022a147429385250a3e3d0479e8f390c2613bc79385410a960bac17082ed1e563cbc79984452cee38aa08acf2702b2077c7a08307022a3cf411a83dd02463c8c407810b035e4b620efc1151e7a05640ba8f25004a138c0aa8f37066e3cac34c81151e7a056411a83dd02463c8c4078f67215a077a0acc3dd066e3cac0aa8f3702463c8c40784e102b214fc7a0869926e23ccc16f82e51e5e3cb47b392ef105a2234ab88ea71e7248cc79a415981da0f7419b8f2b022a3cf40aa8f3702463c8c08580c11e2e3cbc41282e105b605647a08f2d10021a6420a453f87ba0cdc79581231e46203c08582ed05ce3ccc79681bb06be4de2270c3dd066e3cac08a8f3d02ea3c940918f23101e042c3098f39012e138429f8f4105da3ccc0dd935c8a7f05d479281151e7a184c79c860107ba0cdc79581551e6e1a649b744e181da0f7408a8f3d02463c8c08580c11e2e3cbc41281590ff6225c27043dd822a3cf40aa8f3702460f7479144e3a70e3cba19bc33705ba3cbc78b81231e460ba479981bb26ed13860ba8f2502aa3cdc30086132a6e3ce219bc1151e7a08d40aa8f3702463c8c012802b010614bc79380ef035e041c715833707bb16a48584337822a3cf40ba8f2502aa3cdc0918f23101e042c96c8887012e12b479c8f350c2648ca11ac0250056020c0788b5e822b00c411a8f2b022a0ba4a4b82351e56045417481231e4606f40aa8f370b5605d47928127024a203c08580311ac24f64401888d066e4be404a8097001e3cb479c84910d22091437a83830ec50cde01883dc822b08d479580311e660cdc08a8f171e5e0b741eec4e10d2208fa08acf33022a055479b810b02463c8c19b93d91006223496d82351e5606f42d581751e4a0494033880f00624be4845800f1e5a12441718691060e09147a094cb0f56286a08ac1551e6e042c0918f23066e4f64401888d25b608d479581bd0b56019c407811525f2422c41a411582ea3c940938d611e2e3cbc16e81150d22138219bc2351e56172c7978f1706ae048c79181bd00624ddc11e423582463c8c11a835f09c63cca11ac3371e5e055479b82351e821a641ee81231e4606f42d5880f021613849b292f889c70cdc79781551e6e08d47a0869907ba048c791808306ae0d746fa8f3087bb055479b81231e46042c16d82df1e5a3ccc1af872327b108d618383371e5e0b8411a81231e4606f40aa8f370b56203c08592d8866f048c79181bd02aa3cdc2d5880f02163c5c19b8f41060e4b6219bcf1702463c8c0de81551e6e16ac407827b8d323d9c0ef42219fa6077ea5398df092105d60ba82211e820094015808305c2077c08480ee83bf08842988f4082eb08847a085311e5e048c791827b1e56077c1af8f3306ae05d40b58033003a0094015808307ba048c7918d61010605acc3582211e823cbc0ba81df06ae09ec795835f1e660cdc79e8f17036a203c049806709c61f94403810b0106103c37983c326a10cde01580250066007401889eb081e0cdcb4d915907b5138e0918f2304f63cac0ef835f1e660d5c797817504423d040b581551e6e00cc00e80250056020c28f8f390de60f76207833716ad077e797817504f63cac0aa8f3702463c8c0ef8f3307ba3d4c71588f71e4d0f767978f170d41077e0ba8f1704423d0413d8f2b02463c8c0da809302aa3cdc033880f004a00ac04181df0fca24541ee88970b4616ac7968f3d11e203bc3798f39085a138c300977c83bf048c79180250056020c28e80ef020e38acb3b8f2682eb3c5c1108f4104f63cac091816b30d63c8c0da81551e6e203c085808301da0bb41738f331e5a0d7c1e281df07ba05d429286011e7a194c2b992fe844309ec79581231e4606d404981551e6e203c34c8527044214fc7978f17113e1bbc715835f10523cca29fc22102aa3cdc13d8f2b0d32048c79182db05be3cb479981e326c20d7c82594488443055479b827b1e561a640918f230216009401580830a7e08840788f1709c2) (q (ReplayFast.packedGroup 6 0xb8c7a085231e724b7c28e828302ea3cac1648f1704c638ac128827b07ba3ccca998f2d0d224d3c977925325821f3440642e385c63cf414181751e560b2478b82631c56094413d83dd1e66001c79b80731ec10b8e14181751e560b2478b82631c56094413d83dd1e66001c79b8073010614a42908f411e720bb496f427b800e3cdc03982631c560a0c0ba8f2b04a204540418d6102c2058c1ab85c30b76171c79d8f3d0a5214847a08f391e7e3d7421b92df09760b9c79692a325821f347c9948b00723cd4bf496ef2471001e08a808304f60334003427b84c638ac1418f1702ea3cac16482511fa61bbc79f400784f6505413d806f05c6147c2928f39000e3cf2171c28302ea3cac16482631c56094478b8220800f098c715808325be42cc14181751e560b241318e2b04a23c5c76e8f411e7e0b9c34b8f2d25de20b4960888d0f9a12340038f9284f70a0c0ba8f2b0592098c71582511e2e3c8c171869104f63d0479f86ef0a4a048a13dc2631c560a0c0ba8f2b1e460b241288f171dba149c13d84b10b5650aa171c28302ea3cac16482631c56094478b806505c63d0434c852712ae4ffa171cf23050605d479582631c56094479f86970966255cb2692e70247048c79e41758c1e0b8c79682eb1e820a0c78b82631c563cfc135873502ea20dc79441758506183c1758f411e7e1cd41318e2b04d60ba47998071022a07940ba98b91e6a522c3ea884f1ec505d60f2828304c638ac30782e305d60b1407680df00e2045479c817529163cd402f8037086a1bfa307c07101064b7c79c86a10c1e3cda350c071010614b47ae80ee8c1f098c715917d00e23cfc21682831e2e098c7158083004603bc2988f4103be22343eb85e486030b1c18042839e5e0a0c79f45cb89fa157a20ac2db0c1d0c1e16d96048507020c0118283060e3cac03884150a5a3cdc34981551e810c1e141802301061a5434b8f411e6e0b849dd428384c638ac14180712cd63caa141c02304c638ac08a80831ac20a0c12c826504da3cac7948f3126ce4a540f283770a3a0dac3f390411e6a14b4a408f368507172c7a0802304c638ac04186a105063cac35887bd26da03bc796830705be02549778f33104e4b043e6808104c638ac25c84bb1e6a3cec50193a72ad23cf2141c02304c638ac04193670a3a0a0c79b852b0a5e428479c8f3d0e464a5479487e70fd11c8e1318e2b012e12cc20c87e70f850a0e16e802305051a8601180830fc63cac20a82dd2af23ca435087e90e451fae944823e8fd3098c715803f1fb614ac79c47e38b963d041318e2b01060b5c3de936d1e5a0c1c97792c10f9a1f8c79b85270ddd1f8e1318e2b2742098c0408e2a8f7b0b5c01182631c56020c076851d0d421bbc391c8fd1e6d1bbe25987bc8d43098c18345cb80461bba131c2630e463cba131c1070d421a442e58f3704c63d0479f802300da04540418531246a03bc79a82eb05ce0bb425584291e563cb4799946904a64bbc79d882d277a2234791941509191a8608385cb1e6e3cfc3508f2b0d2e098c7a0802300da045404187231e5e094c298923501de3cd417382ed09563cb4799946925de3cec41693bd111a3c8ca0a962e8e47098c7a08f3f004601b4377c08302a91a9e02992488d43098c7a08fc72fc919b608392488b97041c1318f411da63cbc29d8f3f00463c9c036808301de0b1417582e705da3cac7968f3304a6078c2e58691045e209c42594951e5213249c042639e7e098c34886930b963cda180c2950601172e0838c1c84c73cfc2e5923528d23cec1318f2b0cda3ca41268b828cdb172c79b85271e7e48d479a84ab0852122c44592a7088a098c795810700da020c4778f2f0cda3cb475d92ee8cdb4db416d82a70a8e0c5a131c26312ae11142e58f370a4e3cfc91a8f35095610a4245888d020e01ac0118f270106560479682d30cda4cd43f68f171e5e4d9c16e95790a8e08fc3508207062d19b6ac08f2d1e7e20bcb368f2f05763ca412f82951725098e2e58f370a4e3cfc91a8f35095610a424592eb00d61c540118f2700da045404186b104c601440f280370cda1ab46a587871e464a54c769297035e3cbc7968f331e2e422a131c7150b961ac42228f370a4e3cfc91a8f35095610a424592eb020e01ac793806d01063ca4b9986a104c663b4c538f2f0a8e3c5c39a825f13324cd416692ec8d433cfc91a899b1e5211142e58f370a4e3cd425584290916221497881070046020c7968b9103c24d9c16e8547062e0a4c2e245cb820e132404544138826061a271cf172069138608a92dc884701440444419837a06fc98b4415810604249b344138786523a1c3d33506ae3cbc78b811501061054799841708320e1c209837506ee0dac791903b1f3a55ea209cf2f082a104c79944199e663cb404d8f252dd60f144c24415a66a3c5c08a836f07060dec7988419268e249c81d4387a66a0d5c78b811507860cbca47886d10e24bec971903b070e3c8a209cf2f1e62106413383df084629a21d6c4151e5e0eb41358f3101b255cc79487d5109e1f3498184131e66138c791837509c114fe0d88f2689c71f3498184131e660364ab98f290faa213c96880db1ac206ec270835706ee0dac0ab85a30b523dda270d2131e5a5254793441381b255cc79480f101060dbc122921303ba244479643ad9e5e) (ReplayFast.packedGroup 6 0x3c408a808304423cbc16382cb00063cb47998f371e7e07b425985e5001a4c7c3e6400d87a2558ca8584090c4e02b2005c001000e035483a400380020b2c79982c71e5a0b347a082c91e56033c065800701e2036c06982631c5604546b086a9243a0dec1c1974d0b4640ec8bf87cc800300140008263000e002c79c8f27018e3cdc00a8f231c56003479580030f9a4b44960855924a653ac2d18691224a23e2005c0151e46098c29185210015000e793800d1e56005479182631c5608840038f2f0002031c79b80f100f208b440680031e6a48e48c586910b460fb492d88f8801b048c00380d91f0a098c71582211e5e048c00380f101b2020c37587cd0faa4c0c42781511e5a52540068f3282a31f5442782211e5e048c00080c71e6e001c078921d1e823cfc39a83f325ca1044bce8f328247000406680151e46001c07880db01b2034c1318e2b06ae048c1c28f2a82470d5c0638f37019a0054791800701e2098c71581231e5204247938f2f04ba054497183872a52213c0f68f3f27ea001c0848f2f1e4e031c79b87350a524b9479e91571e65048e00380d9018e3cdc79f800503ca098c715823f04423cbc3548f410e6a4e9c79d84bb14ee156c53540c7802a3c8c13185270a4a002e0918f40800b098c7158221132e3cba000c00701aa034c1318e2b022a358400580011e560014063836f06f60e0c798826704c23cbc79481e504f608d479a40c784c638ac94b952c81030ca41a94005802a3c8c8568004801b07844884005801600047958005002a3c8c00380f104c638ac03292cd000600fc96a8f2906ae0a0a002c007022a020c04a809701263cb479c8f2503da0f44ab1950b081218340564001802a3c8c00380f1018e104400087d3103a59547934001801a001c07882631c5601e404080010009031e006800b002a3c8c06390ad0009020600a821c800b0884797800d002a3c8c00380f101b6098c715806511aa4bb496696650f9a209c00285a3010208bc25384870d22128c79b40c7802a3c8c00380f104c638ac04a8093018e3cb479290ef1055003600380db01b2034c30f400b802a3c8c00380f104c638ac79981bb001608cc795400b802a3c8c1318e2b001a3cbc793800b252a3ca496782631c564a54a96400d8016098c715800d04ba09441778f2903ca3caa006c00701e2098c71580151e463ccc0dd800d2c6a3caa006c00b04c638ac006803f1e520a0e0f2800701b208f2006c0151e463ccc0dd82631c56019400380f1001a4b32116c2631c560104171400d80163ccc00a8f23000e036404a8001001a3cb41418f2903ce0bbc17187cd258208b44f08f2a845b0d7c11642ef800e03641318e2b04a208f479542e3800e03c413180791c550a0e00580151e463ccc1318e2b04ba0a0c795835f13010a0ea6a800b80163cca0a8c151255e1baa005c00724ba0a0c0498f2500160d5c00a8f230376098c715811501063c9c20b8151263620040c8887108250a0e1ab80151e4606ec00380f104c638ac03288d525da205c96d80151e4606ec00380f104c638ac0328115010604247938f2f258a105ca438f25215e37da13dc1e5208108ce1199634844304240034015800e042427080151e6e16ec79d82631c5620ec1318e2b1e5e0a0c79583e91036138400a8f370b8e3cf4797800701e23c9c0d984e303b23cc420884171e660dc4bce40159e5e0a0c79582c904c638ac12884e10b4608843e68883258209ec7e9822f002a123213dc2210f9a3cbc1418f2b059213842d182631c5612c479d8fd30b6e09ec79e422184c638ac79782831e56094427085a3000e03c41108f3d0b6e3cec258808084430b241318e2b04a21494784800701e20882141cf2f09c2001c07880d304c638ac08a808302c21e241ba837f1e62099c14187cd20750a0e1418f3704c638ac7978083022a05841ba8f3104ce0e0479982cb09c2168c00380f100ca220c79f84b305c60eb479d93311e7a149420c965c85c7020c08a816106ea13843c485a30d2209ec3ce93311e790a0e1318e2b010604540b0837f09c21e2400380db1ac216ec2e1945b1e761aac24f84a7075a3cfa13dc5251106001c07882631c560194248800f1e12235210ed0ad1e4505d6217849c800f09ec0038f3700e60a0c0ba8f2b0592098c71582511e2e0194041852d043a3cfc01180ef05ce3cb404a82e325da3da497d8691291648e479a42e3843a001c79b80730a5a020c79f802301de0bb479981bf036e3cf477f8f24843b3cfc10e8f39012e3d040038f370a5a09ec14181751e560b241318e2b04a23c5c03280830e6a1a549c68f3305c61c84a5192d707ca211c1f942e38a7e3cca10ecf4104f6001c79b828302ea3cac16482631c56094478b821d1e660b8cc7394eb094e3cfc1ee8da10b8e06fc79e42e382ea020c0038f3700e64b7c14182f11e8208741778f331e560b241318e2b04a23c5c08a869105c6125c1ee81690f0e3a3a171c175000e3cdc1418f41043a3ccc13d8f2b0592098c71582511e2e494c2d193711e4616ec2e38f3b1e7a06fc79f84bb1b4108760038f370a5a09ec1318e2b050605d47958251043909ee0038f3700e60a0c0ba8f2b0592098c71582511e2e020c28e827b07ba3ccca998f2d05c6183c7a092391e6a010403c87cd1e7e4b0434a92ee8c1f020c0038f3700e6))) (q (ReplayFast.packedGroup 6 0x45cbd047e180ba165493481488fa30e341c782e90fd50f168aa83c522d91eb61d8944c8c870ed4b7446118bf24912302c7030ec215ac2b6922d0d1e163c1a945cd8ace531c2cc805d08ee00cc21a842f0b9a174c0e481611b4a56fa2dbc327302914fe080941286d3080446c885311ce19ea1afc21504321c349974281a73a4fca124c53f049109de1ce8a98846316dcc18417d85da072c31681a501360a04a55828105da18b40d2817d0136072c2a0417d84621da43d1876b05022254176862d034a05f40d481190a7a09dcbbe8613283a0524a9c801f2d1e542a13bc2310c5a06940d487690f461dac08c81cb05da14f4322840907a25074b5884ee84630a0444a82ed039618b40d2817d035204ac0b583df0a7a1c5431a8369081e06041e7865304ee1ea43c2870504621d8c4c18561209204242ac855d084a0354381835f0c0a1ec46708d171a021f44696460582561ec4aa187b51a6633b468686111a410d7e09586430fc20d7caa1860519aa1b4c68e46058f5a161c454927b0f5e181469747e199fa33746898d290fa31124bd9435f86be1eb66668cd5089633c21afc3950f5e04ac1af8c251a3a0ed4b398c5e86bf04ac5848587115e22a446e891306be1d0c3d646439a6233ac6858d3d1a3e1846302844b24f90da61408895039618b40d2817d013614f41fb861104ee1ea43c382310ec60dec1b483272ee61094082987f0e06588c10a86430fc214fc3e847e184921f465ff873b8f5e3002321c2150e760924321473b842a14fc321c7b50b5f1ec460142818c5a06940be81a903960bb429e82812c46103caa181810ca50a0603980710c5a072c176853d2c9609dc14084250e76518c3c2878708db194c0c0840e850318b4b25827700e601c40e582ed0a7a0e544fd846d0ca606042078787050111b603980710f0a0a062ab946282fb0bb40e5862d034a14f49dc840b065e06040d486530f1205f4036806f00e201cc321838f072a592c41694630aae1cec4de898884ef53b4a01417d85da072c31681a5013605f4a55940282fb22549dc853d03960bb431681a5081606043298789065e225c3d182310ec616fc0be42318e7251da0bec62d05da072c0d2809b2772102c0c0817d07a206a429e8653112a225c19787a32ec61c14c6480f10f12168c1e181910b5e17042b398ab021215642ae97d30e0622d401b803900b604ec118836f2a865cac46891ef04ee38ec1408ea884631a441ab88ef04621f84413846d035e1f44425933e88db11b440690ea8fa306bca0887d122a5209e8958ea5225a511489447e185021f849d6884b052e3dfc7c7944522691f8675191172236511488e42818532078405387e1050108c643180a70fba1f64413930304624eb4a9e82808463414c734823120b923be47888ef1e8e3d147a588f31e9123c6236880d1ed923be0d792b702ad234656c88b98f722be245ac2392bda203c1c7489785da072c31681a5081606049dc853d0ca606a41e8832f013619acadf86fd0a82225a44fc1af03a5225ec0c84ef309a5ac244ad59d28411cee39d87a88ef719843bd874c91170c8cbd248878d765872438c0732fcd21be80d90091f7239747f096771ffd21b60c3818d038a185a406c80d10562f4a431c0a11b6e414c14d906890970284b299650907b2acc1ce8ad89077516c24e4839803e00c40a24837835e504241ac031006a5cbc4608478905b0d2ca9c8147023222d2415cbd1101a11245e34829827604d48d8482580ba501a407c34b2a7120365e18bd08fff296c58a812d154d1fe60969684892314942d58490818b178c45b88b91106206c24480cd018a074a3f8c5250b4a12244c785e28fd312dcc4f92fd19351f9e08787f08fc71484a9d47cb834a01540d147c380b6015c0d347bd80ca094416492cc8f3b0474b5647238c9614b42ea4721a08a1f2c86146ef864e6134bb646eba97608340a846d982320622350c0552d7d19e602a80b88c3f516c250460f979e1b54670422d841a1e9c11694db06a517963b597ed0ec5138e27186b90d862f1a29fce2f04ae38b2271cbc90d9e2fc2246c6bd0d962fca005c00b0db2123436986c71a69123636c848d1a7509267178e2d04aa092475b44e18c923592246c6750db25e4a13dc1ff04f60d0a236c46d091a3a6c12590e2891b09741238e9688db437474a825121b111863868e80883300c400e8216854b0a9433d4413a9761a2a1f9c70705120b021f6c62f2ea90fa6385922287bb0f748cd915104963c821eeca2d1d9a099489143ad827602021c3c7011f5a3d6c91f95f0870b1c94c4943838e52505a1afc44f0cf10bbe236806285c7638cc5d429d82760d4a141c327069a532c105815d006d09ee768867c84cf47148d183c52181098e1938663302a5cc200ac0151f2e3e0c14a8f9084c31d9ca74423581d208fa119c70d0e26157a117c07104f508b622f84710b2e5f6a110c29d27320cea10ec4611cb50546388868c824746541af9086822b044c9e840d58e0e0a2437e40cf841605041a940c78ebe1d5c1c54083980a38041f283eb158d005600a91a1053244f200ac29b052e44ba006c2e10e7a0c62005d47f19c6529467440078e6214dc37e40058a0602f2001c4e50e0a5222000c00306ae002c7958001000e509c76c400380163cac00280151e46098c7158001000e) (q (ReplayFast.packedGroup 6 0x57fc12440e3ae261e6c84b87572c55009635a835b13de0e5401480e501c627cc4e5892b21464964c158a290e1218440124a29805200640139625042d27ce014962312c124462268661122127beb9489ed8aae0d6a4f1c6bf2c31277e35f9626938f04fc7d949c38c4253b24e0c62329a126ce125905e92ff391c2fc87592bf1259e51490e11d42092c874495d9482066440f495587261d842e94029938200a41ca97290aae1ee44ae493ba5821f347c949318c0205c231fc7610b3d0e8e292863e86b725743d8896686b304fc66e40738366074a037c13f1f661d841a74029805228f44e04029a9ea00a2012c02500325f3c0a240298f420394071840d00e601c4037893b00520e8c1ac89e306b612ccc78907886b701c4037806d1d820d747364359805201cc038806f00da277c1ad83591cce12cc83243a393820394071840d127600a4498807100da271c4bf83a30492306c4d9820d307d24c649d879b0efe1e044aa86bd1386277c49849c380e6278c8f48487138527a6386958a91cf113c47349df87be01c4037907706b60d6483349c193be27024f1c07100de41dc734918493bf1ebc4f949c193da0394071807300e201bc4f78f092eea277c85b89e31e261dfc3c1840d13d2270424398f120f20d648324f1393da1e6c4f74f0993de1e844f6c9ed13e53c162ee926a9dff097476349ed8f6227b41ca85572ee934de3b183d303e5339692086f897f72fec77f8d370dae339277fc6cb0d7e337a5fdcbcd17ea1af45fd45fb8ebe1d6c3b086b32e8a17ea77dc05f28d9118e23196129dcf1afc9084ce9a4f21d5c3454cdd8c62168244dc2410cd20794344484d909a226a5f9d1052196064c811484d909a06640c98f508af31884314857892eb25d4bc8952119ba1b7c5f949759dce33a44ba8bfe9dcf5434a9086d117993b66299904924a53b5605280009da711e423a870f2c7538f65d890c689971f04c5e400f9c7a003c2654b898122025c7af4b8197122e0431b8b7e9d9f037471b840a986f1e242e996390ec23ad217dc2f505f630da765c5f71d7b18a42d04ebba42a167a336c0510cd93ad6b9f90569a7f34fc3d88d3a9d6315fc3f844558afe012422a4ea98f5e1ed46854ea78ec615de2bb8575006d10f621e984c87c31d741f04ea597fe2e5c17c8bbe9d4732fcbc48cc49d371884a6c4e978cca1cbe39788629d2b163c926477bad8e1dea28bc517218914de06a8537296513d622584f49d27078c167827c9d1f3b9c78f4cfb8e0e19cc14386f899df0a249d74ccb8bba2c5a5b3c09d2cf527562d3822a879f070c1e789d496c3332c677844d19f51ff63fe8b6116cd19f633081ff0cf93a363b493c69b4b36949254e818842553a73dc1b3037a413a734c35d20fd398e5168ba5181b07f40ff8c0c9cbb15bc2e84e4bb0564a142034e4998c617746304e3b8ce213b437f4e2f94ba04b45544e2d838e107c95d4e2b834206a431398289c03025416392ec9bef03e40798f6e854b0bd40fe82a49beb1d6c3af86ae911f176c936888f097936de29b95d899db1af43308e4890cf15b40a1467d8d7e19f21e4c3c910ce33b226dc01b09b536b629b84ee947b1ecc3db8a3c9b5319346d4412982ba04a26d2d80f2c711cbe397948896c72d8c40d4d6181be5fa46b04c4998922d9c0968ca08ffb2d843fe4b63a5b608aa5b0cb6316c22db26d0d269145d35863c492c31b592d861f58b609a9703ccac94d338ace53da698c567247653da690cb1914be04b455543e1825246c21e4c3e107912d8e1f183e116c5173e2b785ce85770aecac089bc9a03340457145cf8b9e185a68cc2d505a245522e7c56f29e651f42e74341ab320d02680ca7307462a92248c1ad09211236361848c99e306b4c3247e980821fa23e3c3b50f8d260e3b4898299db0e747464ce3812a409266ac7013185333e31694d89437094450d4ccd8a3e39ea154c2a92e41328e156927e801b04240064c958c5e5daa145c66f051531ee0f598fa98db03cc6674c5f861a635a621c03b1d2530763c298ca980b1694af34bed832662825e9c70d21912f4631194b89787134cadd4bb18e0650da5c9c7011f592e462b38fca831f07040c74b83864e5d0a5b7d2692fa51216123848496cb04349d54b5f86665ff25aac7012fe928b619c96dc94370bc4ab54a0581f65262501c76b21f920b641697a693f70e6cbd149eb86625bfa4e4c6d32d6d266e21784390b3d266637b86fd0a7628124a6c53329d6494c2d886ab2e2d1f5e02d9280892303d49f8422b836a2532112c5ab00d20894248822704564b32112c88d2c7a1f5c1128078932f0a5c5b7498980b210c428384768b9714ac2e54985838654ca4c0c4c7247e10dcc25849c8c3712ac30d495785d2090a473c6610d76177447345ef885e4b1a2e6c5ef0b9a4a2a4a4c77d2089249e386830d06be432248ac77f2d4657dcb1d82eb13c1239e473926a922708e40fb491191ce5a32479d4fd083d23c633090c291df113cb5c88e7a12622ba1d2c6cb044e464a1cfc3a5189e31b41cf8c42874b239c63d83a51929239e1cb839b198922d6048806501e658c2454c7850ba5225e4058160912b155c2ff44e989d242442bb814500ba0154ad848638dfa1bdc425c2e70e6120b641685df2f5920b657785dd15e1209e317859882e701740b947eb8ba6) (ReplayFast.packedGroup 6 0x8410b8028a5d30f3c0e1814d069d4b8eb438a649c5b38b420f81cb0bad4b863b0832d2f414b7e1a6835502763d8296ec92b1ec20d3a96ac1cb038e175263fd5ad17820e8463f52cf87422b1253fca7f156938661a6834f083238627fbc32b1fed4b26b9b8f2aa58f1d1c33f446f88de3db2644c7730eea3222856c64521594b16096959a96c311245b052c3ae1a127495fc0ed04794ace1048f2ca5631c4c7464c978f5e325a957c1011f8512be2578ef8a0bf1da482f52ada3a212cc77952ab82065b12945c05d02894a269da9482a4df214442e926ea5030ef4b12527fb21a1ac293ec321068149ee08b9038a4ef18a400c445d88ba584a8d0d581234149d6be68144a4db015c02d81a8a4d7198cafb842f2e1936a622f8da8a4cf1e34b59522d88d21a2a307c60f245a1b6c943525d883e3ce432e524d94f648c63d88a76a45f1ebc53d522d8c1e1cee3da873aa43b03a490dc0d7062d19a63ab875f0eba1d9c3e8811702c603a40e38668a34308fc16e82bc9b53198c238916899cf1e34b95472b8f6e5bd4b4b460f8aae183c8d08ce70a921574384986900461e1cb2b97310cc6017c39580ef1b525c3411c91689b53159c2f68da8a343183c90d8ce70c1e595c33191a1085e1c94a9f521b8ece0fa290bc7670cca332290ad5812fca1be2908c7272bb1476e11f97e52e0519a6334823f018d46c611f97e529811cae3c3872b04761aba8d1c78930dd4686384962b281a1a228cdc42330661a3a6d2c6671b49150e2aa854301dd339e3d797c119cd43a68748b1e99831edc66051838c421ea288dc0350042085a364d11b0d9134e68c187af0d932fdc3648d38a3071ebc88dc6bb0daa2ff25e4c62702f656ca51ec035052127264e48bc9139228f2307d11b0aae1ebc307415b8f0e0e2c1c6823b02b6570a8bfd2ab154945f63b485690ec545a63b48f2d1f09456e2a3855b01dd456630b87a50ec5455e200840301dd454e1c5838f0802511a5cccb99186944f61a790d91cf944d63d787b7178144be2ef8a70a1df05048775075885e5c2a78bc32f1e2e0f5a36fc2bd20ea0afa307c60f0dbe44ba898c061257544be3698bf6a25b24ac0d4512b8eba1a8c2eb4d33972234ca7e0cfc10b3544a63d387409a6711dc69951258a5a20ea891c1cb01dd446e87191178daa1b3439d5113a1c61b343db8ea2a20f04640c650fd865e0fdcb5390f6a1df04e401b50eb87ee107a874c5dd162532fe3da87b7197d438e3da93248c8f191c2758616a1c360c41c950dd8472616a86cc117071d2d7e5af9816a1af0ffc07743418ac604b41a08582a19315c47e550c382320512860cf2d139542ce3108f08a1631594baf930c994f26b465350ad8c5242b2857c5ed1a6542b62f6865ca14318a48504e5d8c8a3972851c62d084a107cb1294ff038615440d287cb29c542863b494eca12f18b478450938f5e1edc6545091816a18cc0d2508bb1da60f283fc62b1e2541e6aa8978291e756744799796906f00fc41b5077857e495483ac057043141a638698fc99b70c844434a3d947a336a833c05f1e59417e2b38fcaa0bb0d147d650578b3e07542b6856b0416081401b50539dd2105c750504fb1f23eb2825c9ef0dfd411e318859b0b4215ac23b805903514116a719829034941061de8424a0775fac9595035a8c2577277dc3451df5409e0778103290540960e18faf0a2a427280dc1c30345402611390029e4b3c945274ff790720d4a7f0c1890db210640404fd38bfe388a773c10101793aee0fe908f05ea23844198ee68033006475d4b6780322d9a61bc019186d3a9e00c8ea68aef00642bb43e180320f8275ac0191d691f5e00c87d69ac300646b0499980322662302c0190c09261600c898491e70064479428180320a02116c0190459104e00c841284c7006413146eb80321baa41ac01910690a0e00c82828f3b00643ce4fcd803246c27e5c0192edd20a600c88288bcb00642f246ef80321bba7e3c01924ed0e0e00c83829f7f006496f4fad803241027cec0193171055600c81549f230064ac64f85803260127bfc01929753dde00c99009eeb0064c3f4f6d80325fca7b4c01930492e0e00c8b829ecf0064c0145b7803216da7b1c01928493d8600c97ec8a8300642a04f5f8032551a7aec0192fb53d4e00c97e89ea30064be14f4b80325dca7a4c0192e3d230600c88c09e8f00648ed4469803211a27a2c01926d93d0600c95329e7f00649b54f3d803252aa79dc01928413ce600c94229e6f00649c34f35803249d2799c01924593cc600c922e81df00640774f2f8032486a01bc019006d3cb600c92149e57006490b4f298ed60fa2793c62d29d93c960968a9a9e47113c5764f17b0620e32789c7132b153c263b594ec9cdb0dc4c684e69a9a65e3a728c63329c9337e37b87511b312f2636a86bb179128f63648bc69453335cbbc8cde93e71d8c4f7c019273927b6312939a9397116c413496187a2062a495c01902765fc2491c11702c51ad6387835a8c7f1c141adc62b2b15076e190833e83ab18fc1a940e5827e52dc3b08fb281c704fca5b87610b350306385958a80e33fdc728824b1fc901b60ed80c103a900a60a28352804f3e2c1368e34803327b400c40258bfa4a0a00cc9ef06b6009400c89610742248a00cc39501c6248c1ca802900e201b400c80272ab2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17fcaad98971c7b37d4b5e498787561cf41d5830d0e021dac4c38e3d2aba0ca4a2f982b21d64db493f878b0cca516c5d84e3db12e1be43af8e1897ff44ec04e933913de2304c1b43ab97fe17fc1d5882d2cb225d47fb98bb19cb50a42824bff8756190a2d7c5af17fd0eae1d583290ed63394876834b20f238f49299165176241d44d75165905a17fc4ba98f7221a40cc0cc8fa900ae328c8b2943f01aa02fa71ec3ab0652339487685ff069620b471e876b2cbe2e1402f8cef284e1c0c210965f170a0fec3d4850d24d23f5491e862126af251c8fe8a5514ae18dc5304e3d883638f41ea50ed87560ca4c15805b028a04641ed84251c7b042420a4ce586520ed4c15805b028a18fc08c987d1c7a0f6a003c0070df1141639d8a7885cf0b9c14843ab99ca1dac1d5834b068a43b4104820d0a0a60d493884208a0b2ec438186650ed61412876c82d0bfe25d4b5e910d206663dc0cc8fa900ae328c87691650dfa50fc38380bea2cb1d5c3359407284543b692989892cbd0eae1d5842517621c0c332876b2aba14169fc85050c110eae8b2935719ca20b44ba8f1d221a109484381af23be104419c92f32aba3ea401d90ed083239f494a83ab04aa4652876c293041643b40ca819921aa430c819529da2764904003867124ad459667285fea2771be437d809f13dd33961da879b22ba588c3ab83b52f02447490d88492aba1c1c672511d876a10920cfcbd3033e27a26fac76b0e7a50cca0a965f0a5a128c6fa94449f1f3e3c94e4effa62a3b8c2104eb39dfe587c759825122753bfe8b28eff2239516e02e9274a8ab48bc53c544980ba11e2a22d3e90a5a128cb2b8028a8571d6c70c4e85928e3a1293fc73d0ed61ac4a15927f27d21d5cb158028a87744148658fa3280a3c2aa1bc50d28b150ae39e91250d61275e34a89d6a82b143423952bd81ea4af29a1d1151f0e0a648aa4ec7a82a3b1a181c0fb04a20c0c9a18078a8533c748a7985104ba4c548dd5427aece11e2a12d295252e1072a11c2692cbd508612891baa83f00cc0108144a50f1ed49434c398f6a1ebc61c54178cba4f1c7d7852f08424a6694c855ea043251c8108a4f14a6112452843379092103c06c8336a82b4624256918e87570eac8ef541385be3ebc20743aba10e46541ae83aaa6af4d5c19393aca823516c92b883aa81b3e74218820908f14ffe9e38424a7fb5f3473e53f5807a00ec0004bcf97961ec45e753f181f207629ecc05d00be0d529e8d1ef2cc51e3e3c793cd8a5e1972518ca3112ae108249ac3af1c6e24d2964c75d0eb24b229e5cfa9022244329e4ca410222207a9e3c10928d54ef61a5859f13361d643ae84a1093a5c3407689e09d433a840888e44a77756ec211983303a94e362ca845b27193d761d78f5d010224d29dcd5bb08460d52746c50f1d194ea6877834ea3974ea48e553b78f622ce29d7c7b1163521260768848a75b0d341a7805b248d4eae351838ea3c3475c8bd869723c14ea677984ad23a14e9e226974b2d194d66afd820d26b20d5290dc425083e53fc16f921aa7431124447539d876a45729ccd51b1f9a3e12852c09d0132034c06f831b057d1d1e3a385869853027404c82c08bbb24dc79f90a501dd08b661485dd18590546116959f041a0544a67969908e23d829c9c3db19a61b62460c45d1e6623029c6c2ef069d4e1e02d9338a70b07fcb6c537986761d143ca537794de39a45365371ab8e56ec0d4536fad262b72626c227189931e61288c78a6db4a5cc7689b6a25718844f44b8d971a27740fe8c069c5f38bc58b4fb38f5e32b27b6c4ad1de93a56acf87110d121d7cb9d8f6c8dd71dac6cc4151ab4e1bac0a8875f019d3696079936c85df1d841774d318cc636925fdc757225527264e48bfa971317b4698499781e6265a41ac02d1069230622e88c092e325c47d9496183862582071c63101c510ce2198e9488bb199c22e49a381262e22112c525044906de0db89a29eef3d8c7bb494d886e2532390c77d0e414b3603292cc8b9b1e042e644e98c4a13a23dec0fb0f791bbe3b586ee9cfb0c9c73e50718a4e41c29b6c0472889232e0dc88ca97071d745c14485808a12125b2c03d16c926062968980a6d71c3ca1b482b89e220aa41ac01f106942a607e90a883af03f40eb53698e0e5582805c0fb20153b7616b8edc802f025c00b53658e065fba302d56d0c0908b6acf822c8dd7567c3754f679ece4b7a9b0c7af0e554d7615787a8a6b30174a0f5357b1aa0594196834ea6a711043ac86b29e3f47e490084ad1e3d4d468f48f01095a479264ac761068e32529a7d373269b017423d5347889a112c57f53358c5e3c4a992c76326e6163cc39490f921e3d6298fc5e116354c6e3b5856713262e4409c8fca9d9f037c7674c95992a0bbe19590ef05de3d821d5d1a523be0eac8ca490f88ce115c8778f2d121d4ace3169483023206925e4c0d717913ece09f80e51f66084495953178bee18c409f80e31d96520c944958b015a4da2987cac1074229da985d26d063b0acc18e5307806a10e479552ff899a5e5a689c16531aa15b4afc4bdf9a261b545ef4ccb99962c8a846c321258931e6164961a8033050c01b8457003131d679f82a719a52e8e63a8c788bf71d542fd49e797463d5c4f3908c99131dc464452f98ebe0cac19692ef88d258aa014c0350066) (ReplayFast.packedGroup 6 0x18b41aa930b2905038e0379623007204ec03783b5084a18b4181876b01c61ea415a93fe81c70ed420f842524b25f3ca829337213901be07180390ed60394ace862d084a17fc09f806f03524f646cc938d2a09039631f803901c617fc09f948301ca25c40a893b481cb00e407185ff027e18c40d19483126a0ebc181876b1b32039402c8989207a41bca828421203607dc9af976883ef17fc09f94b7010213d4a938bd1280630bc71d40e5827e18c407290571f9d038e45e803911e6038c1ac81f700720d2ca80928881c700e4479803901c620b40fb883531760d64181893508de25d4672446f8e1e11ba1acc1f700721dac2bc83590d0a36621acc03903ee15e474a98bb060618b4bcb852f276a3ebc1ac81a48af3140423984db20de04fc07190670b35104e331866883ef00e447981f70072592401c81f7060624d4bcb852f0abe040ca4192b302760d2c20945539f9e0d2ca414359af2e18b43298181282d07de01c8359060620b42bc86331e262424ace88f32f2e14bc28a855312ea520c0d2834b038a14140fb936730a115e601c8359105a0c0cbcb852f0abe25d408181091e3a47dca4187c12376324c40645018c6218cc23943039e1218b401cc303007218a49dd44858ed6121227ac5fb085e21b2242c62929d900e6875803888e31c945c9908b1eb50756b7d8476807300e486783b520f105367d786d8824747b4091980c807300e40a6820908e20c0c867814d069627041da8039041225d40f381e503d608141d7803102ca007c2bd86292b164ef42cf81d5090a1404a1f44859f5e02fc9e39219113a207c520804301ea2dcc81190051bee39e20a6c039029a5964238d06f0a1e0d6a0fbcfa92376453c78e829b1926298a0a6c039006a00c400f90cf126a0ed42098975029a07dc9f493d083ef4fa4b2f414d8c7e433c1da8039003e24d4018841312ea0c0c01a8f5d0af217641d78165072a10440fb84a10cb23c7c73d814d0b5e28c20a6c97514f21c1c64487951f5e1a8401a84a1278e213414786ed03da11c40a689871c8a3c6475b8f1122063ba4279848483ef433c1da8039003e24d40188413060600d47ae85790b1a176419583950ed619bcc43876d03ee07b49a286a10e0e25d49e386ff002a135c54884f511421e5227aca8b09ea2a0a426d3c7097b005453141f7860600e419590cf003e19bc01a8f5d0af207dc0ea89bd05564f1a0ead0cf076a141201cc039219e018e1da96bc80730c0c8678039126a12f402f834b1e5a57e425e803900be07540318707042d12f64268303219e00e425e83af04820ed40ea897508860e543b586290f1e26f47668890897b0c0c86783af097a00840a083530eb61d7c96185fa897b213418190cf126a12f4ad38039076a07544ba83af0ed63da401b8fcd085e17ec1a98b850b2e1e3c43898ed268a1bfa438c9bd1d9a4f2a426c303219e0ebc01c83b503aa25d42218935072a17642ca859100c60d4c64a884d00420164436824111223a84c7b88271f5e51d2436c75f0eb617ecb8692bf2939213649a8353192a02041d795a7097a110c1da83951ed221c443685fb04822134448ca7908e232243ca484d937a541475098f7104f213412589e688e3241c448890111b211c4b1387b517f111c65f8920f17c9075601c8303219e117c238893521de3d743428f2d2bf2018e18185912b1500e68678303126a00e425e81d500c6209c382857883ab433c1da830300720ebc0ea86292b1616bc12089bd0a09075686783b52d7a18fc181876b03aa18a43d485af8e0e4f1a0ead0cf00720c0c49a81d5097b1d842b590ef06a5075601c8303097a050431481d4897b433c1da80392e6625d418183af2b4e24d41ca876b24ee00dc7e683470ec61db474887a70b32176477f89bd219611fc25e87950b5d12f64838891097a29cc2258a6ca1974d4c37486b09d230c0ca7b85798606164cac54039a19e24d4181834b24ee007401080390b3a15e42d04039a19e0ed41818935069649dc10883af003a05941058057007200844e083450af618a49de859f0eba447431f8e90a04742048118bf3200a4412748c97520f23ebcc1086590312108478f912f05ca0a441e190cb1bee39847228e791d1e54947484df7895a37dc842902b139e401488550cba10247cc8658bf32a4544be37f82ed16ad4476867834b060624d493b820b0c7e4f1a6facfaf1be943b6c188388a19f433c875d0a10605433e867863f27fd433e181876b20eb1c1ca7c4d0da4b2486a67bccf71a1a18dc67c504ba52655e420e4c3b85be0c5a615cc2b18753d865928b2f0c6e2d12766d12f14f13b0e3da930e9c7b3d849d446979d8a12a476146959c7a1a5434b91d69c7b45c4349917a93af275c76286931d99261e25c89869beb157c2988fbf01c2412a4c3c4ad0757442c86794051f4d0c0e22284110ed60eac39994ed130e62ec32196590bfe20b46fa91290e4a634c4e48f1d229e46548dd803f05920c0a6fac3ab130e190cb2c98bb061a3fdc98a882d0bfe38f24c3c76b075653b44c3911d084a44a421085ff105a0ebc1a28725259609a43c58df51762597c4e48a6b1e3a50848ca4df580be50da4c3c3ab061a0c244c383af076a106c39e89e1068a1daca76927f20ea591479b878b1bea0844a1b8bb09beb20b42ff8df51392482c57e5075905a)) (q (ReplayFast.packedGroup 6 0x107c1ff82ab0f120c9c17198bd31761dac73e9275275a00ac1c795790cc62fec436864b1ee90aae31490af10e2143c3d4406f805210941aa83cf213e18840378211007200a4474841f0ed60fa418482ab0b3e14147af94fe8a0b00a41a78211007223a42bc814500663cc420f80eb07f6154c277955d0eae4fca155c029061a00e44748f31083e1dac3ad875f0652410ca7f8849055638b21e7c355061a1dac037911b007200a44748579083e38643b0875b0652410c4248f5b0aa501be01c802906aa0c3420f876b07d20c2492c834d00de21243b0875b0ebe38b482182ab85564fca1aac029084a00a401c90b706aa0f3ca12820b20fe1dac15392f3056a53e420f85bf30564ba428245bf869200a420f814502320f6ca0943cf8052109444e8029069e0d5401c92f3252a42dc44883cf0a0b14142df98f6913b0d54474802900720d242bc8e190d6a61f45d845798bda18a492e43558052109444e907f00520d5492c8039216e1dac185867911224ba44389359005210444ba84730af22034a1d48a18bda42bc2178d32913b00a468648918052107a438c5ed0c520fe2329d41b0ca521b61938e188b3f1dac2cf45bf8b7e2dda41bc3270ed649d49d693aa8b7f38c412a89e68af30d34124832b2629154e1868f35093e38b2155d049086e018c92f904280c73d6ca7540298c7e018c014876b1b3213d41559483056e4f1a155c76b007200a403184f51b32106c09d9505278e0c2c15589b70c5a157c2958faf0c9e561227ac62d28650fe632e8109286614bc2af406380c600a41d6c76b06b71c0c6cc40e398724a3a031c0290072018c1ad857880c700a403184210ed6439c32c84f501c63ebc31683af00721c1c2a983ad07f260bc0d143f9826a04ec82243ad9f5e15bc30b84eb2531038e27a876b00c6439c2ec802900720ed44ba83f9075e1c1c2a98081075a038ca71828f002a37ea27ac76b09ea018a1fcc567138d018e01c8029126a0ebc3b5862d084219740e5852f0c8a018c2d785bf07f2157c06c8103081e520c959832902763f2caa5945687f3072c6cc8f3d0aba39bc23083f930520074c0992b2904f549c0d047eb966a113458b478f8aa20c5a014c0290f1e1c14ac5478f8c5600a2237c59530f90d6e2f68472817f53acaee86fa805300a43b580bf0e0e439a05fc0bf00521dac9e3865b286500a61ad8029017e0ebc01c876b0f1e1e9c237834b042208349e3873d132649a45ff47239c6212c44e7446f8d1258ec237435b976200a601c802906960d841da96bd005202fc08483af252a16bc296855f061a446c92f8e3f28ad00a605f83af007200a41a980810eb60cac1ad92e086c3264c239435b8ebe0424296855f061a1cfc39e98350df100a605f876b005211cc2cb878e80530d1c05f83b5007204241ad852d0abe42bc186873f2b1600a4310849f24be0e1a1adc5af2d790cde4138e30817f108419b80bf06960ed41d7876b252e0fa41ad851506c119a63328703133116beb2f91ef2c864f4219bc0bf069600e43b58421066e264c3818bb1299249a495290e7247a48ea1b0d8f7109a141219bc0bf069600e44c983af08420d1449a83b50ed60d84102820b0e0e562c2d790e70ca61c1c7d7923d0cd24efca6183368cd31c8c92585d529d6218a329c66b075516be2398421252e104427a98890aba1c941c196c51392070c32996bc86c302fc01c8421076a1dac20c911b254a16bc83c80bf22361dac01c8345075e108494b8411076a0d2c20c96cf254a16bc33487eb28ae196432d8faf0bb2264c1ca88370a5651bc0c48360906f3ebc2af80d912ea103c1b08fe12b6e1db4c7b8837109b257444e483794e64ddc53c436188e60d84c7b47eb8f0a19ac2dc86b28cd31c8c4ba899308e63ebc334849f0baa19140c4902127a241e2334cfaf12ea264c23987851cba062483c8653a04242645f985fb896e38c22d7c4f50e0253b43a086570e4a57742ea459f8412198c1d54361939e38c42568d4100020d840ca8fc88757449c864803686c33f742568fde833f19ac4c140bfacb202fa0a6ce4d048e393a05fc63f076a067c4ba83af007202fc2f68ff7029a0d4c196847308423bfc95283cf137a20347859149210244145f98836829b00e405f85ed1fee17641da819f12ea0ebc071c473072a108477f932d137a203478591b52102463488288f714e629e41b09376817f067c1d78039017e0d4c040832d08424a94c6387230c9a4a6205fc3b5033e0ebc0718ff708e6104477f89bd101a054405f8a790bc229ba071c347076a067c4ba8935075e00e420890ad2b4e2e44857905f1a6605348378241085e2e144de8ea101c6054425883aa833f15440cf858d8ed613d638090e6833f0ebc01c819f06a60204196875f08424a94c63864d13a6103a0cfc19f08410c0e00a84bb12e507debd78a90833f1c042428ff7265a00e43918347033e00a449a876b2b161d04310855d247a60847b1924b16a902fe18181f700aa0a4c05f446f8eba1d7c3ab86671a620d4c81d87ea86b300cc23c41f79e0e46240fb91b286073c1c8c491b31f4207de8a382c920150546aa88bcc81c73c748868fa9280a4352037d8bb24b2103a01cc06f0072108cadd80890116571c040801d020a38ac210406f807201bc72880e281cb4edc59a40e3807201bc1da80e3084a) (q (ReplayFast.packedGroup 6 0x39521e7c681079e113c5f14841946a0d0a1e7d439175e113c2ab9266845b59643c6822d11ce008c3358e2d10820f3c88b822d11ce008c3c696590cd638b442083cf0f5e2e6669e86db17ed0f3e3b5866b17263d6c3808d3113a653b4803915b1b32324c30683ce90831e343358e2d0f5e210436686d50aae3002420cb9918d22fdc64881fb0db65b9469e88570e4a3d6c380884104ea5d943a0491783fe3022473c8e7245d242e768962c91cf1e3448b88e691d31ebcb2c8b3891cf1ebc47388e9212e253a474d6590f5e1e344748c0d187d23a66348c91186a345c48585e119c2155c47448e78f1a30644734bc9814a3e0a473c7af2cb21e341de8147167230344734baf889e112c66c4b87892e17c445449df889e1a02116d6591a7259643d7822d17ee2ff45d789df174a00a42ab873a93bf28b466d422d845a1e3448bc9172cb21ebc3c683bd167230348a04917992a3062116cc7f045923a63da8d3c845b08b4b2c878d077a23a4212882f122e25e42ab89c8922f107c21282df2b3a596448b8557243a3cba48bd1cd101a267c12448e98f1a0ef4b2c87af1672398c0a388e7946a3f9a2b2c5e12d6513b64ab89bc845b59643c688e90f1608b4635876b271211cc97f84ed0aca5df49a68f0b086a07142048329122d13b63b58bc9212e13b490d8ef929060d1c9a744ed865213b2116c8e92cb24e24239844313be61541168565a5fe520cbbe9576845b34e45c385650f5e239c1168e492872237c47088b110b65b946428f0519152e1eb91879512022e1c2b249df8f1a59649c483bd30aa3cf44ef96112435277eb2c938930aa1e344bc83bd202e1ed471748e9acb24e24239878d192e23a46968c6a89db13b44ef4d2d8be25e5c4798e9b0ab215143268e791ec63a8264bd6591e7a11cc22185f11d36325c94496b12699325e3c689790aca55543c6962711c21ed461c968b0e76216cb728c9698d71e3460c4b8791b2589c34087af145a31aa2b2c7af192234b45c38d170aca31a279ed6590aae11ca1adc76706b51f460ae87d09e6b40e432e4f31865e43841eb45df964e177c57e4f238cca1c0c37e9211312d3c7e3d793009e3b03b49464f19969e305c7574f1384720e4a489d50321ee56044894f0b8c5a56ca489d6a507110cc619889129e0f159ca638fc12e02468c0a14ef9aaee03649574c3f877a45022b2c565187d3bde388963a987f04b4baf98ce92171dd448596e487430e8461f4ee9a5c60e841d38a9496b71e345ad4ecda7b6352a752c1c501dd3a867bb84209d2b60b4748c0292a9d39e631692ff0c9a4ed4c224e5dab025ce272ad31f15f93946c048aea9983155c9434c19acb2306463fc7b50f5e32245a14c198f6e1ebc660913526c231fc60c81fd2c420efc7bc4e3b8c421862718cffb1caa092c7f448e797fa2f8c5ec88e717d538b623889749bf71ed468f8e691d5137de3d792cf14f535061249265049d34ce3da8ca49a631c947ad8b9331da48fc3584d1d8daa1b346004c038f66300a68ac135064e1dac102892b1f5a10f4a3d43a994e60ea457142fb85f63a92688c0dd013a034c06f80e12b823442377c55d01dd15de2bb86ee9a1b02746864bcb976a1ee45e546538e0e194a688d2491a1b008c04c8d0c97f72fecadd4d0d802a26f4c584cff8ed64f82662d2b526fe0afa63bcc77309d2e5e5a88bd7014a2e5a60bcb4f1d8a091c77043f387e6020217dc2fb198a0bec60b4cf389ca03ba672c449090e3e7a665c82f08412f865f08d150da2347218ec0570639177638685dc992b4c5c01449dfa69a358c1a9485f90be23644ef4c1785ee305a1f0c75f07c1324e148955b1fed32262ab802898e7033c1a682051c79303e1048bf291371c0c44d4bffa32a453cc28824724c246ea5fdc55924912fce7bf92ee97e3121c1d24be58a9660825e8c14120bd2dce7e698868a87150caa74a298ed62122438c87114512d866138cf3014a2dea5aacd41181e000259dc2690b5d2a0e1a393248df71be437d867109dd0fce9b4805507e528c67b88f951c823e247a696771f35280622f90ee859f0b441679180922f4dcc48b49ef8282430487749e7a1da0f5a4f2c3830df1271ec2e94ca9383170432e498989c203ba4c3c3d519a610324b9cccb168125c62ca88bc92bb53ac9e186f691ef23dc9a849358ed63eb41a848f791ee3bdc25991e291ef12e42558ef891232bbc7918af48d8f21c444886c716c122f6a0f9448913b19cc2dfc9ef0b7e027489d461d8d9e1af459d457588e616ba276c1810c4e15d4276861c8dcf03b4b5a45bf93de1bc437380df0b7d0c66170831891231b1c3698d1090e321c44488d1487c7279450083e307ca31ca448c449089a33fa438c44b089a33ca35cc6b9168121b6796890e909353b4aa746ffa6462ba2327c0e901ae0c62325d55d253914ee29d85330dfd17b63d88b088b7f19c489d92570e61167e273943e8af33cb493a455389d6193a27acbfb07550f3e1fd9644805300a49dc84232b76022c1d7808101b2035c0828fc280731c1c1614029805200e427a842531761dac6cc82b5079d14162d9838e89eb00e4014841f084a1dac6cc84f5079e41fc15a925928250f3e3b5842509ea107c16f835582120c5a155d2df040a082c96e4039805200e4212406f8bda42bc9b98d32807301bc01480390ed6) (ReplayFast.packedGroup 6 0x30fc10c8675303a0b8cc5d93392a060c9c3b5839509c2219c70c8425083e18b41ff95850a7e0c72433c675043230fcc0e98bb05c6085c0f598e508320e5401483270c5217dcadf886689c362ec171821703d6639420c839500520c9c3b595bd16be1d6444385f71c32107c27088e787fa3cba443c62110cf3cd41c483fd10cd21b61009752874f29f41d38a6290c304240778549062d1f06b6b8117302d1cee33a8b8c843308641ca8c3f2c4a25b210cc73b20fe218439d8395289a4a14193876b0cea30fc01493eb04321e242f8934f11e65e341414219a89a00a419387c10f0e1b2410c93ad2dae0e3411d886787fe3cba3e0d44d2096589494283270ed61c1cbdd93ad311a0e241fe8007054e1f02430c73b072a5134102928500b621b40148c3e88b7081422d8e3c8f2328d43d88e2e825315cc0944775813a026415f473b872a339cb12873a843318b4212841f0432239cac547458e0e10f4a4442838f120c9c1a68205250a507c9d6828325260e3a364c3f71e2d18ce86686fd0e5a60622cfc15d138e5a52273c01b005e11e4c38445b8c5e167c22d84e7055a146a2dfc86110ce08722b2c28b0aca1b5489a456585161c140738e871b31103e335847085cb4c84621428b816a039c84b9286843318b43b5918326be0ad43e095e8816b02d43c880b50cea08642df80188433039c3c6821905ca0a2a10cd117016b3ba405a80e70ed248a410c43cf90821f5a1c2c1172e910b96382927312b20b941fd838501b60f3a1c2c3fb12b21c147b1838326090b9631994ed0eaa5dc41eb831102f21c14939895907064c147e340b581ce08643c683850c6602d43899273034a4acc915959d0bc2103c0e282e51f221082207d4bf30524c421c2c6c904321e341c2854b0aca55421c2c6c9070a1b246374385870a24041b48c3885cb072c20782e505da54ba364c55104310e163d787950eea0e14609428b877a428a10cc7450bb219d400c86490d92039c316926d0432079c0f597970a5e1c1c1458cfb0dfa4f8c920842085171c1c42091b70c5a5eec93687530432079c14597b90dfa37d44c48be4908300d4b57476faf723d8a3a2c6750c921b243d787b50ede08b46fd46cda6be615a364c78d250219d4324c21500311786389862b1fae1ea43aa8751015d0e1610094dc81cf4a1c2a880e6815f0a24a578537015e3d8a073c67501ce1ebc58640e78c92039c36686d30daa2eaa073c6490f1a553c324878d070a2e7c0fc87010d9244acc7e87b70f5e32e465880e70bc2155c65446c98c921c045cf96cf22364d84c7e878d1962358c2278fa28c934a1c64483848bbb0ca414494c30e8a334c0198188873760aca2f832927250e161c28c1907360e14754439b973e1c041cd8f5b172608546518285124e15747df8021304252d431091830c9230bcb64439b870a0e6c2ee8385173e07e43648321110e1ebc68346c98f5e320a2eec3850f5e316a1c2c7b7070a1b5436986cd11f60e145cf85bf8d9208521c2c7af16b61ebc2df8b9f070a08b410a4385973e07e43c68215108217746428321110e346c1c28bb28b7f1ebc5cf8215045a1e34b458c4518c239a42ab8c550bc23182037c567140619cc193819f0f121dac4c98b9100de04e42ab85be987f1ebc7284587889e161a60cc7b71f652e7e5cf9848981b19ac7c24bab8f6e23ee3c68ea30aae2ed21d0c32111f50e6e1d083a707362eaa5fec70101d20b944f24be38e2a62225ecc201014a3df239dcc6f074e1cea5cfcbd9003262ecc0e4b13960a2c4c2248af491234d1c44843a187422e7a5ecc01917b23b0a5e4c20117912f665ec8019072a58925ecc01918d63ba25d2c59b1f8232ec2cc434986920852478c6bf11e12e6631498768cd355b43344b7987324e124e5c70316f10cc633783308b3f19c42cf456b8ad6272a112c1bd0449056e199815a86930d2477d46cf8d9e24425bcc0ed1d2d23a600d8d1091cf1e9c15b81a503520464c1443cf877a3d2a00cd65900320f3c364c7af0d912106b5985dd8672113c34088e110b621021e7c8e90f5e0f3c19c80190f1a08b45cc88e70bba34cc5bc8ea88bbb5eec3a8830d18be52d48208cd5050a0ffc2ee48e79732006411688e90f5e0f3c4738ea9174a2de639d878d03fe222c22796b291cf0f3c3d78b99003208b44748bb317b22de464f8cf503fe61d476888e697672e945d981ff14f52ece4458557175d2e9619c8bb3189232840ff844f2ce12e6600c8a37061a4a1a4c4d59d0c5a191c4c4474581aa14dc27746c98d921d14516c72531111d1668e8b98879f31fc3d78ba500321e34b45830d17a65894a5a92b5077a0dbc4de422d8ed241d200cc22d317623a43d783cf0032428475440198f5e23a45f18a2d045a62ec1e7860f00322a4c1b489010f6a2ff4470885b06760d0c3a2812b0f2a1764604d28919b92ff6340867b08861d0c85787950bbf30242ef4019845a62ec47487af079e18a45f18a2d0c1e2a4c1b489010f6a2ff4470885b26120cec1a1874502561e542ec85a10b3615b460684670aae28ec6528019051e540a606c9930bbd2ff6307868108962ff4604c55716852ff68508cea97c71ebc11698bb11d20f3c31487690f1a53b4b4543cf879e2c32473c681089a155c66843cf955a28b43078a9306d224041e788e110b60cec3a287951982)))) (q (q (ReplayFast.packedGroup 6 0xc9cc5e8bd1072a1dacbb182ab09e9056e1ca802502b604d4a268235a50a016c11a437f872a04d43c4879a846b082433385b6841f272400a4207a97a4c7415f415b82b604d43c4806f072a1e6c1bd415b826a00941ca89c6826b081c3c381350cc60094193876b02b65cc4b2b805f04123a9c1ca951908660d3a09ac06f004a04d4bac837a82b704d41ca82070f0e1e6caa74135804a62f401482e33176081c19383950f8208ec09a8bc1181e156c2a390d702b504d61038395004a0c9cc5e87c1047200a411a8135041e11a45d84235840e0e540128327317a1f0411c8787041e104c11a420f80de256c0378395040e457469f4207804a0dfc1d682072fc6083a1d6d287004a0dfc205820f2fc60eb2205c39506fe0094a268327250a04d4014904b110e239c40543ad804a0dfc1d68395289a0c9c9428135175e1e0c22d437f88160dfc61f440b971a0dfc37f43ff8ed6460a1bfc43d0932102c012857106fe08241ca83a90e12156c20f83ff07ee49c420989e4887b0e54012837f0ae21c0c1d482090ed6460c20f891307fa49c421e4499872a00941bf83a90ae216ccb6780290ba6167c307856d0f5e1edc13484988adb5b3cbca87af0f6e15b22cfc37f004a15c41ca83a9171a102c2d985d32d9e507c41685ff152212842cf8b0a8ba700941bf8571081608245008bb08b670dfc35a80248b3f2bec5928b3d14be121c0528fa48ae300941ca944c8adb18cc66144999966330c65a8b6d19525bd46728cac8817300c01243a9841a51321bfc025040e083e0378395041e0dee1d48b36841f0c9c3c18b5b250a04e45d7944c840f0e545f380258b3e15b41038025072a5894c0e9908840f01bc1ca837b216e1cac2b68711081658ec10782070ece198c3a28571093230742d98c3706fe194a2d9c395216e5cac037872b0e221d9c3d48655083e16cca66437b80de0e54a7a872b08161e1c2b687110cc61a1c935963b041e5cac3b3822d0ba651641bd841e8ba71c443b39222881715b41ca88490ece1c4420590b72e56081c3e8879d0dca199c01b86870ae210bc3c4841f0f5250042eb86550ba5102e2b688490e220e5410394f52e565894364879d0af208b45d8839529ea606cb9592690d06102c212484980de3404b11872a906f5604c0883d48e8b3d4c75a46678ece1d7433387448fa3412c8d0479d841e59623a2c7891ea61f4401b472ba2fe2cda372c78912b1192e29888628c671edc849872b196a121c7d345bd872a1e6cb95456d8ada167e1ca94f52e5515e63b385778c564e5a094c333025115b61ca841f07fa0ffc4308395084902f605e8a9088b701bc69f40bd9616051c69080bd1daa297a21ec665000d0d463c383868433079490a406f93ce19d4037802d00360e5410c8b8d289a1b9410b406f93ce0c9c3b58675072a01bc1a8843d289a4a1409d845b040a194a22dd285105204ec09a944d064e1dac88d93832dae18b43c3845b0fad10f61a8806f13ce0e54424843d09eb51341059285040a1e7419393ad170e00a4a0f8d612dae430c73e87870ed620dc27a859f11520f6c32a935c887b0c9c98d435180de1e1c4f383270ed619d41ca866b16be1d8c11d823906a25134942862d026a04ec5d5892b1a2a15dc383843d0e8a18cc06a872d055a3d4491081a486a301bc1ca89e70ed60c9c3c3866b16be08e411d8b8d043219d411a835127fa4a121a8c76b0cd61d8c1ca8f2d22fa15b4067814107360a441a88935031a3d6c02b8ecb05f60c544ba90bb201a3e5c0cb8a5e846b1dac193876305c615e4c5e406f872a279c037862d046a271c325445b8b7a2702037c2350f12279c1938675072a01bc70c876b132604e42b38283972227ca037c3270e0e0a0ca2680cf08b601ba4e3c789064e62ec014904b138e239c1c5423593ce08d43168c010c972e34514440bb076192a11acc131802279c1938b8d0ed6086433a839510921c1ca26820b040a08d43ab921518320fa4c7e912b275a507c1cd838927ce2ff4924840b01d613bc9f9955d18362efa60ccb8d2a9d212660089e7064e2e343b58675072a386431488489827279c601c327072a0d3a5dfcc03177d30064f3839517cf107c1ff88e700512f4609c8bd08f831e1c3e04bc1ac4a63924f3cb8d0432258c4f34bbd88e64522489c3f712261e1c87e4b59984e04b45ac49e793ce2e34b9583952c4a2e34b9589e7072a1094443830910c1279e10c8b8d32111b2619786c92a060fdc3c3958113cd2ece3d98a98972b2e5460087b317792e869d387b117cd2d6e1938b5b250a08d4102944c972b1ec43dc8bc0922f2e8448b8b94974307f41008ba096b70c9c5d58b5b06a210645d7d817252655cc1c680e902c52eae193944d250a04ec09a9383302d2e363c196d096b720e411ac23530224364c0b4235871a0e2c11a8922938f0ffc0af8388933729b42278a6e90db21b44cd45b38b6650024cdca6303fe29f24c4d701133525b60b581a492b30ccc90448fb8bf24a0a443c3ff083d219e5938afd16862c6c3678b3e8d6f1d743b08b5e8a7f19ac396852d0d6d1386929918b0a350e9e5d7975a862f1c2c4f28383051a33cc37b4219843213844948675003600b410b8099013a183c18b98bb3082005218bc4e10cea086400d802d042e037c0698099013a183c1d3959d173e154418b801489c3) (q (ReplayFast.packedGroup 6 0x34846c08d8d1cc61f421aad503051a45ac1fb835508411f465fa8a0b18651eee3dd802915361f1e4df802515651eee45c8025107a2ed23cec8bf26191e5e31687652f2e0fe42978faf26c610847b18181020606923a2c4212536157a39dc62b29c91cae331877f2e1a278407682eb093a5a8a362c3b1010114de36282f7044e42f4b72433587d62522140c32f1cba3cc20f4c78323b63cc2057c70105120c3462f8cef0dbe46dc420805703d60cd40f482810a6e02bcafa47298f0e5d5a37fc66b1726494cb4f46c983fe5cb441f885511b65c443a495a08d6f1d843ac8f1284ef2a5413b8a648d6b04343dd4667876e1e0c1e04655a7ea01ea329c25704da3b02319ceed22da09648e2461f8ece14ac5d889c32bb11726aae874088b7460477e91e723d647b497391ac86cb053c210845b068a3dac5a68b5316960d945a4445b88b617222fac5f50c3e3c441298ec48c3f09ac12891928beb46e4770825922c5175e78685a71ce1174e8c785a720c904963b19255024a3e722e4d1670b9209ac12c91608b933b7c1298ec08b8301ac04b851f25d9091e164824723e9167e3c489548b3b009463b8c988817108c20545938352069408c98e88b1b1cec4ee8c4b03f630520b0c43d0bea022c04480d7003a05822bbcc232dda31722bac1c712450cee19d8c508523079c148955d0e521c043a044e389c612ac25c8e9e8a7f0804a1845198d7e198434e45018b82172492a42b99f9e0ae491e44f581ee380225ec5c72a25123696888830b56149471c90de887b05940b3801d1bb9104e209843d091a091c60b85a91ccd123675785a91cc910f65a7825d04a241421a3c0e9068d104e20985a920aa26cc73543bf964e1ec4591434781ae0c6a1a2cba72bd505060a09145235e0974780414189ea3b7c1329132810305041a28029077e02043bf876b068e20ec07689e10a7d0d1e0408029077e1dfc0a083450ed64b249934141810205041a3843c88e3527c4de443d80525ec21a3c75f08e105061a98029077e02041a3834b028256ec09d813f0ed61dfc24684bd0ec64c1c769843d005208f420391250b6513d612f826b1d5512f63b5875d1052037caea448d805212f4414848d1a1912f63b58763260e5c3211ed8ed130e0ba44db4141ab760d2c0408029077e0504016801b0056037c0a2823d274a164c3e38d0c82830d2c1a38029077e02043bf84bd09ea569c0a08b7289eb1dfc3b58ff7283e4fa4795932689c743fc2598e9c88cb0c54b50810908c912f601483bf274a020224cc0ed26b5123606f80d3308224dc18d448587d211ca040c081090a1114040858d087a020424c855104d215d221ec02913890aee4c382df136d020615d8499010200a41df843d0a021dac3d4850112fe11cc28c81a8887b14043b58347027e2094239850f2d21020615d8029077e02041a597cf087a5f3ca4185151f9d10f631682b903510206014840b2f5210f404082690ba510f601483bf31de10f2232c0ed046510f6bd4840b00520efc3b5834716761e5c30f843d31da255c120901d0b6510f62ce840bab764ad4045843d01020d4c06b8627104d0aee24c876b0576102c02f834508ca11cca1394070e261434b48446588161264232848c88171264bd482bb306600a4205848d08e620d412084bd137a41fc18a4359803a0d6225eca6f14e229d453986cf14ed1236014897f077d102e01483bf117a165c205876b08f9102e45e8597062a60cc9ef850f20de09044de924c8577126401483bf0ed60aec3cb84f5097a11941a2861f2f521dac21190e70cb61234b3681f90052174c271935f056a102a271c48d084659b40fc8029062a138c4db8ca30817102c53d8a6f174229ca271c3150dce5e745ca855f0a2a102a25ec2bb28d212f2246c4e30dba123436b8d34897b126415d84f50b3e020401483bf0f2e1dac2bb85d7097a07bc30f85d28baf0204014907f0ba6128c25080ed01b6008418d80b9007112f6014859f062a26f427180810052174c25184a101da036c0108c93016e12f22e9c4070b67020c47b459f8ed656ec41c82410cb611f42cec029062a26f45ca44e3891a138c5fc44f580520efc2fc82bb857613d42118b3b0aef00a4468456dacfa167227ac02909ea0efa15dc029077e0d2c2b685772b76507c25085af24f21d5c014907f05761e9c2cf86a10585167ec1d96a0857741fcadd876b0d420fe415d8bce8aef00a42bb83be8adb0d2c01483bf0ada15dea7b85718eb2391a2b6c3152b76507c41c84a1048216bc4de8bca8933126438486eb00520efc24c8bb10ed615b43cb85f92cb208441a283e928b115b601483bf09321c245d8927929be1d5c106834b13a61c2485f9795306600a43b583e90aba56941898469131a102e426840b1491156e3b58a8289eb5e141a94499976200a41df876b2cb20d2c4bf849888d311a453544998e0619942bb8609135e272c1554469909a293a22dc84d0ff910f695a81a88827305c89b440b94b62fc452a43ad8ed641721bfceef23950dee57e8b3f090e2c9a155c5310e6108a63ac86b682b745c42929176826b188430b406f9c5e28d438b87fe804b0094ab6802500de254a012c15b026a00941ca82290cc616dca26422980de08a41bf837a8453056c09a8789004a62ec1718029092e0aac67f98e504510aae012815b026a) (ReplayFast.packedGroup 6 0x45da2f3c98f0bcd1a7e14d8ecc8b6312c4280d1ab18d905668bc8c1b02b10f3e49083ce89eb02ac924437d89a602ac04542f982264182111ccf12155073e0ca86010db242aa078c199256e620a065d83322dd02ae0848103020e457c7c38ebf0156286c6a540ab839e45ec0838ebf21ca040c7c380f101a6373c05584a7019605448ba85011ff20be41118595247210bcc86805d0d4a1a7c76985b10ff90be675f9171046312cc8bc4223a2de05f625c917882a312ec8bc40cb836606bc118917720c245d425b84b1044645ba055c7cf0fb61f3498181cf22f6041c75f81031f0e00ec872810922be03c46e78151019606cc0d881ad035e45dc8b690ab20c205f4a3e8f65023e62741e19155015645cca8e84f3222a0df48b74223b14645c20a8c7d3103a1f3c3ed87cd100a041c75f90e502063e1c084915f01e203640a88ff90332088ca4881d1132e4454149841722aa556c0f3916d0786542c9cf90aa82a313d40e7917b020e040c7c390e50212457c07882f902a21bd43e787db25f63afc03284d524661bcc8aa8e01132e056c0ca861321551bd608481070de920de87d90aa90530a5c379915482a313d408381090ab2494cac38c1b0aba054217cc7cf0fb6041c75f81031f0e04248af9173105245c417c84c1183645bc27994851dae472414982970cea44549c3915485f345cc4149171039e45ec6e782f90066046c08e9034905313d48ba87cd1106073c8bd81071d7e01940818f8701224394084915f0a3e6294c4790a90b4a1a448b691770aba500a17cd1730fa620743e787db020e3afc87281031f0e04248af80d70aba1244b0693f115f242ac0c882f903125214a37990d22dd13d6078810902063e1c8728107046214047fc84f5098e1bd660d8a6a8a031f4c40e819903a513d68b881cf22f6041c75f806502063e1c084915f01ae13d432c815a89eb1f3444192fb09ea455428085a30cb245dc246892320c11406c5286f322e5073e0e791750a021bb632c91768a0314048b7810922be041c75f806502063e1c87285290366575c97d948b22f1073e280916f0212457c16681071d7e01940818f870076024487280f1096e326c3e681cf22ee14a40d988d4839f03c4084810702063e1c872850122de3afc01d84b71936073c3e787db22be20a485581951b4a265c05387e722e645541498ff900b61bd43768687267120a63e787db0f9a14048b7810922be0b340838ebf00ca040c7c3803b012243940788829215223548b681af20c2047c05584f322e6184cc4e818f0322265c41ac3d122a902ae05580a9052e0644ab191549053035c06c80d30a4e148c8b891730a8257323fed7cd0fad073e3ea884f0f9e1f6c97d915f059a3afc0328e75222a088c8e4938f05363fe42798191032a0bfc8b990ab039e0464aeb90fb0a5245da280c10922be0b340838ebf00ca040c7c3803b012243940788dcf0ffa45c4293882922ea12c464d87cd0f9e1f5485488d50fb6213c8b681b3035a06bc8bb90ab20c20df488a938f0536073c73a82fe86fb047c069944130621e241be85011f5920a63fe91710a4e04248af82cd020e3afc0818f8700760244078882914364b32414d0e5046306cc0d681af22ee42ac11890608ffb130406d842f24be48e438a98c48fc7363c3d44785804a02d4b7e47478efe1e142ff471f9fe6398412590028e3b0ef46de46ef8cfe1b3645887468c170ebcb12443f804a2ae4538843f073a00a456f455581f24ae227fc3f90f2e1d12275c6cd04290aee19482ba89cb3c94577441388263aca247c4431762578a21fca7107322a821fbc04d144648f21f7c61331910eee21584f30fc65d8405443558a5e448a197c78d0c1e0a2c1dd4317812a50ba188d419091e473c34c916e8307180c46540c796b2302a05ed16b004a0d544148317042a02f42a88018817b0d5405e9503051a43dc1fb8701018e1bcc197843f062245ac4148317042a1ccc147962308221f441f7818331fa051c6908ff487df36fc3d4860d2d4a0fa48a19819247e53347b0418387860d5c1f78182887f3e3482686ee87df0b6429483f50f56607a0c1c2d907860d5c6e487a90c1a5a9482d81bb07de21cc43a81830a4e452c27f923e83070b64197871d03061a44c738837141902f61889503018e1bcc8b5835510520c5c10a870121ee0fdcb11802501b603ac29a84e509d61b6400c87fd01790c460638355065e3e3487b83f702f214ac7e3418385b21c7c38e87ab0d22452c41b8699223d031e1aa832f1f1a43dc1fb80c702f2060c3938fc683070d54063870119bd031ea81828f065e0d545c9883722d620a418b82150e0243dc1fb9623078600941ab81830ea21d5c37880c70f520e4c14096a50b46180480389ed0c16051c00c87d11a423fa47fa8ff107ea233c9314183865e0d543808f8d21ee0fdc37b87270622060c7e3431186aa2e4c1fb831106aa0fdca8190f7065e0a3c41b96a507261d3c18b88290e0245acb118025017b0854c7e83e9003202f2188c31108410c5e1aa882922d64d941aa916b105210fc84f90f70c1a0c5c06d855509dd0c5e1aa909f21ee18348b58829087e0cbc7c6831701d6154427743178cca0c5c30f4829aa060a3c1978f8d21ee00a4c5e83af05c6517c08c8bf2904f08546e587d196e21f44505979b18151ff63b382150ed2))) (q (ReplayFast.packedGroup 6 0x42bc2bd916f085245d425487f10d49052e02380ab0296054c7c39705029e418408b8159a0fe2f520a7c14b015245d408a916f095216a40a7854b15e1053e054814f029602ac02381531f0e5c14389847f1b9e48f42ea4153829602a48ba811522de12a423f80470a96054c83085a915e21754322864d0db243940ac90aa82a7052c08a80a10c56054c382851a829702a48ba811522de12a402380ab0cf23e1c0a5917309e606d4830938b1d7e369463685b10f9a169443b9177199a43940e481ce836b052c8b980ab008e19e47c3811522de02a48ba84a90b521404360414b8156011c33c8f8708fe02a48ba815320c216a40a5815b21ca056485c90aa82b32d8c2484153815245d408a916f0952011c9c58ebf18da1f344418c0522ee6274188414b808e02a48ba811522de12a42d494191112496c43d88bb045617a48558b9f023243ecac19177037a18f43008bb10736063208ac1530c4204548b88159246645ca08ac1530c56165c3d3805d008e10bc08a847b145e5fdc8bc80230295056605586c1008e02ac0a985171f0e02a48ba85b10b4a195c8bb4153815245d4023815922e22e147c3815322e648d475f87fd0b61054e0ac9171015245d491a8ebf096202a491a8ebf086213f404f8047170a3e1c0ac917100ba45d463687cd0fa64b4440e887b02a615ec23d96590296045c08c9061215616a4115414b9e66052a0a9c0a922ea011cc8885e320c2169408b815322ed056608a80a9008e643426090b72516163c0ac855108d621d20acc4c10a5a017405585ef213e157a0a9d0fb051a42aa08ac047022a046e5c28f86822b10bc260811720c2046485581b5021602a48ba853902a64b6c40d828c8153011c6e780a904060ac408a916f00ba1654217928b276661cc08d862b0e1e1384a2b8663224d045612780ab26963afc1018f87007603cc32d865921ca45dc0d9815922e6148421584f3056642ac08a93f105ea22a444c42f5882245cc0238dcf09ba180436c81c322da105c8af94330c9d04560798114856706541dd41598cb245dc05482b1049e02ac023934b1d7e494c2dd8b89028e00a40ac917b0a5205f432c917721ca06cc158824f0156011c9a58ebf04063e1c01d80f30122019403d8a4f150229ac56c87cd014a0bd446a8aed22be0b143c741599d7e00340ac42b1898e02a2127c0ab0152373c29684c70466439a101c0ab008e373cb8286790e26439a054c0a9040645bc0238b851f0e165402e865922ee439432d846f2186051427e90ab1f6e45cc0ca860314ad080e872865922ee06cc055934b1d7e03e40ad80a922e201ac256804100f61f343e992fb1106123440e941920c24fc42d18575127a45b497683e715f902a68b880ab26963afc2fe84cd0cb2155c872916f02b645e407c948117621ae2023c0a922de011c7c390e5033a42ac0d6819104063afc07c84828407011c7c38055015650d40238f8700aa02ac8b8945d015245bc2148bc322ea01ac0238f8721ca067485581ad012601540c880ab1b9e02ec1018a230566559491e911522aa45dc02581e1180a22143df88eb05f1080e1498dcf22be03f40e9881b25d620846029177057248f488a82b1009645548bc824f03c2080a054c0471f0e43940ce90ab035a01540c880ab0a2220a4054858ba46a3afa054d1711b9e03e40e9881b103a4bec05491150b16096c258915f22ea288c87340a9a76a14446e78e89055a0ae48af915502b6338a023c6f5215643943748ebf008e45bc02e8dcf015245d42ca84cd21ce143c38184728153026c0798191015602a44149171096231b43e787d30fb620740e9989f036245dc8b6852f130a3ce48aa899722bd20a6260852d0bde5f8c2af40a9807603cc6e784f10a1e02a491e87df22ee2074c4f46f5814218b44b646e9808e123e91a916e808f011c07a90e4808f011c8ba848f20c22f0c0c88ebf21ca045444f448f808e45d40c880ab022e4cc48bb88eb1d7e43940d9848383a60456454881a808f02ac08a9061008e123c188d0ab096e31b43e9881d051b12448724047822a418408b8443032202ac6e781c121ca120c8b884a9008e13cc8b98fbf11d63afc3f48c6d22ee1f343e9923d0c26220c40e840903a60a3437480cd2de20c442d1940e808f011c05588bf091f23ac75f4483a1ca045483080470322120c27880a90fbe20740e981b3036245dc8b685c70ae9120e87280470322120c05487d90fbe21dc40e81d3019a06cc8bb95cd227245ca241c4f30dea45ca08ac5d9022a168c2d49171008e064424184f1091d120e02381910906123e05488cf0fbd120e0238443032213cc8b99063247e494c75f90e529de129c2ab84830f72123a08ac5d911e6011c0c888d111121f7c41480a922e213c42799173247e180437a90ab036a045237ad23f0a5a06440558dcf2b9a45dc87289c30fd21bd42af48d18322233e40e889f21c920a621484a9008e1224c5280cd0a4e45cc8bd90e5267e0a4c006882922bd22fe63680f3288501fe75f807f18da306c12492f31f0d1ff62d187fc91733afc27ac04f09e9118623093de91534bec443d33d22f121d64ba917890e70c849378d909093550464d4839a48e418229cc5a30b4e127429c91768ffb16942d4917724f64182360d34b1d7d1ae635c86c1166d1ae635d86b88deb132475f46a5a072) (q (ReplayFast.packedGroup 6 0x152c27e8e5b22de12dc2bf8aee80f318d48ba80471ff23afc01e814500f21f343e9888325a2232443d98ad20c2054c8b784b70afe30142f185eb22e2168c91f91790c1e544cba08e3a82a745d475f80472466535c0a985570e021824332847282a748cc3008635013e011c7fc803d0156172c8bc84c122e2056c2d290710c7a45ec0df93a322d9051675f80470156086c91994d702de172c60d824909820c748b88f8702a60514855421ba2ea011c7fc803d22de3af425b857f00f61f343e9888310f630142f185eb22e2168c21b93e90aae45e45d886db17bd05be2ab87010c1211cc3418248825f46ac03d40138026162a036c50d0c5211ca009c023008e3fe402180ab01e622fc636890d09e21f343e787d3052621ac44192d1100a4aa440e82e722be004c855810f2bfa04bc2bd833918f6086c03681550e7a0c640d5841103a24392036c685008e3fe408780ab312e557416d83c30dee3efc0d5816e8027457c149805f0046011c7fc829f00da45ecc4b85ef22e2077c21380131286358a036c0ab0e7a0c64208806d21c90a7e8af829300be07e40238ff904ea4ce4aae81e72a160b6c3428683078645b479b917705f204bc14f883f10aa5b6435a83f520c20bd48bd42f9808e3fe4085810d1ed2418437b82f583820552173c29300be011c7fc8043052e4554994933903ce0ce4c1586850d0604bc173810b1ed21bda177c431123a48fa159c4c324a50ac60238ff90b4616ec7729060851b0a3428380ab218a011cb3080590a0e10c423d8dcf0156141cabb87111b324312146c50700b210c4a834125899a168c0238ff904f2049484a85bb22ee41840de910124b61f4c63684d11d7d09e627e807321c908c634a9178824b08c425384310a66497ca759253008e02ac6e784fd1db219ac09285cb2e620d82118c231094e13f4a7592530cd648fc99594f308e61e9ca704231894e494c91986133095073e0d780471ff203d407840a9808e3fe428182791f0e1f743ef87db012203d496d881d092242ac05494b120c641842d19882815319648b8806b008e3fe4055917702b606cc05487e522020b1483081c11f7d01ce8b8852b0156373c0e780731d7e134c32c855f22ee054c7c3804d017639bc9fb4073839e45c40238ff9015601d407c82310f9a1f4c441881d00e606440cc8f8731322e14b10861322de568c8bb815b0852123424490610b460704a3e95131f7e0a24b7840738cb201cc8bb423181f2011c7fc803d22e208c403d41cfa2e2011c7fc90ab021e064c0d6828d1d7e00f407c82b11036206497d880700f605c40e795a2856345c41468ebf01f2011c7fc90ab035a4f3a146d0ab008e02ac32c91770cb605147c3804d034602e2101c0471ff2064c087917504064f5475f805322dd09e60238ff909e2140c7818f86849f02ac7df852b008e3fe4404939f049e457c7a282df0789093e0d680fd03a508ae17082ed22be05648b640538862014c26789408407011c7fc81b501f2627c3f3917722de628c91991710c0212c467841b5835a011c7fc810f20c206d475f80f916ca1f9c404916f02e2073e3009232836b011c8308ff9021e48d48b793d50fde4b4476d822b22e2168c831415981fa4dea0a9d0e50122149403580471ff202ac0d980f503324ae40e982c510363efc96d81c120c216ac8804145808e3fe402180910a4a01ac08781b9032e439407a8491267e4ae440c8293058a201c0b8939f0c020f0c13c9821147a455208ec0471ff2043c29285a511961804919916f022b3014b9e93d48153168c2d5983120c101fe0238ff90392071483090e52156064c44f4047823a45c408a916f0152011c6e7852d02b2051431490af0b321d643b0906d10763afc253804100fd05160a29061022e04548b780a922ea011c9c58ebf096e054a0acc11d22e214b40a29061022e04548b780a922ea011c6e787d310f605640da849d24be168c85785c327163afc25b85e922f2008c30787d701ce2ec41248bc6836b011c0548115023a45c421c94f70042051441c41598f9e1f1408e9171022a45bc05480470156129c264854b0aae3afc33c9179248a01047c38159084e10dc249917309e634142294159823a45c48bc8023015249142a584c9028a418408b811522de011c6e781590ec21d6c3af87d7222a09243458b9f0cee2fd20acc11d22e202ac023854b0cf23e1c8bc80230fa62074296814520c2439424890ab28fa05642e384bd28961e1c8a94159828a418408b81c11faa02a432e4145823a45c408a916f015245d402380ab028a00cc08c90ab02b213d475f804100fe1f343e992d1103a08ac29c854b0cf243942488f8682b304548b780a922ea053e25a9178828b04548b780a922ea02ac0a284a7096e61ec75f4145829e42ac45c90e5022a45bc05480470156052c3e9881d09223e1c04c80552e0a19e40a281430ad60bbc6394153808e02ac6368f872e0a056433c414f82a645dc05491750b4e04748b8811522de011c05590e5036a3afc020814b10921f4c43d85e30af6053c0a2818d09d2016c5cf41b5809e50d20a9c1150152011c4d492f529ee053e0a3814500b649620a5c0411935047608a916f015245d402384a9029615ec3148599023a053c83085a9322222dc44192d1091a62941159177106e45ca0a7c14b0c5204540548599023a) (ReplayFast.packedGroup 6 0x27da008d1771b9e03d407e8f8707ee457a006d177001245ec29e801322da06c40299173012e011c7fc80ab0fca23543ed8817001a3e1c04c8011032642ac0e280ef05c24dd48af40118362014c8b98097257100360d880471ff20664a48815903a20a4c8af841100190026009916d0362014c8b98097008e3fe416c800922de00447c3804301ea02a42c580cb80ca03c2054c0471ff200447c3819901ea00248b7801322da0b640d886ed22ea45dc0299173012e129c0548ebf00ca12c4976917116ca4fbc83040a9894e00240654011801245bc3769175002203fc0548ebe81ff016405584b122e22e1428888288023004c8b682d90362014c8b98097008e3fe40088ebf00ca00f407c80f1a53e326a008c00922de45dc0558dcf0a5e4ed4267823324790026009916d05b206c4376917500a645cc04b80471ff2110c2bf80c51d7e0044033800900d641848b8804d1f0e02a407884f127ee337426489f681e3014c8b9842b008e3fe4024845110f221fc43b87f509ba04c4300819103265a94855404d89e6395a008c05322e6025c3769175002645b40d882d9018a3afc0238ff9002202a47c380f509e6436c3f2401180a645cc04b86ed22ea004c8b681b105b2031475f80471ff215fc2219177002203d407e8f8722be0134511917901e221e4441861b22e213249218657222a1a3c2d08a1881e3014c8b9842b008e3fe42bf804908aa114433b84f1063a4452008c05322e6025c0d882d9018a3afc21580471ff215fc02492ed0fca528c3f9887d25e2205c22884f109e63e1c02693f701fe0644149815927aa457c00895650b8a4552062c065096e03e494f814a80271bb48ba917700a645cc0238ff90156072c2978f4122aa004c8b780490afe10ac0628ebf00ca12dc07c814b0f9a1f3c97d88770f8a11442798f8701323cec8bd83172b5606b40d78601215641840c7811f22ae5102062c0471ff21bb48ba801322de15fc8bb805322e602ac062917b249e3cec7c3809b09e6395c08790aa818b011c7fc801322de01248bb81cb015614bc7a091550dda014c8b982d3018a3ce404d8099215606845bb8f87123213cc96940c5a2be455416980530e2a45d48b79179096a1cd40629171099225bc57c40c58c361a4cb7340138b161bb48ba815101f2011c7fc803d22ee072c055852f1e82326c3e787db018a3e1c0cc80a72686004c8bc40c58f9e4aa43e6930325f603e40238ff9007a01940e580ab0a5e3d048aa83df01324ed45c28f3b06aa3ce4149819122f60b148af85c5062e09fca8b8011035a4f72054c4a72b8d021697290a9108d01fe07a80f91f0e01ceae38ebe80c701fc5b3405380a6018c2638085212a45da031c0c51f0e43940238ff90332018c8b7804900a601cc27880a91d7e568c45f4085a1ca06cc0628f87008e3fe407a8053010a168c2dd80f120c10316062850b0a12373c3d440c5a1ca014c2958073086e131c0b794ea810b014c26b9253010a054a03cd0df0b56200c446941880c7014c0318f87024a0acc13c406380a601640558507017255dc218862d04c240f2029c04700a63e1c03c804d023a018c8b78507098a0bba031c15b0322047421b8533018a42ac03191770372011c7fc810f00a63e1c8ba93d50fde20140b886010a0613ba0adc0531f0e01e402680ab02b504760298f8700f20134055811d02b7140c05c411d80c645dc8ba91710b4a056c0238ff9018a42ac08780531f0e064408a916f051a141c465860122f236dc34a86b1164101e60319177018a42ac0298f8722ea135c75f807901f6457c28181bf063a45c425881b5032204720dac5a5008e3fe45c28b9f22de15fc2f38c0480c7018c02985031f0d05fe1008b8e80c7011c7fc817f22de14d406290ab00a63e1c8ba8063004201342778ebf0c0212dc67890e480c705fc8b780531f0e02ac05c819121ca011c7fc9175018a42ac08793d50fe6018c0e481b482ff014c7c380ab1b9e55dc179847c818b014c7c384d70156373c281820322ee03140c893f71d7e01e407c90e4818b086c30a8dcf0156014c7c3820322ee140c8ba80c51aca4fdc5c290e51d7e1fa48b740c58436183402394d70156014c7c3850322ea3fe47df80c52c422e14b62916f173e15fca738b7a818b086c6e780ab00a63e1c10191770a0645d404f84d702fe43940d980c503ba3afc07c807883bb0b1402680ff006e0a4c14281dd19f6455413e97bd045503160238ff9084e10c421b916f22e215fc25485a50189086e6e780ab00a63e1c10191770a0614ac8ba80471ff2576c91f84ef22de45c4213857f09521fc2101c50307de008405d87072479014e8ba80471ff2028402190e501ea06640299177040642ac309923322de15fc888900520c1080e872805322ee011c7fc819922ea043c0d681b50392018c3f993d5040645bc40c9233100e24c2031c81b049d014e26b821b008e3fe402191750156373c07a81b30332502c0e984f100a6206c8b792eb180a45c4264806284373afc079807880c710dc299925f29d6494c91f855f1db219ac031984b0c8a18843b183d3199e173a0dfd0e5086e14cc07c80f51d7e3e1c264923702df467c92f8e3e810b02ac263925321ca03e407a8ebf1f0e01340424153898e132403cc07922e505160238ff90382088c8724079a2ea011c7fc8ebf00f2))))) (q (q (q (ReplayFast.packedGroup 6 0x26caa18611023e1dfc251875b01de05e409281a9178603c43dd8faf0a1e16ca078c3950b3a009439f80f10486306c535834511ed04961ca95c7033a14541a7855f0e7e0332035c1a50f96040c035411f8eca18b420684072f3a05e43d48461204904760e5846c822b009408a411b872a107c21282df2b3a03fc316802502123d8c07790a32436070c0d29091056e157c3d080252b1604567748aab13f62b0a07fc0ff004a03ac07680e11e5e00a47748549321218b407f839501d6109407680e129ce218207fc0ff0a9203b406d8025072a16743cd877f0636090c60d8b94821f261c1578703267103fe07680e101d63cbc06d808a819b00941ca8243019903c6bae971308e5033660d97d0819720f453540b58f1a009405a839e81931d941f440c596fe121c5ba40c39fe240041258e5e81570c9c1a940a981f6545c01f935480ff0c1c15d407bae3209da03cc1d52dc5019e85f912080c756bcb1d891500be4f92024d5af09862452023c0470f6a0122029ca8b154a07ec5394049808e32fc1e08048809b18ac3168b9e80935cac0248917042a4502024d113008f0c5417d82150fa25cacc234017802e011c790825d22a1011e135825f1d71005e8de8eeb04ca44fa009c4251876107a008c009316a4782006d037240e42248fd920d221e3eac0de804c8013439400481b300a645cc0238ff9001a45bc02480130022005c25384d3098e3afc8b880f900f64bec2e04017801a45bc00481b300a645cc0238ff9002e01347c340178022003400b917100c65024ad140178022004c0299173001214840d980970156373c03c85bb0562418492d8067002e0342031c013008e3fe4006916f009200240d9805322e601fc2e092eb25f601ecc5280631d7d01e69f480210a5a01ce03596810a5a01ac6cc80b880d7145411994e2809b13cc778401781f201ca008c01300a645cc006916f001214840d98097008e3fe48ba80c51d7e005c855804d0022070408f80090c6a3f5432e404d80a645cc04b800d22de002429081b30026031475f80471ff215fc21584a709921fc48b84017821e064c30193d52b1e2fb2009c0090156005c2d180131d7e01340318c4122e1018e00485a506fa45d2026c4c909a645c42d291748027030c16280471ff200348b7804900a645cc0048521002601ac253807b0f9a01e48b89481091a4184031804d22f2457c01181550d2901e625380471ff202ac263852d22ea45e4c56802320c20134077406b801a45bc0be800d00ea01e400b85a3008e45bc004806b22e214b49f484a30872547c3a3951f0f3617fa035c0471ff20124061807b0f9a0b1402991730a4211fca40848d0d224184031915f04621cf4155404d80a645cc0e098b70289005e06180471ff200348b7804900a645cc0269061002e3afc0358079015245c4ad1812e815316ec0be8af080f33afc8b780471ff245d42bf84b71d7a2bba035c0471ff200348b7804900a645cc0048521094e01ec3e687d3110621eca0c9171098e54ac8ba401780a645cc006916f085600240238ff9002e129c26484d322e23ac48ba4017809a4184004863500a6011c7fc80170216043c85581c100d6063ca3e97d902c5005e026906100c6457c92191150192030c006916f001206cc0299173008e3fe4055807922aa346416981e122da45ec00b93a3103a026c04c8f5703a501e6026906100c6457c162800d22de00240299173008e3fe404e807922f60b648b681c711fa45c4054811522ea50247c384f322f23c0ca4d861a8153011c7fc819103321f247c3407980a645cc0048521008e3fe40aa81c12156064c0c1406381560b2c16382cd22da45548bd809d27450136006916f008e3fe4004988300263afc0e78f872b8e011c7fc810d00a645cc29084a7099201e48b84013a4b61f4c061800d110e45ba006c009008e3fe4006806320c20134c4192db1036004c061889e802700240319061009a011c7fc810d0026129c02991730a4206cc04b92d921f203e48af808d1d7d01362d185ab0099018e00992351d7e018c8bc406b813602ac16280ef0a6245ec16c82d3106a45b2031c4bb096645d48b885bb32190136c869170802700342c580090366011c7fc803d19364bf4b06400d808e3fe40c88199023500260299173008e3fe48bb86ed22ea002428f9171001a004c75f803d19361f34968804d22de13049f7842f20c214e4c41404da2ee1bb402991730012148c8bd800d22ea011c7fc80131d7e00f464d87d3103a1f3c3e287cd2606033428e80ab0afe10ac22884f109e613647c38cf1013242ac0e28b6701de05548aa822b22be0644a8b96c52229004e8bb86ed00a645cc004851f22e200348ba80471ff2132491a916f0afe00440e485c727f64fa43cf80332bbe45e466b860f02d100460238ff922ea15fc029917320c20434ae3804d1f0d00368ba81511d7e48d40a7916e80131bb48ba800902a23afc24786ed22ea053c004c00922f6004c8b681b122ee014c8b98097008e3fe4055800d1d7e00f407c8c9b01961f4c68c881d00c50036004917b002645b4376917522ee014c8b980471ff202ac008806b001a0b2c68c915f16ce4dfc0e291152156043c0c9923522f245bc33b842b27aa115444087f680d71bb48bb806b22e2019c83085c722ea011c7fc98a309924fa48b795df0afe) (q (ReplayFast.packedGroup 6 0x59643b38d992556155c014866513a61a1c7e286291b4255cc23441358bb2052c1aa81c30cba18a46d087231441035609787090e8255b42ae838303561994343965913a6155c7e280cb19aa128c84f862d0c4218a432d86570a2e608c0a780d5026a05440a2414b829612ec25891e882a30d2c6d04145905a3a1209ad2790f0602046d089f1128e27fa06ad659270255cc38486650d0e49a479196a5031a258406a8135010236844f88a3110de024453f84e5146a116c8fe83e526de2a8a09ac6650e121a1c934818d01aa3c8c4b096a52e5e19d439981e9105a0d5cc068a3120f6183c09a8f1b1d9205120a7c12f0aae1c243328687213e18a4b9792692992188479198230cb618b44e98fc501961d9c922814f2d4a06344b080d51a6e1e2c90a8388829f1c24097855d213e196c3328cd50aae4914343862d0a2e18a47e280cb0946053c012808730fa20b45bb8ef323be47442598a4e829f04bc38486650d0e427c31098230aba18b428b89a30cb633542ab92450c523c8c32b87412ada0e0c0d58fc50196128c909859d010e20b48ba91dd23be47448d492e71de5052e2578f00828b47f4202413598562e0467b80a51e9a39047d283a31f1104c62e9824b0bad04be30f873d135d032e384866519aa032c09796a909dd04be3b389c28197032c098866501aa4d92092c3fb0841032e33287090d0e199438486890aae19940928645215a15bc0654125825e1c9c33289d303f20494384855712ba5f8c098956d0ece3c8c14882872aba46c415690e731fa157491a923d24d23684a6480ef0baa0634ad492d506c904c60989227041a187cc0541318cca3224c1682090ece55b4194866504220eac2db87090d0e155c098895d2c8a53c487392d482631c24ac586210dd65a9433286290ece1a1c934895d0312071487385d4825f1c042e49896824b60e47e2411f967a2fa42438bcc823746e48c99085221647a4b3b8f10821f287c5cd8b8b04022eb207fce6317ee30d40fd8c6880a721b402940f18f662ce2066c75507b503061e0838a804f00941ca80cd004e2b0caa187a1248a18443cd877f158a2ae455985d9156e1d643ab876d157e121c06085ad0f6218d431b8ac11576032c55e86bd111d032e31086170e1252fca7040c1888611342248abd2c262ad2013c0cb004e030453087b10aa22972060c0cb004e0e540668a5f0f42293c3cd877f14b6550c52a84870eda1d5c3ac861114a649142ec8a6114a25cd422488af0f6216b446e8a5d0c6a18dc6768a5701e22962013c395004e0304aa187a1248a18443cd877f0bb21d643ab876d01fe2bb45838b0d16022bfc087811b088658ac2f6411b95da121c57f87b10b5a2c2431a86370e122c0ca708134821f2c1435e891081ff1cec060c027019a2c2c315811501fe1ec40608b40804f009c08780cd072a1674b128b410f6203fa087c027021e0e54b1292450cb627a403d410f804e043c1ca879b0eb249143bf86110f42550c1df865b0cb2046c4338b38823713c413487bb08e6047c2af852b0c2e046c31b8125090e1ec43f591f0824b2c5459984490c3a47e208fc02501b2041c08482432ab248c208dcb1d16562c4459686cf1651043e1ca92450e2203f632d93de804f13c40668395004e2a44aa187a1248a18443cd877f15262a1c54085d9150a1d643ab876d151a5cd42438449115e16b43d888dd0c6a18dc5478ced15122a2c078c6210e12538430b4027814a13c4066839501fe1ec43d9810f004e29e453495430f4249143088a7100521764537927d14c9009e07f87b30f6213c406680cb072a0e6408d859d1556258c5a08029004e1d8419592f901e2243c59b8b19089e03f4773842481fb03f47d183491f0503f61ca825704da3dcc9f58e34804f00a40658025072a0d341a796cf27d6509407e8f4f06ba009a08dc4f1019600941ca95430f4218443cd877f087e047c0148ae5107a046c56e411f89e22a9c54f8a9b0237121c22486cb2c423e9cbca8fa2821f0334065839503f2046c1cc81fd021e1e6c3ab9629154a60b4554411b83f229e453b8a690c221e6cb1086430eae29940a3886d305a3fb4000410f819a0e542ce8aab12c600a41a68b370ebe0cac196922c81ff033453d839d07322d141ca87a1155a00a457540fd804a0e5408b93ad28822e62078c025072a4c54771841c819b00946fb40cb804a0e5408d859d0f42032c0c8811b0b3a550c1ca87a10f361dfc07f92450cb2128c06682c5004a03a40b380d901e24e04087971901b24e0401280e902ce16743b2843f01fa2b9455f839d14e903f681482c50c5a064436186cb0d7a047c53d848701fa44247879083035e03e409290f10e364644175920281fb1b2c162863b0c72049474f92b901fa3b8417082dd13ad049645a855509c616047b7411f92be24b44a887090dd5043e8148025023e04941ce843f14f629d4492810e824b40a44998ac51572043c55f411fa0522bac56f893915ca043e2438e8f2402442c73d86390aa901ee012807a81e3046c2ce8025072a1e6c3ad834d00f5033601280ff023616741ca95430f424914308879b023e1dfc251875b0eb21964316969100d6026c07880d70212041c2ae9027019a090c3dd811902760d3460d810f08120d14be4940d11ed03c6012862d01fe0e5408d859d0f4249143cd969100d6) (ReplayFast.packedGroup 6 0x8404486310b5e032c23942858d225d7457884a10c5a427c9b895cf0b5e11ccb7b8c0884ff49141da80a284fb089c1cc800884f73b1c34b84b70962461a13cc989093905363da814c84ef62ec631414d8f5e177a038c071029a09741288fe283730ec4b6981b884db1cdc53b4257937a08aa127c9bd048d092e106834c83c7017c9f0419780be33fa089c3212d85010e01291df0b46026c04e809921aa46947d48043210e0dd41b8919523da078c08983912065044e01291df0b46010c843836d013a46941ba8371059e026cbf080991f5200ac016835702264d0440786310ace56fc2cc868320f9044e8ca914f17fe4ceca8e404381323ea404e91a501364354015802523be0d5cae881130ff64bc440380432066065c1b791ed2fc250b4168951d032249448a7419781364354ae88801254e1fec978809d234a00b48ca92a317fe23b41498e9280870d5c04d90d52ba2200495387fb0226027c90280991f5202748d2802523be065c0218e832fc20dbc8ca91d32b9610b4215869123fe48e48fb40af849602bc56387b315ad02be1158ad70f622b4c2ab824f159e095c56886bf02de00a405180af03fe2b2ca7d93a711c22b3442d90b716f20ecc5574257849e2b3c9ce977f014602bc0b7954303fe2b2c36b93a7159902be0578acf049f032c56987b115ad02be057824b95aa1ebc56b40af81462b5c3d98ac70bf223ec9d28aaf15a208ac3308b7903fe1afc7a1407b8e0205bc03d9543150e02bc54682690d7a121c1158675067207fc10a914c815f01ec0138765067205bc3bf93a51c8e1764542886d2b7236646cb407b867202bc1ca962500f502be3b280af1cde18a433a83ed0bf20ce411840af8eca39bc115867502de02bc1278473268e1c3419c86d7239a199c9ef865b24f102be0b7822b0dae07fc3b2870d1d3219d419c847d27da02bc9a3824b04aa222c5654255825a08d2125c88b149508d60ff834304f61b3442c416f927e26b457d8765046a2bd457e87b10f662be456c870100523664051816f150211f411693ed138602bc3e38aef09ca224457990b1159105be11a8afd0f662b6401480a315ea26b457d82012a86092c559823515fa1ecc56c802901461ec457c8701135a2bec3b28d9915ea05bc57b82550c5217e42a88ba50ac2278c1154255935a2bec11a8afd0f622be40b78af715e21ecc56c80290146092c55983210e021d946cc8af515de13942b1877a84972bf43d98ad9135a588c57d423581965ea2118c571174908aea2a82550bb249e4118824b046a29cc115899b14de091c051876d0efe1e043c18a7514e2299c3308563074108c612a85d9046a29cc53d87b124f229dc3bf8a750d7a155c535422ba49a51543b482550bb2092c53693a514ea08ac31894ec8457091c11a8a73046208aa12ad45504ae04ac123825512fe374a12bd455004e092c11a8a7304ae266c53785891166216c12380a3067a299cb11898c84af095c4bf945484af48bc53c824b048e09540a382570462493212bc247028e08d44828a4314da028c5398a6300a641ac0528f810bee1654535844b17b109569178a790eca29ec3d88f2714ed092e1258a7a849f1c4c9f6424ba45e29e43b287b107d229da123d24d212e091a124d5430d8906fe0df915c848f51549268247046a26341da879b2c4a50aa123c24700522632123c247245e29e41da898c848f51542fb9244846b29ec065923084631c344e8422b8e02274433a805314c613c40518a6f1336374cb60853e845308d433185b684470e5c43940a984ba02a210dc3990a6d084e39f8464842308b42f0420381be2ff2002c103000907de33790dc83d31e1467340038e5a000a0f0c0912579077608b8f34809f013c5fd41d5894e1b1a0e9c66b1139074625381f6839f0ed43d08028837f0ec4bbf81b9aa8602020c0c5f90f2e032c0c041b58e561174948871130d2018a0d7c6330ca63c0412a9184835b00fc49d824683334e0c28293e0830317e4bcb852f0c5a1d943d4806b030205e49b185cd0a1e5c3a0b5c6d7274d02b605697c5025605ac7454193893228220c6c2e331760c9c1d798bd0ed62f4479681e50451062622586d703fe59bc5bc41839b32288c210417d8c4615a42cc87692136191c28783f90e8905c6344804682d3357c0adce17095a38320acd01f0b09032669080e71fdd028e8ce80a32c6e032455540a382b22a7c5568a9d01962a940ad8aa701462a840b48557153505a6b4696ab19d905660b48a9d0aae05620b7c7250dfd05a6b1b83ed1555056654d8aad09e2032c3148aa502b658dc5538aab0eee198467686bd0b9a235c550815911c6121c47d869d152a089c532415bac6e2aac3bf96d302b2588c20740a3954a58dc5558799153633b446f88a511ae217454f844f0eca24bc85b85f3072a29943d98a9925062a5419a8a9729da18b40578a47014629f20accbb31559054e05e828a82a300b400d898b0425053e56e87b3163505161268e34826b3e0c7c5824b1c8904be98c889e823f047c9489456823f515c91c843b0d19032e2bc87090cca032cc13922681ab0cdc08f89ce818b2d440628f18819704bc2ab8fc50196199466a84a32ada1c243b396590d0e274c3a0855d070603540148d992556427c31086290cae10846d093810386196c0a2935707be04d20a2c12f0e12))) (q (ReplayFast.packedGroup 6 0x30c3b2800d248a1cec00b86292f2e071402783f90842067409e93cd2b3a09fc115800f0b460ed4941818126c604740be94ef05d20d7c08840c38eca005c3148640809f005c314800d0e763af49448261208d005e006873b0456003c2d19245076a4a0c3b280172b3a18b4bcb9371053e4f3402794830346040c0e280ef0abe4e94065830904de543c2758412809f4914006816f002e18b400785a326e21cec1da96b130e64fa42d74017a74a003400785a304d249141da800d0e76003c1ca9283002e1ffc051816f160e2afc58a83210892176cacd4017801a1cec115800f250605bc02784870d965cbc00b82410749013e00684450b5e05ba00bcab527422ada006c04f0cae013c3d380c329be4a0c00785a3248a005c21e92b500ea0ed4314862d028e1884bbf873b04560e5407280e901ae090c35392490042155c26482ab30420a4413881311fde1ffc03786bf001904c61f8824d1ffe16942e940e5a4f21d5c02787a7002e188439d85570a8a1564924801b00423cbcc10872e8187005c2ac9348802f013c32b80e5009e18a431687a72efe08ac92292830aae15142ac8017083613b200bd245076a051c39d822b001e168c9418411084220bc9208131094a259c00b802100de02e471880c300021eac16c81b10a5225940f04131884249049419245105e0ed40a3873b0456003c2d180170266537c26a806f02624e240b241319f6204c42d585a51f71039639d804f01ca108431081090f4e5dfc2ab8545082a49042a286fa8267051c8cb87ff1cbe466480040e5a48a5dfc941966d03f20ed402786290c5a051c3d3822b001e168c1ca841107be106c73681510146195c2ab85450ab207bc7b193d3015e4c2497b832310a240bc43283c704ea40b47e89291094a29042fa881f043a40a429281e0809f5dfc39d800f0b4649141da8133009e0394146865d001e168c0999245076a039410a93df056a10840e593632efe4a0cb3687650e760ae4027822b279253ba072c04f02660abc0ec8559001e168c2ab9283248a0a7cbbf873b04561d9493c93c10eb203942cd846704de104c088841b030619e2088c967022204d40a28e3304b23dca0a2c26502890396941800f0b460a7c39d847b269a0164072404f826607642ac9283248a003c2d1829f2efe08ac1da83950eca01d495a804f269225fca41847d00a609c2099c559026648d49a48ce88267003c2d182af2efe1d949e081332cb1005e1ee882f002d0abe0ec855900424924157845909a90abe2ac924500424924941977f006a09040ec800f0b46155c14f822b076a1d9442084130f52288c15784572d620392158c24d31b90abe01085592492076426a40e5a90608ac0079245076a03943c88fb081cb028c0ff80e483b3003c2d193cd0aae4a0c922977f094e08ac1da876508220ac415784c9321a00cc01084391eb257841598841137a259c20d87a92482288c1ee948300de0004718871f01ea06c40ec881b25f61954727824d1c990ace00785a3321a0ac492283b504c24a4467442b1aefe003c2d1854509490abe12180ed315d09c67d893130ffe3fbc1138270853f63fc32e42918f2240c210ed1970ffe40c20edd8ed105e0af20ddc14702274ad42c940b7828e54e4be394a080e3242cba7400f84564e9492283b50146076c922821d076a02dc10a81bb120a01c41488113094e0e549418a55001e04b44938b0f08ce15b20edc29f250649141ca83b50522087405b81f91572044c253821503b6215c4728b1f001e2f8c478429f85222c8205bc21d016e01c41488113037649141da839525060a7a138c6bf04e10a7e25380a314aa2c845808b1f001e1afc5e98bc9150d08760658291077d02de2a5811280e3044c0dd9283256a08740389213048259b4121882f003e036405b421da4f22f143ab84632c421c444be4071837601c4955924505224a0c08984a7076a0e542a6800f96422c7c35f800e80e3491408981bb076a01c414f821d00aa16fa14fc291037649141da9283028e028c55c8a5516422c7c587822703fe04b47f14071a56a06ec038805908e101c692292b50522044c0dd83b50d4201c49e0400f81462ae45908b1f001e2c8a038c0212bbe527c869807085231e64089428583fe07ec60f427b81461e74057411392d6044a0f7c1032d8a144c9ef40b7816e4e5405c411996aa17ec4a3411384d24a0c922839515722c843be83b50146089c148811303de2bc408c844504f507be1ef8ab9242607bc59383d5050904669228395076a028c0dd928315720a4419e885711ba2c843be822702262bc436584430cfa2c7c44d924530664a0c55c8af1076a465408c8e4f09623ff208cc3df2e0201740a18b2702320fac7a480ae852349140dd8a5502560ed4051812d12fe2c3a142c3eb015d09fec1995bb0b4106ee9d281bb12d62c8210dc1ff089e0cfc42b885911ba1bba0ddc285043625ac0dd92830eca5f1c316959d279a13fa0ddc96b250609fc14281ba84df255c665421bb1de0a1413f92830f3206ee5918ab904362a1a007c22706421df433081ff2b42235c470885d11c620cc1b183670d36146413781bb05b21c6417e800e851b21046b193c0850f4ad49a482c2850b155c4b58691050a0a1c3488268850f49140108089250600d4120975d15e20ed43b28287213e2104a1989bc850f) (q (ReplayFast.packedGroup 6 0x3b3c8ab804f28ae4fa4193876b00ae04ec09481c303b2074c03980310cde56f4c1441d3805208cc1034129809e069402b852d00523b3c8ab945727d2074c094834b12560cc43169858825304a471541d38276013c0d2805700523b3c1b89457088a4fa4193876b03b20d2c1f085b903a50766027836f088a093a09dc04f06de111409d824e838b08cc161413b8052013c0d2852d00ae3b3c8ab81c5027611141a581d883b7183c04b41d986de0ec41238097109a5a5a0e9c3b1005204645b5413b827606820e2c01d003e3b3c0e19829030e189c89640738756198c10b4057888a0dbc296876b00e6015c12b41a5809e0ec42ae8e90833b0c0c0e8404f833a554ca2b93e9023600a4767876b009e0c9c11c86a30d5600dc4c1921f1cf90676aa9945727d2046c0148ecf0ed6013c19396d70b8606743eb834c833b00a4725411b864e1daca65811b0715066e22781ff004e086c3a4874b0cfe5aac2c34185acda076a0c1c28b21c505ae0ff816a83031ec459841798f662cc20a8c0d301be0c6a0a5c5fd001905162fc800c8287391c3338610827b04f414c829b1bb504f66dc82971b75048e407834b27ad046e2e186aa819b14bc75240bd87f605e409281a3034a62ccab383d8812f2d14c838551012e4c8c57480cb166e2c2c0668b2f0c42046c59e8701014608ac08a81ff015a238442d9309015e02f43d48ac3077a36f4825827c8237032c38080a31eb6155c115811502de07fc22586d7111602bc14480bd0f52085438e40cd81962cdc9918ae9012e028c30080cd004a02f411580af03fe4c2442b88dd015a0d4459e40cd95862c2c0658b37012e028c2ab822b031205ba056c6bf2d75029619383af0f122f0489e4097968a1ec45a087b319122ba204acc5916ba029460540938246046c0b7814b0962414cb44408f811e1edc09e809702860514066808f0126025438081510516054c01287af13b652b44dd98bb05c60ebcc5e80ad2b1504f60a2808f012e04f40fc8097011e1ebcc5d8151137607fc04787af134105f60ff8a76828b032c0a140cd8286051404b808f012602540be80250f5e26ec4d080cb019a07fca56815313b505f6065808f027a025a0a8c143019603320a1c08f0f5e050a0a2c08f0f5e42cc0a1c7b514710336066808e827b0a2c066c7af145502b604980950c5a441cb1293392169025e04787af13e9023e04b808f1271025e3d989688123140ca71408f811e00342fe80290122023c00685fd0052025c051800d0bfa00a42ec876509ee460c48f88ad1295025e047800d0bf22512048c4f72f9d023e51f808f0e020602047c0cd1356023c4dc8a3f133a024404a958b0c52285405688430f620a8c51981fd0196289a047c33909ee03344d5813d011e25dc049809701221ea48c18629143a204450a413d812202543b587a30ed21d9c4dc8a15144e02b44218902819b023c4bb8091012a08b43838a15015a21a409e89d904220a240a191830ed603346b489b9030a2f540968d828287281c4bb8093012e024450e8607118e20540cd89b90bba0fcc32f866503f2289c22784f8827b023c0498091012a0f0cb3f83cb079a26e41ef83250ed627348c183af289a62f4883841d25e60a9c7aa40ad811e25dc04980970122204c462819b0c0e26e41ff8a1c811f04f40be97bb0ea205444dc814507be18b40479625072a33540c189d9028602b40958203203603ba0c1c70705121dba09ec13d146505460a8817d933a26ac1ad8a27028a18b4048809503fa05f42128395030628cc17b86d10d920a844dc883f192a18fc46d8a1513be281a0c1c093012a3c24a7689b9042a36e4a568d9f07a227620bec35b144e26ac0fe8091012a0bc4150883f11b605f42ab870113fa63f4bbb8a1482fb051416f808f243a21820a2c62d012e024404a842105e205144dc876b192a267450a817d13560d6c9cd8a27140e07f422788a7054106063d88a3282fb05144dc81518ed65eea0a2c14513b20544bdd8755295d05460a289d9083e0e5421082f1011e024404a89ab133a07ec110831f07ae0f540bc82db10c1051604a8093083e0e54a56899d03fe0d6c5134143a98a59fa09ec7b1147d04debac8b3d0aae00a4aab4135805600cc639841882670ca411e41318c1e00943ca93790e863d0a08ec3fd21ad0446051930d015d039683b82bc81874cbc161406b972201ac19987070186264c84d8142819f1be46d686fc80d7264c3c480c32b7e01ac33287070ace1da41e78c29050501ae09b806b215d030e4c98567140619c43398327033e033c383813921de074c92b80d301ba037c6148e991d9e57041a58897299501ae0ae878900d6030c26098c0818717c4035c573006600740159217289263e40b98769027218bc6068f06809f15cc19986ab0dc9005e0118099013a026c1338f991349003e6c387a8801b005c314865d009e491400b8629001a1cec1da800f04c208c2007c0170c5200349e6873b00d6157c06c8765248a003c2d192831a2609fc02783b504f20fe411593a50486104ca50925112fd01ae035804f002e18a4006873b001e168c92283b501962e942b4936280d7013c92280170c52003413f800f0b464a0c689873b04560ed43b280e901d6072c7d78279296a4e9406583f9042a090c209404f802e18a40068765279a013c0358d98809f) (ReplayFast.packedGroup 6 0x60c402794b70c621f0c03c404f809e18a4684865c809f60c4c19876b26e600a42c889e9008615445cf98f92b4a2cf40b180d525760312021c05f00f100be3b5937321de209200ac043005e0ec400183270ed6015c3c381f7009e4dcc03583530052017476990ef013a0264c208015125101ae3b593730052416481f88252dee43bc3898c28809f015c3c38043064e1dac02794b7053a4dcc769404f8046015c3c38043005e0ec4027806b12ea58ec331870f0ab501ae02e805700860c9c3b59731117a04e42c7939880af010c193805700d616541a9406b80ae010c017832706a60ec42ff8789064e1dac412857916dd015e021802f076260cc00183270052015c767837306de01ac049882d2cb260cc05540938baa3ce412b406b8126585c035409380523b3c3b5875d06a6017409c89f280d71dac8be876308660d4a02bc003008600bc1d88327009e015c1c9859f0eae01acc198093105a5964055c9c930a208aa049c0290ed652dc2cb809311d250cc0a8409393de01b65cf809680d700b401a80b31d2a3a34b7b4057809e00bc193876b06ee015c11f802d006a07c4059858f0ec5015e017804f06ee010c193876b01be08dc9b990ef2cb25122027c0ab008700bc1d880030052010c3c4878706e60ddc027954f0ed6015c2ff83e920d25da202bc9c9306600a4049876b00da50ca027c20d0d0a00bc1d880430f0e0ddc1b98789306600a40658315009e00bc1d880430f1217fc2c89690809f000c01481db0125010e193876b009e1a0c3b1804f041200a40358ecf005e010c1d880570d0a0d2c5c194c9075a17fc41681270a1a14440d38e8480d7010c02786850d060c9c10c839280af0824341805f064e117c02b83932ae6037c79685e480af0824193876b1d9e3cb43b1404f8ed60c9caa4805f26e63a3423b404380be0c9c3b58043280e010c001804f00be07dc10b404f8086013c193876b040a4ac4827404f80be00b426d9335042d010e19380430c0a5462021c6830006616c11d86ad0d0a010c04e809f01c2032ca0e404384120c9c3b58fad24d21a143b5960e805f0c9c014802f0f0e5b5c1c68ecf069a53d411c8787004a60cc00183270ed608bc0218359045220b42ff92ad23bd010e1938da9026900be1938043071a0e24ac0962900be55cc06c80ed05d600bcc4b9382808753d4193834d064e010c20084031ebe3a42021c327252660cc01493e71e3a00bca288c1b045500be125823300da562a001c057009e00bc2179553064e00a43b5806b00063b3c7d6803700ba0d4a001c02f085e00a419395530006013c02b8043017e127c035876b07260e3435183b1130604641d6956d2a910466217849f00523b4c02e903e808701ac21780032aa60c9c014876b02ea504478e805f00ba010c1c6406b885e000caa98327005200ac00e806b02ea5e5407680eb1e3a0e4c1c686a3076245a42a1847480d7000c2179553064e00a403580bf81da3c7424d8a2480d710bc3b58cc900560c9c24f866326360d6202bc02f085e554c193876b00d65fec02b85c3140501ae3ae802f000610bcaa9832700521dac03581752f2a015c78e86ab0cc65f2cc7c83b10aa2553a035c75d009e00bc2179553064e00a43b5815d02be16ec05f849f00d63b3c1b88f4700ba24d2035c5bb005e013c0ae815f017e10bc24f8663064e1dac3ae86ab3066554c014811b02325424331875d00d6065c094c12921de40fa094d8411a190466a84832700521daca249549207d02fe001842f2aa60c9c014876b01c203b478e849b24ae3eb411f805d2a1240fc405404f805e60cc001842f2aa60c9c014876b003e00b4018804f0cde07c47bf81eb03ea128424f9407296e03b406d80eb1e3a01ac48d831310160ec410789bd14c5015e0ba80eb02c5013e016842f064e013c24f849d033e02ca027c02d01b603ac299866913321c148374003800619cc02b828f0a75000e71b842f2aa600a43b5804f003a641405f895d199245a40ba800327c902fec82801d085e19ac33280bf06b2431cad340b38062007cb9788c108f1015e00f8e37085e0c9c3b5849f093a27ac11c85670b865b5c23c83b104c63a42027ce37064e1dac01b8fad27b20174021c7ad207d00be021803500660c9c017843900421dac9cc843b1d6a09a2026c4232b7640fa021c04f07620c9c3b593e928ae015c02680b3008608ec86885c30b8e518474891290cb902ce193876b0b7616e435190d0808704649f4804f28ae0694296844500ae013405983b10f4e010c50880ee808742bc016809d003602640118043033a085c065936b0abd0466a2b81a50a5a0464a0d80ee8233013c9f4945700ae554c193876b02be434435195bd07623a447948386816714b41d8832700521dac119877501de057c86882390d460eac10581c500aa40fa026c029009e11149f483b10ed6084c026809b0132008cc208c2900d60d2c0d090e70086046484c40738b8e16ec32e404d8052515caa9804d2d960c5411d8e3e809b00a402b804f28ae4fa40d283b1064e1dac0398a031992170c35b803721a2082c11d831b2866013404b40738052084ca2b93e90a5a0c9c33786a321a205740af80371e7e3d14105819301660b0202bc029009e515c9f481a50ed63b3c1b7837100ae0b7c18d82130e7a3ce4bd590e72495015e0d2852d0052)))) (q (q (ReplayFast.packedGroup 6 0x1a63d287690ed660c41c24045865e256a007c00f01fa01143b2876b022a1d9c3a887a300d237f4c1d80ef00e6151c4d84069801e03f402287650ed6045425380070e9e1d541e083bd0836183c0478db51202241c429883100d20e4c05a9367022201cc14040698eca1dac1e0841b1c060ef41ab80070ece0dd40b18dd7003a46dc16a92651b96357c07c944e801f1da407e87650ed6129c00387a50f4601a400783bd0836183c0478db5120e20c404981470fc602d40e487b50cba225471740b58eca1dac1de8357022a0bc43a787551b3a0e4c47f821f04e608aa049c7650ed60ef4047890710622404429860f1b6a0d5c034841b022a0bc43d2874f0eaa1da405e80932e9207046ce8393043e08ac08888ff04e5024e3b2876b077a183c03481150ece03148db8177212203da007c7690eca1dac08a87a50ece37f420f860f0386003cba4854b018901ce24a81552dc101163b280d701b601cc1858045012e1dac3b380930eca1dac08a8dcb1b7a027e30783bc80e71d943b581150ece0f046fe809704561b5459c87b315c501863598978809f080450940078262001a022c7670ed624847ba8214800f01843a78045000e1e943a880730d650116030804f008a001c3a78755071e106c8684061809e087c1ab80450822168c178876500c2106c1ba809f1c0636d46ce81b1012e08ac0ab808f25b6241c40d883127e209ca04fc04f0eca076a030c04f0eca076c6fe400f8f4a1d9c3b287690f461dac0a3800e809f01140278767030603f2027c7650ed60ef43b3876b00c208543b28118808b1dac3b2972b009e027c03087a3214a01a43a8983b1e5e011204fc0690ed61d941dc972b0ece08546de858d021e5e2c07f83e51be101a68988346809f1d3c3aa87650ed6013c16f82dd0181013e08e96a0808b1d943b3876b12ea230a021c7a51421001e08d87670eca25e409a81311bfa36d420d8e0303621d9405a8b3d02361d443d1813705260c1402180eb2482001c4318e292b020aa40948dd71af2372c0348699008a03d470b8437009e1c6438d8d44809f0b6407585a31046013c27888d309de180432892631c4d010e09a80b5026e0c1414981311bfa36d420d8e030362046c04f87a50ea21d543d18f750a3a001ca5785532b020aa40948dd71af257146e5806905aa011407a818b0086369c3ed8195014d04de3b387650ed6209a09ac13102361d9c3b2876b12f2230a098c7650ed6045205ac11b016a5552094c7670ed60a9c10a40b58ece046c871875102361e8cc1d86bb016a0aac71440b58ed2046c2d187652d6602d43d187510e2a1bdc35d87710f4a1d9c3b4812909e239a4227857d1c1a1f8c218934c825304a4480808f0aca3aa2094c6bb0f461d44c1d800702520a9c6e587b50eca1dac0be96788253236435d80b50eca1dac094967906d2038a094c7670ed61c5c07f9478816b1d943b58025016a0a2c38b8c52813f1d443d1809d013e1bf2093c7d11b01003e064800e823b01843b3876b042a014c5ee411b8eca025c030811b0ed61d9c10a860f1b9601843b3876b0125046e3b2876b022a1d9c10a83bd023336f404987d081fb1d9404b40f780a6372a076c0fd0019038693c92450f021b1206ac0f705360bfa068c1e90c9103168db8018817f1ecc57040a5814a2e72059c66b17263d6c3928765274a4574721969f31da0dac263894c814b313461e40938f5e03fa047d849250e023c74c855d0a920474a5a408f8196023c01280930be2000c0554093811e032c3c480b311e615445cf809305c602942b38cfe8167032c01283af015715443244093804a1922047c14d01260094307808f0f5e1e543b9860b18c604c40ff8bea81270094307808f01961ebc0a687950eda1dcc616809304ee318c19383af31ca1064c0b4093840204c2047c0cb12b50216047808480f3023c112406b811e1ef202bc08f2599013e04787ec809b023c0684043811e1f92017c08f11a9005e04792d6802b023c9504003800600a4bac8ca68007000c32d876b29da005c1d88e908007005c1d88029009a005400185ae802f013c00a802f004a000c1bf9285008604fc00b94f50bfd005ea26928500b600540128003005e0dfc3b590b700ae39bc00b40578f120c9c3b581988087010c027c76b004a00bc00a800306fe1c0c873404380060054a268025005e4a141bf865b0ed6439c02194f5002d010e02d8327004a032c39c89e91c324e0c00890af0f8204da00bc975002d00be211944c802f47347b691d4802b00540018029009e1e1c017801706ea57da00bc6630f0e0c9ca8c9285064e1dac9b983a9004a163ca2d8f671c6e3b3cc208016805f013c3c3983300060c9c3b5802503ee010c9b9805700460d340178935026a5522021c079009e1ca400181f70f0e0054193837530b610d4049804300d5024e0278003002a0dd4c2d8435012605cc3ae8787064e1dac0f183528127013c001801506ea1ac4c2d843500f21ca40fb878730660c9c014873d008601ac4de86f1276a04a40ce8f8e80f3013c3948e9080af475477a84b123be05cc1a7404f809e5d64748404f809e1dac0658057027e121202bc01501960c9c4b888bd0b2e15440ee84db20de1e24017404f81960054193876b250a0de49b9804f2dc60d4a027c015250a0dd41bc975900060c9c4c9876b26e6) (q (ReplayFast.packedGroup 6 0x5e3a8874f05d61ab400b4037802a00046a880071a9e097c01a80050982016c01187a5006e040c5e293b501de06441498d4d0cba075c0e58d54806f00dc01a84c11ab2001c6a780011aa2129c00a87670eca351c02f8191271e1f7497586b9311d017e6a780011aa2351c14d87a305861d9c3b493890eca1dac5178b9f018e352201bc03509823564216851f000e353c0008d5109e214446a391c90fb221dc26f4035810e0052010c4b509723572002c0150ece1d944ba80150046001c00087510e9e1d543b287a30ea6131c266802b0cb200d429882eb0082001416182bd020607b407786f305124564220854b2f1a017c010818f00da1e9403481a280431e8c00082c3004600840e680b102ee00da02fc13100021e8c00382bd00560bac1448015004614c4161810301de09d43d2876b07be070c01081a3025609ea025cd4f0cee355a010c76500d90016263802b000a269c01a82eb002a008c00380010ea21d943d1876b1e5e04940b84005898e00ac01a82eb0a62005401180070f4a1e8ca0e805f0096040c002809101de00843e5817b17c9017e3b280e28097000409e8d6b1ace0a546b44041802e005201ac4c7002a1d9c3a8874f0eca1ab44bc402b802a1d9c3a8874f0eca018200ac035094e00ac6af8007099a003c0008def1b9601543e6888300be19642638e17099a383421484a71c4e149424584890d2216ac6ce8015038e1a443aa804105d20e049df921316ad00ae0158545006900ae7118d5f006a017c003802b009501ae0008e75001236f487a8de280ab0974b23404b894e00046f78dcb04ba03ec01f807d0f9a1f3c96892c10fb643d46eb804b05d2372c0008def0f4607b402a81031b6a0b0c6bc950b271e06546d34055813a0d54a2389851c4e36744ea8da68057357c01a84a700be001c00087a50f461a4403584c1142e37bc6e5800f04ba03ec03e87cf0f8a00acc7384a51c3a008421380550fc615fc22884f109e635e408180b929c6406c7a082bc80ab1da43b596b0805700d4253800700d613040078d5f1b9600046f7825d01f601f43ea884f0f9e1f6c348805f0f4a1e8c2d1857d0fc6023402a8073005502366e580011bde1d9c3b287a30ed60b0c6bc80470fa2034427891c880e700046f780fb04ba01cc6eb82c9035a0d5c743841105fe03541498fbb1af101ce3b58753302200c4af0406b806a1354348805f0a963764c0893d30081016e3a887a30a5614c437b4035800e00d46af8dcb1c46013402d403582de017c00380010f4a1d9c3b487a31abe01946f78dcb04ba03ec01f807300ea3834406882b006a139c12d86910a5a00046f787cd0f9e4b043ed90f52392375c6bc82e90d52040c8cf8e2901de387416681ab294500d629680011bde514ca88849f29d616ec71380351c3a39ecc08852100d6375a039c0011bde09743b3876908e61444278869f1af1017e000874f0ed6017c6fe841d0b79017e00087650ed64cca02dc16f00021d9c3b287690f4612dc2588e051bce11cc28882c31ae20a6c0e8404d8a5a1e943d1816f013605d402f85a300ba15f43f1404b81523782022c25d05ca4722016c00101f603cc6b5400f805a355c0258d4e800f003c003404198ce3652015c7510f46192c37b40178ece1d944bc40158a624f4a003c015000e1d9c3b2876b008a025a00ac015094e001c00087a50ece1da43d18017142e357c6f7804101f600ac3f190191bae09441648f930faa213c091829326fa31e2015c015002e131c711857d0b461d943b48072802f0054253800700021e943d18d5f09aa37bc7068e17008210a401587e3002e367402d8dd7009a1f3c7c9405b80021d9c3d1876b03ca0dd4c7686df042901360008def01f6385c3d287670ea21d3c3b287690ed61acc6eb82511dba38a40268de1278a474c1ab810b277e5d24064404d8a62212a015c0011bde03ec3b387690ed6406409181471bae203c14981911f26042c3e791d30fb6378405382ad1af1005e0008def01f6385cc0087cd091a1964713401582de00ac003816f00021d9c3d1876b0a5a021c6af8def00ca026c07d8093042a2104149849f093a1a442d185b50b76389c6ce81bd009a1aa46eb8251002a148470e919f0de60afa00ac2c90ed6005c00a8357276101360de80011bde03ec03287a50ea21d3c3d18e290d5e0b34294805b009a1f8c92d9100810f1d9c3b2897480bf1d9c3b484c12765003e02f80010ece1da43d1876b042a2104a46847b0a22030a003c1311aa637f40008de304d609b2000c00f000e00043b3876513921c944ba400f8002003c73b4007801e00040b780070ece1d9404c89c91abe041404680871c1a00842508e17095251a471140998002001c3a887a31b265b82007c00f000e643404c400f800205bc00387650ed2003c70b84b11fa5003e3b4800102de001c3b284bb0966003a03ac075016b006c0ad409b897612dc7064099800205bc00387650ed220b42ff80939c1212e4711402d808200fc6e0402b82d2006e00d84471ab1006e25584b31aad003e2ff8e128003003c3aa8f8d01be037406980990056006c04e802d0136001c3b4876b2722610485383570126106c4c8926502c605246c48d7f1a9235ec00081b71af9024e00d809d005a02649c887551f1a61048538025004637f202dc05b061d01ce4b987b5012d) (ReplayFast.packedGroup 6 0x176400d8a5715762cb419080cb06822ca4100807a803700342fc8b108017008400d85fd001a002c2ab801a8043001400d8b310f62155c697401b8052005605f8b30801f032c697400b9662001e0bc977a800b1ebc5984001800a1e943b5876903760054007800b000e001400087a50ece1d943d184c90e825b844bc8e171b3a35b43f14015801e001c00280010ece1d943d1876b0e8204c408384c9050e5b8402389791bfa50f4210400f888a0012005c00700021e8c3a080070002002c00780151c49003e26980048017003c00380050f4a1d9c3b287690f461dac00d95c70bfe16ecb70800b1c522f0c3f181a900dd006e3b3876512ea388a007c00700021e8c3a0800f000e389400080159bd6388c39a80050cda371c12f8a76801f19640029469000a041c3a787531b361744710800f09923102007ce23000e389470996e10b561a4c5904007800a1d9c3d1876b000e014410a948d03ce3312003c00f0256001c3b287690ed6348400292b52905003e00287a50ed21dac0dd87a30002003c16180070ece1d943b58126800f1da43b580070f5e005451a4007800e1e943d18015005a1f8c3b2876b013d00563b480050f4a1dac089400fa56a0012003c131000e00143b387510e9e1d9400784c91bfa0184002800f1bfa008c2678df309a637e40008de30cda0bac6de8f2f04be19dc02187670eca1da46b7400f8eca001c3b389751bf9001e3b387650ed2155c2a8816f1bfa11cc6f9872503a9001601a8007002a0012003c00702de001425d804c800b001c2ec816f000a355c0108d5e800b00143b387691cfd001e003801b1ab9001e00087670ed20054003801b1bd638242398e73085e13c46ba96e3001e1a7c6e3400782de12e400386591c45005600a816f0ece1da423980b48037196400340158aa20012003c007006a0054002855102de1d9c3b484730136024a003c0350ed21d9c0038e7f0009003e135825d1b95001e015803500360054002800f0ed21d9c0b78551097212b400087a3000e1d0470b880d04a209746eb8d271b95003e2a88037001e14a42908e0f1c0e1c94a75400f9b5e00dc2a4855d000237940b780650e661e943b387650ea6003c7078e0d004609ac0428dff05da03bc0e186191b4626047038603012e1b4c594400f836600046f280fb00ca1d943b582cd005e205c0078411078100de03a816e803700d400a8e27000237b40b787670ed212cc25c826b1c2a382c739842f08e635dcb7184f1003500d62ab8004805b1da43b58146805700142ab8131002a00143b3876902de15442398df3097237f200dc69f1b910056002874f0ea6006c0158d5d0ba20052015c0050eca1da444a85d9003600143b387650ed21dac8ec847f098e05bc2a884730262355c6a98871077a183c0478893097d006e00287650ed200ac6ae88950b7600143b387690aae15440b784730036357a015c0011aa200143b287690f461dac00a85a30afa352408b97472a72351c1618d4f0536074400bc55702dd00563b287690aae20b2007c1b327e1001e0008dee800b00040038015000a00d400b84d5001e35446ae8d4f0096097c015400f800a005401a801709aa001c000800f1bd636ec6f282650cee00ae3b387650ed225e45fa8bdb092e31f2007c015006a005c003800f094e1d9c3b2876901f609ac03e87cd258200ac01689790d22152c01b8bf517c22f5c2278dc121ea374201bc7650ed61e4c3078019077201aa016c02b006a129c0038017001e03ec00a826b00fa1f54466800509aa1d9c3b480410d2262fc24b8a770e6a3734707867721d21b8a015c035094e001c00b800f01f60054135807d0faa233442787cd258200146e38e090cee00ac70d802d006e00ec39a8e250de602a46ef403b8ece1d9469d83010c1e484c6ef4037894e1a44c5f86e10e6a3892016c007000a371c00a87670eca37544bc869121e900ae00380051b8e005400b8e090cee00d4253826b09aa008c3a887a309ae3b5c6ba8103005603a44cc402b80461e9432e80010eca0d547404017806a13040008037008a005c02c80f91b55005e003802d002a00d42608005178a064408187670ed2013c9c48045006e00ac00b84a7004600ec01f805500b61f4c40e805f00d23854c4f8db080d30334bcc405f8ed21dacc2a403b89821da43b58dc311ea016a016c04f008a00dc0038015006a1304016805900be370c6b3803b00b5017e3d1800105861d9c3b49389094e1d943b5803f00aa1f3c3ed805b1ae20a6c9c78191145e2e7c0638d8a80b71d9c3b286b914090166003801500021d9c3b28de71b76099401f86b91fb5013e2a58034808b00dc01a84a7000e000402784f109fa14446e28de9008a35ca027c037000e005401a84c10056005c2538005004600043b38769009e040c5e28a0f00b206447088dc51bd211ec01f8055084e1f343e98883103a077c70f853101de06acb068db2809f1d9c3b49389006e001c00a8035094e00043b287a30ed60b0c02d8a2f173e017c6dd8d6b1b0a2d8404a804f018d017e0038b9f0f46000416187670eca1dac02f87d11acd017e00a826b000e2e7c3b28b9680b700b4000819100b637146f48d7304be519c990938e80b71e943b3876908624d340d44037800e005401a84c10056005c3d287670ed200dc6ad8431141e13f49a681a900bd))) (q (ReplayFast.packedGroup 6 0x550c115805907660e5405a85d900a22b045478b4316460c8419e81fb0ef2158c42d81590e9a110c02f801b0cbe2c24b098b3480a30054009862d02964dc4003800b2a8608ac1d980390122032cbae8473042a014c0288feb22923ab4b5880b1010209649f48eff223102de022870100c701640488b1680b3016404893ae807702d401c80910075016600a800d016a00e43d88059001e002c3d88a93002a004c11587b1001a0e5405a85d903f60d0c42c88b10b06158caa18b268093005400983b30122018c00a8013076601240064013802a052c00a915d002a1e6c3c08013007202440058027028e01a2030c79b00290106640819b191d004e003801300c2109402093c680c300540a5806080831094316804080c3005403093ec816b00e405140b1807202442a740aba16e0052054c71f009f0ac4027406b80d601d471780cb1fdd022e8df806f238900a6014807f080d02268ae8014803300543d08019008f00e4017807f0105006600c8039839e005200cc015005e006420387a100fd0066017803900324a549bf81af045500bebac8014803300e41158015004e469c017966d0032002201cd6e90029000e9dc80152b8e000c014807f080e008c211840b2b760224045899f0f02007406c80d7030e0d4c3b08039008e020c7b58f7b1489029eaa1801480ff08ac00a80a90f021b14c1595bb002a000c05487810d8a029c01481331836042403f40a9802a029c05481b9305502a600a834b0f35029e00a824924b1027e9228014813b0054006924524f20384333409b828a050a04cce470029019e42f80668127024c8084097804e0d0a04ad597002901460288b1280d301a480b40939ca60214809406980d24044bca9013010260cc729406980e609a4809400b8016004e0a580148017004c005801f8e1a01a2005c0130196002c048804b08e600a410a80531ba63fbc03a80512291004e04880290f22002e095804d000e18b4a418103008a002c28a92b501763f3c00f801502960ecc9e38eff04ad002e212800b02020adc0094091828a0052016c02d00fa29da047c7b3167d02362ff87470f35021e240816e810b12b40b7407780ee05ba040c4b302dd01f6365816e80eb1b5c0b74073895605ba037c4b902dd01b6243816e80d71b740b7406981da0052033c02712910196013872080a319d4448404f9c9a09647f14037842a019a00ac015012d009635e816e8033094c8e24017b1da09044ab901c802b1ebc00a80cb129d00563d78b39002a005c0128018802f005c1168014802f005400b8019800e039a00bc037011e240446c860f002e005400c89df03f2001c5cf40198032005c7544037a4ce006600c878d1962183c047890111b200dc0fc801913be1edc00b8fb2806f005400b8035173d006600b8019011e240442981f9006e013c3d7815318e1013e00a830d099500de0fc80150c16005400b860f011e2404c3c844f10a623640a98a2d29f632749848c56802f003c00ac017002a0a2c33a803731760b8c88d8217267207ac380863f009e033a01bc0150516009400b86750155005e61c80150516183c012808f12020da445588d90cea1e343d787b52cf228ecc5d98bd05c629dc0fc911b0256423c6a1863f00a2342c0c680171a3d0056aa680370e021bac00a860f004a0194b0383691e3d005633a801480cb19d4480808f002900de032803704023c7a01bc0372c0d019601b80e7011e240442988d90c1e00943c6867b0e920cea01bc0370aae553202bc0f900ad0186385959d083e109481282df0a81017e224816e80b705bc36b81ff0896016c8a492351d6d016e02f81ff02de1b5c225868111c2216c46e8907004e016c258937909e219d48a484730bf2025a02fc16f00b612c40ff86d7229d016e0b781ff0dae112c02d914d321a452202dc1ff02de1b5c225867500be05bc36b81ff089645240ff816f0dae112c34088dd120e238442d84f10cea48d402d405f89e24524450847280b705bc013805b12f64de404b405bab2e2ef202cc05900b6032c5a1405b8bfa05bc2f98b39045605ac59340598bfa05bc02c84491619016601385fd02de17cc2fc85d904562c3459386dd2e6a4e84457837b114613ec05080590256520c51a4059846a5a1459c81f903f63bdc5494037800600da000c001016d015600080e480a30004606404f8002270a026c0011e4d012e00083e8808f00040f9404580023662021c001295101060009432807f1ee45a1403b82fe15da002c625000900de3d780150052032c66340158f6e0052010c3a702dd005678a828b12b5002e00087a8800f0004bdd4005800200140bc800b03023c9c65b400580020084002800d000e00a4005801502de17cc2fc8abb01462c441158b1d2e6a22cc42d96e52f762a22010c0211605005600296230029001e00285fd001a2cc42ab8006806b0004737402f8efe06fcbc3402d8d8605ba015c0012451008e001808080430004914800b8016005200dc44d02dd002e0058005800a025a007c0012449002eb1181810036003c0058d2f01ce34a200bc44f258e161a005c005001e002c00d8d2b003632345f780170312154467c400f80360014007400b8016006c0028c648037002c0518181001a17cc2fc814b02de176400d8c8716fa343c6928321004e032c962844d1a45006e0c0800d0296) (q (ReplayFast.packedGroup 6 0x404780cf0456032c3d98b390e16001c03f802f121202bc5308ac51d760f24549816d000a27a2001c00b003d000604780030026032c115800700fe00bc00e87b3001e0044006800100cd000e04780cf000e01fc0178083019600640038017045601f4001801b23c9000e03e8007002e000c0178009044e009a004c007005e2af2003c009019e013400340018002008200ec00101a50066000847280230004642400f8002345a006c0011941001e00080110146003c00e800d025a006c0678007005a176400c820100f5001e003808e803b27e4007401181e2003e00780070082018a007c0cf0002003c05b801b0046013400e8011005a196c0214023800e17640168062803b000405180b701aa036400c4011800202dc00d80070146013c05e80750039003e0678007014a0162003c007001e033c0658b38801f1ecc0048091000f003c00380a3004608ac095969d00222a4c01a803e802301cc35f8661054a0284a4140078022028c1158675004a001c10a802b0f66026c024805a800f001c012c0a3004604b43d980848047028c11580ad014608ac0ff88e110b6025a00fc6bf0cc20192009c00101a1003e0068001813200042ab80ce80171ecc0058717002629dc05f80cb005e031405d80c70cc217640248025014e003c2a880b9016e23bc05a40138e2e1a4438a8013003e02043808028803f1c5c040801f016e004c03e80cb014e02e4036855108e6017c8f9401f802600ec04e400b8e2e1ecc0058023003e0202013d185105e59b40a0401f8196007c03f822b06ae020c04a80b7012202bc00d806680471ecc009c7170aae0202005c7b3004e1c5c03885570f66009c38b80710e2a032c03580250e0203341ab869100de002c018804b19f6008c12080a900264612018c02501960d5c348829303fa00da014c52d29d6127c21d86f6804f0ce41ab801080471c04b7c94b30512008c06d875d0ebe1d5c63a8054804728dcb7c94b30512038c3af8cd28003008c000401d804e095200cc0272d09005e01780288023014400040098196033a000c039015600240658019000205948db801d011263ac6a0822a801302ac0008165024200cc0188167035603ac07498d131aa544c00b80610182091439884a507ae009c004801101ae471c776900f238243cc0d7852705ae00f402b40178002037c04f4001813e0324055803b011a009c04f803b0032000400b8a3501461ecc06c4017813e51a400c809f007600040a38017201e3f6405580c901b6128c8098fb50126394c07c80a306f619645c2901527ea16ac05c8b211572088c0438078802f006404f803b0002051c05580c9002e009c0344017946a4c4c1f280d901450006316809f01924dc404f803b015603241158001008a023400b80dd1835000611580270322000404180a9013e03240458eec8003027c32c80a9004e02ac064990d0002020c77690732386403c8e090f300ee04342d5812f11f1000604f803b0032153c06487e100ba000404482411a81008e061802301c100fe01f807280bf006c02f80b0802b06fc00a40a581660052005c00b014901ee03d801481c7002cbc540e18016199a06fc16100290376005821281b7002c37340d980164dba06bc00b1745020e005808281ab002c2c640d380160f8a068c00b195d033e00597b0819b002c4da40c98bfa0052063d279002903163c1801481871e0400a40c18efe005205fc00b175102f60058b688177002c5dc40b980162b7a05bc00b15b902d60058bb68163002c65540a98016101a04dc00b15b502460058ae2810b002c526408180162b9a039c00b15d501c60058c4e80df002c5ce406b8016312a031c00b15c901660058cbc80a7002c558405180160eda027c00b1775012e0058c068093211400a4041aefe0052009c00b002500ee2fc8014807353d400a402da74a005200fc0230031004e3d98c46801f026c00a400d829e002e00a814b0016003400f8062801b002c00f800f0af20054009800f001a002c388919b007600e4048805100b238bc0a3822b07660e5405a85d90092061405481f90ff2017c6408d03005a4022007c015007601640098395016a00342ec800f00820c84962805f003633f2020c015007202440288059002638bc11583b3008202d2007c00f001500ee028805914b9002e02880590016032c01d806314ba0054115805900260ecc1ca80b5001a176496287f9064207ec608403b80b2002c0658091162e110c01c809100a2016400580cb1c5e051c02f803b010a01bc584902b0e1e56bc08f403b802a003401c809100a20164009800b019638bc01d81470766550ca3480811cc24a440da80730942396201dc4430016032c1158059016a02440fc81fb1f7a309402f8c20801708ac02c80b5009e002c0ff803b03f6017c618804b0509002e00a804f007208540488051028e08ac006800b00d601bca348e4c801700e410a809100a2051c0058ff2809f005401c8013042a02440288147076600341ca80b500a602c42688995009e3fcc9898fef00e2365a027c0150102004c01c809100a2051c11583b300d6013c13593151fc902c601c809100a2051c1158feb00d64522040c039012201440a3822b1c9a01ac75b4053802a014400983b3072a02d400685d90072043c01d908d168d014600a800b016e001c0a5800d0026) (ReplayFast.packedGroup 1 0xcf0aae0004067800700fe00bc0658005001208ac0488063015e01cc00180528013011c00340018002001600a80068003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41000 : (runProg 6 (evenMask 217) (s41000,get4 s41000 0) p41000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h94 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41000 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3428,Z7104,(R u1 Z4 1)⟩,⟨Z882,(R Z4510 u127 127),(R Z7830 u116 116),Z882⟩,⟨Z1590,(R (R Z5191 u84 84) u127 127),Z1590,Z1590⟩,⟨Z2295,Z6586,Z2295,Z2295⟩⟩,⟨⟨(R Z166 u12 12),Z3641,(R Z7270 u116 116),(R Z166 u12 12)⟩,⟨(R Z1048 u53 53),(R (R Z4772 u12 12) u76 76),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1768,Z5461,Z1768,Z1768⟩,⟨(R (R Z2586 u54 54) u58 58),Z6767,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),Z3859,(R Z7464 u80 80),(R u71 Z363 71)⟩,⟨Z1205,(R (R Z4850 u12 12) u76 76),Z1205,Z1205⟩,⟨(R u104 Z1953 104),(R Z5742 u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6854 u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z635,(R Z4131 u84 84),Z7601,Z635⟩,⟨Z1384,Z5034,Z1384,Z1384⟩,⟨(R (R Z2157 u46 46) u58 58),Z6114,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),Z6955,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3491,Z7148,(R u65 Z23 65)⟩,⟨Z918,Z4676,Z918,Z918⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5265,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6690,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩⟩,⟨⟨Z247,Z3674,Z7309,Z247⟩,⟨(R Z1099 u54 54),(R (R Z4790 u12 12) u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1815,(R Z5550 u127 127),Z1815,Z1815⟩,⟨Z2652,(R (R Z6791 u80 80) u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3976 u12 12) u76 76),(R Z7499 u116 116),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R (R Z4871 u12 12) u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1992 7),(R Z5788 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2850,(R Z6883 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4187 u84 84) u127 127),(R Z7641 u116 116),(R (R Z699 u80 80) u94 94)⟩,⟨Z1403,(R Z5085 u84 84),Z1403,Z1403⟩,⟨Z2188,Z6254,Z2188,Z2188⟩,⟨(R (R Z3123 u116 116) u128 128),Z7012,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,Z7179,(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z4732 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1706,Z5321,Z1706,Z1706⟩,⟨(R Z2426 u48 48),Z6727,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u7 Z304 7),Z3737,(R Z7360 u116 116),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),(R (R Z4810 u12 12) u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z1845 104),(R Z5642 u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2671,Z6809,Z2671,Z2671⟩⟩,⟨⟨Z486,(R (R Z4006 u12 12) u76 76),(R Z7529 u116 116),Z486⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z4901 u12 12) u76 76),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z5866,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6900,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4318,Z7734,(R u71 Z742 71)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5126 u84 84) u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2228,Z6370,Z2228,Z2228⟩,⟨Z3321,Z7055,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z87,Z3579,Z7217,Z87⟩,⟨Z984,(R (R (R Z4750 u12 12) u76 76) u127 127),Z984,Z984⟩,⟨Z1749,(R Z5381 u127 127),Z1749,Z1749⟩,⟨(R u57 Z2509 57),(R Z6746 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3783,(R (R Z7409 u80 80) u116 116),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R (R Z4830 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1895 u53 53),(R Z5697 u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2689,Z6832,Z2689,Z2689⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4042 u12 12) u76 76),Z7579,(R Z540 u76 76)⟩,⟨Z1361,Z4953,Z1361,Z1361⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z6928,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4427,(R Z7768 u116 116),(R u1 Z817 1)⟩,⟨Z1554,(R Z5155 u84 84),Z1554,Z1554⟩,⟨Z2256,(R Z6486 u116 116),Z2256,Z2256⟩,⟨Z3378,(R Z7078 u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3445,Z7124,(R u1 Z9 1)⟩,⟨Z899,Z4548,(R Z7849 u116 116),Z899⟩,⟨(R Z1602 u127 127),Z5205,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2323,Z6614,Z2323,Z2323⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3647,(R Z7292 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R u117 Z1058 117),(R (R Z4776 u12 12) u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1787,Z5476,Z1787,Z1787⟩,⟨(R Z2608 u116 116),Z6772,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3863,(R Z7471 u80 80),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1217,(R (R Z4856 u12 12) u76 76),Z1217,Z1217⟩,⟨Z1959,Z5750,Z1959,Z1959⟩,⟨(R u126 Z2809 126),Z6860,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z647,(R Z4142 u84 84),Z7608,Z647⟩,⟨Z1388,(R Z5056 u127 127),Z1388,Z1388⟩,⟨(R (R Z2162 u46 46) u58 58),Z6134,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z6967,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3503,Z7155,(R u65 Z27 65)⟩,⟨Z928,Z4688,Z928,Z928⟩,⟨(R u1 Z1663 1),(R Z5276 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6710 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩⟩,⟨⟨Z269,Z3707,Z7320,Z269⟩,⟨Z1105,(R (R Z4796 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1820,(R Z5597 u127 127),Z1820,Z1820⟩,⟨Z2658,Z6796,Z2658,Z2658⟩⟩,⟨⟨Z436,(R (R Z3984 u12 12) u76 76),Z7504,Z436⟩,⟨(R u121 Z1268 121),(R (R Z4877 u12 12) u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1997 7),Z5825,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2855 117),Z6887,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4243,Z7693,(R (R Z704 u80 80) u94 94)⟩,⟨Z1412,(R Z5089 u84 84),Z1412,Z1412⟩,⟨Z2198,(R Z6294 u80 80),Z2198,Z2198⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7032 u116 116),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R Z7186 u116 116),(R u1 Z44 1)⟩,⟨Z972,(R (R Z4736 u12 12) u76 76),Z972,Z972⟩,⟨Z1723,(R Z5339 u127 127),Z1723,Z1723⟩,⟨(R u112 Z2431 112),Z6732,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u7 Z312 7),Z3750,Z7373,(R u7 Z312 7)⟩,⟨(R u7 Z1135 7),(R (R Z4814 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1851 104),(R Z5652 u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2675,Z6815,Z2675,Z2675⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4014 u12 12) u76 76),(R Z7544 u116 116),(R Z490 u76 76)⟩,⟨Z1322,(R Z4905 u84 84),Z1322,Z1322⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5958,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u57 Z2946 57),Z6905,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4348,Z7741,(R u71 Z749 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5133 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2234,Z6390,Z2234,Z2234⟩,⟨Z3328,Z7060,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3595,Z7227,(R u7 (R u1 Z100 1) 7)⟩,⟨Z988,(R (R (R Z4755 u12 12) u76 76) u84 84),Z988,Z988⟩,⟨Z1754,(R Z5407 u127 127),Z1754,Z1754⟩,⟨(R u121 Z2542 121),Z6752,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3799,(R (R Z7421 u80 80) u116 116),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R (R Z4836 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u117 Z1905 117),Z5705,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),(R Z6837 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z545,(R (R (R Z4047 u12 12) u76 76) u127 127),(R Z7586 u116 116),Z545⟩,⟨Z1368,Z4986,Z1368,Z1368⟩,⟨(R u121 Z2115 121),Z6054,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6936 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4450,(R Z7780 u116 116),(R u65 Z845 65)⟩,⟨Z1563,(R Z5163 u84 84),Z1563,Z1563⟩,⟨(R (R Z2267 u12 12) u48 48),Z6510,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3386,Z7086,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3451,Z7129,(R u1 Z15 1)⟩,⟨Z910,Z4568,Z910,Z910⟩,⟨Z1606,Z5219,Z1606,Z1606⟩,⟨Z2334,Z6630,Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3656,(R Z7297 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R (R Z4782 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1791,(R Z5498 u127 127),Z1791,Z1791⟩,⟨Z2613,(R Z6777 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z395 1),Z3875,Z7489,(R u1 Z395 1)⟩,⟨Z1228,(R (R Z4860 u12 12) u76 76),Z1228,Z1228⟩,⟨(R u104 Z1963 104),Z5774,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z2816 126),(R Z6867 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z652,(R Z4152 u84 84),Z7615,Z652⟩,⟨Z1392,(R Z5067 u84 84),Z1392,Z1392⟩,⟨Z2173,Z6166,Z2173,Z2173⟩,⟨(R u64 Z3089 64),(R Z6980 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3512,Z7167,(R u65 Z31 65)⟩,⟨Z941,(R Z4708 u127 127),Z941,Z941⟩,⟨(R u65 Z1692 65),Z5300,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2393 126),(R Z6716 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z290,Z3713,Z7326,Z290⟩,⟨Z1112,(R (R Z4800 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1827,Z5615,Z1827,Z1827⟩,⟨(R Z2662 u116 116),Z6800,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z3990 u12 12) u76 76),Z7512,(R Z462 u12 12)⟩,⟨(R u121 Z1276 121),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5836 u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z2876 u127 127),Z6891,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4252 u127 127),Z7705,(R u7 Z713 7)⟩,⟨Z1424,(R Z5102 u84 84),Z1424,Z1424⟩,⟨Z2217,(R Z6322 u80 80),Z2217,Z2217⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7039,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3563,Z7202,(R u65 Z64 65)⟩,⟨Z976,(R (R Z4740 u12 12) u76 76),Z976,Z976⟩,⟨Z1734,Z5350,Z1734,Z1734⟩,⟨Z2440,Z6737,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z317 7),Z3756,Z7384,(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R Z4821 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1859,(R Z5662 u127 127),Z1859,Z1859⟩,⟨Z2679,Z6820,Z2679,Z2679⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4027 u12 12) u76 76),(R Z7566 u116 116),(R Z514 u12 12)⟩,⟨Z1338,(R Z4919 u84 84),Z1338,Z1338⟩,⟨(R u112 (R u104 Z2070 104) 112),Z5986,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u121 Z2951 121),Z6918,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z779 u12 12),Z4376,Z7750,(R Z779 u12 12)⟩,⟨Z1487,(R Z5138 u84 84),Z1487,Z1487⟩,⟨Z2238,Z6418,Z2238,Z2238⟩,⟨Z3353,(R Z7066 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3611,Z7244,(R u71 (R u65 Z126 65) 71)⟩,⟨Z994,(R (R (R Z4759 u12 12) u76 76) u84 84),Z994,Z994⟩,⟨Z1758,(R Z5417 u127 127),Z1758,Z1758⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6757,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z334,Z3822,(R (R Z7442 u80 80) u116 116),Z334⟩,⟨Z1182,(R (R Z4840 u12 12) u76 76),Z1182,Z1182⟩,⟨Z1924,Z5714,Z1924,Z1924⟩,⟨(R u117 Z2758 117),Z6841,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z621,Z4076,Z7590,Z621⟩,⟨Z1373,Z4994,Z1373,Z1373⟩,⟨(R u121 Z2123 121),Z6074,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3020 57),(R Z6942 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z853 65),Z4464,Z7800,(R u65 Z853 65)⟩,⟨Z1577,(R Z5178 u84 84),Z1577,Z1577⟩,⟨(R u112 Z2273 112),Z6534,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3413,Z7092,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3470,Z7138,(R u65 Z19 65)⟩,⟨(R Z914 u84 84),Z4592,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1623,(R Z5246 u127 127),Z1623,Z1623⟩,⟨(R Z2344 u125 125),Z6650,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3665,(R Z7303 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R Z4786 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1805,Z5511,Z1805,Z1805⟩,⟨Z2632,(R Z6781 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z418 65),Z3898,Z7494,(R u65 Z418 65)⟩,⟨Z1232,(R (R Z4866 u12 12) u76 76),Z1232,Z1232⟩,⟨Z1969,Z5781,Z1969,Z1969⟩,⟨Z2831,(R Z6872 u116 116),Z2831,Z2831⟩⟩,⟨⟨Z663,(R Z4179 u84 84),Z7631,Z663⟩,⟨Z1396,(R (R Z5072 u84 84) u127 127),Z1396,Z1396⟩,⟨Z2183,Z6206,Z2183,Z2183⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6999 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3521,Z7174,Z35⟩,⟨Z958,(R Z4727 u127 127),Z958,Z958⟩,⟨(R u65 Z1700 65),(R Z5311 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2418,Z6720,Z2418,Z2418⟩⟩,⟨⟨Z295,Z3727,Z7346,Z295⟩,⟨Z1121,(R (R Z4804 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1834,Z5630,Z1834,Z1834⟩,⟨Z2667,Z6805,Z2667,Z2667⟩⟩,⟨⟨Z476,(R (R Z3999 u12 12) u76 76),Z7516,Z476⟩,⟨Z1288,(R (R (R Z4893 u12 12) u76 76) u127 127),Z1288,Z1288⟩,⟨(R u71 Z2021 71),(R Z5856 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u104 Z2907 104),Z6895,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z720 7),Z4307,(R Z7716 u116 116),(R u7 Z720 7)⟩,⟨(R Z1442 u84 84),(R Z5121 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2223,Z6354,Z2223,Z2223⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7049,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,Z7211,(R u65 Z68 65)⟩,⟨Z980,(R (R Z4745 u12 12) u76 76),Z980,Z980⟩,⟨Z1741,Z5371,Z1741,Z1741⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6741,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩⟩,⟨⟨(R u71 Z321 71),Z3776,(R Z7398 u80 80),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R Z4826 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1873,(R Z5671 u127 127),Z1873,Z1873⟩,⟨Z2683,Z6826,Z2683,Z2683⟩⟩,⟨⟨Z519,(R (R Z4032 u12 12) u76 76),Z7572,Z519⟩,⟨Z1346,Z4935,Z1346,Z1346⟩,⟨(R u112 (R u104 Z2074 104) 112),Z6002,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u121 Z2956 121),Z6923,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4415,Z7755,(R (R Z783 u12 12) u48 48)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5147 u84 84) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2242,Z6446,Z2242,Z2242⟩,⟨Z3372,(R Z7072 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3632,Z7258,(R Z162 u12 12)⟩,⟨Z1025,(R (R (R Z4766 u12 12) u76 76) u84 84),Z1025,Z1025⟩,⟨Z1762,Z5438,Z1762,Z1762⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6762 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z339 7),Z3830,(R (R Z7451 u80 80) u116 116),(R u7 Z339 7)⟩,⟨Z1197,(R (R Z4846 u12 12) u76 76),Z1197,Z1197⟩,⟨(R (R Z1949 u46 46) u54 54),Z5730,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6849,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z628,Z4116,(R Z7595 u116 116),Z628⟩,⟨Z1377,(R Z5011 u127 127),Z1377,Z1377⟩,⟨Z2131,(R Z6094 u116 116),Z2131,Z2131⟩,⟨(R u57 Z3031 57),Z6949,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z864,Z4484,(R Z7815 u116 116),Z864⟩,⟨Z1581,(R Z5184 u84 84),Z1581,Z1581⟩,⟨(R u112 Z2280 112),Z6554,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3422,Z7097,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,(R Z7105 u116 116),(R u1 Z5 1)⟩,⟨Z887,Z4531,Z7831,Z887⟩,⟨Z1591,(R (R Z5192 u84 84) u127 127),Z1591,Z1591⟩,⟨Z2310,(R Z6594 u116 116),Z2310,Z2310⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3642,Z7275,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1049 u53 53),(R (R Z4773 u12 12) u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1770,(R Z5463 u127 127),Z1770,Z1770⟩,⟨Z2596,Z6768,Z2596,Z2596⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3860,(R Z7465 u80 80),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1207,(R (R Z4851 u12 12) u76 76),Z1207,Z1207⟩,⟨(R u104 Z1954 104),Z5744,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6856,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z641,(R Z4132 u84 84),Z7602,Z641⟩,⟨Z1385,(R Z5035 u127 127),Z1385,Z1385⟩,⟨(R (R Z2159 u46 46) u58 58),Z6122,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),(R Z6957 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3498,(R Z7150 u116 116),(R u65 Z24 65)⟩,⟨Z919,Z4683,Z919,Z919⟩,⟨(R (R Z1657 u80 80) u128 128),Z5271,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u126 Z2380 126),(R Z6694 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z261,Z3675,Z7311,Z261⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4791 u12 12) u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1816,(R Z5580 u127 127),Z1816,Z1816⟩,⟨Z2655,Z6793,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7500,(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R Z4873 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1993 7),Z5790,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2851 u53 53),Z6884,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4188 u84 84) u127 127),(R Z7650 u116 116),(R (R Z701 u80 80) u94 94)⟩,⟨Z1405,(R Z5086 u84 84),Z1405,Z1405⟩,⟨Z2189,Z6262,Z2189,Z2189⟩,⟨(R u126 Z3204 126),(R Z7014 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3533,Z7181,(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R (R (R Z4733 u12 12) u76 76) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1712,Z5324,Z1712,Z1712⟩,⟨Z2427,Z6728,Z2427,Z2427⟩⟩,⟨⟨(R u7 Z305 7),Z3738,Z7363,(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),(R (R Z4811 u12 12) u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1846,(R Z5646 u127 127),Z1846,Z1846⟩,⟨Z2672,Z6810,Z2672,Z2672⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4010 u12 12) u76 76),Z7536,(R Z487 u76 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z4902 u12 12) u76 76) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u104 Z2059 104),(R Z5867 u127 127),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z2939 57),Z6901,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4334,Z7738,(R u71 Z745 71)⟩,⟨Z1447,(R Z5127 u84 84),Z1447,Z1447⟩,⟨Z2230,Z6374,Z2230,Z2230⟩,⟨Z3322,Z7056,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3585,Z7218,Z88⟩,⟨Z985,(R (R (R Z4751 u12 12) u76 76) u84 84),Z985,Z985⟩,⟨Z1750,(R Z5389 u127 127),Z1750,Z1750⟩,⟨(R u121 Z2535 121),Z6748,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3784,(R Z7412 u80 80),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R (R Z4832 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1897 u53 53),Z5699,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2690,Z6833,Z2690,Z2690⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4044 u12 12) u76 76),Z7581,(R Z541 u76 76)⟩,⟨Z1363,(R Z4965 u127 127),Z1363,Z1363⟩,⟨(R u57 Z2086 57),Z6034,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6932 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z823 1),Z4434,Z7769,(R u1 Z823 1)⟩,⟨Z1557,(R (R Z5156 u84 84) u127 127),Z1557,Z1557⟩,⟨(R (R Z2264 u12 12) u48 48),Z6494,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3382,Z7082,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3446,Z7125,(R u1 Z12 1)⟩,⟨Z907,(R Z4552 u127 127),(R Z7851 u116 116),Z907⟩,⟨(R Z1603 u127 127),Z5206,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2325,Z6618,Z2325,Z2325⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3649,(R Z7293 u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨(R u117 Z1062 117),(R (R Z4778 u12 12) u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1788,(R Z5480 u127 127),Z1788,Z1788⟩,⟨(R Z2610 u116 116),Z6773,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z387,Z3864,(R (R Z7472 u80 80) u116 116),Z387⟩,⟨Z1222,(R (R Z4857 u12 12) u76 76),Z1222,Z1222⟩,⟨Z1960,(R Z5751 u127 127),Z1960,Z1960⟩,⟨(R u126 Z2812 126),(R Z6861 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z649,(R Z4144 u84 84),Z7609,Z649⟩,⟨Z1389,(R Z5058 u84 84),Z1389,Z1389⟩,⟨Z2164,Z6142,Z2164,Z2164⟩,⟨(R Z3069 u127 127),(R Z6969 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R Z7156 u116 116),(R u65 Z28 65)⟩,⟨Z935,(R Z4691 u127 127),Z935,Z935⟩,⟨(R u1 Z1666 1),Z5283,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6713,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩⟩,⟨⟨Z270,Z3708,Z7322,Z270⟩,⟨Z1106,(R (R Z4797 u12 12) u76 76),Z1106,Z1106⟩,⟨Z1821,Z5602,Z1821,Z1821⟩,⟨Z2659,Z6797,Z2659,Z2659⟩⟩,⟨⟨Z440,(R (R Z3986 u12 12) u76 76),Z7506,Z440⟩,⟨(R u121 Z1270 121),(R (R Z4878 u12 12) u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5826,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2858,Z6888,Z2858,Z2858⟩⟩,⟨⟨Z705,Z4247,(R Z7695 u116 116),Z705⟩,⟨(R Z1415 u12 12),(R Z5091 u84 84),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2207,(R Z6306 u80 80),Z2207,Z2207⟩,⟨Z3231,(R Z7036 u116 116),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R Z7195 u80 80),(R u1 Z45 1)⟩,⟨Z973,(R (R Z4737 u12 12) u76 76),Z973,Z973⟩,⟨Z1724,Z5346,Z1724,Z1724⟩,⟨(R u112 Z2432 112),(R Z6733 u80 80),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u7 Z314 7),Z3752,(R Z7375 u116 116),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R (R Z4816 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1853,Z5658,Z1853,Z1853⟩,⟨Z2676,(R Z6816 u116 116),Z2676,Z2676⟩⟩,⟨⟨Z491,(R (R Z4019 u12 12) u76 76),Z7549,Z491⟩,⟨Z1328,(R Z4906 u84 84),Z1328,Z1328⟩,⟨(R u112 (R u104 Z2067 104) 112),Z5962,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u57 Z2947 57),Z6906,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4362,Z7744,(R u71 Z751 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5135 u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2235,(R Z6394 u116 116),Z2235,Z2235⟩,⟨Z3339,Z7061,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3606,Z7231,(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,(R (R (R Z4756 u12 12) u76 76) u84 84),Z989,Z989⟩,⟨Z1755,(R Z5411 u127 127),Z1755,Z1755⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6753,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3800,(R Z7426 u80 80),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u117 Z1911 117),(R Z5706 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2749 117),Z6838,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z599,(R (R (R Z4048 u12 12) u76 76) u127 127),Z7587,Z599⟩,⟨Z1369,Z4989,Z1369,Z1369⟩,⟨(R u121 Z2117 121),Z6058,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6937 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4452,Z7791,(R u65 Z847 65)⟩,⟨Z1566,(R (R Z5164 u84 84) u127 127),Z1566,Z1566⟩,⟨(R (R Z2268 u12 12) u48 48),Z6518,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3388,Z7087,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3456,Z7130,(R u1 Z16 1)⟩,⟨(R Z911 u84 84),Z4582,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1611,(R Z5221 u127 127),Z1611,Z1611⟩,⟨Z2336,Z6638,Z2336,Z2336⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3658,(R Z7298 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R (R Z4783 u12 12) u76 76) u127 127),Z1076,Z1076⟩,⟨Z1794,(R Z5502 u127 127),Z1794,Z1794⟩,⟨Z2619,Z6778,Z2619,Z2619⟩⟩,⟨⟨(R u1 Z398 1),Z3880,Z7490,(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),(R (R Z4862 u12 12) u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u104 Z1965 104),Z5776,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z2818 126),Z6868,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z653,(R Z4160 u84 84),(R Z7616 u116 116),Z653⟩,⟨Z1393,(R Z5068 u84 84),Z1393,Z1393⟩,⟨Z2175,Z6178,Z2175,Z2175⟩,⟨Z3091,Z6983,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3515,(R Z7168 u116 116),(R u65 Z32 65)⟩,⟨Z942,Z4723,Z942,Z942⟩,⟨(R u65 Z1694 65),Z5301,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2394 126),Z6717,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z292,Z3715,Z7329,Z292⟩,⟨Z1114,(R (R Z4801 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1828,(R Z5616 u127 127),Z1828,Z1828⟩,⟨(R Z2663 u116 116),Z6802,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z3991 u12 12) u76 76),Z7513,(R Z466 u12 12)⟩,⟨(R u121 Z1277 121),(R (R Z4889 u12 12) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2016 71),(R Z5837 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,Z6892,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z714 7),Z4254,Z7708,(R u7 Z714 7)⟩,⟨Z1427,(R (R Z5114 u84 84) u127 127),Z1427,Z1427⟩,⟨Z2219,(R Z6326 u80 80),Z2219,Z2219⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7042,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,Z7203,(R u65 Z65 65)⟩,⟨Z977,(R (R Z4741 u12 12) u76 76),Z977,Z977⟩,⟨Z1735,(R Z5351 u127 127),Z1735,Z1735⟩,⟨(R Z2453 u127 127),Z6738,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z3757,Z7387,(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z4823 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z1862 104),Z5666,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2680,Z6822,Z2680,Z2680⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4028 u12 12) u76 76),Z7567,(R Z515 u12 12)⟩,⟨(R Z1339 u94 94),(R (R Z4920 u84 84) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z5990,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u121 Z2952 121),Z6919,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z4392,Z7751,(R (R Z780 u12 12) u48 48)⟩,⟨Z1490,(R Z5142 u84 84),Z1490,Z1490⟩,⟨Z2239,Z6422,Z2239,Z2239⟩,⟨Z3355,(R Z7068 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3612,Z7248,(R u71 (R u65 Z127 65) 71)⟩,⟨Z995,(R (R (R Z4762 u12 12) u76 76) u84 84),Z995,Z995⟩,⟨Z1759,Z5421,Z1759,Z1759⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6758,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3823,(R Z7444 u80 80),(R u7 Z335 7)⟩,⟨Z1183,(R (R Z4841 u12 12) u76 76),Z1183,Z1183⟩,⟨Z1931,Z5715,Z1931,Z1931⟩,⟨(R u117 Z2761 117),Z6844,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z623,Z4104,Z7591,Z623⟩,⟨Z1374,Z4999,Z1374,Z1374⟩,⟨(R u121 Z2125 121),Z6078,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3021 57),Z6946,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4466 u127 127),(R Z7801 u116 116),(R u65 Z854 65)⟩,⟨Z1578,(R Z5180 u84 84),Z1578,Z1578⟩,⟨(R u112 Z2274 112),Z6538,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3415,(R Z7093 u116 116),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3471,Z7141,(R u65 Z20 65)⟩,⟨Z915,(R Z4619 u127 127),Z915,Z915⟩,⟨Z1637,Z5256,Z1637,Z1637⟩,⟨(R Z2345 u125 125),Z6658,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3666,(R (R Z7305 u80 80) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R (R Z4787 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1808,Z5516,Z1808,Z1808⟩,⟨Z2635,(R Z6782 u80 80),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z421 65),Z3931,Z7495,(R u65 Z421 65)⟩,⟨(R Z1233 u84 84),(R (R (R Z4867 u12 12) u76 76) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z1975,(R Z5782 u127 127),Z1975,Z1975⟩,⟨Z2842,Z6878,Z2842,Z2842⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4180 u84 84),(R Z7632 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1398,(R Z5073 u84 84),Z1398,Z1398⟩,⟨Z2185,Z6218,Z2185,Z2185⟩,⟨(R (R Z3119 u116 116) u128 128),Z7005,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3522,Z7175,(R u1 Z36 1)⟩,⟨Z961,(R Z4728 u127 127),Z961,Z961⟩,⟨(R u65 Z1701 65),(R Z5312 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2420,Z6721,Z2420,Z2420⟩⟩,⟨⟨Z296,Z3729,(R Z7351 u116 116),Z296⟩,⟨(R Z1123 u94 94),(R (R Z4805 u12 12) u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1838,(R Z5631 u127 127),Z1838,Z1838⟩,⟨Z2668,Z6806,Z2668,Z2668⟩⟩,⟨⟨Z483,(R (R Z4002 u12 12) u76 76),Z7518,Z483⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z4895 u12 12) u76 76),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u71 Z2022 71),Z5860,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2908,Z6897,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z722 7),(R Z4311 u127 127),(R Z7728 u116 116),(R u7 Z722 7)⟩,⟨(R Z1443 u76 76),(R Z5122 u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2224,Z6358,Z2224,Z2224⟩,⟨Z3317,Z7050,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,Z7212,(R u65 Z69 65)⟩,⟨Z981,(R (R Z4746 u12 12) u76 76),Z981,Z981⟩,⟨Z1743,(R Z5372 u127 127),Z1743,Z1743⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6742,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩⟩,⟨⟨(R u71 Z322 71),Z3778,(R Z7399 u80 80),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R Z4827 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1876,Z5693,Z1876,Z1876⟩,⟨Z2684,(R Z6827 u116 116),Z2684,Z2684⟩⟩,⟨⟨Z531,(R (R Z4037 u12 12) u76 76),Z7575,Z531⟩,⟨Z1347,Z4946,Z1347,Z1347⟩,⟨(R u104 Z2075 104),Z6006,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u121 Z2957 121),Z6924,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z4419 u127 127),(R Z7757 u116 116),(R (R Z784 u12 12) u48 48)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5151 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2244,Z6450,Z2244,Z2244⟩,⟨Z3373,(R Z7073 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3633,Z7261,(R Z163 u12 12)⟩,⟨Z1044,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z1044,Z1044⟩,⟨Z1763,Z5440,Z1763,Z1763⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6764 u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z3833,(R Z7454 u80 80),(R u7 Z340 7)⟩,⟨Z1200,(R (R Z4847 u12 12) u76 76),Z1200,Z1200⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5738,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6850,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z629,(R Z4120 u127 127),Z7596,Z629⟩,⟨Z1378,Z5019,Z1378,Z1378⟩,⟨Z2136,Z6102,Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z6950,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z875,Z4506,(R Z7817 u116 116),Z875⟩,⟨Z1582,(R Z5185 u84 84),Z1582,Z1582⟩,⟨Z2282,Z6558,Z2282,Z2282⟩,⟨Z3424,Z7098,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,Z7111,(R u1 Z6 1)⟩,⟨Z895,Z4543,(R Z7838 u116 116),Z895⟩,⟨Z1600,Z5193,Z1600,Z1600⟩,⟨(R (R Z2318 u46 46) u61 61),Z6602,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R Z189 u76 76),Z3644,(R Z7276 u116 116),(R Z189 u76 76)⟩,⟨(R u117 Z1053 117),(R (R Z4774 u12 12) u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1771,(R Z5472 u127 127),Z1771,Z1771⟩,⟨Z2605,Z6769,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z366 71),Z3861,(R (R Z7466 u80 80) u116 116),(R u71 Z366 71)⟩,⟨Z1210,(R (R Z4853 u12 12) u76 76),Z1210,Z1210⟩,⟨Z1955,Z5745,Z1955,Z1955⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6857,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z644,(R Z4136 u84 84),(R Z7603 u116 116),Z644⟩,⟨Z1386,Z5045,Z1386,Z1386⟩,⟨(R Z2160 u58 58),Z6126,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3058 121),Z6960,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3500,Z7152,(R u65 Z25 65)⟩,⟨Z922,Z4684,Z922,Z922⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5274,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2382 126),Z6698,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z267,Z3677,Z7313,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4793 u12 12) u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1817,(R Z5585 u127 127),Z1817,Z1817⟩,⟨Z2656,Z6794,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7501,(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R (R Z4874 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1995 7),Z5793,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2852 117),Z6885,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4200,(R Z7683 u116 116),(R (R Z702 u80 80) u94 94)⟩,⟨Z1407,(R (R Z5087 u84 84) u127 127),Z1407,Z1407⟩,⟨Z2194,Z6266,Z2194,Z2194⟩,⟨(R u126 Z3205 126),Z7018,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3534,Z7184,(R u1 Z41 1)⟩,⟨Z969,(R (R Z4734 u12 12) u76 76),Z969,Z969⟩,⟨Z1713,(R Z5326 u127 127),Z1713,Z1713⟩,⟨(R u112 Z2428 112),(R Z6729 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u7 Z306 7),Z3739,Z7367,(R u7 Z306 7)⟩,⟨Z1129,(R (R (R Z4812 u12 12) u76 76) u127 127),Z1129,Z1129⟩,⟨Z1848,Z5650,Z1848,Z1848⟩,⟨Z2673,Z6811,Z2673,Z2673⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4011 u12 12) u76 76),(R Z7537 u116 116),(R Z488 u76 76)⟩,⟨Z1316,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1316,Z1316⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z5872 u127 127),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u57 Z2941 57),Z6903,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4340,(R Z7739 u116 116),(R u71 Z746 71)⟩,⟨Z1461,(R Z5128 u84 84),Z1461,Z1461⟩,⟨Z2232,Z6378,Z2232,Z2232⟩,⟨Z3323,Z7058,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3589,Z7220,(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,(R (R (R Z4752 u12 12) u76 76) u84 84),Z986,Z986⟩,⟨Z1752,Z5395,Z1752,Z1752⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6750,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3789,(R Z7413 u80 80),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R Z4833 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u117 Z1900 117),Z5700,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2692,Z6835,Z2692,Z2692⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4045 u12 12) u76 76) u127 127),Z7584,(R Z543 u76 76)⟩,⟨Z1364,Z4966,Z1364,Z1364⟩,⟨(R u57 Z2089 57),(R Z6042 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6933 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4440,(R Z7774 u116 116),(R u65 Z840 65)⟩,⟨Z1560,(R Z5159 u84 84),Z1560,Z1560⟩,⟨(R (R Z2265 u12 12) u48 48),Z6502,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3384,Z7084,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3447,(R Z7126 u116 116),(R u1 Z13 1)⟩,⟨Z908,Z4554,(R Z7852 u116 116),Z908⟩,⟨(R Z1604 u127 127),(R Z5207 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2330,(R Z6622 u116 116),Z2330,Z2330⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3651,(R Z7294 u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨(R u117 Z1064 117),(R (R Z4779 u12 12) u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1789,Z5486,Z1789,Z1789⟩,⟨Z2611,Z6775,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z389 1),Z3866,(R (R Z7484 u80 80) u116 116),(R u1 Z389 1)⟩,⟨Z1223,(R (R (R Z4858 u12 12) u76 76) u127 127),Z1223,Z1223⟩,⟨(R u104 Z1961 104),(R Z5752 u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z2813 126),Z6865,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z650,(R Z4148 u84 84),(R Z7610 u116 116),Z650⟩,⟨Z1390,(R Z5060 u84 84),Z1390,Z1390⟩,⟨Z2166,Z6158,Z2166,Z2166⟩,⟨Z3071,Z6973,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,Z7160,(R u65 Z29 65)⟩,⟨Z938,(R Z4692 u127 127),Z938,Z938⟩,⟨(R u1 Z1672 1),(R Z5284 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6714,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩⟩,⟨⟨Z287,Z3710,Z7323,Z287⟩,⟨Z1108,(R (R (R Z4798 u12 12) u76 76) u127 127),Z1108,Z1108⟩,⟨Z1822,(R Z5607 u127 127),Z1822,Z1822⟩,⟨(R Z2660 u116 116),Z6798,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z459,(R (R Z3987 u12 12) u76 76),Z7508,Z459⟩,⟨(R u121 Z1271 121),(R (R Z4880 u12 12) u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5827 u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u117 Z2863 117),Z6889,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z707 7),Z4248,Z7701,(R u7 Z707 7)⟩,⟨(R Z1419 u12 12),(R Z5096 u84 84),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2210,(R Z6310 u80 80),Z2210,Z2210⟩,⟨(R Z3237 u61 61),Z7037,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3548,(R Z7199 u80 80),(R u65 Z62 65)⟩,⟨Z974,(R (R Z4738 u12 12) u76 76),Z974,Z974⟩,⟨Z1726,Z5347,Z1726,Z1726⟩,⟨(R u112 Z2434 112),Z6734,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u7 Z315 7),Z3754,Z7379,(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R Z4817 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1855 104),Z5660,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2677,Z6817,Z2677,Z2677⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4025 u12 12) u76 76),(R Z7550 u116 116),(R Z492 u76 76)⟩,⟨(R Z1336 u94 94),(R Z4908 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u104 Z2068 104),(R Z5970 u80 80),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6913,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z754 u80 80),Z4363,(R Z7746 u116 116),(R Z754 u80 80)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5136 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2236,Z6398,Z2236,Z2236⟩,⟨Z3351,Z7064,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3609,Z7234,(R u71 (R u65 Z115 65) 71)⟩,⟨Z990,(R (R (R Z4757 u12 12) u76 76) u84 84),Z990,Z990⟩,⟨Z1756,Z5415,Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6755,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3818,(R Z7427 u80 80),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R (R Z4838 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u117 Z1914 117),(R Z5707 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2755 117),Z6839,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z609,(R Z4052 u84 84),Z7588,Z609⟩,⟨Z1370,(R Z4990 u127 127),Z1370,Z1370⟩,⟨(R u121 Z2119 121),Z6062,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,(R Z6938 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z849 65),Z4458,(R Z7792 u116 116),(R u65 Z849 65)⟩,⟨Z1568,(R Z5167 u84 84),Z1568,Z1568⟩,⟨(R u112 Z2269 112),Z6522,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3390,Z7088,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3458,Z7134,(R u1 Z17 1)⟩,⟨(R Z912 u84 84),Z4583,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1612,Z5241,Z1612,Z1612⟩,⟨Z2339,Z6642,Z2339,Z2339⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3661,(R Z7299 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z4784 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1797,Z5506,Z1797,Z1797⟩,⟨Z2620,(R Z6779 u80 80),Z2620,Z2620⟩⟩,⟨⟨(R u1 Z401 1),Z3881,Z7491,(R u1 Z401 1)⟩,⟨(R Z1230 u84 84),(R (R Z4863 u12 12) u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u104 Z1966 104),Z5777,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2825,Z6870,Z2825,Z2825⟩⟩,⟨⟨Z654,(R Z4168 u84 84),(R Z7628 u116 116),Z654⟩,⟨Z1394,(R Z5070 u84 84),Z1394,Z1394⟩,⟨Z2177,Z6194,Z2177,Z2177⟩,⟨(R Z3095 u58 58),Z6988,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3517,(R Z7170 u116 116),(R u65 Z33 65)⟩,⟨Z943,Z4724,Z943,Z943⟩,⟨(R u65 Z1695 65),(R Z5302 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,Z6718,Z2401,Z2401⟩⟩,⟨⟨Z293,Z3716,Z7333,Z293⟩,⟨Z1115,(R (R Z4802 u12 12) u76 76),Z1115,Z1115⟩,⟨Z1832,(R Z5624 u127 127),Z1832,Z1832⟩,⟨(R Z2664 u116 116),Z6803,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z472,(R (R Z3992 u12 12) u76 76),Z7514,Z472⟩,⟨(R u121 Z1279 121),(R (R Z4891 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2018 71),Z5854,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2885,Z6893,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z716 7),Z4264,(R Z7710 u116 116),(R u7 Z716 7)⟩,⟨Z1433,(R Z5115 u84 84),Z1433,Z1433⟩,⟨Z2220,(R (R Z6342 u80 80) u116 116),Z2220,Z2220⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7043,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,Z7204,(R u65 Z66 65)⟩,⟨Z978,(R (R Z4742 u12 12) u76 76),Z978,Z978⟩,⟨Z1736,(R Z5362 u127 127),Z1736,Z1736⟩,⟨(R u112 Z2481 112),Z6739,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u71 Z319 71),Z3763,(R Z7393 u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z4824 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1868 u116 116),Z5669,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2681,Z6823,Z2681,Z2681⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4030 u12 12) u76 76),Z7568,(R Z517 u12 12)⟩,⟨(R Z1340 u94 94),Z4921,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u104 Z2072 104),Z5994,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2953 121),Z6920,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z4400,(R Z7752 u116 116),(R (R Z781 u12 12) u48 48)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5143 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2240,Z6434,Z2240,Z2240⟩,⟨Z3357,(R Z7069 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z7253,Z141⟩,⟨Z1023,(R (R (R Z4763 u12 12) u76 76) u84 84),Z1023,Z1023⟩,⟨Z1760,Z5426,Z1760,Z1760⟩,⟨Z2560,Z6760,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z336 7),Z3824,(R Z7446 u80 80),(R u7 Z336 7)⟩,⟨Z1193,(R (R Z4843 u12 12) u76 76),Z1193,Z1193⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5716 u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u117 Z2764 117),(R Z6846 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z625,Z4112,Z7593,Z625⟩,⟨Z1375,Z5000,Z1375,Z1375⟩,⟨(R u121 Z2126 121),Z6086,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),Z6947,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4467 u127 127),Z7812,(R u65 Z856 65)⟩,⟨Z1579,(R Z5181 u84 84),Z1579,Z1579⟩,⟨Z2276,Z6542,Z2276,Z2276⟩,⟨Z3417,Z7094,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R Z7143 u116 116),(R u65 Z21 65)⟩,⟨(R Z916 u84 84),Z4643,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5257 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2346 u125 125),(R Z6666 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3668,Z7307,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z4788 u12 12) u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1813,Z5537,Z1813,Z1813⟩,⟨Z2637,(R Z6785 u80 80),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3974 u12 12) u76 76),Z7497,(R u65 Z422 65)⟩,⟨(R Z1234 u84 84),(R (R Z4868 u12 12) u76 76),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z1977,Z5786,Z1977,Z1977⟩,⟨(R Z2848 u53 53),(R Z6879 u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z683,(R Z4183 u84 84),Z7634,Z683⟩,⟨Z1399,(R Z5075 u84 84),Z1399,Z1399⟩,⟨Z2186,(R Z6226 u116 116),Z2186,Z2186⟩,⟨(R Z3120 u128 128),(R Z7007 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,Z7177,(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z4730 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u65 Z1703 65),Z5314,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2423 u48 48),Z6724,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨Z297,Z3732,Z7353,Z297⟩,⟨(R Z1124 u94 94),(R (R Z4807 u12 12) u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1839 u40 40),Z5638,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2669,Z6807,Z2669,Z2669⟩⟩,⟨⟨Z484,(R (R Z4003 u12 12) u76 76),(R Z7520 u116 116),Z484⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z4896 u12 12) u76 76),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u71 Z2023 71),(R Z5861 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u104 Z2914 104),Z6898,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4312 u127 127),(R Z7732 u116 116),(R u7 Z723 7)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5124 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2225,Z6362,Z2225,Z2225⟩,⟨Z3318,(R Z7051 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,Z7215,(R u65 Z70 65)⟩,⟨Z982,(R (R Z4748 u12 12) u76 76),Z982,Z982⟩,⟨Z1744,Z5376,Z1744,Z1744⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6744,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z3780,(R Z7400 u80 80),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R (R Z4828 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1893,Z5695,Z1893,Z1893⟩,⟨Z2685,Z6829,Z2685,Z2685⟩⟩,⟨⟨Z535,(R (R Z4038 u12 12) u76 76),(R Z7576 u116 116),Z535⟩,⟨Z1349,Z4950,Z1349,Z1349⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6014,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u121 Z2961 121),Z6925,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z811,(R Z4420 u127 127),Z7763,Z811⟩,⟨(R Z1499 u125 125),(R Z5152 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2245,Z6454,Z2245,Z2245⟩,⟨Z3375,(R Z7074 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z164,Z3635,Z7262,Z164⟩,⟨(R Z1046 u53 53),(R (R Z4768 u12 12) u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1764,Z5441,Z1764,Z1764⟩,⟨(R Z2584 u58 58),Z6765,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z3841,(R Z7457 u80 80),(R u7 Z342 7)⟩,⟨Z1201,(R (R (R Z4848 u12 12) u76 76) u127 127),Z1201,Z1201⟩,⟨(R u104 Z1951 104),Z5740,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6852,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z631,(R Z4124 u84 84),Z7598,Z631⟩,⟨Z1379,Z5021,Z1379,Z1379⟩,⟨Z2140,Z6106,Z2140,Z2140⟩,⟨(R u57 Z3033 57),Z6951,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z877,Z4507,Z7827,Z877⟩,⟨Z1584,(R (R Z5186 u84 84) u127 127),Z1584,Z1584⟩,⟨(R u112 Z2285 112),(R Z6562 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3425,Z7100,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3443,Z7121,(R u1 Z7 1)⟩,⟨Z897,Z4547,(R Z7842 u116 116),Z897⟩,⟨(R Z1601 u127 127),Z5195,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6606,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R Z190 u84 84),Z3645,(R Z7288 u116 116),(R Z190 u84 84)⟩,⟨(R u117 Z1056 117),(R (R Z4775 u12 12) u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1773,Z5473,Z1773,Z1773⟩,⟨(R Z2607 u116 116),Z6770,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3862,(R Z7468 u80 80),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1212,(R (R Z4854 u12 12) u76 76),Z1212,Z1212⟩,⟨Z1957,(R Z5746 u127 127),Z1957,Z1957⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6859,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z646,(R Z4140 u84 84),Z7605,Z646⟩,⟨Z1387,(R Z5046 u127 127),Z1387,Z1387⟩,⟨(R (R Z2161 u46 46) u58 58),Z6130,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z6961,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3501,Z7154,(R u65 Z26 65)⟩,⟨Z926,Z4687,Z926,Z926⟩,⟨Z1659,Z5275,Z1659,Z1659⟩,⟨(R u126 Z2384 126),(R Z6702 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z268,Z3679,(R Z7318 u116 116),Z268⟩,⟨Z1103,(R (R Z4794 u12 12) u76 76),Z1103,Z1103⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨Z2657,Z6795,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z3980 u12 12) u76 76) u84 84),Z7503,(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1996 7),(R Z5815 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2854 117),(R Z6886 u80 80),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R Z703 u94 94),Z4211,Z7688,(R Z703 u94 94)⟩,⟨Z1409,(R Z5088 u84 84),Z1409,Z1409⟩,⟨Z2196,(R Z6286 u116 116),Z2196,Z2196⟩,⟨(R u126 Z3207 126),(R Z7020 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3545,Z7185,(R u1 Z42 1)⟩,⟨Z971,(R (R Z4735 u12 12) u76 76),Z971,Z971⟩,⟨Z1714,Z5327,Z1714,Z1714⟩,⟨(R u112 Z2429 112),Z6731,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u7 Z308 7),Z3741,(R Z7368 u116 116),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R (R Z4813 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1849 104),(R Z5651 u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2674,Z6814,Z2674,Z2674⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4012 u12 12) u76 76),Z7542,(R Z489 u76 76)⟩,⟨Z1317,(R Z4904 u84 84),Z1317,Z1317⟩,⟨(R u104 Z2062 104),Z5954,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 Z2945 57),Z6904,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4346,Z7740,(R u71 Z748 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5132 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2233,Z6386,Z2233,Z2233⟩,⟨Z3326,Z7059,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,(R Z7225 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z987,(R (R (R Z4753 u12 12) u76 76) u84 84),Z987,Z987⟩,⟨Z1753,Z5406,Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z6751,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3792,(R Z7416 u80 80),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R Z4835 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u117 Z1903 117),(R Z5701 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2746 117),Z6836,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4046 u12 12) u76 76) u127 127),Z7585,(R Z544 u76 76)⟩,⟨Z1365,(R Z4978 u127 127),Z1365,Z1365⟩,⟨(R u121 Z2112 121),Z6046,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6934 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4448,Z7778,(R u65 Z843 65)⟩,⟨Z1562,(R Z5162 u84 84),Z1562,Z1562⟩,⟨(R Z2266 u12 12),Z6506,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3385,Z7085,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3449,Z7128,(R u1 Z14 1)⟩,⟨Z909,Z4566,Z909,Z909⟩,⟨(R Z1605 u127 127),Z5216,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2332,Z6626,Z2332,Z2332⟩⟩,⟨⟨Z194,Z3653,(R Z7295 u80 80),Z194⟩,⟨(R u117 Z1067 117),(R (R Z4781 u12 12) u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1790,Z5496,Z1790,Z1790⟩,⟨(R Z2612 u116 116),Z6776,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3868,(R (R Z7488 u80 80) u116 116),(R u1 Z392 1)⟩,⟨Z1224,(R (R Z4859 u12 12) u76 76),Z1224,Z1224⟩,⟨(R u104 Z1962 104),Z5753,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z2815 126),Z6866,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z651,(R Z4150 u84 84),Z7614,Z651⟩,⟨Z1391,(R Z5063 u84 84),Z1391,Z1391⟩,⟨Z2171,(R Z6162 u116 116),Z2171,Z2171⟩,⟨(R u64 Z3088 64),Z6978,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3509,(R Z7161 u116 116),(R u65 Z30 65)⟩,⟨Z940,Z4704,Z940,Z940⟩,⟨(R u65 Z1689 65),Z5290,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2391 126),Z6715,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z289,Z3712,Z7325,Z289⟩,⟨Z1109,(R (R Z4799 u12 12) u76 76),Z1109,Z1109⟩,⟨Z1826,Z5614,Z1826,Z1826⟩,⟨(R Z2661 u116 116),Z6799,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z3988 u12 12) u76 76),(R Z7510 u116 116),(R Z461 u12 12)⟩,⟨(R u121 Z1274 121),(R (R Z4881 u12 12) u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5835,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u117 Z2864 117),Z6890,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4251 u127 127),(R Z7703 u116 116),(R u7 Z710 7)⟩,⟨Z1421,(R (R Z5101 u84 84) u127 127),Z1421,Z1421⟩,⟨Z2216,(R Z6318 u80 80),Z2216,Z2216⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7038 u80 80),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3550,(R (R Z7200 u80 80) u116 116),(R u65 Z63 65)⟩,⟨Z975,(R (R Z4739 u12 12) u76 76),Z975,Z975⟩,⟨Z1729,Z5349,Z1729,Z1729⟩,⟨Z2438,Z6735,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z316 7),Z3755,(R Z7381 u116 116),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R Z4820 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z1857 104),Z5661,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2678,Z6818,Z2678,Z2678⟩⟩,⟨⟨Z493,(R (R Z4026 u12 12) u76 76),(R Z7562 u116 116),Z493⟩,⟨(R Z1337 u94 94),(R Z4915 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u104 Z2069 104),Z5974,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z2949 121),(R Z6915 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z761,Z4372,Z7747,Z761⟩,⟨Z1485,(R (R Z5137 u84 84) u127 127),Z1485,Z1485⟩,⟨Z2237,Z6410,Z2237,Z2237⟩,⟨Z3352,Z7065,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3610,Z7241,(R u71 (R u65 Z125 65) 71)⟩,⟨Z992,(R (R (R Z4758 u12 12) u76 76) u84 84),Z992,Z992⟩,⟨Z1757,(R Z5416 u127 127),Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z6756,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3821,(R Z7437 u80 80),(R u71 Z333 71)⟩,⟨Z1177,(R (R Z4839 u12 12) u76 76),Z1177,Z1177⟩,⟨Z1919,Z5712,Z1919,Z1919⟩,⟨(R u117 Z2757 117),Z6840,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z620,Z4064,Z7589,Z620⟩,⟨Z1372,Z4993,Z1372,Z1372⟩,⟨(R u121 Z2121 121),Z6070,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3019 57),(R Z6939 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4462,Z7799,(R u65 Z851 65)⟩,⟨Z1574,(R Z5170 u84 84),Z1574,Z1574⟩,⟨Z2271,(R Z6526 u116 116),Z2271,Z2271⟩,⟨Z3412,Z7091,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3469,(R Z7135 u116 116),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),Z4584,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1614,Z5245,Z1614,Z1614⟩,⟨(R Z2342 u125 125),(R Z6646 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3663,(R Z7300 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R Z4785 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1799,(R Z5507 u127 127),Z1799,Z1799⟩,⟨Z2623,(R Z6780 u80 80),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3895 u12 12) u76 76),Z7493,(R u65 Z415 65)⟩,⟨(R Z1231 u84 84),(R (R Z4865 u12 12) u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z1968,(R Z5778 u127 127),Z1968,Z1968⟩,⟨Z2830,Z6871,Z2830,Z2830⟩⟩,⟨⟨Z657,(R Z4172 u84 84),(R Z7630 u116 116),Z657⟩,⟨Z1395,(R Z5071 u84 84),Z1395,Z1395⟩,⟨Z2180,Z6202,Z2180,Z2180⟩,⟨Z3107,(R Z6990 u116 116),Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R Z7172 u116 116),(R u65 Z34 65)⟩,⟨Z954,(R Z4726 u127 127),Z954,Z954⟩,⟨(R u65 Z1698 65),Z5310,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2413,Z6719,Z2413,Z2413⟩⟩,⟨⟨Z294,Z3725,(R Z7341 u116 116),Z294⟩,⟨Z1118,(R (R Z4803 u12 12) u76 76),Z1118,Z1118⟩,⟨Z1833,Z5629,Z1833,Z1833⟩,⟨Z2665,(R Z6804 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z473,(R (R Z3996 u12 12) u76 76),Z7515,Z473⟩,⟨(R u121 Z1280 121),(R (R Z4892 u12 12) u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2019 71),Z5855,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z2896 64),Z6894,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4303,Z7714,(R u7 Z719 7)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5116 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2222,Z6350,Z2222,Z2222⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7046,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,Z7208,(R u65 Z67 65)⟩,⟨Z979,(R (R Z4743 u12 12) u76 76),Z979,Z979⟩,⟨Z1740,Z5368,Z1740,Z1740⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6740,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩⟩,⟨⟨(R u71 Z320 71),Z3775,Z7394,(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1871,Z5670,Z1871,Z1871⟩,⟨Z2682,Z6825,Z2682,Z2682⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4031 u12 12) u76 76),Z7569,(R Z518 u12 12)⟩,⟨Z1341,Z4931,Z1341,Z1341⟩,⟨(R u112 (R u104 Z2073 104) 112),Z5998,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u121 Z2955 121),Z6922,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z782 u48 48),Z4404,Z7753,(R Z782 u48 48)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5146 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2241,(R Z6442 u116 116),Z2241,Z2241⟩,⟨Z3359,(R Z7070 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z160,Z3620,(R Z7255 u116 116),Z160⟩,⟨Z1024,(R (R (R Z4765 u12 12) u76 76) u84 84),Z1024,Z1024⟩,⟨Z1761,Z5433,Z1761,Z1761⟩,⟨Z2576,Z6761,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z337 7),Z3825,(R Z7449 u80 80),(R u7 Z337 7)⟩,⟨Z1195,(R (R Z4844 u12 12) u76 76),Z1195,Z1195⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5723,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6848,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z626,Z4115,Z7594,Z626⟩,⟨Z1376,(R Z5001 u127 127),Z1376,Z1376⟩,⟨(R u121 Z2128 121),Z6090,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3029 57),Z6948,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z859,Z4473,(R Z7813 u116 116),Z859⟩,⟨Z1580,(R (R Z5182 u84 84) u127 127),Z1580,Z1580⟩,⟨(R u112 Z2279 112),Z6546,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3420,Z7096,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3473,Z7145,(R u65 Z22 65)⟩,⟨Z917,Z4644,Z917,Z917⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5262,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2347 u125 125),Z6670,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3670,Z7308,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4789 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1814,(R Z5541 u127 127),Z1814,Z1814⟩,⟨Z2651,(R Z6786 u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3975 u12 12) u76 76),Z7498,(R u65 Z424 65)⟩,⟨Z1235,(R (R Z4870 u12 12) u76 76),Z1235,Z1235⟩,⟨(R u7 Z1990 7),(R Z5787 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2849 u53 53),(R Z6881 u116 116),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z696,(R Z4184 u84 84),Z7639,Z696⟩,⟨Z1401,(R Z5077 u84 84),Z1401,Z1401⟩,⟨Z2187,Z6238,Z2187,Z2187⟩,⟨(R Z3121 u116 116),Z7009,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3530,Z7178,(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R Z4731 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u65 Z1704 65),Z5316,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2425 u48 48),Z6725,(R Z2425 u48 48),(R Z2425 u48 48)⟩⟩,⟨⟨Z298,Z3733,Z7358,Z298⟩,⟨(R Z1126 u94 94),(R (R Z4808 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1843 u40 40),Z5640,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2670,Z6808,Z2670,Z2670⟩⟩,⟨⟨Z485,(R (R Z4004 u12 12) u76 76),Z7521,Z485⟩,⟨(R Z1312 u58 58),(R (R (R Z4897 u12 12) u76 76) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u104 Z2057 104),(R Z5862 u127 127),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u104 Z2920 104),(R Z6899 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z725 7),Z4316,Z7733,(R u7 Z725 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5125 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2226,Z6366,Z2226,Z2226⟩,⟨Z3319,Z7054,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,Z7216,(R u65 Z71 65)⟩,⟨Z983,(R (R Z4749 u12 12) u76 76),Z983,Z983⟩,⟨Z1746,Z5379,Z1746,Z1746⟩,⟨Z2507,Z6745,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z325 71),Z3782,(R Z7404 u80 80),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R (R Z4829 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1894 u53 53),Z5696,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2686,Z6830,Z2686,Z2686⟩⟩,⟨⟨Z538,(R (R Z4039 u12 12) u76 76),Z7578,Z538⟩,⟨Z1358,Z4952,Z1358,Z1358⟩,⟨(R u104 Z2079 104),(R Z6022 u116 116),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u121 Z2962 121),Z6926,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4422,(R Z7764 u116 116),(R u1 Z814 1)⟩,⟨Z1553,(R Z5154 u84 84),Z1553,Z1553⟩,⟨Z2250,Z6478,Z2250,Z2250⟩,⟨Z3376,(R Z7075 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3637,(R Z7263 u116 116),(R Z165 u12 12)⟩,⟨(R Z1047 u53 53),(R (R Z4769 u12 12) u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1765,(R Z5442 u127 127),Z1765,Z1765⟩,⟨(R (R Z2585 u54 54) u58 58),Z6766,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z3854,(R Z7461 u80 80),(R u71 Z361 71)⟩,⟨Z1203,(R (R Z4849 u12 12) u76 76),Z1203,Z1203⟩,⟨(R u104 Z1952 104),Z5741,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6853,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z632,(R Z4130 u84 84),Z7599,Z632⟩,⟨Z1381,Z5027,Z1381,Z1381⟩,⟨Z2151,(R Z6110 u80 80),Z2151,Z2151⟩,⟨(R u121 Z3046 121),Z6953,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z879,Z4508,(R Z7828 u116 116),Z879⟩,⟨Z1585,(R Z5190 u84 84),Z1585,Z1585⟩,⟨(R Z2292 u76 76),Z6570,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3427,Z7103,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41000 ok41000)
