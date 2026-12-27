import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s29056 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620398571544) (lf 57349) (lf 57349)) (node (lf 8191210140627507527822) (lf 7600923335263932383260) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 516143) (lf 860278798225293332) (lf 516143) (lf 516143)) (node (lf 2105585) (lf 747687702123823140) (lf 2105585) (lf 2105585))) (node (node (lf 900799099506311300) (lf 918836589504331834) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57728185999397) (lf 1117002666804314152) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053955576194228362) (lf 105015306551346) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 2056427) (lf 7453313361573549899818) (lf 2056427) (lf 2056427))) (node (node (lf 3422724115) (lf 9150449830861283524624) (lf 3422724115) (lf 3422724115)) (node (lf 133603213615283) (lf 6863008549512073887796) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106587207) (lf 6125057697579801018376) (lf 48934106587207) (lf 48934106587207)) (node (lf 3195157) (lf 990907373722501202) (lf 3195157) (lf 3195157))) (node (node (lf 101715094462613) (lf 9150422813661565763608) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 7896134315027861192776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 133056612319394) (lf 8117333081340843999244) (lf 133056612319394) (lf 133056612319394)) (lf 3244363))) (node (node (node (lf 872488965) (lf 1116982328255512604) (lf 872488965) (lf 872488965)) (node (lf 12953329809) (lf 8855364982673246896156) (lf 12953329809) (lf 12953329809)) (node (lf 1679561) (lf 1004393987374891044) (lf 1679561) (lf 1679561)) (node (lf 2007157) (lf 8117369123332002562084) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 927853684363739212) (lf 13624500363) (lf 13624500363)) (node (lf 837765199679471754) (lf 1116988373152940076) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 122609640030268) (lf 1695823) (lf 1695823)) (node (lf 2105591) (lf 7305739413381651562546) (lf 2105591) (lf 2105591))) (node (node (lf 29139004465171) (lf 9150548910053085855760) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987412501) (lf 8043699249423435006004) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426882073) (lf 8117315064743311228936) (lf 66526426882073) (lf 66526426882073)) (lf 3522847)) (node (node (lf 10537361555) (lf 8855355973274968883224) (lf 10537361555) (lf 10537361555)) (node (lf 66524279119913) (lf 9150548943038434689100) (lf 66524279119913) (lf 66524279119913)) (node (lf 62129454243881) (lf 990868890010189836) (lf 62129454243881) (lf 62129454243881)) (lf 3514795))) (node (node (node (lf 1105927) (lf 98966985670700) (lf 1105927) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 136347495268392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007083520135) (lf 860280998456541222) (lf 127007083520135) (lf 127007083520135)) (node (lf 8121147447) (lf 891802892078989348) (lf 8121147447) (lf 8121147447))) (node (node (lf 112709673787525) (lf 6862891436130552741904) (lf 112709673787525) (lf 112709673787525)) (node (lf 11142112669538808283150) (lf 1116992771199516716) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 630857) (lf 122609103339594) (lf 630857) (lf 630857)) (node (lf 8658034753) (lf 1098976173398753330) (lf 8658034753) (lf 8658034753))) (node (node (lf 10268876933) (lf 900803493189976088) (lf 10268876933) (lf 10268876933)) (node (lf 134702322573477) (lf 7379562422871689527354) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956382669815962) (lf 891787498916200456) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359023)) (node (node (lf 85835946946058649289785356) (lf 981870486713860124) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 864792845495992472) (lf 1004392885984198664) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925323) (lf 765693304540315668) (lf 1925323) (lf 1925323)) (lf 3277173))) (node (node (node (lf 40133852274697) (lf 918829992434565166) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811084653856798556166) (lf 864793387331960872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745161) (lf 105014501376038) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528305946681) (lf 7305739406784581795878) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11745222795) (lf 1080943082922672144) (lf 11745222795) (lf 11745222795)) (node (lf 16107700398) (lf 1080973869248479276) (lf 16107700398) (lf 16107700398)) (node (lf 16309248211) (lf 134155384815720) (lf 16309248211) (lf 16309248211)) (node (lf 3318163) (lf 9003002001051137835064) (lf 3318163) (lf 3318163))) (node (node (lf 12282159239) (lf 981868287690637336) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407855638) (lf 8855337980866691924032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761945) (lf 7748371178268217606156) (lf 761945) (lf 761945)) (lf 3350935)) (node (node (lf 221199) (lf 7084360458003596869660) (lf 221199) (lf 221199)) (node (lf 1126004372998078618) (lf 1004384090159480844) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449731119) (lf 945837291111677972) (lf 7449731119) (lf 7449731119)) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837759151089598488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 270365) (lf 7600959364060951412764) (lf 270365) (lf 270365)) (node (lf 1564847) (lf 1004403881905946644) (lf 1564847) (lf 1564847)) (node (lf 7986896947) (lf 747687705076613156) (lf 7986896947) (lf 7986896947))) (node (node (lf 1138699) (lf 1116994973108994106) (lf 1138699) (lf 1138699)) (node (lf 10920940896786378440740) (lf 1080976068271767592) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6241755211) (lf 105015708975160) (lf 6241755211) (lf 6241755211)) (node (lf 16846250171) (lf 93464394432554) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 8855337954478412857360) (lf 5570453523) (lf 5570453523)) (node (lf 8929061900174174208146) (lf 7600896326860307644468) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12618104419557713690646) (lf 738665109706276872) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3326229)) (node (node (lf 101715094446217) (lf 7896071238244798824472) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772813337) (lf 8043744296414825070664) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892455) (lf 828739301277106188) (lf 1892455) (lf 1892455)) (lf 3277139))) (node (node (node (lf 2483134469) (lf 100066497314856) (lf 2483134469) (lf 2483134469)) (node (lf 352291) (lf 9150666010240467468316) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 1004403882979688484) (lf 1630279) (lf 1630279)) (node (lf 1675405039932047412) (lf 7305739405685070168100) (lf 1675405039932047412) (lf 1675405039932047412))) (node (node (lf 24740957921293) (lf 1117010366271782998) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633913991695749628042) (lf 900818886352863276) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999912930287337614) (lf 12818645052) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2056439) (lf 828760194950823986) (lf 2056439) (lf 2056439))) (node (node (lf 10182836929063844724740) (lf 6641530511643681980440) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 9150512901047276126260) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278219) (lf 765686710423339016) (lf 51133398278219) (lf 51133398278219)) (lf 3260709)) (node (node (lf 12550627475) (lf 9150512885654113337368) (lf 12550627475) (lf 12550627475)) (node (lf 66524816023577) (lf 8043744299713359953998) (lf 66524816023577) (lf 66524816023577)) (node (lf 66527500738601) (lf 6789140490831622602772) (lf 66527500738601) (lf 66527500738601)) (lf 3309923))) (node (node (node (lf 9597689991) (lf 105557613084716) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 819754091852234792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035941177416278150) (lf 860288695038050342) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16712130775) (lf 90166933520420) (lf 16712130775) (lf 16712130775))) (node (node (lf 7526974222789667537028) (lf 810727101253877776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 927843783054671916) (lf 11745452199) (lf 11745452199)) (node (lf 7583932433) (lf 1004423677276291154) (lf 7583932433) (lf 7583932433)) (node (lf 2105593) (lf 1098979471933276216) (lf 2105593) (lf 2105593))) (node (node (lf 12147925125) (lf 981868287690604568) (lf 12147925125) (lf 12147925125)) (node (lf 134702591025301) (lf 9150449853951027707962) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398229021) (lf 1098953083654569992) (lf 51133398229021) (lf 51133398229021)) (lf 3162419)) (node (node (lf 121506572230797) (lf 810733698323677212) (lf 121506572230797) (lf 121506572230797)) (node (lf 1116998273120764056) (lf 1004400582565707784) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 16846250187) (lf 801722101559345172) (lf 16846250187) (lf 16846250187)) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 1080959579020197934) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 900825483422728232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033081294923) (lf 860288695306485802) (lf 50033081294923) (lf 50033081294923)) (node (lf 113643749955258445145505848) (lf 8117396146029278461990) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13892968591) (lf 6862999522521609830416) (lf 13892968591) (lf 13892968591)) (node (lf 1466419) (lf 981896874993221676) (lf 1466419) (lf 1466419)) (node (lf 1810643) (lf 6272523563778688778248) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 108858631045180) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 6715425574329711493144) (lf 1253401) (lf 1253401)) (node (lf 135802102669491) (lf 8855355995265201438784) (lf 135802102669491) (lf 135802102669491)) (node (lf 876647) (lf 9002749775282748817420) (lf 876647) (lf 876647)) (lf 3473729)) (node (node (lf 1319055) (lf 9150395794262824747036) (lf 1319055) (lf 1319055)) (node (lf 35738222026797) (lf 1004400582834143244) (lf 35738222026797) (lf 35738222026797)) (node (lf 16175194287) (lf 1098959680723976212) (lf 16175194287) (lf 16175194287)) (lf 734172510832263184)))) (node (node (node (node (lf 1335429) (lf 810737553593761820) (lf 1335429) (lf 1335429)) (node (lf 4362346513) (lf 9150485866255372320796) (lf 4362346513) (lf 4362346513)) (node (lf 11806492703664705601568) (lf 1004418175557320724) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846332147) (lf 7305676355290286866468) (lf 16846332147) (lf 16846332147))) (node (node (lf 9597722763) (lf 981890282822516800) (lf 9597722763) (lf 9597722763)) (node (lf 32438613270539) (lf 1080981565829988392) (lf 32438613270539) (lf 32438613270539)) (node (lf 1679563) (lf 105015709204536) (lf 1679563) (lf 1679563)) (node (lf 2105589) (lf 7453376411968333201450) (lf 2105589) (lf 2105589))) (node (node (lf 14161191059) (lf 8043699229632225706000) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 7527172400960118521908) (lf 31339638579237) (lf 31339638579237)) (node (lf 999917328870719638) (lf 8117306057544056471560) (lf 999917328870719638) (lf 999917328870719638)) (lf 3473689)) (node (node (lf 828750302635278484) (lf 7600959361861928157208) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524816023607) (lf 9150566955237920948296) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047274535) (lf 828739304229896204) (lf 7047274535) (lf 7047274535)) (lf 3539287))) (node (node (node (lf 11074084997) (lf 112161125400616) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 102258474057768) (lf 1400995) (lf 1400995)) (node (lf 98530627489893313900199942) (lf 1004413778584485924) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007283) (lf 828752498369429540) (lf 2007283) (lf 2007283))) (node (node (lf 81000833945388945089052676) (lf 6715299469142098378768) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538124849165) (lf 1080962874132037676) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231113) (lf 1004418178912763974) (lf 5302231113) (lf 5302231113)) (node (lf 2023663) (lf 97863514685490) (lf 2023663) (lf 2023663))) (node (node (lf 99516071190675) (lf 7526974227183351070744) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325524299813) (lf 7527136373262611120182) (lf 64325524299813) (lf 64325524299813)) (node (lf 67626072694811) (lf 828737102253850632) (lf 67626072694811) (lf 67626072694811)) (lf 3326247)) (node (node (lf 14698373275) (lf 9150566928849641881624) (lf 14698373275) (lf 14698373275)) (node (lf 136901614297269) (lf 9150666037728258162766) (lf 136901614297269) (lf 136901614297269)) (node (lf 66527500509225) (lf 9002749779680795328532) (lf 66527500509225) (lf 66527500509225)) (lf 3260777))) (node (node (node (lf 11208351879) (lf 117658683621420) (lf 11208351879) (lf 11208351879)) (node (lf 98967120789636) (lf 918833285130780712) (lf 98967120789636) (lf 98967120789636)) (node (lf 5973286983) (lf 1004411579695415334) (lf 5973286983) (lf 5973286983)) (node (lf 16577781975) (lf 1098968476817358884) (lf 16577781975) (lf 16577781975))) (node (node (lf 918820095555379332) (lf 927820693310341136) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040452263) (lf 918839882200645676) (lf 16040452263) (lf 16040452263)) (node (lf 12396716463577138528272) (lf 122610311200856) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 17249018049) (lf 9002902921859335503928) (lf 17249018049) (lf 17249018049))) (node (node (lf 5838675991) (lf 810731499300421656) (lf 5838675991) (lf 5838675991)) (node (lf 1098979476296319124) (lf 9150485882748046737466) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832853149) (lf 9002677717688710758412) (lf 14832853149) (lf 14832853149)) (lf 3359031)) (node (node (lf 720662262378037388) (lf 918820090991181852) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 67624059232299) (lf 1004411577682149384) (lf 67624059232299) (lf 67624059232299)) (node (lf 16175161549) (lf 7305739396888977145876) (lf 16175161549) (lf 16175161549)) (lf 3539321))) (node (node (node (lf 110510650499207) (lf 963869287243235380) (lf 110510650499207) (lf 110510650499207)) (node (lf 8486322024707295297670) (lf 981890277923356712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 1004418177033715754) (lf 129206509478091) (lf 129206509478091)) (node (lf 1153058410315284664) (lf 91265371176998) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10035172900632860393480) (lf 7896017190651223769104) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 32439284424723) (lf 1080977167783411756) (lf 32439284424723) (lf 32439284424723)) (node (lf 1728661) (lf 630578720528236552) (lf 1728661) (lf 1728661)) (node (lf 3178765) (lf 120952453791804) (lf 3178765) (lf 3178765))) (node (node (lf 48932092846089) (lf 7896017195049270280216) (lf 48932092846089) (lf 48932092846089)) (node (lf 100617327796375) (lf 9150548936441364922432) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 747674507984289804) (lf 942187) (lf 942187)) (lf 3162439)) (node (node (lf 1269903) (lf 7084387479601361141788) (lf 1269903) (lf 1269903)) (node (lf 33539064438813) (lf 1004413776973873164) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911023) (lf 81370840498196) (lf 16040911023) (lf 16040911023)) (lf 810737552788455440)))) (node (node (node (node (lf 1204363) (lf 918820090991108124) (lf 1204363) (lf 1204363)) (node (lf 10805813393) (lf 8855355975473992138780) (lf 10805813393) (lf 10805813393)) (node (lf 1153027620231119008) (lf 122605479460884) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577880243) (lf 765702103586127908) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 963880282359513160) (lf 11476787339) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 1117024657037197352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810637) (lf 1098983324787834936) (lf 1810637) (lf 1810637)) (node (lf 1056879) (lf 909820590197129258) (lf 1056879) (lf 1056879))) (node (node (lf 14161240211) (lf 8043708236831480463376) (lf 14161240211) (lf 14161240211)) (node (lf 33538661834773) (lf 8855337974269622157364) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973401673) (lf 6567788562548890320904) (lf 5973401673) (lf 5973401673)) (lf 3440925)) (node (node (lf 1269787) (lf 9150485864056349065240) (lf 1269787) (lf 1269787)) (node (lf 35737953542185) (lf 8855365009061525962828) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577781959) (lf 990868890009960460) (lf 16577781959) (lf 16577781959)) (lf 3375457))) (node (node (node (lf 1155205) (lf 131952334995496) (lf 1155205) (lf 1155205)) (node (lf 24741763391493) (lf 113254932512808) (lf 24741763391493) (lf 24741763391493)) (node (lf 127007486189767) (lf 1004423674189283364) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712114357) (lf 90165859549220) (lf 16712114357) (lf 16712114357))) (node (node (lf 86321394720907) (lf 7895891089861657165840) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 900819985864507436) (lf 1433647) (lf 1433647)) (node (lf 647241) (lf 1099000917913403462) (lf 647241) (lf 647241)) (node (lf 1958079) (lf 97863514914866) (lf 1958079) (lf 1958079))) (node (node (lf 12147925139) (lf 810731499300388888) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740197) (lf 8855337975369133785142) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675210) (lf 891787497708158984) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244331)) (node (node (lf 33537050976269) (lf 837755296490520604) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115288703129) (lf 122606687084582) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925227) (lf 8117315071340380995604) (lf 1925227) (lf 1925227)) (lf 3441009))) (node (node (node (lf 13356032135) (lf 810743601377476654) (lf 13356032135) (lf 13356032135)) (node (lf 30239321546759) (lf 1116991671687872552) (lf 30239321546759) (lf 30239321546759)) (node (lf 57729259986953) (lf 105014501244966) (lf 57729259986953) (lf 57729259986953)) (node (lf 2039929) (lf 765703203097755686) (lf 2039929) (lf 2039929))) (node (node (lf 9731956875) (lf 810727101253910544) (lf 9731956875) (lf 9731956875)) (node (lf 16174817455) (lf 1116998268757737516) (lf 16174817455) (lf 16174817455)) (node (lf 12470512453668770955282) (lf 134155384815704) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 3219847) (lf 990893079266000952) (lf 3219847) (lf 3219847))) (node (node (lf 12282175639) (lf 900803493190008856) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 7527172407557188288576) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 6789140486433576091660) (lf 14832738461) (lf 14832738461)) (lf 3522871)) (node (node (lf 990878240020267148) (lf 1080949679992438812) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 102816351084699) (lf 1004423672310235144) (lf 102816351084699) (lf 102816351084699)) (node (lf 1957999) (lf 828743702276407316) (lf 1957999) (lf 1957999)) (lf 3359103))) (node (node (node (lf 110511187370117) (lf 837769597188259894) (lf 110511187370117) (lf 110511187370117)) (node (lf 31338833174537) (lf 927851479636181032) (lf 31338833174537) (lf 31338833174537)) (node (lf 129206509461643) (lf 1099000916034355242) (lf 129206509461643) (lf 129206509461643)) (node (lf 140754200461496) (lf 990883184466690086) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10805715085) (lf 7084369458605781860368) (lf 10805715085) (lf 10805715085)) (node (lf 102816619602099) (lf 6715425586424339398702) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443482261) (lf 666607515668217864) (lf 16443482261) (lf 16443482261)) (node (lf 3440913) (lf 134148204068924) (lf 3440913) (lf 3440913))) (node (node (lf 84628054252196339615170568) (lf 7379517368183718068248) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7010591510958326464662) (lf 7896125307828606435400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 6789167508031340363788) (lf 1892515) (lf 1892515)) (lf 3293511)) (node (node (lf 1564823) (lf 8855274910680699322396) (lf 1564823) (lf 1564823)) (node (lf 33538661785629) (lf 1004423672578670604) (lf 33538661785629) (lf 33538661785629)) (node (lf 7584211049) (lf 1098959680724336660) (lf 7584211049) (lf 7584211049)) (lf 927831143100301328))))) (node (node (node (node (node (lf 90117) (lf 783715955561054232) (lf 90117) (lf 90117)) (node (lf 2214830105) (lf 8855301932278463594524) (lf 2214830105) (lf 2214830105)) (node (lf 1581247) (lf 1004393986301149204) (lf 1581247) (lf 1581247)) (node (lf 1990771) (lf 7453232293481722200100) (lf 1990771) (lf 1990771))) (node (node (lf 900803497552822404) (lf 927843788759089210) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 57727112224777) (lf 927853678659469352) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173263995018) (lf 122607492595762) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 2056411) (lf 828755795830571050) (lf 2056411) (lf 2056411))) (node (node (lf 5570207763) (lf 7527172381168909221904) (lf 5570207763) (lf 5570207763)) (node (lf 6863008549520194945170) (lf 7084369478396991160372) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104419557713788998) (lf 6272631650169745866760) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3227925) (lf 120953259130968) (lf 3227925) (lf 3227925))) (node (node (lf 101715094462601) (lf 7379562404179991855128) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515577) (lf 8043708267617806041160) (lf 1515577) (lf 1515577)) (node (lf 7852597349) (lf 765688909446594572) (lf 7852597349) (lf 7852597349)) (lf 3293515))) (node (node (node (lf 1409359877) (lf 10939105320) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 8043744272225569259548) (lf 1335331) (lf 1335331)) (node (lf 1646725) (lf 1004396186398179364) (lf 1646725) (lf 1646725)) (node (lf 1675405039932162148) (lf 801730900605157412) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 7453250302387237781643) (lf 981897979403911246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053944579064422562) (lf 819754091852234796) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5302214727) (lf 12818513980) (lf 5302214727) (lf 5302214727)) (node (lf 2105583) (lf 7453313365971596410930) (lf 2105583) (lf 2105583))) (node (node (lf 29139004497941) (lf 9150666003643397701648) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538930286629) (lf 8855355988668131672116) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120901705) (lf 747672311913824264) (lf 8120901705) (lf 8120901705)) (lf 3178789)) (node (node (lf 10537361547) (lf 9150503878454858579992) (lf 10537361547) (lf 10537361547)) (node (lf 66524279119897) (lf 8855419052257054507084) (lf 66524279119897) (lf 66524279119897)) (node (lf 66527500754985) (lf 76972793987084) (lf 66527500754985) (lf 66527500754985)) (lf 3162467))) (node (node (node (lf 2617319431) (lf 100066497314860) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414894044227608610) (lf 810743593928343592) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 127008023109831) (lf 1004396186532397094) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986667575) (lf 909817290588504100) (lf 7986667575) (lf 7986667575))) (node (node (lf 112710479126669) (lf 7379400270195359711248) (lf 112710479126669) (lf 112710479126669)) (node (lf 11142328850567594852390) (lf 864793387331960876) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5167980561) (lf 1099000918181838922) (lf 5167980561) (lf 5167980561)) (node (lf 1056881) (lf 101160975827000) (lf 1056881) (lf 1056881))) (node (node (lf 12147957909) (lf 918817891967893528) (lf 12147957909) (lf 12147957909)) (node (lf 134702322573461) (lf 7527136375461634375738) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810525) (lf 74773770731528) (lf 1810525) (lf 1810525)) (lf 3440943)) (node (node (lf 85837127663781805736280084) (lf 1080949679992406044) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1116998273120780468) (lf 860278797419986952) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925291) (lf 7453250299084138692628) (lf 1925291) (lf 1925291)) (lf 3309941))) (node (node (node (lf 40134926016521) (lf 927837191689322542) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120682653817520134) (lf 900822184887795752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512009) (lf 122606687420454) (lf 13490512009) (lf 13490512009)) (node (lf 66527500640313) (lf 7453313359374526644262) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13892706443) (lf 1116971880478507024) (lf 13892706443) (lf 13892706443)) (node (lf 16107552912) (lf 1117002666804314156) (lf 16107552912) (lf 16107552912)) (node (lf 14698569875) (lf 5460866824533992112136) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 1098979471933636664) (lf 3326211) (lf 3326211))) (node (node (lf 14429642887) (lf 1080947480969183256) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123407757334) (lf 9150485886046581620800) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585337443753328672) (lf 738667310608580620) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3375425)) (node (node (lf 10551816850932691550222) (lf 7379508363183486566428) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1126004372998013082) (lf 1004392886252634124) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16175194347) (lf 81369766526996) (lf 16175194347) (lf 16175194347)) (lf 10939293740)))) (node (node (node (node (lf 1106053) (lf 89620666974236) (lf 1106053) (lf 1106053)) (node (lf 2214797329) (lf 7896107269240841109532) (lf 2214797329) (lf 2214797329)) (node (lf 11806208975238779568160) (lf 122605479100436) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255332435) (lf 9002758795676143108132) (lf 8255332435) (lf 8255332435))) (node (node (lf 2885787659) (lf 900825489529700416) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 1117004865827602472) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 1004411580903374904) (lf 5167996941) (lf 5167996941)) (node (lf 16846119099) (lf 990885382684377130) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 9150485859658302554128) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 9150422829054728552500) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104419007622332438) (lf 7305649318299359805448) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3375385)) (node (node (lf 101715631349897) (lf 8855301930079440338968) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524279136309) (lf 8855401035659521736776) (lf 66524279136309) (lf 66524279136309)) (node (lf 7449944167) (lf 7305739392490930634764) (lf 7449944167) (lf 7449944167)) (lf 3359063))) (node (node (node (lf 2483200005) (lf 102265520603176) (lf 2483200005) (lf 2483200005)) (node (lf 417827) (lf 95660598984744) (lf 417827) (lf 417827)) (node (lf 47834058006599) (lf 105014366797860) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712114419) (lf 7453313358275015016484) (lf 16712114419) (lf 16712114419))) (node (node (lf 42333143965709) (lf 684626310882066448) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538124898341) (lf 918833285130780716) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071978770998050958) (lf 14966128700) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2056431) (lf 9002839868166017318962) (lf 2056431) (lf 2056431))) (node (node (lf 10182836931262867980292) (lf 6715317487938654404632) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325255864357) (lf 9150548929844295155764) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626206978131) (lf 801715504489578504) (lf 67626206978131) (lf 67626206978131)) (lf 3309861)) (node (node (lf 14698111123) (lf 8043744270026546003992) (lf 14698111123) (lf 14698111123)) (node (lf 66524279021593) (lf 8855401038958056620110) (lf 66524279021593) (lf 66524279021593)) (node (lf 66528037642313) (lf 738671706776043540) (lf 66528037642313) (lf 66528037642313)) (lf 3342691))) (node (node (node (lf 10134560903) (lf 109962102112300) (lf 10134560903) (lf 10134560903)) (node (lf 98967120789636) (lf 837768490630152232) (lf 98967120789636) (lf 98967120789636)) (node (lf 1035945575462789254) (lf 1004403883113906214) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16712130743) (lf 1098968476817227812) (lf 16712130743) (lf 16712130743))) (node (node (lf 918813498284261508) (lf 864770297587630096) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745452175) (lf 1080966172666970156) (lf 11745452175) (lf 11745452175)) (node (lf 925769) (lf 122609640210514) (lf 925769) (lf 925769)) (node (lf 2105585) (lf 891813887195267128) (lf 2105585) (lf 2105585))) (node (node (lf 6641530511650192507012) (lf 1080947480969150488) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 7527172404258653405242) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241755165) (lf 6789068428839538032652) (lf 6241755165) (lf 6241755165)) (lf 3227955)) (node (node (lf 88521223348365) (lf 819740897712635932) (lf 88521223348365) (lf 88521223348365)) (node (lf 1531963) (lf 860288693024784392) (lf 1531963) (lf 1531963)) (node (lf 16846250155) (lf 801722103438393364) (lf 16846250155) (lf 16846250155)) (lf 3424633))) (node (node (node (lf 79791760605869319544422404) (lf 1116988376039227438) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035927981531652258) (lf 918839882200645672) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99739700883462732043010058) (lf 122606955495466) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905775554745) (lf 828753597881057318) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7600842263877932630150) (lf 7379508356586416799760) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 1080976068271767596) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482323) (lf 6789032397843495747592) (lf 16443482323) (lf 16443482323)) (node (lf 3260681) (lf 945866977925742652) (lf 3260681) (lf 3260681))) (node (node (lf 31337759285257) (lf 7084360455804573614104) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 9150503900445091135552) (lf 101717107859607) (lf 101717107859607)) (node (lf 942183) (lf 6272640659568023879692) (lf 942183) (lf 942183)) (lf 3506497)) (node (node (lf 1564833) (lf 7084369465202851627036) (lf 1564833) (lf 1564833)) (node (lf 35738222026781) (lf 860288693293219852) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040943823) (lf 9002902902068126203924) (lf 16040943823) (lf 16040943823)) (lf 89619861667856)))) (node (node (node (node (lf 1138823) (lf 819744752848519196) (lf 1138823) (lf 1138823)) (node (lf 270353) (lf 7600977378459460927516) (lf 270353) (lf 270353)) (node (lf 11806492703664705568800) (lf 105013293285396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443662547) (lf 7453250307880231714852) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403029131) (lf 1080969474624847936) (lf 10403029131) (lf 10403029131)) (node (lf 58827831877675) (lf 1117010363385823272) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980237) (lf 122607895248952) (lf 13758980237) (lf 13758980237)) (node (lf 2105565) (lf 7748542331546732412970) (lf 2105565) (lf 2105565))) (node (node (lf 12013723795) (lf 8855355968876922372112) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 7600959377255090946100) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951382) (lf 738665112659066888) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3490073)) (node (node (lf 828746454143238280) (lf 7896107267041817853976) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772715033) (lf 9150666034429723279432) (lf 31339772715033) (lf 31339772715033)) (node (lf 6912794663) (lf 9002839847275296391180) (lf 6912794663) (lf 6912794663)) (lf 3359067))) (node (node (node (lf 1122437) (lf 113260637044776) (lf 1122437) (lf 1122437)) (node (lf 1466531) (lf 105557411594280) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 1004418176631062564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443662517) (lf 9002839860469435924516) (lf 16443662517) (lf 16443662517))) (node (node (lf 81000834017446539126980612) (lf 7084234350616960499728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 1116991671687872556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 647245) (lf 122608834773062) (lf 647245) (lf 647245)) (node (lf 2023647) (lf 1098976173398392882) (lf 2023647) (lf 2023647))) (node (node (lf 10268876947) (lf 8043483061248158040088) (lf 10268876947) (lf 10268876947)) (node (lf 64325524299797) (lf 9150449851752004452406) (lf 64325524299797) (lf 64325524299797)) (node (lf 12765696388745191309338) (lf 828737104132898824) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3457321)) (node (node (lf 8043618171440365453450) (lf 9150666008041444212760) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115288719513) (lf 9150566962934502342742) (lf 106115288719513) (lf 106115288719513)) (node (lf 108807456308923179341512744) (lf 6567788569145960087572) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309929))) (node (node (node (lf 13355835527) (lf 119857706909740) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 927840484519739432) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 1004413778718703654) (lf 7047028807) (lf 7047028807)) (node (lf 16577781943) (lf 6789167522324991524902) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171471) (lf 963849490866176016) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 927847081589604396) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 12818645080) (lf 1728595) (lf 1728595)) (node (lf 17248952513) (lf 909828285704781880) (lf 17248952513) (lf 17248952513))) (node (node (lf 5838921751) (lf 819738698689380376) (lf 5838921751) (lf 5838921751)) (node (lf 9002839869819446395028) (lf 7600977394952135344186) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810637) (lf 6125057699778824273932) (lf 1810637) (lf 1810637)) (lf 3424567)) (node (node (lf 8117288054694580748428) (lf 927827290380140572) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 67623924949035) (lf 1004413776705437704) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925325) (lf 7453313349478921994260) (lf 1925325) (lf 1925325)) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 981883685752750132) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833174565) (lf 1080969471201902632) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813212455051) (lf 105014769680426) (lf 113813212455051) (lf 113813212455051)) (node (lf 1153058410315284664) (lf 990883183661121574) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9731956877) (lf 8043591143241168617488) (lf 9731956877) (lf 9731956877)) (node (lf 63225878470707) (lf 1117005965339246636) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443400341) (lf 8117197971152999383048) (lf 16443400341) (lf 16443400341)) (node (lf 3244301) (lf 6980042812) (lf 3244301) (lf 3244301))) (node (node (lf 84626873552489231146975240) (lf 8855247886883911794712) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 135801968418983) (lf 9150566950839874437184) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 747674509863337996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211591)) (node (node (lf 1564827) (lf 7379535384781250838556) (lf 1564827) (lf 1564827)) (node (lf 35738221977645) (lf 1004418175020449804) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040714415) (lf 1098959680724205588) (lf 16040714415) (lf 16040714415)) (lf 819744752043212816)))) (node (node (node (node (lf 1335435) (lf 918823944650850332) (lf 1335435) (lf 1335435)) (node (lf 12953329821) (lf 9150503880653881835548) (lf 12953329821) (lf 12953329821)) (node (lf 581699) (lf 1098983322371915796) (lf 581699) (lf 581699)) (node (lf 16846315731) (lf 6789203550022498926628) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624270987) (lf 981894680869027912) (lf 13624270987) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 837765192095219756) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832738445) (lf 1099000916973879352) (lf 14832738445) (lf 14832738445)) (node (lf 1007735) (lf 9002920928561263624234) (lf 1007735) (lf 1007735))) (node (node (lf 14161436819) (lf 8855364976076177129488) (lf 14161436819) (lf 14161436819)) (node (lf 64325524299827) (lf 9150485879449511854132) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120901719) (lf 6789149491433807593480) (lf 8120901719) (lf 8120901719)) (lf 3490077)) (node (node (lf 3959660571) (lf 7600977376260437671960) (lf 3959660571) (lf 3959660571)) (node (lf 35737953542169) (lf 9150512914241415659596) (lf 35737953542169) (lf 35737953542169)) (node (lf 16577781927) (lf 76972793757708) (lf 16577781927) (lf 16577781927)) (lf 3408225))) (node (node (node (lf 11074183301) (lf 136350381572136) (lf 11074183301) (lf 11074183301)) (node (lf 55528357437477) (lf 117653515894824) (lf 55528357437477) (lf 55528357437477)) (node (lf 113812943986823) (lf 105014367158308) (lf 113812943986823) (lf 113812943986823)) (node (lf 2007221) (lf 990882084149493796) (lf 2007221) (lf 2007221))) (node (node (lf 112709673787531) (lf 9150269686876188377104) (lf 112709673787531) (lf 112709673787531)) (node (lf 25841409253391) (lf 918834384642424876) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583948873) (lf 1004418179181199434) (lf 7583948873) (lf 7583948873)) (node (lf 9445859000902036996286) (lf 1098976173398622258) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86321931657349) (lf 819738698689347608) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973740181) (lf 9150485880549023481910) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191345281055680184474) (lf 74772696760328) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309867)) (node (node (lf 51129237020685) (lf 864776894657396764) (lf 51129237020685) (lf 51129237020685)) (node (lf 136902151184565) (lf 1004379691844468744) (lf 136902151184565) (lf 136902151184565)) (node (lf 7181262891) (lf 747678908983590932) (lf 7181262891) (lf 7181262891)) (lf 3482023))) (node (node (node (lf 1122313) (lf 819750800632234030) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 864791188308672552) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047159881) (lf 122606687289382) (lf 7047159881) (lf 7047159881)) (node (lf 70926621122665) (lf 6789203551122010554406) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731956871) (lf 900799095143497744) (lf 9731956871) (lf 9731956871)) (node (lf 16174669969) (lf 918844280247222316) (lf 16174669969) (lf 16174669969)) (node (lf 14698602707) (lf 122610311299164) (lf 14698602707) (lf 14698602707)) (node (lf 3227907) (lf 101162049798200) (lf 3227907) (lf 3227907))) (node (node (lf 14429659287) (lf 918817891967926296) (lf 14429659287) (lf 14429659287)) (node (lf 31339772796967) (lf 7600959383852160712768) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 738667308729532428) (lf 1827035) (lf 1827035)) (lf 3359035)) (node (node (lf 990879889489035404) (lf 1116978477548273692) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 138001260109979) (lf 105012488110088) (lf 138001260109979) (lf 138001260109979)) (node (lf 7584211023) (lf 9002839851673342902292) (lf 7584211023) (lf 7584211023)) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 1080963977066709046) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999399) (lf 963880277192015912) (lf 57728185999399) (lf 57728185999399)) (node (lf 129207314768011) (lf 1004411580500721714) (lf 129207314768011) (lf 129207314768011)) (node (lf 2056315) (lf 1098969576328986662) (lf 2056315) (lf 2056315))) (node (node (lf 10805715081) (lf 9150404794865009737744) (lf 10805715081) (lf 10805715081)) (node (lf 100617462112403) (lf 7527082325669036064814) (lf 100617462112403) (lf 100617462112403)) (node (lf 2007189) (lf 666607517547266056) (lf 2007189) (lf 2007189)) (node (lf 3457297) (lf 108858631192646) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210760) (lf 7527091320773662916632) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9076653869361651925158) (lf 8043699260418551283784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 765688906493804556) (lf 1990891) (lf 1990891)) (lf 3342663)) (node (node (lf 1826967) (lf 9150422815860589019164) (lf 1826967) (lf 1826967)) (node (lf 532543) (lf 122604942589964) (lf 532543) (lf 532543)) (node (lf 8657969257) (lf 6272640672762163413028) (lf 8657969257) (lf 8657969257)) (lf 1080953530431176720))))) (node (node (node (node (node (lf 155653) (lf 810737553325326360) (lf 155653) (lf 155653)) (node (lf 2214830097) (lf 9150449837458353291292) (lf 2214830097) (lf 2214830097)) (node (lf 1564859) (lf 1004396185324437524) (lf 1564859) (lf 1564859)) (node (lf 7852679251) (lf 747687704002871332) (lf 7852679251) (lf 7852679251))) (node (node (lf 900803498022609030) (lf 963872585778118714) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57728185999369) (lf 963882476215304232) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053962173398212746) (lf 1004423675128807474) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2056379) (lf 828755796904312874) (lf 2056379) (lf 2056379))) (node (node (lf 5570224147) (lf 7600959357463881646096) (lf 5570224147) (lf 5570224147)) (node (lf 8929061901273753084066) (lf 7527091336166825705524) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12617969311018801217558) (lf 6567779555349635563528) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3277077) (lf 1098999263142838360) (lf 3277077) (lf 3277077))) (node (node (lf 88520954912905) (lf 7527136356769936703512) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953558581) (lf 8855365006862502707272) (lf 35737953558581) (lf 35737953558581)) (node (lf 7047258149) (lf 6789203536828359393292) (lf 7047258149) (lf 7047258149)) (lf 3244369))) (node (node (node (lf 2483101701) (lf 95668450738216) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 8855401011470265925660) (lf 303139) (lf 303139)) (node (lf 1679493) (lf 1004400584444756004) (lf 1679493) (lf 1679493)) (node (lf 13724918087124272316468) (lf 9002812838871671652388) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1155085) (lf 1080977171206242382) (lf 1155085) (lf 1155085)) (node (lf 1053937981793255562) (lf 837768490630152236) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5302181903) (lf 14965997628) (lf 5302181903) (lf 5302181903)) (node (lf 2105567) (lf 828760193877082162) (lf 2105567) (lf 2105567))) (node (node (lf 10182728842672787832836) (lf 702645107438092312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538930286613) (lf 9150503893848021368884) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973286937) (lf 765686707470549000) (lf 5973286937) (lf 5973286937)) (lf 3195173)) (node (node (lf 12550643867) (lf 7896134288639582126104) (lf 12550643867) (lf 12550643867)) (node (lf 35737953443865) (lf 9150566957436944203852) (lf 35737953443865) (lf 35737953443865)) (node (lf 66528037642341) (lf 1098955282677694476) (lf 66528037642341) (lf 66528037642341)) (lf 3195235))) (node (node (node (lf 4764803079) (lf 102265520603180) (lf 4764803079) (lf 4764803079)) (node (lf 88255274378863047984037892) (lf 900815587817930792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575865450695) (lf 860285396503117862) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16712130803) (lf 909817291662245924) (lf 16712130803) (lf 16712130803))) (node (node (lf 112710479093893) (lf 7526974222785304559632) (lf 112710479093893) (lf 112710479093893)) (node (lf 11142328850567594852366) (lf 900822184887795756) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 925773) (lf 115461539430482) (lf 925773) (lf 925773)) (node (lf 8657969217) (lf 990893079265771576) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537312389) (lf 927825091356852248) (lf 10537312389) (lf 10537312389)) (node (lf 101716973625493) (lf 7600923351756606799930) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241869901) (lf 1098953083654438920) (lf 6241869901) (lf 6241869901)) (lf 3457327)) (node (node (lf 85837127663781805736280076) (lf 1116978477548240924) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1116994424628740248) (lf 1004393985495842824) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16040943819) (lf 9002776801278559600660) (lf 16040943819) (lf 16040943819)) (lf 3342709))) (node (node (node (lf 40134926082057) (lf 963865988708352046) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 918836583665713192) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490503816) (lf 1098983323579875366) (lf 13490503816) (lf 13490503816)) (node (lf 113643749955258445950943288) (lf 7748461264554416341030) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11745222791) (lf 6641611572038928285712) (lf 11745222791) (lf 11745222791)) (node (lf 131954281660560) (lf 927853678659469356) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605361344659) (lf 6051162634893771505672) (lf 133605361344659) (lf 133605361344659)) (node (lf 3350935) (lf 909835981346619452) (lf 3350935) (lf 3350935))) (node (node (lf 14429905047) (lf 1116976278525018136) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957927) (lf 7600977398250670227520) (lf 101717107957927) (lf 101717107957927)) (node (lf 843877) (lf 8117306059743079727116) (lf 843877) (lf 843877)) (lf 3408193)) (node (node (lf 1319067) (lf 7527082315773431414812) (lf 1319067) (lf 1319067)) (node (lf 9224227823600260169882) (lf 860278797688422412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175194343) (lf 990873288056471572) (lf 16175194343) (lf 16175194343)) (lf 95668450910254)))) (node (node (node (node (lf 1138821) (lf 89620667007004) (lf 1138821) (lf 1138821)) (node (lf 4362346521) (lf 8043681221830785957916) (lf 4362346521) (lf 4362346521)) (node (lf 11806492703664705601592) (lf 1004411578487455764) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7718199347) (lf 6789167521225479897124) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033271307) (lf 918839888039215168) (lf 5033271307) (lf 5033271307)) (node (lf 32438747504683) (lf 1080977167783411752) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458688525) (lf 1004413779926663224) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056437) (lf 93465468174378) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 7600977371862391160848) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 7527136372163099492404) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 7453223270889304653832) (lf 135804116066455) (lf 135804116066455)) (lf 3408153)) (node (node (lf 6789122479188201341064) (lf 9150449835259330035736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953558569) (lf 9150548940839411433544) (lf 35737953558569) (lf 35737953558569)) (node (lf 7986815079) (lf 7453313345080875483148) (lf 7986815079) (lf 7986815079)) (lf 3424599))) (node (node (node (lf 9463472261) (lf 105564055535656) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 98959536521256) (lf 1351843) (lf 1351843)) (node (lf 56630687883271) (lf 122606552842276) (lf 56630687883271) (lf 56630687883271)) (node (lf 16712114419) (lf 828752497295687716) (lf 16712114419) (lf 16712114419))) (node (node (lf 42334217707533) (lf 684626311150501904) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 927840484519739436) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998018190) (lf 134155384815676) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2056415) (lf 909824986230259762) (lf 2056415) (lf 2056415))) (node (node (lf 10182836931263069331460) (lf 7084252369413516525592) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 64325255864341) (lf 9150666023434607001652) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278171) (lf 801715507442368520) (lf 51133398278171) (lf 51133398278171)) (lf 3326245)) (node (node (lf 12550627467) (lf 8855401009271242670104) (lf 12550627467) (lf 12550627467)) (node (lf 106115288719541) (lf 9150548944137946316878) (lf 106115288719541) (lf 106115288719541)) (node (lf 66528037642281) (lf 738671708655091732) (lf 66528037642281) (lf 66528037642281)) (lf 3178857))) (node (node (node (lf 11208302727) (lf 112161125400620) (lf 11208302727) (lf 11208302727)) (node (lf 11074289796) (lf 864790088797028392) (lf 11074289796) (lf 11074289796)) (node (lf 1035945575865442438) (lf 105014501015590) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577880279) (lf 990882084955062308) (lf 16577880279) (lf 16577880279))) (node (node (lf 918820095555379338) (lf 900799095143464976) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16040452267) (lf 1116994970222805036) (lf 16040452267) (lf 16040452267)) (node (lf 598033) (lf 1099000918718709842) (lf 598033) (lf 598033)) (node (lf 2105537) (lf 8117459206319666413624) (lf 2105537) (lf 2105537))) (node (node (lf 1237015) (lf 1116976278524985368) (lf 1237015) (lf 1237015)) (node (lf 828761849185206420) (lf 7600959380553625829434) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1810651) (lf 666609714691473420) (lf 1810651) (lf 1810651)) (lf 3309875)) (node (node (lf 121506840682637) (lf 864776894657429532) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064487979) (lf 1004403881100640264) (lf 33539064487979) (lf 33539064487979)) (node (lf 15772246187) (lf 9002812830075578630164) (lf 15772246187) (lf 15772246187)) (lf 3449251))) (node (node (node (lf 79791760605869320014209028) (lf 819754099167117364) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1035923583015338118) (lf 927847081589604392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 1004411579963850794) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 141303956283577) (lf 9002839861568947552294) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1187857) (lf 7527082309176361648144) (lf 1187857) (lf 1187857)) (node (lf 32439150206995) (lf 1117004865827602476) (lf 32439150206995) (lf 32439150206995)) (node (lf 14832787605) (lf 630578718649188360) (lf 14832787605) (lf 14832787605)) (node (lf 3293449) (lf 111057654333500) (lf 3293449) (lf 3293449))) (node (node (lf 48929945329673) (lf 7379508360984463310872) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669479) (lf 8855365002464456196160) (lf 135802102669479) (lf 135802102669479)) (node (lf 843843) (lf 6567788564747913576460) (lf 843843) (lf 843843)) (lf 3522881)) (node (node (lf 1826977) (lf 7527091322972686172188) (lf 1826977) (lf 1826977)) (node (lf 33539064504365) (lf 1004403881369075724) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040943791) (lf 9002920916466635718676) (lf 16040943791) (lf 16040943791)) (lf 89619861700624)))) (node (node (node (node (lf 1204359) (lf 837759151358033948) (lf 1204359) (lf 1204359)) (node (lf 532513) (lf 7896125283639350624284) (lf 532513) (lf 532513)) (node (lf 12953526433) (lf 122605479329812) (lf 12953526433) (lf 12953526433)) (node (lf 16443662515) (lf 765702102512386084) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476770955) (lf 918844286085726280) (lf 11476770955) (lf 11476770955)) (node (lf 32438747488267) (lf 1080983764853276712) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832738507) (lf 1004423675531460664) (lf 14832738507) (lf 14832738507)) (node (lf 2007261) (lf 909820589123387434) (lf 2007261) (lf 2007261))) (node (node (lf 14161207443) (lf 9150503874056812068880) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864371) (lf 7896107282434980642868) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553853078) (lf 9002749773083725561864) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3375389)) (node (node (lf 828750302635278472) (lf 8043681219631762702360) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 66524279136297) (lf 7896134317226884448332) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040911047) (lf 909804095509331980) (lf 16040911047) (lf 16040911047)) (lf 3490139))) (node (node (node (lf 10000375941) (lf 117658683621416) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 109955994976296) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 105014367027236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2040053) (lf 891802890870947876) (lf 2040053) (lf 2040053))) (node (node (lf 81000834017453136398098442) (lf 7526956208386795044880) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1351112876580225036) (lf 837769590141796396) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 7583948877) (lf 1004423676470984774) (lf 7583948877) (lf 7583948877)) (node (lf 2023615) (lf 945853784188928050) (lf 2023615) (lf 2023615))) (node (node (lf 99516339626131) (lf 9150287705672744402968) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987297813) (lf 7527172402059630149686) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733373595) (lf 828737105206640648) (lf 121510733373595) (lf 121510733373595)) (lf 3522857)) (node (node (lf 1286173) (lf 85764860084252) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 9150666042126304673878) (lf 136902151184567) (lf 136902151184567)) (node (lf 108807751456828358694338600) (lf 6789149498030877360148) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342697))) (node (node (node (lf 11208417415) (lf 131952334995500) (lf 11208417415) (lf 11208417415)) (node (lf 30239724216359) (lf 963869282075574312) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899528713) (lf 945860936248999974) (lf 4899528713) (lf 4899528713)) (node (lf 16577650871) (lf 765703200144965670) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154255887) (lf 1080943082922639376) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 963875879145439276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026216531) (lf 14966128728) (lf 63228026216531) (lf 63228026216531)) (node (lf 3162371) (lf 909828286778523704) (lf 3162371) (lf 3162371))) (node (node (lf 10268893331) (lf 837753097467297816) (lf 10268893331) (lf 10268893331)) (node (lf 1098977826827436180) (lf 8043699252721969889338) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832738461) (lf 6272631652368769122316) (lf 14832738461) (lf 14832738461)) (lf 3473719)) (node (node (lf 990879889489084564) (lf 963856087935975452) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 94905178124558541550665754) (lf 1004418174752014344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1974477) (lf 828743701202665492) (lf 1974477) (lf 1974477)) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 1080962877555081268) (lf 84122371432581) (lf 84122371432581)) (node (lf 22542605918217) (lf 1116998268757737512) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221707) (lf 122606955724842) (lf 120410282221707) (lf 120410282221707)) (node (lf 136905708437688) (lf 91266444918822) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 9731956873) (lf 8855247882485865283600) (lf 9731956873) (lf 9731956873)) (node (lf 92487031301390908245950482) (lf 1117010363385823276) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007261) (lf 630578721601978376) (lf 2007261) (lf 2007261)) (node (lf 3293453) (lf 134148203937852) (lf 3293453) (lf 3293453))) (node (node (lf 84628054144109948558278664) (lf 9150395792063801491480) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 135801968418967) (lf 9150666030031676768320) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925351) (lf 8117315066942334484492) (lf 1925351) (lf 1925351)) (lf 3227975)) (node (node (lf 1826971) (lf 7527109337371195686940) (lf 1826971) (lf 1826971)) (node (lf 35738221977629) (lf 105012756414476) (lf 35738221977629) (lf 35738221977629)) (node (lf 8855513644349823500462) (lf 990873288862040084) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 837759150552727568)))) (node (node (node (node (lf 1335443) (lf 927831143905607708) (lf 1335443) (lf 1335443)) (node (lf 10805780625) (lf 7896134290838605381660) (lf 10805780625) (lf 10805780625)) (node (lf 614467) (lf 1099000914557960212) (lf 614467) (lf 614467)) (node (lf 16846315699) (lf 801730897652367396) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476885643) (lf 1080973872671359048) (lf 11476885643) (lf 11476885643)) (node (lf 102816082649227) (lf 864786790262095916) (lf 102816082649227) (lf 102816082649227)) (node (lf 1679501) (lf 122608834625596) (lf 1679501) (lf 1679501)) (node (lf 14093889000144529899582) (lf 93465468403754) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 7748434236364146507923) (lf 9150512881256066826256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 7600977391653600460852) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401625) (lf 747672308961034248) (lf 5973401625) (lf 5973401625)) (lf 3440927)) (node (node (lf 6107144219) (lf 7896125281440327368728) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023605) (lf 8043744298613848326220) (lf 66524816023605) (lf 66524816023605)) (node (lf 15503777959) (lf 1098955282677465100) (lf 15503777959) (lf 15503777959)) (lf 3440993))) (node (node (node (lf 1220741) (lf 136347495456808) (lf 1220741) (lf 1220741)) (node (lf 29139809902597) (lf 119852807585832) (lf 29139809902597) (lf 29139809902597)) (node (lf 127008023060679) (lf 122606553202724) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023543) (lf 90166933291044) (lf 2023543) (lf 2023543))) (node (node (lf 112710479093899) (lf 702640709660016656) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026049810471) (lf 927841584031383596) (lf 61026049810471) (lf 61026049810471)) (node (lf 925775) (lf 122609103208522) (lf 925775) (lf 925775)) (node (lf 8658034801) (lf 990889781536456754) (lf 8658034801) (lf 8658034801))) (node (node (lf 99516339658901) (lf 837753097467265048) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025331) (lf 9150503894947532996662) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675162) (lf 990866690986704904) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391789)) (node (node (lf 51131384569877) (lf 900805692213231644) (lf 51131384569877) (lf 51131384569877)) (node (lf 136901614280857) (lf 1004384089891045384) (lf 136901614280857) (lf 136901614280857)) (node (lf 1958123) (lf 9002758786880050085908) (lf 1958123) (lf 1958123)) (lf 3539313))) (node (node (node (lf 22541129293831) (lf 837765199141748782) (lf 22541129293831) (lf 22541129293831)) (node (lf 30239724199943) (lf 900819985864507432) (lf 30239724199943) (lf 30239724199943)) (node (lf 5973286921) (lf 990896932522786854) (lf 5973286921) (lf 5973286921)) (node (lf 66528306077785) (lf 801731997163995174) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745239183) (lf 918813493921415184) (lf 11745239183) (lf 11745239183)) (node (lf 16174817425) (lf 927851479636181036) (lf 16174817425) (lf 16174817425)) (node (lf 16309215443) (lf 1099000919389798492) (lf 16309215443) (lf 16309215443)) (node (lf 3285391) (lf 1098979471933505592) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 927825091356885016) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 7896107289032050409536) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827031) (lf 7305649320498383061004) (lf 1827031) (lf 1827031)) (lf 3391803)) (node (node (lf 270359) (lf 7527055294175667142684) (lf 270359) (lf 270359)) (node (lf 855786745484361882) (lf 122604674154504) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7584210991) (lf 891794094777925652) (lf 7584210991) (lf 7584210991)) (lf 3441023))) (node (node (node (lf 684626317392527492) (lf 864793393975787578) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727112241161) (lf 981894675969933352) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173398221003) (lf 1004413779524010034) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8255135803) (lf 801734196187250730) (lf 8255135803) (lf 8255135803))) (node (node (lf 720655664502898824) (lf 7527136352371890192400) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133602945179827) (lf 7527172397661583638574) (lf 133602945179827) (lf 133602945179827)) (node (lf 134155184259220) (lf 8117233999950018412552) (lf 134155184259220) (lf 134155184259220)) (node (lf 3490065) (lf 111057654448202) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252200188107194376) (lf 9150404799263056248856) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9076653869361651925142) (lf 8855355999663247949896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925283) (lf 7453250294686092181516) (lf 1925283) (lf 1925283)) (lf 3162443)) (node (node (lf 1564815) (lf 7379562406379015110684) (lf 1564815) (lf 1564815)) (node (lf 516155) (lf 1099000914021089292) (lf 516155) (lf 516155)) (node (lf 1657395039200723048) (lf 6567788577942053109796) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 734172511369134104))))) (node (node (node (node (node (lf 155655) (lf 819744752580083736) (lf 155655) (lf 155655)) (node (lf 4362346525) (lf 7527172387765978988572) (lf 4362346525) (lf 4362346525)) (node (lf 1564855) (lf 1004400583371014164) (lf 1564855) (lf 1564855)) (node (lf 7852679219) (lf 8117315080136474017828) (lf 7852679219) (lf 7852679219))) (node (node (lf 900803498022609028) (lf 1080966176089964602) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 10920724715757726105608) (lf 981896874993221672) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1679437) (lf 122607492726834) (lf 1679437) (lf 1679437)) (node (lf 16846315707) (lf 909820588183748650) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570256915) (lf 8043681215233716191248) (lf 5570256915) (lf 5570256915)) (node (lf 8929043885775664726162) (lf 7527109350565335220276) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104419557713788950) (lf 6789140484234552836104) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293461) (lf 134148204068952) (lf 3293461) (lf 3293461))) (node (node (lf 101715631349909) (lf 7600923333064909127704) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339772813353) (lf 9150512912042392404040) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852564517) (lf 801717706465624076) (lf 7852564517) (lf 7852564517)) (lf 3162451))) (node (node (node (lf 1409392645) (lf 98966985670696) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 9150548916650155622428) (lf 319523) (lf 319523)) (node (lf 13691846788) (lf 860288694903832612) (lf 13691846788) (lf 13691846788)) (node (lf 1675403390463279156) (lf 828752495416639524) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 24740152582149) (lf 1117005968225271886) (lf 24740152582149) (lf 24740152582149)) (node (lf 1053944578863022218) (lf 864790088797028396) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998051014) (lf 122610311200828) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105535) (lf 8117396152626348228658) (lf 2105535) (lf 2105535))) (node (node (lf 10182836931263069331474) (lf 702645107706527768) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 64325524332597) (lf 8855364995867386429492) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120901657) (lf 7453250292487068925960) (lf 8120901657) (lf 8120901657)) (lf 3227941)) (node (node (lf 14698127515) (lf 8855364980474223640600) (lf 14698127515) (lf 14698127515)) (node (lf 66524816023593) (lf 9150666036628746534988) (lf 66524816023593) (lf 66524816023593)) (node (lf 62129454227497) (lf 6567779561946705330196) (lf 62129454227497) (lf 62129454227497)) (lf 3260771))) (node (node (node (lf 4765048839) (lf 105564055535660) (lf 4765048839) (lf 4765048839)) (node (lf 88255274414891845003001860) (lf 918829986595848232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 963883583378350214) (lf 1004400584578973734) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16712130791) (lf 990882084149723172) (lf 16712130791) (lf 16712130791))) (node (node (lf 702640716170477700) (lf 79167790317584) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11142328850567594819598) (lf 918836583665713196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 630801) (lf 122609640079442) (lf 630801) (lf 630801)) (node (lf 1056833) (lf 101162049568824) (lf 1056833) (lf 1056833))) (node (node (lf 12147990677) (lf 963853888912687128) (lf 12147990677) (lf 12147990677)) (node (lf 134702591025317) (lf 8855301948771138011194) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241869853) (lf 990866691792273416) (lf 6241869853) (lf 6241869853)) (lf 3506479)) (node (node (lf 86322065875085) (lf 783712100156801052) (lf 86322065875085) (lf 86322065875085)) (node (lf 1116998273120780440) (lf 1004396184519131144) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16040943787) (lf 6789203541226405904404) (lf 16040943787) (lf 16040943787)) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 981880387217866798) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298439) (lf 1116994970222805032) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 1099000915765919782) (lf 1663051) (lf 1663051)) (node (lf 113643749955258445950812216) (lf 828753596807315494) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892706439) (lf 9150368766067990708240) (lf 13892706439) (lf 13892706439)) (node (lf 16107700368) (lf 963882476215304236) (lf 16107700368) (lf 16107700368)) (node (lf 1089990970954113170) (lf 6124949611188743929864) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 3178761) (lf 108857557303356) (lf 3178761) (lf 3178761))) (node (node (lf 7896026202252887867526) (lf 9150368770466037219352) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 8043699256020504772672) (lf 101717107957911) (lf 101717107957911)) (node (lf 942181) (lf 738667311682322444) (lf 942181) (lf 942181)) (lf 3440961)) (node (node (lf 1319063) (lf 7600869292068403839004) (lf 1319063) (lf 1319063)) (node (lf 35738222026805) (lf 1004393985764278284) (lf 35738222026805) (lf 35738222026805)) (node (lf 16175194319) (lf 81370840268820) (lf 16175194319) (lf 16175194319)) (lf 113260637044803)))) (node (node (node (node (lf 1204357) (lf 783715955829489692) (lf 1204357) (lf 1204357)) (node (lf 270361) (lf 8855337961075482624028) (lf 270361) (lf 270361)) (node (lf 96718788228421268288241696) (lf 1004413777510744084) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577896691) (lf 765702100633337892) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033517067) (lf 927847087293972544) (lf 5033517067) (lf 5033517067)) (node (lf 58827026571307) (lf 1117005965339246632) (lf 58827026571307) (lf 58827026571307)) (node (lf 6241755149) (lf 1004418177973239864) (lf 6241755149) (lf 6241755149)) (node (lf 2056413) (lf 1098971775351881770) (lf 2056413) (lf 2056413))) (node (node (lf 12013707411) (lf 7896125277042280857616) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286643) (lf 9150449850652492824628) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553951430) (lf 738665111585325064) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3424537)) (node (node (lf 720660063086346376) (lf 7527172385566955733016) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35737953558553) (lf 8855419050058031251528) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047274567) (lf 828739303156154380) (lf 7047274567) (lf 7047274567)) (lf 3490135))) (node (node (node (lf 10000343173) (lf 109962102112296) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 100059182366760) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768226848834) (lf 1004411579561197604) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136905641320629) (lf 8117396144929766834212) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 42334217805837) (lf 6641512492847125954576) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124898317) (lf 963869282075574316) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 1004413780866187334) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056383) (lf 97862440943666) (lf 2056383) (lf 2056383))) (node (node (lf 86321931657363) (lf 7379400274593406222360) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538661720085) (lf 7379562420672666271798) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626206978123) (lf 9002812823478508863496) (lf 67626206978123) (lf 67626206978123)) (lf 3162407)) (node (node (lf 14698111115) (lf 9150548914451132366872) (lf 14698111115) (lf 14698111115)) (node (lf 101717107974297) (lf 9150566958536455831630) (lf 101717107974297) (lf 101717107974297)) (node (lf 62129453998121) (lf 738671709728833556) (lf 62129453998121) (lf 62129453998121)) (lf 3211625))) (node (node (node (lf 13355786375) (lf 113260637044780) (lf 13355786375) (lf 13355786375)) (node (lf 98967120789636) (lf 900818886352863272) (lf 98967120789636) (lf 98967120789636)) (node (lf 1646665) (lf 122606687060006) (lf 1646665) (lf 1646665)) (node (lf 16577880247) (lf 9003001990056021557284) (lf 16577880247) (lf 16577880247))) (node (node (lf 918820095354028164) (lf 918813493921382416) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11745419407) (lf 900825483422728236) (lf 11745419407) (lf 11745419407)) (node (lf 925713) (lf 120959097602136) (lf 925713) (lf 925713)) (node (lf 17249018097) (lf 891813888269008952) (lf 17249018097) (lf 17249018097))) (node (node (lf 3691192343) (lf 783709901133545496) (lf 3691192343) (lf 3691192343)) (node (lf 1098979476296319140) (lf 8855337977568157040698) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853197) (lf 666609716570521612) (lf 14832853197) (lf 14832853197)) (lf 3424565)) (node (node (lf 121506572181645) (lf 900805692213264412) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064422427) (lf 122604673794056) (lf 33539064422427) (lf 33539064422427)) (node (lf 1974507) (lf 828743699323617300) (lf 1974507) (lf 1974507)) (lf 3506553))) (node (node (node (lf 84122371432583) (lf 837768497676632116) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035927981061849222) (lf 963875879145439272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 1004413778987139114) (lf 120410416455883) (lf 120410416455883)) (node (lf 140754200477940) (lf 909818389160493094) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1140957193) (lf 7600869285471334072336) (lf 1140957193) (lf 1140957193)) (node (lf 63225878454323) (lf 963883575726948396) (lf 63225878454323) (lf 63225878454323)) (node (lf 2007251) (lf 7305541231908302716936) (lf 2007251) (lf 2007251)) (node (lf 3326217) (lf 115454627168316) (lf 3326217) (lf 3326217))) (node (node (lf 48932092846101) (lf 7527082313574408159256) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802102669463) (lf 9150512907644345892928) (lf 135802102669463) (lf 135802102669463)) (node (lf 843811) (lf 6789149493632830849036) (lf 843811) (lf 843811)) (lf 3547567)) (node (node (lf 1269911) (lf 9150404801462079504412) (lf 1269911) (lf 1269911)) (node (lf 33539064504349) (lf 1004411577950584844) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911055) (lf 990873288056700948) (lf 16040911055) (lf 16040911055)) (lf 783715955024183312)))) (node (node (node (node (lf 1335431) (lf 864780749122306076) (lf 1335431) (lf 1335431)) (node (lf 10805813401) (lf 8043699236229295472668) (lf 10805813401) (lf 10805813401)) (node (lf 17248559289) (lf 1004423673115541524) (lf 17248559289) (lf 17248559289)) (node (lf 16577880275) (lf 8117333094534983532580) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624254603) (lf 927851485340483656) (lf 13624254603) (lf 13624254603)) (node (lf 58827831894059) (lf 1117012562409111592) (lf 58827831894059) (lf 58827831894059)) (node (lf 13758980237) (lf 105015709335608) (lf 13758980237) (lf 13758980237)) (node (lf 140754267570396) (lf 8117477213021594533930) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 12013756563) (lf 7896134284241535614992) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834789) (lf 8043681235024925491252) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798001593970114710) (lf 6272640657369000624136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391773)) (node (node (lf 828750302635262088) (lf 8855337958876459368472) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 66524279136281) (lf 8043708269816829296716) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911015) (lf 76971720015884) (lf 16040911015) (lf 16040911015)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 119857706909736) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 112155286667304) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 122606553071652) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712114357) (lf 909817289648865316) (lf 16712114357) (lf 16712114357))) (node (node (lf 81000834017453136398098436) (lf 7600743184681767469072) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1351112876580175884) (lf 864791188308672556) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 5302231057) (lf 122608834904134) (lf 5302231057) (lf 5302231057)) (node (lf 1958111) (lf 990889780731117618) (lf 1958111) (lf 1958111))) (node (node (lf 10537312403) (lf 83565836828696) (lf 10537312403) (lf 10537312403)) (node (lf 93091568025198314593337364) (lf 7600959378354602573878) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003407790235) (lf 9002839845076273135624) (lf 138003407790235) (lf 138003407790235)) (lf 3162411)) (node (node (lf 51131384569883) (lf 810733698323644444) (lf 51131384569883) (lf 51131384569883)) (node (lf 136901614297241) (lf 9150666044325327929434) (lf 136901614297241) (lf 136901614297241)) (node (lf 108807751488355205353373736) (lf 747678906030800916) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3285391))) (node (node (node (lf 13355901063) (lf 136350381572140) (lf 13355901063) (lf 13355901063)) (node (lf 56628003282983) (lf 1080962874132037672) (lf 56628003282983) (lf 56628003282983)) (node (lf 57730333745223) (lf 1004418176765280294) (lf 57730333745223) (lf 57730333745223)) (node (lf 9150697582724241866934) (lf 7453250308979743342630) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301985295) (lf 1116971880478474256) (lf 5301985295) (lf 5301985295)) (node (lf 12953444497) (lf 1080969471201902636) (lf 12953444497) (lf 12953444497)) (node (lf 12470512451469747699730) (lf 134153237332056) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 3187075) (lf 9002920936257845018680) (lf 3187075) (lf 3187075))) (node (node (lf 10268893319) (lf 864774695634173976) (lf 10268893319) (lf 10268893319)) (node (lf 1098979476296204436) (lf 8855355991966666555450) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1810589) (lf 6567779557548658819084) (lf 1810589) (lf 1810589)) (lf 3506487)) (node (node (lf 990879889489084556) (lf 981870486713892892) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 94905178124558541550600218) (lf 122604674023432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16108044492) (lf 8117396136133673811988) (lf 16108044492) (lf 16108044492)) (lf 3416479))) (node (node (node (lf 110510650499205) (lf 1116991674574110772) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112241189) (lf 918844280247222312) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 1004423674591936554) (lf 120410416439435) (lf 120410416439435)) (node (lf 140754200477880) (lf 91266445148198) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 9731940489) (lf 9150395787665754980368) (lf 9731940489) (lf 9731940489)) (node (lf 92487031319405306755432466) (lf 1117024657037197356) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810581) (lf 6051198663690790535176) (lf 1810581) (lf 1810581)) (node (lf 3326221) (lf 120953259130940) (lf 3326221) (lf 3326221))) (node (node (lf 84628054252200188107210772) (lf 7084369463003828371480) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 135801968320663) (lf 7600977402648716738632) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990887) (lf 747674510937079820) (lf 1990887) (lf 1990887)) (lf 3260743)) (node (node (lf 1237135) (lf 7600896313666168111132) (lf 1237135) (lf 1237135)) (node (lf 35738221912093) (lf 122604942458892) (lf 35738221912093) (lf 35738221912093)) (node (lf 1974385) (lf 9003001981259928535060) (lf 1974385) (lf 1974385)) (lf 918823943845543952)))) (node (node (node (node (lf 729663413244969092) (lf 1080953531236483100) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 12953329817) (lf 8043708243428550230044) (lf 12953329817) (lf 12953329817)) (node (lf 680003) (lf 860278799299035172) (lf 680003) (lf 680003)) (node (lf 16309182643) (lf 801730899531415588) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624369291) (lf 1117002669690388552) (lf 13624369291) (lf 13624369291)) (node (lf 129204361715851) (lf 900815587817930796) (lf 129204361715851) (lf 129204361715851)) (node (lf 14832738445) (lf 122609103093820) (lf 14832738445) (lf 14832738445)) (node (lf 2105595) (lf 828760191998033970) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 8855401004873196158992) (lf 1220629) (lf 1220629)) (node (lf 64324987412517) (lf 7896125296833490157620) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426882121) (lf 747672310840082440) (lf 66526426882121) (lf 66526426882121)) (lf 3490079)) (node (node (lf 6107389979) (lf 8043699234030272217112) (lf 6107389979) (lf 6107389979)) (node (lf 31339638497305) (lf 8855401037858544992332) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108016365720617126) (lf 891789699013197836) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490145))) (node (node (node (lf 1351813) (lf 95668450738220) (lf 1351813) (lf 1351813)) (node (lf 55528894308389) (lf 131948911886376) (lf 55528894308389) (lf 55528894308389)) (node (lf 118210990497927) (lf 1099000915631702052) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121147479) (lf 1098968476816998436) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321394720901) (lf 6641530507245635469328) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049810447) (lf 963870381587218476) (lf 61026049810447) (lf 61026049810447)) (node (lf 647185) (lf 1004423676739420234) (lf 647185) (lf 647185)) (node (lf 1056889) (lf 9003001997752602951730) (lf 1056889) (lf 1056889))) (node (node (lf 10537345173) (lf 864774695634141208) (lf 10537345173) (lf 10537345173)) (node (lf 99517816152213) (lf 8855364996966898057270) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029609626) (lf 74773770502152) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457325)) (node (node (lf 51131384569869) (lf 918820090991149084) (lf 51131384569869) (lf 51131384569869)) (node (lf 136902151184537) (lf 860277697908342792) (lf 136902151184537) (lf 136902151184537)) (node (lf 2056427) (lf 6789167512429386874900) (lf 2056427) (lf 2056427)) (lf 3178869))) (node (node (node (lf 22541666230281) (lf 864786796906020910) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952419553314) (lf 1116992771199516712) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7047028745) (lf 1004423674323501094) (lf 7047028745) (lf 7047028745)) (node (lf 66528306077753) (lf 828753594928267302) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892722831) (lf 927820693310373904) (lf 13892722831) (lf 13892722831)) (node (lf 12886327440) (lf 963880277192015916) (lf 12886327440) (lf 12886327440)) (node (lf 14430134419) (lf 134153237332072) (lf 14430134419) (lf 14430134419)) (node (lf 3293443) (lf 990893080071340088) (lf 3293443) (lf 3293443))) (node (node (lf 14429642899) (lf 963853888912719896) (lf 14429642899) (lf 14429642899)) (node (lf 65424633258023) (lf 8043681241621995257920) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827023) (lf 7453223273088327909388) (lf 1827023) (lf 1827023)) (lf 3473723)) (node (node (lf 221207) (lf 6862999529118679597084) (lf 221207) (lf 221207)) (node (lf 1126004372998078634) (lf 1099000913752653832) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7449960495) (lf 909808493555843092) (lf 7449960495) (lf 7449960495)) (lf 3506559))) (node (node (node (lf 7379382255801213173892) (lf 900822190994817082) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833158153) (lf 1080973869248479272) (lf 31338833158153) (lf 31338833158153)) (node (lf 981897982156300426) (lf 1004418177570586674) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056435) (lf 828755793951522858) (lf 2056435) (lf 2056435))) (node (node (lf 1204243) (lf 7600923328666862616592) (lf 1204243) (lf 1204243)) (node (lf 102816485367955) (lf 8043699246124900122670) (lf 102816485367955) (lf 102816485367955)) (node (lf 1761367) (lf 9002677715489687502856) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 115455700959314) (lf 3178773) (lf 3178773))) (node (node (lf 84122774184073) (lf 7084387477402337886232) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 9150503904843137646664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990819) (lf 765688908372852748) (lf 1990819) (lf 1990819)) (lf 3195211)) (node (node (lf 1826959) (lf 7527136358968959959068) (lf 1826959) (lf 1826959)) (node (lf 516151) (lf 1004392886789505044) (lf 516151) (lf 516151)) (node (lf 1974511) (lf 6789149506826970382372) (lf 1974511) (lf 1974511)) (lf 89620398538776))))))
set_option maxRecDepth 524288 in
private def p29056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78a004c6e300111b7e36f80088db71b6c00446d58daa00221eac3fd07a90f5e1fe83d688d7107423544d9883e1362165c23105953f662ad8fd89fa708547e945e5880a179279bc55b1e6d3ee62018fb89f8308bc7e04f9f8aba3e7a7ddc4051f753eae0618faa9fcb0ee47d74fa58d8e3db27cdc5bb1f353e1630f8f849ed30ff47b44f5f88363d7a790c5511e41092e01d824a85ab102416a42a184620a82152c23105490a8e11882a28a73156c29c4f1b84663c6a254c55f0951129e2af84a6895b157c256437b880e0dea1bfc40706fd0e06203838087cb10141f243df880a0f7a1eec40507b909be117826e84d708bc1354271845e09c2153c231054d0c0e1198302860f08cc1834269845e09a228bc55d0a2d14562ae85148a2715742894379880e0de21bec40706f90c2e119830a860b08cc182430984660c22154c2310551143e2ae850e8a2315742884419880610627a7c5e71e3915062ad85408a7b156c29e453b8ab614ea29fc55b0a7d3d1e1188fa4849f08b41274f198aba3d1a0edc23303b51c3e2038f4e840b1e740f0c7cd0e1d070610280a91e3207840e04fe3827e063a136c59d04d92cae28e8b2a9fc3017c683478f8f421e3a3a9c7cd0ea53f7e0d281d085970b2c04c82a49fbb1c1c3e14fdb8b9e16027ecc1af1e6d3f5e02c859d08993f5611986850cfe0c2a072c0e501c2007a7e9c6c70ac53dfe2628f7e92f33f4c4bc8941071e29724bcc3a512f13f4e4c18b2f072629a27e8c15b1f793f3e0d780d9040136e610a8db88bcb1a141ef45e38bca178c2c04fcd880e05641bc4fc78342007a67ec79d0f971f343e54cf399e633f449f8391127533f61d4839714b533ce1d58395074e25da671cfc719e606f40df8ce299e733f40dc8cf29f8f33e467681bb1a792cce026802f00f92b365998fc693f72b3450289fb07d2276a7dec55d0ca210f428a4db98d8e158c7b88410959b3ef456c83eb159935d66dc8d75037239ca1f0c40507c13f2e026807c96672ccc1d2838f14bd2cce53a839316653f260f681fb03193f1e4be894d071a26327e2cfbf1f813f0e00a807c9f8301341374fbf8b36165c35d42f584560bd27dec3f107ee2d227ddc68507c13ee6366841892f325e41c689829f6f163c0228fb58b6a01ac7d9c7b30ddb1e5c3764fb1843a06527d7c403043e10627d6c0d5058d3eae10c85591f4d0f8e20283e29f53101434283e29f4f06940eb4fa58b9a02841534251845a0d041284fa38be217b42c04fa19206281c0548ada9f3f056c289473b883a16ec39d8f9a9f3b07940f7818e9f3708a4047829a9f2b08b47ca4f9983ca07bc0ca424f807e093a7cbcf4302511c1e3cb87069f2b00dc12847098ec21c227c4c03f04993c7e2ce8f1e869708b41a58f889f27181c080812905ea3e463a486fe9f1f034436486ba9f1b157c2ae844c9f170b5404d80e909011d263e987489f1300ec1274f87843a065e06f80fc8327064c0f381969f0b046c273436187fe0d827b6c3fb1ed93e0e02980e9089909b6117805905a209b223fc09708fd3e060d381a308fd3dfe26784bd12193df63b187418fb61d027bdc1eb03fa03f23cdc79b0e2f1f5c38b468182b60652068c6810cfe1602066c0cd001a03427bcc22f04d93dde04b84809e3f08bc78f4f75833a14ca255c55f01d212aa7b9c09709053dc63b5879f8f421e7a7b7c03704993db610a84129ed7056410f83b303293da633e819f07a91a2620286890bc61aea7b3c55b080a1a2c35d4f65807a109a7b1c6350d2d076e30f811b060d07660ec81e503b53d862c282469ebf164c02384349ebb09d41228f5b80d21f5639286e98faa1ba233cc6850d7519d633c86a10ce93d663c587db0e153d5e13e8e669eab0a0c1224f53805a03dc0654f51844a0cc415582488dbb1b743e086269e9f19540b2837c9e9b06140bf82009e97040c0954f498b0e0cd41244f478caa05942894f4582563d0e39487058f6e1c123bec77d0fa61bc27a0c039084d3cfe0a8863f02f619a479ec7130f421f3a79dc3ff029e19041b18f398cd21d443ed87c89e6f1a0c29e4087812a031a042c087001602120c3cf37030e052a79bcf2f040206040a54f358b9a02842404f33812a0b241524f318296006479780f9018d3cbe086810b04013cb628686568eff1d243e987be8e5f1dfc39744ab8be612aa257c55f0be612ba78ac23306863c52795c159075e0632398c55f09551b9637287308ef31e5c3bc47718fa61df236bc6d70ee11dfe3e987ac8e6f1f4c39b47738ee61dfa3d7c15b04011e2636e87888f07163c21946d98db21eba3b9c6d90ee5092e116834504951cee236873b0dc31b843c1424d845a09323a5c7d30e5d1ce63a587c70e713ca611682508df71eec37d4f2782be058c00f4f2582c2057400f4f2382ae055400f4f218d06069c29e4f1f80b209ba78ec55b08de12aa208c3fb08213c6e19d810f060d3c6605480f09e2f3c5c1ce83850732297a78bcf1716660e1c53a4f1787160e8452d4f15821e18541834f1383ce07bc0eb4f11934614745d04f0f8346069c2414f0d83d207c40eb4245844a0912755ceab1e1a3c3c71f83111d653aae7558327061e0c8c7124f0f862a0cac70e4f0d9e1a3aae755831b0662386a755ce33062e3aaa786ce271d3e0c7c7644f0b899e240a784c4c71211) (ReplayFast.packedGroup 6 0x426e2028407060a0c0c7e38615001e30047948c65066a307a84cc407081241ee02682689213148483d49059212133c25e89049213242425f8b84a05b187481650978056090284ac6311f45424e0ad818ea123030c847c21903ad4236012827f0b0e0cac3eac06b0faa091a845c1b10d1614f2844c6c9210f18d4339508581b2036c00f508383460684840c07500de007a83fc653070141f6321815306c541ee0a8863f0a0d41e6174862106a941de792801f05f60df282fd05f099612f45c35075899612e45105073897a283a838c209033a151c3cdc79b0ac541961cb814f0c820d8a3ebc5ad0fad264e8328992a0df149429189349a9f06f40df8d4ea0cb1494832506d82ca145a835c20f02f5264e8348b8d0a4e264a834c51b0a3a2662833c20f201141962918519135d418e31f8666957f053c0a88abea0c3149c788411582320454100504389b6143a48ec4c70966247280ec0e70bce410a800c555203a400400f505f972612e45d8505d8be603a4256505b83463ff60718ffc9653054c5945059861a3f1c7554fed842a0a341f4867d033e3fb41eb875d8eba1d9282bc09520ab170c15250539efa0b12827c2151fd9412e33e8532a02712cc26384c112092c9659281b120260f8a824c1330282007a823c02d018d40d626d8512a05f1b8c0f0817284c7010c1315001834204dc0e94fe982a2078a7f1c2eb1ed13f1e08783029a7b059428a47598eb21a72596c1a503a92ca63218360964b11d40d7853e961f2c3c0bd4b1b83560802587c1e10dc527a60ad8f328f4b1b643d2487789b63c6238dc9e9161e412443b871b043234f459480df0bce12b42ea8b2509822c6c21d8b2d017202fc81a4b2d81be08640cb81d91e26075c01781f303462cb269ec9e904322c3c43b84b909662c6c59280c31657076478681d7165603f2596c55f095a080421d8fc6965700bc038903a961f155c4f44b0b880a40ba559c02f1ec2007a52ccf6100f927a6585871b20962c3c4f48fe3164a152c26284c109662cb458d8b2901be179c256843b08722acc59582db01ee3de452c8f951a7a39cc13a8e3a9fc73fa426590469617412c58789e91566154c592904f014a412c58786c71fc62cb42a189e9040e0714800819903363ea4585505187ee0712827c54320962c3c4f48553164a130458d8ab3165541360f087670825400604a871b09662ca416d80f30bce0a942e6873096571c6c2598b29165640027f1c4c51fc5412e38d82dd20932cb426284cb164a411e2108b1a91ef0fc41468e8a8e3723dc2678b2d098e1c6a822cf1f08c9404e15282a10b9a404a821c43b095941062ea82e68e37175459241c58822071438d876aa07f086403a801f034204bc0e8503d8c32195a81dc1a10346007a81cc1a51f5140de10b813f1f3a074281ac01f2067068409b81d4a063193435d502f8d0e0f84816c6190d7540ae2f082c4a053086c7d3502780763ca2812c5b520471b6439246e18dc21c7a559c3f7156540862e182a28f5f15743d7413b827604bc00f501f827e064a80ec0c5028a074a80dc1f11e6d40662078fc502f5405e32181530a1140560ac837ca02706c429f5011833e19f41eb4533833e14ca807c1e903ee063a806c15906fd402e0268f78a01305440bd5007834e14fa802c59d0895400e0f880fca00325d403d8f869fff085c09f81d29ffb11cc0514ffb88de12aa7fcc1b10d1614fa7fbc43709513fd635885149fe7081c7f8c6c508213fbe2ae84db1e411da615b873f0ed13fb636384109fd712ac171479b8f3607127f4c5d516593f9e06f8f4e9fc7154c5924fcf812e033a595c4b3098a2ca459680df0bce0b742568b0f086e2cac6dc47bd8eda1ef27e2c7130ed53ede7b080809f5b17841634f93893e03327b1c09901421cc27b0c049009608027aec6df0e3d3d460f187aa9e93179c2564f3f802601f279dc2171fc53cce21b85149e6300c47944cf38236187c1844acd806a3cc23f0c4591f6d1f7e1178fc48fbb08ac7c947db804a3d723ecc5211e7d1f5e1cb8f3a8fa7156c7e7473b811e1cea3e6c4011f591f1e6798acc8f07106c3c147c180563d223ddc5871ea11e861128f608f2f191c33747958d923d8a3b7c2311e650906112824088270fec20942c588020b1214dc22905350a661148298885f106c2174435883610d21b1c3ff06c5098e113826284bf089c12f4261844e0982163c401058d0b0620082c088db107423642c388020b0a123c225048d090e11282428493089412442f784560bda207c3fb081d10361fd840c88170fec20544d7883e135a218c41b086110ce20d84328e3b1dbc38e476d8ede1db23acc76f0eb11cd63b7873483c71e840f1471b8f421c6a3b0c7a10f291bf63d086fc8e271e8438940098ec20022396c7610e591bde3b086f68ddf1d8437746df8f2e1b7a37ac7970de91d163dd87448e7f1eec39f47338f761cca3a7c7cd0e9d1e363e6878c8ebb1f5c3ae473d8fae1cf23d3c7db0f4d1e4e3ed87928f171f6c3c5475b8fb61d6a3a8c7db0ea11ede3db87c08f0b1f1c3c247818f8e1e02379c7c70de51e8e3e987a28dab1f4c36a47878fa61e1a34ec7e10d391eae3ef869c8f531f7434e47a78fb21a722b9c7a70ae51e963d285728f471e8c2b947218f5615ca38fc7a90ae5078e38f81e28e3b1c840f146e38e3a)) (q (ReplayFast.packedGroup 6 0x444e2af9114995712cc25e89a0987b266c26289a684a330f48838cc104a21a5448f86a50d66157c6558cd50cde444c23491158a3626a2889c55b123e1a943598cd50cde24ca655c91f0d4a1acc66a866f19bd30f62a98250933f15742ad8f84888b15742ad855f088a111c2ba8013090925d62a3899e9267146c4d8425184a21ab435284fb0d2d094682986ad0d4a1a5c4ba8cab19b615740f681f50ab6157c60c81d5037a0cbc18c8933187a321c2a28f851262332c2e9852904a233040068484a0a71ab4352902b8c761a5a7eec1010c0e161c01581291edb3f743134ba983da07d42ad89b10a8e24d40a381d492eb247c31a89750a3633525bcd1071981267606b902a923f26742ea891e933b267448b8ba916f1318e3638f6d01ae17848294b798aba157c5ca84b9220e2de47c48a85198201ec61e84a317ba32dc13a8fd718c52ea60fd855d03da156c2af84b31752151466d84c1170213dc5cfc07b031d245e2ae855f173e243c2598916973f15742af84bf098e2e5248fc91f173e15742af84bd098a2e525cfc55d0abe2eac2598b9ea22313dc0c7491f933a07fc2ae81ed0abe444488a8bab097212fc5c59113123d44560ff855d03da157c25e84cf09962e0448b911380f603f2888c9ab093e336a4d5c56119a926762ae855f134a267425e89ac933b17542af855d134a156c4d59107133a11a4660510f8a46335422f8bd697e715742ad86030c0a2fcc886c11109cd442e1ac82f4806300c4126510997de3f5c5f351078ab6157c882c5c108f941d60278446a0e71a2c0d883e2a00b01648024a09a0ea41cc50451038d9e19da33cc6cb0cf1400e0f290029243149c49051018b0642b287fc04704c143f632e8622a1e30ac487850fb8af60a9a845d08b090943e619882b1049143de19981b91e9543d62e185d6a1e70b2482a50f1865e06e47a28248a1df170424050ed854a15d47bc50eb8b9a120a811d023048943a62c78459008a10ca873c4d90eee1e0a872c36504dd098e2c88262a0db163c22c85b497b70d9418346dd8caa41b212dc6dd17b50966113825904b63d720e2c2070389438e084860d09b12a9e45987aa954b10142018aa5154e0fac4e44bdb80da1024201824704ee2f6c16f50e18eda1f4286fc40708060f0286ec7d10eda104a86dc405080e18541a08304867f1014203833f1f8d436600780190195435e00980caa1ab003c00c80cea1a710142038615067a0c125edc06d04ea03dc5ed50d18cbe1892600c6050c4d2f9624b8be480db300424e806d21323dec86150cf80d23ecc2d950cd8cc616d2865c58f0b651dce3b9846c8ef3040c094471f8ef21c7a864c6ef00d5431e005824ca18b1d4c37150c38812100c16f50c18aea175a85fc15120c642f679e8176a17717047bb4c499892292285cc40708060b9285bc08b016542d6012831f0f411e963d285b4a167408c2d950b199be41844ce50af8016109a84dc5bb08d940964d18c5998b22cf266fc4ff0a363c4262cc38f072e2daa62ac4651ec930060368c5918011e262c1832118a910d621a84d70eef1e243bb4cd38b0a40943d04c998a8a26c2632c5830b6a1ec43db86229243248428e88ba98c31a9c20386b5080631823f0c5830cba1f82459c0d703c522c64588391116531861e383c10c7219ba62ec101063a426a62cc4070812002c1344c558c0e42b2622c6df0e5514f635781f309de13d429e4c019802109a620c4070812167402c8270983f307c6208cd70cbe334a620c6630cc2337a60fcc91192e197464c4c01880e3c7c84c846497cb17047b9406d80da31742b08c5880db01b427b8c00978705c403547c1809e112a036cf89183e00ac112806d061a10242018c5518ca161c62287c1048e428462082ad05be2f9407b8bc318c1311662a8c65188a3e2460f858700da0c3436ec6dd0e513e5e7cb8248a15b19743124bc385062f0a62ac63b00d931163038c55188942ae20284072153046c30f830aa14f00cc2134c55880a101c30186050616046c62a50a58e4e02ca39cc49d084d0bde001800505361ce417b50a3801a0932850c4050812408284fcfdd02511c9e3798726a13b197438d509b82523d0c3d04c4d805604a47a182469603183408484d6954705bc094434b9546091a036c34b188a426c0364af984922a8e31285b78f6e1ca21a5c24f183e01b418b8c4c80db101c204806d15f210145808aa3051a408462042e5a1420f0a036c34b183e01b42c28c6080db101c201909d078201b40c48c0105ca0d2c60f802b02d2427c09487050e520924036834b183e102420182df01ee2f941588c4c85cb101420380ff02020c0c622406d978631841a58c1f004a31642038403213a0f040b490a30cb2427c204858508c20a0c3d0872b0e4a1bb436c806d0b6e03b42fb82e4a13b428c35386b50ce618d48514c4998920e341c9896a989324e41c78a4c8697427c0fc81eb0806429c1a58c011e5200c45e1909d214a312284ec1f903d6101c201909ca14f428485150a5831a05ac49c838d12d5428e84f840708061c6c1e18c4907220e5452650a18d4e1ad4337509fa13631142038403213e307c188831f1892319431a83c2a13f426c62286a7080e1ad4201909f18ca0c54624866f0785427e84d8c4503f207ac20384030696300479483130062312484ec18f0781) (ReplayFast.packedGroup 6 0x15747eb810f068208ac0f681f509aa13dc5f781d7007a052c0b48435050600943f08bf689ab0d9478d857b0edd097e1148573067630141a0822b0d4a1acc5f98169031219bc5dd828f04be415c15c8c23086a0094021806b04c21d2c373443597ae30845e7428f84ee0a0c5e2425f8ab62f941158585044a267c12f8c5718a6310c62d841f0c0a16ec21a425f8ab62f940c4816904561614112899f04be197463a8cbd198e2f5c20e85bb0c0a0094021872084bf06244cf822b0aba156c2da87ad0f621d2c3db8be706b2098c12f8a4115262a5c41e8bc717aa0a3c26a4be799aa3c6a5ddc58517ce2fdc5dd82770cba3ed2611cc4f18b63086198909c97e708a42b9833b0ae62fcc6028c2097e715cc1a0822b17e62f9c13b8bf70cba3192610c10f0d5a1a9401a90e2845315cc19d810f180a44c41a0822b0d5a1a945f18c3f006a188c11485c320ae0ae43b78c211846438e0a581cf0d2d308e3118583031230dc5e0865d04fa010c2da872f04c1188e2ae855f21c508a62ad8be51862308c2dd82290b06267c6198605083e1e8c3df8622a287025415251418b861dba7dac02500863ed25c6cb8d196544f62ae855f20e943f607b807c8fab010c3ea4c118aba25c628d852712e1303e2808bb2980b13ec2b94b33831203dc59945738ae613d489e8c1697c3113c39cc0390e7115ce60e8c110ab60d045f08be5181e1074115913117fe16141128c030072127460285730f6e43f460a4c058ab60d045f08be5181e16e42dd8c05012a0a942eb913f85b6032a242c55b0abe025c242513d8ac2305289dc55b0abe124c23f4c118aba156c3028607180f30447c28c06a27314043d686d71ebd44de1cd913582ee3f142075133828e0332898c341221e3dbc5f0512f8ac230da896c01902951f6e02187da86830d04895c491220d44a6087814aa24f128c5bc51258b22010c13e82609eab16147aa47a58b0a09121a0c7a509ee0d02311c6230cba30da891c18900f944862e182a6a21f00ec126510d8b761e8a871c5910b1e3f4e6108fd7185d3dc610a86c708263dc47e94baf87c63f1a3d2c341181e1e9411586a50d662ebc27a8c1d182a19bc32e84e9175a14046084baf88ae30523d2cc0f068202940ff81fb03da303448f8bbd093230540c780fd01de122c45a851d122d10d632e87a4868302940f681f5068210d460b8c0f03a62eba601c55d0abe16442c78c031fae30325d7c48d183a08ac35286b3182a19bc32e8baf21c63c442109120a1c7118422b8bbd123e3032788c54714212ebe2ae855b17662e9428c842117212e362ad855f08a6128c5c14435868210d483490e3091a13c411586a50d6619bc5d784f10aba4434294910f171a1084788813f2243151c50d510f88c2115c5ea891f196144362ae855b174a2ecc210851917192ebe246855b0abe331c2948ba5175e108425c8b90a1c710d41a09069091a13c411590e30cba331c294910d0ab6157c5cb84a3196602940ff81ed0ab6247c5eb80fd01de2442886c529014a07fc0f6855b0abe10848868b83094632cc48f8bd701fa03bc483510d8456443c48f84531965438e66c8ccd0a5215742ad851b0a462e242108b9c9937326c32f865d1925326e66c8663193541a62b08cbc971b15742ad8b91171a41a42a3813f142143262ae855f0b22163c6298fd7195d428e2ae855f18b63f5c6595061805e06247e1c04d01053db62ae855f18ce3f5c65c4ce18aba156c8864cdb821e0c2266ac6030c4510d61a0822b197e337421a822b19ba160c35286b309e233243378cd10cba3354230845717b2247c65a4cd5999615742af8bad0a0232d47eb891f18be2f64021827d0b6a1ecc376851d00d52eb62ae855b0abe2ecc5c68bad084211a45d0443599960004002802117b213c448f8cc919a232d4302850108ae10d2665c55d0abe16442c78cc198be3f5c65a434189f6303c1a084ef182e02940f681f503a63044294855b13ae06fc6054cb78b0a00a4124434189f6302c15782b1180a2ffc12785c30d5a07d41a083e121460a9a643c52921c530660078fc2845708ac66a4bfb897a2e2a26ac4d50f4508ae2b08cdb0d2a08aa5eec6350e352de60238593086509463028f6d1e9508ae115848704a22fec2458b7884a308ac24382510d4a1574359855b0abe11fc660848919b613a48908cd50cde43246658bdd08d2247c65b85010e0508ae66a822b04a21a94359866f093a3062115cce117f6448c66a86b30d4a19bc864822b198209442488c1982d21574830422b923e32dc128822b19b613a46658501094615742af87038a4e2eb2115c08d123e32dc20d803304a205a42ae855b0a52332c7c284f1190e306411583210202009c0dd812b0dfe1c0c36a86f3008202c4076807c943f156c2af84a30a52287a891c6a50d6633543378bdd17f609440b481ff0aba07b407e80ef1241448612884f719aa05b460c511f841e33f635f856319fa19a288ec495220d446e3c686e2a1930944352855d0d66156c66a866f0a4e14745d94709809e3e32092c70902491c868648720923f15742af891e935727942a38b20923f013c231844684a326ac66d84f709d2332c128891f03f607b424c8cd5031e14048538463196d44663038626a22f156c2af80a10b9a121288ac6150611444e00980c69267156c88984691265))) (q (q (ReplayFast.packedGroup 6 0x15dc2ba804105320bdc1a08573020e33842428435195e107c3d185bb0ede31b217bc031185e3db42c1802b066a0bdc082865f05020d2a17bcc51009a3db40188c2f05321d2419a84d904d200ac2c182c918da428c85687c50e5a1eec64e42998b061efc17b833505310bde3df87ad18a2160c11485770ae60bdc1a3857121a204122b8c58300824184851844f0cba16d21a3c31f065615bc08283651e350bde1a081070ae631441408b33020908a638482291f1230ba114c2290ade1c74082870905ee08a42b7871d020a0a042c28225133e10d420f8709008216246368347020e44ec65785bb0ae215cc27d8f6d0c0a1e8c3918c9d0556090a1a3c2290ade1c7408282810b0a267c21a834100520d1a2c4c2290ade1c24628804d045e15c41a08573020e00bc0878095003d15c6114856f133e10d438e810500560a042c28347848e1cac38390a30493040c55142298e12314402681fb0d660ba4114837d04dd08a63848c511f82402c1148249185e0d1c7b68321068e3db42c18570868f0d1c798457198a2181c26c87490f7e0a6685690a284bf00b407b8080849308a4015831d0b0a0ae4628825f020e0b2463682ad0116092439187370e920a642b884d884bf00b4015831d06b2314402680f700fa05a485187dd1eda13d42b08cb4845331441a085731666041a020c5890b22163c12f804105361c2411491310ae6188c2c5856f063e13ec7b6458b8b1216442c7804105361c2411491310c46097c38e810505ef0c8c64e42298b22163c020829b04be0c342c48c5104523cc43114229863a0ca42b7869d0209010612f830d00820a0c30140418b22163c114856f05ee0414312846104be0c341278623063a010217bc25f06220c4c17b42298c4a118402d858f0b2207ec35281ed0d66156c1148105032a19dc0b8858b0cc626647b68421134613d464c8cca8453189402d858f0b2207ec35281ed0d66196c08f816d031e08a47b6866f0cba2532114c62500b607b40fd865b023e063c2c8858f02da097c186861504520cbc3118f95023e07b40fa810703a206e449242298b22163c12f830d0b1215742af822918a20d94183801521c9196e3128461008118962c78591214515be2ae855f0add162e12f832b065a0bda12fc58f0b22097c851456b868e093a2b2c283048d13661ac836518f6040417a42f7a262188a12fc58b0b1e164426c8f6d0cba097c35986a50cde0bdc2b9814309ee189217bc58b0b1e164426c8f6d0cba097c35986a50cde0bdc2c4811f0aca15ac27486259752332a2b5c1fb03da063c1d7891f1f8231422b2c58b0b1e164426c8f6d0cba15942b586250f861c1c21a81030ada04a431180271ede041a2c5c2f70b1e16442c4865b02da162c14d871d923e314434ec04d21c9196e35284d90d5a15cc2c6c4f70d2d162e2c7859109b23db432e85650ad618943df87490b1205b414d891f18a231ec7e08101221513662c7859109b213bc21a44d989b2162c0b48c1117b9162e26c858d0b16180e12786228b1716442c7829b08c215940128283048e1cac38386ed00d6001c2c5458d85ee163c2c8856b0b12247c6288fc1009a43941ac824f18f6188c08482f50e9a1c1c2c5cc050adb00ac09444d985ee163c2c885650ad616241a38349067a188c601802b0206136409486ff0e0a1d24394824705060a6c48f8c5118f6442c7e044d9805605a40b6829b123e00cc6288c9d009a43c403e80f7020d0bde2c8858f0b1610d4082856d2262188c14085730682041c2b2856b2276432427d8f6d05ee1efc3e287870e5a091c00284d90a5213dc665458b8ada13c42b9456d8b22163c2ae855b0abe15b40818101086a3e142b7cc7b1fae311a2b6c1fb03da047c0c8858f0b22428c082816f0d661a9433b86630aba26bc28c89990ab626c42b2856b0abe108466f89330a8a4324665847f09ea041c7b6802709ab427c85644358aba157c62b8fd719610bde2b2856b21a10a6e2ae855f17a23f5c5e2425f8c42163c2c886a50d6619bc84e90a284533f5c62741058aba157c6458fd7189501060828c050ae644c41a0822b0ab616242b7856d0b22163c3118f6d020e2f94864822918a2311c7c680410026013c1478bc5004a42d4391825f1886023c36a810909e2315a12fc6ad03ea170c1f082a6845308ac2ae855f1fae45042c78c7b063e156c5f290c90ad615a4636808f193a0f34155829b05ee1cdc39187ba820f15742af9108820b0d04115855d0abe097c2c8858f221208ac12f8591180a163c7b6858d0b1615ac2b685890ad208a42b9855b17ca432421a8585044a0cec4cf86ad03ea0f8c7e383651772315c6288c43189e3e3404782ab06620104027828f178a090c01287230e561ca436f87370dda1edc08281071f360a64035806907a20354105871d0d3a196c3124435806a08ac2c8858f1eda16242c284d5012a31447c68041009e313c1478bc506620094123872b0dda01a40768261893a032a12fc22b045215cc19d810f180a0d0435686a504be2ff401a843518ce438c13b855b17ca330c4cf8ccd083e1614112816903122f7c012804300d61b9c3a5826104c60ae41ac8f1b20ae180c8868c78886b0cec35681f506ca13545d7425f845215cc60286a50d66097c1b28f1b0aee3f04337857306ca0cec7e386ad03ea0f8c2b9833b0abe) (ReplayFast.packedGroup 6 0x2e2e291851b171546860e380cea33f0be47dd919d83de0df28cdc00b0026033a782c65f1e0946660a68380a32f1e3c3b54991897a26428cac6330d2d42d60a786412169212e4258580a32740e4518519184aa41f28c7c4cd22d117d62bb857b0be942f60a78641217946361cd871aa3170df41bd81611ef132661ef8c9907c146260d682a4a30f07bc79b4205840a158a8c2c0c30aab15540ec5183845e08cc1bd51818d561a8c34b855322ff16f42eb517d804a3d6c62b4b8d8bde2e32180c30107c144d61cd820d02460fd489a517b900216028bcc8570b0145de0e480cea2eb0bf41be51738666392a8b8c3211c3d2bd6291851915e945be2d585b1147d45b6793851489bb13747cf516b89ba143a29fc54f0a7d45a646f84b911b5459e04c82a4a2cb054480c5163a2c6130425c8ae4a2c72b742598adaa00f154480350bda17a199a8b0c0ab139d457e00c801501d545760b28380a2b7131c611515982a6141a8abc6a30d6219ba8aac6bf1531454e28e8a92a2a3013c2544f599eb205ea8a7c2f91f75453617c8fbb03de0e0248cc14f12312ec65d884b3174d452e31f8508a227444c38551498ea60d8a8a3c58f19a53d160228f4521954516292852716c545060128c5708b201147ad4f3d8a4e1afc0bd8f3d0ccd43fe0b2837e8b27164c87f4f399e7241f2892c5271f69444e3a88362a21b37c418e8eb88e4f00a439390b6800700a400187278e4e09120eec4b3151105f62758f1882f305f40ee8178a21726cc28e8bb4a2132c9c25f88f4a1fb1b0480c50f791aa12f446850f18756262a872c05504dd40661069018a1c733cc1c04b6d9282048c4de4b6996d212cc5b650d180b23de2864c4b916d93ece02a8fb28e5f1644892872f0b65246e48d84b31225103e20790bfa1c219a285ac1e10ea61f2c48c81770642199a856c6e700d115be293856ea13f0a94838c00d0026020a828c04d00960e027f2c00b22253f4e28d895e9f9f0e8c5164fb592ca147457a4fb386d609ba7cdc397075628ba7cbc52312b13e3608783069f173cbc0a54f558aae03327a2cfb300d13c8608a84e69a7b050c1ab40b7926e147451d40b58c8219a2001c0b7000602d23dcc7cb0f71338604a80ca99ab08640e84ccb809e112238ec1010e39327600982a4993302741524c798a4242fa636c58321a131760158c5c964b1a2c59247dfa1321f7a633c4091f152eee08b8bba973b08245ce45658b0a15922b8c02b0ae119e6202867898cb009c87b48b3880222ca62bc0251ea9098e13e826298a71b1c2064c51823e44c2627c0df1e91312e3668fe4988f156c79044b1911e2234258888a988706941f24c2f8072124c7e74c23897e2a0a595c2191655308623980e30951304632a8d3c923319041b049079232241c5f7c4bf170524165f789049233133425c89189807015c2234bf383de079c0e94bef899a132c25c891a97cf16542244bdd80a608025e8c4c1099a12e44864bcf899a132c260891297932f246e583171b592f2619783191c3d2f1e10c80db04012f16036827704e6325a5ddc1f503e62ee68168308975f157c06f8200975b08340bb4ba9845e16740684b9d8a8e158a3eec51b0fb92e362f585809637082436390508a6b027c29a8482954702541534a258d9219ba511c21d0fa6420450fc55b1635287610d8418926718e433a483d943a12f451247dd8d7e418a3d8c4e919a10946015833504a11c7630382f48e13041c0f681f50ab613bc384871d17ee331c1a0811f09ea074c66881bb0f621f748838cbc8fbb14a42468a168f630d0466881bb143e124465e471d89de158438e84f519911c7627d81070a0213d42b981070e12115c2b087b10aba07b40fa8bf903a61c740dc8ca68f6315740f681f50abe13d427d81d30f621f742598a1c8f6315742af8b9509461ec23eecbf90aba157c05784b315dd1ec68838cbe8edf1cdc3a6c55d0ab6152c2a38b9c8e6f15742ad8a150a8a288a390c54717111c762108a0a8e1313bc08384f50e1212747a0856119921404214846501ee245a384c4f519a244ec65e84ef198e14a408384290e1244ec65e842117191c262ad855f094612245cb469d897a2b7232dc103020231fa312c3b30321184e2ae855b0c26139a311c4bf00cd180e0158f45048d162e18e8bc88b131e2c3e445718652091a26cc02d09b115be35f907089b3013487e42f785ee316a26ac4ef0cdd0d1e00c800f018d0bde1a38c53020e115c35286b30ac2317c27a866f05ee13a426a8bac868f44741a344d58a02315a1a3c56118bd0bde633865d18b508a621080ca820f041c2c184d91ed9041e85184d91eda0bdc114848522620d1c083829b004605b4127830d09a9136611484850c76093a242c55d0abe3f4a114c485045215cc35686a50b19121660282298452428a1a3c10302020d1c21a861f0add0a661b283c28453041c14d816d0506047c0f681fb031e1a942ae86b3128e146c4a686350cdd041e48f8c9d123e0a640838229006230ba114c2290aee16142424299923e31440268299045215dc2ba802d1ede03dc617807d0b0a05a46288c050ede00ac1a3832f18da0aac7cb448586820d1c1a5c02b21e10d1e2ae855b01fe040c273843485333db417b891f05310bde2ae855b0c0a181c21a8f850add0a660188c2f044a31447b685830452)) (q (ReplayFast.packedGroup 6 0x3c3a8fdc0f70a15423e3158a248a171b2c2f3821901be1cc407e8be5188e154434184e589de1a5a270c5e70432173c6278439203a037c39884e10b02118c07e80b9017e2f9400f84e5188d138636585e704320b6c62790d105ba175406f87310b9e3c3c21c84370852157c118801b2072120c62385510d06138426982010d76053431e850b211e03dc0eb51979d4a3b7418f8e2c8a17208c416882b07d2142a847c57f045a344c1b787950cad142e4168835209e465c2854c418ac23442270cc4f086e311c2a881a708061ad420381f91882423c07b8f6f09c214f479d8a251fb631843e38d1323f63242926c6490a29492e2cc86baa49316ac52b5247845e0b52922cf4705a9490e2d58668a48304fc0ea523f8102012402784aca47b013c04050bfa17e104a871c3b9143931160b28c111e324344871412d8c6a2892093c709045500160968005024d09061128275008631141205233843a04f484181d084a3161c12851758c9e45d248cc397123145ae326916a8acb00942b250078d06401a26ec64d09b943fe32a90fea1a31674868503f80de40fa8f0c5f30bce0b828d1d1a323c1449676d8e2d04ee399a7e9c5ad0b62283e5c78547141d3ed631d83529c8b3914140827b1c09391672482731ced2e9e7da91251fa526864d08ba696d7391491e923316d548f61d383ab130948ee35f8562a473154c2eb49a18a4e2682703c27b0502381a91bce6d04ee38ca91ace691dbe09dc7175233874a268a918c00f002a020a8bdc58122f61474428522f95ca12f4575522d937e29941f58a6aa4572b4456389d0a453132c26084b91731489e008801701052f9e0278be6a44b060c1005223886e3042910ce3d243f366c1568e8c8c533bcc73882771c7116de2db862896bf151c5af521d809a47da907d20f147d48366a982af1bf5477615882ab1ad609dc6c141dd83ba131490651dba3b6477290dc9370a4e290284dc5ff213547f619c83809a2334448fe828304ea39e27abcf571a65165e2cb826a8f7b1ef459c521994d22a041d48940a2a7454c4a6851b128d454e2939152a42f0be42f2469d8d3a2b8290ac58508b201145624ce799ea09ec6735213946624dc1d48a40a423350c68f82771a1d07760ee8a8ca41f12f451c520d897a2a0a8e9cd3308be3b6a3dec7bd23a5460610a82091375426e31d9180932f26444cb4b37966e2df27ecc08f21352b5e4fc8ad69ad70ac41558d6a9a8f365c71c82ad1d1133a61558ce89a433f648774d119a42344413b8d46a4172764904c4bd13a5481e6b382751aed48161108fb8a3db47b46729203855e340a7aec0471eb947b690082ad23d94806673827719e947fe6b3827d1aa547f6726827d1c0d346e68d83c6a3f71ffc28e88349c8b250c54583a914d5380e722827d1c0547e61d38395156d34d61ab8d1b86ca0d52689d1f91a36344c680827b1a0d346e68d828104e6348a68dcd1b1a6947e68fc828504f209fc70451f9a3f237fc13e8e30a3f30a0c13a8e6aa3ef165c7bc51f58b2e0b447bc51f3893a45fa68dc2771a3547c62c891ef84ee334a7adc2751eb547b669482771a2d47ae8f58d3f1a1209dc68e51eba3d638f413e8e00a3d709d41418e74a3d3050c0c751e78b0a1f6a8f2cd331c5a09d473351e38996215285ec3eb21794786540851b14f5468e29191a2a3bf29fc25e8a78970b12cc5c251c5a38a2dfa8eeca810a4e25028edc5230a4a25323ebc2550fad476653b84c514fd475e2658a88a39b18dc51251bb8b6216bc5d350c9a19209f41418dfaa193386413a8e589eb7010c5624b419b5a05ac7164ac5804a3d6c12349f393e627f456783f1168127ce4f983f707d62b124f9c9cf07d227ca85ec19b038927be1cb90bc925724ac4f74b6195da149c4ad4ac787d60fdc5634b4387e22d0a207c63f081d27e68e689d907d227e2495c3a912552d6e008801b019d0d8e5ad836316c12d6e26590c89137151c44d4b398d8a104a59bc4bd16ed25ee1c883a912f51ee659c84bd166d0d8e25e8b5a85870d8c8dd82c28bfb1ee42fe51d5893e03f28e9c6c50bf9474631b8672a39f25942928ae288df11bc2544ff18d8a17f43de8ff0a39b0fdc1f58acaa3970a3473f51c9817603047924727855a1c9a8c4c5e523123eea782cf051e05471e0f381f701f925561fb83eb12a94716293898e8a0718fc281492f8a4e24ba7cbc5271f2d27be4f7838f126946be8d78bb0a21707bc0fb80a31e450aa635c86b70b8e0aa488580990401470e47784b911d547060a381d8a37f051c2aa51bd8c660d528ddc7450ea943868709062a33b373c74f831d1c4d24068098bd1120523e617c919d07c122c648088b107520e5c47c4901920222ec1c788faa373343c22a8e40924305a4490492b925a0e444954991899626420dbc1b70dc546ae6fa8e4d063a3af2885c09d23552d9e2a38b66935b442c293851b135946de2ca844ca36b185418351b381be12a28d8c54716e546be26284bd1735103e360840ea35b137c2894d41a35a117c2298d40a35b350c22a8efaa21b443472451ab8b8e0aa28d4cc111325469e2a38bb6944f14645134b5d8a46146c5ae4b6996d212f42628b64a2b7024c048820091a3456c46884b3119d469625c88d080a7014c2244b2985d62ca28d1c51915252ed604e820097172e2c5da85191725) (ReplayFast.packedGroup 6 0x1b447d7424385064502013cca303d607cc1218c1304a2096c01381bd09ea333a12dc4f503a9009e12d8027080a100c4ef89e107d22a9212dc2510486304c1978319186a436c64042519f1230d41218c1319ae0ccc35786a70d2e094412d833e84a31abc35386971f1230d41218c1319ae2fd40dc8251067f13a4662424389ee13ec095c6af0d4e1a5a013c06d03f207f40f581f3061a1e0c64090ab198a328c0138c13067e0cec1a18c350c16335c139927f0b0e1f14396904d0485009e0138783190242ac08f812b186a436c27e412b8f0632048558cc5004e333c65181bd02060c3403681f903fa07ac0f9802b02561c1438387290f8649fc66b90d30c1609cc8269096804f009c651425b8c0a096a013c4f5004e1e0c64090ab198a335c302830d09ee304c7b7825b1869009e4f584f519ae1e0c64090ab198a07e40fe86a703d607cc20386b508062fd427b8c1303a2040c01381b918ca1bfc3828729198230d419c90a10c1619cc0c88c7312560abc045884893d713d40fc81fd0d4e07ac0f984070d6a100c27b8c13183e2fd40e881b913d640c43058673032224aa60fccd70f0632048558cc50d4e13dc6098605061a101435a84030aae096c61a83390ce6307c4fd425b8b0e00ac12d50318f0632048558cc521a60ce419d8cd7186a094460947838f063e2461a4783a062328c826806d080a101c20483cd15361e0c55a504d855640c68508c729ebb049c3084cdd8aba40c2664d02d0615071605781c48a1b14342264cc18b0e43e2655c21903a930f66558c3c997f07ac0fc818e996b07bc1f04ca78c9e0dfc1c082fd07911a6e34d83d486031a1c1804c7785420a8c00c8c76993b09ac13485751939325636892868aa3069c803855103aa075c24b9266976b0a8404c8bb4990b192c33b4c778aea15ec184918a98bf317c38d83ab14a1317e1cf83a315152dde0bc820d209904260848b7698730e9c8784c1793660e945ba4bf98462491a5f0cf191e3d2f6660890d121fd0bee17d8378977740ec0e8403f807e109a599c27718b9212603682270812100c4248a9d04ba1b523c1c25514611bce2c885b28dbf056420386bb201a0e041d783db17751b6e01880fc8c37186c7c48c388c4f089c7ae461b8456161430d86db0c4e329c2af86df089e1bcc24e84c5245d1b7e39c86268db71b6c2fb861b0dbe08ac379c627227632fc65380410b661eb43da86d70e5a091462b800117b2247c65a84a30f051b7e5f086268c37329c115861b050609dc140802b17b2317c5998c948c4f329c5fc80290c361bcc31386db8b0a08aa313cbf9011a1b6c5ec8029194e089412283410dbe33749468ca70052091439487b7066a189a36fc72b123e32d420d8c17190a1b7c02381268db71b6c379d12b197d1b6e36d8cdd0b0e2fe40148ca70c36023420e86f30052329c11282450e461b5464283408db71b6c379c55d0abe010c0228cc08db72fe436d86f3091632fa379c487220d1b6e5fc86f3197e445c63b808b09de332420f86da8de72fe420e808d0db71b6c6428c168db700a465382250db61bcc07780b2982f13ec60b4ca7a5222fe41588ca6a523334427d8039093a07b40fa8ca703aa0aac067809518ed4a3e141822a99a31ab43528696990b040c0808c848c3708ac140828304ee32545ec812705ee33749468b33066a186c32e8cd09667305c1a08b3317f14a363038605190b32144cf8cc8a5171924287462d8c5a16022f8c4090be21aea3cdc2090f3506ae0d781aaa513085c0c75287876a2872821c1b10d160f827d7c3bf1f5d15063248f32835706ac00f447b89b645ac82185110d5219440f78f270b0211ec2a052858a22143c0fb86b10959420e8418580a507170424152818bce1cc293fc5870662300293ec0df095949ee16490d0a4f317042c047858f0a1dd293bc463214d49d62ff86baa4e715342415271865a31b2937c6cf249d49b60278463010549ae0198463247949a621b8c4ea4cf025c01a80caa4cb125c04b80caa4c70ae417152618312020a92fc091012e1cc292ec2810ae1404e24e80cc9ec719247cf4b778c1a0bd2480c06f1f611cd62f38f6320a90a264809013097e2dda05ac255016a0a2439a87d0a4b7101c32586baa1d7028487550e180b243828b0c0110036032a873c0ad22c143862ce84489f8b194428a4af9a05a0c1230dc58715f1185e30d86170d75145e32686bb0c36145a481c98f1206017c53b46118c22183c35d4fad84221b048708412992704dc0a280e49923035c7d6460b9926324410045f98d8e085420987670f9618fc33481511f8a16ac1d4863f0d8e08541fd84bd0bf23dc420987670ec607843c687a7175a4374484860b0a56040c02290e69f8b0ea47e252598c8e19142c052578b862a8a92ac6d107762872315c6cf1fb619143158670a4a718fc2908668a4a30edc806524f8c9219ba8fdc6c90c6a1e5c51286451fb5452e32484371e6607dc2564fc5a0d63f147d250dd82a214848a54f4d8d5204b2298c6bf073a43743ee450b886e4172283c3a91f4913862f084010ece1dac3b1878d11661e9c2988506825f175410c80df23f6313c285804f09c2179c398855f0b9e00c47878cd5005e3d3404186b5080e10140c4812f027a440c18181d70d2a3aac60f871aa107006c2414f4d805e020c7a690830afa)))) (q (q (q (ReplayFast.packedGroup 6 0x209433288030df6216c0e090bd10ba1f941c9870d038607041dd83e510b1070e33288030382005c116801103861c6416e869b0fdd070e33281c1002e08bc11880110472395413a8d25038601f211cc23904761f9485e885d03821bec42d829305221c4413b886705e60bc412c486784663ac2388c6651006070400b822f0022070c3f7807d00be3472386c233045a08bc1188e271d3e39fc3888e5e8df720fc38683ad10b2209411b870d075a21641da81c103861bea386c233045e0dec1bc86a103cf079c20c4665846608bc332911710b519963328c4b10b1199633283bf217a1c3442e46658cca087c412886b03820e5438b88690b5a3b1a38bc6d308311c46149829105e60bc411d823904b119960e090bd10ba08cc11683b910b22094175883f046e38720e0d0bd10ba1c4438b83ad10b60eec4358641104a0ee44018383038242f442e822d045e08c441f886705ba21a435e85ad0cca1f243a88919079a432470c8d2901ee4772433c717075a216c1dc8803029e0eec4358641104a0e0c0e087ef0416017c79e48659a520f346964717846608b438b88590f0718ec1a74717a17a21741f7927f101d1c4638888588383070431090bd10ba08cc116871710b20d5441f83f1028e203a38bc1c1217a2174388c3ed107d1c36175883f104a08cc1168387046e386a1f2c825046e42f442e8233045a0ed438841c187ca21640e0880f217a2174119822d104a1c340e1883f192a08dc388c85b05d63872386c1c1101e49fc1f288590466005c1178011104a1bec18f87831cba09d48918d2a8df720943f790bd10ba08cc00b822d00223874175885b0766200c34dc07d00be34221f2c1c1101e1884119822d06a7051c1aa41c3904a21ac116822f04620b7443486fb0e3107063108233045a08bc11881c310d60d4c40183e510b20d3c1aa8383075a047c412885b029e1a6c0e082dd10d21bee41f85ad23d63a3415680f71b350706412880304061fbc02f81730e1a1c4438b86fb038220fa34dc71905ba1a6c41f4719904a21ac11688690e2b16b471e469b836a08b400d80110fde031c0548d5a87cb0d4c40181b5003a08b4008830d0246052c6d582330f050d4e0e1886b217a2174119822d045e312c42c83531f9a216c41f838b05d6386c11b882486a7312c42c90bd10ba0ecc42d882505d60d4c11b883e86a708cc1168e1c83871884119822d07ca21640e183350642048c1968e1b077e200a0e1c1c30a86151c43386830f29070e104862107ca216485e885d033608cc116822f03861c6438a87530eb60d4c1df851f2112216c3248fe310ca219c594854d06c30cac71043538e2a1d6c38c875310b242f442e819b036a0074008880302960d4c1c183b510b6053c175869b06c10f96119822d07760d3a1a9c233045a08bc949835310b621641c482eb0246371a0d8c1b107c942f611982310bc941e6430880f10ba152c85e45ed8bda0b5275fd2ad0cea192c1e0475f875a28721f0c6a90d423afc1f0473f81ee48ca333c641029e07843a987cb02ee2464333811f20f10ad60cf867d07ae0ad439f875ea5771aa451252b987c20f742e59142a56f09f41418e048b13494c2c490dc975b14745d652b585920b82959c5910b0a09dc2da52b18c8e167a345c03301010f9611982310d160f92957c2dd078d4ab6367866ea5571b44954c22108314a9e3558696a54b1a142a987948a931aa434b41c5833a15241fb81c4a41b083459c4d6b9ad64832951c13f03b14a8635f8b9ca53f0e8c0f087cb02ee0ccc3334bad82a22eb294ec39f07561c6a553c5e1154d4a6e0f78190a533050c1dc834ca52f127c067529583ea1aea949c64b06f54a46198832f1be54a36752831f1db932d617c837b06f21aa465a52878d521a7c33951d18d924742353c7830d4d481e1b6826ea3ff47fc14192069d7f079420c4e4f9c9e0c7475f527f84363ee2674cced19d23392710ce4f1c420c54717526782b61442928c1ef03ce0752923c5e7094d12be07484aea4870cc470f4135834204d40ea4e259c4a0cc43534e259c4a36c418d8da69c4b0c641998e24a36f25442928aa8a35b1a4c34786baa317148c293896ca2bb0be41e451418b3219543e0511787663f323cdc19b0a960fc4057879aa1f3166432487c097cf179c5f345bf87360e2452d45bd8b7a16fc35d50f18a4e053c1cb906aa1cf0e8c52650db9b46415c74e4dcb9be636b418f8dcaa1a70cac1918ef4a18b0d241e450bb8c96422284bcf5912952a962558aa4951b12fc546504d97c2046e08d8f18a06319248d6447981c611e27f9c4c711e93ebe724865f1c953d6654c83a314ad3ace29389629cdb250c2938a8a9b9b192432a83c49b930a941508cd78b960f82379c6d90de5333e24b90ba998b02340594ca38a4e252a640ce670cba39b2639ce310cba38ca23cc4790e61319629081511eb2437261ac5e7236d307e32486769827037c9404bf5872a2c0a032c15921c901865fa8061118e0194456406180c6018449b4bf5946a236c02f895897c319548ae4bc3886e49f2495c04312552a965f08fd693d709dc2c9492b84f22f0a424d0e711b5173605085cd05491f1638380048f070c7c19883351b911a9e353831d065e3aca353cde9062e373228fc64b24a10d0e31f851f24850cfe0a790c51231096e1f58ff284a3) (ReplayFast.packedGroup 6 0xa4440088570d7e149c15e8383075a210c3208667067e0afc3d442bd846608b43c142bb83862034104823304621794422819b003a06c4200822d045e103c7008e1d057a0aec2d388550d860d7442188030fde208c38a88568b4f08cc11885e5108a08b470e83d3036208bc70082bb057a005c00885a710861bec42382dd0fce1fb4411869b10011bee0d88401046608bc363904f0ed61d8c0f1880f0f4d169e3ac81b0881f070c4068209046608c42f28845033600742be822f0df6103c72e83d30ed20b742d392391ce5169e42a8823045e150c2a388530d061e542d388568ed320340d8822f108e413c3b587630ec21d04648884f01be200c60984670a3e214c7a7884d0a961534739451f8a8e3dd2207c1b10fae08cc1178be110a2103c42a86c310061f9c3f788231002215c139827504ee1f62207c2dd108e208c827827304ee1dac28f88570a36103a37dc1c3101a082433286fb03621da43ebc75910851da60d882b905be08cc1178be110a21f9c3f788231002215c139827504ee1afc3ec46fb8022006c06387ed101a08bc6b880ab0df5199693181b08387007411982310bca06c414681c30ed2199411982310bca1f5c11c882a8faf03dc11982310bca08b411791eb10551da60e18233046217940d8828d003600443eb80a5018e1da4827887d05ba1c423ebc233045a08c42f2881503620ae46ad80af110217541708711846608c42f28887045e08b470081b11056095443c87ef0e2a22220e1c233046217940d8828d102a0fdc1af82ab10fa312c148880911121afc29381c30ccb1fd426784c7110e175444041c3846608c42f28291111206c490282dd10560e0c1d688870b5a02d443c401d8386007433282dd0fda131c37dc5d51099199600e88230386007411982310bca06c415c82e310aa08842ee8fb90cca0d7c3fd4665870606c46258291075a200442b88251085070e00e8233046217940d882b9045e211c41182df05c20f9472a904f0e2209543b18d2510861d045f0899d0df6313c427401d846608c42f281c3003a21f41f28231046617943fd882a803b08cc11885e5045a006c1178011003a031c3328d7b1aaa4774415401d846608c42f281b105ba08844438fb90d8620ac00e835f18960a441d68809111221e429387d6803b06c411782311caa095400e41c38fee0fc43f481b1057208c40e182e10ff620b48278fed0ec620dc3a0899d10663f9c5ad8831015e35ea0e1c7f707e21fa416e82211f721ff400ec231045a383c1178e55038608c41168e0f046639f400e801110521f9c1d6882702960c746e047fd84620fc41178e550362095441c84cb098a20bc21088308fef1fa411982310bca06c43fb881f0bba20741f4835f102e312c1489205075a1ff441083831016204c412c255029e1904161481d8ff6202a3fbc23304621794116822f05ba205c1f28e551c1e070c40547e98036004406387f70fd2133c40f84c70baa206a3fbc1b1057208c41f88d7b015202bc3fb85d505c509060128240902306c415c82de8df7005c2bc844b0afe08b42be822f00f61bea407c63d2331147e0d88401046608bc12a82bb10862f8428f88511fd22002401c1b105720b823acc255104513960d8882304aa1774200829109ca215c40086410eb241923f7c233045e1fba3fdc22d045e08c43fcce550386383a3f7c3b525251f9e119822f222d1c66116822f046234041558d168e2308b411782311caa09d4707470d836208b4117886f10f208dc12a8e008dc308b4117823105564322332c81501521fd2304c233046221922d3c5ad1ce9168672291248a9f09e47024539845a08bc8f544e5846608b494c4291846608b41dd829086bf0d7c272884507f22052272c3ed07de20321afc84110de0fc440842238c7249ba0e0c6350ce906c60d8822303820d7c25f87ea8383070416d8833097a20e2234c89108d222321afc1c110650d761e9835d06be3d42111c1b10446139416d81c10ff212cc2ea87f689cb06c40e084c7099a12fc4508421112d0a4631c834e844708ec111829109c914ce10f8fb8852306c40e084cf052113960d8822303821fec25f88a4852312f43fc42238446153c0d880dd17f21aac351849109ca14e2111c1b105ae070438681b101ba2fe435582d70cca0a44061821901fa005c00882230a861084951808287af139c27e42f19cce09dc76d4291846608c46214223836203745fc85d90e220a4436283fb090e07041118215097a413c7f887e71146220c3b587630b42169c0cf867d0ec21d6c3d385331ed20f5c3048fd90b761b82148c1b103820a4425e82f08e2306c40e088028ccb06c40e086650e221c643f78803914a12e4210889c8fdf081c0d880dd17f217647f885ad0362070425e88a70fcb18d48ab47198362070440e84bd103d1c460d881c10e1b223c25e88928df745ec314466585220f94423881707e221f21f2c3e5101a0fac42243e587d20fdc40a42f384222ce2178c84f07d2220a149c85511260fa44434291846608c41ee83df03e21aac5fc4259a3fe4804672423b8afa175a0e0c0e90be62fe20d8c1c105c208ec430883f0382217c2bf857d0af21b1c26384b30fde218c609812f2106203c0d880af20f108ee0e085d505c108e611782391ae209dc6cd4239845e08c41568e55038709dc74641c1907e)) (q (ReplayFast.packedGroup 6 0x9ec61342bf850209cc6bb82ad1cb10af615d82ad1ca609dc74242bb9ade09dc6c842978bfe18040f9c1f325290a560368f5c85271af41a1428997a20a22148c5990a190976341853e84af00a4660423f8b0a497211ec157120108ee0ae82fa84731914847422d8bd611e2072c2b903620392104c38b2169069e227918e82eb0a0c8be4173875243f200ec2832429006e2488c12802306c400d8011034e0a343fd8175041220c425987eb02e6007409788328413131c0ba8830834f05cc00e81a7025e1fb40ba84c71099069e0ba884d0966213a0bac5d502e7200c33280ed0022006c00e81b1046608b42be822f046205cc0ba81a7051a395473e8e0f04aa09741758827052220ec74685850b562b1469280f7237e175a0d3c17502e6004400d81b1046608bc118882304aa395472e83d305d6210414884e50d7a215a0bac173003a49fc1c186cd0022006c0d88233045a08bc0ba8be1192a1f9c3af81a7051a0a5c14a88230fc6214442b880110821af42d68e751c7a3ac42c48257047e08f417782ed0c4d069e0ba87e7046608bc5f0801b04621fec15f87ff106a148474441758022006c0d8822d045e08c44218829051a1fe20b9c011003606c442a8839051a1fea008c01102e61992008c233046217940b9801b002e0044415817500fa14e20bac2330462179400e817510561b2c422801b21c61f9c3864175902205ce0ba85d502e505d600e8173018608cc11885e5003620ac4018711047221120b9c23b046608c42f281a70039006e00e82330462179410481730036030c0ba83e9067e069e097835c82eb05d4104801d0036030c163888d025e12cc44741758412007400d80c30579006e104801d002e004400d81750ab242440ec90030526069c930927e8527007410482330462179443f84cb0972221c0978882834f05d400d8173046608c42f283e911161754265829282eb006c0b98231003a082411985e5047604bc16e84b107d20d7200dc2090afa069c15d817302ea069c00e8209046608c42f2801b0afa08bc401812f0902401c1ae91dd05890d7644184b311010b162be801b090206c41168231051a0fa47098469111d05d60d3822f02e608c41168d6b046617940ba882b07d220b20bac20905ba05d42628830834f082400e85592122400c03d822f02e608c41168d6b03620ae42ea82e1058a09540d3801d02e608cc11885e510f20fb48df886c858b00740b982330462179441583ed237e209a0d3c01d02e608cc117823117c232540d382b1055647748a98d7e834f05cc11982310bca06c411681a7051a0abc40488890a4e358a0d3c22d0462385c2b08e1482eb1b340b9801d046608c42f281b1110e20e41f6825510ea1d7c43d4173841200740d3884d02ea030c0b94175834e21342bf857d0af2212c2ea91e282e7082400e81a7109a1564848900300b6076408f8f13033206c4200857f046615f4117857900f6208c400820f02ea2f8442182550726053c0b9902f0e16035c3a8884f20ca15048bc41759002082400e81a7109a1564848900300b615fc2be857910a245ec0ba41a7803a082426284b310aa04bc427417582a20074107823304621794422820903621004117855921223c4c0ec81a7023e214c0ba867d03c2175442a85dd0d861ea431e864305890d4e06f8730867f221c2628880858f224c262888c858b0e04421420990220d4c33286cb003a06c400b822d045e08c400882090fd61fb414683ed0fe2438c3af807d0fe609546fd86e10e31082600e927f07061994365821b0aa20d4c0d88401045a03541048823106e0a341f6819f104e438c3af82910ffe20a441d820b029e078c3718747058a1a6429386668413007433286cb0436154493f8353036208b4117823104120b1c12a835d03620954119822d045e215c429819f067e438c42082eb1bfa0cbc09f8db2867f06c406a8401002e004403e833f10010b1e0d880d507061004119822f06be215c4298843033e2f843f38851058e20021afc3ed06be438c3f3886c86bf0fb40d8828d002e08b41178231002201f41af875f100e017c68b8d0304ee18221afc1b101aa0e0c2008233045e0f14439871b100a2f840cf820b00be21c42908151161d082600e8353002e00441288291192a01f4104884307da21b2104c1b1046608bc12a820910822004175805f1a3108260d8828d07da08244024353803a08cc11885e50362005c116822f00221fd41a9888910220d7c1488c95108a20ac404807d10de21e411b805f04aa34021a9c233046217941a9880910220d7e3328233046217940d8822d045e1f9c422882b10f209541aecd6b0baa45821a9c6bf06be08cc11885e50fea19941ae835310f10d7e00e8233046217941c183a924fe21f21a9c233046217941178be1110a18fc0a885270d960074116835f10de1d7c43e8fad0c420d4a1afc527041606c406a801d046608c42f28401253e1be43b386e30aae0664209887d0436075c41580a500be03c21aec169046608c42f287f50362005c008882b00fa017c12a871910890cfe105833f079a0822163c52102a2082c02f8b0e857f007441d8c9510510af62be82bb85ba175a104c1b1045e08c412a805f1a2d070e8278f7d058d007600e81c305762034104823304621794422819b03621004116835f07ca0f341e888471896) (ReplayFast.packedGroup 6 0x264c663465b83da07ec02d8017023e063411584d30fb2049c13e865b2256005c08386a50aba1acc210867713261d3232dc01703f607b408f818d0ab62522313c56d000a040c3c1460d98661de45ff46038a02200c3bb8b008b1732cc0b78c0c8a5307fc0fd81ed03ea189a222c02f0295005e00b84450fe113862ea8106888b094c09343fb8e3a1dfc3f340179f1244bc1158805002e116c092c45f08a61ab200bc7f10fda047c4028f89020e150c0f681f50ab6157c00b833d024a0fec58b8123141a074c061890687f705a4277855d07f618d44c941258fe220143f6811f0e1209dc0fd81ed088a049448f818f128111162ad8a7c824b1fc440284ef07f60494658912b0ffd0fee895874c824b14a43f888050e1209dc0928501225632ba092c55d14f5005e277802b023e1c242ae855b0cb6005c5998c8318fe11141fd8c7b17123d7c2a381250ef511160fd81ed0ab6247c222818f18fa14a44ca401789de041c21287090082005c48f84450c06149c0b6858b09c1180e2c2855b0abe1fa45eb874d17de3d6a00bc02b0b0a1c2413b8041044a1adc359859f10121fa46638c830c061e8420f860d002e1c8c3d185b90fed20260208527256613843d6831d0dae31fc4018c7a8c07196c0fd81f5023e0474015858504ee08942ad87e9198e32cc3d08603083e011c391889b0daa022400f46ad8d5a2f5a403cf11172120162108106900714047af480185622e9a3ffc7ff094641a23ffc55b0abe2e0c2b0874c8ff7175448247e78b0e0c7c88c47b38c0a181c3d98c328f6f041c21087388f13047c19a802b048e1ca43db87d9133e2fa43c48bf68fb3150c27e47b3933e30923b7c5ab0b5e2712356d13d1965189e3058bd702d63052297c16d02de2f32147c253051e09f45e044e1805647ba23fc20d0c4d070e06b85e103850fee63f850118f5041e083847f0d5a1dbc2ad83fb0ff61ffc3f387b309c21ff43ec855b020e1ab423f87b30ede0fec3fd87ff0fce13843fe85470a5d138610781510a3a156c363839b226a274450b881b07e612fc62988c523f6286c16d863f09c227723ffc54320a51ff65b389fe8ff725d449847f98d4a1acc84347d9897e0b74488474d997a14a466346ad8a861ab435281ed03ea1a5c27d81d487f71f641fd874d08fe041c3d985e113ba12fc16d88c48fef18c42c043fb8fb20fea3fac0f70fe700b486b80808fb3150c0f681f524811cde009808087f71d3423f81070fb2286c1fd873713fe1fae1d389be8e6f041c2a186ad0ab21fac3f343fb8e9a041c23f89d107f627fc3d981070a5f0b7425f88c487f7150c35686a507f60fcc34b863b0fcd0fee1fd8737020e1f6450d863f0d7e146c2ad8a170abe314c3b187a7220a14bc65e47d98d661fca3a6c47f020e1acc2ad81b50a8e1d343d987d9174a1fce31a92ac8fb3156c28d87d91642050c0fd81ed0ab612e45bd84bf173e24423ecc55b15d20c3412787d9150d1fc62a18cd088ff11fc3f7c11f0fdb150c35686a5180a1a5a3ecc237186d11fe083854303da07d42ad847f03a61f643d947eb874226fa3f4cc83063a30da3f3c1070ab626aa23fc5430d5a1a9423f86968fc72c8c25e8b1c8fb312f450c854717451f5e2bd85d688ff156c2af847f020e150c35b86ad03fe15740f681f50bae07542bd85c321aa0f8c2738573024e094c16a87d7193e31bc0de87d88faf1f5c35681f507c6041c294854718e21f664fa89d1051a27723ebc6ad03ea0f8c083855b142e2ba45aa8aff037a0a3463547b3820e156c2af8b970a8e284a3c1c1bd19411da693f9012820f441c24481068ddb15742ad86ec8ebf119439c46ed8a52303a083c1070e72123c5f841078ed215ec2478bf1020e118c65780f70ebd041e3768bd30456157c2328429020e09f40ee47698bae1bb611580410912157c2ad876908fa17dc2a1848f17e200e439c844f0f0603b407b824d17a630c414180250b0a1bb23c1c55f0ab611f401c846918de1ce4227822b0d66245c3c18c310f662f4c2318caf197a04b4280891d197619742778cc28f6708ac2c28041050616cc3da872d18ae0aac64f46ed8b661ecc37680690f53010c02281068f0707b40fa8c5103aa03323b4c5750af615f47ed475f8aba156c48b90d909ce32ec2808cbc8eb3002c86b47478b06161461f471f86fe0e041d78308858b2f14162471980da32a413b8c2a8c8735ac72a8d71055a38021f0c64322b1079e1d683e111f20df434f81e68e2b180493a45d18ba21602388c5d324b11c361dd92048e070034009809d00fa062c91246fb805a296237cc2dd0f8d1b868688c108d371a6c4d4851b13491a6e28e87028d33154c8584665a0e60c2a207c40f02be1442313c151226d182629091648b4f085c7ff813f25351656791818e8aff015c5ee45598d9a40aa2a0d03b03a50c8671f83211c3914fe073801e8a733d343ca450d8aa61a5a272c21703de0744258c0b9017e3c8a240c4db206a15348c34479a1a212ac8704469812a415c89f90f4881f143c608864d060d001e04b80390926032c61785c1025e175a000c001000e04a21f2c71f08650f4e04991a087a31654925435f974e08dc1aec9710e350d0e24a9104867f0cfc44f851b11310cfe291851911510bee6ec82771b510bbe2a38b1a85db1b1c80c42c780f6429a162c06d1876))) (q (q (ReplayFast.packedGroup 6 0x41c01580f7202633840da8ca518ea3d2c7a187ba81ff005c30d84f70ae613a4663810304560d0466c858317ee03fc61b834b194904a62808ccc820b429465b40ff80620002035c51b162901062ae855f0d35000600b861b09ea00045eb804103a62f7a020c44f000201041c181fb0d4a15740f686b3032a1ab2000c00100d61acc02083830d4a0d0433981fb03da06542ae8421132501ae359804107061a941a0867303f607b40ca8f89002e186c2ae855f000205c408290b101fe13dc03581258966269207fc04101fe42343d4822a80030d0402080ff04fe00941c18107002e186c66c81250b0e091c39584f70e0e10c460a8001211903fe7c4835b1f122f040118c37020a01040b8810708ae30cc12486ff0e021b5c374892b01fd019e107863f19f901067c48107002e186c2ae855f00ce30dc5eb8125008204a407684f519b2161c7ad8c5b1fae1192094c12517ae3e2461b80170c3607d45fb8129223a32f2094c0ef0252041c00b861b0abe126427a890d19b2128c2c38f5b214507d65eb8f89186e005c30d8039093644ec27a89170f6232f427b8cd9198e305430281030b0e10740128225020e07d2094c025044a041c00b861b090e245c27a87b119b2331c2c3841f0c0a04a45fb8039227632f427b8c15020607d66708ca518ea16ec04787bb05561c8c12087a30daa10b48514129802e186c2ad855f09160d0c65e41278e4a1b6486540419f1230dc5eb81250456041c2af80410f520a0c2b28585158a1c9407686d90b6617dc4824125889e0494115406780ce049c310812903a73e245e08587020e005c30d84f709d22ef45ea802b0c0a040c0e984d70a020a6c11580410cba0a3c66941d3820e1e1c3df8c008253005c30d81fb0d4a15740f686b3089e13dc0c7866f1325049e00b861b09ea2f7a033c067002e186c09384f703ea07fc21a855d03a604a44d741d3820a3e24035412982da1382035c107002e186c27484f5199a30fc60e81030a0200940b6806a824f04140e980671f12041c00b861b090a148409384e909ea333461f8c1d02061404012806b82523db438086e900d5138631d8c1c890b07d40ff84350aba157c29389a5084212cc858443583f607b48f441ff820e005c30d81fb0aba07b438d911112e1019e08381f500ce1c6c32e822a80cf019c0938f8903fe10d40fa855d03f607b40c78485251e454a242c10717fe008c0b6860d0e0e1f0c880822a886b18847c480170c3613b44cf835483ff04147c48107002e186c2b387b30c0e18140ff84e102da121427481ff09c205b4012843504560a0c3f044e18aba156c60341ff802e186c276833b18fd07d635286b3068219ba0e9c105020e005c30d81fb0d4a07b435981d30cde13e431c818f12da041c2ae851d1629074e08381fb0aba07b44c9818f02862c540c6c51b0e350416230822a80cf07fc0fd86a50aba07b40fa86b309c2047c0c68067089e074a033c1ed03f613845e68f89185207fc0fa80670a5e182a033c025020e019c375870508ae1de46474067804a005c30d81ff03f607b40fa806b020a011403380ed0c1603bc5f6849b122e13a42808c8e89c3049c6044485804a09d43ea4457802e13a430d443182e214a2083c3410862041c61f8cad065e049c60e44318862115a035c025008609d40354457820e30b419a8127181510c6083845681ff121407f80450c4610c222bc33106660d6e0938bfe8683005c34a861a85ef115c30142f59172146c45d4127802e13dc30d4107861a093a07fcc330a02121200bc7ef01fe05a41158017020e15cc1a0816f024e1f644cf8cd90a5210846418425065a040430392710f7e1d2417a835b1f860bda093c57301fe0d040b780170a521a94359867703f6049c129837f0456041c210891f0b16114c270838907462cea270c4e10c761c6a270c0170d6607ec093825306fe03fc35281ed072e0ea420c8b2e8683041c21080ff02d2005c0ff81fb0d4a15740f681f50d66074e33b834081ff005c08381ff03f61a942ae81ed03ea1acc07f81d3023e108433b81910683264c30541d3980a074a07fc1d3180a074c093822b0cb609dc2c285710652313439580ff0e0e184c31341d3802e041c2a181ed03ea10841a0857309c21edc0e944e1868215cc08384210456196c2c28281065208fc3958707000a06ec27087390f110d0608384210b6e247c35980170d4a19c432d822b0aba326c1a0871b0286264c092899886831acc00b86a50ce213c408f83410456326c35b832b09c11ade00b810703fe07ec0f681f519162fb4647860b09261bb464645b78d66005c35286710cb616dc1158bcd17be0cac32f871b0d6e050c7e446b7802e1a942ae86b30d5b19dc4c98bd68cb73e2432d44e1820e108439c8bfc83a72fb40e981bb0abe1384504465b8456005c614865b187e1edc3d98be3068206ec938832d0f8a1f0a32dc1070842005c0fd86a50aba07b435984fb0cee06444c98c368b6f041c210865b226208ac2b984fb0e8e1ab402d801703fe07ec2ae81ed03ea065464d89930c1630dc66c832b0b6e1592356c0170ff1196e00b86a50d66201433b811f0cb61ab44cf81ed03f6016c00b818d004608ac0ff855d03ea264c641860b02020c4c09487070f8613bc66c860718d91ab60f681fb00b6005c0c681070d4a157435984210cee) (ReplayFast.packedGroup 6 0x173c421845711721602480c4571f8a160247cce851b220ab471848a3a53a228c1cc83a11319228e451871a918700cc93648b98ca2167a2e8cf2722da3f1432685d090b3057c42c48a9a2d61604453c651104522961398e7a91470eac1d3896a85770aec6ac41c384aa070a450c40503d915c678b8570913f015c0ad844c913b47f4957489b8b0a3d6a098d1c7078e0f0c10e818f026203f244cc37f22ba0e02449c585004a224a3bcc27d0ef1225e7018d0c826304c401e908491270a0c7a2489188a633ba447c0bb0182007c82681ff0b2a0f1a446c4212161222e2108a8a9113087479d8846910f0eac1d28a04910b3814720808f1c85220e71b808f1c69220621f801e90ff149c88f44d1a24e128c268477381f21c7400082908b770eac1d28b62811f16ec04784a30ee6449a43ec255166921ee8dc845d08a2342a43cca6b1506318c52348758e36149c4b7484f880a0f6442748738972294a438c2a1101e1382437c9410a3a29ea436c65502ca0dfc19c8be0888f431c223403b8076050c794486b97c243846084869927224fc1ce894c90cf39241428d0e90cb42bc13445718ae21c6c1d38bf490c7107c1a0835490c3173c068883890bf2dec57e8b591fda2d2a339d0250ce625ec4c246738ce6316242ec5231319216e32790148dd71bac4a3485989be1442334c6bd0cd10f4e01a83d2904f0364800411b82361c3a100c40503ea080441348578272007a42ad25f019d214e92c866e90871b2c42181f490a3153479b484f83da213608986de909741542e191670abd211e21880ce908b174c327480f8026203a421c3d1089619347ed484188e61cc241fc001089520ee02a82689073193c0fa48378c960ec48e848358d920d6a419c5e9057206c420486cf24b207d2418c3af202920b6120826e905707d4120864f04dd20a61b681f4881f076c20748278d0e1602412ccdd0ca21602359cdcb0d6645c47254823887a167a410c4bf16c920562ba8814903f363c32e8d908ce719cc1cb8b3088930f44224464f8ca6193c2c042f592420bd2114c0390451205e7bf8816903b17240fa4817898e246a40ac57b0cad204e335866d03e920462e18580901f00640b3480b87a23f6a404ca0307e22d1a3fcc7f910123be43308ef29013197c3318ef48f8701643e148059012201469f4809900a1154774480588a6117c69c48039d8e117c6984671a4b219c23ffc0af015a230a3fccec91d8e197476147f18d2e1aa43f7c59f01a11fb635491d08fd3025495c82a0818f024c06347e78cae14a23f0c59b240d1f7e2458e868fb3094c036834106e614a42c047d5a4be3f5a3e2c09322ed1f0e32a8165086241da003c007199d1efe137903b1e4a07b23ddc1f10f6f07a40ea47b39a360f223d8c4591e891e165af89fc89a31e1426847a982ce07b23d1cec9066a373a112d25904491e26348841e84c300e413047838316060c218477f8316060c0f64779808616448674777865a38fa3a6c431019509c612082708e8f4964881471d81f203cc0f640498092454238acd531aba358c17b8d60823b07c40fb811c834f069c8b44709a3161c6a380c4cb0e011c0e08981668e0312e459f41a7834e12fc56e46fb9e4e1442376c029198901ae035871a8c37190430d46eb8a3214744a046e9866a3bd236fc341060d1a9635284b90d4a132c59346238c46236220ed0c308391b5646684bf14f11aee6798ff91f0901ae291806a8d6f06ac23a80a28d67372c19a831d1d7514ee23a853a8d5b0c741948ea48d4b2c6425e8b128d132bd4571851b15bd06160d681a9003d04ee26691a4819300d40bf8185086204ec06481c7048d19e604f84828ce70e3c1d48b3c8cb70d2c8cd462782ba0472311c4cd1551186e12a83951e71185e84280fc8c27101c0ac81ec8c23087406e81ec86431a9c1908daa8c1b49f491f41e785f2079a09dc011086200d409d80c88c17039416a405580aa01440f645eb83e23e0478785eb0959181e27784f11a69180e1ec81ec8bf300bc29745f18d0a1a5a2dec0e91e9116de04e81ec8b17086c7ef458783da40ec297457f8caa0594622904d003e42140d681ec8ae71ac42cc8353089105c62b9816f82de05c40b68da882df341c0b78cf68ae72d0468745719e2e292438d839114990006000857e8ad3000452c456780021bea1e8c00107a1157e00087028abb000438a455b80022be2297c0011f1514a600085bc8a2f00048d644e180022ed226bc0011991126e00085f0890b000436f44578002145a21ac001177110c6000915a885b000430b441f8002184220ec0011f6d0d6e000925a869700045e34343800219e21a0c00120590456000811485370004559428f80022c2a123c0011ec109060008fbe845700043ef422580023e3a100c0010d11061e000818683ff000479741fb80022b320fac0010d7507b6000820083a7085c5f98190836b000430b8f20820f00bc89140ff800208bc34686910ba63efc2c040418ad211b200bc3a90bf1000635283410d66005c30d80010cde126401984270aba03fc083807b216212cc020410781fe1a941a086b3002e186c337822b0932157c48b81070cba04a648e8b9b097e2452083c0170c360004274891f068204a465c40ff81fe041c7b78c36820f03fc00b861b000200cc2748cc70682336424c84f70ae6)) (q (ReplayFast.packedGroup 6 0xef479882db20f601ec09282dd0e3218a45998c4f0386116c2288ee8966701ec3678be721f227f64fe81f4966306a484041c3959e2a7c55c81c315b92cbe4ac851d15bd2ca67be8c90963711947c490d123d526be4d784070c961b3c30c866e935f0b7400889af07812c563408688961f175451b4b0b843a049428d8523147628d403d868095eb049416d8af514552c2609291030c9202da562c06d158a09e41398bbe95ff0b143384af98a3628ea57ac25321a232446278a3895d3184c04f9080959b47e456c838d15812b160368bcb04ea309a559ce2d1db60a0c699410580520412543c64f0b3d29965328ad9074a2592532c3a70756255a523caa119222bca521cedb1c5a363c7338585196e164413b90b293eb3e5c8e749f184fe09cc68f462b8c56191c8e849df8caa0d0a4bdc12522c625ec609424180da09020c6c18d155d270606c80db209125ee10e8f7309063e1c04f8183175d202e365880b189d1b765f090d10db912c679d84b1238d20fe1e8883e8dc31b845f0489f88ca227c0c74979824a2e9a48ec95b0a3a2b9a033cba715aa2b640338956824b3e2409245bb8b76260c1d389989233160c3bc49118d962184135489b8c9e4532448d0611a6904962ea812488ab0ac44488d9f08aa33d2448c2831121219672f82771d8d00be00881d703b200bc81d485f855a3492411cd65055e385a3fec2b1055636023efcec31c5a0ac46c741b383de028c79241258c0217fc16d82dd002204940d984070fbe415c39c85cf10c247ec32788270686157428b868d0d06247c667844f01e603e4203801101da167c4118441036a13f443c89070c2607ec186886513f61ff4916915310be3c144bd485f8a8a152c4e047fd9a22217c3fe4865a3d6454c7798e711a76226c71c485f9a22122444b82ab2192349a3efc1b3080e04942ff82db05ba004480191c712223d942138cd5001a41542e78fa90c9e157428b868d0d064a0c60987df13e6246469a84c110c91f7e3ef885f10ca43444024911824a471c0d984070c0217fc16d80110b9e218432783430aba145c810868d0d06247c488491992320fcc1f683f913e124664ef891d07e22782488c5770826208c1bf83811f0a4ab452c9153075e336c27e486588260dfc1c188648ffb1ff4454c3e907ee27d243cc0b9017e0af2432ca4714ca0a3443c4413a3d608968f690c9055e47fa0d9c1250366104c10e82248df33ea426b83548827173c0d9812505b60b7400888a90e7221942138f7b1a26003433891db20aa1be48e9897914ba29a452289411502083436084130ece1d4c48c82e923122acc53142258e723d944b841b3824a06cc0fc82251f6206cc85082dd024a089448886b50c0219dc3e34911991231a41558c26844b318465f84fb028642e20d9c12505b60044112821d03663ec40f791c7096220ec82b8c2f1a263ea4609819309f641640a189108367089409286010bfe0b7400891fb03661a34341868f01a23f441e1821d026203cc0da814309f906ce0088125044a47ec16e83c30c0211941e881430365089609288a9044a11924efcb0709662c2248ec3e907ee277a486cd891c4e0ab473f46718b9e180492c86710c331a342ae42258c020b6c16e80110bee03b48688a871a261be4112843d07a2454c346890c844b173c30085ff002208940688fdb03ea186420f8cdd23123aac48e8a4b149a290c559c3e923952a1e2e786010c5619c434683d0941b0f8c0d486df07bd245e7458d99055a38ea454c2dd002247ec1e34125858e04920d9c6010bfe00440688fdb03ea18648de4125a14e28340d9840701ee18042ff82db05ba004442785cf10c2193c413855d0a2e0d0c34190210249213e00891fa857b101c792801f03da045c1c041b3a14e06cc07a80fb0c0217fc16d82bd20aa408404e884f1f750af607d8077036603d407b8a87158a1be403882db20f60b741e085ff002229642e788c3189e22a455990b122a60aec15e8916950f0b740d983c10e8f00442c6c5cf0e8d06ce50680f501f617fc00885cf0b1a101c32783430aba1a343418a8720e248c40d981ed05360d5c1b38354950f163420385cf0022193c2ae86830bfe145c16d8343204218044308837141a03dc16e8827024b441454390d11822049452ccd4714b235fc1558d6294b30abc1588e14824b42c43ef89fb0a4e146c09247df94b21f7c6ca84891b311f7e15687de950f118c2cf458d8b9e03dc30080110b1a2a1c562d0a105ba1be41e38beb19120abc634458da14e0b7411285cf0c0217fc16d801100e209a454383c70b192ace8778a49101e07b22c6c8c30b3e18ec354858d06ad2a1e31b8852844b173c30085ff002208940688fdb078e07d430c860f069d29ae13b921e94b3356c2478e3a949306ac33c4a0d81ee00442ab8b2b214d0d361e3830b0699280e0a38bba93fb1a3433749af8b9e49648e648278872313a1a5c0c304323dec8e3900301fa0d2c41349ab8886313a4d2c14f05d91ea612387a8933f0954648483185f220c24cac15b1eca063a4c2c21d12e125ee7b88a6b096629b24bac73912e3471c0c7492b88ca46a2490d1c9238d247e8688464923b1cd482a891b8026113248bc48b1c55244652884b314a5243622784651a663b7476d8e2d1e3e160c01287791ccd241e1e9900290fb29dc43e8afc88af) (ReplayFast.packedGroup 6 0x215443283f5037a2eb4557486593b627544e481510c7e4a7a42ac4070d96006c0928011213617544308653233e209c2a58ac6904f274c25989d08e9304943a447198a86085422381bd0a96151c38c8abf02ed1c664aa895b164a2582223c9d5138e46444e5434d806e213c08c86cb024a0b745328f710a86004416d8c4f087243444618fdb1a2603448ca824e826b049416e8a65006e00447b88543165603dc22380bf018602e407b8219006e004416e82db213604d47b7801f20ae0b14689805520722444483857704ce0d3233dc95b09662572223cf951565046609282dd14ca0b6c5d38bd924d23e943b1874102ba149c08c894e82bb2a845608255148d00de16e8125006e057456784118baa1304568415d824a0b7401b8957109e2b641e383c9082227342238ad5213617545e1815c888f083c35f82db024a0b7454e8401080e00440a8863f0d96426c4308653104e0d0c0fa8ad3158619ec0cd8aa688230b74092803706731754097815d95a212cc5694037909e057416e83c7006e101c1e4812500221b2c84d85d510c226ac8b14173824a1754097916282bb213c01b82dd078e059420383c900221b2c84d8fbd10c100de42789790706006c09281731f4a3dc40ae87670a86078401b8c4f1a82458c19c8adf08222eb40de89ce806f213c4bc82dd078e004416d90d10446092c22385e70e32471c4909251006e21520aec383109e05cc2328383109e25e40b982db21a2057411148038d962182111d211256e39dc13a8e4882e725e400d81250022016c07b88c3189e3dc41118543165605cc3a4c95d096617544ad41739f4a1d9c0f08f710d8e2ddc0b9906a8e8f013495846098d1a07d2303c219018603f2208d0910186400a19cc33912b1102e24884270d060034941433989722572111cfa50ece078411184b912ba419c577422392b2419c56f41df965e1464292895e82e705440de89d4823325744cf895280370464092801b03be046409283391482102c49b8b0b05ba28cc0b980ed209e1d8c3a08af5089e088a205c12505ba0464519833914821b040ef817301da08341d484111a623b1c40187630e822bd472f80431f1205d471343398e8e077e08c812503be0ce451a8173024a046425c84c1147228dc60984931f0d0ce608c8383024a0b74519884f148210343b1874115ea077c0b9801105b603b4227833904473e2411143399482087428d84651476424c21f84230286181a0efc173024a046449b81df1482149c19c82ed14690ce62278119024a24dc1c181df1482149c16e8a33041a102c3b1874115ea05cc076846502ba088a0efc1250232077c00dca35024a046425c84c11472006c51b42ed9a76117c77941df8232049416e8a33070624dc106840b0ec61d0457a817301da113c7c481df044734ec7798e7123ce38e20efc125023202dc324926f18c218620b9c1250232077c0b980f505ba28cc008822314822c2c3608ec3073a0e445168a2f0e7e101c0ac89b51446081c51e84110ed61e7c950422382e61d1a0efc125023224dc11181df1481088e0b9805b024a0b7408c8a330752149c360840d0c1226943b18a3b145e1d0457a90fe83bf049416e8119146624dc0b986cf1612077c1cd838f145a20dc51741df80b626946428a2e82e703dc07d812505ba0464519801102e6062403d806f00ea2eec51a89b52302413c3b5879f03be2904291923b1bc606ec6cb41df824a046403d8a3503be313c25c8a3883bf43e409641738706016c09282dd023228cc49b8173044628d4461852505da26940a88a2f182228ea0b9c119024a0b745198383126e083420587630e822bd43ad8a41078e149c3608173080e18240a681df147619545f0889905d228c41ea867b0ab9088e08c812505ba28cc1c18937041a102c3b1874115ea1d9c0f080fb00b6004416d807100ee0ce411183b10afd0ce649b8a3b016e419a111c937070628cc1e08a2f134a088c05b41198e92046403a807b0baa109a08cc119024a0b7419c8a6505b63e2446181c320f630444bc8ec28e9304643a4433982320ce43a4cf890cef19dc3a48e3d04fe34fa3a4c281050a342233bcec71c4e0a0c69843b79f12344a19cc1190d9e0b6c01881c32016191c33b41c38386389c700827b1c79070e432828104e639d208cc3390232070c1c182dd05b604943a4825321a2313c40283b68e9304643a4480b824a27d23a4cf8923d51036360840c8673046416d8b1a82bb057419c8f6f238d0ce616e83c906720b6c86883c710da41fc863844c82bb0b741e382db21a200442f3901d0e32471c0ae803724be007a38cc2dd078e101c1e48011113a329c354880a8c0f0f0c2bfc4070afd0ede5718acf153e2b743608c911efa103208cc119189e04941db84518baa458a1dbc11901ee070c09282dd00f60f1c1e48f8906b2304418689791de618a46cb8e39196e0d943918eaf0e9204243038eee8233013c16d90d101f6070c092801105ba04641e483c31e6201ec03a84070c5215fc34441198062118c16d90d101ea03ec0e1812500221c6431489f50d120ebc0c487af0232332c2bb85991f3e0454277908106aa06b418541199826110c04f9081022e04641aa8f9f0c1e49e20e1c9af076e0ef42288b3305ba0b6c0928b1b23d64344627880503852cce10e8f95049625c2228c9af076e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192c337438592760e1449f4953949e0e8c4a045bf946a2b8c2d68ae0873f0e7c2df494f870206b488a45c58b8a11f2450c11702262284182491d8e36247452785ad163124762d892488e331c648dd8a890b562a2a489c5c5090524461c3897c87134a741c48a5e87330e7c1cc838712ed24065208fcf126d22be38d8901075622bc2678972920f261c25e898a903b17d420f45c58b8a2072480c8c9099e295a47ed1d723b123764cb89910972269a46acf7f122612fc5cc48b3898e131446a48a3a4522cda44ed109099e12f4477420582f2083c1024899a5661614811489394a612f452b488f89662c9a3e0d0750f8217bc1a94869914621a444783a92319223e8738a74911320d41e0435b86b620b23b7c76f03bd08e611c8fa3024922162558736855312a4253905d03d207dc154486da0a20f02432cb23099e23b2326c66d0c99217636486810cdd21567fa89009017202c2e6484d8d921a5a41cc4071071209e6d081b91bdd209684d85169043101c3f086811a691b86410894b0dc229ca410cc39182d202e82e8f348edf108448e474988422d82001c58500051d1e2b08e2e8e83004403e87470b01049636481248d3712f434d473f8ede28a42d889c28e6f43dc54684cf21ed1cbe5c684ac8e3f2a2426788ce8e3329dc5bf85ad16f91be650c84bd14251b861d48a988b7716ec90c46db8922429a357ca190b5a286a340c6910cff14a42eb467b9d662bda338caeb146e16b4576464d8cd614a4316462b80222eea308c5991e59182622c8892825f1a84097453b83f221320d7c1af0a7515fe36685f082bf057c818429180ae0a422afc5cf00221602120c253048102d61ca80b48a974a747ac40178a42005a298c6551889085610a853089cb09f439744dd80222caa258d18320ed1216008903e88a3208447e444791ba12fc572443f9b1e122c7694411865e0cc46ed43e7801a3cfa1e7ca6524250e464428e14869b02642af4339801a1cda16ec57500263de216dc3a7074a26a214cc11703d90a5e5e48de31c720c7475742019de638e469d801d1dcd05ee793851282ef451442e898282e71b2c7ed80d119b9057641281f4827b4964096405580ca087402a86111ef104be11786a90c9e08aa092d2590c12214a08cc0551ef102de05c80bf003d00de08c85270cf5006e05b812505ba00dc519801b05b604bc4da83eb07ea28c451685cf02e504be01b8125025e28e42598b0e816f00dc092801b05ba28cc05b8a2f002204f44da83eb07ea28c451684050d0a426c1a1815d14820e44365863b0d2e173c2a1882515f23dc20aec3bd0ce104f601b812500360b7451980b7025e28e409e8a2d07ce28c47d584b3146d02de01b8125145e24dc0a782dd14660e3c106801b00223e943b587630e821b2c0ae89b507d628c4202868507ea28b484d863b06861a5c2e78543104a02dc7b8415d824a0b6c01b8a2b003604bc51c899d11660a2c1e7919280cf071c8014037824a019c16e803702ba2b3c16e8125082100de16e812500ce00dc10e801105b6213c56c85230a362b3c56a807b0d02056c8498143026605041e19085080e1b8460880fd053210fc447888882e70be48c440cf835a1eba033c84f006e0874092801105b61b2c067817702f608040b984511f4a3dc406f8c4f0bce1d9c86885cf0ea6019c309864f0909019e12782db189e434400d82dd024a0f0c689806701ee111c0df82ba82e705dc0b9417b8c7600dc0a1821d02f60ebc795803106ad05ee36585cf0baa049416e884f019e05dc31d80370286087456684511ee2037c60985430d2e1abc3418be512f61b6c1ab4177819e057601b82db00f611947c490d10445033e4278037043a049400882dd05b6033c344815b09ba0ce40ae8b1521260f0c0998141080e1b8432a8bdb0e3e42143d78685052d057601b80cf109e04943448339043a004416d806f00ea057460890d10afd05764278037019e04943448339040205dc7d287630e820b7416d83c300ce05ec291815c867308740a190930263175485340cf909e05dc01b821d05ba0b6c03d84651f12434468980cf078615840ac91111a21033e7c486cb00220b7416d909b0baa0ebc09890570072435406781430c76024c65f86f882ef00dc09281770d12056c09f85571e7603dc0ec420187320e9c38d413d802204f20bbc177006d04f610e873f027a13940c7417b953e2ae456e8fa504aa2ca20bbc07b026b0044258411995e612cc57640678d96006c00882dd0bce26ac7ed867f0c9a080466e89f313f616c464b403780ce049401b8c4f08a100de01b812505ba0464532806710163b6c16d90d111863d5a08cc037002218ac1278afe80cf00dc16e82db024a213c08c8ad912ae2a74293820f02ee27340bd923b00ce1e6493481350e823244569417b8a9605ea033c2dd024a2b544ab820f15b2149c16d8a9d2476019c3ce8ad30f1a313c21490dc82f717545684177824a0b7408c833880cf255c56a8151041e2b642938a652476019c3ce879903c21d040bd827d192104d6129825521fe2ada08cc12505ba213c53280370036046410a8fa51ee204d43b381e1069a49a43a485d5104e05dc1fa854b10aa2aaa0bbc827037a152c0bb814f15750d3601b884f023204d409282dd14ca3e943b3875303c23dc410a86c700360b6c1a687190e92) (ReplayFast.packedGroup 6 0xe244a6838b12750e261d1838888af1c6c2938938873f328c54c4385873e0e121ccc31106563aea1c9c5c102f90e361cc839312d60e344b44393874a0e4c581438785563b0a104c9f10a9d05f65c68352823713cc78c4063a08a344a030c06300c2046c27a867480c705f40318a4f041221b4527434ba04e37c2031cf89069607040be91db00c6262a1a5c1c102fa476c031824f11fd05f603181c102fa1c244a8871b08ae16c43848d4304fe093c7d7417d80c607040be88bb12a105f60e0811b132605f42f1929d07420e1c4be84e91e3105f60e0823700c605f44cc8457049e31ca0bec1c1023608dc4c9824f02de344c276899680c7070403191db02fa293c8e9854b0413006c480417d8382018c8ed811b02fa253c8e9417da3b6150c22b8a8112821afc107834b247629ec3ce82090d59018e12781c1023613ac031870910cd018e94e8457049e0e841c3823712fa05f444180631a1d05f60be899289d7093c0e0811b12a2264c27589971a251ab60be8a5c8d37006c475411b92f2046c030c9f5115e34cc4a88060823725e434d824f02361ab4410882f0a96006c480869b12f21ab4127811b104220bc4a7c54b129e006c4b6c4cd1155253e00d83a310ef133446b486d8996295a2a5c54b0996252a2a5c4cb0a9520be1278866904321a44c991db0e122084689929d074208dc33b82d9132e26cc19284f30b5e36ba356c11b12f2474c2f1d1db0e1208dc4a7411b92f2046c22bc86d253a26641d0896c82371a6c1278979134a009c3108ed912a238b4540882f149e250435f820f02360d2c53d86ad0c2a178c22b899703b6277c67944578d9620bc87f855b0dbe14ec342801508ad1ab638786ad13de29721a5c941041e2a0435f8a4f0c42085463c8a6924fe2db208dca4f150218844d38a7b149e2a04310834b14ba43fc608887702361c3c93d8a7d222a151c81c89bc869729fc4a0820f0d7e20bc1a589ee934f29fc4a0820f0d7e20bc63c834ba3b2133c5b6834b119926964c991db0e1208dc689899709e605c44cc83a10e8d265e78c8f1f0a1e14442cd90e485c3100c170486790ce09fc1408d4292f318d434d495397b209a4868826b02c63f124a8c24f1565253e4a784611f1238c24a7cf891a0d01860308a41146a006c8b78eda917722bc44188ba9203133446448bba53a0e84480899900c7018c45d49019a8a0cac1968d0f204e33ea457c901253a25941d0895091074a7400d8237074226644d985af049e3922436c9531501153e2a78d0e8f8303748b3469b9f12220c4bc87c110da220c34d89791d5623fc4a791db046e38cc713833307f20fb46d4810f115e244401e814a915f341c1718e311a2631cc23082c916a240e4508488392f221b47c488af13ea262c44148af90d2265c384871b115e0b643fc8faf05620aac86d82810cbe293c22f8d44932f262c8ed929d046e0e8445d899900c634541938d089123045c1f1486d9f12006c4bc8891113623fc4fa920510d9262e8698e39064e392a3d1c7a31c4d25e6943884c929f23fc8ed8177046e0fcc71349118da6287247fce2d1d860cc476e489b8e12247476d486d90da476a448d20510d1220e4a8929d14590c26089830890db19dc1f981769043264c8ed870917b24a741d089108f831c248e98ab3149d1e5e6838d31056233aa34dc0611a0e34c46998d37066246da325cb8d094d18e626788d68b9700c40d8431da56a4532080c10102063ad20d8c1b105c3102416fc99705bd08ae75b8def063a391a0d8c22b078e06c44618c10836308ac1e483c70362021400d82e101ea41c491383830c76426c2e5889105aa417402d912105f245341aa88450d3518667a384aa845708ac325812c845706c483883c10c72021484d923101ea03ec00d82e104560d5483082d522424a9485345cba13645043e09005229a4912115c6c91faa135c11581f505aa19241ec87a8824723740918a08854f3f5434b41b1854e230c0d8801b05be172c1e38c19002218641b6864f0b8617b401980e4836306c41e382a707921e5c00885c3213625ea3cbc2a7036243141e483c705ce01c407a82e121360b544bc8820836306c41704741929e0af2317ce0f110638020d8c2a70cd619b415c81b10a52262a2e5c66b006601f42e5862f0c2a21b22e5c07d009a306407280111f46204c16a85cb0e810a9e15383c91d7e2692367c4c7096623fa1ebc4c705e90a9e1eb86cf134a0b7c2ff83c718320f9c008803300fa039402682d50b86226c15346cf87620f5c60c8011134a1b3c3cb92ad1f8200cc92c82df0b8603942f649a587ae0b9a4cec64921361b244fe43d780360f5c4c8c42121e90f5e461899d078e30441eb49839a9a122c6ef43d781ea230c4ce83c9213612b403b8071002203ec4c8801f078e016c4d2835513060d9c1b487d30a2e0f5a4d2c42100360e0c34dc11f0d362da435f86c51761267e71d8d7504ee3bda4cec01b01ea01c48ab842105c2006c16a87e110b9265e00d82e0932307fc0898354931708e4170494f8032253c0f643219c4a0c824c1c2fd23791a6e34d8b6916ee30f24bdc6910d1a20e24bcc3651a6a46f407f4977a1d612aa4afc43908e216024aec4b915e1256e55290d08d371a6c4d6429989662bc2089c113053120264fc880915ad256645380d092af08bc1b5858692ab)) (q (ReplayFast.packedGroup 6 0x5c10482dd050a29621afc86715650c06008847e850b1ce4104801b00220a1416f85e90c02098421e83d6850b0b6448f42098bee046c00b820906be0a1416f82b90602474c3e390ff0bd235042a282d507121a841bf837b18060be430c43898bd2151416a90ff0022170c41c864f08160dfc2558c02860316ec1804285861a1b4c50e8223050a0b6400d8a590e6a04ea142c223003617dc46689bd0152368c6b18d73050a33c21afc2090e710cde07482d4860334cc7168e6723a63b6c2c284e48413005c186811b06be0c043e382df0bd20824232854505aa0b7c3e3801b196a3d1c25583368603005c1c4811b08ca17fc16c86d30022296420c90210b86079418085810b320d0a1c4c11b002e0c341af801b00720e2416f87c70bd208ec07282d5012a09821c4c01b0da628741c44545a1fe07dc7c1865306fd141e2a18db887131084066435f889e17dc6998e2d1cce479476d82858b0a15942c890b282373e2408d427986be339c14282791aed046e030811b00220b841c491531326344c2ff860108ff11942ce88611e3d0b7616484db05be079c15182dd05410f5e0098465186a1f521c4c3d7132e13c41c4443d88ca10f478f87d90e1d0f5e689806123b60b8408d80110bfe229c0b94389802e13bc1ab437387ae42c2188c86f0a4a1baa08dc0170c76005c08d838884ff13145b5411b82360edc7c48675023619dc23f8017069e0be4188827f0a0e0dcc00882e1240a1b34171826505a203440fa4507828e27ea13fc6610cc609fa23fc01708fe0e22275cfb903ca3ea223fd10f0622005c1a786750f8e043c27b847e89b70b2464e447f9faa156222bc1f507a2195a206c64f06f50cd616f82e701ba0b52188c311066a005c1c4cf8906ad0cd6887833486bf3644675827d1add0cd608d8d1300c2005c1c4835f028e0cd21cfc21b05cd0e2695a82c9240a0b8a1afc67711f21e5c1418d59055e38321a5c11306150cd62788c2f132e256c232899284ff394413f8d48862318ec00b4149a1ca145208dc061073e13ac8ed40619266005a01bc14910ad005e0e0811b115e00dc4a881c1023622bc01b83111a66005c00d85f700c2113c4638edb18ae161439286d9219616cc76585911cce43440fdcd3301de12fc2638d8f147228dc24984aa82df238c29388ac806f070408d8ba7002e01840fd8421006d046e00b81c100c205bc08d895110d211947c483350445046e08d80170036018445584c708fd0cd616c90d082e3207c6c9416f8236005c0e0806108ca05bc25f84c7111a10dc210899a82df108400d82f5116a07ec25988b68237070408d929d002e006c0308171074605bc464417180c2070408d929d002e006c46b816f8842131c62f411b80c2070400b811b062205bc6998edb05061614012801b089e119419a8171086e0cde21088d0866b0c4476d828301de131c6c7801b0bfe1274130925f184505c6214801b0bee234c3bc90dd1cce1e44868876d05b2141c465416f9a663b6c141801b11ae131c445411b802e070419a852703821c6c0b782371f12005c00d81c10236344c0b884f1132d05be0e08017003605bc030433590d24a748a9845707120b645ec41fb802240742f38437095a21640718423003d05be46b84c7084239b208dd15305ea0d7c7f040179f12070400b88af023624dc4b289630b5a3b6c00b811b12c624dc0e089650b5a22bc0308ba71a26265c26d896108422d842a284e91dbd046e0e08017115e046c33d8ab3147d046e0e08017115e018408d8ab30842131451b411b8382005c03085270842131457640178236005c4b98061084213144b740178382046c38d8017253a149c4a8411b802e070408d816f253a0e844d9416f849e046c0e08017046e0c444d6816f1366344c63984ef132d05be08d81c1002e08dc18889ad02e205bc6898c7309e6265a0b7c017046e341c02f8171158a046c0e08311135a248c19a89a102de155c7f78e2f0a8a2eda0b7c16f145202bc6ac411b8382005c08d83a1253a018426284211345046e7c48017046e07ec00b82370622046c0e084c513460cd62a987468623093c71641fb8b5a38c20b7c0f303f5046e00b82370236005c11b902709ee1d1a08dcf8902dd005e0e08017212e046c43486cd212e106411084cf1191046e0e0801710d2152c030833524fe24941fc811b049e0c441948e38862313ec6f1411b90d249fc4a6811b065a3bd208dc311023637cc8138e4a8237197c1a5811a86230c441958ebb0a9e37ca19ac01703820e8c43486cd255218e218ac547152d046e18a832b1b5a153c70f4017838201842f182df02361c6c49c8a57149a005c449850b14a9046e2a585e3049e38b40e0811b1532252c53986bf07e61034356876711fe1d3c3e5862110420cd419b8a9105d21c3a08dc0610236131423fc4211285046e0e0854b0bc60b9c16f847f0d86093c03086ad11fe18844108dd5023620ba410c24f104238b2417c20f0d8631e4262842115091ab61078e2d11fe188441089ef14b60fcc761447f8d86037453a8fa5098a12f43b58a8b151e1e7c3038ffb138a2e7454b433588fe0cd483145e38a9601842f18a570842131452845e3849e38b42f186ad10430cbc76146ad89f637522f1d27f1c5a3b7494683351baa153e21191288a970704030839f09d710842628e6c8713) (ReplayFast.packedGroup 6 0x135e08b835706a2093400782e721ea45fc860801108061b342758fb909ae07a43bb82e2822f004486081170f470b9c36684f70d9d1aee4db8a2d07e2292a08bc4e50fae093c19083270c72175c8bf90f50b82045c20383692446145c35d47778fb203e2339c5c32042459c0139188822f0c1c18281171f5116de0548aaa882302b445f42d385a6459a14fc5b7053e4a0a19bc7fd122d0cae88292830be60caa199c673098e22c2195c337002609ba193c33306560c9c3bb8daa864f0c9c1928db086671e8c2088e33066636a2445c073003d16ee35085ba86570ca4191832b1bd104ce0998ed2910b3b8476c865d1dbd220e6f6848b1aa121be4f083a9125121b608983028dd31ba494891731b5917f62d685fc86370c6c8f5486790ce0bb217bcee51dda3bac75682f71cdd07f60fe86b90e610e360f4838c90cf116c22e8d3e90cb10e42f784a68dd3378c3748e388d771aec27e48318a362c7a225c731095217bc225470390621c0c58c48619c9e37da42dc8490c71215e026868a8cf712ac868867a9093038c5c687308f872f3c3e142e5880e0b92420c0e3095920c626584cd11e920be20283028a4b148c29289a29043007c0718840903f166481e47b781de1c9a000c1cb00011876181861d07c517ae25685eb0f6d1f0e3e184c51e11205e356815c8fff271405588d68fab25ec1e347cb904a1a4c2dd471f914613145c2467b8952129c07391f68c73205c46a460383e207a40e843db86ce0da41ed81f303d90c6e31c867b0636180c6fe827d1c4514fe459871e81c7038c29f47c3979e1e5e7858b7c8f2312b407192828ed3471c10e80fd1382063a3a7c6a3254d161e4c9822284cf00440ec8f131e1a051483f82670b0d167e351859e8a931a842a44747a216063a39bcd2122091c5e22188b88c7347ac33d86388a2716ec2894703899e23aa2fec6bd0bfa19a2375c0a31e4d1b5632e91f084db3c7c13688388d9f034434b43db83da0f6c18446ad8d56256233dc317066234bc1418ec08cf33d8c78c83c28cef1a8435486b102b9197e78d830702aa063a29dcf8d0a76063a31ccd151ca209f470546039a2a0c6c68243bd8cba359a0d8c3bb077a06c22f1c5e30c060c6c92146039d760c5c72545e39dea3abc18f8e388b771aa435886b502b916de2e086788acb22841834559a0ba3c7c1eb454f875e0eb42e544af87ae3c7c257454b87a21602272c4e510c9151671d8dab0376356a272c4c51fe50b6e17c88310d520f7a0fdc2db16de0eac0fd445183961d321dbc5750aee336c42d40e581ca0b7a1c6c1f103fa20fa1c2c8a9168627fa1bdc4cd119d026604c85b686f3043c21a435f86be3e8215ac28d056908b6116891a86bf1ffc42442fd85fa103209dc13b0da906ce1bd83790c9e07dc2e081b2860307dc0d9429f813607b214ec7890d1a0f442af42798e06180a000c137038e000400f423d9c5238346ff808f1c5508261fa87f883f70b6c4c341f98d9e11420a4cc11029107ae1c68385189104ce76a865d1dad01562d78af6804f044c18340178382009c80f8016804f01540138a4103d628cc00b8193136a050c51683f509f61fe202ac0170326050c813813f03d6009c7cc8011026608f47d8904902b201540fd905905be0a747d44055802e064c0a181eb02663ec40ac857102b604fc02a80271f321a4478a81f91f76468c8e989f31d8504ce00880170326050c8138133027e07ac02a8027041207ec75582e705be17fc2e786cb0dbe218432782652019082600b84fb032507ee38d89b7149a0fdc3fc41f9803610843eb85d70aea1f9a0f5c533002d079e10f8716832b2a1428d8a8a82df056c6088fc504dd01560f581f90329009e02a82df076e0b240088027002e064c01e87391eca12448858fb12081015601382e1002e3e6410f8f6b0e2e0edc78f883b05ae41744824027876e0b8400b8f99004e01542ce8464804f009c16f83b705a20b841738601060100ee01d8cea80c70a7c16a40618842430201dcd9105063562013c017032600ec00b8f6b00c5005e00b89331f12005c013806102de079c1e78209148234cc51f84cf1db616948b7830d1c5a07ec90784c50956124451b41e783ce48140138061147e133c46341fb9eb6090c73390d11d95079e104816f802e24cc030802713ea19ec21084c516c1018600b893300c20824013801b00c205bc1e782df03f6231a0b7c0610036009c0b781e704133e241af41e7946a1334463416f9f12113c3698017143a0b64030801b0bee009c186835f126e231c1078a41145626d420080d508ca10a4868901314863e6c0f38bd9146228ec0cd815122364372030c01712660b8401389f52436018416f85e90c020c041db4061804e27d42108b61003605bc90d8ba70da60b6450e8953019a09e405589db0a4e249a013c061004d046e82e8736804f046c00b80271f12082416e8a588413046c7c4835f004e08240088a590fbe170c87a849109ca48148e387c706ff193c1bf44e5910a0b8a23fd05514b103e687a917f05a9009e104811b004e005c7b7847f045e00e439c849d000e1f5c272854501f248140be84650f8e1f0c7eb45458ed20b9a272c2dd1c5a0e1e1c38e8288ff082401c849d22fe11a419a927f240a033221ec42103b90f5e2f98336871329dc142c4c7119908260308f890236))) (q (q (ReplayFast.packedGroup 6 0x1961b0807b214e0d840328075049901962a9836100f601940bf84f100de3e7c3508011020501be1b08065028602ec080801b00f619d403780f50922112c0848233067e04d2084c36100de01ec07a844b0176040400d867502fe087417081ed028611c451181091f8e336c1db857b06fe402c16b83630d4a2824104905e821319d409a91a30d1201ac11b81091c4104d6352867520be465c1cc8fae80cb006c1b0807b00ea02ec080821d032213f41ab81ef00223c8c032847504b901960ac81db02b6055433a816909ce15dc032813500d608aa09ac6750d66042409a44858a3248d21b0c0bb002d04d64308361090902ee09a80f7026a01d403780bb027e0874315453d85c207b209ac1350175148e3f184c5111d02ee05d81890022050429184210ed2060410e82e1108d148e05d818900221ce43b445138982476214cd0c10d9d055e07e80dd05bd033e4398a4e81770a6410e8011019e00e42ca80bb185e063c0ab81552126006c39c87d72182204226fc61d0cbd0fee3f080f885cb29048b78a348533033c4c24215a45e131414c40cf80f6033c0d7c499214d033e03a81830202087427e81af075e004410a84df210a420416390ab019e42a210ac10109fa0854163cf8906a9085685582c6835f040427e807b00ea01bc10e81690036093c10a8011035e0ecc0ed8321045601ac26f874f1146208435241af8022085408084fd03060f0c1728359035e01ec03a821d09be421484087af111a06b46798531095621aa115c6b3123a3c1c6f88e491fba3ae20d7c24f020213f403d806f00360b1c11581af123a01ac7838df11c920fec75c41af858e01ec359833f035e0422115c24f003608ac03591a32356218432e8b8b0b5e12f48538b87092203d422542c7846606bc7c242158202074e95d8794835f087427187d32101040627d84f50202064c16381af0186074a0d7c4fb0202064c16384f509de18d431d819300ea08740c880111e4606bc0ac815b02aa01ec00d8f31236a14cc2b88513042a22c228cce4d04e639e2289c91d00d63b6a242ce2f1d4e3b7c6eb923518b911c60d68b3082073e7c93384710a25040627a84fb020232ac0d18f9d01ee1212080c103020108ae115891d1e0511c63288ccb009e11c42b9410389ea13bc27d853d1e6e07bc0f88f9d0022288a080c21d0c6218ec31a861309ea13bc27d801b0cae109408083b3049e14640818523045646ac2b68f9f24ce424c02786788adb2e2c8d186890b5a16bc11b88e31421148e1d9821d0b56197a081c21d02d2006c48e871b1bea3c047268f03020615b4035851b0dfe424c3c385ab16023af228cc613003613ec27784f50c6a18ec3188657084a04041d98519123a1c6c3908523162e151c4f14721849e05a46f88eff1c92040c2b686ff0f0e1c842d58eb9190e124477e4721843a25d228cc63b09f613bc27a86130c6a18c432b84250202093c1d9851900de16ac14b81091f3e499c33cc4910ae516ae201821d01ea009a28cc3b3043a424c32f8215852e042639085188203195c10e81690036239c0c18f3100de0f0c33c83590b56085448e806b1be23bfc7248eb9020215b47c88108842b0f0c2038215045646ac8d18b8b0b5a16bc5b18a1107ea1ce407f899e8b570f0c119836506d203d42038740842b188439f88070e4244343c282151fa616ac53d47218a46146c39048078996201a39fca0f11de148c8868fd30e7e151c54a48efa34e28a228cc5191e22151c5134519972214645d948eba3622812390c72114151e165ae910d0b561e1232bc21d1e82429c4b846138c6a13ec03d8f9d0c6208748078613212632fc210865691cf403c10e8f9d0c260f0a32bc01b0cad238e1fc8e3a902b068c7878815122523567b38369208520c6418871a919723ec473825511ad05ee00c84df02f5103e608840e839b03340e6874c918f173c5438802905f178c78d86e88caf430432b8680877b0ef46b446df905e1b7a228c0cd006a11422a5c5290a950576170815c9177045c32148b993ce12fc45f47e788060eb43f340eb812203aa2a2c3f90a89126e329849a916f0fe41f689b88ffb002c00a87fc915f22bc38d48b58a36243a459c6eb249922c67628e2f062e3a9a2cfc6a10b3d22be28d88f090df21bc38d48ad896623ba455ccf91bce0a0c6d54823897e146c5ca411d85aa0474305471f8e3e208c7558405068122a621c872e8137026c39747b79bce36ac6e08cf91a9a16143db48a78dd61442424c7a10b0a42ca408c46510921132401c4071005196e32d87588e3f41641934717a4521c7a2e3c0bd20b503862f7871680c7038403142d38b8e0b4a3dfc2311021199e11787be872f0e5c3334879843221e21f2c41b07c9223610e8ae8909742844254773911a264a35ac6b50ee5228e8538994912322446ce48a1884203a22bfc57f2041224e2f987fd1041224674782ad1c7d208e1938f8d1d551ff621d8840856b0fc415a47d98d9a1fc219bc3371046245a375c1ef03ee1baa3d1d2031a110fbe1f78a308eef40ec0eb4665801a44b20a2c145026e007a182c30711220c1226bc5c3059503a686080110f4603a21c2c385245512be180837c8657170c8c49020822f477453540e99f1243d408b835509ae0b9c1d68639080643043eb82e3082a12bc07481130cca0caa275c97707ad) (ReplayFast.packedGroup 6 0x7474c40059d323a040b58dc3065200ac0118e5700ca1614140823f0e561c9438386d90492349c00281bd1d350926026803311860204748844f0b1e433474a41bd89de3a541248e92800b08fc002872882d705ac74a40238046349c74c8275004a010c03280ed0b22161422f8f5b00d20c3437386ef0e961ed413185b506b219641c583c51d01008e1298023037a3a6a011c4f500463a520dece571d323a1c19881bd08b63a520dec0f71afa00a474c91f10cba3a520b5c4f70047158474b40059d2a1c140b58023065a09240028e931d0e06f42748e968a63153c7e0452f85c6170c8b380fd04420b7a03fc04f08c601fa22cc4910bad049e2c2828318ae1164093408181020194041452b893a44ca270c031002d12e63c183e6821f01942e5830d021e0c82249c4931e81121610c807700e218aa237c5eb1eed10f61e4914f078d05160eb81a302890fd635886b90d021d3a1eec41503d90f6e52c815e86c348d47038484868b0ab4742433b98e6198c3308e5085cb47ac12c84131a2206fc060428d8ce60406080832a807b100c032803d0a5d091e03283c912aa0f0210ec3f507e603020d2c3db0ac9057e0ec81bb0181052e03282e6821b213c17340c18182249c032814a82170ecc20c40c1821603040af89db021a27540a5801b1786482a086c9b507561afc060814b003627642d684bd0219057e31a833f109e274426289d8821b16244e9842924f9030606089d90bce057c4e940c18996273c06084cf11790306358880d003627640d284bd13a610dc08689d1184203047938f32834b48244ea85d90bce17cc4ec89c708021b0c08684cf13a222f403280df124e1f944ed89b50c7e16b41d5925310fe16243e787c908521e3c3d3846f121214ac4eb415f803612fc45e40c18036276406084cb139d030606080df00ee03f411091e08217273c17284cd0215052e45e84cf13b204342ea89d0826f13843cc411180b6005a086c4c5098e2764085c01b1179019e0338421007a088420180650096052c29786652252043406e824b1b92042c19b856108fd042e032803d0096052c0888403044214bc06e91290216092c0ef84e709f6178a087c04b0a5d019e008801b082e13ec14c404b807a0044110804b0026155c3bb404b8496105c16b8067009611fc09b840309ee13ec81484350bc61374273404b809613dc27d81d300ca13744c9406789ee13ec3a7404b828e019c07b822100960f74017404b80ce0b5c1108403048e012c02781a5249a043a033c03d002204dc11080670172185a033c03d002204dc842822108063c9c03381ec821f019429883c48217057c36e83c4806f00dc085810f149e006c53f84f7007a08842018065043a0b5c1258a35148a12f453c80df0a5e40a41b08a63066e0fb414685611d110876085810f006e03cc00d8221080607fc25c91d8821f004401b84f7007a08842018065021e037c09cc01b0879043e29784dd0172000407b8464806f00f41d683bb027200dc27b810f082e00448428349043a01948ed82d7044203f483d80110d5a1a5a087c03d027213dc1a282d706920cec20b810f0ae6169c10ec0f70439169e1958a58821f00dc01e813909ee0d1416b83490216169c03280f70b5610dc2789284806f00f40088139210a0eec27b834505ae0d241d6810b0442100c0329153021e169c07b87a90b5601c401b809f21360d4a2d5ca3520e211fa2d3c4170439043e1d683bb068a13dc2b9806522a600f40088139210a0b5c1a482210806105c10e80f70f52043c04e8a58843b004400d821d093a0a622b9c01b241d13e6361915489db154c54543dd80ca13b478c83c50da2192427c866e821f006c125847f241d042e22780650036092c27d810f021641c407b82d708fe132c51f410b889e00f408581370e72087611080110c2d043e03291db06221b44927410b889e00f4110810b00221ce430b410b8442100c0ff810b021a043c09c82d70442100c10e83dd02d2219a2b6c065174d14de82a841289cf006c2734519876a172a289c01b0429101e20184070f8d139e55484cb156113863c9904a871f019400d88dd06c60e3c38087b8897300d403280c302950d560428016853f129c25681f7053d09160148244854f2b8426788da82e70a9c1aa40e181c205ca23ac4e9114d11c61b6826a889733a43d182b110bd0fbe4978a10876f224432e922087332fec5c04145802205121c9c1f506da09c21b0cf131f4e13820ddc1bb1a9e209a0ddcde31b2e06ec778433f80221c4451242e585ca273a18ac3930bad0c262658a188247019400d812285cb132c4ec419190da15940d2868703220f8a0e8c2192006074212ec4b9175508ae01c87c50e39059e032801b042a10dc5d3405780ae059a080c367020207b2084c109045627dc1f48a0084570fc41fb8b44843b459c66b84e084130c544e241f38a2623f209ac09f026a07ca0c9c6190ab106468a187e90af615920bfc68d0d22115a0b4c6bb116e0fbc4da415b96de12f45ba415585ae15fa09ac5370905042656989d307d62b22081c2d11051040604e83d921f60c2205dcaad097a2ac2013c113004d01ee8d7851b1079009e01385f50dbd015617285bf22de015203acaab14a22bec58282550c850196032813f017601d407b819280eb02ec03285570b4d01be79190490321)) (q (ReplayFast.packedGroup 6 0x56e0178031091e066c030819904ee056a0cdc19f1c59066673484f51901056e017848f02b600c422781990ef61cb40cd819f0b0a09120cfce2f09ea0cea0cdc02f033616941228e2c8337006c51f419980362de425a8a3e82b73b3427a8ed10cba3b2a0a6c69f0d56106419a4061a13203ec038801b00c24ad416482dd21da026426d841920160dc41bb869f0aea326463b406180c2070484c822f005e019407b80fb01ea01c403b801b00620da416b88c320ba304421085d7029a170418081ed2076056c21f8ba7135a243425a810882b71dcc1c28ec2829b06147d4413780ca006c8608499090e1dcc1ed406180e209bc00d806081af09bc2bb834a805f00bc031c383240900be0f5802f00c605341d580d70036056a031c02f029a0eac06b806500ee01c407a80fb01ee07ac03181a923ea004400d86e1080e12b45e1867b24f616745b881372076199c7fe827e826f01941e784670756006c370888704061b0c28e879b16d63c744758b73026e158a0a6c0d7005e019403b807101ea03ec0f581a900361b844c685ad029a24b416f83cf07e2066428589890a363bca0ccc0d708a1053603280fb03d621a4031801100e201dc81d87c701ea101c0f682dd1e4a006c370814d00ca07ac00d86e1033600ba06bc02f00ca01dc03880f501f603dc0f58063002221a43e38407074e0e9406b8935207607b479282dd014601940f587c7002201dc07d80f5080e01c401783a7074a035c49a903b03da3c9400d86e1014206640cdc4bd03f5066603281eb0f8e004403b80fb01ea101c038802f074e0e9406b8935207607b4792801b0dc205362e3827e81af00bc1d3806503d60e9403b807101ea03ec1c184070f8e006c37088690022018c0d486c507fa096c3b587630ec2035c00f8f250962287c31e86531362402c33e87a70bb626a40cf84aa81af006c03281eb0dc201dc03880f501f603dc03181a904b61dac3b0876307d6081c0cd802f074e0e9420380110d8a0f2c1fe819913621f4c0a681e303560b2493d80a10552259c06b81fa835706ac1d386b7014611dc1ac41998eb60ff43e3867d1ed24044174828b03320c040cfc4670a3d06663e38407070607b41be809f0c7a19ec3d385db03f500be032807700e203d407d81eb03520044434801b0dc21f1c2038383005e24fc0cf89470caa1c3c0b284b105d207b43e9819920762524492867d07d6096c3ae83d4833f006c03281eb0dc200bc4a6893f00ee01c407a80fb01ee018c0d480110f8e101c27f863f05be0b2413283cf033e007c7928667143e24944a4825b0ed61e7c8a992a0833f24fc1f4819f124a454c2838776833f00644a686bd127e096c3b1819f128a12ac23b8893129207145b5419f929a1af41fe85db096a1e9c5b5867d0d6e2522017c06503d60f3c0f5802f00ca01dc03880f501f603dc0d4801110d2067c1f88a031375067e107806300ca006c95a81eb0dc200bc53a86bd00ee01c407a80fb01ee06a41fe80110f8e06b40a68f2502ca0c04537863f04122dac35b847314e229b40cf867d0bb63d443d5878f094a4372104c1eb00ca006c26286e0835b01940f5802f14ea01dc03880f501f6004420381ed035640ec53889bb035a2dac057856e835b01940f5802f002221a43e3838322ea0b7c00d86e1097a29b482e895f095500be032807700e203d407d81eb00c606a41fe801100361b843e3838307521b14017819903de06ac81d8a97138a19f41f5825b0ece1d8c3c6875b07aa0ba4387837d152618f432981510f4e402c2ed8a8f20ba10a48a98508805f01940f5807700e2018c1e780650f8e03ec07a840703da05941b8837700223c9400d83a901ee06a41c183e9256a12bc017806522a636e2017c01b00ca1b8407b80fb0a8600bc10484bd08ee2a3a0d4c065035206b45338a61075224f20d6c065002221a43e38185229d06a6032801110d21f1c203823b05f206b400f81ff022a06a431341ad80ca21a43e381ad229d08ee11d83a507562d2211dc981074e25fa031c06503d621a400d909b00c608c419a406380ca07ac43487c70706018c2bd82fc80c701940f588692136006c19a82df00ca07ac434909b00ee0e0c3e3823b00e2007c031840d00ca07ac03b83830f8e21a411d8071003e426c07d840701320dd41a8869f00ca07ac434863b21361a3c46187f086a3101c0fa88c30b3e1efa0f5c38300ca03ec07a80710036004417086c92176307c0f591d1213619141c58351066a044c13c830a88a3019400d890687170e0c36490bb06b61fb40f5435180ca0b8407d80f500e201dc00d909b0c6e267419a8275003e07fc1a843699f720b7a1acc06500362dac37084b503f62a3a196ca5100ca130c4644275901e0262131c6a90d42090423842498d420da436f423f83ce0b8a0dec6c1074e42fa0b5c1f708a21d34016900e82733d9427e411b8f224412034c5c109223d94213800d24e613f2015c6770a1d008e09481f9074e234200ec11b05c500160028f891c2500160028d27003a3a642308e94800b00140118e5700ca01342e58e9511860b5c26c8e8704d235f428c8c111001007600e80231cae19ec0158138803b008c72b801d08f23a4200ec01d00570a0c74c401d803a0c340228025000a019407680690dde1ed474c858520da19641e480371d0e0cbc6e1401d81da) (ReplayFast.packedGroup 6 0xc089842301fa05f42a587c50d6900261de8d62800b154c3eb400380ca230c0028003090e03dc7c480f5003645fc87a8a59001100be03285cb01ee03ec07a804b0079002600d84ad0429000e03280030b960b5c03880090a9e09a403280030b9600241dd8005090e230c008841701ee01dc00d802f0226426c2eb90c10fae1f9c31d84750fb100be0028487003643d2004c005090e019400185cb01ee3e244618417080603ec07a8077003600241da8c110ada0d748a98237005e043c27d84f5090a151400d8113236601ea017d17f01750026002848700ca000c2e580f71f12230c20b840301f603d403b801b078a00248ab84ad0176043c291400980ca000c2e58403000a121c1e2801b0cd62172002c0650006172c461841700e201dc2278009000a00bc02383c50112192426a928a8113019400185cb05ae01c4461844f00ee0024002802f008e09a407b8f89082e100c07d80f5003602c408991b3004e022424c84f5021e01d2044c0650006172c461844f00ee01c40048005005e011c29c83c4808f0ed46088772805f019407b85cb1f12230c20b82d7080603ec07a802f23ea1f8483d89570176145c19583da805f006c08991b307220cac0808026800b002403280030b963e2446182d7080603ec07a807100ee113c2a783bb04d2011c0028749005d001603280030b96230c02382d700e2153c13480091f12100c07d80f500ee113c002802f872200bc058400580ca000c2e583bb1186011c16b80710a9e09a40048f89089e1dcc0448005005e18ba044c0650006172c461804705ae01c42a78269001203dc7c4844f1aa635746af808f005e3552002c0650006172c1dd87731186011c16b80710a9e09a400480f71f12105c2018077089e0abc002802f80ca000c2e582d700e2153c1348011082e100c017400589fe00447088643000a1bac7af84a3011a21543ba85b90f0211b2017c5c32136205a004c0650006172c46180f705ae100c07d80f500e201dc227802f0112153c1dd8269013e1d247798efb1cee368c059825700123c1a059c06501da1c8c39586d70dea3d7c04584ff01623a7204fc06501ea000c2e580890a9e004416b840301f601c403b8009013e02c42bf85c30f95022604480650006172c20b82d7080603ec07a8009017602cc195809e8167019407b80030b963e24201841701ea03ec0048077011202ec08780b281770d040d240b388422aaa044c02f00ca000c2e588c3002203dc07d80f500e201dc076844f0d6247d405d83b518220af43b980891de63bec73b8da300520ac405986f10dae2de425084210a2502ee84d806500060f140049156805f01840cd802e816300444388275030a09e46e4406180ca230c02391b2805f011c004809f0162019400185cb01ee3e24461801100ee006c030802f03620ed441780ba805f002404f801b005d027e03280030b9603dc7c488c3082e0b5c20180fb01ea01c403b8a59013e1f84805907b0cde153c6088957026d02c600480650006172c07b8f891186004420b82d7080601c403b801b0af6214c02391b30bea10b4015877301620a8c52c80650006172c2bd8417003600240088853005d02c60088185051d00be21086708013019407b80030b963e24461841705ae100c07d80f50036044c27a91b3103a0024017809f07b60d24033409f8036019407b81131f12230c008807700c2190c08b80b080c31dbc4598748805f0cac19e828c8013402c3468240800700bc03280f7089e027c01880030012230c7678ea11b1638a4765802900c23b4427a85611d99022e01482ad216d018618f86d48013000c0328061005e230c730400380c200bc018800301ee027c03b80110336396c6ff8e6b1ade10a400d80ed1ca6022c1568113036646cc731848b0946041455e82eb0e75000e2148031013e018401780f701f603d40388077089e000c5f582bb001204546c691270ef61b942c982b90655002607b802f013e00c400180610576356407d801b001102c6210819e801335e46c28d89079a0aac0a640038062027c017805b089e000c7548e1b0012011e00d8112801309dc0148047044e106c214806501da3a8c8d9848b011a134489384a30bf61dec3ba86d7128a1bdc39680090f021eb405887a1024211ac95985270a8e0812001c01b1322000a08ac5c3046202842e68f471016007c82e8495022a422a001c429006200bc07d80f500e201dc076844f002206a47068c691d0a39fc1588199062e09dc0ad8105000602240dc801f03fe36fa0d4c4290062018401780f701da113c0d4890d1d8e389c0e185850332056c39341a9855e0f340d482af013e018407d801b029b05341ef8a30835301dc07b809f00c200440d980fb003605341ef8acb156a095425e8a9b07ae2b2204fc0651186027c0cdc01b1321027e030802f01ee01c403b844f0062066c0d4809f057506a62108233033d027e01880fb01ea006c162809f047a044e2e08458813f08cc089801f011201940768029035239ac7308e531cce163c15680b3020a1bc418686d7081e06ac7328501085e128c731809f0f5242ec3b941ab80ca13bc33a8772835300a403280ed04ee3a147678edb055a023c0598ed50de2170424886d71ebe04f466f419f81ea006c3eb872f03b9066e243806101f603d400d80f906d1066601482771131)))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c0f08126805f04dc1cc402781ee00c4017811f0036000c01386a505ae41d403288dd00b603d41dd907120be264c23f81790d3a015438981371df61f3c215829315e103d600d8003004e1a9416b907500ca03d2017c01b0006009c35282d720ea0194017803101eb41c407a8933132503d676d8d8f1c5a3b2c229869d055a4154741402f8036000c01386a505ae019446e83bb20e2264c017803108fd00be82f869d00aa057c09b85430c7e21fa013c01b00061c5c01380c3005e047c2aa402f80ca000c0139071061a3cc400d871705ae030c83a802f01ea162c6ec8da91ba2352c15084531b7e0ab434e40f580ca000c95584fb132623fa017c30d005e009c00d8003230a1c5a013c30d0442100c00180650036282409182d701ee03d479890710bf20534013831103be08dc1fc8daa804f0c3479880f505ae1b4418682210806019400d92ab0a32009c14b414d932637c423f8054826f132c12e41278a3a402204fc2e105960b2487984db05be02741b583dc8117022c2f781fd0af215d4092408d8d7e1b1c5b1408b811617bc39881e903ee063c25384430b3a21942c3808d011617bc39881e903ee063c253844306a6219425582e3070610a404f8941119a29ec5408127098e1754481409f813e21dc4b6812708be1afc2c44127841e319204fc4cd11a5023600b808b8bde129c1a9926a80b300b407b926480873f643be808a803b007404f8cfe803b37e422f801d0086044c6f640439bf23e246d8808d18ae1cac37a804300b23544233814c811b37e47c48db1008601646a8805b003a0ab46e282c90a5d0106046802101de010485640598072007439c849d026d007604f8cff003a37e41418126803b37e404f8cff08be01646a885f71ede36c42c2801d0b661eb436b81671bd61824874849d094212dc61141679bf2027c67f8f6f1b62010c2ff80110b3a200c78f401d9bf2027c67f8f6f1b62010c2c78deb21a2127400e405980b2049e7c48db080b337e404f8cff0bee010c077860900b237aa00ec01b0bee007467f82c91b8a08d46f482ab1bf20a0c0938deb1e3e34d4516832106ca0c9a00ec01d0fe501662ce8df900b2059c227845f19fe00cc040416782ea01640b38281050609bc6ed8cff0a620d9400e86a7155105d6156927b1b89059e2c282450e561bd40b3814d814a37b4441814d0dda03bc67f4167845e03442e081130c0209b20a6cded003a00c46d8804d0cf6020423c800d005a37ac8798d51094637141568adc813f027c24c8df70ac237ca04fd0a7003b37cc00180311b6237e400e8ddb0cea0a0433188d71be6158426384ed1bed00762318033000600c46d88df91836027c00e82e704ee10546de814d1f95027e0198003013e0b646f481671b7a01340cc807c82cf059c3da872d0f5a1b5c2318deb089e37e40188db10b0a09dc8938b791bda12842e68ccf1b8a35441558244813f059c3d6874b08c637ac0188db11bf20b7c15c809f13d636f204fc5cb0306062c039846305be41740198003002200c46d88c1b059e0b240f68dc52076031c6a882ad013e066a0b3cdf908c600cc0018011006236c460d8167050209dc6ed8dbd009a01f40c58183029a066416f82cf03da40ec063817b1aa1053617182e7029a41740ba419b8066000c026807d08c6066416f842120ba111a0bdc0311b6237e40b382811bb600cc00182771b7a013403e818b08c6306c0bd819905be41746f482b1084202c20ccc2d9076641ea0bdc11305ce053433d8175877222720b3cdf908c637ac0188db1089e000c2c2815ba19617dc00e414d861a0b8c17382cf05a2105c05d86a6808736f40a6848702ce00e402185f70e7204de00387d70bae01ec2be90d910b5010e6de814d0086059c01c8487004a117c2c2877901da33840ad8dc48087117c2c2802504fa010c0ba81370f49059e22f8585004a354444180ef0ef217dc089414d88be36f4021814d1aa203bc0ba82b11bd105366de8039093a001c2348ded1b8a05340adc2ab1bd1053624e845f004a09f402181750f4a03b439187711fb2128405841378e4a1324379412b8b222122070c01101c104860778918822f13348e140418ee21b5c02284a3008210ca08ac9f309962022087c105143a2444351860b05c5041617382df0bd20b52059c217002207540ec8f9d01260684016888a8163111c04fc4c70966237a047c32d149d022625382d3095101b6001807b2006011e04480050842006c00882990d9a1f5c03690f50e9e011c7eb8334811300143a78549002201ec00d8bc30902108488290f508461bac0bd90850a2a028c440407b807a01de002812b03a61d3c2a4806500363dbc03b86cd078e0f2421090c100f63ecc3d983d30e3901ee19a914d24ad01de00284210022006c14c40718c0a0f92036c01b0629001601e80050d1e154c001806d22ae20d4822406d84a601b4349801b0cfe012e032836d04c60b5c1e34005800a011e0018464800b001401ec003002d001601e909b0aa6011c002909b003643d419a40058846209484d85530006006c11082d7075a0eec1268005022618441a9822b01fa03640ee80030a6e059c11140478036100c8508334807b1a4c01e8221048d00f6347869300ca437c1e88553003600f406d80df089a45fc6e681f4807b019486f85530d1e1a4c00d80050022) (ReplayFast.packedGroup 6 0x3ee24780fa81970b8434680cb0d220f443df419b86460c3c1928da6830f16c40de417d86763ebc716417ba0de0fba023c63b008d05e617d8db4824701348308003020d048648284210c71046607184a881fb172c20a856881e73d4c07b84b880fb000c03e40db88be048206cc7c50e3a073205ac7e10a2d02866a68de7024236da03bc415032e00da029d0eb20863d1a027c04f08c60202022c36b107500de7c4809d00ee014c01390031f5201142aa80a101b2006c01b8169016a112c910845f23bd02d605080d90036018c51a40a1804e036c02980a1016a2014022807703a2036401b88ab024603d206dc053014201dc801801105ae0884201824f0ad60eb484d883b0aa61f62050c07701b2027416b90d11f12028205ac0b500a6174c110807701fa036c801804501b2027400882d708063e2401b80a110f620ec8fa836508aa25ec19084e6816b036400d869d013a01dc8018fa9008a074406c801b14120fc405a8b4e80a7006c06c8716808b036403b8045004e006c860822101fa014c62a4045849601dc20b803709ee011206ccf89000601dc1109003013a0b5c00d8403084243040ee816d0232104a01bc077013a08841dd83ad006e126406c81d90ae60cdc01380fd01a61084013844b003613e403291db1412237482f91df04061c0422f83ff029e0e5c0db9220806f00dc27b80d9875a01dc04e82d70442100c06c8027200620ec050c01b0142104c03140d980061374801883b05c901de24e801b01b218ec03b40d9813a006c110841701e6100c16b917f017617946678f6f01ee05e429181dd02da1a54340823704c6225c8f58d1107da122406c4179803601de03b871682eb45243a1404580ce4aa2020c045008105b610a801b0161059e04e884a800b1a5400240c985c203220b1c6b1049101fe019807e813b006c04e415fa382099a0aac4090471000601a8000829b08bc1364149880a283209ac0110ba10406365829c81f71a546f240f596261a9425f869a8137120c04d847c81c313142598a2081b32d4c25e8b56816b12f45a640a19a2647ac20a8225032e1a7204ec0b5013a038433a8003214243d4032920520e248c401880fb22423eac05080d910d20c9c44d40e1813a019407040a18006428403285cb20e248c407d835701b2448204ec1010b861f0487a80b500ca08c484d8017067e02743478693107203d41e3409da1ea02d42a4815f013a424487a84210b86019405a90f5067e005c2a4815f02aa027421e82a3078e040484d80a106a63e2409a91db132605348f5826521c205220afc0b521ea0cfc00b810100ca057a09ac0b50a92005c87a833f0202019409a814d02bf415489082d7063a0f1a0a6c0b521ea0cfc00b8065013a055421e8114826b02d400b8101061a03b42e18ef31dea34ec2c1809f1ce20bb47ad8f891c71040609a82d70202005c09bc065078104d62e187c121ea02d416f822123aa15fa080d0a10b860b2c09a920504420b5c0804135a1ea08c4422892105be428403285c304620b34164837f07020f2436488350d0a448400c843481eb0b5c110905701f903862e585c30006019416b909e81b308c4222834f07b20a6a05ac0b50b8608c416590a10d1a1a4406587bf07a21cbc01340cba1421e2430a82cd065502d603285c3046218d400b80b5059a0b5c3ea40b58b860b2c00b86350d221a3434a90f521420194118905706560a9481085cd0c2a0f6419e800d00323eac3fb8187060e0f44325892b08ca06ec5044085810a02d43e14085816a0a242f386d315b6100c44a85cf01960364503835f010a3ee416c873501c20a7c256868320e6039c1c98839169621f41f88d7081c30b6457e8735016a225406580d906be281c2f386d315b6100c07a90d1250203840f8838d1f521a0c5a582b516f5021656d80b503ca087c042890319da0fc416c87351f522d2a07ac4030da6179c14e85cf15b60b6439a90d115fa038407a86830d0a1a3c5bd8b4b0a8e23da07ac6970a6a20fa06cc5cf0bce1b4c201821b0aa20b6414f90d101c203642ae8839107e0e3492c88150e610366354868f1e1a075c09a87308197179c20180cd0eb2497c065821b0aa200d45f2829f2502210c34787ba816b088400d840315b61f5c860920505ae02d409b8b1101ea415406c828c81eb03d41fc83ed140e40e45a5413780362df416b8afd0bba48141c18065131e1c341d68b7f0e322cd443e826b0c82053c7048e7505560b0a05ac01b05ae2bf453b8403240a1b348608065131e2df444a8235049e00c4126910f01a21c341d6800b04e22dfc38c8b3510fa1af405a8d2302da36ea07ac0f51ede100c36685d70a5204dc018824f1896240c69f8ced0e3249541af4137a40a0b5c127826307760eb438c887d1ce903d620190c101ea1e5c110920505ae03dc53b91eb023211c413583d30d020eb41b28321162103d607a92210e3209440428903089503d6860920505ae488438c80f5076a09ac3214127822605f207ac87d076a1c62041cd671c320abc910406389962572017c3451c61009e0018027006601940318027005e01944618514805f009c001801b0e2e0194913802e80c7058c041402f8ba616ea013c027000600bc1c7801b00ca23741b183a920be0e6c41b86a4805f018c013c00300ca006c46e802706c60834017805b1f4a)) (q (ReplayFast.packedGroup 6 0x26fc35786690fa21db408f89ff0f9e1e3c032822112624374214814d000603840a591b2829b286407580a501be285431f8659137e1abc33487cf0f1e019449890dd0852281c25d8a1324fa17642fe411f81d60bcc906811f118903ae0a680eb13d905360528395137d03ae0a689ff014a053c49889bf074227940a180ea829f090c052414d8fd6029206fc0df140e0534462801b0611053611c80df832e037c46280a5137e0534498805f033a10dc2858f4913ba07dc0a789ed0caa3cca0a7c3ab0c8243c40a782552225065e50c821b01bf26fc00d80e11786176405280651262083c50c86590d5e0eac06f87bd13fd037e06f8ff7000608840a5cc2f032d029650d80a5029624c428e824b1429029610688c5014a047e0328930814b26fc10688c50492091c50c84cb140e000c0708a1b103602943368465087610e42b582231ef23c7c33d862d0b92040a052c247049202940708a190996281c10688c51436047c50a92232296426c09b411f841a23141238249070602944ff80e101be286490687670f1a07847b885431436206c0a88bad023e13f42698f890a0a0f8421489ed0e5e0ec430f86b313c9029610688c50492091c50c8a1b10360eec1da822113ca27b44df84cb140e000c07082d7032e27740528f9504aa030411b8e04849719240964249848e286426788c5048e2864265803d140d0836123820c82970924123814a8493094450d4247909e286a121c3ab137d08e62668a06829b08e40a6846484730194462801100f212fc50989e9086e1ac442c88408437133c462420d899e28620a6c065118a10dc0a64159a46e3b8a08ec27b1c1503ae10f81590c49014602880ea822f0044410410f8aa60a2207ac11701e9038607086f881fb24d4496839d125103161208f7880cf03f434686910186068434a80c5002242540ec82190342426c16f8067083103f634680c303620b8c3468691018606840089094818b1a3434880c3034206c48f940c381861a5408740c389f6090c5f286b10d22031410c8353018600dc20c40c3818a1ac403280fd018643d434686910c6a04740dac33504720b7a08ec23f018b03f406186950f761a441738759043610641fd82e281871a543dd824301fa183c35880110d22174c42280ff018603142dd81b5048e2cb41068aa3023a0b8a123c0c3043641020dac39f0369090e30786b100221a548038c4724f217042cc84f303b2125c23741a380ca04fc0ec925101661d6412f8f3a821f13ec0ec40fd8d2a006c2ea86b102021a44346860f0abe090405ac4fb03b21eec928875921b2098439c80390346025405a846501fa043a11fc0f7002d08f61e08265066900a601484cd054d08ee3fd82888473040c1e341a7834e006c34e4233a57606c432286470abd02ee05d8320846302b4060422b80f61ce20bac1750f99085e11f82de814b02942cb87fc8423085c032928900e601e40ff8040830f08440c341fb83421a0c0fd422790721b7a112c2bb044a09cc1408d76844b359c13d8d52808b0b84022421585c21dfa07ec2e101f90836170834a81af0b8406b420985c212e204cc2e1013105ae170816a80570b8401540bb85c202ea0c8c2e1032105fe170817e82070b84081420785c221b2000c2e10001057e170815e840b0b8440b420385c20de2080c2e1020107fe170874c83fb0b8422b41fb85c217120fac2e106b507b6170868083d70b84326412585c204920f2c2e110c5078e170884283bf0b8422441dd85c220b20ebc2e11025074e170878883a30b8432d41cd85c21c720dac2e1036903fe17080fe83730b842b341b785c20f420d9c2e1069906c6170855c835b0b842ad41ab85c2145a0d4c2e1083d0696170834083430b840fa419f85a248720cec8c5029b12fc509413d833a0bba07dc2e1105503ce5d4814c81b3099416f40b585c2085c2188040814b43448fb927c81431c5c00d8288812718cc2c040898a4a4712027c033009d010610b862a805b41742e6808880530a9c26588e080430b846f3802119f200c46d58029012601040168d4d13060a0413b848f0226373c6db8de50bfe013405a40938052121c049402d8052008467c8de70022000c6f180411a9a260c24780fb0b82379400e813d0aae19743ff40298052126405040298142008467c80311b56379c0148dcf0126113c23184f51bba13a46f1801d1bc2140432e802d1b6e44e4959402d85c201344cb87e117424ab442e40298126379c0108cf9006236ac1408383005a3534014844f08c613d46ee83270ff2451a049c021214e33e2016c2e1004233e40188dab1bce00b402c8093093e03640658dcf014a1ce2065c2e101e502960fb828108c6377c6ee84a909462a0a049c49d004233e407b8f53019a024c0ea821707cd00860108d4d0e72010624e8041014337942b08de2808300147aa402180423e246d540219bce0a0c2c28235014a016c22f80ef004237043db82ad091e260c12187db1bca17040898ddd1b6e1804347814c8043032c00e8de708be00840528041090e260c87a85cd0bee0b240504041813a135c065801d01de379c22f8283033e377c0208ddd034243d424c874f0e6204820d0cde708be008405285f724f602820cfc09d0922233a065c0ef1bce117c1418585046a0084052805b01f61edc0658ddd0f6201042fb81131bbd) (ReplayFast.packedGroup 6 0x18c45c6809f804e2412044c131005700cc008800308c6034c06080890056108431a8128805700cc001842108c6004406980c1011213d427d84ef0056031432c809f02da00c41b980b303ce008c46880cd05be070c164890c8057004423d85110df600ac88281ef03ee49442e180cd0145027e7c48421011213d4008803308c6000c06980c1018a113c06586010bfe020405884ef11a20cdc0d480110b9e157c31d868d0e6e25ec182824105ee22ec244862e810317fc2e1816712f618ec0404089802200cc231800301a60304062842102da035c09487f90062032c2ff83b70b86059c0d9809f118e0b6489083c70786022405b8fba81af213c06940c18bce0302069c00308c6108406940c588c6108400180d3000610842318031006600442ff80c102da035c06285c314b2033442780cb1222008c00e40c58bfe38e477980c50c520a04026812f003a06ac065809f020e0f6a06bc5c11eee202c52c40c18842407492388410b82046c52484e310a102de1dc80730022061417f80e5042902b6039818b04d20b3c10a808901ad0086010919d06520c4c70e408185b20f0a03ec07d0101029e7dc81e90d9a004405382e30be60704450868d03a602b44bd815d02fe4172056c5c30b8219ec2f640a78a6602ac1aa80a701563ee40f482e3084203e2053c0ab015a029c17140ad8c7208bc06886cd05c60b4428681a901fd02ae01b9204814f0b5c86080a70842215a053c2d70b3a1194482408d83b2338c01d408980e601e40c24055814e03bc02a82b11a1d01be058841311a100a60558230800b154c014806f0d2a19d42ab800501120d7c7c9817112162e4c2648b7e811300142ab86950cea0074014806f00ca48142a6808d13ea02240bb817b038a13145c740058d2a00a400280e8805300a42e780110d1e06c42dd864f0d2a16342ea8693015a138427b8356815b17fc00d801d015a093c38f40ad915e20c4056818c80ff00ec20880c08053155c00d8f93005200442ff858d0baa006c34a817102521ff42e7868f0362193c349854d002e03ec0188d6f044a13ac46584c7151500a62e780110d1e16342ea8693003a00a4050406f889e1264021d0a7002d00a600885e702ba20e44c9854d0a660b7c27582c90ab100760888d3301b600740888d33008600a442b82f1027500a621081111a663e24716801d008605b446882f1016e0e1a00ec01d022234cc01980110bce01bc01480130032208493b884080df0444699801d0bce00cc021801100fe30644204029822234cc00e85e70066004401484ad03d2039c03740298222013c699401d81c2044469980df008600a400e80490d1500a60888d330062037c02187df0051038606f80431209037e0218121022234cc231905d00860b8a069c0d30c71036e0188e2c8087027474181111a6603dc6c780311c5a000c07690a70db6121c76980430942009a00ec01d007a124a06ac0f70371034e089917f094d02ee18680bb064d031646892470a7d030e260828480b322241e440559dea39c47798d9701b634ea00ec03924c9001e00b8031000e0154018801d1ba901560cf804d00aa180402c868d018901660cf80550c0202dc6df80311b520b3c02c8d4b0186067c02a801b10ad030e12982950baa08bc06185c124f204bc45481fa81870ab400d9281016101660cf80550036013412f84d909ea02cc80940559bb202dc6df804d006236a4061805501a6352c02c867b0241034e3468dd904a608bc1568691052a077441c85c11ba603fc3388695091a375a02ac00301ee0152061c68d009a1a440fa40bf8d1a1a440d0400782f2001a05bc09d21e60b2410b83e6803b02dc00e40559a960ab402a40079bb2001c229804f1ba1001e0188da9006602fc061800308c6004421080d31a96001c86c811911a1034e1568dbf005a2342061d0a70932375c2b08dd4817f28d40188da91bb21614019800308c6004405f82451a96127400390d9023202c205fc4631ba2000c0188da91bb2161439286d902b502de310832706ae18846ec86752139018e03181a6814b044c06881b080f7030c2a44071839202fc05c8f250399017e10c9033002202dc0a281d880bb18d403d405b8bd21b2c24d8802807700ec49880a501be285429080e1003623144df805f01d6082c804870b0f16242426981e10f3a31942148151033a48ec7a485bd0a86034c0f889dd08021b8c2968f37142d00ee070801b118a26fc07580a501be285431f811f042600ec4ff8fa5037a1d9c3b287530e7a016c13e828301de41f44f680c1056e0acc1c283f305160b6c4f2405b81820384052811f137e037c50a863f0036231401d89ff030e281c07584bf14263e943b3878d1ee2150c7d6862105be16f4214850309a613f40a18463049e279411b8d0e8077038400d88c5042626fc07580df142a087c36982d90182277401d810b01aa095483e87570eaa1bf4399874501e20a1c15682c0807702944df814b0b52168c2d880e105b2277400d80cd023e231407580df142a18fc40c805d04fa00ec4f6815320fa05d43ab87510bc2177c3c787c907c2405c03887dc8077016c1d98f8901de00ea0a5c21f01c21b4c05286bf05b227744df80df142a047c30d810b821627b208fc0df142a146c05240e181be2854052851b1432086c50c80eb014a037c50a863f0cb2))) (q (q (ReplayFast.packedGroup 6 0xb201bc01b0006477a00cc055003607ca006c6cb006e0ebc7c48019001a0b7c2ff81e50abe00f482e81930d0a06da01bc5cf0baa1b2c006801105be00dc01e86830096417201ec065047500de02d8833078500b6225845f010500662ea8f64801b0064006800f09e213dc2ea8138803313ec006c00d001e004400c900f0bfe074c2ea81010e5e028200cc5d5006d00361dc800d1e52003c16c86d3077e087c008803d005a16540c7900f2126004c00c80450bfe021405d80cf00d6088a016c21f077e0ecc1dc800f001a3ca401f803d005a0b6436980650672107491e847f03e217fc09a80bb00d500fe032862306421ba40ed868924ce013c849403d801a003c2134037801e429a016c3b9001a3ca400782d907660efc10f8065005a1fd4066875900b2424c1348191064201ac111808e805b0ee40068f29001e0ecc10f8065005a00dc1a38fe5018e021c04284df064203d2016c065017a0982006c0330baa0034032806d019900367c4821f0282424c16c83b3001609a4006800f077e0194212800920aa030c20986890445003e211842100ee0ee47c482d90da60ecc10f8011001e06240c181990056118c10885ff0012059c01f80c10d52052401e8169005a01440b6402d89ea0c84016405180ba020c34b833709de123c38a8056801f01dc1dc8f8905b21b4c1d983bf043e00442ff8069208a11940288439086e03440d881fd0c1e1a5c007802c80a31194211801100f601442ca84fb2092110402f4051884201940288181013201ba028c465084610840089093031e014414880b303f61d1a03dc46509ee06ac2cc889e80ef019480982610bfe108409f8211034601f492f8465052206aa036c5571e7604fc928403d835a0c0c03b8206806f01f48234003807a01b434686950d22000c04e8065003611940db8113006e0fd40eb8353015606d201bc01100ca174c24e862d012600dc1e4405f80221b3a016c2d9005a154c00d85570046153400886cb0b9e17fc05980c500be131c46c405f8036131c05188bf11e60ad4472403b898e22b2016c5531556155c01d801b00461534590813d161a004436582d915f60ad458385cf0bfe02cc062402380fe008c016404d80221b2c2e7868f0bfe0b7c41c88330ae20f0c002401f98320f9c019804d003d015e6b68d8704ee355a028c575045900d603d812c800304fc0a38001006a04341e440358002073c0a38011038e04fc01a909100be02e40e88f25078100060e581cf2066051c00881c7027e00d406a806700ae3dbc0488c9301c64214000805108ca04ec07a890504460c6c369808902c619ba044c3c523523044210837280af019c0e581c7027e03540a38011006a14f402b83c502ca3c941b5836f02c20d9c43c80bd012e3dbc044831b22a6178a044c35d09ca088c94088d080af072c0e3853d00ce04fc06a81cf20663254368924f00ae1d7a042c5e7022d01160f7804480b3019402c4081801a025203ec0f7041101de00d807680eb1d3c3f84069834a14ea02ec235117501660f4816a808305640208281023901561c480c306f5012e07984ea80832294728402d8b6e23b2011c07f005202bc46c400f89ee0c82004c047109e011c00d800f00223e24004802d0046119401980890182234405881290b42010419d82b1044a012c11b852b019221d2025c01b064e0d5c47684bf16390106007804700360044004802d08ca00cc06088d10112008c7c484f5016a0d8401d9013037e0892011c0470036003c004802d00221194019804d018201f4094816f03ce008c00e882300b100b693580168013011c0088601005a00242ce90d1004b3c7c06881028013003c0168047003649ac7c4844f0bee004430085ff0b9e040410280410096017411188cf151601540048cf11b2e368c6b98da5004a0cc4095405da16240dc01d8059015209640ca4059916a2452025ca3715da2b9c28d82228083003c7c48047003617fc06682290aae497c4688c41044500b67c48047001e00442328033011203040168011003600fc35480b1019618042ff85cf118e0814020869700f6020431d803b14b20fe44184041803602c4065855700760fdc1fc81f905b2059c03a8a5918961a6201fc5ff0fde06c2016c0cb009a048c03e87e1033201040d886850709003e0218047003600b404282890096003c213800b007e3d047b290a7008e00442ff805909ea13a403481e3248d0166046845d07b5012e01f8f65008e004400d840b01a2022c144402d801e109c005803f1e823d94853804700360b7c016840b09560a22016c2df0c02006c0d887e1020a0f5c0f8860303be0f8c1c291eb100a29da007c427001e0034005803f1eca011c00886010bfe006c2e1905522420b64342805b03c620cc1e1802d0c76043c0b94047a1ea00443eb90c122fe034406b8065024e02ac19a804b00ba400c0508017008e016202ec003214d012e39c822b047e017402581ec81af0b8c069c1130956048204ac019012a182a062c68510720522059d02120aa0cac3428019044d02b649a839b1409028e47484c7160d01de2f485e722bd00de01b806100ed0126024873900ed012602480368107488404182ab0562360a024c03300ca48c483880110036007c0898048813f0d94056402b8056022401980a3009e183404f40a3802200ac04481af0e9e) (ReplayFast.packedGroup 5 0x3042ff86010352001c7da8067017e157c01180cd0b360894468400d801a006600085d500850036006800700023ed4381400d800e00047da84f500ca1ce400080670c6a4814384801d03760032003c0010032001c010401989f60062003c19b000e0cbc18c8e1a80330004755401580c2009a009c5d5000600040539040801f1084272400d90de03f41d180ac8017192c397901b0135000600785570032003c00680130016004400a875920ae08a401c80012076024403e846521a2041420a81d4802b006400a800f001a1b2c01a8067006e17c40ec91c103460b7c20a805f0406057c1e24015801a004c171400f80161084009800b202600347c4801105c617fc00a84630066059c060816d14b20b7c300800f003e173c092820506e50056009800b1f12003480982e30012005423282df0c02003c0128259044600a400885cf024a081417a40258016004c7c4800d05c60b7c00786010022234421b843901a206842e781250202017c401855f078a207c27b91bc802b002c48f800d801a180400a85e90016004c0088465005a08a4040859d004900b600a800b08ca004c00c8009001a18042f48f890022173c0aa80f3040a00b46338f4721d6014c1a188d5103d00b6255816d11a247ac12c848b0562225a00cc4210015005600680150026002c231905d003212640b6800903f2172c009846320ba13d40c48079009a155c01582c707d20fdc05b8109096e230200cc00b08c6417400a85cb00e6060c0c48079031600340098011084205b40ff81f90a821b2c0c4801100560fcc1fb88b90c7601d404f82c6801b003400ac01305b2034a005c0150baa002a00ac013120a3fac248800a801b004c173400b80261f0c05085e700323e2400890a7084e003400586cb0b9e005409280fb02ba161a00acf6501a2102c0454013807e00b40d5801b013a000c024802d066a00fc01e80650b961a8435487e106da06d40eb800b0026005409b8645252e400c1f1830b09ee0b1a01fc00300920194016801b013a0cd402283c706da0b7c132803f21c200440528352807f006c001804900ca01141e3803f061a00f47c485cb01da012c8d481150401012e04e9216808b00b4022884d005a4aec022c68d03ad00fe00d809d0006012401682df002201941e4823d03d6019400d8003013a0124016833507820db451283c8807b0864001804900ca172c39c8156805b000c02482df01ba004403285cb003600b410c860707ea426c0ab8071078100de033874e805b3e24001804905be0b4403285cb005a47ac8f0801b06c628241fb8062805b000c02491e11f1201942e5809d003600dc8bf8063093a)) (q (ReplayFast.packedGroup 3 0x1600c85d50042006c0008025006200140048675001a05b409488d102fa08dc69e8002800b08cc00f800f004a17fc00c85d50042006c00880010066003400e812906e611ec08d813309120014442401f8baa0022007c025006217fc2ea802100360044000823300460b6400f8c1907ce00cc42090551ea605b4094800f11a1009600c802108c9008e11985ff0baa006c00883330046036440140238baa006c11983330bfe008400888c6804300040278016801f05f402085a1044a0afc32e802e801b004423280330181000e001803a800f00340108003000e00047da800e804300342108001002e013c01980030022) (ReplayFast.packedGroup 2 0x90026000c00380010a660012004c003008d00160028354800f0b9c002c001002a005a001c5d50012001400c84fb1f12001c00186010bfe008400d85cf0d1a0044232863b1832089a001c0190c0217fc00281a90baa008400d80110002173c34a80670a6613bc00581f908ca00ac31d821d0005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29056 : (runProg 6 (evenMask 217) (s29056,get4 s29056 0) p29056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h40 h48 h84 h86 h88 h94 h98 h104 h106 h108 h116 h118 h126
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u98 Z2573 98) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29056 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4058 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),Z5140,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6106,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z7177 u94 94),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R Z190 u84 84),Z4478,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z985,(R Z5275 u84 84),Z985,Z985⟩,⟨(R Z1920 u97 97),(R Z6430 u108 108),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7426,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4857,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1268,Z5509,Z1268,Z1268⟩,⟨Z2191,Z6748,Z2191,Z2191⟩,⟨Z3413,(R Z7837 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z594,Z5000,Z594,Z594⟩,⟨Z1393,Z5762,Z1393,Z1393⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),Z6942,(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4182,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z792 79),Z5169,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z6172,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z2965,Z7223,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),Z4590,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1070 u86 86),(R Z5325 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,(R Z6512 u94 94),Z1977,Z1977⟩,⟨(R u127 Z3249 127),Z7569,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z465,Z4892,Z465,Z465⟩,⟨Z1298,Z5554,Z1298,Z1298⟩,⟨Z2252,Z6775,Z2252,Z2252⟩,Z3467⟩,⟨⟨(R u79 Z645 79),Z5026,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1409,Z5805,Z1409,Z1409⟩,⟨Z2654,(R Z7027 u108 108),Z2654,Z2654⟩,Z3763⟩⟩,⟨⟨⟨Z88,(R Z4258 u86 86),Z88,Z88⟩,⟨Z885,(R (R Z5206 u84 84) u86 86),Z885,Z885⟩,⟨Z1801,Z6234,Z1801,Z1801⟩,⟨(R u63 Z3025 63),(R Z7260 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z286,Z4756,Z286,Z286⟩,⟨(R Z1150 u24 24),(R Z5350 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z6620 u116 116),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u63 Z3271 63),(R Z7631 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4927 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1323,Z5653,Z1323,Z1323⟩,⟨Z2347,(R Z6851 u108 108),Z2347,Z2347⟩,Z3536⟩,⟨⟨Z692,(R Z5068 u84 84),Z692,Z692⟩,⟨(R Z1441 u84 84),Z5964,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7071 u94 94),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3847⟩⟩,⟨⟨⟨Z159,Z4334,Z159,Z159⟩,⟨Z940,(R Z5247 u84 84),Z940,Z940⟩,⟨Z1838,(R Z6282 u116 116),Z1838,Z1838⟩,⟨Z3087,Z7334,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z340 79),(R Z4796 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5379 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u106 Z2115 106),(R Z6708 u116 116),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3326,Z7684,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z555 79),(R Z4947 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1364,Z5714,Z1364,Z1364⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6911,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3613⟩,⟨⟨(R u15 Z732 15),Z5104,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1496 u94 94),Z6032,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 Z2826 63),(R Z7122 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4074,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z5149,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6124,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2927 49),(R Z7185 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z194,Z4506,Z194,Z194⟩,⟨(R Z992 u24 24),(R Z5282 u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u40 Z1926 40),(R Z6450 u94 94),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z3165 127),(R (R Z7439 u94 94) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4865,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1286,Z5524,Z1286,Z1286⟩,⟨(R Z2214 u47 47),(R Z6753 u94 94),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3420⟩,⟨⟨Z605,Z5006,Z605,Z605⟩,⟨Z1397,Z5774,Z1397,Z1397⟩,⟨Z2594,(R Z6971 u94 94),Z2594,Z2594⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4202 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5190,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1765,Z6188,Z1765,Z1765⟩,⟨(R (R Z2991 u42 42) u62 62),Z7229,(R (R Z2991 u42 42) u62 62),(R (R Z2991 u42 42) u62 62)⟩⟩,⟨⟨Z261,Z4686,Z261,Z261⟩,⟨Z1075,(R Z5330 u86 86),Z1075,Z1075⟩,⟨(R Z2025 u104 104),(R (R Z6522 u94 94) u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3253 127),(R Z7575 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4907,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1302,Z5564,Z1302,Z1302⟩,⟨Z2300,(R Z6790 u116 116),Z2300,Z2300⟩,Z3493⟩,⟨⟨(R u79 Z656 79),Z5034,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1413,Z5823,Z1413,Z1413⟩,⟨Z2662,Z7041,Z2662,Z2662⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4271 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z889,(R Z5222 u84 84),Z889,Z889⟩,⟨(R Z1814 u97 97),Z6246,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u127 Z3050 127),(R (R Z7284 u108 108) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z295,(R Z4770 u84 84),Z295,Z295⟩,⟨(R u88 Z1156 88),(R Z5355 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z2046 40),Z6660,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7642 u94 94),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4932 u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1330,Z5661,Z1330,Z1330⟩,⟨Z2357,(R Z6882 u116 116),Z2357,Z2357⟩,Z3553⟩,⟨⟨Z706,(R Z5074 u86 86),Z706,Z706⟩,⟨(R Z1446 u84 84),Z5980,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2743 113),(R Z7096 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3858⟩⟩,⟨⟨⟨Z164,Z4358,Z164,Z164⟩,⟨(R Z964 u84 84),(R Z5258 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1873,Z6302,Z1873,Z1873⟩,⟨Z3096,Z7339,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z346 79),Z4814,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1235,(R Z5385 u86 86),Z1235,Z1235⟩,⟨(R u106 (R u98 Z2167 98) 106),Z6716,(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨Z3352,(R (R Z7702 u94 94) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z565,Z4966,Z565,Z565⟩,⟨Z1371,Z5722,Z1371,Z1371⟩,⟨(R u49 Z2514 49),Z6916,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3617⟩,⟨⟨(R u79 Z744 79),Z5113,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1502,Z6052,Z1502,Z1502⟩,⟨(R u127 Z2841 127),(R Z7127 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),Z5155,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1630 u24 24),Z6148,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2943 113),Z7193,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4534,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1031,(R Z5300 u84 84),Z1031,Z1031⟩,⟨(R u118 (R u98 Z1956 98) 118),(R Z6474 u108 108),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u126 (R u118 Z3214 118) 126),Z7453,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4871,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1290,Z5542,Z1290,Z1290⟩,⟨(R Z2237 u108 108),Z6760,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3436⟩,⟨⟨(R Z614 u108 108),Z5013,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1401,Z5781,Z1401,Z1401⟩,⟨(R u49 Z2598 49),(R Z6979 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4218 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5196 u84 84) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1787,Z6204,Z1787,Z1787⟩,⟨(R u126 (R u106 Z2997 106) 126),(R Z7235 u116 116),(R u126 (R u106 Z2997 106) 126),(R u126 (R u106 Z2997 106) 126)⟩⟩,⟨⟨Z269,Z4738,Z269,Z269⟩,⟨Z1093,(R Z5337 u86 86),Z1093,Z1093⟩,⟨(R u40 Z2031 40),Z6580,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u127 Z3257 127),(R (R Z7585 u94 94) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z488,Z4912,Z488,Z488⟩,⟨Z1306,Z5599,Z1306,Z1306⟩,⟨Z2314,(R Z6818 u94 94),Z2314,Z2314⟩,Z3506⟩,⟨⟨(R u79 Z660 79),Z5049,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1424,Z5835,Z1424,Z1424⟩,⟨Z2667,Z7052,Z2667,Z2667⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4290 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z915 u86 86) u114 114),(R Z5226 u84 84),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R u40 Z1823 40),Z6260,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u127 Z3061 127),(R Z7291 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4776 u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u88 Z1162 88),(R Z5364 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z2053 40),(R Z6676 u108 108),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u127 Z3297 127),Z7659,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4938 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1337 u94 94),Z5670,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2384 126),Z6900,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3572⟩,⟨⟨(R Z718 u94 94),(R Z5079 u86 86),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1456,Z5996,Z1456,Z1456⟩,⟨(R u118 Z2782 118),Z7109,(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3864⟩⟩,⟨⟨⟨Z174,Z4398,Z174,Z174⟩,⟨Z969,(R Z5263 u84 84),Z969,Z969⟩,⟨Z1900,Z6328,Z1900,Z1900⟩,⟨(R Z3119 u116 116),(R (R Z7348 u94 94) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z374 u24 24),Z4820,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1247,(R Z5394 u86 86),Z1247,Z1247⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z6726 u108 108),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3372,(R (R Z7723 u94 94) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z585,Z4973,Z585,Z585⟩,⟨Z1381,Z5741,Z1381,Z1381⟩,⟨(R u49 Z2518 49),(R Z6921 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3642⟩,⟨⟨(R u79 Z748 79),Z5127,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1508,Z6072,Z1508,Z1508⟩,⟨(R u127 Z2850 127),(R (R Z7164 u108 108) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4153,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z5162,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1655 u94 94),(R Z6160 u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2953 113),(R Z7199 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4566,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1046,(R Z5310 u84 84),Z1046,Z1046⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6490,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u63 Z3234 63),(R Z7465 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4878,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1294,Z5548,Z1294,Z1294⟩,⟨(R u48 Z2247 48),Z6766,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3454⟩,⟨⟨Z618,Z5019,Z618,Z618⟩,⟨Z1405,Z5793,Z1405,Z1405⟩,⟨(R u113 Z2634 113),(R Z6988 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4242 u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z876,(R (R Z5200 u84 84) u86 86),Z876,Z876⟩,⟨Z1797,Z6220,Z1797,Z1797⟩,⟨(R u106 Z3007 106),(R (R Z7243 u94 94) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z275,Z4745,Z275,Z275⟩,⟨Z1129,(R Z5342 u86 86),Z1129,Z1129⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6600,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u127 Z3261 127),(R (R Z7624 u108 108) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4923 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1316,Z5614,Z1316,Z1316⟩,⟨Z2342,(R Z6830 u94 94),Z2342,Z2342⟩,Z3521⟩,⟨⟨Z688,(R Z5061 u84 84),Z688,Z688⟩,⟨Z1432,Z5890,Z1432,Z1432⟩,⟨Z2700,Z7064,Z2700,Z2700⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4314,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z925,(R Z5233 u84 84),Z925,Z925⟩,⟨Z1828,(R Z6274 u108 108),Z1828,Z1828⟩,⟨Z3071,(R Z7304 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z328 79),(R Z4785 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u88 Z1217 88),(R Z5371 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2108 u42 42),(R Z6688 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3320,(R Z7678 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z544 79),(R Z4942 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1341,Z5708,Z1341,Z1341⟩,⟨(R u126 Z2394 126),Z6905,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3579⟩,⟨⟨(R Z722 u94 94),(R Z5085 u86 86),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1490,Z6016,Z1490,Z1490⟩,⟨Z2806,(R Z7115 u116 116),Z2806,Z2806⟩,Z3880⟩⟩,⟨⟨⟨Z182,Z4422,Z182,Z182⟩,⟨Z978,(R Z5269 u84 84),Z978,Z978⟩,⟨Z1913,Z6348,Z1913,Z1913⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7392 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u88 Z393 88),Z4827,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1262,Z5418,Z1262,Z1262⟩,⟨(R u106 Z2181 106),(R Z6737 u94 94),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3394,(R (R Z7731 u94 94) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z589,Z4981,Z589,Z589⟩,⟨Z1388,Z5755,Z1388,Z1388⟩,⟨(R u113 Z2533 113),Z6934,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3649⟩,⟨⟨(R u79 Z752 79),Z5135,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1517,Z6088,Z1517,Z1517⟩,⟨(R u40 Z2865 40),(R Z7171 u116 116),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4062,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),Z5145,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6108,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2912,Z7180,Z2912,Z2912⟩⟩,⟨⟨(R Z191 u84 84),Z4482,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z986,(R Z5277 u84 84),Z986,Z986⟩,⟨(R Z1922 u97 97),(R Z6432 u108 108),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z7429 u108 108),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4859,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1282,Z5510,Z1282,Z1282⟩,⟨(R Z2210 u47 47),Z6749,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3415,(R (R Z7843 u108 108) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z599,Z5002,Z599,Z599⟩,⟨Z1394,Z5763,Z1394,Z1394⟩,⟨(R u49 Z2543 49),(R Z6943 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4190 u84 84) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,Z5178,Z811,Z811⟩,⟨(R u106 (R u98 Z1753 98) 106),Z6176,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R (R Z2986 u42 42) u62 62),(R Z7224 u116 116),(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩⟩,⟨⟨Z244,Z4630,Z244,Z244⟩,⟨(R Z1071 u86 86),(R Z5327 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1978 40),(R (R Z6514 u94 94) u108 108),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3250 127),Z7570,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z471,Z4901,Z471,Z471⟩,⟨Z1299,Z5556,Z1299,Z1299⟩,⟨(R u48 Z2259 48),(R Z6776 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3488⟩,⟨⟨(R u79 Z646 79),Z5027,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1410,Z5808,Z1410,Z1410⟩,⟨Z2656,(R (R Z7028 u108 108) u116 116),Z2656,Z2656⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4262 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z886,(R Z5208 u84 84),Z886,Z886⟩,⟨Z1808,Z6236,Z1808,Z1808⟩,⟨(R u63 Z3037 63),(R Z7267 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z288,Z4758,Z288,Z288⟩,⟨(R Z1151 u24 24),(R Z5352 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z2043 40),Z6628,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7638 u94 94) u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4928 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1324,Z5654,Z1324,Z1324⟩,⟨Z2348,(R (R Z6875 u108 108) u116 116),Z2348,Z2348⟩,Z3539⟩,⟨⟨Z694,(R Z5070 u84 84),Z694,Z694⟩,⟨(R Z1442 u84 84),Z5966,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7074,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3848⟩⟩,⟨⟨⟨Z160,Z4338,Z160,Z160⟩,⟨Z941,(R Z5248 u84 84),Z941,Z941⟩,⟨(R u98 Z1848 98),(R Z6284 u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z3091,Z7335,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z341 79),(R Z4797 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5380 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2116 106),Z6713,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3327,(R Z7686 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z556 79),(R Z4949 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1366,Z5715,Z1366,Z1366⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6912 u108 108),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3614⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5105,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1497 u94 94),Z6036,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u127 Z2834 127),(R (R Z7123 u94 94) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z3911 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4122 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z5151,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1627 u24 24),(R Z6128 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2929 49),Z7187,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4514,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1023,(R Z5283 u84 84),Z1023,Z1023⟩,⟨(R u40 Z1928 40),Z6460,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z3166 127),(R Z7440 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,Z5530,Z1287,Z1287⟩,⟨(R Z2215 u47 47),Z6755,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3432⟩,⟨⟨Z608,Z5009,Z608,Z608⟩,⟨Z1398,Z5776,Z1398,Z1398⟩,⟨(R u49 Z2595 49),Z6973,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4206 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5193 u84 84) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1770,(R Z6190 u94 94),Z1770,Z1770⟩,⟨(R u126 Z2992 126),Z7230,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z262,(R Z4734 u84 84),Z262,Z262⟩,⟨Z1081,(R Z5331 u86 86),Z1081,Z1081⟩,⟨(R Z2027 u104 104),(R (R Z6524 u94 94) u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3254 127),Z7577,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4908,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1303,Z5575,Z1303,Z1303⟩,⟨Z2301,(R Z6807 u94 94),Z2301,Z2301⟩,Z3495⟩,⟨⟨(R u79 Z657 79),Z5042,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1414,Z5825,Z1414,Z1414⟩,⟨Z2664,(R Z7042 u94 94),Z2664,Z2664⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4274 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z5223 u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1815 u97 97),Z6248,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u127 Z3051 127),(R Z7286 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4773 u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u88 Z1158 88),(R Z5360 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6664 u116 116),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7655 u108 108),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z506,(R Z4934 u84 84),Z506,Z506⟩,⟨Z1334,Z5663,Z1334,Z1334⟩,⟨(R u48 Z2363 48),Z6889,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3557⟩,⟨⟨Z708,(R Z5075 u86 86),Z708,Z708⟩,⟨Z1447,Z5982,Z1447,Z1447⟩,⟨(R u113 Z2744 113),(R Z7102 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3860⟩⟩,⟨⟨⟨Z165,Z4362,Z165,Z165⟩,⟨(R Z965 u84 84),(R Z5259 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1893,(R Z6308 u94 94),Z1893,Z1893⟩,⟨Z3101,(R Z7340 u116 116),Z3101,Z3101⟩⟩,⟨⟨Z349,Z4816,Z349,Z349⟩,⟨Z1236,(R Z5387 u86 86),Z1236,Z1236⟩,⟨(R u106 Z2168 106),Z6719,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3355,(R Z7706 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z579,Z4968,Z579,Z579⟩,⟨Z1375,Z5723,Z1375,Z1375⟩,⟨(R u49 Z2515 49),Z6917,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3618⟩,⟨⟨(R u79 Z745 79),Z5116,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1503,Z6054,Z1503,Z1503⟩,⟨(R u127 Z2846 127),Z7144,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4138,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z5157,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1631 u24 24),(R Z6150 u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2946 113),Z7194,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4542,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1032,(R Z5301 u84 84),Z1032,Z1032⟩,⟨(R u98 Z1957 98),(R Z6476 u108 108),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u126 (R u118 Z3217 118) 126),Z7462,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4873,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1291,Z5543,Z1291,Z1291⟩,⟨(R Z2238 u108 108),(R Z6761 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3437⟩,⟨⟨(R Z615 u108 108),Z5015,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1402,Z5786,Z1402,Z1402⟩,⟨(R u49 Z2610 49),Z6981,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4222 u84 84),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5197 u84 84) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1788,Z6212,Z1788,Z1788⟩,⟨(R u126 Z2998 126),Z7237,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z270,Z4740,Z270,Z270⟩,⟨(R (R Z1099 u24 24) u54 54),(R Z5338 u86 86),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z6584 u108 108),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u127 Z3258 127),(R Z7587 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4916,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1307,Z5606,Z1307,Z1307⟩,⟨(R Z2319 u47 47),(R Z6824 u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3512⟩,⟨⟨Z669,Z5054,Z669,Z669⟩,⟨Z1426,Z5855,Z1426,Z1426⟩,⟨Z2670,Z7055,Z2670,Z2670⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4294 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z917,(R Z5227 u84 84),Z917,Z917⟩,⟨(R u40 Z1824 40),Z6264,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z3062 127),Z7295,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z300,(R Z4778 u84 84),Z300,Z300⟩,⟨Z1171,(R Z5365 u86 86),Z1171,Z1171⟩,⟨Z2083,(R (R Z6678 u108 108) u116 116),Z2083,Z2083⟩,⟨(R u127 Z3299 127),(R Z7662 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4939 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1338,Z5672,Z1338,Z1338⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6901,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,Z3575⟩,⟨⟨Z719,(R Z5080 u86 86),Z719,Z719⟩,⟨Z1465,Z6000,Z1465,Z1465⟩,⟨(R u126 (R u118 Z2787 118) 126),Z7110,(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩,Z3866⟩⟩,⟨⟨⟨Z176,Z4402,Z176,Z176⟩,⟨Z972,(R Z5265 u84 84),Z972,Z972⟩,⟨Z1901,(R Z6330 u108 108),Z1901,Z1901⟩,⟨(R Z3120 u108 108),(R Z7349 u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u88 Z382 88),Z4821,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1248,(R Z5395 u86 86),Z1248,Z1248⟩,⟨(R u106 Z2172 106),Z6727,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3375,(R (R (R Z7724 u94 94) u108 108) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z586,Z4976,Z586,Z586⟩,⟨Z1382,Z5745,Z1382,Z1382⟩,⟨(R u49 Z2524 49),(R Z6927 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3644⟩,⟨⟨(R u79 Z749 79),Z5128,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1511,Z6080,Z1511,Z1511⟩,⟨(R u127 Z2852 127),(R Z7166 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4154,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z787 79),Z5163,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6166,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2955 113),Z7215,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4570,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1048,(R Z5315 u86 86),Z1048,Z1048⟩,⟨(R u98 Z1968 98),Z6492,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u63 Z3237 63),Z7467,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4880,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1295,Z5549,Z1295,Z1295⟩,⟨(R u48 Z2248 48),Z6767,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3456⟩,⟨⟨(R u15 Z621 15),Z5021,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1406,Z5794,Z1406,Z1406⟩,⟨(R u113 Z2635 113),(R (R Z6989 u94 94) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4246 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z877,(R (R Z5202 u84 84) u86 86),Z877,Z877⟩,⟨Z1798,(R Z6222 u116 116),Z1798,Z1798⟩,⟨(R u126 (R u106 Z3010 106) 126),(R Z7244 u94 94),(R u126 (R u106 Z3010 106) 126),(R u126 (R u106 Z3010 106) 126)⟩⟩,⟨⟨Z277,Z4749,Z277,Z277⟩,⟨Z1141,(R Z5343 u86 86),Z1141,Z1141⟩,⟨(R u40 Z2036 40),Z6608,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3263 127),(R Z7626 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z496,(R Z4924 u84 84),Z496,Z496⟩,⟨Z1317,Z5615,Z1317,Z1317⟩,⟨Z2343,(R (R Z6834 u94 94) u108 108),Z2343,Z2343⟩,Z3524⟩,⟨⟨Z689,(R Z5062 u84 84),Z689,Z689⟩,⟨Z1433,Z5956,Z1433,Z1433⟩,⟨(R u49 Z2719 49),(R Z7065 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3830⟩⟩,⟨⟨⟨Z141,Z4318,Z141,Z141⟩,⟨Z926,(R Z5236 u84 84),Z926,Z926⟩,⟨(R u40 Z1835 40),(R Z6276 u108 108),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z3082,Z7320,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z331 79),(R Z4789 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 Z1218 88),(R Z5373 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2110 106),(R Z6692 u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3321,(R (R Z7679 u108 108) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z545 79),(R Z4943 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1343,Z5709,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6906 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3589⟩,⟨⟨(R Z723 u94 94),(R Z5086 u86 86),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1492,(R Z6018 u116 116),Z1492,Z1492⟩,⟨(R u63 Z2814 63),Z7117,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3881⟩⟩,⟨⟨⟨Z185,Z4458,Z185,Z185⟩,⟨Z979,(R Z5271 u84 84),Z979,Z979⟩,⟨Z1917,Z6416,Z1917,Z1917⟩,⟨Z3124,(R Z7396 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u88 Z396 88),Z4836,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1264,Z5422,Z1264,Z1264⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z6743 u108 108),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3395,(R (R Z7788 u108 108) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z590,Z4982,Z590,Z590⟩,⟨Z1389,Z5756,Z1389,Z1389⟩,⟨(R u113 Z2534 113),(R Z6935 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3651⟩,⟨⟨(R u79 Z753 79),Z5136,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6092 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u40 Z2876 40),Z7173,(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4066,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),Z5146,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6112,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2920 49),(R Z7183 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4490,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z990,(R Z5279 u84 84),Z990,Z990⟩,⟨(R Z1923 u97 97),Z6436,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7431 u116 116),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4860,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1283,Z5512,Z1283,Z1283⟩,⟨(R Z2211 u47 47),Z6751,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3417,(R Z7845 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z602,Z5003,Z602,Z602⟩,⟨Z1395,Z5765,Z1395,Z1395⟩,⟨(R u49 Z2545 49),Z6959,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4194 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5180,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 (R u98 Z1756 98) 106),Z6184,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R Z2989 u42 42),Z7226,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z247,Z4638,Z247,Z247⟩,⟨(R Z1072 u86 86),(R Z5328 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1984 40),(R (R Z6516 u94 94) u108 108),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z3251 127),(R Z7573 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4904 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1300,Z5557,Z1300,Z1300⟩,⟨(R u48 Z2260 48),(R Z6782 u94 94),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3489⟩,⟨⟨(R u79 Z647 79),Z5030,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1411,Z5809,Z1411,Z1411⟩,⟨Z2658,(R Z7030 u108 108),Z2658,Z2658⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4266 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z887,(R Z5212 u84 84),Z887,Z887⟩,⟨(R Z1812 u97 97),Z6242,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u127 Z3045 127),(R Z7269 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z291,Z4759,Z291,Z291⟩,⟨(R Z1153 u24 24),(R Z5353 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z6654 u108 108),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u63 Z3273 63),(R Z7639 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4929 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1328,Z5655,Z1328,Z1328⟩,⟨(R u48 Z2350 48),(R Z6877 u108 108),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3540⟩,⟨⟨Z695,(R Z5071 u84 84),Z695,Z695⟩,⟨(R Z1444 u84 84),Z5968,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2738 113),Z7081,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3849⟩⟩,⟨⟨⟨Z161,Z4346,Z161,Z161⟩,⟨Z961,(R Z5249 u84 84),Z961,Z961⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6290,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z3093,Z7337,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z343 79),Z4799,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5382 u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2128,Z6714,Z2128,Z2128⟩,⟨Z3328,(R Z7697 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z557 79),(R Z4950 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1369,Z5717,Z1369,Z1369⟩,⟨(R u49 Z2509 49),Z6913,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3615⟩,⟨⟨(R u79 Z742 79),Z5106,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1499,Z6038,Z1499,Z1499⟩,⟨(R u127 Z2837 127),(R Z7124 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4126 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),Z5152,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1628 u24 24),Z6136,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2932 49),Z7190,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4518,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1025,(R Z5289 u84 84),Z1025,Z1025⟩,⟨Z1933,Z6464,Z1933,Z1933⟩,⟨(R u126 (R u118 Z3208 118) 126),(R (R Z7441 u94 94) u116 116),(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1288,Z5533,Z1288,Z1288⟩,⟨Z2235,Z6756,Z2235,Z2235⟩,Z3433⟩,⟨⟨Z612,Z5010,Z612,Z612⟩,⟨Z1399,Z5777,Z1399,Z1399⟩,⟨(R u49 Z2596 49),Z6974,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4210 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5194 u84 84) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1785,(R Z6192 u94 94),Z1785,Z1785⟩,⟨(R u106 Z2994 106),(R Z7233 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z263,(R Z4735 u86 86),Z263,Z263⟩,⟨Z1082,(R Z5332 u86 86),Z1082,Z1082⟩,⟨(R Z2028 u104 104),(R Z6532 u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3255 127),(R Z7580 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4910,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1304,Z5584,Z1304,Z1304⟩,⟨Z2302,(R Z6815 u116 116),Z2302,Z2302⟩,Z3496⟩,⟨⟨(R u79 Z658 79),Z5044,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1421,Z5826,Z1421,Z1421⟩,⟨Z2665,(R Z7048 u108 108),Z2665,Z2665⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4278 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z5224 u84 84),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R Z1817 u97 97),(R Z6250 u94 94),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z3056 127),(R Z7287 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4774 u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u88 Z1159 88),(R Z5361 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6672,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7656,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z512,(R Z4935 u84 84),Z512,Z512⟩,⟨(R Z1335 u94 94),Z5664,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z6890 u94 94),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3560⟩,⟨⟨Z712,(R Z5077 u86 86),Z712,Z712⟩,⟨Z1452,Z5984,Z1452,Z1452⟩,⟨(R u113 Z2745 113),Z7106,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3861⟩⟩,⟨⟨⟨Z167,Z4370,Z167,Z167⟩,⟨(R Z966 u84 84),(R Z5260 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,Z6316,Z1894,Z1894⟩,⟨Z3110,Z7342,Z3110,Z3110⟩⟩,⟨⟨Z353,Z4817,Z353,Z353⟩,⟨Z1241,(R Z5388 u86 86),Z1241,Z1241⟩,⟨(R u106 Z2169 106),(R Z6720 u94 94),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3357,(R (R Z7709 u94 94) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z580,Z4969,Z580,Z580⟩,⟨Z1376,Z5729,Z1376,Z1376⟩,⟨(R u49 Z2516 49),Z6919,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3619⟩,⟨⟨(R u79 Z746 79),Z5118,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1505,Z6056,Z1505,Z1505⟩,⟨(R u127 Z2847 127),Z7151,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z3986 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z5159,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u88 Z1649 88),(R Z6152 u108 108),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2947 113),(R Z7197 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4554,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1037,(R Z5304 u84 84),Z1037,Z1037⟩,⟨(R u118 Z1958 118),Z6480,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u126 (R u118 Z3220 118) 126),(R Z7463 u108 108),(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4874,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1292,Z5545,Z1292,Z1292⟩,⟨(R Z2240 u108 108),Z6763,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3451⟩,⟨⟨(R Z616 u108 108),Z5016,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1403,Z5790,Z1403,Z1403⟩,⟨(R u113 Z2632 113),(R Z6984 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4230 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,(R (R Z5198 u84 84) u86 86),Z864,Z864⟩,⟨Z1789,(R Z6214 u108 108),Z1789,Z1789⟩,⟨(R u126 (R u106 Z3003 106) 126),(R Z7239 u94 94),(R u126 (R u106 Z3003 106) 126),(R u126 (R u106 Z3003 106) 126)⟩⟩,⟨⟨Z271,Z4742,Z271,Z271⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5340 u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u40 Z2033 40),Z6588,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3259 127),(R Z7618 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z491,Z4919,Z491,Z491⟩,⟨Z1308,Z5608,Z1308,Z1308⟩,⟨Z2330,(R Z6826 u116 116),Z2330,Z2330⟩,Z3515⟩,⟨⟨Z671,(R (R Z5057 u84 84) u86 86),Z671,Z671⟩,⟨Z1427,Z5860,Z1427,Z1427⟩,⟨Z2671,Z7056,Z2671,Z2671⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4302 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z922,(R Z5229 u84 84),Z922,Z922⟩,⟨(R u40 Z1825 40),Z6270,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u127 Z3063 127),(R Z7296 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4781 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1181,(R Z5367 u86 86),Z1181,Z1181⟩,⟨Z2095,(R (R Z6680 u108 108) u116 116),Z2095,Z2095⟩,⟨Z3317,(R Z7664 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z539 79),(R Z4940 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1339 u94 94),Z5675,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u106 Z2392 106),Z6902,(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3577⟩,⟨⟨(R Z720 u94 94),(R Z5082 u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1470,Z6008,Z1470,Z1470⟩,⟨(R u126 (R u118 Z2793 118) 126),(R Z7113 u108 108),(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩,Z3868⟩⟩,⟨⟨⟨Z178,Z4410,Z178,Z178⟩,⟨Z973,(R Z5266 u84 84),Z973,Z973⟩,⟨Z1906,(R Z6332 u108 108),Z1906,Z1906⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7350 u94 94) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u88 Z385 88),Z4823,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1259,(R Z5406 u86 86),Z1259,Z1259⟩,⟨(R u106 (R u98 Z2179 98) 106),(R Z6728 u116 116),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3378,(R (R Z7726 u94 94) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z587,Z4977,Z587,Z587⟩,⟨Z1383,Z5750,Z1383,Z1383⟩,⟨(R u113 Z2530 113),Z6928,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3645⟩,⟨⟨(R u79 Z750 79),Z5129,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1512,(R Z6082 u108 108),Z1512,Z1512⟩,⟨Z2855,(R Z7167 u116 116),Z2855,Z2855⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4158,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z789 79),Z5166,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6168,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2956 113),(R Z7216 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4578,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1063,(R Z5316 u86 86),Z1063,Z1063⟩,⟨(R u118 (R u98 Z1969 98) 118),(R Z6500 u94 94),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7480 u108 108) u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z455,Z4881,Z455,Z455⟩,⟨Z1296,Z5551,Z1296,Z1296⟩,⟨(R u48 Z2249 48),(R Z6768 u94 94),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3463⟩,⟨⟨(R u15 Z622 15),Z5023,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1407,Z5802,Z1407,Z1407⟩,⟨(R u113 Z2636 113),(R Z6991 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4247 u84 84),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z878,(R (R Z5203 u84 84) u86 86),Z878,Z878⟩,⟨Z1799,(R Z6224 u116 116),Z1799,Z1799⟩,⟨Z3018,(R (R Z7245 u94 94) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z282,(R Z4752 u86 86),Z282,Z282⟩,⟨Z1142,(R Z5344 u86 86),Z1142,Z1142⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z6612 u108 108),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u63 Z3269 63),(R Z7627 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z497,(R Z4925 u84 84),Z497,Z497⟩,⟨Z1318,Z5623,Z1318,Z1318⟩,⟨Z2344,(R Z6835 u94 94),Z2344,Z2344⟩,Z3528⟩,⟨⟨Z690,(R Z5063 u84 84),Z690,Z690⟩,⟨Z1436,Z5960,Z1436,Z1436⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7067,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3832⟩⟩,⟨⟨⟨Z147,Z4322,Z147,Z147⟩,⟨Z934,(R Z5237 u84 84),Z934,Z934⟩,⟨(R u40 Z1836 40),Z6278,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z3085,(R Z7321 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z334 79),(R Z4790 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u88 Z1228 88),(R Z5374 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2112 106),Z6700,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3324,(R Z7681 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z550 79),(R Z4944 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1355,Z5711,Z1355,Z1355⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6908,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3591⟩,⟨⟨(R u15 Z727 15),Z5093,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1494 u94 94),(R Z6020 u116 116),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 Z2815 63),(R Z7119 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3883⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4470,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z980,(R Z5272 u84 84),Z980,Z980⟩,⟨(R Z1918 u97 97),Z6420,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u63 Z3140 63),(R Z7412 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4850,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1265,Z5464,Z1265,Z1265⟩,⟨(R (R u106 Z2185 106) u108 108),Z6744,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3397,(R (R Z7809 u108 108) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z591,Z4989,Z591,Z591⟩,⟨Z1390,Z5758,Z1390,Z1390⟩,⟨(R u113 Z2536 113),Z6938,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3661⟩,⟨⟨(R u79 Z754 79),Z5138,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6100,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2881 u24 24) u54 54),Z7175,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4070,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),Z5148,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6120,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2921 49),Z7184,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4502,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z991 u24 24),(R Z5280 u84 84),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1924,(R Z6440 u116 116),Z1924,Z1924⟩,⟨(R u127 Z3163 127),(R Z7436 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4863,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1285,Z5523,Z1285,Z1285⟩,⟨(R Z2212 u47 47),Z6752,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3418,(R (R Z7847 u108 108) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z603,Z5004,Z603,Z603⟩,⟨Z1396,Z5766,Z1396,Z1396⟩,⟨(R u49 Z2550 49),(R Z6968 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4198 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5181,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z6186,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R (R Z2990 u42 42) u62 62),(R Z7227 u94 94),(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨Z259,Z4642,Z259,Z259⟩,⟨(R Z1074 u86 86),(R Z5329 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2024 u104 104),(R Z6520 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3252 127),Z7574,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4905 u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1301,Z5563,Z1301,Z1301⟩,⟨(R u48 Z2261 48),Z6785,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3491⟩,⟨⟨(R u79 Z648 79),Z5033,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1412,Z5814,Z1412,Z1412⟩,⟨Z2660,Z7040,Z2660,Z2660⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4270 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z888,(R Z5213 u84 84),Z888,Z888⟩,⟨(R Z1813 u97 97),Z6244,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u127 Z3049 127),(R Z7283 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4768 u84 84) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1154 u24 24),(R Z5354 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z6656 u108 108),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7640 u94 94) u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4931 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1329,Z5660,Z1329,Z1329⟩,⟨(R u48 Z2352 48),(R Z6878 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3542⟩,⟨⟨Z702,(R Z5073 u86 86),Z702,Z702⟩,⟨(R Z1445 u84 84),Z5972,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2739 113),Z7095,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3854⟩⟩,⟨⟨⟨Z163,Z4350,Z163,Z163⟩,⟨Z963,(R Z5256 u84 84),Z963,Z963⟩,⟨Z1871,Z6292,Z1871,Z1871⟩,⟨Z3094,(R Z7338 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z344 79),Z4811,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5384 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2135 u97 97),Z6715,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3351,(R (R Z7700 u94 94) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z562,Z4964,Z562,Z562⟩,⟨Z1370,Z5720,Z1370,Z1370⟩,⟨(R u49 Z2511 49),(R Z6914 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3616⟩,⟨⟨(R u79 Z743 79),Z5107,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1501,Z6040,Z1501,Z1501⟩,⟨(R u127 Z2840 127),(R (R Z7125 u94 94) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z5154,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1629,Z6140,Z1629,Z1629⟩,⟨(R u113 Z2940 113),(R Z7191 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4522,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1027,(R Z5290 u84 84),Z1027,Z1027⟩,⟨(R u40 Z1939 40),Z6472,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u126 (R u118 Z3211 118) 126),(R Z7443 u94 94),(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4870,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1289,Z5540,Z1289,Z1289⟩,⟨(R Z2236 u108 108),(R Z6759 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3434⟩,⟨⟨(R Z613 u108 108),Z5012,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1400,Z5780,Z1400,Z1400⟩,⟨(R u49 Z2597 49),(R Z6977 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4214 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5195 u84 84) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1786,Z6200,Z1786,Z1786⟩,⟨Z2995,Z7234,Z2995,Z2995⟩⟩,⟨⟨Z267,Z4737,Z267,Z267⟩,⟨Z1084,(R Z5334 u86 86),Z1084,Z1084⟩,⟨Z2029,Z6572,Z2029,Z2029⟩,⟨(R u127 Z3256 127),(R (R Z7583 u94 94) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z486,Z4911,Z486,Z486⟩,⟨Z1305,Z5598,Z1305,Z1305⟩,⟨Z2303,Z6817,Z2303,Z2303⟩,Z3498⟩,⟨⟨(R u79 Z659 79),Z5045,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1423,Z5830,Z1423,Z1423⟩,⟨Z2666,(R Z7050 u116 116),Z2666,Z2666⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4282 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z5225 u84 84),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1818,(R Z6252 u94 94),Z1818,Z1818⟩,⟨(R u127 Z3057 127),Z7289,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4775 u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u88 Z1161 88),(R Z5363 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z6674 u108 108),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u127 Z3295 127),(R Z7657 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4937 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1336 u94 94),Z5669,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2382 126),(R Z6896 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3566⟩,⟨⟨Z715,(R Z5078 u86 86),Z715,Z715⟩,⟨Z1455,(R Z5988 u94 94),Z1455,Z1455⟩,⟨(R u126 (R u118 Z2781 118) 126),(R Z7107 u94 94),(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩,Z3863⟩⟩,⟨⟨⟨Z172,Z4374,Z172,Z172⟩,⟨(R Z967 u84 84),(R Z5262 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,Z6320,Z1899,Z1899⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7345 u94 94),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u40 Z366 40),Z4818,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1242,(R Z5391 u86 86),Z1242,Z1242⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6722,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3359,(R (R Z7718 u94 94) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z581,Z4970,Z581,Z581⟩,⟨Z1377,Z5730,Z1377,Z1377⟩,⟨(R u49 Z2517 49),Z6920,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3620⟩,⟨⟨(R u79 Z747 79),Z5125,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1506,Z6068,Z1506,Z1506⟩,⟨(R u127 Z2849 127),(R Z7163 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z785 79),Z5160,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u88 Z1650 88),Z6156,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2952 113),Z7198,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4558,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1038,(R Z5305 u84 84),Z1038,Z1038⟩,⟨(R u118 Z1960 118),(R Z6482 u116 116),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u126 (R Z3226 u94 94) 126),Z7464,(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4877,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1293,Z5546,Z1293,Z1293⟩,⟨Z2241,Z6764,Z2241,Z2241⟩,Z3452⟩,⟨⟨(R Z617 u108 108),Z5018,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1404,Z5791,Z1404,Z1404⟩,⟨(R u113 Z2633 113),(R (R Z6987 u94 94) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4234 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z875,(R (R Z5199 u84 84) u86 86),Z875,Z875⟩,⟨Z1796,(R Z6216 u108 108),Z1796,Z1796⟩,⟨(R u126 Z3004 126),(R Z7240 u94 94),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨Z273,Z4743,Z273,Z273⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5341 u86 86),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u40 Z2034 40),(R Z6592 u116 116),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3260 127),(R Z7623 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4921 u84 84) u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1311,Z5609,Z1311,Z1311⟩,⟨Z2341,Z6828,Z2341,Z2341⟩,Z3517⟩,⟨⟨Z681,(R Z5059 u84 84),Z681,Z681⟩,⟨Z1430,Z5866,Z1430,Z1430⟩,⟨Z2673,(R Z7057 u94 94),Z2673,Z2673⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4306 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z924,(R Z5232 u84 84),Z924,Z924⟩,⟨Z1826,Z6272,Z1826,Z1826⟩,⟨Z3068,Z7299,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z320 15),(R Z4782 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 Z1216 88),(R Z5370 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2107 u42 42),(R Z6686 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3318,Z7666,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z543 79),(R Z4941 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1340 u94 94),Z5677,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6904,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,Z3578⟩,⟨⟨(R Z721 u94 94),(R Z5083 u86 86),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1471,(R Z6012 u108 108),Z1471,Z1471⟩,⟨(R u118 (R (R Z2802 u86 86) u114 114) 118),Z7114,(R u118 (R (R Z2802 u86 86) u114 114) 118),(R u118 (R (R Z2802 u86 86) u114 114) 118)⟩,Z3875⟩⟩,⟨⟨⟨Z180,Z4414,Z180,Z180⟩,⟨Z974,(R Z5268 u84 84),Z974,Z974⟩,⟨Z1912,Z6336,Z1912,Z1912⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7389 u108 108) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u88 Z391 88),Z4824,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1260,(R Z5415 u86 86),Z1260,Z1260⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6731,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z3380,(R (R Z7727 u94 94) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z588,Z4980,Z588,Z588⟩,⟨Z1387,Z5753,Z1387,Z1387⟩,⟨(R u113 Z2531 113),(R Z6929 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3647⟩,⟨⟨(R u79 Z751 79),Z5130,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1514,(R Z6084 u108 108),Z1514,Z1514⟩,⟨Z2859,Z7169,Z2859,Z2859⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4178,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u79 Z790 79),Z5167,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6170,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2958 113),(R Z7222 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4582,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1065,(R Z5317 u86 86),Z1065,Z1065⟩,⟨(R u118 Z1970 118),(R Z6504 u94 94),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u127 Z3248 127),(R Z7567 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z459,Z4891,Z459,Z459⟩,⟨Z1297,Z5553,Z1297,Z1297⟩,⟨Z2250,(R Z6774 u108 108),Z2250,Z2250⟩,Z3465⟩,⟨⟨(R u15 Z634 15),Z5024,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1408,Z5804,Z1408,Z1408⟩,⟨(R Z2645 u116 116),(R Z7006 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4254 u86 86),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z879,(R (R Z5205 u84 84) u86 86),Z879,Z879⟩,⟨Z1800,Z6232,Z1800,Z1800⟩,⟨(R u63 Z3024 63),(R Z7247 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z284,Z4754,Z284,Z284⟩,⟨Z1145,(R Z5346 u86 86),Z1145,Z1145⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6616,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7629,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4926 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1322,Z5629,Z1322,Z1322⟩,⟨Z2345,(R (R Z6836 u94 94) u116 116),Z2345,Z2345⟩,Z3531⟩,⟨⟨Z691,(R Z5064 u84 84),Z691,Z691⟩,⟨Z1439,Z5962,Z1439,Z1439⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7070,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3842⟩⟩,⟨⟨⟨Z158,Z4326,Z158,Z158⟩,⟨Z939,(R Z5245 u84 84),Z939,Z939⟩,⟨(R u40 Z1837 40),Z6280,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z3086,(R Z7332 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z335 79),(R Z4791 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5376 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u106 Z2113 106),(R Z6706 u116 116),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3325,(R Z7682 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z551 79),(R Z4946 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1356,Z5712,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6909,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3594⟩,⟨⟨(R u15 Z731 15),Z5103,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1495 u94 94),Z6028,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2821 63),(R Z7120 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3885⟩⟩,⟨⟨⟨Z189,Z4474,Z189,Z189⟩,⟨Z984,(R Z5274 u84 84),Z984,Z984⟩,⟨(R Z1919 u97 97),Z6428,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z7423 u94 94),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z406,Z4851,Z406,Z406⟩,⟨Z1267,Z5476,Z1267,Z1267⟩,⟨Z2189,Z6747,Z2189,Z2189⟩,⟨Z3412,(R (R Z7834 u108 108) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z593,Z4991,Z593,Z593⟩,⟨Z1392,Z5759,Z1392,Z1392⟩,⟨(R u113 Z2538 113),(R Z6941 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3663⟩,⟨⟨(R u79 Z755 79),Z5139,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6104,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z7176,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,(R Z4054 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29056 ok29056)
