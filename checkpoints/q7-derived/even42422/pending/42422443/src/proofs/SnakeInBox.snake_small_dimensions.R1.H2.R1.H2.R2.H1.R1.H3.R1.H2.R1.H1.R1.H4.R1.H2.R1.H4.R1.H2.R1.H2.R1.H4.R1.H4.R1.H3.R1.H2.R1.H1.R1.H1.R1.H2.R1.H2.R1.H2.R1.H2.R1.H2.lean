import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s38175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 747672307484622856) (lf 57349)) (node (lf 1319067) (lf 1008885487810838544) (lf 7231925411090868355114) (lf 1319067)) (node (lf 1135012671898730652) (lf 7896161319033439420456) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1827031) (lf 1044912086343999500) (lf 1827031) (lf 1827031))) (node (node (lf 9740061028098481635332) (lf 3293509) (lf 909804095509135372) (lf 9740061028098481635332)) (node (lf 8486322024707295297670) (lf 8265105194513416765456) (lf 882803390747803698) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 14362001460) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13282160193960349040680) (lf 114362027737124) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 7231925398996240449556) (lf 82209907429036952849072136)) (node (lf 1071961176664260750) (lf 15033171992) (lf 990899677409542212) (lf 1071961176664260750)) (node (lf 131956429430928) (lf 8043744292016778559552) (lf 131956429430928) (lf 131956429430928)) (node (lf 1990867) (lf 127556167467056) (lf 1990867) (lf 1990867))) (node (node (lf 2214797333) (lf 1134999476013858856) (lf 990893079265738788) (lf 2214797333)) (node (lf 9076653869361651826838) (lf 123155772080156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626206978123) (lf 860280996443275272) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056887) (lf 1044957722250641476) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1204363) (lf 3260709) (lf 8117315064743311228936) (lf 1204363)) (node (lf 2214830105) (lf 92368640737296) (lf 846777889042399280) (lf 2214830105)) (node (lf 96718788228421268019740704) (lf 1080959575597154350) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 942183) (lf 828743701672427540) (lf 942183) (lf 942183))) (node (node (lf 5033517067) (lf 3490127) (lf 7231925394598193938444) (lf 5033517067)) (node (lf 57728185999397) (lf 783718697226534936) (lf 7305793459875714990136) (lf 57728185999397)) (node (lf 5436383245) (lf 1080981565829988404) (lf 5436383245) (lf 5436383245)) (node (lf 16040943819) (lf 860288695038050342) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 89619861766160) (lf 8560136008302017871892) (lf 3422724115)) (node (lf 11216124835161333628944) (lf 1135039055815114776) (lf 1044949470007853136) (lf 11216124835161333628944)) (node (lf 8929206034056162730178) (lf 119861129461846) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 990889780932476978) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698127515) (lf 927843788759089210) (lf 1044946171204288548) (lf 14698127515)) (node (lf 106115288719529) (lf 9298140883638609985564) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675162) (lf 909832137216704520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 936859779543466058) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630814725) (lf 3506479) (lf 801715507710803976) (lf 4630814725)) (node (lf 303139) (lf 954842291477315600) (lf 936856480001851440) (lf 303139)) (node (lf 1613893) (lf 123156980039726) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 945837291984273428) (lf 1925283) (lf 1925283))) (node (node (lf 9731940491) (lf 3539291) (lf 7674755338759085572108) (lf 9731940491)) (node (lf 1400875) (lf 11677319192) (lf 1044936275868319800) (lf 1400875)) (node (lf 114912858300559) (lf 8265105215404137693238) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943823) (lf 1044940128051331110) (lf 16040943823) (lf 16040943823))) (node (node (lf 46731190542357) (lf 3489947672) (lf 990873289130475540) (lf 46731190542357)) (node (lf 8929061901273685835922) (lf 8264925057125391384604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832804051) (lf 8855401038958056620110) (lf 14832804051) (lf 14832804051)) (node (lf 140753999036600) (lf 1004418177973239864) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 85837127663781805736230924) (lf 14362632278) (lf 936839987327270950) (lf 85837127663781805736230924)) (node (lf 138001394393259) (lf 963862685005807656) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555767837) (lf 860268902083624972) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050865) (lf 1044957723055947856) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 8117504215927661133832) (lf 10134560903)) (node (lf 88858040197222780681601030) (lf 7896071233846752313360) (lf 115455969345584) (lf 88858040197222780681601030)) (node (lf 1035945575865442498) (lf 927843783054671924) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449927719) (lf 14965669924) (lf 7449927719) (lf 7449927719))) (node (node (lf 13892722831) (lf 3260777) (lf 81371108507668) (lf 13892722831)) (node (lf 12617859212) (lf 1080963973643681816) (lf 1044938474891575356) (lf 12617859212)) (node (lf 62128917192783) (lf 9298239979323086733370) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991730552880) (lf 107756703440944) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 116558702747780) (lf 10940022812) (lf 103358119936036) (lf 116558702747780)) (node (lf 30239992635415) (lf 102265050841116) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951430) (lf 122604673818632) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 891820491177246788) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730829) (lf 1008922875703066708) (lf 7453367402570055188518) (lf 121508719730829)) (node (lf 68723570860085) (lf 8264979106917989695528) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890928797) (lf 882782499154460684) (lf 123709890928797) (lf 123709890928797)) (node (lf 3211529) (lf 127550597431391) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 90119) (lf 3473693) (lf 882780298319003656) (lf 90119)) (node (lf 1826977) (lf 702640710196887568) (lf 7674692304856976687146) (lf 1826977)) (node (lf 516151) (lf 8265105207707556298792) (lf 516151) (lf 516151)) (node (lf 106390194929471084095471648) (lf 122604942622732) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 92918464454789) (lf 3227975) (lf 76973061996556) (lf 92918464454789)) (node (lf 22542605918217) (lf 783712100156669976) (lf 8560199075189475590194) (lf 22542605918217)) (node (lf 5436432453) (lf 16912449588) (lf 5436432453) (lf 5436432453)) (node (lf 16175145191) (lf 122609640030244) (lf 16175145191) (lf 16175145191))) (node (node (lf 114908697059465) (lf 3441021) (lf 7231952420594004721684) (lf 114908697059465)) (node (lf 26941189333009) (lf 963883575726948376) (lf 7748569368537659473990) (lf 26941189333009)) (node (lf 63228026216531) (lf 9298239982621621616704) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 1004403883919212594) (lf 16846315731) (lf 16846315731))) (node (node (lf 3825410057) (lf 100066497314868) (lf 936852081955274788) (lf 3825410057)) (node (lf 31339772813353) (lf 7896134290838605381660) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357961242) (lf 860285394489851912) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 909835989198389318) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597587) (lf 3211559) (lf 846751500763267080) (lf 1597587)) (node (lf 2214797329) (lf 9297915697060171284496) (lf 936849882931986480) (lf 2214797329)) (node (lf 1153027620231151800) (lf 8855256906177794457646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 882810540257738772) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3277139) (lf 7453313345080875483148) (lf 13624254603)) (node (lf 57727649128457) (lf 864783491727163416) (lf 8117450199120411656248) (lf 57727649128457)) (node (lf 7315628101) (lf 1135039055815114804) (lf 7315628101) (lf 7315628101)) (node (lf 15772246187) (lf 882810541465698342) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403094675) (lf 10939924496) (lf 7748515297854340235284) (lf 10403094675)) (node (lf 63225878454323) (lf 7084306414808068325404) (lf 63225878454323) (lf 63225878454323)) (node (lf 8929206034056095482002) (lf 123159932829786) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 97863783407666) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111115) (lf 12886237248) (lf 114356457701412) (lf 14698111115)) (node (lf 105565532897448) (lf 6715398561528040243240) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555817045) (lf 945860934235734024) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023615) (lf 1004423676739420234) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 8117396129536604045320) (lf 10000375941)) (node (lf 1368227) (lf 1134986279256490000) (lf 936857579513495600) (lf 1368227)) (node (lf 125357547602052) (lf 8855392014166615818286) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315726437) (lf 1004423673115541524) (lf 7315726437) (lf 7315726437))) (node (node (lf 10537279629) (lf 3408225) (lf 909804097791148044) (lf 10537279629)) (node (lf 10994736874783047434250) (lf 105557411659800) (lf 8560172059089269456956) (lf 10994736874783047434250)) (node (lf 113813078204559) (lf 7896071256936496496698) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 105014769352746) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980732527781374738436) (lf 105557411520536) (lf 828753594659684388) (lf 83418980732527781374738436)) (node (lf 33538661834789) (lf 864776894657495068) (lf 33538661834789) (lf 33538661834789)) (node (lf 14295916693) (lf 8855401042256591503444) (lf 14295916693) (lf 14295916693)) (node (lf 8255332411) (lf 105015709368376) (lf 8255332411) (lf 8255332411))) (node (node (lf 103914386186381) (lf 15033983072) (lf 91266713255974) (lf 103914386186381)) (node (lf 138001260109979) (lf 6863008542915004121128) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369941) (lf 76972189581324) (lf 8389369941) (lf 8389369941)) (node (lf 2105569) (lf 990907373118521426) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13355835527) (lf 3277117) (lf 990866692060708872) (lf 13355835527)) (node (lf 100617059377319) (lf 113259361976336) (lf 6936804531906789441586) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 1080966172666970164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 122607894986788) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892706439) (lf 3244397) (lf 801722100888240148) (lf 13892706439)) (node (lf 1540236) (lf 12885426200) (lf 7674755369545411149892) (lf 1540236)) (node (lf 6510223377) (lf 119859653066816) (lf 6510223377) (lf 6510223377)) (node (lf 1153054011731804368) (lf 108864469516336) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3691175955) (lf 1080949679992365084) (lf 114354578391076) (lf 3691175955)) (node (lf 93696104730989123407855654) (lf 8855274910680699322396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 122609640030271) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227553852) (lf 909834883244310596) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 8117414157133615939724) (lf 1080983768276009050) (lf 8560199068592405823526) (lf 8117414157133615939724)) (node (lf 68723839311901) (lf 7896071247040891846696) (lf 68723839311901) (lf 68723839311901)) (node (lf 1008927827197329564) (lf 1004411577950584844) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375377) (lf 6567671468958578475016) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 990866690986508296) (lf 1138821)) (node (lf 1826971) (lf 7822122127965194256400) (lf 846774590507466800) (lf 1826971)) (node (lf 1564855) (lf 9298167911833444024360) (lf 1564855) (lf 1564855)) (node (lf 1013431976714698912) (lf 860278798225293332) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 92368171745412) (lf 3162443) (lf 828739301008605196) (lf 92368171745412)) (node (lf 57727649128487) (lf 864776894657298456) (lf 8117513246216660074546) (lf 57727649128487)) (node (lf 6241738821) (lf 1080977167783411764) (lf 6241738821) (lf 6241738821)) (node (lf 132506789388457) (lf 127550328922148) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 114909770817673) (lf 3359103) (lf 8117396136133673811988) (lf 114909770817673)) (node (lf 62125695688721) (lf 981901273039798296) (lf 8560226109981379395658) (lf 62125695688721)) (node (lf 102158438020455122562727954) (lf 123159127523406) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990869) (lf 1004410480989077554) (lf 1990869) (lf 1990869))) (node (node (lf 1946378251) (lf 123156241842228) (lf 909834881834975268) (lf 1946378251)) (node (lf 31339772715033) (lf 8265096193911231774748) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439131) (lf 1004403881100640264) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138689183988937637950) (lf 1004418178912763974) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 945830694041813000) (lf 1409359877)) (node (lf 6509830161) (lf 95667175669776) (lf 101162317971504) (lf 6509830161)) (node (lf 565315) (lf 105564793733166) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 891794096455729172) (lf 1876163) (lf 1876163))) (node (node (lf 13624369291) (lf 3178841) (lf 8560117989505461846028) (lf 13624369291)) (node (lf 128105521160359) (lf 963862685005709336) (lf 7674755362948341383224) (lf 128105521160359)) (node (lf 12249052440094292082700) (lf 7822284278442500816950) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1957999) (lf 909832139229970470) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 963859940119330832) (lf 7748542319452104507412) (lf 14161207443)) (node (lf 92487031319405306755432466) (lf 8043537106642709839900) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5704933397) (lf 138553498501216) (lf 5704933397) (lf 5704933397)) (node (lf 16577650871) (lf 882810542673657912) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537050976269) (lf 963875884313002048) (lf 120953527566372) (lf 33537050976269)) (node (lf 67623924949035) (lf 7822203205952626606120) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869909) (lf 990866691188293640) (lf 6241869909) (lf 6241869909)) (node (lf 9445859000902036996286) (lf 111057922941002) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1105927) (lf 3424565) (lf 8117414143935113560072) (lf 1105927)) (node (lf 10773348927599102173218) (lf 8855256889685120040976) (lf 990902974870536240) (lf 10773348927599102173218)) (node (lf 47834057990151) (lf 837769590141796404) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693605) (lf 105013293449236) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154255887) (lf 3514795) (lf 8560280119092047478796) (lf 3154255887)) (node (lf 11745452171) (lf 119852807651352) (lf 8117477222917199183932) (lf 11745452171)) (node (lf 8191291231262545068174) (lf 9298023806540972556346) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695761) (lf 882798991828877354) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83418980840616371656237060) (lf 1597464) (lf 936839987327189028) (lf 83418980840616371656237060)) (node (lf 33538930286613) (lf 963856087936040988) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295802005) (lf 9298167936022699835476) (lf 14295802005) (lf 14295802005)) (node (lf 16980599003) (lf 1004410481660166204) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914654638229) (lf 16912769148) (lf 6936804525309719674918) (lf 103914654638229)) (node (lf 9224227824150620029082) (lf 8264961092519480180776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121531399715726983196) (lf 860280996711710732) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17248821441) (lf 115455969452114) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 6936642381429482881036) (lf 7305658333200028598407)) (node (lf 127005875314855) (lf 123154966773776) (lf 7674692309255023198258) (lf 127005875314855)) (node (lf 7181393995) (lf 954868679756480564) (lf 7181393995) (lf 7181393995)) (node (lf 16040911015) (lf 107758515421220) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 3408241) (lf 891794094777827348) (lf 9346855575561)) (node (lf 91277957943850287122169870) (lf 981890277923356696) (lf 909834884116725828) (lf 91277957943850287122169870)) (node (lf 123709085573265) (lf 7822347334334842257472) (lf 123709085573265) (lf 123709085573265)) (node (lf 1153054011731804368) (lf 122609103093808) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12282159239) (lf 92369915904040) (lf 7248150564) (lf 12282159239)) (node (lf 101717107957911) (lf 7896071240443822080028) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510256153) (lf 1004379691844468744) (lf 6510256153) (lf 6510256153)) (node (lf 14020102025498287898684) (lf 945863686705791044) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 270351) (lf 702640708586242064) (lf 8560280133385698639910) (lf 270351)) (node (lf 139101174472891) (lf 113260972589096) (lf 139101174472891) (lf 139101174472891)) (node (lf 1135030266232471708) (lf 936825694683004940) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3490065) (lf 666607514862911496) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 6567788562548890320904) (lf 1138823)) (node (lf 1564815) (lf 6420223621556246741008) (lf 945853783786012720) (lf 1564815)) (node (lf 96716463925156082222497824) (lf 864786790262145070) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 843877) (lf 860285395295158292) (lf 843877) (lf 843877))) (node (node (lf 2885787659) (lf 3359055) (lf 936825693676109836) (lf 2885787659)) (node (lf 31339370061861) (lf 981870486713761816) (lf 7674692312553558081592) (lf 31339370061861)) (node (lf 6241738765) (lf 1080980466318344244) (lf 6241738765) (lf 6241738765)) (node (lf 1925227) (lf 105014500917286) (lf 1925227) (lf 1925227))) (node (node (lf 936836693155233932) (lf 3539327) (lf 7453331363877431509012) (lf 936836693155233932)) (node (lf 62126769446929) (lf 981902372551442456) (lf 990902975944425546) (lf 62126769446929)) (node (lf 118211795902611) (lf 119860995244116) (lf 118211795902611) (lf 118211795902611)) (node (lf 1876181) (lf 936846585403932722) (lf 1876181) (lf 1876181))) (node (node (lf 6107389979) (lf 1008906383028650038) (lf 107759387836452) (lf 6107389979)) (node (lf 35737953443865) (lf 8265105201110486532124) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003407855819) (lf 1004410478170505224) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 1044943972181205062) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 6789203534629336137736) (lf 2483134469)) (node (lf 15100813469) (lf 837748699420852240) (lf 990895278289027120) (lf 15100813469)) (node (lf 1614019) (lf 8855301942174068244526) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1004413777510744084) (lf 1892547) (lf 1892547))) (node (node (lf 1946263563) (lf 3359067) (lf 8117450174931155845132) (lf 1946263563)) (node (lf 127555698237606) (lf 1134999473395925016) (lf 8117504242315940200504) (lf 127555698237606)) (node (lf 100949364644900102929465358) (lf 116560447045686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 1004418176765280294) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 1134996725959720976) (lf 8560226080294565445652) (lf 7748434236364146507923)) (node (lf 837769598262853778) (lf 783712100559470620) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241820693) (lf 8855392031758801862734) (lf 6241820693) (lf 6241820693)) (node (lf 2105577) (lf 891813887665029176) (lf 2105577) (lf 2105577))) (node (node (lf 85837127537679366701088780) (lf 1135012670153392192) (lf 828753594659766310) (lf 85837127537679366701088780)) (node (lf 94905178124558541550600218) (lf 837761893560385576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869853) (lf 1044957718224109576) (lf 6241869853) (lf 6241869853)) (node (lf 8657969249) (lf 990906273606893648) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 8560172030501967134728) (lf 4764803079)) (node (lf 1368103) (lf 9297996761853464100880) (lf 990906273405468720) (lf 1368103)) (node (lf 12027736550504384708614) (lf 1008906378532012084) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876165) (lf 122606686879780) (lf 1876165) (lf 1876165))) (node (node (lf 5301985295) (lf 3228003) (lf 828743699055018004) (lf 5301985295)) (node (lf 15771984011) (lf 864791188308672536) (lf 8560226102284798001212) (lf 15771984011)) (node (lf 1712209) (lf 138550948364346) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 105014769844266) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954848892909928580) (lf 131952334995480) (lf 93461709930532) (lf 954848892909928580)) (node (lf 11363464596172608782356) (lf 7084369465202851627036) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 7986667591) (lf 9298140915524447191126) (lf 7986667591) (lf 7986667591)) (node (lf 16846250203) (lf 990896933999181884) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719763613) (lf 1008919577168183374) (lf 8560118003799113007142) (lf 121508719763613)) (node (lf 35738222026805) (lf 102265856147496) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766869) (lf 860288693293219852) (lf 139103053766869) (lf 139103053766869)) (node (lf 3219847) (lf 1044957723861254236) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541666230281) (lf 3547567) (lf 666609717912698892) (lf 22541666230281)) (node (lf 6715398561535624495238) (lf 7896161305839299887120) (lf 7674728338052042227762) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 1080969471201902644) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 122608834625572) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 82208726765350394861289480) (lf 3539313) (lf 990873288056373268) (lf 82208726765350394861289480)) (node (lf 131403384971431) (lf 13825064984) (lf 936856481880997956) (lf 131403384971431)) (node (lf 123159329751184) (lf 8043735284817523802176) (lf 123159329751184) (lf 123159329751184)) (node (lf 8255332435) (lf 115461539381296) (lf 8255332435) (lf 8255332435))) (node (node (lf 13745439023113) (lf 11275624488) (lf 846777889042399268) (lf 13745439023113)) (node (lf 135801968320663) (lf 113260167282716) (lf 135801968320663) (lf 135801968320663)) (node (lf 189121772027928) (lf 105012487553032) (lf 189121772027928) (lf 189121772027928)) (node (lf 17249050813) (lf 990899676537126980) (lf 17249050813) (lf 17249050813))) (node (node (lf 778267) (lf 819734300642705424) (lf 936842186350526506) (lf 778267)) (node (lf 12953559197) (lf 123156577386536) (lf 12953559197) (lf 12953559197)) (node (lf 778327) (lf 990896930777956364) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 7674512142180183867400) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 74770012209160) (lf 90117)) (node (lf 1319063) (lf 1080943082922508304) (lf 7231952432688632627242) (lf 1319063)) (node (lf 1564735) (lf 8265096200508301541416) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 1044957718492545036) (lf 1827023) (lf 1827023))) (node (node (lf 9740061028098951421958) (lf 3342661) (lf 936825693676011532) (lf 9740061028098951421958)) (node (lf 1384489) (lf 9298167898639304491024) (lf 8117459203021131530290) (lf 1384489)) (node (lf 1053955576127045770) (lf 14630469684) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1621353597059760168) (lf 114355585286180) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 82209907429036952849055752) (lf 3375485) (lf 7674647256766074994708) (lf 82209907429036952849055752)) (node (lf 1071961176664227982) (lf 16107044888) (lf 1044942872938086468) (lf 1071961176664227982)) (node (lf 1728595) (lf 8265105220901695832128) (lf 1728595) (lf 1728595)) (node (lf 1990835) (lf 127550328922160) (lf 1990835) (lf 1990835))) (node (node (lf 31337759285257) (lf 11678277678) (lf 1044936275599491108) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 131951865233436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398212635) (lf 105012487651336) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056879) (lf 107764958199876) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1335435) (lf 3309861) (lf 8560036922513145774088) (lf 1335435)) (node (lf 2214830097) (lf 7822176171160722800656) (lf 882806686598234160) (lf 2214830097)) (node (lf 106115557171361) (lf 1135002771930906670) (lf 106115557171361) (lf 106115557171361)) (node (lf 843843) (lf 1004403881905946644) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 3539279) (lf 7305712370893166362636) (lf 9597722763)) (node (lf 57727112224777) (lf 92362466721816) (lf 7453367412465659838520) (lf 57727112224777)) (node (lf 7315628113) (lf 1008926169741606964) (lf 7315628113) (lf 7315628113)) (node (lf 16040943787) (lf 1004403883113906214) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570207763) (lf 819744752043212816) (lf 846758101054357524) (lf 5570207763)) (node (lf 1466419) (lf 6420223628153316507676) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 123159664394326) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023655) (lf 1004423675128807474) (lf 2023655) (lf 2023655))) (node (node (lf 12550627475) (lf 1008908582051905594) (lf 111057922768932) (lf 12550627475)) (node (lf 12953526455) (lf 8855446047466539712540) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 909801897895477256) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 1004417079669555274) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9463472261) (lf 3178801) (lf 6936804508817045258248) (lf 9463472261)) (node (lf 319523) (lf 963849490866274320) (lf 990899676335603760) (lf 319523)) (node (lf 11953940565910645915652) (lf 131953073193006) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990851) (lf 1004418175557320724) (lf 1990851) (lf 1990851))) (node (node (lf 10537246859) (lf 3277149) (lf 7748542315054057996300) (lf 10537246859)) (node (lf 32438747488267) (lf 1080959575597105176) (lf 7453367414664683094076) (lf 32438747488267)) (node (lf 131405666967751) (lf 105565599039546) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943791) (lf 1044926379995160614) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801155093) (lf 10939170840) (lf 1044916484659019796) (lf 46732801155093)) (node (lf 33538930286643) (lf 8855220867485170778140) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510330785941) (lf 9298122896727891165262) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056315) (lf 990896933730746424) (lf 2056315) (lf 2056315))) (node (node (lf 86322065875085) (lf 14362894422) (lf 945847186716229670) (lf 86322065875085)) (node (lf 138001394393243) (lf 1008898681950601256) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389402717) (lf 666609717040283660) (lf 8389402717) (lf 8389402717)) (node (lf 17249050849) (lf 114362027966544) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208302727) (lf 3440955) (lf 8560226073697495678984) (lf 11208302727)) (node (lf 88859811120685952419553314) (lf 8043645186436697161744) (lf 1044956066809086000) (lf 88859811120685952419553314)) (node (lf 963883583311200390) (lf 954865381221548084) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986798631) (lf 105015306240036) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222795) (lf 3309929) (lf 747678905225494548) (lf 11745222795)) (node (lf 1540266) (lf 864793387331960856) (lf 7453376426261984362564) (lf 1540266)) (node (lf 53331750412305) (lf 113262583201856) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279994892218925104) (lf 107764957872176) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1237015) (lf 13087506460) (lf 107756703318052) (lf 1237015)) (node (lf 65424633258023) (lf 7822257242551085383708) (lf 65424633258023) (lf 65424633258023)) (node (lf 999917328870719638) (lf 105013293342740) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727732019293) (lf 891820484734795844) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6936696433977169445004) (lf 1008923975214694486) (lf 7674728331454972461094) (lf 6936696433977169445004)) (node (lf 68723570860061) (lf 105564391079976) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 1004410478438940684) (lf 139103322218653) (lf 139103322218653)) (node (lf 3260681) (lf 127558314983528) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155655) (lf 3490077) (lf 891787497707962376) (lf 155655)) (node (lf 1269911) (lf 7084252365015470014480) (lf 7674728333653995716650) (lf 1269911)) (node (lf 516143) (lf 9298122875837170237480) (lf 516143) (lf 516143)) (node (lf 141302345474257) (lf 105013292859412) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 756683911430455428) (lf 3260743) (lf 6567788564747913576460) (lf 756683911430455428)) (node (lf 57727112241189) (lf 85765396856856) (lf 8117504239017405317170) (lf 57727112241189)) (node (lf 6241787979) (lf 954876376337989684) (lf 6241787979) (lf 6241787979)) (node (lf 132506789404841) (lf 120959097602084) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 88520417976457) (lf 3473789) (lf 7453313349478921994260) (lf 88520417976457)) (node (lf 62125695688745) (lf 1008919572671741976) (lf 8117504250012521594950) (lf 62125695688745)) (node (lf 102158438020456222141603906) (lf 116562057658446) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 860290894866645042) (lf 16846315699) (lf 16846315699))) (node (node (lf 84626873552489231146975240) (lf 105564055535668) (lf 990895278289027108) (lf 84626873552489231146975240)) (node (lf 31339772813337) (lf 8855364982673246896156) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357895706) (lf 1004400582565707784) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007711) (lf 909835982755938374) (lf 1007711) (lf 1007711)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 882780298319101960) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 783705503489703952) (lf 945857082320945200) (lf 4362346521)) (node (lf 9445602264933595545760) (lf 102266258800686) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892581) (lf 882786897200971796) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 3293523) (lf 7674674273965792755724) (lf 11476787339)) (node (lf 57728185999369) (lf 11274616856) (lf 8560172056890246201400) (lf 57728185999369)) (node (lf 6241689613) (lf 102266795671606) (lf 6241689613) (lf 6241689613)) (node (lf 1126030764498567338) (lf 882796792805621798) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 12013707411) (lf 13087408144) (lf 8117450179329202356244) (lf 12013707411)) (node (lf 63225878470707) (lf 92369446043676) (lf 63225878470707) (lf 63225878470707)) (node (lf 1744981) (lf 131956025983066) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 122607492759602) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698373275) (lf 927847087293972544) (lf 1044950569250865188) (lf 14698373275)) (node (lf 1531963) (lf 6862972514117985091624) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 945830694914506760) (lf 6510321755) (lf 6510321755)) (node (lf 1958111) (lf 1044946177043005514) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221601413) (lf 3195187) (lf 8560117987306438590472) (lf 13221601413)) (node (lf 1400995) (lf 7084369458605781860368) (lf 1044943972181000240) (lf 1400995)) (node (lf 1026937276495052932) (lf 9298113871936450363438) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 1044940126843371540) (lf 7047258181) (lf 7047258181))) (node (node (lf 10537246853) (lf 3440993) (lf 8117504218126684389388) (lf 10537246853)) (node (lf 10994736881380117200906) (lf 426008) (lf 882808888305942588) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 8043645209526441345082) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 860288695306485802) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980840616371656237074) (lf 105564055535640) (lf 846767993437601828) (lf 83418980840616371656237074)) (node (lf 33538661834773) (lf 10469408796) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832804037) (lf 8265123246295321624660) (lf 14832804037) (lf 14832804037)) (node (lf 8255135803) (lf 101162318291000) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230797) (lf 16107462768) (lf 6789203551122010554406) (lf 121506572230797)) (node (lf 138001260044443) (lf 100066832859176) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241820701) (lf 122604942032908) (lf 6241820701) (lf 6241820701)) (node (lf 2105537) (lf 1004423677276291154) (lf 2105537) (lf 2105537)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 1044909887589253128) (lf 11208417415)) (node (lf 96218610196615) (lf 116557896908816) (lf 7231952437086679138354) (lf 96218610196615)) (node (lf 1663051) (lf 1135009369000722484) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 105015977410596) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892968591) (lf 3342701) (lf 828743699055116308) (lf 13892968591)) (node (lf 1433647) (lf 927847081589604376) (lf 7748542345840383574084) (lf 1433647)) (node (lf 7583965201) (lf 123158187999296) (lf 7583965201) (lf 7583965201)) (node (lf 140753663541480) (lf 108858027065392) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5838921751) (lf 1080953531236483100) (lf 115454224236580) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 9297996768450533867548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272597) (lf 12818677855) (lf 6510272597) (lf 6510272597)) (node (lf 14020102025499227422780) (lf 1004413780731969604) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8117414155484147122316) (lf 1080987066810892384) (lf 909818391442309158) (lf 8117414155484147122316)) (node (lf 68723570810909) (lf 8265006128515753967656) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344028) (lf 909832137485139980) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3408145) (lf 6789032397843495747592) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 1044909887320260616) (lf 1204357)) (node (lf 1237135) (lf 8264843985735028801552) (lf 882803388063301680) (lf 1237135)) (node (lf 1564847) (lf 9298239969427482083368) (lf 1564847) (lf 1564847)) (node (lf 1153045214564941984) (lf 1004393986301149204) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 92368641532038) (lf 3244363) (lf 846753699786522636) (lf 92368641532038)) (node (lf 31338833174537) (lf 10469212184) (lf 7231970454783723536440) (lf 31338833174537)) (node (lf 7315480645) (lf 963886874261880884) (lf 7315480645) (lf 7315480645)) (node (lf 15638241449) (lf 12818677796) (lf 15638241449) (lf 15638241449))) (node (node (lf 720655664502898824) (lf 3383707) (lf 828743702544842772) (lf 720655664502898824)) (node (lf 35737416572945) (lf 1008922871206674456) (lf 936859780415881290) (lf 35737416572945)) (node (lf 102158438020456222074355730) (lf 131955220676686) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980533461) (lf 891817741525762098) (lf 16980533461) (lf 16980533461))) (node (node (lf 3959660571) (lf 131952334995508) (lf 936856480001851428) (lf 3959660571)) (node (lf 35737953542185) (lf 8855392004271011168284) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003542139083) (lf 1004406080123928584) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105595) (lf 990900776048754758) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 990866690986606600) (lf 2483101701)) (node (lf 6510092321) (lf 7822203192758487072784) (lf 882808885621522480) (lf 6510092321)) (node (lf 581699) (lf 7600923345159537033262) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1004411578487455764) (lf 1876131) (lf 1876131))) (node (node (lf 13624500363) (lf 3211609) (lf 828739304498331660) (lf 13624500363)) (node (lf 128104447402121) (lf 981877083783626776) (lf 8117477220718175928376) (lf 128104447402121)) (node (lf 12249124504285802430476) (lf 8265006136212335362102) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7584211023) (lf 1004413778718703654) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 981874338628845584) (lf 8117477200926966628372) (lf 12013756563)) (node (lf 102816619585683) (lf 8264898035527627112476) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 138554572243056) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023657) (lf 882806688410271800) (lf 2023657) (lf 2023657))) (node (node (lf 51129237020685) (lf 981890282822516800) (lf 127550597431332) (lf 51129237020685)) (node (lf 94902964506261946789871642) (lf 8264925063722461151272) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718605909) (lf 1004423672310235144) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067569) (lf 122609103372362) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 8560136001704948105224) (lf 1006706695)) (node (lf 10773348921001831055364) (lf 7084387473004291375120) (lf 1044946171204288560) (lf 10773348921001831055364)) (node (lf 12027736550504854511682) (lf 864791188308672564) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6778560549) (lf 81371108990996) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301739535) (lf 3539297) (lf 990868891083964428) (lf 5301739535)) (node (lf 15772016811) (lf 123151745187864) (lf 8560199080687033729084) (lf 15772016811)) (node (lf 8781650092566125297806) (lf 116560715481146) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722695729) (lf 1004411579963850794) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108525670547) (lf 113260637044760) (lf 990883183660941348) (lf 117108525670547)) (node (lf 31339638464533) (lf 1008892084880834588) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 9298239993616737894484) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980598971) (lf 1004411581171810364) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682645) (lf 16912449603) (lf 7231952430489609371686) (lf 121506840682645)) (node (lf 9224227824150619963546) (lf 8855256902879259574312) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890978005) (lf 105012756086796) (lf 123709890978005) (lf 123709890978005)) (node (lf 3162371) (lf 122609640243282) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3473729) (lf 7231790286609372577804) (lf 1122313)) (node (lf 100617059360903) (lf 131951059927056) (lf 8117414167024857743410) (lf 100617059360903)) (node (lf 58829979639883) (lf 963875879145439284) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781959) (lf 122608700391460) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854093) (lf 3457393) (lf 909808493555744788) (lf 26939175854093)) (node (lf 91277957943850287122137102) (lf 1008911876090232856) (lf 7748569367438147846212) (lf 91277957943850287122137102)) (node (lf 132505178595473) (lf 7896134310629814681664) (lf 132505178595473) (lf 132505178595473)) (node (lf 140753663492304) (lf 114354578513968) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 14429642887) (lf 819747502097350696) (lf 882803388063301668) (lf 14429642887)) (node (lf 101717107859607) (lf 8265006121918684200988) (lf 101717107859607) (lf 101717107859607)) (node (lf 189122443133012) (lf 860268901815189512) (lf 189122443133012) (lf 189122443133012)) (node (lf 16980599005) (lf 945863680263340100) (lf 16980599005) (lf 16980599005))) (node (node (lf 778273) (lf 756683904919994384) (lf 1044926380263669798) (lf 778273)) (node (lf 12685107357) (lf 116559507521576) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 945860934504169484) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 6789068426640514777096) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 6789149491433807593480) (lf 1204359)) (node (lf 1826959) (lf 756683905725431824) (lf 990889780730806320) (lf 1826959)) (node (lf 96718788228421268288241712) (lf 11677368366) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 876645) (lf 801722103908155412) (lf 876645) (lf 876645))) (node (node (lf 5033271307) (lf 3408207) (lf 990868890009862156) (lf 5033271307)) (node (lf 26940786647049) (lf 1008892084880637976) (lf 7748479288848530505784) (lf 26940786647049)) (node (lf 7315480589) (lf 1135023662652096564) (lf 7315480589) (lf 7315480589)) (node (lf 7315742795) (lf 122606686961702) (lf 7315742795) (lf 7315742795))) (node (node (lf 936836693155233928) (lf 89619861536784) (lf 7674692292762348781588) (lf 936836693155233928)) (node (lf 11215908654132681310224) (lf 1008923970718318616) (lf 1044946171472969802) (lf 11215908654132681310224)) (node (lf 120410819158163) (lf 123159530176596) (lf 120410819158163) (lf 120410819158163)) (node (lf 138554707312852) (lf 945860937054306354) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 10537361555) (lf 1080963977066709046) (lf 945864778902454308) (lf 10537361555)) (node (lf 94298575369917379513745432) (lf 8855401011470265925660) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 138003407790235) (lf 891817738707189768) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105535) (lf 108864469827654) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 7231925392399170682888) (lf 4630618117)) (node (lf 12953329809) (lf 864770297587728400) (lf 1044938474622779440) (lf 12953329809)) (node (lf 1630403) (lf 113261375242286) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 936853735786283028) (lf 1892515) (lf 1892515))) (node (node (lf 1946296333) (lf 3391835) (lf 8560172032700990390284) (lf 1946296333)) (node (lf 127554691580040) (lf 95661001654296) (lf 8560226100085774745656) (lf 127554691580040)) (node (lf 100949364644900102929432590) (lf 123157516910646) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 990896932522786854) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 85764256006168) (lf 936830093601931284) (lf 1220629)) (node (lf 1089973376620322978) (lf 7084333436405832597532) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5704818709) (lf 9298113889528636407886) (lf 5704818709) (lf 5704818709)) (node (lf 2105529) (lf 1004411580903374904) (lf 2105529) (lf 2105529))) (node (node (lf 85837127663781805736280084) (lf 13825761358) (lf 846767993437683750) (lf 85837127663781805736280084)) (node (lf 103916399648939) (lf 864783491727261736) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 105012488142856) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 1004423677142073424) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 7674755336560062316552) (lf 4764852231)) (node (lf 30239724216359) (lf 105562780467216) (lf 1044949469739221040) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 1080963973643681844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 105014769303588) (lf 1892455) (lf 1892455))) (node (node (lf 9731956875) (lf 3342691) (lf 846758097832935444) (lf 9731956875)) (node (lf 102816082649227) (lf 12214255640) (lf 936852083834486844) (lf 102816082649227)) (node (lf 6510223439) (lf 9298113878533520130106) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991999184976) (lf 105015306240048) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 116558702747794) (lf 756694358065217564) (lf 936842186350477348) (lf 116558702747794)) (node (lf 11363464596172608667668) (lf 100066027552796) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5839052823) (lf 8855446079352376918102) (lf 5839052823) (lf 5839052823)) (node (lf 16846250171) (lf 990895278490615868) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386137229) (lf 1080977171206242382) (lf 828753598149492774) (lf 103914386137229)) (node (lf 35738222026781) (lf 7600896320263237877800) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733455517) (lf 860290892316508172) (lf 121510733455517) (lf 121510733455517)) (node (lf 3285391) (lf 120953527591004) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79790579942186610048679940) (lf 3178821) (lf 747674506507878412) (lf 79790579942186610048679940)) (node (lf 8486322024707362447522) (lf 8265096187314162008080) (lf 7748515314347014651954) (lf 8486322024707362447522)) (node (lf 129206509461643) (lf 1135012667535654964) (lf 129206509461643) (lf 129206509461643)) (node (lf 1908841) (lf 111063492804644) (lf 1908841) (lf 1908841))) (node (node (lf 82209907356971112272592904) (lf 3252619) (lf 1044916484390125588) (lf 82209907356971112272592904)) (node (lf 131403384938639) (lf 14227767320) (lf 8560235113882099269700) (lf 131403384938639)) (node (lf 131955422773392) (lf 8265096213702441074752) (lf 131955422773392) (lf 131955422773392)) (node (lf 7718199347) (lf 122609640030256) (lf 7718199347) (lf 7718199347))) (node (node (lf 31337759301653) (lf 954855490918711336) (lf 882806686598234148) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 116558702215196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 189122443132952) (lf 74773166325768) (lf 189122443132952) (lf 189122443132952)) (node (lf 16980353213) (lf 1004423676336767044) (lf 16980353213) (lf 16980353213))) (node (node (lf 188431) (lf 864770297587499024) (lf 990885382684278826) (lf 188431)) (node (lf 16980123837) (lf 131952670539816) (lf 16980123837) (lf 16980123837)) (node (lf 778319) (lf 990868890211549196) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 7748299118475156291592) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 828737101985251336) (lf 155653)) (node (lf 1319055) (lf 1134986279256260624) (lf 7453313361573549899818) (lf 1319055)) (node (lf 532543) (lf 8855392010868080934952) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 105012756578316) (lf 1843297) (lf 1843297))) (node (node (lf 9740061028098951421956) (lf 3162439) (lf 945832893064970252) (lf 9740061028098951421956)) (node (lf 26940786663461) (lf 9298239956233342550032) (lf 891810590002561074) (lf 26940786663461)) (node (lf 1053962173196812426) (lf 15033172020) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1621357445551800360) (lf 115461539381284) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 79724190736521) (lf 3391869) (lf 8117369114535909539860) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 16912449560) (lf 7674755370644922777670) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 9298140903429819285568) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 14966161456) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677893641) (lf 13087653934) (lf 101162317971492) (lf 1677893641)) (node (lf 1515577) (lf 138548935098396) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961290) (lf 74773166424072) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056863) (lf 107759388057668) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597579) (lf 3326245) (lf 801715503818473480) (lf 1597579)) (node (lf 4362346525) (lf 8264898028930557345808) (lf 891813885987192880) (lf 4362346525)) (node (lf 141300197728441) (lf 7084369475098456277038) (lf 141300197728441) (lf 141300197728441)) (node (lf 942187) (lf 860290892853379092) (lf 942187) (lf 942187))) (node (node (lf 10403029131) (lf 3162451) (lf 6936804511016068513804) (lf 10403029131)) (node (lf 31339370061833) (lf 819747494782369816) (lf 7674728341350577111096) (lf 31339370061833)) (node (lf 6241787917) (lf 1080983764853276724) (lf 6241787917) (lf 6241787917)) (node (lf 16846250187) (lf 860290894061338662) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570453523) (lf 837759150552727568) (lf 7453367392674450538516) (lf 5570453523)) (node (lf 32439284441139) (lf 756690502795198492) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929188018558074372242) (lf 131955757547606) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023639) (lf 1044940128856637490) (lf 2023639) (lf 2023639))) (node (node (lf 14698111123) (lf 1080966176089964602) (lf 990906273405468708) (lf 14698111123)) (node (lf 12416639145) (lf 9298167905236374257692) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956382669815962) (lf 1004413776705437704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 945866978798223434) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 7231952413996934955016) (lf 10000343173)) (node (lf 352291) (lf 1008885487811067920) (lf 1044942872669356080) (lf 352291)) (node (lf 125358554259650) (lf 138550143057966) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990819) (lf 990896931314827284) (lf 1990819) (lf 1990819))) (node (node (lf 86321394720901) (lf 3318163) (lf 8117477196528920117260) (lf 86321394720901)) (node (lf 58827831894059) (lf 100059182432280) (lf 7674728343549600366652) (lf 58827831894059)) (node (lf 114912858267791) (lf 7600923351756606799930) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 91266713640998) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801187861) (lf 4496719896) (lf 91262686642212) (lf 46732801187861)) (node (lf 31339638579237) (lf 819740897712701468) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916741) (lf 8043744303011894837332) (lf 14295916741) (lf 14295916741)) (node (lf 8389615707) (lf 990893079467360312) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386186389) (lf 14631329882) (lf 990883183661023270) (lf 103914386186389)) (node (lf 102816351084699) (lf 1080956277062271016) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 1004384090159480844) (lf 6510321693) (lf 6510321693)) (node (lf 17249050817) (lf 114356457824336) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 936823496532164616) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 8855301925681393827856) (lf 120953527566384) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 963872580610506804) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6912794663) (lf 122607492284452) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892706443) (lf 3342697) (lf 6936723450620822208532) (lf 13892706443)) (node (lf 1392780) (lf 12482723864) (lf 7674737355146901635140) (lf 1392780)) (node (lf 62127843434513) (lf 116561118134336) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192074449) (lf 107758515421232) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691192343) (lf 927831143905607708) (lf 108856349163556) (lf 3691192343)) (node (lf 65424633258007) (lf 7896044218846057807900) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951382) (lf 105015977697340) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732019261) (lf 1004411581708681284) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8117288054694580748428) (lf 1008923977362178134) (lf 8560172046994641551398) (lf 8117288054694580748428)) (node (lf 35738221977629) (lf 7600923341861002149928) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053717661) (lf 891817738975625228) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293449) (lf 630578717038575624) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 936823494652755976) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 85771570872336) (lf 8560172049193664806954) (lf 1269903)) (node (lf 1581247) (lf 8855419032465845207080) (lf 1581247) (lf 1581247)) (node (lf 123709890896033) (lf 81370236092436) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 79174032212100) (lf 3293511) (lf 7231871351402665394188) (lf 79174032212100)) (node (lf 31339370061863) (lf 819740897712504856) (lf 8560226096787239862322) (lf 31339370061863)) (node (lf 7315529803) (lf 963883575726948404) (lf 7315529803) (lf 7315529803)) (node (lf 15638257833) (lf 122610311200804) (lf 15638257833) (lf 15638257833))) (node (node (lf 114908697043081) (lf 3506557) (lf 7674674278363839266836) (lf 114908697043081)) (node (lf 35737416622097) (lf 1080977167783411736) (lf 936857581392625734) (lf 35737416622097)) (node (lf 102157552558725185994768402) (lf 117661569302606) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 1004406082942500914) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269787) (lf 1335348) (lf 1044938474622779428) (lf 1269787)) (node (lf 35737953558569) (lf 7896161312436369653788) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439179) (lf 860288693024784392) (lf 121510733439179) (lf 121510733439179)) (node (lf 974959) (lf 1004413780866187334) (lf 974959) (lf 974959)))) (node (node (node (lf 1089541) (lf 3309863) (lf 909801896485978120) (lf 1089541)) (node (lf 6509830169) (lf 6715398548333900709904) (lf 990893079265738800) (lf 6509830169)) (node (lf 1153027620231151776) (lf 7822257252446690033710) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925349) (lf 1004410478975811604) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 3342675) (lf 7748461250260765179916) (lf 13624270987)) (node (lf 89464347826477860678582280) (lf 927833887449874456) (lf 882806689282687032) (lf 89464347826477860678582280)) (node (lf 7315431437) (lf 7822257256844736544822) (lf 7315431437) (lf 7315431437)) (node (lf 8389533805) (lf 1004410480183771174) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161191059) (lf 927831143100301328) (lf 8560172037099036901396) (lf 14161191059)) (node (lf 92484965266054652776169490) (lf 7600815248872875294748) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6241820755) (lf 138553095848026) (lf 6241820755) (lf 6241820755)) (node (lf 16577781975) (lf 860290895269298232) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618171440365453450) (lf 954868679756480547) (lf 115455969345572) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 7084333443002902364200) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 1004418174752014344) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958079) (lf 1044957722653294666) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 828737105475076104) (lf 13221666949)) (node (lf 1466531) (lf 100065222246416) (lf 108858899480624) (lf 1466531)) (node (lf 1026937276495052932) (lf 8855446057362144362542) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258149) (lf 1044916484390510612) (lf 7047258149) (lf 7047258149))) (node (node (lf 702640716170477700) (lf 3473761) (lf 8560226075896518934540) (lf 702640716170477700)) (node (lf 90068884532267569981440010) (lf 113254932578328) (lf 7674737350748855124028) (lf 90068884532267569981440010)) (node (lf 131405532684431) (lf 8265006138411358617658) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 1004403883382341674) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840614172431630340) (lf 105557613084696) (lf 882796790993436708) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 927827290380206108) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 9298140914424935563348) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599027) (lf 882810542942093372) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730843) (lf 16107724912) (lf 7231925408891845099558) (lf 121508719730843)) (node (lf 7010609527555859234970) (lf 7600878305864728363048) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 860278797688422412) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952545) (lf 1044950569250971730) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 666609713886167052) (lf 13355901063)) (node (lf 127005338443943) (lf 117657408552976) (lf 7674674294856513683506) (lf 127005338443943)) (node (lf 6107553867) (lf 12885426228) (lf 6107553867) (lf 6107553867)) (node (lf 15638257831) (lf 122608163455012) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 846758097833033748) (lf 7600842263877932630150)) (node (lf 26941189349415) (lf 954868679756480536) (lf 8117477227315245695044) (lf 26941189349415)) (node (lf 62128917192721) (lf 131954281152576) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507124957392) (lf 122608834625584) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12282159251) (lf 1080949679992627228) (lf 120952453464100) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 105563585773596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839167513) (lf 860264503768612872) (lf 5839167513) (lf 5839167513)) (node (lf 114852675792889672121417788) (lf 936856487451033668) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615890572) (lf 1135030262339436640) (lf 8117504232420335550502) (lf 8117414157133615890572)) (node (lf 11658900736126696767540) (lf 8855301938875533361192) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1135030266232520860) (lf 909804096918732812) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3440913) (lf 666607514057605128) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 74774038741000) (lf 1335429)) (node (lf 1564823) (lf 8855139796094808195088) (lf 891810587452260400) (lf 1564823)) (node (lf 1581121) (lf 819750793317351470) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005126304) (lf 860280997248581652) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 92368641532036) (lf 3391821) (lf 882782497342357516) (lf 92368641532036)) (node (lf 57728185999399) (lf 954848888546885656) (lf 7305757431078695960632) (lf 57728185999399)) (node (lf 5033730061) (lf 981901273039798324) (lf 5033730061) (lf 5033730061)) (node (lf 16175145129) (lf 7248535588) (lf 16175145129) (lf 16175145129))) (node (node (lf 7674566190327676371080) (lf 3473791) (lf 7231970434992514236436) (lf 7674566190327676371080)) (node (lf 62126769446953) (lf 1080980466318344216) (lf 945866979670638666) (lf 62126769446953)) (node (lf 120410953392339) (lf 138552290541646) (lf 120410953392339) (lf 120410953392339)) (node (lf 2072805) (lf 1004411580500721714) (lf 2072805) (lf 2072805))) (node (node (lf 6107144219) (lf 864791194952532022) (lf 990899676335603748) (lf 6107144219)) (node (lf 35737953542169) (lf 9298113862040845713436) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733373595) (lf 882810539452432392) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105591) (lf 1004423676470984774) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 1044909887320358920) (lf 4630585349)) (node (lf 10805813393) (lf 8855220860888101011472) (lf 909830483788398640) (lf 10805813393)) (node (lf 614467) (lf 7822284274044454305838) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 909832138022010900) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3277145) (lf 7453367388276404027404) (lf 1155085)) (node (lf 128105521160329) (lf 1008898681950502936) (lf 8560199078488010473528) (lf 128105521160329)) (node (lf 1695823) (lf 8855301946572114755638) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 1004417077253636134) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 1008895936393117712) (lf 8560199058696801173524) (lf 14161240211)) (node (lf 133603213631667) (lf 8855193845887406506012) (lf 133603213631667) (lf 133603213631667)) (node (lf 46734814781461) (lf 7896161339924160348238) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023609) (lf 1004410481391730744) (lf 2023609) (lf 2023609))) (node (node (lf 51131384569877) (lf 1008911880586788928) (lf 765703199339659302) (lf 51131384569877)) (node (lf 94905178124558541550665770) (lf 8855220874082240544808) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398294557) (lf 1044940126038065160) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067553) (lf 945870277333106768) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1543577607) (lf 3408183) (lf 7674728314962298044424) (lf 1543577607)) (node (lf 88255274414891845003001860) (lf 102264245534736) (lf 111057922768944) (lf 88255274414891845003001860)) (node (lf 12027664488512300269574) (lf 12214255668) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908965) (lf 122605479493652) (lf 1908965) (lf 1908965))) (node (node (lf 5301723147) (lf 3162467) (lf 747678904554389524) (lf 5301723147)) (node (lf 12550758539) (lf 131948911951896) (lf 909830486070214716) (lf 12550758539)) (node (lf 8781650092566125265038) (lf 123157785346106) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084186161) (lf 909832139498405930) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117108525670533) (lf 117658683621400) (lf 1044926379994693668) (lf 117108525670533)) (node (lf 33538661720085) (lf 1080949679992504348) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 8265123247394833252438) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 909832140706365500) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638221) (lf 16913031292) (lf 7674674288259443916838) (lf 103914654638221)) (node (lf 9224227823600260169882) (lf 9297978760649094119464) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218715) (lf 860285394758287372) (lf 139103322218715) (lf 139103322218715)) (node (lf 3187075) (lf 1044956072647655516) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271623) (lf 3506497) (lf 7453151215494289850380) (lf 13745036271623)) (node (lf 127005875364007) (lf 138548129792016) (lf 7305793456577180106802) (lf 127005875364007)) (node (lf 50033081278475) (lf 981890277923356724) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781927) (lf 108864469516324) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854089) (lf 3482023) (lf 936830091722620948) (lf 26939175854089)) (node (lf 91277957943849737030778894) (lf 1080969471201902616) (lf 8117504248913009967172) (lf 91277957943849737030778894)) (node (lf 132506252353681) (lf 9298086860234290741312) (lf 132506252353681) (lf 132506252353681)) (node (lf 1990771) (lf 114362027737136) (lf 1990771) (lf 1990771))) (node (node (lf 14429905047) (lf 837761900606865448) (lf 936846584397053988) (lf 14429905047)) (node (lf 135802102669479) (lf 8855301932278463594524) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549291054145634328) (lf 666607518017028104) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980598973) (lf 1004418178778546244) (lf 16980598973) (lf 16980598973))) (node (node (lf 221207) (lf 783705503086870544) (lf 882798990016774186) (lf 221207)) (node (lf 16980091067) (lf 117659019165736) (lf 16980091067) (lf 16980091067)) (node (lf 794719) (lf 945832893937762316) (lf 794719) (lf 794719)) (node (lf 3195157) (lf 6936642379230459625480) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 6936723444023752441864) (lf 1335431)) (node (lf 8191210140627507527822) (lf 6715371526736136437776) (lf 1044932977064558640) (lf 8191210140627507527822)) (node (lf 96718788228421268288241696) (lf 954858784151732270) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942181) (lf 1004400583371014164) (lf 942181) (lf 942181))) (node (node (lf 2885804043) (lf 3440975) (lf 76973062094860) (lf 2885804043)) (node (lf 57727649128485) (lf 1080949679992307736) (lf 8117414170323392626744) (lf 57727649128485)) (node (lf 6241787973) (lf 981902372551442484) (lf 6241787973) (lf 6241787973)) (node (lf 7315742763) (lf 860285396503117862) (lf 7315742763) (lf 7315742763))) (node (node (lf 936836693155217544) (lf 734172510832263184) (lf 7748479269057321205780) (lf 936836693155217544)) (node (lf 11216124835161333678120) (lf 1080981565829988376) (lf 8560280156475442823248) (lf 11216124835161333678120)) (node (lf 120410953375891) (lf 131955623329876) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 1004418177570586674) (lf 2023543) (lf 2023543))) (node (node (lf 10537361547) (lf 1135007172595253302) (lf 936859778536783908) (lf 10537361547)) (node (lf 11511025036863824265240) (lf 8265123215508996046876) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029675210) (lf 891787499385962504) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 108858899685446) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 7674647250169005228040) (lf 2483200005)) (node (lf 15100813457) (lf 9664102416) (lf 103361341259824) (lf 15100813457)) (node (lf 1663171) (lf 116559910174766) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 936830092729516052) (lf 1990891) (lf 1990891))) (node (node (lf 1946263557) (lf 3473755) (lf 882782500026875916) (lf 1946263557)) (node (lf 1044936279962468488) (lf 819750793317302296) (lf 936849884811231288) (lf 1044936279962468488)) (node (lf 114912858300615) (lf 131953610063926) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 990883183862710310) (lf 16175194319) (lf 16175194319))) (node (node (lf 29139004465171) (lf 85766403489816) (lf 8117513229723985657876) (lf 29139004465171)) (node (lf 1089971177395601554) (lf 95667980976156) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12544200348022960848916) (lf 8043744299713359953998) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1908921) (lf 909832140437930040) (lf 1908921) (lf 1908921))) (node (node (lf 85837127663781805736280076) (lf 13826023502) (lf 882796790993518630) (lf 85837127663781805736280076)) (node (lf 103916399648923) (lf 11274715176) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321749) (lf 74774039224328) (lf 6510321749) (lf 6510321749)) (node (lf 8657838145) (lf 1044949475577888848) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4765048839) (lf 3277113) (lf 8560199052099731406856) (lf 4765048839)) (node (lf 30239724199943) (lf 7600923328666862616592) (lf 114356457701424) (lf 30239724199943)) (node (lf 127008023109831) (lf 864793387331960884) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 4228251684) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956871) (lf 3178857) (lf 936830091722522644) (lf 9731956871)) (node (lf 8633913991695749628042) (lf 954863182198259736) (lf 8560280145480326545468) (lf 8633913991695749628042)) (node (lf 7583965263) (lf 8265105217603160948794) (lf 7583965263) (lf 7583965263)) (node (lf 111225344864161882050265136) (lf 122607492284464) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 116558232961156) (lf 89620667072540) (lf 97859890708516) (lf 116558232961156)) (node (lf 1499191) (lf 7822239228152575868956) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 9298167937122211463254) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 105015977803836) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572181645) (lf 1135020366734786638) (lf 7674692302657953431590) (lf 121506572181645)) (node (lf 68723839311931) (lf 7822257249148155150376) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766813) (lf 1004406080392364044) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293443) (lf 122610311331932) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9739988966106397196292) (lf 3195205) (lf 828739301008506892) (lf 9739988966106397196292)) (node (lf 8486285992611741450374) (lf 8855391997673941401616) (lf 8117450195821876772914) (lf 8486285992611741450374)) (node (lf 129207314768011) (lf 13825065012) (lf 129207314768011) (lf 129207314768011)) (node (lf 1621357445551800420) (lf 111057050353700) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 82209907429028706310520840) (lf 3449251) (lf 81371108605972) (lf 82209907429028706310520840)) (node (lf 855780147877691534) (lf 14362001432) (lf 945863681135755332) (lf 855780147877691534)) (node (lf 1080987069898670224) (lf 8855392024062220468288) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023667) (lf 120959097602096) (lf 2023667) (lf 2023667))) (node (node (lf 1677910025) (lf 1008898686447255592) (lf 936849882931986468) (lf 1677910025)) (node (lf 9076653869361651925158) (lf 117658213859356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 122604673597448) (lf 1794139) (lf 1794139)) (node (lf 1153060609606779068) (lf 1044942878508122180) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 778255) (lf 9663873040) (lf 1044928579018031146) (lf 778255)) (node (lf 139101174472861) (lf 138549740404776) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843423) (lf 1004423672578670604) (lf 1843423) (lf 1843423)) (node (lf 3408153) (lf 8117233999950018412552) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 846751500763168776) (lf 286725)) (node (lf 1564833) (lf 6420169578360718196752) (lf 7674674290458467172394) (lf 1564833)) (node (lf 516155) (lf 9298113868637915480104) (lf 516155) (lf 516155)) (node (lf 6510321745) (lf 76973062479884) (lf 6510321745) (lf 6510321745))) (node (node (lf 92918464454791) (lf 3211591) (lf 1044912086343516172) (lf 92918464454791)) (node (lf 31338833174565) (lf 756690501989793816) (lf 8117477217419641045042) (lf 31338833174565)) (node (lf 8634058124478159274122) (lf 16107044916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1621357445551783976) (lf 115455096930340) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 114908697059469) (lf 3416479) (lf 6936804515414115024916) (lf 114908697059469)) (node (lf 35737416622121) (lf 954876376337989656) (lf 909835983628353606) (lf 35737416622121)) (node (lf 63228026200147) (lf 8855446067257749012544) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880243) (lf 860288695843356722) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825410069) (lf 1008901984982138926) (lf 909830483788398628) (lf 3825410069)) (node (lf 35737953558581) (lf 7822347314543632957468) (lf 35737953558581) (lf 35737953558581)) (node (lf 104575551798932480008470554) (lf 122604673695752) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1007735) (lf 122608700719172) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335443) (lf 3162407) (lf 828737101985349640) (lf 1335443)) (node (lf 6509830173) (lf 8855193839290336739344) (lf 909828284765110320) (lf 6509830173)) (node (lf 869299194305118368) (lf 7822239238048180518958) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942115) (lf 1004406080929234964) (lf 942115) (lf 942115))) (node (node (lf 11476770955) (lf 3195219) (lf 7231952416195958210572) (lf 11476770955)) (node (lf 57728186064937) (lf 837761893560287256) (lf 7748515317645549535288) (lf 57728186064937)) (node (lf 7315529741) (lf 1080987063388209204) (lf 7315529741) (lf 7315529741)) (node (lf 16846250155) (lf 1004406082137194534) (lf 16846250155) (lf 16846250155))) (node (node (lf 10134659219) (lf 864780748316999696) (lf 7674728321559367811092) (lf 10134659219)) (node (lf 63225610018867) (lf 6715371533333206204444) (lf 63225610018867) (lf 63225610018867)) (node (lf 8929206032956583854226) (lf 138552827412566) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023607) (lf 105015306715186) (lf 2023607) (lf 2023607))) (node (node (lf 12550627467) (lf 12885426211) (lf 1044949469739221028) (lf 12550627467)) (node (lf 12953526441) (lf 783718697629237288) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 936823495659749384) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 990902975072010314) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 7674674271766769500168) (lf 13221568645)) (node (lf 417827) (lf 1080943082922737680) (lf 107759387836464) (lf 417827)) (node (lf 116561454579844) (lf 8855364992568851546158) (lf 116561454579844) (lf 116561454579844)) (node (lf 8929278100447367282850) (lf 990873288258060308) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731940485) (lf 3375457) (lf 8560199054298754662412) (lf 9731940485)) (node (lf 10994736881380318601250) (lf 102258474123288) (lf 8117450201319434911804) (lf 10994736881380318601250)) (node (lf 131405532717255) (lf 7822284280641524072506) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 122606687453222) (lf 16040911023) (lf 16040911023))) (node (node (lf 83417800140907063963435012) (lf 100066497314840) (lf 801731996492808228) (lf 83417800140907063963435012)) (node (lf 31339638579221) (lf 837755296490618908) (lf 31339638579221) (lf 31339638579221)) (node (lf 117112149942421) (lf 8265105231896812109908) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615675) (lf 1044936275599810616) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230805) (lf 15033720928) (lf 1044926379994775590) (lf 121506572230805)) (node (lf 138001260109995) (lf 1134999473396023336) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 105012755988492) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105585) (lf 122609506025552) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 8560280116893024223240) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 9298023783451228373008) (lf 127550597431344) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 1008908577555300404) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 105015708942372) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222791) (lf 3178861) (lf 6936741465019331723284) (lf 11745222791)) (node (lf 12617859212) (lf 954865381221548056) (lf 8560181070686570725444) (lf 12617859212)) (node (lf 7584096337) (lf 117660629778496) (lf 7584096337) (lf 7584096337)) (node (lf 141303419314385) (lf 122608700391472) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5838675991) (lf 963877533110681628) (lf 111055640854564) (lf 5838675991)) (node (lf 93694038668630720082395158) (lf 8264979100320919928860) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553853078) (lf 107764958093380) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68726792364093) (lf 909834889686761540) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939732) (lf 1080981569252753494) (lf 882796793678037030) (lf 8117414157133615939732)) (node (lf 68723839311925) (lf 7822284270745919422504) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135030266232520916) (lf 891789698409218060) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326217) (lf 630578717843881992) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 945830694041714696) (lf 1106053)) (node (lf 1564827) (lf 7600761199080276983824) (lf 828760191729549360) (lf 1564827)) (node (lf 1564859) (lf 8855446054063609479208) (lf 1564859) (lf 1564859)) (node (lf 1153045214564942032) (lf 122605478903828) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 756683911430455428) (lf 3342663) (lf 8560036924712169029644) (lf 756683911430455428)) (node (lf 26940786663433) (lf 837755296490422296) (lf 936846586276347954) (lf 26940786663433)) (node (lf 5436432397) (lf 981897974504865844) (lf 5436432397) (lf 5436432397)) (node (lf 16175145189) (lf 127556167467044) (lf 16175145189) (lf 16175145189))) (node (node (lf 114909770817677) (lf 3539325) (lf 7748461254658811691028) (lf 114909770817677)) (node (lf 62126769446959) (lf 963886874261880856) (lf 8117504252211544850506) (lf 62126769446959)) (node (lf 102158438002440724053245970) (lf 119860592590926) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2072819) (lf 882810542271004722) (lf 2072819) (lf 2072819))) (node (node (lf 1946378259) (lf 113260637044788) (lf 103361341259812) (lf 1946378259)) (node (lf 35737953558553) (lf 8043735265026314502172) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139091) (lf 828737104602660872) (lf 138003542139091) (lf 138003542139091)) (node (lf 909407) (lf 1004417079401119814) (lf 909407) (lf 909407)))) (node (node (node (lf 872488965) (lf 3424553) (lf 936823494652854280) (lf 872488965)) (node (lf 4362346513) (lf 7084333429808762830864) (lf 1044936275599491120) (lf 4362346513)) (node (lf 1153027620231119008) (lf 8855274920576303972398) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990885) (lf 891817739512496148) (lf 1990885) (lf 1990885))) (node (node (lf 11476885643) (lf 3424597) (lf 8117396131735627300876) (lf 11476885643)) (node (lf 101716168335497) (lf 954855485616750616) (lf 891813888537444408) (lf 101716168335497)) (node (lf 7315628045) (lf 105565330604086) (lf 7315628045) (lf 7315628045)) (node (lf 13429788193594314408036) (lf 1004411579695415334) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12013723795) (lf 954852740864573456) (lf 882786898073387028) (lf 12013723795)) (node (lf 92487031301390908245950482) (lf 7822176177757792567324) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5704933445) (lf 131956428636256) (lf 5704933445) (lf 5704933445)) (node (lf 16577781943) (lf 1004406083345154104) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 954868679756505152) (lf 1044956066809085988) (lf 1286173)) (node (lf 32439015923739) (lf 95668786282536) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555816989) (lf 990896930509520904) (lf 53332555816989) (lf 53332555816989)) (node (lf 1827007) (lf 111063493083210) (lf 1827007) (lf 1827007)))) (node (node (node (lf 882786900221427845) (lf 3309875) (lf 7674692286165279014920) (lf 882786900221427845)) (node (lf 10773132748219717271556) (lf 7822239221555506102288) (lf 936859778536783920) (lf 10773132748219717271556)) (node (lf 1630279) (lf 9298167915131978907694) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1044957719029415956) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3490145) (lf 936825695555420172) (lf 1171471)) (node (lf 12550791339) (lf 116553870114840) (lf 7674755365147364638780) (lf 12550791339)) (node (lf 8781650092566125297862) (lf 8855301948771138011194) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 882810541734133802) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980840616371454885892) (lf 286744) (lf 909818389160312868) (lf 83418980840616371454885892)) (node (lf 33538930286629) (lf 954848888547082268) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832803989) (lf 8855446078252865290324) (lf 14832803989) (lf 14832803989)) (node (lf 16980599019) (lf 882808887433527356) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521223348365) (lf 16912449571) (lf 801732000385220646) (lf 88521223348365)) (node (lf 9224227824150620029098) (lf 7822239234749645635624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369885) (lf 1004393985764278284) (lf 8389369885) (lf 8389369885)) (node (lf 17248952513) (lf 1044957723190165586) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 6789068428839538032652) (lf 13356032135)) (node (lf 100616656707719) (lf 119856431841296) (lf 8117396152626348228658) (lf 100616656707719)) (node (lf 7181295691) (lf 927847081589604404) (lf 7181295691) (lf 7181295691)) (node (lf 16040911047) (lf 107764957872164) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 3375473) (lf 882786895388868628) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 963875879145439256) (lf 8560199085085080240196) (lf 91277957943850287122169894)) (node (lf 132506252353743) (lf 138551351017536) (lf 132506252353743) (lf 132506252353743)) (node (lf 140753663541456) (lf 111063492804656) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14429642899) (lf 783718705078321192) (lf 127550328537124) (lf 14429642899)) (node (lf 101717107957927) (lf 7822284264148849655836) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510272537) (lf 630578720997998600) (lf 6510272537) (lf 6510272537)) (node (lf 14020088513050138345532) (lf 936856481008582724) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 270363) (lf 1135039058432458864) (lf 8560226090190170095654) (lf 270363)) (node (lf 12953559227) (lf 9298023796645367906344) (lf 12953559227) (lf 12953559227)) (node (lf 1135028616763703452) (lf 1004413776973873164) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3457297) (lf 6124985639985762959368) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 747672308155727880) (lf 1597573)) (node (lf 1826967) (lf 9297861653864642740240) (lf 936846584397054000) (lf 1826967)) (node (lf 35738222010417) (lf 837765192095268910) (lf 35738222010417) (lf 35738222010417)) (node (lf 1153045214564843680) (lf 105013292957716) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1138699) (lf 3490125) (lf 909804095509233676) (lf 1138699)) (node (lf 57727112241161) (lf 963856087935844376) (lf 7453331383668640809016) (lf 57727112241161)) (node (lf 7315628107) (lf 1008922871206674484) (lf 7315628107) (lf 7315628107)) (node (lf 1080992019110461608) (lf 14966161444) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 936828446616682632) (lf 3506559) (lf 7305757411287486660628) (lf 936828446616682632)) (node (lf 62125695639569) (lf 1135023662652096536) (lf 8560280153176907939914) (lf 62125695639569)) (node (lf 133605092925651) (lf 117661971955796) (lf 133605092925651) (lf 133605092925651)) (node (lf 2072789) (lf 909832140035276850) (lf 2072789) (lf 2072789))) (node (node (lf 3959644179) (lf 927841589735833654) (lf 1044942872669356068) (lf 3959644179)) (node (lf 31339638497305) (lf 8043744272225569259548) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003542139035) (lf 882780300131205128) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105583) (lf 1044943978019749958) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 74774038839304) (lf 1409392645)) (node (lf 12953329821) (lf 819734300642934800) (lf 936852081955274800) (lf 12953329821)) (node (lf 680003) (lf 8265006131814288850990) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 909808494965243924) (lf 1990887) (lf 1990887))) (node (node (lf 15944059559947) (lf 3293529) (lf 7674728317161321299980) (lf 15944059559947)) (node (lf 101166412513416) (lf 1080956277062172696) (lf 909828287046959160) (lf 101166412513416)) (node (lf 44535523139655) (lf 9298023804341949300790) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 945860936248999974) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 1080953530431176720) (lf 909808495837659156) (lf 14161436819)) (node (lf 133603213598867) (lf 9297915703657241051164) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241820741) (lf 8265096221399022469198) (lf 6241820741) (lf 6241820741)) (node (lf 16577798329) (lf 891817741928415288) (lf 16577798329) (lf 16577798329))) (node (node (lf 85835946946058649289785356) (lf 1080969474624847936) (lf 801731996492890150) (lf 85835946946058649289785356)) (node (lf 94905178124558541550665754) (lf 819747494782468136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369947) (lf 1044909887320743944) (lf 8389369947) (lf 8389369947)) (node (lf 8658067521) (lf 990906280049344592) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 7748515291257270468616) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 7822257235954015617040) (lf 945870276460675120) (lf 10773348927598900822020)) (node (lf 12027736546106338197510) (lf 954863182198259764) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241477) (lf 105014500835364) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301723143) (lf 3195235) (lf 81367081975828) (lf 5301723143)) (node (lf 15772115115) (lf 138546787024920) (lf 8117504244514963456060) (lf 15772115115)) (node (lf 8781650092016033906830) (lf 131953878499386) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722499121) (lf 990896932791222314) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 85771907383428) (lf 117660831105048) (lf 91266713174052) (lf 85771907383428)) (node (lf 11363464596172608782372) (lf 1134992876326256668) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5839151175) (lf 8855419057754612645974) (lf 5839151175) (lf 5839151175)) (node (lf 16846315707) (lf 1004418178241675324) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682637) (lf 981897979403911246) (lf 8117396146029278461990) (lf 121506840682637)) (node (lf 1548349) (lf 7084387486198430908456) (lf 1548349) (lf 1548349)) (node (lf 123709890977949) (lf 1004400582834143244) (lf 123709890977949) (lf 123709890977949)) (node (lf 3195139) (lf 1044956066809110620) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13745036271621) (lf 3522881) (lf 8117234002149041668108) (lf 13745036271621)) (node (lf 127005875298439) (lf 7822347307946563190800) (lf 7453367409167124955186) (lf 127005875298439)) (node (lf 99740291233317385788735498) (lf 1008911876090232884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 108858027065380) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175837705) (lf 3506545) (lf 945837291111579668) (lf 26939175837705)) (node (lf 96218744414351) (lf 1135012667535654936) (lf 8560226106682844512324) (lf 96218744414351)) (node (lf 131956429430990) (lf 7896161332227578953792) (lf 131956429430990) (lf 131956429430990)) (node (lf 7986896979) (lf 114355585286192) (lf 7986896979) (lf 7986896979))) (node (node (lf 963870385950048390) (lf 864783498371137576) (lf 97863783039012) (lf 963870385950048390)) (node (lf 100617327796375) (lf 9298023790048298139676) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054145634328) (lf 1004384089891045384) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17249050845) (lf 990899682979577924) (lf 17249050845) (lf 17249050845))) (node (node (lf 221199) (lf 79168327057424) (lf 909820588183650346) (lf 221199)) (node (lf 139100906021021) (lf 119858042454056) (lf 139100906021021) (lf 139100906021021)) (node (lf 778331) (lf 1004418175020449804) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 7231790284410349322248) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 7674593206973476683784) (lf 1597575)) (node (lf 1318945) (lf 7084306408210998558736) (lf 97863783039024) (lf 1318945)) (node (lf 96718788228421268288176160) (lf 1008901980485484590) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 876647) (lf 860288693830090772) (lf 876647) (lf 876647))) (node (node (lf 2885902347) (lf 3457359) (lf 6789203536828359393292) (lf 2885902347)) (node (lf 31338833158153) (lf 1134992876326060056) (lf 846777892263657528) (lf 31338833158153)) (node (lf 7315529797) (lf 1008923970718318644) (lf 7315529797) (lf 7315529797)) (node (lf 7181262891) (lf 1004400584578973734) (lf 7181262891) (lf 7181262891))) (node (node (lf 1204243) (lf 756694357259911184) (lf 8117414150532183326740) (lf 1204243)) (node (lf 11216124826914795094032) (lf 1080987063388209176) (lf 990906274479308880) (lf 11216124826914795094032)) (node (lf 133605092909203) (lf 138552693194836) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896951) (lf 990896933328093234) (lf 7986896951) (lf 7986896951))) (node (node (lf 12550643867) (lf 864793393975787578) (lf 990902974870536228) (lf 12550643867)) (node (lf 11511056563710483300376) (lf 8855419025868775440412) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 8191345281055680184474) (lf 1004411577682149384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 122608834936902) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 8117369107938839773192) (lf 4630683653)) (node (lf 15101075617) (lf 927820693310439440) (lf 909834881834975280) (lf 15101075617)) (node (lf 1728707) (lf 119858445107246) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 945860935041040404) (lf 1925315) (lf 1925315))) (node (node (lf 86321394720907) (lf 3490139) (lf 7453376395475658784780) (lf 86321394720907)) (node (lf 127555698237576) (lf 864786790262095896) (lf 990893080339775544) (lf 127555698237576)) (node (lf 131405666967755) (lf 138550679928886) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194287) (lf 1004423674323501094) (lf 16175194287) (lf 16175194287))) (node (node (lf 29139004497941) (lf 92369915805720) (lf 945837292856688660) (lf 29139004497941)) (node (lf 1089973376418857106) (lf 7822203199355556839452) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330785989) (lf 8265105228598277226574) (lf 121510330785989) (lf 121510330785989)) (node (lf 17248886969) (lf 936853738202202168) (lf 17248886969) (lf 17248886969))) (node (node (lf 85837127663780156267462668) (lf 14228676692) (lf 891803990382477350) (lf 85837127663780156267462668)) (node (lf 138001394393267) (lf 954855485616848936) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057749) (lf 122604674187272) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105597) (lf 1044949469739343952) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 909801898767892488) (lf 9597689991)) (node (lf 56628540203047) (lf 7822284257551779889168) (lf 1044950569250865200) (lf 56628540203047)) (node (lf 118211393151111) (lf 12482723892) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 12818186276) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745239183) (lf 3211625) (lf 1044916484390027284) (lf 11745239183)) (node (lf 12684976269) (lf 1008906378532012056) (lf 990895279363031100) (lf 12684976269)) (node (lf 5436465169) (lf 9298167921729048674362) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 105015708942384) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 954848892909928580) (lf 864780749122306076) (lf 101158828245028) (lf 954848892909928580)) (node (lf 31339772796967) (lf 7084387479601361141788) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 9298167939321234718810) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 103361341546556) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730837) (lf 963886881576763476) (lf 8560136018197622521894) (lf 121508719730837)) (node (lf 33539064504349) (lf 8043618178033072422952) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218709) (lf 882810539720867852) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326211) (lf 127556167499880) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740061023700435124228) (lf 3260741) (lf 882782497342259212) (lf 9740061023700435124228)) (node (lf 8486322021408760414342) (lf 9298113855443775946768) (lf 8560172053591711318066) (lf 8486322021408760414342)) (node (lf 1053962173398212802) (lf 14227767348) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282160193960349040680) (lf 122609103093796) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 6936777493816350752788) (lf 82209907429036952849072140)) (node (lf 1071961176664260774) (lf 14630469656) (lf 8560280149878373056580) (lf 1071961176664260774)) (node (lf 1080987069898670224) (lf 9298113881832055013440) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056435) (lf 122610311200816) (lf 2056435) (lf 2056435))) (node (node (lf 18143619751945) (lf 1080956280485314600) (lf 945857082320945188) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 119857237147676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 1004393985495842824) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 1044942872669577284) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 954842291477086224) (lf 6789203553321033809962) (lf 86441664369572614215221262)) (node (lf 16980091037) (lf 8265069178910537269288) (lf 16980091037) (lf 16980091037)) (node (lf 1827035) (lf 1044940126306500620) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 8559955857719852957704) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p38175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d9e12493669063013441854698236019c13e5467a1ae51960c290028fff23f43ff430184f209fc3388300a8c704b40af546185fa039c06f808a902320440ff545f807e110aa2ec835088520be47e882e90af23f442b545b80ce0872a2cc6bf0dd5515e03c9026a8ab01bc33b8468a8a7039c071802a888710c422154518bbe184aa17d451285e2aac1c78bcaa85f0e64a17545195d232bc1c88be28a4b10fc292544f8826037c0b0544d844a0f6c0c981ba901b21e4406458983321d2c2828588a8971d4c1e7444b808e112aa24c6bb0d72191aa23c431007e053441a84428a4b1c342925445833a030c0f14525826e1492a21c43d0d52191a1e8c40f07a120ee435883aa88304b4293543fa87250f6031827ea87717fc3008520a87319d433887b0a86f0b3c1e7432f848e0cbaa1ac43f025a1492a19c75307a14ed63e093b4a86310fc292542f95b60e34574542d8cba016434180812857238c3f2c8c50fc950a6124866d04f5509e06882f287a7103c1e95425881e1d4c1e954238bc61402a10c23501920462181c4130605507e2068237084d50763258682a8370bfca0cc6c70d86191aa0ac5570af110be3e8842ea18b4314a0a90b90926434aa0ad0c5282a124485e54178c96110aa0ac497218b432486284a92169504e8758185204d50463ce87930e81503e20786ff0e060f52a06c499092a4c029a1c40f0dfe1c0c1e748d9848a02841654881918a220241ed37502991fe646287f8906b220c3fdc86b0ff520ae31a86370ebd1fbe33b93428e3f05140dd442b881a1f4411f842a82d313b411887b90bea1ad420580d10756231c466891311ea203c41e89110fde23cca0482f301fe040436f86e10582197c02b8099005e1a7432482cb107220d446288fb0fba2364415800d0c52099c0b4871f03fe1e440c6874307a5502e3e8823f0859502635a840b0622034417848f18f661d1435685b70eda1b7c482890711e1501e06f811887fb0ff4a02c7c50859500e3db841ca80317d43dc84ed0c114ffe11d842ca6530324061932900ce00aa9fec00710354fee3a687bf0f614fe621d86030c0211a29fbc23d27ad185e3e88616a7eb1cdc39f87b090930b441698484823b23fc4244117823a081408b53f3830a43ba9f8c30b062a28ba30bc5fd047e185a08ac0e102294fbe09b852886d710241b553ed8fc221f29f5c43b00d203ac23453e986de4d0a9f3c0a909014f960d0819d09014f8e300934b0056066c10e53e190da4f7e489883ca7bb081c10c8114a7b717d430481b927b32324402c90710091d363a7874d0c8d4f5e06f811aa7ab45a48e08289205d4f4e35086ca84fb092413e53d18152120a9a1c24926854f2692e8493249d433e20687cb074610ba860d0c125f24f2497450c1a182125424990cea1834c4c25690c0a0b74154832849320b54f3e206842ea79b07dc07f53cb832a162a9e4c49b092642da9e3c6b506161b82269c60301d6134a9e2c0a909094f0e9e192f90956433a9e1c4a9095e42da9e0d0cb263e12b497a53bb8bea08cc9dd8609277f21d4467c8d1119d4ef611d811aa77708cc21053b98e9606641db53b7881e1d6c9dac6b90f614ece2fe85e10c254ec62ff840f0eba1ec2224c04d08914ebe386813706794eb606f93ab8476044a0f6c6fd0e46191a0f5c1eb040207b29d4c64d04a94e9e332805d08b14e9614493a384a64e8603f939f903a1f8648087e0a73b1afc377539b8092055a9ccc10d01994e5e095939580924e4e0ed8156a7231d4c3d8538f8546094a9c6c7d510f54e2e14e8252a713090401c825691d323ec47453878572024a9c2c73102ea0dfa9c1c6cd09f54e0600c801101194dfe012801108914df60ee8158a6f71c2c3ae833ea6f31cc40ba8564a6ef053c9bac8210fef23b43fb537383fe22ec4838810a6e31ccc39c87b0a6df012c224536d8d7a1bba9b5c20504060c0c3d2838082c31afc181415b8ea2168204ac1610026056a049c095001e024a9b4c5fd0c2d4d9621e9364a6cf19b4158837300d609fa379d36102ad1bb637687970de54d9635480b309054d8e32386cb0dfe1ec29b0c129024e0872269c6c909a54d7e2098300a6b3180c36484d6a653070c0e780c3043a049c12480cd0056070c0e79328a67701b401548df849a4cea448c60309a52236462888c910b23fc44847d58faa2212418c43926b1001e47f88308007001c001869d059122a624b92428fb71f6c45448878cba115a3ecc7d911bd21363ed884c90971f64443482990522404425535d920220a29acc65926b14d6e21c865708914d662a8844a85fb104c17e5357887211229aac829120220ca413c8ff104d4d4e32f8682a6a3040c9a7c8cd269b23d43f7534b82de05cc015534982e205b4015442d881a10b29a3c751034216829a2c0d1061a04029a1c06f04fd107e202841ea683021c044802aa67f1b6436b92c0a67b12a4830533b82561c0c19e5339a6724adc25692a2a673126c24a92ac803f092400f863905014cde102820d03d1094e1208252a66b092431b833505014cb6996933506860d3c8ba5335a4e20d148c452e1a5c21b5c368923aa5c348f436c92e0a6674cbc998cd2f09d229ca997c4e709ba3442996d26d22fa0d2494c532b80ce4ca6035821ca64f012c22653258092057a89ec52f0a6e44f2991c2330839) (ReplayFast.packedGroup 6 0x4020b4c31102d153de16794f5a9821e7c1e954f38e8e0ee2a78c7b729df107c3b694ed91da21baa75c0e1284153a60258446a97f1eeca5f54e7904a220aa72d3df0fd1538e2ea86128e971d2c236858aa9c30b4c35554df8112031c08b54dda6920e02a6dc0d90975536626c860ea9af1d742d254d5831e06eaa69c0c7018200aaa68c7470b8e1ed4a67c8c911da1daaa66c4ed06325242a47c6b3291d532e18680d1298d532602480cca98f107ca4d80fea98b1d5c0d1833707a9530e06f94c1859e4d7aa5fd49f11f21b7aa53c6ad0f66173c0ca874508da1db4a53858aa97b201440854bb8eda243e406890ea97306643a583b8a8e706f4a3980fea96f0b7417254b581be5082a59c06304f950fea1f8608a79b4f340de54b18cda09f22f1c2390bc61852a57c23926d152b60d085a2a95719dc23354a9832a16ec3a2858aa94f21ac48654a583f6062aa51c1ab0eba168a371c14103751b7637187830db952861138608a93f0894a4ec7bb083d526e3f88874a933037c9af54978bc65202a4ac7bd083d524e06f947aa9231ef420f93bfa77e1822a47c0d30971523647986e0a917490c250909aa913127c84a5487837a4f6430448f990ee23e2a42c23d0c251ff640287fca90708f49b44801900221d2a40c2390c2551fe30488cf11ed51f644c87e8a8f71afc9af54798d924d7aa3bc6b705e551d632b8444a8e74d3440454518fb621faa1fc76d286f23b44645427852e45ba217c40d085d506e11b93cea82f017c030821ca6a313b49a8940091af07fc46b540d81fe1b7c3f988f8a807006404553f18e8a23ea9edc0d302014f2e07182fca78723cc36f53c18d7e0bfa433c86711a54eee09b870d067d4ed6007801b02bd4ea605a811682d3103c0b4532980924ca2180c24906014e96209941aa7170924a1f536b844e4f6a9a2c03327494c8e20293ba92334f0c9e049178bfa51422c4c5f70b11245624d940c922700d4a0b49118e9e4ed2483c40b284d2416209943692030c5c9f848ff880a500a47ec7cf0ddd212621e884891f717dc9e548f5840e4daa443c433110d234612093a8918b19349c5432d848e0cb2127c241049d1086202842085e3102c17842c7848a0b1a165c24505950b3612282cc859309141644477886a11da45fc22f268918262fa860888a710cc2294459886611621b6c40906d9099e121826684c7090c131426584860992130c24304c10bce20582f286d310241b4436788120d9a1dac40707690bd620582f485df102c177425584820952128c24104a1095e12082568663091c1984879880a4c8a20ec4050839106e202841a8833101420c450f886e143a22ac43308a9115e219845688b710cc22d450b886e142a289c4370a25143621b850c8b0f17dc2c3458b8bee162a25cc5fb097116162fb8584902721e4409487790f221da433c87910cd216e43c885a8fe721e43f941ff91a207fa405c8d11015225e468889691432344450486b91a222fa3f8c8d10fe120064688800801b21ac006482590d620923f3c86b0fcd1f7646287dc916f231445b48ab918a22aa479c8f511e5227e47a889e907f23d441f48af91fa22ba428c8fd10a123b648389049177241c45d4895920e2252430c90710c1235648988d48fbf244c3ef48b9922622e244cc9131131217e489885e90a7244c42948c391da230a45ac8ed116921a6476886890bb23b442e489391f6224a423c8fb108d22ce48088b2908b2404422481991fe20623e9c8ff0fa5229647f88a48f2324543c848db92321e4246bc9170f21235648887908c53235c314481991aa18a240bc8db0c5107fe40b81fe902b20540ff4813903207fa407c81303fd1f7e40781fe801b1f7c00647dd8fba00323ebc7d700191f4e3e9800ca8e3089c2fa86091192241c48287470ed551be026854d08990ece20383b2876f101c1db43b9880e0ee225dc5fb0975144621b8510a27b14ec89e544b881e512a225c4390895056e2ff815a885f08fc217543d849250f2993c439264d510e1259442a867103ca195441887e51029f4c67727d15006118940091b31a7c46c546d8476501a9f2c43d27c94f9e21e93e6a7df1c349f753c5887a4f129d9c23927654dee126937aa773101c9dc53d1887a4f429d3c433274d112621c8448a6df10e49b74161882605829a3c5dd268d0bfe20982fe860b104c18244d78c06135a2cec5ff0b39111e21c8446889b10e4226444588721112243c43d090d120621e848088ff10f423f44d18c061342267c603099d135630184d486fb10441be438188220e021c1c4110705148621f852087ab103c1ea43cf881e0f3a1e6c40f079909fe124827e84f7092413d428184920a0219cc24d06710cf6126833c8a5310fc2944523887e148a13cc24904f1119e21d84668ad318042b445678c02159a2b2c6010ac90dee208837a86ff10441bf4341849a0d0219dc24d06750cfe126833e85bb092c16e4469887611a2232c43b08c9118621d846088c710ec2314483887a120a242c43d0909149e21f85268ac318042b045638c02158a214c40d0851109e20684268c2717f430945a58bfe16922d0c5ff0b41167e2ff859e8b4717fc2d146118bfa1842307c5fd0c1d18562fe8614a8ab10eca2a543b887e50ea1fec23707f94de63009378a75f09349d7538588224e12a35c04b26b5)) (q (ReplayFast.packedGroup 6 0x591e01e8353030658bab22c6570891590e046964180320332b1fc189010151be32b946eac7b12f49b2563ba9ce095ab1ac65d08a53b062c693c49d7701942334eb78cb2152c9934eb1881e104409b870d06813aa632b96129caf23a43574dcd9b9a395a752cc79061a3082635c3db18d53a762a78e9983ba0252708c02102b93736b018e9d1d320d341a48e111d4a3734750c40f081a581c04a4dcd83be076c75d8dcd095620c47544e999d421cf474c82831d821934b1a8ea9008223444118881088614ac29d852f0a6e384475b8ebb025a1c04a20858d1d6212546e6963983ba4c92b1bcb49168e0f745ab56359d320aecb19c0472c6319649ab562f829a4dd4468562d8cb21112b15c65d00b21162b14c03d2c4f05349ba8254ac4b1e6c3d48740ac471974a0e56218cd6119ab0fc6fb024a143ab04cc1b061e321a750d6091d415876022961b8a925866096815cac2f14ec0a6561595a216b456b560988221034b02cc5515960e3c6364e99881e104474c96011d393a6672b8411081a58142089609081a314c5db84131d323052b09c04726ad5826208840d07525822b08c6570895583e3809440ac1358242068ea12c1b58341c6839115915836551838f1775582e208840d0751582672b96031d3a10442069605868a5812b03c717080158161d48ea09d330c1c74c5603881e1044b00c703067557fe20884132bfb018c13c55898d6a5622a9bc4ef2a6d57ee1f388feabf3101c3a388d4abef57dc63683dd18bd57de1f083e7198557d61ee816b0e420c941c3836b11fe214c43654c78f7608bc18c94c68a3f18dc232851eabe7092c12482fe8a3f147c2b455f18f8e1a5437555178e16545aaf7c7470ed9557e01594532abd57b601e824eabd702ec11181bcabd319649b755e7a6be0c0c169826d0c8d57963ca856689eb08f427a9536aa330364a8c55e38f2a1e9437554cf8b5a1d143da822729f60faca6755e1a73e095299dc21d2b624ceaaefc1ab0eba1682aeec0db01ba00aaaedc5e129371f24a404191a936108205cc0b9032206f2aecc1932baf1d1c1db542587ea5092aeac72f0705574e3e495d189f64da2ae7c3f908595736390816b06d9572e11d95bd874e56f2ae4c85710c5571e11094bb8b9e52eaae2c825102d570e933906b053646caae0c29f22dd56fe3298442a86f50dc3b855bd8f964f3aa5dc3e3297556eeadd95bd23060a6c91755bd85520a8c8af55bba04e412c14e9004ab734d2c2b355b78b7616d46a855b589c22e0aad9c1750ad14c663a2943ea5db431448a92ed095a4c62ad8c13502620872ad7c5c30b8a16ac5d055ad808e0242ad5c5150ac156a62e185c5153d569e2e185c50b7a2e52ad2c22b07ce1edc1ca841cab47175c30a552ba66a54aaad0c6c901d61352ab7c16b2add567e0e89360ab3b2184437549584665252acdc4db09d229a2accc19f2865502611794090f764f7c43684208e3f06542da871ea787173c35687b3044e139ca7d93c3287d54e611187b3017654e29e6c2230fe2202c9e65523844613b43dc85c12a454d3e9a780feaa63067ca9848498d9251e40758303109209ac136846709ad565e0b5872103fe21641b5481581ce09cc181480f902a03fa07ac5150ac903ce0c98407044603d40db80f301ee203c3ff818a81eb201c40187ff0fbe03d40c55583ab06069419c55718d9255c2acac2fd04260e0aac1d3af2b060ceaac9c7d10c2556461fc940aab1f07d40c5558d827e08840dd558b844e139ca7d558986221b7aac3d563037556161f7940aab071c2c2d05581808a0232abfc16d06f555f619293b8aaf70c941db485b82d6216aabcc12b067155de0ba856690b717e42038721064a0dac42d88daa87f1ed4a1f5575a8a60c0aab9c43f087a167aab8c0eb060555be390836aaadb231c304556b8036055aab4c8131145559e0d2821caacb0834448555b87424f3c3ca87972ab5558e4058864a977064c3a394bb03794f0e466878927855586487876aa8e3171ca38528d8da64a32aafc2d126bd55763ec8628aab309a417f82fd0f4a5562aadc269060655661098380aaaf14549bc555584b60e248dc54f987de53e2aa9c2cf28f303aca3c54d58596015c3ee8838827b04f4a6a55518f461df2aa7c2d707a5553602294170055552e106811aaa93011c2235547900a06f20f4c1a10bae07a2a48c23329215516095815ca7934f24920553385aa54caa80d5010971550e45d88c8aa83107ca9fc1bd2a7b202c43a553b81a603faa73d4e7088554e635695068bc71f0c2f155378f9a4da2a7cd4f9059e10b4100820529e954d63cf94c0aa670ccc01554978f9e4ffa0cec7c3292d066e0cd819d268154c61679424aa5f0b04a79c19329e554b60cd819d005553ce1f194f2a80b08eca02552b86ee0cf240ad34d102954a645d889aaa4f066c0a981e6aa4b1e543ce877caa474f1ca005521859e0b82a8fc495248d547639487b0aa3711b4a8cc6b70971545e38387b0aa2b1f3c21655138d6e0bc2a88c6832a1f1f6440e54f7833e53daa86c0650119542e35382dcaa131d442ea877caa0f034435a940caa0b064c1ed81bcaa070fa43db841eaa0351f407f54ff844653f6a7d94d187c65342a7dc5c70f6a1822a7cc2cf0f261e5c1e9820d29814f1e46688f3269a231c9ef831701a21ad49e38907052e) (q (ReplayFast.packedGroup 6 0x296a6c4cda102ad238e20884130cda0a0400d8051001e50a414182b30ca6238c1a783451b5e3c2c6c48edb02ae076cb288dd491c7194c208841328520a0c12a882311021044209866d0502006c00788e302b939d66b98dd30822104ca1482830566592c7b08e6f1b2a00cc46f8f0f068a3e5c1274d739ba61044209866d05020144a148283056635cc7378d951c5200cc0c18353010238be3f0881d049d35ce208841328520acc336828100360144141964b1cea194c0208eb11ae638bc7a182551f2f208c3f28ec983123b227a1c3451b5e3862758c0410ca60d4c12a88230ff21f9429d8187029a048475880811b113ac62078411067139d6208841328520acc141964b1cea35e4705803503063b243f187f71d62585c1a38daf1cc53ac609081231cc63ac47424f3783ba0332792ce5f01ee371a789c0411df3539c1294ed5806a110c9f6807e8c5301043144dd38822104c336828100320144007942905060ac4159964b1cce3cc46c686530082094c41187e500fe374c07780cd0822104ca1482b10566363473380410506592c329825310461f9444084431ba63b540ee85371e853b56208841328520ac41598d8d1cce0104329866d050201441418e1f1daa208c12a834d1b5e3c1a6e9cf371dbe376402c8dd29ddf1f94764401f848a007c774cee90c9a192c7374ee99efa194c747401f848a007c6e64c3586320c4461a4ecb8b1a14825dbd60d176d3b2602c80809bff58246364dd381ee01fa6ddc40f075a317a6dac701025a1524a184da183be076c74584ab1b8d238e29584428d9f003c00d815c8c53539c12a401f803e18a4b2584110826238c6d08daf1cc63c9c02086cf04f20a0c12982830cba20743ec86810da63b6a367c04100c6362415186cf04a536be2078411082636a619d83390c6e006c14048e3881e10444714da1881e1044b008f0e91c758047894629881e1044b008f24803f0c8c3148f7d003e238c6da4d9b82be0ffc38d4d81814e0b72471d64b1f2e016474780411fbe10442098f010536094c40d88230faa1f9403f80ef01ee12a42498dff1faa3eac054966711c60a0400780cd1adb078417148e38c6a196c9e884b508ad007e7ef84110826007c1248215041e018c1408635093e12a425684931f7a3f546ff8fab008602a408693c5005603342c681dd027118a64718ee92cd218a46ca8f832bfe0abc1418ee31e621b4c1a2965f04a118a6b2580410c5236ec7cd95ff055e0a0c7a4834511a220743ec96228c530104b3484931b36599c314869d1b0257fc1578ec91d961b4c1a282832cbe095a314c4931b3618a437a86fb1ad9366e02096691b4257fc1418eee9adb10442098d6d050609e413d95ff003218d46d484850b1a12a46d74d6d808210442098d9b1b52094c4118881088612a4256852b1b5e59ac6b64d9b808259a4208841300c60a0431a8253103a1f6434086d31df212a42568efd1d82374a314c493008210c4b3482470c52205c42588251b360a0c1294d9bac961044209827904f657fc02880190c6a366c6d08483096a221ab34d64b0822104c32d865d0502018c6cd4ee991c6592c20884131cde35e473a8e932bfe018c32e82831cbe0a0436986370d02237477484931cf53ba621882472cce396c34e8ee91031238e123964b081e104420988e305060a8c13c827b1cde39d47498051003218d431b865b08620b7472d869d092639ec24184b5110e212c3148ee98df659b474248e3ac96238c7b08e751f360104b258253103a1f6434386d31dd1238ea808e6f0cba59a44718682acdb104420984a9095a3a2c6e385412cd716340548527090a006c31a8280acd300d432e8059111a1f944408459010215b422146cf806a127c25684930d9d540632e8f8980663e22367c65d00b2206c411881d0faa1f943ec8887010201fc340822901a61b4c3679500accf103c20996658d52598e05982dc9ddf094c40e8eef0fb259863698680848b1964122555daaba1a0ab2fd50f0d01544632682a106a65442b2ec7d3103609529eec635090509166e693dd088a09149ab565b88b2188428756598fb6222ab2bc64d2a235444468565587b65242b29c7bd0b564c8ab28c0f7274558be9cf8252a70719347c4d51104a53c6e42587d69dab1f946f2c18501010d06090834d2c5d0916295964b081e1044209800f0022004c016804d008e012c13c8281050618d431b865b0cda0d046f282451f2e366c7178e751e2638ee3268121069a094c41187f9030a0532122c2451c9638ec6b98e0b0c9a0164129881b104620743ea87e50fb2115c03f8681096a03bc9c14245881e10441a0852b048a35e46c48121069a093c41187f9029e06cc2a58dae848b103c208834108260b74b268485048a126404d8f8904820164219840f08220d0476a87d50fa6116409181210aaa14a478d4f898a963a2a6f2c40f08260b746ff8dc11bca37546b68dc72ca20d3402c848311a212d440d87d5110d3b5640d95ed04a60d343268f24848b38d47c48ed51b4239ec78b8433048a026402c834d0242593caf656519bfe37046f28dd51bd635b46e38dd10866091c1a6812100b20284468964f8fba208a9eec4d904321eb4b2584d50f36081c9ab804700964f749b4959bab36344426f8a70ac9b1e8c10785450a961682b25c4110826592633b806f0501) (ReplayFast.packedGroup 6 0xcf26edc6ad1a39375639895b29ba318b431584bd08ca00642414dcd8082095a6ddc2d5034e0f3256cc12506920cc4426c82904ad20de01e83ad02420b2c41b8007109a206c198861d04ad0b0e32980411baa0b0c1a483451bb6376456c8df90a6e36ec77c4dc18ca601041294dbb8822103414183a886570a1412942c386560b0c6ed8ad91bf237046e685371b7537066fc87a3041e11ac2d1960f1be614cc7404ad9881e10340ef8abc8587194c02082571036001c08e82c3102e2b6460b8dcc95b30eb446c8deb0a6e14bc6fc8df30e0222ae2c69440902f0104329963a858b0104adf42c38a92153c6f98df90df604942488331075a3732131c3272c060b0c13182c5102e0cac1a4834d1c49205e32980410a56386456c8f0a8657194c020852b2c750ca63de8608858b0c9c131865300820b0cb0183291baa3704090834d058a4dd412b4329864e098c1619603102e0cac1948e51069a3c9a194c329069a22aa195c6530082095c41187f906520b1409088ab1e4d0ca672284a91ca10b16295840f081a0b12131c2c3064e580c1318dde858b053c0d7960684c73c3c00f8e2904c60d7c798834d007a0b1412b86511f050b167878e2902420d3401e852b104620743fc87d9029a582c141801f030a365415a8ee926a63df2131c01f1fbe0d3401e82631e9a093c090852b1036208c08e87f9065e053c37d81b51ee215047bb4263807a0d34090801f0656098a161c32706520b0c1624829823a206a131cdd11036095430e8619065e20a41314dd1904e0474b35432b85be3d82162cddf2c063c3c714834d08260b1460e82df1d9e3d0c00f42c59c5214e440b8f7685870ca41939603058a370429d96031baa0b0c6e88121069a194c0208431003e103c208841318ae318c60e832b04b6095440d882504bd305e2498e04858704841a6853b003e103c208841318ae318c1618c1c858b0b1429b82c50a76205c7224ac5844a5502162c2c505be3b6425488171dad0b0e1618c16858b2b14162881709223912162c4930589305e32980410862090c12d825d2cb92b1660b8653008210c478b8ac51c69305e60b8e51058b3c9c3298041069a0b126ddc65300820b1621882c4982f305c70c8dbb103622942548e4503c21dec2f7857d0b1a38fc288c1250a2136ee3298041003e095c12983450516387c39e8e4a982f194c0208431102e22ac562c34d058b095c162881a915712a478f4817881e103456245118df61442194c3291e9a3d74249964b1ea90b1600f8243081e10442098c5718c6307419582c486530ca4174425f803e090c207841304bd0e7600f8243081e104c206832b07b6306412fc25f04ba205c3e98699012e0b72194c3272c060ca471496031e1e0d2400f840f08260e7476783ad1e86305a1cec03d0692007c7de8f830d3218b431e8ee30ca20a1412b8821103e2174474871b0ec21abc3698f7d0e7a3cc40c3835f07390ca620783291b7638641a48c63075a22aa6ddc65300822b661aa963a86530ca429d8e1886530ca429d88ab9c2a599c71a84931ca10ca61a48dba864f580c7318ad9064e382c735834b1cde007c20784131cf6396c1d68e92864f580c7378dc711562b647358e671cc61e8c3cd8411081a3a84194832707c20c941ec8cb1196e153c3be43279cde0ca4193879b040e4df42a4854f1d0a3a2c30981251cde007c2078411081a0ea4141873d0e2e3a3c32f941d11ba229428885b70b56337a9bece6b081e104c2068c2d198e0f945b180c914ae0c3472f4329809214ac29785371d0a3a2c096937c864f012420784110df60c9c1948e850a9204b4656815f0a6e07747454ea1881e2b6473596031cc639bc73d8e5b075a007c2098e93acd2305a73dd6671cf6124c7494ad995b239ba740c57f19292b6656c8dc698a7076c7504ad9881e10347498c5308021dec56c4c539d26078456cc4a91d152b160f08abd8ef61002455cdc711562b1455e840f081a14dc20081e11d152b165628e62957b398c55e8ac59cd60d0c00f835f0822103462984171cbd2af629b877b1d1522ae731801f06be371c2088abd1c162b6462b8e63157a371c7058ad9158a007c1af879b040e10442a4854f1d0a184c37d8125065e213c455850f0ade32ea56cc01f06be103c2088413081a0d0c73581db08020b7c72d8e5f05da1c5c6134ac5803e0d7c2088ac4957b398c6e38e81003e0d7c72f81870822104c2068ad9157a0c344fc4e819cc6007c1af838504b21044740810d1cbe35e415b828d03062a92b35c2630c420cba740ce81093e3a4ab34c2ed1cbd59464138264ac97599c17156438086590ab0bc01300420332b06c1e10801582622194e7a8a2143a7efc2851dc50b1612f82c510313f56176831c9f7b103c2098d809f37007c12c82b69ec33b3c7a1c2ed1dc53c9641282509d63197436886809ceb1b643404dd3830e05326e6cdd12cce37aa6d0c65d0d0136261888319157d35ce9cf95ec91c71c04a1842458aa2057200fcdcd0822104c122801f28520acc6e98d731cea238c02080351af1238e20884130cda0a0400d8019001e50a415988e31cbe237c7318d891cd60d0c20b8da11d6203bc06681dd1e493ac67588411082619b4140801b001e0324792854f02b13c9674584a91d253ac62068a3a9b43397c20b8d790432081c20681131e4a)))) (q (q (ReplayFast.packedGroup 6 0x4fe4427968c8c47188c151967a8c47197432f865b2d3e197c32e862327f2213430086030cf65154b3d834d0692323c7a98f052b6a3eb441884a91fc559ce42683452cf5188e3cc87a70cf61d04311884d0e0659cc1aa967aace7197c32e865b2d2259b63d5821b1d5e3d4c1b7833d0676006c1dd935f0501188e32e865f0c3219ec2a68c8f1bd259ec09580490066188c41182528c475a5c3118881122609147f153f98c02180cb494f27854609526cfc35d06de3c54090832e99273abc427c2af00c63812426d6972d2a197432f86190c42196c30085ff109a3e4421f93ef1caa3d742a287012ce63f8c294803f023e006c221944727f221ec0c28eaf1b3e3c5408e8f26909b5a5cb4a865d0cbe1864310865b0bfa180433d966d109e59ec4268c8f0aa2325c2b78c92909b048c01e81852d1e5974757968b06ba0dbc78a884d065d213eb369697109e5a74b3d569fad223aba3fac7e10fe95a7632f865d2d1e5a5c30c867b00660a8c12a88230ff21f94040800b2d39213eb4a865d0cbe188432d867b2cba3abcb4582af00c638141ae8f152cf60494197884f0ff25a766e2969b807a0532793cf272d1559b6b4b86191fc65a6cb36854f2ce6048c01f844311061fec0a781af2d393a9e7a994551d4d5a762fe85ff0e2e17b2b36d69b1fc6140c32e865f0cf6154c09d966cad373f8cb4b865d0cbe19ecb4d966d8a9a37a4b368f04ad37186431085fd024600fca23844310f62294287856f192d5a660ee85e8ad2f197432f852b1eba5a5c7c8852f1fc55a5e295865d0cbe19ec7ae8f910a6214b42a68fad1d6e37a2b4ac7a70cf61e643a056939e2a515474f4f918c02180c75c94551f215a46300860308c15a3e30086031b3e51546bf566d8bfe180c24993e72cd95a3630086031e7651547514de98c02180c6f4568b855e50f2b42c28b054635fab3dc6010c0659eab3ec7990f4e1d026c3c29d0546361a9c9c0490f4208440958e4f0056029c9c983d2aceb59d41a2834f1e1959d679783491e114d163f3888e9e4b1a0c73acf2511c939562a485229b8b20c4647cdc51ca911c61b7833a88df17fc301847108de323a71cc64d053a39d26e2c54d1b8a4d1431686591c5a4d442498e38a6a317fc30180a9090d4d162a68dc5268a4dbc71653458bfe180c24993e71c713e0611893509eab15047ae415f8042057a782c6010c06197c32e967c9de300840ab4e7f80ae4d122a6c54d2c0e385605a82e48a9b112c7c096751cfe193401c8ef12d0e15347828fb32d0a3d5470a56858bfa17fcb424f0588961934b43881d0fb20a74369849b2cda19fa2a6c823110214ac2a684431ed6126c7c34ef19de2126c78256898256055ab43c039118939fe74b849b1cfd5a160ef85e8ad07597473c538f8c9a4e3ab40c64d04a559fe300860300b2015cb3ecf9f28aa3b1aadac1df0bfa17fc2a795b4acf7197c32e96779cb2515473c56718bfa17fc2a596711ea959d67c08e39016a0824108967503c659dc24a8e2cacf31dec38d56778bfa17fc2a59670aceb17f42ff84951c5a152c2f456738c02180c32f865d1c265154719566d8c02180c32f865d1d6651547c65569aad212e2728c6250c3e39429bec64b05461a0a7f1c6010c06197c32e8fd99d5a51547b24583853a3b9a2c0c5830b02235a7e7c045055e3f0603180909f5b1804301865f0cba3afca2a8f949f033f044188f811f5a12647c0cf811f513f0671c84991c913eb624a8f7a9f0312ac7b54e4f8e0604ac19f4e15892a3e1a701c36f11bd37363298dcc9b731c0c70a444b8896380c7e78fe31f012c362ff860327cd112e7e78f8108962c342fe85ff0c064df47ec854f1c9e06146dc93e71f5a1224b368fc0a6fb3f3c7c0849126f93f3e2258b0d0aa2393c0c296331b713d5675b85fd041208442ff88311ea9112e7e78f81089620c4727444b9f9e3e0432c8b0d030a112c6dc56718ef6179a7e7cf5d1f9e14bcb38445780ba199422b5671961a17f4300966f9a2e15bc68d566d821a13e2b35c06527f159a62a28f5cacbb18043018f1e8a8f151c291563b87561002b03c5ff0c0602cc3548486ab6b1dec2f555b38e060cfa586c5fd0c062c347e0939109ed2c363d587990bfa13643748b0d09b6137458f4b0d8bfa180c58580d789ce2c3206ac0d501ae1f4aaa0d4ed0ed152ae2fe85ff2955544e30085ff1e8553be38b809495332a6c2d58a98a9572c4458985af15294df69be8faca91b0364a894835906a0522a20c575287722cc43e541da6de044a9c8c7ab0f321baa9bec5ff0c064f9c7018fe3895a3f8a9a9c421291a21ca99ad4ed0ed53f7e01780f71f7b58bc0424f618a5614bc6fb85238c0217fc2914f5d8e0250ea7aac1e30bd1148e09685229e8710fc9f74f2786ba0cba6f4cde928aa373a78fc06508c53c5e5ca85ad171d3c2e3ae81ab07a53be630c84429dd31edc3a294ee9db3092415c4ed780de52aa758d5b516f13a862a2844a9d271f1c3a04e8f8f824e42745c2a92cc13a161b7933506793a0602e82649cf71a5c35e93f49cd719b47024e638ade321272dc66b08c93946287800b08b1392e1aa81b126ee095a722c6a9090938fe3248eb11c6b543c1294e2987fe0ba270fc5e7034217c270cc5e70be206842d24e1587760cfa705d379067938161b7827e9bf319743414df386de) (q (ReplayFast.packedGroup 6 0x220c3fd813b0bfa180406a84510b4e053c2a9966e829f17fc38086010a52047c21f93ef0bfa06146c58d7d069a053c74d8c8088a303542288f55030a36ca228c0d5048e160c291864b007e110c43e87d910f622943ea85fd0c0206146d685570246114469144758e0637ca228c22d0c4617cc0c2856f0cfa36b46b084530a1e1acc27087b90dee1be446a956c81ab091c33d85830a46192c01f844311061fec43d85470f3217f430087a70bfe180c57e8afb15fe2be4580894f08a22acc6ab80d5023e048c0908f1d0e0637cc3a040d588a210cc0a480d50fa6089c0ca84750be6156c2ab8d6926e6161a6abc5fd1602180c57c85ff15fe2bec300803f0886220c3f387fb1eaa1c042948db3023e01f4a2381490e2e138ca678b04956704ec30085ff0b4e16bc2a981490e02047c2944583848e17f430085ff1aae148c2c18d99030a2bf457d8aff1602155c7ba87171eaa2c142d68f7a8b07355c30085ff0b063dd438085291ce6047c00985230c9a00f45598e4b0a8e018c0c38f35055e02422c1cd570a46091c2a386010aae39cc5598e51030e3cd41578583178139463268123007a392e2c196269aaf091c3d587990c0217fc33d854d191e378c72a8f871eea155c725854f1ef62c347b5857f1dce1bac3698d569c973e1c3d587990bfa180433d8ee70dd61b4c6ad8b1d0ae235226f4c03d26ee09526e7cf17172135fe74b82a31b7d2ffe744829d1df527064e08e6506aa3c324e0c34d069639b22a3c2470c0219ec4e08ead0a8e148c5ff8d7f030a2bec57e85570a8a3ae22a3c6010bfe180c2a68c8f1b9e151c5868eb91d66155c6868dc588da34824e0c2470c4619ec3258dc51bd215346478dcf1cb209044e08e551d71270621986010aae14bc4e089c3088621ec3ea88a51ca2116440c80510df64e4c74f4de99b8a192c291844310fa1f646f48ebf048e188c2fe86010c0619f43668e4b1a1a348c27084f71d69392e2ab8f551d7137a62fe86010bfe37a469085ab1a4537a66e282470c96148c22188830ff617f430085ff0aae3ae421f93ef1d3e04847258e9b1bd2511a74dc56f027e3212725c121029e37a61a68e589b8b010472c4d9f8002110a54cc18515312ffe0238bff192719642a5844c97ff091c09d86010412084475f865917fe3a846e781e51d7206cc2ab8b7c97ff2c3475986010bfe3adc32c8ebf1d423ae42ab8bfe95670d341a983552c663ab47a88f351e220abc3818ab2981b0b3ca124ab38f56086c0318ab297ff15fc6904ab386de09e419d83bb26bd231626e8bfe8a4714c4291852b109f3d7429d8f748a4759c4291484d911a208a291c52b1eba14e42988fca848f091c2394509830a2bea239c6010c0659da123c84d1b8a3e4421b82472d1e00cc33d8473191e148c2848551181a244c4418825271d213630086031dda515474d45098cf61eac3cc8473048e5a3c15185230dd61804301850928aa3e7c3698d1c8a1319ec3d587990dd60aec76386d3180911ce64982472d1e0a8c42796472d1a37147c884370066193412086230c0217fc301867b030a0d04b1393f906aa1c0c42694551d360aec7ef8ab3155a2ac46f485090d06237440c869908e6367a426c84d048e5a3c01982a30c9a3abc776966d06de3f7c31a833b1bd24d441d583bb1f1a3b4c4628e3ba7fa23626e2c2472d1e00cc15186010bfe19ec21f93ef27f23d7472a852b1c76323a6cfd3511d65303630086031fb1148e33d854d1bd2323c2fe86010bfe180c29585231f223034a2a8d9f1eca14ccb4c8f949b3f19ec6e24c0d8cf6323c29585231f2215346f485fd0bfe303475685332d323afa606c52b29d1213e0918121109e3e4438693f8909b18043018ea6848f59744268f8f048e18d431585ff0c0630340868de908fe584c7c684951ec93036b2e884d1f1e17f430184f8909b59746068f531dda1b643cc84d90cf61eac3788eaf048e18d43118e790c9a367c14e8de926a23e347258c8f007a0d544264e4b886a090430085ff0c0639547c88e4b19223284652825108e61424ae24e4b86920d3c9fc8e032d193036b2e8eed0db21e6426c867b0f561bc475782470c6a17fc73c829d1c9615346478de91caa56d49a88f911f2a3e342bf8c0d194a09c415788df2d1a0d149fc4e4bacba3abc73c8eed00c6091c31b87af043600f4426834d06a64fe4b46836f055e0cec1dd8300909b188c4264d9f848e18dc33d864d1b3d374e01e835504ad367e2a6884f007a392c649c52b1eba14c47c8484f8c0217fc08f81230a523e42123c24727f2213cb4a46f58086029c9cc465b84aa208c3fc846f824614c46e94247acd63abc03186230f56086c10b87a7048e0c8c32d968d06fe09fc14082831cf24d7c32683452c0e3e3421a86f5024200f412a881b10461fe46498f910df611bc40c4c939eba14ac6e946f59cf2193414182470c4619ec6478e551f221becb038f8d086a094440d88190d363e7a32dd66b1d5e5a2c73c865b1d5e0abc03186010bfe19341a6803d1dda0a7412a881b023a367c37a86fb1f2214a40098090909b193414e8e392a1e095232dceaf0cf63f3c64746238cf6196c32f865d0c465a3cb358eaf109a323c64993f92ce63f3cb464c938cf6196c32f865d0c465a3cb3e884facd6324a426c65f0cba188cb47884d0cb63abcb3d834d06a6) (ReplayFast.packedGroup 6 0x589e09f818a83df08f43cb8612837f06fc0f781c0ac1f00f4129560989b24da2b03c5c7122e4f640e04fe38f6a3f8aaf3d45527d60bf2aecc46501ce0bf2ae7d53100de1b246e255c183464d02adbc2a7051a455299fd33f257a1b4c95d55a380d609fa5e9cab717da0e3c5e95597854a0a3480055938ba615fa8d1d3bb070542268cc9089092a468aac5cbbd2aef2aac09f8b2aaadb2adc6028571181d559ea12919909424222aafcd251a5e15bc58155398ade34928d8c1ab07a946568ca91a3233212448d8553180de09f2a95d0010522404aa66c0e32999546e1de833ea2871d1c42d513b8da64be289cd1390db21b5c8a15139a2761b4c89c550f847a13daa83c7970f4a1d02a82c011003202429aac06300c20e0a132d35504c920b6416888d274d53dea8286d729ed54168d986d92351540e24d84b8a9f7130c0378464a9ef1b4c8d354e783be0252a66c0a705f94f2e25f93652795532e1098112a95750ac03f547184764f3a8cfc4bf26c946568cf9195092e46428cfc4930952467aa2fc0651cb5511e06f82fca86f233447986daa1030be4365507fa102464424d907ea10312b42499080a84b127c253907ea813464c2569082a7fb08041068112a7971b2c9e58482a7f304bc19e53ef897e4f429c9c06508c94e3e11a8112a65309249944d578066355a56cc6fb15b120de1a58836a71757ccaaf5377a832579a9a8c5f92b2d4d3e18895068587580c1615347807238fa745c6491d154c662d69318868300f41a0534580d654aa991c4eb2a714b4611794ca9fc70f84a384fdfabfe4e2a37cc2310df13c9e3268f269fb300e41294fcf8c96517a747c40f1d1d3eb62d795b69f3f0c64a044f9181b2546a7c7c3f329ed1d2e0cc874a9f1b08c4a664f758f9e4f3a291c52b0a453d96019938e9d4319647504f6187c657627aec3f52a613c5e11c95a29e1b0894a8141e9847207a248bc22729f5244e3e18916886310c448948798f7a21e2785c5492c1d3c162ff93469df7080410681189ddb56ec14c82a720253b7604c869d05913b4e29d84429d8f16342424eb98e6255da75ac6670cd21ec2759c2372b9d3abe1f98ead859e3c2a753c7b90d5a50dcac54e9f830e14ec5674e9b8042004c08781d7019939560d085a09ca308e43084e4b80da118a6fbc20b0406079228fc01b02de147a6e2c66f08c936b63d687a50c0205cc2b38da580d208726c3c2a5055657026bfcd0b0ae22be26b4cd311ac3347c2b88b049ab3197c1324d57851258bc03d42c38586377a6a2d517067d255e30180e1043925564aa89570c8d2ffe112822f045627c25cbcb970952124c9684b97a58e125c9614aed972e2ffc638813f15d92ffe0a2814115912e5e5488b4902862dba5a8c3d907b62d4a58cc3d907b62d42559c32506b12a6635480b30bba121254bc3fb2809253e3608646909f1e7c44846f986220344276934f28011bde3de93228b07034c27286b3097515fe11f95928af302c42ca84848a8f17fcab345238a62213a0a7c22703750356112950480b7016cb34814f01aa59c47e540d5829e091c06a805b0c4619ec2ab86590c02082410896711062323c0f285232c2636cc0c28a968a4737f401b80bb0a46584c6d9452380b2061422c934500f9053e12380d500b617f43008209042217fc2d3814f0aae20c40f285230b8a16e46aa45238bfa18042ff8b970b562e620a7c5a701aa016cb3486590412084433d8df70a9a04ec0f281b30bfa17fcb098a991b59035602d86592c2619ec02d82472cd220c464780d51b5a00c40c28e8917fe1934a1640d58cb259a475b883101aa323c025844d161a155cb0985fd0c0217fc0a78da5030a2c642d58b1a829f17f430085ff0afe35542e187171ab103566478b0d0c0217fc3018fcb1f52155cb098db3030a2c642368b0880b7035433d805b191e39542a685830c96091c0a78dd71bee372c7b086fb024a155c0209608829f035433d805b191e39542c1867b191e091c2a384332d2a3f3c0a78e651d1215e42ab86fb024a14bca73414f8cf6323c3258041029e21f43ec85228cfb155cb0f414f8bfa17fc221852b2d32053a2bccd7d1d1214bc48945238c96188cb11867d1afe1b4c6c38e60829f14bc29b8fca81ab19ec02d8c8f0a8e237c1b7969480b7016c2c185230c9600fc221887f116a15e406a8f550b06148c123864b007e110c43e87d9029d035602d85830a46091c325803f088621f43ec813b0c02035437b8553029e2c3a37bc6010bfe161e380852881ab016c2c18523048e192c01f844310fa1f6444187fb0276180408f8029288e05240d780d50b0e544c2a98b0f2956155c7e545878b0e3c8c1a68e8c8b0f192c2c384a91d2d161e311834d053a598479540d5827618042ff8eff1cc252ac1a6855327de3b7202dc54701aa018c2c18523048e192c01f844310fa1f6430085ff00b61c04294801301220a0cb11455b80c6023202dc5830a46091c325803f088621f43ec805b029f155c5ff962280b7053c2c18523048e17f43008d230c9600fc221887d0fb2060443d87d50c46114c22c805b0c0217fc33e86b309c21ee430488c71132371425c4451862e04020a7c5830a46091c325803f088621f43ec887f116a04ec30085ff0b4e154cb11814f0ae616ac6a2414f848e155c5ff40d58b06148c325803f0886))) (q (ReplayFast.packedGroup 6 0x13747c8572bae865caabd7c7a50cde5b44b9c57ada65e34ba06acb8101aa3352bd5c22b044a2a4abd4c1950b5e053abd3c7bb08415e963dd86deaf47061488357a18f0e0ee2bcfc2d101820b92bced7430456089454d579b859e067c1f983d2af331d1c0c9890eaf2f0b3c1fa82e2af2b1e7c0d1975d07a9243e487876caf2710fc00b843900525e460ab855290cf245c43394f28a37069428d578f98da0c3460d4ab390a22aca429c86d10be4bb442957558d4212fc23f54878f5a1eac35182dd2eaa02ac10e52ed83ea0eda862c231290d245686292ed122a12bc25592f0af1b175ca40548781761714a4356df82ca5b7a133c05d04cd57beb3282e4999f0f9c66746e38b9a1b8aa97c85f2a5d309635695ee945b30945164b7787be0f845bb54ad8bae52b2bc5d293253e124c94b57898086033266fc3eb19bd5c7e09f971eaf0f0afc1b982ba99fb029c17141c1844204fc1f585cf03825692624c311188130d661a8c4919f95e161158221141531261868c4894fb088409f97629467297c53e830f146545e68839269069a45e2bc1d73f05c55db60cf83f307a1333e1f08cce984b309418c976caf035d74015545b8f5a1eacba2945b05015a763de969caeff04ac9cd577dac2e4e6a503c30f140d5dee09b8526aef310041714c25984a32d2bbbc31116755a2e02e968a94a3010c0464a2d949628b45284c2586223092b6bc223064a5b5abbad64108c95dce49b830f124d5db61868c28945b0c3c5165765aeca28aa038c45f00e13a96752831906223062bb2ca47061e28eab17d76d2ec9362652d8a73061e28c2501d62f010127d65018d8913f60c3c4fa4a0395ea280c1868ac2aee327f4581831115815dbe171842d014e0804ba5576d86320c44618576b802a008c06656abadee5aaabb4cc41061a29c2b20c00f2c815d9eb0b833eaecb310c1868cec85eb036417a5763864a561abb0c3df19855d7e19285c72e5d5d763d687ab025e4ce2ae0c1a72b815d6e1eb82e8aeb308f407084f102315d5e3dd841caeab02bcb9f575382ca0d9aba8c09502714b6696d86d325b14c6624a912ea0d71ab498c451b8a361692831c6ad287d317662e86d90da6419262ed0630dae41aa2c4cc7318ba31d42c48c70ae9f1c0c19e574d81c213425b4cb6918f2333c1ef8b748a37168c28d85f0ae971e7c16f83d12e7d3a2e32e8e8aae930164ba3c03327455d160359704ae8708cc113822d15215d063d687ab0de55cfe35182dcae7b08d40648112ae77521427b57398cde1182a65c20329955cde06e817100e15cd600e8019001e09bc9a48070ae671a8c171573195922a441f58af6ab735b3cadc4b6b87b20f941f38b6aadc7080cb71572f827e561ab96c2e505d20fcc16e572b95e608845b9572984960b92b93cceb2e1f5c3c697572597060c3c59e57239a3a0c3c61e57218d961a8c172571f87ca5bbc0e0d53d03815c7617383d105b95c6e676971989ce33aab03c2272c0d5c5e11283e52dde54f40db4b6996d22d541ed8c6896d30f941ec8b68ae0b1eb43cf87ab0f2e5c12b8ac3d508015c4e3508482ae23038427b570f861e3102b86c0a501460872b85c133077a0ce2b84c06908c95c1e192956eae0b50e4140570395360514569554b8402552ab80c6a127a15bfe10683d4adfb092c12689b32362267ab7dc07327515b8610196e0a8d351a41c14c3389c230cab7cc06102ed5bde09f814316b95bd60a08bbea6d717149b555958496092412695948e3f0f9438f56f3a03e0a6c8a854fb8cde53eab78c6670d2d5bbe11283e508395bb612482b6add718dc31e86caadd306ec0db84a52dcf1264a8c56e586fe0df40b8827cadc7084c08d56e184260462b6fc3df01e5145e28b8564ad871734b6156dd8416056ab6dc249049a0df2b6cd3bb26f15b5e2e695879ec20f8c0c99586a74300cc9d08f64929f1b144a7513fa27e14bc89756d5847e56f2b69c5172da315942b0817308c95b3e21f843b0ac1556e1d0955b11eb09a447a56cd80860242b65c06d07055b261258249288d3bb677682a52b755b1e076821cad3b08cc1f2969cad47159cb518560aa531d2ca948f90ad8b050c59756c38ed6243e48781baad8311b496756bf8e8e0ed2b5ec85706d55aee14e8285204547beb5d91a7050a47baa34d4b328d15aee14e829122a15ae6154828f053645529dfc7bd0456170c9df95a4ad6b05040df45dd8bba52b2429c8532d695ade30488cb118e215cb5ac85f06ce0bb41da56b382ea0e0ab58c29b21bd5abeb5896af16a95ac609f814119315abe0a18b92ad5b01cc15d56ab968a050462b56a9905a3a02b53c2010b415a9611a8956ad4705bc29356a1a32e0a6c82c47e1ad420aa414e900c8faf01fc3f087d6ad43469c14d9062ad3b1714b4e569f8f7a5a769df8878ad2f17542d155e1abc201eab4ac65d2cad35262b78d48ad2759cc6d054aba9563682b48d36102ed5a3ea538c82ad1b13c4a414fbd80663ef299cc133043942a699c90b3214e124c854568b8cca116ab3dc1ab0346149ab3bc0331eca01649d0567391ba209c740566d82ea0e02b28d6511035395e00d808c91d70fdc3be48e79cae207a001c8e711d6001c412800304a53a063328e80acd7080c9b4551b8266546ab34c845103a094ab30c22507d223faa87c1132a1e045ab23c8bb10dd) (q (ReplayFast.packedGroup 6 0x22aac36c10b12ad61ae054802ab0d317e42fa81850a6215d4c2e88a51161619e45a888ab0cb06142ba5863830a15eab1ac5fb0bf258d2c30c8b50ae9617e2958446b0bb17dc2fc81230a19616e096802ab0b31f34307585780b21152c2ac6fb065d614e3e284288657194c19553a38066033407793a2b0a320947b2584f8f721822348c0d90d215a7e119969eb09b1c3c38a894eb097104439387b0b0931c743d2836d04b20c0ac23c6bf2fe539160598e4482c313cc06f8161307f01bcc1f58458d1e1a2432358438f9a1af430a820509a94cae9958280901308a409f80bb037e201c40487ff269a062c0fd80fab0832b2c03c8a3cb07f19dc232583d8e5a159ac1dd5170675558e0c994f32ac657aac1ccb2b00f22a4a8a0d141225e124489b58378032038c13f8160b06b4d94c1884828e0b1c2438287b0b06710bc39e87cf28b160c6071935e863b5a1c14e881f108e0c72b34d669063960be336827eb05b1bfc37e87b0b0570feca0558298ea60f52acec15302aa514a1dad59d0769609e3e3939ca8ef0364a3b58258d6e096c4834191845e06428d1c7312345608e2ef860eb04308bc03c83130323064408057e986325e9abf1c4ef0d7a1f3437857658f9651c2b17c25b21c530d62af806d08cd2fb63928566810b0c1c1f48ac4810702140008082976b18d431e85270036119250cca19176a289c1868bec946730d45195375afc65fa4150829522893a9633987b09b1357dc9ba4badac5e362250fcea52ec9286650f8319061e286250fcbad0622287ab9cced706061b24b9c581f8f92184ac0ed5f30056514c0318302a3b30a1414c91d8b03709241825819845e477a2c3c5870aa5605e117841ea6eb33bc1ec8cd88d231adca8c869105e5095601e825526ea051ac0ac7010a41604e31b9708b023023c02f806509a9603e27294c6afc748bcbf1915eb01b0194047580ba4be491429a90fab0130fe49ff5807809a111ac02c3e70f6e4cd4ad258038d4a11fa976c87110da215c42f92ed06d560063cf87930dd55b66b6c9384a34705d475c93792a62468abffd223245a12a491857fda5c248dabfdc79f0f261bbabfcc68f0d121d32bfbd48d2a321a4645088408d171a2c348874c80b7016c22557f58f924da2bf9c6952fe31f1c3784e2f81ee38bc03d4151808e3f020a5c151000a052ab27c66b0d2d52ae120828900ae593c1274b35853659b2594c0590da6192415494aa90d711b435987b30d5a16dc3a286db11ee21ac450858b03ee12e2591cb23166a0c3c59457ef8246048493d50c988764322bf6cbd916560f6c5f14bd796522fbc1f18bd6986f0be4be34c33861630ca5d9cc3717655fae6988ceb07d22e02769c0311da54d160979344a6470c4499150818d464202be0c6532f8140d60ee9034af671f0cbd9578584525e1228bc7290a2d5a5e3a89696a9b71adca6d451f8e52147a793c0331e4d59b63288fd88bbb1d442ee55998e6259b2a98c6772a614fbe35093ee87ef0fdcacc439d87be0e722c0c5f70b014cee21d933aaad317ecab44e7b8c0639eabf4d1c7050e45baae7c6712b9d5f9e2618dc4afcb34bc69585af17055f8e14591b8afc348c491184ad212143263378646a183430485ad0c9093e129c24690b4a1575f84855849f094e429a855d0ab095a4a92bf0d2bd255a128485957df891a4a8abeec23d0c295f6e08686ecafb3004c00d8090afaf199c32b8696afab043417457d38d4211fa864d0c9091e128497850c9a17a122486457d197f6139c5fc56bba3de5aeabe7c015003a0242be6c0651b895f2e33386ca989b31346a757bfaf7e5f2c621830719d95f2e1858315186120064008418af9319bc2639392af8f018ca1357c58b7217146a557c3894a12ac92048c597f6139c46256bba2d2496c14591c0988f0c1c623547f8dca045a8f8cb7909ba2e0a8aac0df0225417e8aa905f05460a248f84d498ce209ea626cc4d162a2c762b58b1c989b15c46a44c37986e0c1c18a8c4ca0471ee4a3f86dea03b408c80e4bb397662faa55bcab715432aa41878aa091f323e4bd356b98ada3022a1bc7b9286e1822840c671210154aeae1949da06e0a8c8b851dfa93a23e647c97a4a2ab4084808828b20cd417e8d7829722a5412e12582e2a0475ae4b5d952aa02f2ec45f3830f180935062b78d40a0030a7c80b42ab8556408c8099001052a4012811d04b05420a1c811504ba3be412a155d05f05560a4c14f9154a0bf417c8a482972305417e151828923b1416e82d8489093e417abe0c64f0c9646cab2bc64d0ca2194c98154278ce209f28ced1a9092646728efc28b2035463632f914b8516595a81ac0490a86518a80ed14b206a4074801514ba296509c8a2514b85460a248e35053a06a0a84801501d85460a2c80b5007a296414c803828b2039452e8ef918d052e452a8efc2890546477a683c30b157d30de683830b186d2ece607830f1765355e02b8d56af7f2ebc5f1830f17f55ef65fd84dd17e15eee691856d16015ee64e384e71395407ebdc97bb203e4032bddc293053e4542bdcd1d522fa0a2482357b78d824f14ba6501f850e407abdac4db1a255ece2ef86149b5b11846e297af2f6616446d653d3898e4f4abc0c24d2f015ece6e297af0036149abbdc05900ae46fa386c70d2ef55e76246849f247d5caebce972aaf63) (ReplayFast.packedGroup 6 0x145e1fc9514884b18f438d430589b20c1432a86ed060a195432c89290a2e17d46978425315661c438c8d1a884b213c182c3050f2a17ccb6784d91252145c21287970bea62bc38989c70c8e11e444880e11ad51c4e3e383048be724a4c4644278476109a28bc3050f92625a264c23d0c21109618287c90bea629438083050f261e542fc85f50992577c2d08e550402082c21285170aca351c5cc85cb1f9214c42978e4710623de228bc30509b21e4c38084c90b420804308442589b2184438987030f2a17e42fa85171aba2e6464f8cdd0b9e0fac7908f5b064a1004660842506fd132638883050eee1e4c26489290f8e17ca4c3d4ed083d17ce2fc85f51ab635746a387011c3e1ab42f985a492531f2418245f3b0e23f4441885311ca5132618287010f2e1e4c3ca84d9099262a444887c92c5a1ddc2fa87c71a3634bc5408d308993625426a44c7827e325a182c4c70992355418285f51a36153c2ed89e30ad32e04642813f160113262fa84c91aaa6292264cd631aaa0c142fa84d909925594265c5151a3513266b18d55060a17cc2fa8929041a086426584c9305a15a43ce85a10a2a2784ab0492988f2358c6aa85f509b224a44c3879d0f3e1bfc4e3843d0c8e19644e849878be6358c78284d9125211e421e8f03130e191a781cd55060a17d478189e09e0b1c042d0820b041e6224c164f039ac617cc28a85a10416083cc4498b49acb1d5432384790b4520f6af6803d024220f26b1d88d1aab53646aa8d630ba6628a6b1c5f9060a345c6aacd5501de53642d385f709b24da430b94af040a358c2e998233139358e26c8d55060a13acc594d55a9b213646aa85413141355618284d9290629aa58dc6ff0e023952540c6ad30e1278e72984a7093e370c75b8e2a8a6710042f895de899b06ac3ae83d0860b133418285f90bea14cc58d46e39fa214d47c24533860a13342fb85f50bf235543718b99193e050c2998d5d1e0a36d46b189e28a6717e426685f5060a327c3718b990a660f5c1f38d03046e54549ff8a811ab514ce3b085f9099a17d41828c9f02861b8c5cc85f71aaa14ac299871b0dfe1c046b28e550d7a356c3568e5303be3d7a299c5f90bea136432c865530f2356c7818f851ca63d7c6da81df1fa214cc7ed4f038dae1b447814d658be61bfc380982d1caa358c0ef8d648dc717e42fa8c9f0bf217d478b8d03081a05040d7852b0f1607e40f98785012a278c6ae83eb0dc5278e2fc85f513c627942fb8d550be61d44c26984b0f62330439a838b1c413c5e0a081af0bf217d44f189e50bee3554295878b0be607e40f98785082a3c5c6ae8751309a327c04a83951ac6388439a87b0ae3f0e54b8f4f178dc60fac1f48c72899b0c1426684d91e2e1e2c0fc81f30f0a17e430b860f0baa339c5be8afd1a4e58261f486e2981f19ac75d44cdb1460c1626685f70bea34a418282052c111336182820509b24da418282190be61334c1685f509b215a460784cf087a271cc53983caac310f426c8987307935ae53884eb1a5d303e3ce855d315115a610c82130be613643d885690876117426485f5138e213c3aa45698ad2166426744cd860a084c3d284cd0acd261e32c89871ad5289651284eb181d27462f9898713a21ec42c98d6b9ef2127c7ed49d19ace127c6b546e38b9a55843714987893a128c7c249298d8a117426a4305860a131e2fb84d9312e520c9b69898860b14ac2f985f509b2131c44884d5087a11e422e98a7088a62dc37e86472886092418289291da23aacc58898705da3b92494c78b03e617d426c849d138e185c3079483295e17544c189a9125225844e8830d30f91bf6c1687010df962de26384d91122629c24f98b68dfb1bf410a8564b16f224426a852b088a17cc6b398b71ee615742cc87b0b16f17cc6b3852d1ef2164cc5ac7250f61629e2fa84d90cb219543749871314e3dfc3688d2f3163183c2c698a0b14f196424f98719f0a14bc29b8fd10b1a3f6a263c5f509b21af426398a70cb21954427858d0c1e34bcc5598711f0962ae24f86d11efd629e26c84c70e021e94b6786c10d8a62ac323484f8cb262c47d884891f09131e3d298a70aca131c42758ab8f4a14ac26c8015089a62aca4194af26d25dac1018567098e4302c59d36d1a3962c6246849f1ed162be31b863b08ba60f26edcddb1a3d62b60d2802a9de30044778583d929e133c26a8479042660f4323484f8416084c42785a4b15717d44e358a9841a13242d258a78ac6158410987a509a962962fb8d28b14717dc2fc8d20b1431c942b282032fe9627e3928564b0471f0cc11589db13217ec2fb81f90f0a343c6748d2d16fe29bc35e83e9017622445628e45061a51e461f5899b13234aac4dc7c9290562662758a6eb12f17dc2fa8d28b12b084c2b44a8189d62a02ab2c59d0b3e1e7cab254d78356535a3aac7550eb2191ac49c0e109a96246026844cb11f596422a588d8bf217d4691588b81621212c44c7a5098e15a2c43c015004e05620afc01102bd19a633487290c8d621602580a90199620e1058564b10317ec2fc85f51a7e61fe3e4860e921f0504487587d87d253c234fc5fb0bee028434f8476b0f71f0c30758798bf617e42fa8d3f2fe31af4bf848e1916a2382c3bd0351ca561d62fc85f50ae561ce2eb8e50b0e312747ed543b888650ec2b9586f8a86))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc27c92010d9a03bc90982ed16ee20cc422831f050a45ca7ddc6e5097e13da2f3c733095a01f424d9277095e49f478880031076129c93c97550bce1efc3b987b091571c144554f95895a01f47ca927e9f53164cc014f958caa02d424d84ad00fa49dc25392791ef619b4124843d1f2a1a9437f86469f2b000c78893709ef7467c1724dd18d520b92456c27f2852019c9af483b895a01f4257854f24f91fee0228fc08c4f484c41d8b7680fb01f4257962d1062152c88240b79ba212f49ab800f00224f74232407d80fa0044b18407dac5a15147dd807d2c5a12bc2a5929080fb3ea47ca862d0c6a58b4295849b095e4d5c007800d1ef6119425e854b250d00360c28123086e00dc02c8557115a189c3108459111e1fec3f3800d029202dc03e4f7b8a964a0a456c185024600dc02c85570a1e3dec4564fbbac5a129c257854b25153ea6b1684af1f2a18b42a59613207d3e56b16854b095e3e54b16854525213e5632c962d0a56129c24d84af024617cc943928b090a120cb09857d096a12f481f92831f0701642ab988f0a193df632c871a9ef71fec3f38149017601f2777ceef10453dde3808f718b1a149a7b6c26906053d9e11180bb269d3d862e78f31100654bc1714f5b87b6527a7a6c38f061e23e2798c19307c606f2212c62d08493c8e0088043296d3b7618c8a4097df0a8cb3b4a299dba28a418c8bee9dbb0c5418b8a6696ef0bb476e4b5fac6e2dac5bb8b5e9e43197caae4f178b1a3c2a787c32524d13c1602d982c9e071804a8e4eff8b8650fa771c4f326c93b3e18c84e523bd0ece0c983b28a2f08dc28b41f187ee0f443ab871a82070114c2d40fd81fa07c40814ebf881205944094b0b89ce41aa06bc0d7163e137458540d789b6035a562c7b7032a16ec5624e8d81a6603a2c5c5ab08da1824aa1858a9153124c4544e6f8f0e0eda72ac7cf0851392627490c49c3f0fecc294e15b07e3ae2612c7b3184937f63e794709bbf08ec8674dc78f9610b26d9c64b1da936563e58eb29ad718ac31b871a9acf0c5c12d80d10d6a241ca7281009ac70a1c14490269abb40048dc4d558746351e39387409a8718d431e833f2dc9129625284a3217920a6092882930a930be3d297c70701115e4268456871b0c1c1c64c298d2a1bb260ac68d0d26191a161c2c31b8d2eaeb48821c9753127c6a14b3983be0ba246dc6530c9a4aaa36ac4a1095a46a2331c24b3035198611c97f48807104c3e686bf0f610e7634a87c7074a1d02163c41102da4ce4132c72706fd097ea2486ea80073b8c00f8ba9073a365414780571aaa580c7878ddf1f06097c767869d1a8e359c207840308261034737826305c61944001803303b609941298c9f0802027c04e881b0cc619843b08007104e1abc16382610daa0ec41b0832511b62ce460c822510252ea6b018f0f1dc6097c6a38f83081e1eb43cd841108263df437586d3185e30a41928c20873b0e74771825f1a8e103c2098c15056a2ea45d54c159cde097cb018f0f1dc6351c00f841108263cc41af834518292ea612f96031e1e3b8c6a3841108262ea41928ba69aab097c70a46f5897a517a1cecee3003e0a14737425f84be377c209840f2cca3d9c24d8f8284bf3e0c209840f2cca3d9c21a8ee3003e02d416f96031e9a39bc1318f0f050a19441a482511036209408e839d092e12347bb8f6d03ba1bd46ca8033206a3dc437d825e873b3b8c00f8e6f050a0b7c7a680b52c063c3c1a48f830ca2094440d8827104a098c209840f2cca3d9c21a8497091a3ddc7b681dd0dea365402b803304c240d47b8812515b20e7459c425f824a097cc2a42659d9e007c6a3828504c9351e00f82ed1d9d350e2208919094212748694b29a6c22c36022815c945b44fc29d853125f90e361c6825b2371026e04d8e8c896f0e2c516421b81ee2ca204dc21b01362c347d485fd0c063f7424684f71f75086e9c8821b1ef651ac04d421b813617fc30193e71f52124c7ee409b813635547bd409b843636cc04d8ea91a8d026e10d8db30bfe180c6aa8f7b01363ea423f862d2c25026e10d8db31aaa3dec04d864d1d52112a0a8c4b70aae343204dcdfd0136086c6d98d551ef600e41208253104659747ca84331aba350c3ee805d00b63afc15981509abb39242a685512c2135566fe84ad1fb9086e0398dfd043617f41048603022635547d4848f09f23eea6aac5ff0c0611fc2408fdd0c5a004425693571ef5350e09181211a85351e225829d1dfd350e79195131f9534d6273984e99bb13e4c1984fa8c37012c06641a5834a04e2132ccdd0c36186413282c899bb094c64f881b0c3e001c1644cc18c9a0a8ca804c9faca2094a5ccc7cf0dd52e261928f61028a2ace5598862961354c4075983e87e30fc4a194a8184064f3a4f1c7250ac1278638c87110c8d274620986c70f6124a633584608be7152cb164305860a17ec2fb8d0f09b217ccc3983050f1617ec0fc81f30f0a17e44948b7909b217cc4e88617060a1e2c2fd81f903e61e144f085151a163454671960915f1278626c85f313a2185c182878b0bf607e40f987850bf233cc6a18b092c1234d42e9988093a31f0c2ea860e92535fd411c82010c2e213c49485d3314234d46798d43161258245c449298b421e4c307484f8baa056a0d4c1a931591c4e021986a8be717d42fd83051a21) (ReplayFast.packedGroup 6 0x1f2c9ae943f821a0b92a0fcc1117c22ccc9eec3250442173cb97507ba0f65efa9aed50526ba41ec99c811100ca5f9cb2e87b11e2210b4bdf535d8ce61c9475d4f118d4e0f0416e4e2f9c5e56dc788508f80ca56b283dd33900ca5f9c27987c728be1baa51ad07b050a28d283dd08f053a41ea9a7c5c30b7a301a99cd65d00ca4ce4bdf840d0f9608ecb66842d1df65b844ab90b11e3e11946e2862b0c6e1ec43ba871b01ea0fbc41553398f8e1bbc35e97cc92f725ec2de897c97774ce45dd496f92fe25bc1878976a6732f141878ba6a5fb25dc48f830d12dd4b86b8696c6a5b32eec50d830d174d3c4e3298f12a5231c0438d4a85950a0c4c6845287ad5e2a740a28ad4a5071efc3a0527da9820ba41699183080149ee0ee8e50a323127c2469190a3e755c4b8991f2a4ef28541868b42a4d704dc9bc520189264ac28f9d36505fd431616982e295c32b84862838f071631e26adc5711ab547a61a9853b0c51476628c91cd82de627a8dcc7410f7e1c6a8d9c7010a4d11ee072847aa333595cbe091990c92465a8c1c70f0e2a191a8b9c3f9283d453e65384e9148d45361f78e4ea277453436c913aa29b4bdc36b9302a27f13b47f14d558f963552882c63d067d44063ca8564a1a708f408c50c595aa0e1c57a50bdaae24d9265ad2e125b1316e3cf82fe95c3316c5708395196942c6339872508d13566176869d1ab20024164503b893e40ea25bc4b713e941ae0968b0ca07f40fc148829d22ad40fe8d9828523e540ee24692eea0031c9c1c1451b8a3617b27eec54f29cd3eee7dd914d0522465a7ddc29d050a479261ccc39053a0a148f44c39a3420a448a745e78c7a179a51ac291210d24064808a3506120c1c5324a35946a0c4c61c4f9581c2036c2414f7ba57612848584f77a0fa12848be4f119c5e452414891829cf71f043784e2f853a47620afc0c302bd33f667e82e888f711ec44846298ca618a25bbc7c90e4a1d02446c0df060521ae26e886a908b1f24b4648398f825162419c4eb2b11052ea2e814a8e7f1cc4b59465b85ae1d6c1ea45e785a64e92121c3e1064a55f4ae4956e8437015c149963e813315047bb407da8561a0a006c07d095a484c04c91cd001a086cb4391728437003414886d30cbe1924b2f4099801a192424d84ad00fa49dc253927924261b4c8b992132d0e0a7404c40ad843a044404940998dce49d401bc65d2cbd00be017821a801b01f4256849b24ee129c93c8099239a1b9c93a84af24fa49fc2f380ad0cda440405a92130486003400c80b304fa3dec9af400d895a01f493f85e7220202648e6849b24ee129c93c86e724ea484c12184af24fa02b40018f11016a00dc031806b001a044c306823b1f7606949fa926b0c4f0994a1741a58d4a164c2424037895a01f493f85e7220202648e6849b24ee129c93c86e724ea484c12184af24fa02b43368249006e10f40018f11016a09f413f87dd0b1a1654313927b0cb64d9c0d2821d00560444027465ba426440493591730ca20a641a9865a848700dc14182b3056240ec8b9926b00b2090a373c4bd307d003603e84ad242602648e685e7220200dc93f805100c640ec0068283056245cc935824386a6060c717400d8e7e01f42568099239a01bc93a849b24ee12bc93e84a724f249fc2f380ad0cda0924880843d00063c4413d87dd0b1a164c2ca824324f612fc23c800d0a021b9c3d8868f03d91f76722947909011cfe03e84ad01324734037806b00c6126c93b84af24fa129c93c927f0bce02b4336843d00065cd43138481090a18b43528e7b04c9189e256807d093649dc257927d094e49e493f85e701324734056910100063c442c685930b2a49ec12184bf097a49d400685010dce612a006c66d00063c44305860d0f6208742988379001a568c159903a848716542c9866d26ca5c4c27d84f926be1b9c306932b0f620de410e40ad8492440421e80b5041a084c03380ad098220ec72d858d24ea49ec09c802b048613e42e985d70ac6155c2988b8d017629e2121c109009d026603e84ad0bce440401b84a724f212bc93e849b24ee090c31380ad098220ec24193650b1a18d490097ef24f65c2404c843724ea01743ee88392001189e256807d0c4e49d402e88450e7e480424d9277095e49f435480b31d8e49ec25a8665242645cc142966d10361f542ab845a8e7f026425684a700fa49e424d9277108a12fc25a862724ea017433284330486179c880803724fe000c78884af24fa484c5bb82ed107220cc44687dd26ba116c08f97ef1d0215542c6828d0a5249ac39f8704915761844454845895a129c03e92790c4e49d424d927726ca480404c805d0866090c2f39101006e49fc0018f11095e49f49098b7705da20e441987dd26ba5fbc740858d051a5d54c0193f524d5189e03e84ad24fe129c93c80031e2212bc93e849b24ee12f472d801900da12042ca821d0c1a21122f3c4ad00fa49fc2539279093649dc7ca85e71fba189c93a84bd1cb60064240483b815a1304240462780fa12b42f391cd095e12b403e927d094e49e40018f11093649dc41d860b1fba5d54455927b0aae391490093a70c4e223a800cb7724253f7603e84ad095e49f441d8fcb8bae02522f3c07d095a129c93c80031e2212bc93e849b24ee179c2c98fbb26e1211625684a700fa49e424d927726ca)) (q (ReplayFast.packedGroup 6 0x92c1fb816b06320eb4c1980252be60bf43d286b1019e56541b18996875b260c1d883f702d60c64126824b242e0eb48fc416b84962684a3088d701a608c4124824b2be60bf43d286b10f3e08341099595133605ac1c7895882d71ef420288792d3e21d42d388a1097612e4227846b0ace168c4f389e90e4205ac2c043f793060ec41fb824d0492092caf993c105fa1e7cb7f89a49343198c124824b2782276a1fbc2310cc6093418c89a3292200944d089df13ae16bc2d6896507ee2772012ce8d095e00924d1c24b11af0f5c17143b1aaba260c33189d9207a25f4a3089eb0d6617ec126824904965b24af982fd126a60843d2879f019e0834102959507aa26644d183632b7a26d21b1c409049a092412583190f7608bc90b91f923820d861d783b106c20d8c46b54618492092c9e0503d9306092412593c11306198cb649855207a608449b84e313b540f612689832be61e7c125824905fa08341ea87a52b2a5b24141801528c24f5481e8317124a248c4908325203245d281ec24d126e26944cd8959207a264ac2ac9832d920a0caae8249049600544f58935062e6084a3093d4936326d44a5856f136106460698190a07b0c9403c903cb04355744c1866330aa608449a5855aaba260c33184ed09ca2762c1ec6b311f160ce7c6949130431384496581b8b8e5242b67c92d01762592322c6450c665b3abd4d4ad0bae5e4e3c99480af2308bc01256bd89ba13ac49655d187326082331c0eb0d92198aaaec9832d9257cc124957104964f0417e82050f2e5742aa1c18506815296402886f0831512ebb59728a84b093412583f528954d4e05a9728a66b139c2e29490a5d70fec8254a8187460934124837d06f61e5454052a7845201e40c54e6f8f9660221b5ce6f06d5277e0d589de922708f448947718ee214bc29891088ee3443c29d92a68edf1dc43bf876ea5c70ccc1ea52df8d925c4a928c66d056650f289ec229294a03e2894c1dd218702a4a644f6d9a62173c5c04f378a6245aa767c65f0c9a0a2c3414d5f8ca6192c8b74835807e20d26aec97f0d5a26025cbc7230cf1286601f8123106b20d422142439a32334c68f8d17048632e220dc7b7266a106a4f2c0170eae1d6cc2245b58b6a17342e08d5e93bf0934125875d07a927261128223124d27164918927124224e449295f5126124064808a18938716942cf87510be126f64de83e707ca2e524decc9b07d22d3a4c2d097247e12b492a49678f764d4a4b1c0170e221c649bb4955874e254634a82b892571f1ca2c48639ac63572321c727070118fe93288a924a118e61c2842e8c632e5c96a92cb09224b7a282c13f2f51133e35e86ea887f08d40649154887b037c7b6443b84b251da00bd543002d10e6b5e886280530c5437b40258d663b3a00bc025306610ec4f2949b004a00a421c8017087e5e44c19843b12ce18fc31c86310c86255401280290872005c21f89df02b2050489e912b0a5a44a221dc02508765e4c4a8443b804a526c4e44025aa86270cc0d89c9125610f427a84cf2a86270c01280171e6e03340d79425138a258c21d89bc887b550c4c289c2887710f421f850508da10ec29d9130a17f13dc28089d581c2135a4e6c7b7032124aec1e892b139126fe17482e507de0b72495c92b137d10ee21c843b087a10fc971492b930a25442e9852b09ea133c4e28963137a24ac23680bb217d26163e489510a56177c2e989c513aa27344b186ad25d611b44de955d2d1a2614991892aa17f10ec21e843f217e155c86149bfaa86270a4b1c963137d54f61f4958d2a7a569298ac0791acd254698a8950a5d710ec21e843f25d54c562b689be92c717844b152eba62a155c98352e3a5d6155c9714f6789d63d9ac1ed5433067270cc0dc56f12a1603e05d86f8a7e311b49f8501985360a1480c58038e8a1edc3b557ef853e18a2be6c2110f615f062a7815cae5f1c9c1be4dcd869e37329ccc1e12731144e2fc85f70a25571612086510d36571412b4b6b8f964ffa5afcb5f16d55b3eaed871aad8f05a427693c6ad671b3425a84fe9e6f009400b8f36ad231f2c2144e3b9c76094a1cec727073959de9c6844284cf199413353759c5e4dd2267c43b087a1af427784ceaca30b7ca4c563f845a34d2228c22900f21142b1bc2371b8d52f60b28409297a5632b18c1af0bd9582611b95bcab93124c98755b7840a51eaab9c2052b79337635f8cdd11f95346a688916aacb0fec1745561874e387aa12c5d728495576364843b087a03ac26b55438e4a5b3aa12c1a12ae54d660759358a8130e8c214527d87461c9c1bf8203219d422631586370d12097a83fd4e9300e0792811c4e70d5a408a83dc7ef2ae131ae83f908896132c249af4b5f87d22d7a5b5cb5f16d631aa373d42528110ed63a383b4815b41ec03280ad1b8a037c04940ad812660fc032843b20f6092458495cf28f25b3433b80ad023251b411a927c815b41ec76b87ef02ea60fc032843b2cba092458495cf28f25b3404880470cee104c37380ad1bbe5f54a97927c9b8b55c46e28302aa5f073448a55158f621664a8a507ba0f6024aa8ec30b146154563828526aa272f8c1868baeaa032fec1888baea9cb13cc37654d996563f8c5ec54b78b5617142de8b8ea8bb541416e535d9e220b9299cc26300063ebe25684951f5d41ee99c907b081a) (q (ReplayFast.packedGroup 6 0xfec45f904b133e0ffc4b2499f804a25c406880cf062222fc35a904b07ae27bc4af87bb3032531cc0b88751142126ca474971917e033c825891d12e20ffc49c49718d9a25ac4ac8927004a1ad4490897110e623cc35697a492e3569448d48bf835e512a429c02501a2412c1eb83afa6a6531a1b2c9df1266509449c94cf124105ae9a992d0819f512c82583f910a605acbe2904b07ae00941b2892d126a249c2fd86b70f7a5254a48887510da169c450951929b611ac4f789390b7e16b449789330342277c2cf89250a2a033cafc4365a0960d941d788bf07fe27b245fd04b117e0ffc4ee48bf804a412c1eb87bd25a2525443a88a12dce52421d7d04b07fe26e21b2c365138e0ebc4ca8249049a1cfc4d843afa0960f5c1d74365a0960f5c0128365136a27643db981710ea21b43f893df117e4b8c039897d0492138e34a82ba86cb412c1eb8365075f170ca484365a09626ac1b283f3133d0d9601286b709c61ed411885f501a2102c1268249049625c44bb825b25c646d48db83af06c925c63da82310ec21a544d289710c11269612488cd269a5ab49ed485382d65f1482583d7004a09244b58853061a4bf44da83f307fe08c44cf89b913161d1c3da83ad132a0c9434a82b9070a252c0b289712d6d214e8258025126a249c18383f307fe247c492893912421d1c42983ad1245214e82583d7004a0e1c192885310f125ae1fc904a82d75f1482589a512d605ac1fc895882d7412c0b583f9136d05ae4f5904b07ae05aa4f7c3ff20952696be289eb20960f5cbe689a513de4bac4db816b82d652424d2d04b07ae171ca4889b707de2692be6d04b12b20fec1f789ef134b264c7f189a4af8b5f14a2552fd804a0bac18492fcaf8b412c1ff8644af6f195438d4da580da3692a50c7b929415e6605d93ccaf03170c69a4c09af02067460457818e2e30042b88ab0a8730964a1c866d00b52ace559957cadbb03a4015567b8196030c9a545d98ef61c04b3d943281eb145407a85d92db91ca62b08eb90e520cf2000c00100160532bb9c68f13ca1d540d643c387861002ba5c3cb03590bd635b82f484a30d3c12857358a8650d2b8fc5d30c26080c07a56ff8d2a5fc2811c5c3204520b61ff81ea84cf20b413356fd8e021514a1856d38cda092432a873926e260b4b4ec6a70c8d588e33682b30d2d1a1eb1587d511ba588a342c6870c321a126f2c0311bc93a963378ea4a3070e4cb4e4017802e460a844c017211155d600b95748bcf005c2f34103802e040a60ac0171829278600b89e08e27005c3894d65802e35923aac0170ea919a600b866884bf005c12f41a9802e06a2af3c0173039567600b959caa5b005ca96468b802e1a2aaeec0172ff1537600b94dcab83005cc265595802e6112ab9c0172f0154ce00b9532aabb005cae0419b802e066aaa6c0172e69253e00b894ea717005c9c55509802e57729bbc01726ed506600b9418a9a7005caa654ab802e534aa24c01728914e9600b93a4a653005c99453fb802e4fea9f1c01727c507b600b81ec8e9b005c3a65363802e4d8a9a4c01726914d2e00b934aa683005c9a0402b802e00aa323c0170c8d0dae438886d10ae217c1b55461a6ca1f74be99830a8b7005c9b886a713c1514e17c82e4a8131cf48f0c28304925f3c80e4989893612b48f0415b82b610024a1c943128e0e5c4c4494387220e244a153f18e4a3a4a9d0c79f0de14e6610797cca00309341249000a6a316dc9f8533580864e625afc0452f8125be20a8b5e907f20fc4b74ac587d22b12782c01f1e092ea626c8ba89ac70a146b146fd8c021bf2195c04106554b8e1849824a413029cba549d78e52275a8fcc1a325c547763e59408a28b08bcbf444038bfa100a850c4ef308511ee360847a9c7b0c1471e4ef7860a3bda7b7c3051edd369e1828da69f7f0c147df4fb9860a3ee278cc3051e313a0e1828e829be30c146f84fc5860a3f127d0c3051f413ed61828fb4a0b7005c175802528a536b63378daca07b0f8cbcc4ea78882416a4f4d7b73125279e115971e93b70a8c9d049d78c6e5b4a4e2c5c31d4d268e2e597c4934319c4a2d471f844a1c7a4cbd4792bcd260e431914522be0a4c80149718b8626e24acc02512b20c3418889b692b35dcc01248d7a5020034850489181c2224207cc07901f12106319863b0d2d20fe0128307061626da3c8c7c32a111c861d689948cc70c3c99a4365908220fc0ff83650f2116062dd958c89c71d0c3a287472df90fde01994aa87631f349d943ad849a09241d2972e86c721d4450951886c30e9cb484025930609241259447004905ae0118641090616ac2e285c313d225ac2ee89ee819f15644984025804a260c331955d28c213f2012c98307620094b6498211342138ca308936804b0ec481e8983004a0934124824b2d9257cc9e082fd123e1e94358879f126e033c1068205042656541ea95bd0f72249c1198925124617d44d1816b06c624e449089c5070e5a7c2d685bf06c10d8e119840907fe248448e8387064a064cb4f93510b8216bc4988361925e03d4499416b88120934124824b24e248241b091dc804b00941d8903d13060934124824b2be60bf43cb879f041a08141ea816b12ea25dc21689711d660fec4ad8fe3130105ae4c180251352092c124957305f900961d8823101de17d44c186630492) (ReplayFast.packedGroup 6 0x24d649a852b0a9e152c7898e2c926f11a402d848b01363d543008603068624c4a2a9251126e390c7198d771273155c0c48afc926f11a402d834312624944245809b070a3d5430083531d1211cc45f89338aae2bf2498ce1306a63962234c3850916026c10b87a704b20e0449983511eaa1dec4988353068a323c7218e1d0caa1c0c38d833d0a56152c00d8e2d08d2194c0208e332cee23da498c3850f4e085c12c83811266122c04d8f551d12383c2988187068e3994381833d003624dc23489311cf124de1c2967c926b1e643d397b70e8124ce1c287a7042e09641c08342926323dcc33941486870e14245809b11be56d4b3a8e65068639b21a8c3511262388c1a78e2692630d4c1aa8f2e86a339a470783511cd911a630086030cd611a2497c55711ee5964b0f492d85d20b94493c2d7080124961c58cb29247248c1cb839315d1248e555839517c524860228156923f19b434b491d9a6223bc58247f581021fd40a4491b9c660d3478a48c191821a0a0a5c03f029523de2ab93a691e318042ff8f2b1e863f4a477c56f1a4d2306148828b1cc122fe0c281871b2122f612c9685052e35f2451c03d22951eae18791de8917122c2ff8603114611fa245c7ab0bfa180c27b848a8f571eac3cc88bd0dd5091e02b8059048d22f647786030bfe22fc23f88bd28d623047d948ef8c0617fc45f847f092e12449c888bd28d63e1a46ac0590c8922fe3cc88a3117a22fc4608fb309223e1a460c4a9092e3daa245c48b0946125c7d1448b9f66122c7e348bf8c5a190431e946b04bd22f645e8e0909323eca45ec4af092e37ba451c62d0bfe180c9f3848126fe228c7c384af1bc5228e25484ab1c11227e3d295f090a7170c37b48138f821bba406c5d52fb91fce0ca85f701a64dcc9a847298022500a390c22d027e171cac7958c8e3b1edc2e780bb13cd1be62e1969e8de354c475c46e19a1a15bc57c46458aae0614091857511621f54452965a8b031ca40b785628047008c4c6445187f2055a047c249011d0d8e257924684b70e2c1ca872082f7252c1c38946819f06542c0408fa03a25e2011c025011e008c4ac80cf06220c24378897e819f2564012893706161bc448f4023819e023c011904b004a191448f8307124e2a041fc83ef25d6248c48d891d124a24e40b5c2212ebd033e04780232096009411883090c8a4bf454083f907de4bac4b9893f12b625d4baf89808047008c0678025126a0c24322897c819f13bc12d408f8c8a033c4bc801d049200548f0808f15021cf4431894322bd033e126801d049200540b591e1011e1cf4067972f06c62652067d1e10e7a033a0b5c02308a205ec48f89770dc226043db802520960f5c0b546e1a0960f5c3bc936d09de25f4a48871712f511460bd864508a21b844bf891f10a625da370c6450c6618ec34b91e088a34bac322817b004a093412486f923c2502433d972f06c6266c491899d0d6a03443d986e111ee1fc422889468df3247c012897f0d6a260482583d71aba4c8cc0c895b07f225da2f1c2490bc51bc600e8015074e0234b764645803a092400a808d0bc70aec2acc73d056d0d9635688f882f713640bd86612895096e3e6936c82f71364011817b2dfe096c49b84e913d5096e27584e7126905ee126824902f6096c8f0873d0e660df41b1899b124613b44cc4363804a0924aaa425b92fe247c276897c82f713640118249002a1af43e386f10e7a60444c18978819f0924431839322bd008e067802302f60d8c26c84df0c2e26aa0bdc17b0046033c82583ff0c8a0d8a0bdc023004a0c3412d817b019e009c00a976b09be5b3c4a98157027e41b212dc02304b6033a1b1c4df09d227620bdc02302f6033a12dc4df12c905ee26f898e804724840118363126e09244aa8023209605ec1f7892482f705ec540892282f7247c012824d003a092400a825b064a46dc8a3808b2031008e49680cf09b624d401183650c89008e48e89c9124e156448e836512721edc012892d01b2033c182904b07ae102c01186410906136c49a891b0bc624bc2e9893326a2065445e88c1113e203443b88132dd205ec20e45e3aed618cc00a852b089a42d22acc92d06c624dc06784d909b6616449a4365925a033c26c8365125e608c26d893486cb24b406784d90c66008c32080150a56120c22684db126a178cbb590b486c75af4067d04b07ae009406786b506c625c418880d10ab20d94c0c94c7095e60ca2acc23101a20c443dc88a311321fcc46388ef01fe1824257958886cb25c406783650e3a523c1b180250f72156447b9589092e126c37c47638b8a603a38ec71d20951566012904b0ab21c764ee83fb1355156611880d106221fc407f87b9119e182424c948e875f14542b14365819e0d8c3dc85f5004a1ad482583d708160ebc4968365061e60cca4a823323be16fc2d6876310ea21b4497893311aa228438e94db089e1564ad5893086cb249c4b5891d06ca24847f18924875f033c1b180250d6a0c44118902286c70094067904b07ae25c406889a506c60ebc4da4363934a00944b880d1019e22fc82583d706c60ebc4af4363934a267c067897111e2009406883110d6a412c1eb89dd13721eecc0c94c7302e126c1b148f18c82033c011848320962694012897106221ad41eb885311e25ea44d949a5a0960fe4a25499fa096)))) (q (q (ReplayFast.packedGroup 6 0x5040a18a08980327fc520813f14212eae0cf81e496bf56cc19d816d0c852ca61a99168961306a42d04aef840e086408c4ab185ae1aaa2cec7550b392a063ca87a50ddd28ce00d8a50943306b410e425b86120c4c60c417b84b605ea4fcc7252da127d65fa8bf90ade2aaa4f7ca3114b60c1c51049ed91ca0cf200ec01b003a0064344977293d71d542d143cb87960b724eec40f13ca188a4eccc8718fa138464249d1834e068c0154611b04e11a2307c6110c1e080caf249c98a8a58b24e0d0952482123c91f49b9a7925e7492a8489248d26de279936c827305b409c49b58f8e1a54a2c49b3874a55624d8c38b1e1d19a633495b885b70b6c0d394f493571f0ca7149a58aba163c2c8862300b65f9a4cfc06b00ce08724cec5413029266eae78b092a6126660e1821c932b153cb1c498f8aca05bc0ae498d808a1a0a4c0d34b02aa37da4bdc0af043925de11283952c4d25d617c973e92e7042c082854d043925c6206927d12362394b4e496b8f4a19cc448846492cb25940c4818521b1259680281871fd9016e02d8da492bf016cb69495b80b63a924acc05b28b5255602d983a92a7016c970494b80b654524a3c05b1755250e02d89d0927f016c59442c780b60b1a49cc05b1a8924de02d970c8e0b016c382493580b660b2498c05b2655246e02d984a9223016c75a48f180b63a3a472c05b2a2d230602d933a917f016cacf48bd80b656c243ec05b29a51fde02d94168fc7016c48847b180b63f7a3d7c05b26511e9e02d93f48f43016c9fd479980b64dc238fc05b276d1bce02d93628d07016c379462580b64d82311c05b0f61087602d821c8c070e146c38eed20a5180611283e5294a1c7a2ffcaf30ad62bba2fec5fd0bfe300c2b78c008bff15c4b5c45fd955e2ac42b58ab48a9b016c0e186f28a47016c6d284648917016c351945a88e7010c7e0446980c60acca58445987d25a7a225c6370c5e1a5a1a1c66510310846bdd814d8ad615c457e405b80b60534565420999ce15bc574414d80b617f43008e6319010526298814c81371f9c6f2407d8512094a02dc2090916026c7aa834300fa24d439e844b00b6188c7448e730a6a00fc325844310fa1f64460407d88d211cc22c805b08960a2c32682110916026c3bd95b50292152c32c871b0e0601f46c5446988e6116402d844b08d20d0c108848b013656d47aa814905161934291854d1ae2061476993ed05991536145864d095a23c46df8a2d2cfe061476a80bb1431148e6cc8de31f0e0614b36939f059911ce239852308d2378c22c844b00b60a2c32686230d06239441296871dcd148e108848b01361164225805b05161934311877b2b6a3d540a4854b0cb2597438d86830e06237478e891b0faa23da287c54b2a9111ce220845900b6112c14583430a463c4a234c93104210d0e108848b013656d4239820884230524245809b0a1e1164234821106aa323c2a6854f16be04ac04a81dd1bad084622c805b089611a414582111eae0d0c29889351e263d42234c50f08b211a4108805b126a3a2429886010c063c7c7448e791d2e39cc47b864f007e59da287c2090292122c04d850f1b2635f46c583551aee153c09596391ae21cf42a6450f88b2112c02d82970a1e11a409d807d0c923a5a287c4590896016c14b86230c9a3e22123d85111c901f622582470c46323c03e8de488b31cf410443518a5e3c4a166c03300ae0a240404217856239aa108c48b1eaa026a104d67d041217fc30081491e123d0c7a082111c4614c4091848b01361ebc3d087990c06085c2a587171e6a00fc1a88e690f4e517c79d85572b7e21ec00387d5114a23dc2878ea30c4a1884a1c82b308b252cc00482eb059a5f64ad942cd87560eec1668ecc8f4f194c298848b013617f42ff88bf2c62286210bc20902923c2410886550e06122c04d871b0ef60d42108c655041205247848703049a122c04d87af0f42085c3cc82110f4e56d446f8e4f0a9e0e041e9871b28720b5c00b4149841205241a583491cd21cf4234c48b013617f42ff8c8f0a9a153cb4c8dca82930c8c23489c108d20d341048e6908d20d34090848b013617f42ff873d08963d543bd805b1d1214c449796831afa22f40188057030a37943f187e70fee220c0a48431035e39cc2a585ea926b122cb38809a926727d40a18a329263122c04d877b0bfa17fc0f085ec88d308241a184691c4611ce39e8c8e88d3122cada809a8727003cab5434384123cbc39e8e270916026c2a785fd0bfe1534b4c8ddc852b27e41c389fa8413122c04d8f5508d20e1410b86010f4e180c104829508e60e4c1a783432b6a3d5c1c0855728aa3d4a1c9c48b01363d541048469052a11cc1a986010c0624c4a2a8e430aae38ca14ac603052a0a4c143844b1d1235f42ab945f1cf108262348393072e0e143cc860104124f3c57744739d12155c239446988d2122c04d8f550c0224d41a98e8908e6061c499493588d2016c1c287a7042e24dc1c0866d2db619541bf87030c8e122c04d87a1042224d470795b52a9e393a49ac6010c060e143d38217126e0e04a2a837f0e06122c04d834f127224d4245809b1eaa18043bd83511ea63d5c2a785571812025249cc34f0c02180c1c287a7042e24dc1c0945506fe11a402d848b01363d54159893f0ef6364c7a989391ead24fe381848b0136) (q (ReplayFast.packedGroup 6 0x5844f0901d1d4923be477897d1ac23c24a3f87a707524eb49b94d6192fa4944a82944f07520b941f7973f26c525f63e39729211213d4a2c86eb23da1ae490393ff07f20fbc4f085f112fa4eac7ca891492fb54149a94161a81225f2047c08f02c23584734c6f90bc6231a6bfd73f00325c126b0c1612e52023c463c695264522fe05a8dd728d6098a19bc2d7066e0f423b2ce69137a31c22c5d64905750bd69a5856482c30584825808f0c0a1f1c34a88bf0192030437c8c292be2516484486b927de27842f8978329461f1c4db86950192412caf886b92112278461493ef021e1364af49459292e5d0c06380c105060b8c15d82c104b22684b82818d00a24664ad386050be235846bf8631232a1ed430488c727be0bd483487650b1630fa834d3a320d122fe0b082e88df30ad4bed41618df20b7ca49808f01920f5c1c283a70d2a30a4af897db0576136435c86bb2e8a09240b089e117da569cb4f93508df3023c34a808f117e1be412482ba8df322fc04783a7070a045c26c87c707ae1be4af890890d7227845f546f98f8e045c26c83d72be2422435c89e10df2358245fd729070a023c1d38c290222042426c87c72be2375c84486b907ae278445f969f17d71814574857117d522fe04485a72b4e3cbc45f815ca7431ae400b539f952e0ea29c8c0af05b947167c39033238a0a248b6537f969631b41f48c8897af25bc5eb53518c0a2fac2b58ce6811f4d4439e97cf011d4d4639e9350a6e70b949d580db1e214dc6a65948705c94d463e394590dd6352435c908926a2278480e86051d4947b63e391eca6c30a6c8d75351a6c223bc9a8810d2a0a1b94928944f07524d8e206935d0f4d4d869a89505021a1f1c1d493ff07de1baca2c9353ae7e0b928f6ce970dd523bea4b83a88dc3181437085fd1372465447784db050a47b29a8c73d0dd923bead485c311dd4ceea8297cf0eaa1212995c72525054ca676c93238f82375caf190890fc6005a736ce6d0c454c66aee87a6a5fb1f1c844514984b2007c031954b133d406ebae8338a00b218c8af9005051e45226b1c6bf1a91218e4318d6305360a6480d4e679dbe0a1473352eb877e0cea971c0b109014b864cf827ca04302fc062802a9f0f3e1c810828520214b4611284209af31d4431142938f3e1df2143c01f25a20a4c1438d78a5bb1c0ca2452d1803e36341448e66a53f5f643965297abbe149478e529384b209ec948c01f28714a1ea98866b2d96119a940c635278949ae21a95c4a40f2784b165205a7ca54ba378c6f10e7d1da63db876929da56928c5cbfd17f2171c5955051a316414415192dc93db0f4c0d189ed079d0b0e16182629c13382410e51438352622a6b8c0d929791ade5fe8baf17962fc45de8bd917f22fd43da86b722852fae68d8d1f0df23392554caa917d5302e6058ab90ade3042396c7f71ae1180e30195ba8cf31cb433c520383da27728f0d169248243d491491e922d247041439228a3bf103c10e51b5a096005a5d0c0332bc116a62d48ba0a36312348635153926a56528a5c4832181451e555856f17e944be94f90a5095a4a4a70ace150e7d42d691d9029052e46ea83cd16124760a8c8144161ac920584c2350758e4a05da839d5e31d253db6ad78f6ca0a727042508489212d408e3258649248d406601f90d69fbf2c145748a93158a2bfa7abc10b1ead3f4e0c381891fe13f1e1148a129f671cbc1bf4f2b9e56329a7d1c72f07053dd611b8f749f133d5415b4f8785360a3c8a94be9a6920ea2554caa90ade2fa27b5c7f72d993d5e082862526813d5633689309ea70be415b4f518206098c45e4f438eae1d6c60a4f41a4d64e1279dc7a9042a159a79ac75707a93cbe0cd81e49e572c7c09f8ba29e3b1d748d84f158f821baa391c72305013c3e0d1821d025e0f5250eca1d071627ca704c0191c113c26103821902251e4e3c993a09e07267c13c4eff846a0792773d43912613b56087810704393b3632682549d6b019c13f4d878032361a752caab17f215c45f94ea38fee024274bc3a92a0d3a3e3df891a978315bc5e04e898d7e0bac01284130f8e07b43114e79845a3bfa739d43904fd16069d78580924b31dc4928af29b0f003c6c34e6d9e061cb43234e6ba5020d348974a37947627dc1c78a3699ef33dc67d8d038ade2bea2ffc5ff0ae215b46814e6998e2326c37c8c969ccb16f4b4f4e63a98a0f543ad86468a4353141ea875d0a41398645e94309cb34c6489b4e43a0e641e424990749c67256c232472f8e5e1cac3234e2d8eaa06a42d14e2785d60094711c6c70d8627824a1c7bf05d6009439a8943002d387635286229c272d2c6448c872d1e31f2707c7350e76188a704c02102ed08261048cea9bdf5abc9438afa9bc732bc1c58ae89bbb1a2c3be4d99831236626ebc79b0f5a1baa6e5d293252e122494c4dbfa40a480c24492069b4b4d948604d99830e3fd26c9d7a32085270e4e185e89b23096400f821d269224c26c5c27f2a5a4d2410e4d878036579a239c2b308e535f63de89e683cf083410281e6906b075c0e5821c813714ec0c28ed3106a220c005809a9aef1e7c82580430216021caae957307a135c60bb821c866f0cdc3234d5d83da1e826a2c2af296532ce11d8118991f50e41404c81825600aa604c6590a8a4a42600cc01181227dc0a289f09813) (ReplayFast.packedGroup 6 0xc241898c30810b010c39480cc803b13d43e38085003a1c9c20887e31eee35c40a694590dd61aec8da83f50eca26dc06380c112f209249914979870640744bc9348936f02140a69729264525f60c9958c8ecb4d54308cf230121053600e87271eee0534821868f0d12021400e8727082251fcb9487a0829b1a2400e8727082202143f18d712f9e005a042c611003a377c7bb87c71ae226dc376980128b21bac35d86b9010a082c109817102da0534a65973d24123ecca55414d8416043404895ad2f9e5414b8e8f232e260fcc4be40858e4e5b941c284d91bbe10448008383307e5f1ca13801900ce5cf48a98ed5031a2fb44f085f1010a0b8c9c881ab0bfa3e54bf5814d0ec902162f880b507ae0b7c2009297010a375c5f55153ae26481c4bec9e112f9184600e87271eee1844821c0c701821cf48344611803a1f1c30886e512361044b9482e50d4e454a7b5c3991595184600e8d710822184410582032dc63dacb704611803a1c9c7bb8689304e1f1c37797fb1bbe0e0c8eb8611040208d408b92092e2a0b8a4b7c96f208547b62549258a3af3ddc6b8801d150251a2834c37f2db64d22821d5f719dd3eceb8a904a86f73ecc124837a9eef410c834801d0822041c060824d018e4d24087821d1eee04ccad9508995d204fc5b650698f8e41a43759459003a42241268ddf05d23cbc9b8823526461002834d043003a1c9c3e3824d082241a2844d0430f8e00743938d7108224224a2c86eb0d7254148eac2e51e5e0b72844c7c7049a41a684486e50d1e188c472864720a31a9c1725043849a1f1c37786ed0d1e4b727cacf6d20a13dde1de83c5878a0b8a250c4a1213a522484c44a189424904256925c8943129c25092469e93411c14d917c96e72dcc24e84a325593cbe17283bb05d13cb69b282e49e133ddc8bd4ee3a2fa3c4c9524e67853a4aea67fc92317791d963b289bd19fe0fac5b74dfd8b4a5cd44f54dcbadb653726b8c39d00392dce95e92a509524ae256fc2d507a9023e34a9328803b023c00e889f8d2a227c7494925924a2dcc569838715bd2dce1c7839518b11b86b028387072a2b6a00ecd7116e60074344868f0dc2104cb6486bf1cce3572370cb732852023c00e8b731bfa1b84802801d16e625e43448dfd0192005c39987170fc6025445f46e1a8d61a243e089b7021a372c12586e09d130fd416e4dfd9bfa2dcca3f8f09003a5ca404786890d1e1e846ae87251cce50a480289f49bfb2dcc00e87c11d525ca404786892bba372c3728dfd0c463d2400184ad1bb137f63998b729b974e844094dbf89264aca19bd04b066e0f4a370c641004a4f443704927a57e4aa424f92b882c304cc10e401d924e03245b987c70d121a3c0b084130d7e513c73386ef305e568c00e8e8882c305846b8c08f1bfa50ba5ebd22120860a3c8e8416182c22dcca1489270d1e03240478dfd200a36fc1718ee309b21b946b882d717ae372a771c7c720961bbcaa594490e0648226dfc9270192023c6fe83d71b7e13646e5d18b17f25a7c5f14dbf924e0b7c3e389b716e650a4a3580c1011e1bbcb8986e1175d058649380c10f8e26dc08686ef2e261ae45b9945f020a042ca35868f0d12031c064808f1bfa0584825864713c219a438097410ee2372c4de8cf682c3249c06087c7136e0434377971316e650a4a35808f05be058401286e19b7e26e417691d523b6127c8e94161924e0b7c1eb87c7011e043406089b70dde5c4c35c97fb16e6517c082810b285251ac3478689018e032405a8dfd0c8e278433487030e021004ba0877107aa06342f889b90bfa1b840b08cf69ae31a3c3e3904b2406454c7968d7117ad3586824922d051e475a493c08f1bfa50bc5b989272e5251fc78486891ac251d44ac82e49cd31c944fa4d61811e35841724e6785a6524a493c2e916e63aa43e389b705ca4d9448a86892e52023c6fe8e670be2249c4f04e679d521f1c4db82e526ca430408481110dca2454928944f07e648140ef8e6728ba1a9c99c86229ccf1ea4392929e9baf56bcb4f4d719cce007a6b0d0ab1dc642a26a8cb2b17fa0fa45f14ccd81b60b72633d045095a41325b9c08f20e52d465b98b5118ee0f7c6664b5196a20f946334b7396e62d445b34c4fad7630e42448fba89e7172c2e78d5082c313cc0b09661044a173ca9f4b41834652aa042cd3118822fe46758b810f6e173c04248ef874e100228fc3390a3e0cea37cc74711fd13ce1838c4e82c32d041838b32811f05840478e69011e0584b9488c6811f023c34a8160811f23bc0b0808f1ae21be43e395f10dda043ca2c8dd7300213cc06080c9292e13d415d82e31dce25d40c681ab2e562e04bf58d609ae323bc17444f389e65bfa477c16109ea023c47780c905be524c37c94e50dda043c15d8dd730020f5c3e383a71dce10040c681ab2e562e046b0cb01197634446208c851eda17ec6b848ef91de045c279816109ea1f1cb9495f12112516435c920713c235842f882e526ca24526b0c23507e64dc247fc7b72a8223fa477c4f5011e271c0b082af289e13d404787c7074e30a408882e52be242248cf86b913c2481c6b0973f11de00845864d6187e625f62f8891491df35a46758c8508023cbc2d38b01300a1d1c66a4161a73e058200ec01d1da9058639e88ef0f8e13d404797db28b21bac35c86bb1a92))) (q (ReplayFast.packedGroup 6 0xf043ba84010ebe175ca4d494b979a2612394d1611e2648ca373c5370a7643e2247c53b0a5e43da213c48f155a287424786e7084e3744b70908f1d52120cc4995a10f4a1e5cbe391d507060ea43a04427891e1b9c27a84270e52011c17286a90116018c4a591f31af12ab605982e4884f109c92e86e72132011c2578c9324b11b9e3738a1d812651b42478a1d19651b568c986d52105289660083171bdd27beb578b1492971ca470e8482918b2ca418a830b18311b9e25080ad09ea5efc04980df2dc2434c5f6917c884f123c27a894b0dce3aa402389ef144a109c4624a1d81b635e2462c4f5091e252c3738ea9008e27bc5128c2f09ea123c4a586e7211e3aa402389ef144a287427a848f12961b9c754804713de28949b288c52a0e5262512c7290116018c71791f3144a10bc48049ef8dce011c4a584f513de2bbc77d8bb3155a5d948478ea9143a2c725d9d091094e48c24f7c6e7008e423c754894b09ea022c0319375144a10bc4f78d5a955b08f47514427a8da109c51fccff05c92876a83989293df1b9c4a5908f1d52011c045806326ea017c03084f517a6541c32184d5155a2edc2728a1c8dcf252c27a8a3f2156128437396e12eca0b946d28c472eb22eca373c4a109ea123c4a589ef215628fc83d8617144a3cb414682992b421b9c234915693df123c04989ef185f5d6479649ef93de128405680932dc2252c27a8f6b181656845d9d893176630bc2738ae093df12844a584f51e1227bc36c829d17f54ce66388acf07322efa994cafb18fe04fc5bd530fa44614ec8755097a2be43ac1a6920e9af30b9435489be8f8b1f146bc4f6b9e5a123a4a5c4f501262bbc77d96e11ed658cc4a54f6b8c2e08ec4ab8f1fa65e5ed4bd64a3f815a12824a5c4f5091e5414049989b1e3e252cad097bf0941252e04996e109ea123ca82989b1e3e0ea4bec8a3f12953c7e9b29713293223142504e1d815a56844804cff87de5992666d6eb126932463508e1c989f1b144f04c218b32154a605c0e119652f06b378afa92971cec39384112f92383c49a894b26f23b5c75d83830c5656cc3a9871a947f5f64a8297cf01260ea420887190e22253c70798930d4a4cec242867726f65752513ca2709d6137451f4a27948e137c6484a25944a13a42738a26854f0a9c14c91a6965331e41838c2095533b3c3268e3492472ca487a46b799fe248c7b58c6c8a373c7c75d86c51121123e049989b01262bbc247946d05ca5d9465980db261d123e84680932dc21adc8478bed09ea123c38b85fe891f423427a80930d6e0b941748c4f176620fcb70908f17da5d340238ea9118a123c03194b30c6a2aa459184010b8a0b541e0802b0a36425c98f4aa9a8420fcc666448f9766123c4628aa918162adc9df8bc0a61f473c4df4c3780c630dc733c91b1ce5313ea5a89c1859e100235bc09315de1adc987946d04761f2c659976508d210b406d873705ca0fbcb9f8cf68d6f270405680932dc22fb4ba684f51cce45f4a36823b1aaa1f2cbb2842d070a2a5c1f78c4f0d6d399e0498e67261f270405680932dc22fb427a917d93ea082418a955e9ccf51b46aa95fc987304b44904a358e2a1e82247d1ef1872123c51a4bc59cce45f25d3d30f178a286c1888ba6a61f4c3c184831718414c3e523830b14554bae797833ea49f1ffc95351cf8d4e1a8c70750cb872e2bea84bd30f0936432a846d1cf212e423484e5097894e123484b51cfa132493c24d925ca11b123c92a4d4189b63502845d08b001a473a4c4d1e71312423295ec5c517094aee3c494f0a53f081426b4f3b9e7639b283dc901202f0b94623d5a11b4930ce81f8fbb095a28d25e6cbcd2a3e4272550d017176615c4550956c979b124c94f4481ae26120c24087591c1d2cee83d95a096472f3459d8315164523165d988c52e3630cc26d8c46a5735c4c959c1a50c454a7e24d9094a21f0b4c8874bd380c2018c321937517a54a5e05982e69ab748c48489229245e48949a3915e989b18d431686968bff17fc6264b1fa6ca526258ec0d72e360e6446245ff8a5617fc2fe83151ab62c7458f4d5b8ada356a67bc623111a3c42626cc4d19ee0c542fe52919a3a2fcc18a8ce4a3af067c9c84be59c8a1334b324bcda3ae2dd2556caad179a0e3c5f2438d871a2fca758ceb117014a2691190eb0a6a48aa41fcf77107d3cde79b90d6971b2e445c6856f1529454e8a99244a407253c26a5201a8320c0a40ac8152715475e591830716852cee591830b1675454e8de828b22c50c06aff80632bfa037c180510f84ea191a4cbd5310cee265a829d0fb22de0d3490e5043a5de468440b91a125120d3489a49dd8f8e27724b1cf7712c5375e1158dd68bb315042ec5001abe655d22f3c62d0bcd2fae2e78bea9f673ddc9bb4f959eee4e9216dc70b25d5038e07182da901b1f0c4064f7b89ca523a7bbd6c900453d362c6853f0c5a1214010862f0a4d3c8e12c929083e3067c0f84dd78d6a3d325c4c3e3171130ce18a8c329ae30074a874beb87c6558a5b9c24d2a65228e32f88a289e7569c2798b909383414c4e0924f092a42624f7cf7b255503b6076821c936f26dc24f9200936f4adc24492bc866f029c16f8d810056068c19b492796e6249a4bcd0ef22c60d3490947658a5e14ec88744f5803a024a1c6cc3d19ca0e3465c414d93de) (q (ReplayFast.packedGroup 6 0x1f1c3778ea50d722782822d51314410a9614c82a5201935862548d60a07f3c742f65005a09a476c14792309783488c822828f23a508461088bc0976b11845da89f891cf239c12949b7936e4ab4bef92a49fa717cca4241ad803606b27e0c6b7204d3e0626b84fa9ee33f4ca094f6b89224952784c6a70ebd3c165fe94a717ed19cec1f86729dff1dec2f84ec784962562751c01d09f1398e347868912b325641c84e59b05e218a725c62312221b2a721c4d51c5f03a4a584983a2d240bc14f922890c7260c80288632b2d387648886468e5f1cbc1c04673ab32118472586730701377e51084e917f13746090832c915b19b44564427884e488a0d6c019035a267a6e3d6e52851362635186a70f31356e31293249a8f08acbd34d43a962006c6a14c338ef630221c8c7390e661e8449a97b687130e446198389072e2b6a6a0d3790fde15842b186752b45341e32a891e986f195cb274c3395560e2c5e5439198aa2b2c1c88bbc9843058419f4c19867a4ebc8e645bf89d6139c52245a98b6a16fc2d44bb7976e33bc1f58b6c97a71bec93544d18e7624d42684bb787ce0f945c245ad99de33ac2d68ce889c3346c68e8ce509c2342a5d4d5f71b1232224dec9bd19c9099e2ab8266923349c41a6911a894b24645d484a52602129c85c44e189c21bda4d1c9a3172125ce26e8d368dab06a497144d18ebe383a180c371077a08720ecd5670da907360ec81cd0439035e04980d70826103400e97bf01ae10442068301285e3b7a180d60b01af0c04b6680610126010c4b983012bd20c04049810d3136035c18096cd00ca01845f68093003a1344bb2917c89a3035c39e830101260434b66806500c22fb40218fc113ea47bc81f849f1f75035e180809302165b343fb83012d9a01940308bed01260434082801d00863f04be784d10896195439e920301ae4782268c01d13ea454cb5d849f093a035c26898930d8215e493240d781ae4cbc6a097ac972f06a42d24ac3a096076cc434ab78346398a2d0c7550b412a860ea81c90439260620881612afd21f68b980cc8f631e5421441b5836a3e02308cab70f622b0c1838af482c304bc0b044f58eaa188a213c62922bd0c0627a840d0602109c04997cf2a0a5f64088887d184224822ffc62502b913d627a8301008a5f640ae95db124113d6180804517a602b427a861102ba049c5f685fe8c230c040228fc101262f4c27a97bf0b0f389c4464301ac6618442c384f50f92024c2258301290a5edc3bd82e88c23024c21385872a0a13c41808bd30f925214308840d085e377c2408bb7186656445de9577196518462c3809306021f242138bd309ea26041d486112f7e541c44649818126161c1808981130b1f246a3498197a602b475c8411084e13d439d97d505ca473c4c28c3718664a44555856d17e91ec618a8d068c231ec4bea4587884e024c0848bd309ea161c30892510e72112c39e86552f9e51c490097be8c23024c180858713021f2c2138111085a1ec45e98b970602024c4c0842717a602b43e58aa1152e1094088842d07de2fb4030861095430c042c389810f96109c0498111085a1ec45e98aa1172f30cc2fe47b184b250f43388f050f612a8627a8981084e024c08887cb085a161c1808bd3015a278c3808dd10f6350f43d8862b183126062c3830101260ea4a838bd3015a13d42ff872513c64a0c380871b0c5650f49ba888d1541161e180809317a602b427a8ddf1d7217fa180c9810b0e024c3e494850ba6109cbec95052f9e0444aed810917a602b427a87190e2215044f196f906025efc2178a1908590c06209830124021cb4ba587b09303024c21385872a0a1f2427a84110e4e2e5c38c96232de226025cbc093084e161c3938ddf0f925f3c0848bd309ea1d04bdf87110e321044900941904ea35e49af498185ca33dcbea458781262e5cbb28bd309ea5efc27a8bd301262e5cbb2883f0e321c44a0c84131b8e5f64a828717084e044408480ad29865f542008d5b13021cb40e6858695732ae455a4dd1aae213da6e3c09309ea109c5e98b972eca0424bdf8bd30e221c6427a883f24025064887935e9ab706846ad4bb39912317c4338b4a95732ae45434b9797661f2c0498ddf081a109c0848bd3015a13d4be7950509ee1cf438c8711172e253c26b4bb389ea2f4c21380ad07521044a828bb32f7d23164628bba976713dc3648bb29af3473c4f04bb389ee2ecc7074d5b8bb63bfa4c0c9e317da15044c04ab995462a9c7f18ab89967390c72c849b095a4492650ca4513ee15bc5214c93994e2b542b78ca093830b944e082e8988f0a747894bd3aa0a2f4a23fcc9108fd30860e28dc697a758cc5e94c198eea1c6a5e9c09318322f4c04984270752103461084f10902252a610c4f5084e2f4c1d4840d0e761cd427b894b06c612fc9594bd38126377c5e98411084e1cec4a5836318421202617cec70c7a3dc2610c1a5097e246a180c301288d3066bb28bd38d6e5f825e6d74f0e0604ce099812f23be0cea5dbd43d0f6218ac31b87730e352e5e38c87110e6a1204648894f13c2383c5cb95fd17674d643ee81a518412ca66488484963b43bc83684ad21f928761aa8a1c9433103421183ef14312ab68b2916b0cfa45721b1caad212a0d8c9214aad955a12a4255909c955b4994256909a943b0d3490849858dfe) (ReplayFast.packedGroup 6 0x20b60b0833883f71eec21095d110e207ec9274449889220b2639c3a505760be4b824c6586325dda609cb8116fa15bc5494a858fde4d648b2460f950a14fc3074a858ac2158c3ca966a945328a45428c129633319458c8c72a82f5314200541384d64e2aa04c2b501ad38166f986371c09500eb918ce4a7f71c94adc53f5947a398e6438311183507460e881c50fed395e0098e568e131c242b041a98352398a9f6c2d119bd24fe3ca81d283c724fc0f149a9804a272c18789a88e27008cb0b8712a7d70abc06b53e580ca29429e4c30f18394f063e1948480f700cc03d53b7a3fe59229dacad513ee0c4455d51ffa8f247fa231d73901ce03ac2314f959f2a531466f51ffa3fe60fc31595d8a74b4fcc81553a396da16e46744a01839e2802649c317192536ee147828520190cd619a8dbaa74315c4574510380063c4c19350bd83ba098a80dd0bd2cc9246648c83550692440a17dcda912aa0bec80d539f97fa53645fc537f94fa2f629bdd41f17a14dde1b7901c99bf416c17e4b6796ce0f7c66f4ffd9ffa43e29bac2a9053a4042998d33109d6139c5385373a3fe54c29b8cbed0421162e1d0858a85c34d941705363a7d60c0a83bccef1a660c3c622500985520a748044ffd9ffa03dc83b53558e021c0c3889750a6a708f48aa535189f60814bfa52b7aae2223427d4313a56e0c4c539831514b54d1ea3c8e4526b14cee6728d1d063229aa6aec24b04da0be46ae532f85760e94b245315a2c64914151902a9dbb326476e8c70838f071c9da5301863232f2967c0c3257f032c01552b794422f8c18c8bfaa567321c6368319147949c61b78da886970d2c50e915ca4d74e6c931d77d024e04a476a49a398be31b41ed8b4a8b6352dc2d889a2a4a314ec789521198e2331c1ef8b6e81db267c1b980ec86270c5c1898ceca3ff51e4c1f8f9530260bf26ddcdbb210520b62f2882ca12b4254a459258a12b5f0c84a849d213147be14083a504f9478612c801ea3bf0aec1d28930a3b71f848b4925b054640ba8e9d16d24c60a8c81951cb881a103c4b7517d99da34cc1f48b82a2d7113c2c150dd869643728b2d53104f2352403384d6a2af117475c50afa15e188a072c0e52db9453e1ec8b60a173253c27d50b3ae7613ea33cc45d0cf12ed611493148af315e45da41d38f5215920e3c1d3038e0872708c0111c2142be79186ca9baf464c8f1828920a931661ee841a983f31dc62c8c1f15a6375c65343c9843a0f24610509b97262dbc5089791170d420e9a48382a0f72d3c2dc8c949cdb29d42758d32966f172c2e48b368b5716ac64a49a3a96e268a5d2cafb17e601e45354b9d8f2a39b22d8c5b10b962e722cfc1a10b3d16ce5d285b3173939b63ce87a51cd9328e2de85b1194503f605d80fc86770cecb75895496cf2e941f08b66a0db00ec84147a98f3a1e943d48e6c826704cc19e504596aa32a41f18c688b7f16fc8a75005892a12b498d4f358d4a4f42784c01d09f313e43764f0797f22f645fe88671655398e3aa85a49bc7127c24692c289f3133c27c4ddd898a148a6dfc05b043a148c072802a92f702ac4bd4939825624e214ac295146d358600e80231bb92f5eb3282e6978f2f445e1838b15691b86b0286e11bc52ed6260821c878f0f1c7844a8199224f12038c17300e103a696292cf09264b6a038c0e900e125665db937e8c8b19144ac84ab095a4afa4acd0b3095242ba3b2c9590eca12a46df4a0182a6070c02d802a92b34ab495f8491256d24a61118a00915b08c411389f0842b0adc10a90728ecb4aa424b92a28dfb24dc0664645a55a4aa425790a689eb5cbca17438d8c8650ba10ac6fd085e1adc10a86fd28ea51ac17482e5085e1a243e6801d00464ecc4f082d7071a184c1038d88871b177c20042158d121a3c37e87cd003a008c217821504b23c1c00f86e50e66257c49a89dd0f4222b41c68959040a184c172960d05c50e3610a8f070dca0074011873313ba1bf412c801f12be22b43e689351a86565210ac01d00460e3437282150826398c9e042158eca1bf41c684ef085e181400e82151252053491192312fc2124c91393e7150244a4987858d0c8905360a69044842b13bc37286890d1e1f3400e802313f21c04aca8215176a2f1c3aa8613040e1e6210ac72517da5a8c10a84f4978f11945da800f003216342eb8bc1819a42a23b2c01d0dfa10bc3b28bc7208a5ffa540c4a924591d9637e838d09de0074217876512521f349d9852b0dca181401185df0e6627742a7854108022ea43228bd720891d9637e87cd27660e3427786e5085e1a2400e80230e4a27e44ee87170a9215042008ba9178e364c555438d8dfa10bc344868f0f9a0074011982726d252bc54086ef04060e0435c944913c21c041c680950eca4c3c5e090448c8b409c912922b21d65dec3224bc79782358480248158d7e20524acc01d0046443ca3d43d19e6a0b7c1e846fd92b21bf25dccbc3178e2c944338bb88dfb1bf443189f52b320e22826c86313e91bf637e895992b23c1e347801d00464bf43e3982715021bbca1492dd2dc925663728259003e007401187c70e66257c49a89dd115a56546a1947909f11bf63e3886313ea1c94acc8bbd0d1e007401192fd209a1b9437e89dd2b2a0cec2f38bcb175e2f641928f07241e472c4ac82ed23fd413600e802325fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c159801d0586009c27b82e10d261a3415a867b075a11ecae0824b003a13dc4a786c12ae2043426c80d718d62454bea848b13c217c2245c01d1296245490286b12b96077c65983531846122c381972e891731dc00e8ae10d5a50dc60f447b81ae1a343498ec685c3009c08680d70d261a3415a817b05c242a41d6d19f1d8d0b860018dd92cce125479e417ba87e009e01396e102f6517c161937101ae009c17042f58d460b6467b42e195de1a34b9489e109160b92013c0d72b960b0c15a82f5004e0b841d6898a85c3035c05a82b305860bd4399802704c61ce40bd945f0d26572c3468087011211ec1c882e10e1e005c6488d8905c61dec71696a304210b8605a826301ae021c044801d0e36109466694cd00564e643b4896f05c23c7c074447b81ae02d416182f5004e098c08581052b961a3404389e10e2e122c171840129561d6c78740278216041406b808701124e6c04a898d1872009c38b854f0f4625748e58b091eda3d6219bc01d1e3d0bd6082942082f7035c34995cb0d1a0acc04380892ae2038423d80b502161ccc0bd8021004e37f417a8c0f2842009c07092030dfe1c3c31e833713234e64171417b88f6035c04394ab08f6412c9ca80e12842035c1d6824d2b960b0c15a817a931709340bdc01d0cc605ec4d4909692bb02d462982628cc7412c1eb8025131626444c9866312b911ee07080d71df65b845778119046a11ec01386930e661ce49aa8891126a324460a5355804e4d544a7447b81ae5ca49a0847b0d1a005cb9480d72682038408c82352b960b561728cfd05aa1002161d89b1d52035c15a82b30d1a1a4ca7a84f126ca0424086950500063ebc161550581ae08f4217936504961f2400e950526820b6416881ed0de554164c086e1215153d6a1f989aa9e34be4974849725e953b625495c8a60b127c249930485271e5c14954e58dca1e62a71c01d144112de25b8a1ea9bb22f404c54d98ba61454b8f86130f3a5a9a501c0331405534e2319358a99f0194ac054c5988a0c3453a4beb97b22cac5108beb17f952f6a478b84a96f2b044fe830d15d116ce5b68ce919c616cc677515da43a4094151915ca9672a4c2e78b04a94b435c87d82a31fe1525e11180bb0371505e28a8f6c98ef505c569822b18ed524e1fc82e8991f08f4bd943758c460dd4647548f8b9e16dc5bf41ef83de2232a45c22504422b22a44c7b32b8d521e11e80e109e2046aa3fc01d1606139c58053d3a94619be33793d2a8d333b45c18d2b158a34caa0bc22d04662b229ccc2df282d3fa63cf965091cb1b4c18f43c791ca0f1c31147d7886601643eb400d9fd200348205315846a45d26ddcc990d5a326a6a7cc890d5a321a69ccdbb2de5136e69c84db1a9d463e3169202a30f461c246918e996b32d4bfe523baf6e1dcc3cc495b92b6119a4d1c9a3229f48ec1f2914ea33b46748c95009a0124c521e5ce45150902c626b80b128d24e62057c0af27321a9c1e553c998e24f2464c4f899f120afaa39c24900de00aaa36c6b3297d51a62cd8484a3772e0c2738b809b6740a48dd80571b6548eebb08b6c9b6748cc8148db3247551763cd9550a8b7139c642544fa2b645441769168a5c716549715005a00a126c9774115803a136408a8f1ea6eb4e7c5de420f841e08349ba5175803a45d408b537582c25d3a0add5df02b5285e9ba8a1698f70a6c8d04c23984632a41878c7aa8972e0c2e78d32a81f10349fe93ad1e0545d6b888112a2c352aca6550dd97f61ab45fe4151a4be492c0a892529e0b2fc45fd8f051655246648c917521ba4622494c22112510c1e16b82e284b7096c1835133893a491a804d0092d413ae625484932265357e6af91630c9a491228cc0210a320bd22c0ceb90b0140fe1a490e89e9309a4ab84a1da1da28748b041c5838a055a79dd47b1d6a0bfa5ffcbff152134fe920853b21e91ea681f84008e131ea43848f3a978b17d42fc85fb1a7d260e4c182a5854a3d22153d40f054e2f12a07d25b22d20a8491453618b9e40f2833d40f0801285e9b090669427284c2e18a16a86701240ae5391841650ca96ccf23050138268b4923706aa43d207dc22901f50b869e882e094570a6c15480f7210d02ae16e93910156382250dc1530f5d096e12d92d8860f286c51d8307145550f614e82a91fd950e67b88acea8633fd489082a321b54a2e94592d706924692a13c185059933265998571150d2dc65b883df19914c76468864d2cbd4bf600580809e4b19347925061960e2c5427289fe9ab34c2c83091a519824c722a6c20f0a99122e31a848a91ab14c446a475785223562389d6410e250f463ab83d0a4033ddc9004ab7804e2ada09ac525026919e636286788f8b10343e2463b8c764bf22f3cf770bcd48162d38914990309346404993804600744c949cb804600744e5497f804600744bf4f518f725b1a19bc24b066d37f60138f5096bf1c0c5af4d8b8492362a6e7c7551bf925c63e589709b23088ca39472187d61c826bbc1c924091fce1248d908ed304146bb454d84021532245c24b091516ce11187f28a430f9c3b44135826a14822d4cdcf0b5216caa12c15502a600aa651c18703123fe2456c22d115916ae65185ab192d507e13495988e5718dc39596e4a49f50649af47af84b2007c3d747a98f2a1ea28b2cb3709e524fe17a934b127d) (ReplayFast.packedGroup 6 0x1ffc428885711da062c1ad836d0ede194412e90848e3b49a4bb48bad0f9a053401186950a7912e661f814d175a1f340118a5b1862034434a871d097214f638c871104bd12e65b685cf14b602ec3b08bb7211206fc405890d1006226440388af0f9a339404a876f1ad658b4af88c29182e1ac426c8ce3097211ac2498cb30a7a4454b0b8503080227e4848471d975a1f34bc6430d861a306c38e94b6a4d32eb40a68c290c0a23ecaf85205870e293261fd78f14791c760a68bad2be208bc1ca830d00462eb40a688c7188a57ec43a88a10d621e7c35d86b90d7a30ec06992052ed21c7426f8b3d097211ac23694ad187d48162b889e1187923ee35e84f68f13034c0ca846d292e200c44c88b909721e2447d4309977a306c1848a3ca407173cbb15201803a566a4b9c8310c61136e26d84e712e547861108223044a27ea8e8c0df2401472e06f8fb299035d5c43c8d2e92ef3bc4640480184560f944008976a2072c044fe84ed16053a261748e8905c93f0e30b89f49f6f4e1c15e4c4394e6310c1848bfa9f3755c433b95a09d373b042c6863d1076149c74d88bc9ed704344974f1b8db21a12782c4bd27253b3e023950c9cff4d2ca9c4d8d80b2421201bc0410c9a0a7401b96809b07062414f8a029ab70a0c06b4ccd804e024a22bc45706550a5e01982972d0220743ec865f26f92dd6019807e961b016478d962a954b126c9884a0b9416173c2e18b8094174af469849518cbe4c72497ca512c86017c03088348f63096400f964100ce01ac41a47ad89523daa3cdc3a10f6241a230ac0c31de112763618f0486bf2dd46328a0a864f49a48e8929b125e4a52166c0d704290a1e767942b0599086610c82872c165892143c73d050e009c0778219003e02d44188003064e39fc6c68411081a50ba143c2190822237c00f8413081a1cf424e82870c2a240476f8edb1b060d7c0c48aa48c2b007c12c8214893b035c10cc283016a440c10c873d199a2c3404a80c91cad086600f82590432077415b8159809205646ad8e5684331eb410c8049093a3e6c086808d1cae01949ca861509f6592c26b4615803e09644a8449d8f5a5fcc4188f9b040e1e6c30a8003093a3edc9988efb1ab7009c6ad449d893a12a47e151038a5615448814e758c9a39d471c4d5b821604146ad91e11bb12eee8418383018e532a12dc25b003a2eea8d6ca5100c63762292c5810a4946ae06f848a9efb152c7be519f94f6524452f509191c6535a7f5c4632b41071683e8feb05364242094c1290389466e8cd96c51649466e09f96f4921f1d1c11081930b9a243a8a3c5c918492416a9a8904a2835044a838e66a2572aac2b68bf2973b2e742b051258756599203ac00b00ea095285ecdcf0cda218a842c29b2e8d0a8615091e89cff194c73f5075821a4f921cdc183082e0e6a80fc2b301ad403e32682a3006e3d927d7c64d054601645014f599dae4e149db4f3f8b1a39120a5c1850a76052a2a6c39300be003c2a681cf0fed37760ea8ddd15413cf64cf982e8bcb11249958f3d07fe0674a9285e504213cf6224928298a331441c78ac69e0b1d3ca704efb89b23c7ca7593309deb57a47144eb9a8325cfa41cd359107213f270ec0272e7924ce1aa8a1e8d1724cc50f44498caa11241ff904b0f7e1a3438b8eb90e9a1df4a3a868b016a077417182631b111a2e3df83ff0caa412c224868d0e9a1df475c868b033a3874a11933106c21cf41738d8905a6104479f84b71de9387611a8e1c9d731c3c60a4e1d804e45d2224c3ff0d16112471480c91c3a1954825819d0e1e3ae4ae094192e665f2a75cd04b0a021ccc39e86550f321e843a9866d2662024c5af901f265a2ef270ec0b5217a5172224d47528d6195c2244d618eee1dcc49a8e1c917f015c1448a029027412c3e08eb88d171cf434540ed81da3c0a345c68b07fe412c35c86bb002d1a2e3e083ff20963bec40986eb05d2358434581dd117e539277dc01d1e2a1a2404982150e6628d275cd5dd0ef93a8e387825e9c9700740118e2dabba6002473c65111cd23ae3a988ea9bfb450475c912b092e44926f5c01b12a5376615c80d6805f42148d6919b235600bc8074dcf8506035c3014d39aba613fa666d1e1057531de20682f50d05314e0d58f1d268a087261cd3af2bbe560a60fcbd126da566a60bc4ef26d92f4669c93d4946b096400f824914692f0e48d9074966707746ad43b189ee0ec427d44f79d4613da584c46d0fd222647bd4aef856655c255ac46d1ef5264e18a83990841262e7f4940e86cb1acc26e836492bb19ec3a0476991f221d43f888a12a0603fa2a1c08701ad114606b8116875b0bd45b580d70a86532c228812d313e451c1d6454396d60eb430281db272a02548ec89f4875b0eb42bf813b04762ad43e5842d1b2a2ccc2a18a971821150e11083a317a22f0c2e7976307de2f82245c0d702350eb617a823b081a2dac1eb94e703be1a0c070848b075a27d2245c01d0ba6177c782447b83ba49aa1d6c2f5075a4734be042f584761f2c21683d7008a572c02483a3281e11ec20693fd2996255c9d6801500222a5c17289bf07de0bd4b3286350c5a18f439b8725203a373c00e8f0488f70124a4943ad8a865862161cc911c9505ee34e82ca804f035c044869326ae05ec013810d0586000cb3382e19f5e305c6f542c38496)) (q (ReplayFast.packedGroup 6 0xdc49068ed504a901ee0a58493091a280497b800313da2714328807b08f644b401e8355069a0d4c964927f25560b7c381920d04aa043c0838c21060204ca12ac70303c2585cad98df3075612c471d407b8296124c500848d25ee27b403d810d000624ba03dc14b0926280424692f7000627b412a807b225a498c4ca407b84aa2714328814b0926280482c803304ae207c47488230fca206c24692f713da01ec32890590066095c40f88e910461fe440d88850faa001c0c2969b02464bec2a0847701de40244cc407b910a1f54003814b0926280482c848d25ee000c4f689c50ca214ac0c2853125f611dc077810f020e355c80488bd23ca01ec1248051295511de4b880030d360334b0b8097014a029c47191b308ee48342aa858f0c1a0b2437e82eb02ea157c77392e7274e479212ac9c50ca2052c2498a0120b200cc12b89ed03ba44b492290590066208c0d787e50536061497e825488ef1a6c2f885e90ec215f435796b308ed280675b89ec93f3498c99249ed8296125c24d90d1092657a497f49c5938a052c24b91ae938b052c24991970296126c75b908693274734705414b8296431c80284af0be64c5a4b8c60b0eee17c20a5c971262257a497784a9262e264c0a5961725de231c89a853b226a4bbc8d09043102e3c4c1a982832e9e4ad406b93768297264caf492ef12e24c442549317118e44d40d781e125a646843278fab06aa052c497905c932725c49889253021a4174af492ef09524c5c4638993226926660008ba0932703bc3278ed3030a220c3f38c7b010515362a6958092e313644b8848d2076128c75b931692e325c425391b092e32a94866492984323d5a122c04d0489231e10c847a8a9b08642a648af84963ae244ec64b1b41086e01a821a912b08ac4c9486f881e3c3a3d1c49f29d91466009851887931e8c1e4414f882a053a422c3a501ad200e17c8d7e834f069c56f420f8402083a3ebc22712511db622089b88ed709fc31b82490c56493c13c4745839e08644cc4723a3be0afa390c2311ea11c7663982be83f70c540fd43918caa0e42385cd4328511b6e1fc8a188d971a849e54335a0960cd22c5c58b057d16de0248a008b67104c6ae4585a65e0afa29ec40f13d912e6125897089633eec8a942fb9b5e0bea1e4c70b07910d6e10c926a86970f5c1a541b98caa3b1a0a6c24b221d04f627584df1a2502e60a7835b19d204f405c814d15d200746768c3105d202d40648b6d044206549d18c6d211206e440188992f622114671435b829a04f405c814f0f220ba40648c6d21122ba45b68221018e02d400e8ced19de25643568f6119861334b449122827b05340a78ae9003a5c9c09e8cef0ae21c5c67241bda11231b209ec14d017204f406482e8827b053c636814d003a5c9c5b68761176e271467640b9829e053400e80b907fe33bc1f98cc319da1eccbdf89a90192066c1eb8c310d5a04f40de975919c613741ad85c92bb633921adc7470eda54a44868ce91142546423597930b4506f60a6801d029e33b405c83ff19de1ab41f98cc30e8e0f5c57497272e3639e209ec14d003a053c67680b907fe33bc35683f319861d1c3d980c907ae2ba461885a70eda243446788a1027a58fcb93413d803a33b4bac85d719c65ec467440b987ae05340a78ae9003a33b45b68221017233bc1fa8c6d1986064c0de958d100a232469a97270ef604f20dec14f16da053400e80b919de06f42e29726837b169c09ed3c1029902e60a78b6d0b9e053400e814f19da1ecc3b08b6d07ae1ab46368401211202e43b740bd847a174cc0f40b9829e31b40a68ae9044200746768c310d6a269cbdf828301de2424486890b0ffe233c40588a111e634d405c958d027a06fcb9381f5032a02d405e975919d2338c3ae84dd29b61b6c3eb867b03160e1437095070f92246a0a7c14d003a0d6c4d481bd0f7e053cb878913033a5c8cb9281412c5a37fc04a83e5072a52143bd85d50ee6445488391231c4a383c24995c12fa644620a7c1bd029a007418697250b8a053a186c0c91c51053e0a6801d06b637fc3de8605045600741f28395027e279c640969f016a21c443a84d90ffe202c08b814f00e6563a0cdc19b27f906f60a6801d037a5c9c83b87b706b6170c6ff93bf072a569426c84e71df621c443a8b830ffe202c4f396fb0e4106f60a6801d20ee06f41f38dfe837b12c40a6801d061a009ca4397bf0d261a343e4823d20ee0d6c11589a90e66184cbfa85a7056e096400f86f31b120b9405a80c9018e030408387f3031a06f4ad28dfe837b21d4437880b11da06f43b786ad17050c3618684b1829a00746ff907706b6569443788ed07ce1f2411e87b70e6a184cb4685a70ede1dacc0186ad0e8e34ac66b85d3276210946b586ca86b72b041878b02861b053400e97bf057e021c15c825d8f921d044c28722829b008c5d6814d061a231c12e94c4861b05345d68023061a231c677430d84ba0c34675814d175a008c3e38695296e15c429e8ce4861b09746188a5b187e1d840a68bad097233a43a285b7073a52dc65786e102ca0c3435e84ef2fe50c361148ce90816338c2d984df1f2211b4aed889d113633943ff88951176050c0c5858501ee14bc258425d861a05345d6871d14d617245188c3f07ce0e74a5b8a4d0dc208acad2980502860594438886f0f0e) (q (ReplayFast.packedGroup 6 0x195499382df2d2216d439c81f1012a5edc37f87010e061cac949942f10c61dc46a89179177d07c6001865505be16d46c48d8103e25eda41bc00305f2257a2dac24b000619546b58837072116a62d48fad0b6a35342e38d4a844f171c113891727b23cc250cd0d721e243ec6608ff094030f7c10b4247848e44823b4c22f06321acc0698769228927e691e9093095a48ca4f6d419293119fe71a867e938b480478f4999800627e24cbc00312be2dda4c0c0df1c3925d62278bec91d30044474497387e625c616782e292af0fcc1e64925803a1b248408f53004e0ae248cc193120b21c4436885710be5e841b647878e2a1c3c8e5420f859e0fd43a98c0d041e0f3a1b4c2c10f0e511c12c836887a7037c7bb83d291f7037c7bb955904d22604168888d26823d4a47bc9e1012907ae11c85e1288a549c95f81ea91d300849f648dda826400222cc5c708b1236635f90cf097256da44ec73d2ec9221e36386c3002d20e63878715029a0ea23e9c6bd2be11f16070973c8f47007468e4757ad623ffa378c28318860c5ca8e46858506035c80e44d18006073cb32901b05ee18943d7434986924e2225ac12b1329115e3d1931309224c7a195d28b123225cc8ca834924f212a4947428d80061342130c6bd2b42390a10bc2472242098488a946b048e4484130911520e2085c7548ff4842f436c8918217166a43b210bd123042e129c88d4217a1b6085c14d90ec842f098488a9123042e445c05b849b2231085e1309115048e448441187e5103622943ea90db00720a3488f947526b614ac29f800f223a19f476488f721fe441c10b90e4851b12bc8914247a2460a3433d832b28623fd486d82470d090cae130963322290a3636990ec84c3448c3e990db21da0a3489082610f8a3fd489186d3006e445c33b8f050de10a3613087c5203e3fd2130d0e5224643b413091210cbe0a3488b90db0656124c40d881d2232001c41387d90eae38e4873963d22350a4600388270ead0a3689186d305220174317889d05da237487387d5110e124c25a883884c343b487287c51fea0a3415a80ad222e436c332805d2246193c020828508ae327c25a82ed0926098241cd36522310a3687690e50f8a3fd4883828d21b60cac40d8827107243b4b4880b89073439417595711d02517c88b48378d7e1a5a3e2c7c521b51fd610a89008f8b43b414d800322460d4478984ad0952124c24f911d0a5641c488f91191d36446a357d0ed0d5e445489187c51fea5f543e9c49f22351f1617186af222a436c891864f01de127c14d911b2e92445cb1e86f189264462357d5e905d11a6ebaa84bf0baa13da317d673113917a614d8f128b4b4b7ca4c43d3859e4d7c17e826b0f3e54845a083d28b030b3c7ca455da8ea42a22a5d0e121ae1b4c86f43cd859e0f3410689048a33000c02586fc882709ac66f4411a8d60ba21eaccfd2f120ba2170c6510c9a499a131c8fb0a01086610c86bf0d7a1c5438c862f0c56136400e93ef11f618346d682e104c60e9437883d50f6209f21eac0030f3e1e941c1820b0426482473085a51ada17ba131c01d04c61ec4b2082bb2b220ea2131c3850d7e1af43cf87a50502407415d8263041648241ea840c881f466c57d8a87028a2a8a206c5a717e22ebc5f98bfd177a2f2c5ec952917122fdc2eb8b2a84c7159c13142e180061c6431782e1067a083c9fc8dea85c336b42c083a506de4074131d12b17e908663d28e92840f4784bc28bfe8007103420980b90005007e28c94aa8007081c76f873d0006385c72f96031db60d3401e801f231a3c02001c8310005081e208840d285e397c10c8f01070a000c00f8259040e104420682b72c2220c42a587172c9a385c77e981f124a0d4c0c39614843319ec1c296248007000c05a82188007000c20784132bde0b8210cc21904c512c63b987771e4511ee3368dc688ef0924a2486bf0e56358a21ac7bb25a107c638181f087ef1c0c7be439b806206143fa437595162c9403c8a08868735044cb433b897a4f42198c1b121310bce85a8db2851360e45064261a2324d94873425b88660d0a097c01d06725c2c19d812f12ad095635a82f28297035c7f841498e0659e20a3cf4d0a7e11340088013185d02860a584930936028485d85f313d9028603d80c70296124c4e289ed1402123497b807b002600b4024912d04aa010c82c8011001e1944120869b086a095c40d8823000e04743fc825b24fe04841308185028e06bc0a4920d01420b2441b83f70fa60bac96491e500b21dec97384011aaa59220a4d0590ca2095c41187f924fe048419882df02920a2496443318a560614b4d4149a59249fc090905906624bec0c28148866325c48049059000646cc2c888e30b1e06140a38aa307c60f6c15d82bf15ae2b244ba83752d2e1f142ae883885132d1c56c92fb0a82318c0a08ac684c349fc1d5833111b21bec90692fb0a8246cc16f84cc84b701ec01689c50ca2052c24989ed1402123497b8013009244b412a82571042217440d80070086416438195b32e9e0eac1ae88d9241a0eec964825b25560a7c1cd924484b728040a5849300f600b44e2865113da123497b8013009244b412a825710360d74413804320b237cc8f2828900ae0984175924505760e8c12d4255800619441aa834d06a64b2493f92ab0e0656ccba7951b0776) (ReplayFast.packedGroup 6 0xaa4772469f9da21a7c7b44b079b3e11524f7d6871ded270e14c8fd8937b4e34b1a49918bf617e4c2b49818536094a426c65d0bf617e4145805d04a6213422d40378da600da43bcb05073233ba3d1d7e1215219143d190a720fa3c4c1a8853b215a3c5c83747a398ce200c07b87a30ca612b4ba492ae900745ec25691848f474ab495086511b191abebb286e08b630b1caa694aa8a43028499044f39ada0b92212c7cd0dd508ce52b8a4f14fe29ec2e3976283c704fc5ee96df179d047e08f8c3c838305bca5541bf88d6528a08fc1c1023e035c21281bf004a078c36494872ae251e42798d1b01be035cb9e823307320b4ca60801d0a4216c43a887bf1e46005a290c4150dee5a7c18a8b6889e71b24a3c84d909a62cec72287511d1d078e0e0811f01ae10940df81e309b24fdc4e241e381be5cf404a801d03c613dc11984f3062a3472279d0f5030a40ba119cb13159e460c54a41e381be35c405a973d0f462bec3dd8b7b18fe279c2d393c08383037c08f80d72e7a10940df801d04664fdca43935309b202d40f18b151726354c0e08c9883c710544de831509e62c5c35681e289e70c5420a89bd07322dec27985210b9e34ea290c3150d66376ca5f44f384561eec4f38c9b06ca322a119c1bf04661092263cb13098e2e42119c01d1a3a08cc57d8d1b0f7a225443a88cf2f02347a212c11f037e00745d88c05155e037c3dd80d72e7a2cbc2798c0326a602d42128c070b9e279c5df442581ae4fdc06f973d26a6266405a8425165e007460287bb155e466c5df86af072a5c5c1fa819317b913ce06f80d72e7a10945978aaf0456007460287bb09ce1714c2788d310ee10741ca8bbe884b2cbc1f28bbe846708cc1158b1283c72a54a368b06826b13cc56e8387159d047e61e81bf082a009408f83d7026a066e1eb83d3134504d606f8235087e03240cd81e2823f30f406f81bf004a047c1348135046a10fc064819b1f1e022410e830d27d61094aa4979f05ca4d2c4018521183a0842290c4150dc113ce1ca838f18ad04d661e811f04d606fc20a8025026a02243c380df2f3e00ac279840129820b3c0d1810b2f2913ce0138095003a1abcbea8cb513dd04d661e811f037e1054012813501be1a4c7d9826b0f0e20dc2798991295513ce9fe81efa0ce0ba209ac11f187a06fc20a80250f0e04d44e041a3859e0b9209ac787057e109439d873504d609a4a558415003a04d416788030b6a1d0c63f8afb1bb6148468f4135818e030406f947926be47fc17193d12b721004bca81a3026a08f408789c309e627146ac411f987a06fc20a8025023e07bc15d873d184d07be06f82fd059e223436385e72ae2260400b840103de0cdcbea84f325ad260647493410112021c06f82fd111a1e7cab88981047a4d943f18b970f0e17ba4c0c7870be1047e61e80df05fa032421f8235004a23a49a0811f111a021c044957312fa55c43639393130206bc14193652a9246646358cb32c1e37a41a6881b2116209c74090a3250a12b493a4c2781be223449282fc983b5d64c1a90a888ff16d43a8847e967f0c9487441bf99ca1f2cc0481bf19ca1f2c11d90cf085a309c0df8b3f037e307457d813f0442339454b83ef1896480c61641bf99ca08ec57d801d01be572c3e59765219e46ac06b842d070a044c1eb80b529f22a5c6ca82df105a51e4a23876b04b21fbc03581bf1bde466cb558da1027e2e545b186ad064a487c820829b22ed36865a78c9b18c636eca4448078f6652ea0dfc0b509ee2fb4c0f85a716f606fc40388571972573468b497d8bfe01140248112861f0f7c4be4255861e09549f08434907b0d3441e4d8b9fca06cc8084d89a7720edc0c98b8e9aff3c9c0198eee9af30dbc16d4d61827e085a001c0031d3535760018f6a825f000c0974d5780065a922ffc0030bfd24be001892e9667000c59941d1800607426a6c0031bb925ee001897a9a97000c6b040ed800603b25cec0031739350e00191409a83000c79e42c380060b0a629c00318a5256e001895a8603000c1804d35800653721e3c003078d33de001923a9983000c7c44c91800635e2416c003105931ee00192e08157000c05541e38006078a2dbc0030b6d071e00181c698e7000c8574579800615e2391c0030e4524e600189389503000c5404835800620d2621c0031b7d0e4600183909843000c61041ad800606b20dcc003037130fe0018d889653000c5944161800605820e6c003039930be00191ce9543000c5504c1b8006324260bc003257111fe001847e8903000c2404bff8006399a5fbc00319ed2eb600193188e5b000c3964ba180063d525a3c0031da92d060018e3295bf000c7394ad98006383a552c0031e05269600189a4933f000c4cf498d8006362a4afc0031319148e001852280b7000c02d49558006257a4a9c00312a9251e0018952926f000c4a34935800661b2498c003126d1c1600187049223000c49a48c1800624c22a3c0030a8d22f600189108fef000c46047e3800622f23d3c0030fed1e8600187e28f33000c3d3472b80061e8237ec00327c51bce00187988d07000c379462580061a0a311c0030c4916d60018622843b000c10e41f1857e000c0f886550496362439c86950d1a305449a87010e063d4c6c097cb24120804105819f056e0decc4f8281001e0844b4686fc83e3)))) (q (q (ReplayFast.packedGroup 6 0x1944005c03300f90016002803b001614ac2968531024a07cc18280b71062231c7bc400b800a00ec00588a710962e5c0f981fd1ede38ac75588ab1b2e010c086855a83fb19649b7803a83e7229c4258005106258d44de8f7e801717ec2fb85f90a1a142c005862108b62ec44454125807653a471540058bf617dc2fc852f024a1434285800508f104962fd85f9114e1f6c425887f08a6115430c8d9e816f00ec78c84b51f7100ee09285670dea07f405b803b0bf617dc2fc852f03e61434285847980161874b3b845483e702dc2b386f5024a14bc0fe803b0bf617e445387db109621fc77c8452824b159c0928499095611e4306878503e602dc2b18e408acf049424c84ab08f2183430584bd25c63ea42b347858b1a20ec69a46f5816e07cc71885638a7611e409284ab0c1607f42fb86f51a324ecc2b146f588f212ac24c85f90ba616344f18d168dc714ec29b8e4688f317dc2fa84791a5112561098bec88f3049427b81fd0dc602dc25685f90bea2c0424a84791a4512560fe80b7092a07cc71b8141027e205c73e44798bea271c25581f3024a02dc220858d08f212f47ce8e53145a2e7442786551fc11b8e37185f517011b8e25598970bb607cc05b844103fa17d424a84ad1f62394c2c686e31a3507ce0f98499816e07f424a84ad1f6111763e4948101290ebe29b8f4483e712ac0f981fd095a02da0f9c12508ba12fc37a860b12223c5c2a783af03e6126237ac5f90bea348c092845d097a3c5c4f1445d9e2e1bd44f1845c8deb1bd427b81248deb04949718fa90c1a182c2b3c05b168112660fe80b700763f447948fe1060a14bca28850888bb17ec2fc8d0c875f049446f8e4f09320ebc78b85fb0bf211749bc8d0c88bb3c5c2fb85f90bea12f46ea8d211f96348a1d7c12511be393c2fb85f908ba577c2b383af1a41117646f8e4f09321172255c0b703fa12b42558fda893317dc2fc854f0a9212622b3c5fb0bee17e49bc8d3c88bb1174008954488bb1c0c46f94350e6205d422e84bd0acd117627b84830f92306a1d7c4bd1ba907cebdb869b19ed04960fe8125016d051e01394ce824b12b47e240b7828e07cc0fe85fb0bee17e42fa80b71a42348c68684f114da02ec5be85d7034208e40f240b7816e07f459a812503e602dc715814703fa17ec1d7860b0ac61174b468d0b16f2050457c445d8bee1bd405d8b7f08ba2dea37ac5f714de117453545638bf617dc2e98b7f1a1e13c405d8a6e875f04940f980b71c5617dc2fc85f51a520ebc29585151ee6617445388b30ae50ebe2fa80b703e638ac0fe8b8103623bfc7a7412583e602dc71581fd0bee17d409283af1a52176c68d845d8a623dcc2c68b92875f17dc2eb85e115fe34640a18c82824b315c05bc14703e617ec2fb85f90bea196409286f50b4e02dc1d78d291a22348c4e38b1b034235944a781e508ba4a7a1d7c1251bee08e40f281a10cb217dc2fc8d21088a272488093b2816f04942d38df70bee17e405b83af047207940d08d211392158a1d7c0b7024a169c6fb86590bee17e42fa84451a520ebc69146f583e617cc72386592c2636c44e486f4824b04940fe41f98a7222aa092c6592c2617dc2fc85f3088a4d5c4e4852b002600540fc87851aea391c72081251c361c0cad9833d0933577c9bc8d20824b17ec2fb81251f0638c405b84991c6d1e160d98db10deb61a47e441f98be619642fd85f70bf217d45bc8b8116fa2dfc3ca845d016e16720a3c1f303fa17d47b78e3d028e17cc7dc81b330fe2e020a3ce3d03fa07e47dc850f1b4e61a47da81471f42126c7e241f99c7a07f429c81f91b4e3aa47df8e830dea206c4f746f5914a61747508fb483f3169c7288e3d0a7217d40c298691f6a151458941f38f1e07f409d8c8b0a9e1bd43c585fb0bee07e40f987850bea343c6888d0b0bae182c2ea8b791a2a02ecb618a6907ae0fa49ff8ce28deb1bd441884bd17272e4c7c24c8b9062315e0fe8b359ef212bc7c246f58dea270e4188f628f1f20c47b746f590621bd44de888f104a1e3c7c249bd972e2644755901f1b2d1e3e418878f1b2e50247998e710ca2270c772478f90623b9459a8e708deb20c47bf9635111e20947bf8ee52d0e39c2289d635132236da0fec1fd1b86144c4188de08a27372428985f90bea165632980412875144e0fe8dc30a6e14bc6fd8df50e0261bc6f684931c0d0c1637d81250a2507f61828de103fa37ec2548e0683fb0c146f0803f03fa14ac2a08df530ba1f6c43f8e070c9e110a284c64b08850c160fe852b0bf217d42a286591bea617445388b32c2661946b741fd8b2a37ec6f885fb0a7258b46f081fd1c02213c6f38d0b092212f46f641fdac5a37842ca8dfb0a720c143c785fb03e607f43c285f50a12009c37a8d1b1a1629ac850857f095234746728319281914262ca8dfb0a7214246b746f59be21bd42488dec8b2b16542f98de08b2b14ec2f98de10b2a381a427c9bd1f9d16562498ded1be217ec2fb85f51a16346468d858d0b2a1834a9b884f1bb522ae2fc85f5030a22ac4c84c4ba06a3e4a3a2c06100be1d12616c0a9014e1a7a60ece53092638da602c035007e35d2583c5fb0bf217d42ba88b1116a1f5443f8b068f2b56ac3ca94d8978b17ec2fa8bc50a2a34da5d8c8b530e92e5e2fd85f92d152e4e24d84ad1ed12c5ea048f4a962b) (q (ReplayFast.packedGroup 6 0x206c4118821110a1fe445b885d08de15dc1cf8f730a5614e420b8f791e9e000c16f869e814b07f47388f6500fa06142fc85f5104622dc2bd407d807601f405295e91c55029603e80a50076073c05b40a580fa00ec30a80a5016f20c47b7835b00750296052803b009217ec2fa81db03ba412c2db961b0bfe20c47b98f6f1ef21314296845d1a6d029600289c280fb00ec03e80b700921524052815f031200ec02485490e0250d40818023025a1b3c0154189807615243809435000a02a4498855f206a3e4c2488f8a82bf08e4a3140a580761524096815f014a073c992415f8076152438094350206008c0968f0b0092001405180e500562f1403485371895029601d85490e0250d4081804902be02940e180cc82bf00ec2a48701286a040c0118049043a057c9a54103825a0124a318ac30386073c810950902e6087205bc07d000a00ec71e8e31016e043c08387e30206062429586e311c646cc2c8855f168d06262fb85f90bea348c2658d28820700ec083810f021a17ec2fb85f9290e343468789bb018e030428a87f71a16164437140b7816e040c0c4821b000a38c471e85fb0bee17d46888d29097a130c71b81f915b1086e05b810303121cec0028e311c7a01f4281803b0bf617dc2fc83051a423434bc684bd2c2e38dc471849104350c1605b810303121cec0028e311c7a01f42fd85f7060a343c28a8d0b0dc618344d24305800a38c471e84bd183907e603e858f0922391a0c4cd750bf217d4710818915fa2ddc5804103816e35d401180051c6238f42fd85f70caa19ac39e8e2103122bfc57c875509861bca05bc0051c624f9401d407d800a00ec03e8e3102064f9403e8e410a5e17e42fa80b6820701f4720852f1c7a00ec2fc85f5021a02de602810280fb17e42fa80b700fa16520f9c06d003601240e181cf188504962fc85f528820b1205bce830bf217d4743852f016e35ec01a81038ae617dc2fc88b1116a229443f850b0c3a110a05bc00500760434a678e768117311c77b407f988e3baa03ec03b0a5e07ca002c5f9000a01f403f8103011636ac7e6868705463a1a045c07d0206144c3ea887b00fe00ec0458fbf1b4e0c142188e3d0a6e04b44ca8fb881170c1404581f9024a02dc03f4305820601fc03e853b1156213c6db4125820601fc602807d0a261f5443d81250c961b8c2214125820601f409241f9820601fc602807d0a261f5443d852b0a82110c32581259c9a36dc0fc8fd68117022c01d410380fa001401d85fb0bf2010c08181251f9a3efc726810d0a9204b4011830508aa01440af802a860b01f401d812502063a4472680051f9a01fc3ea887b058a40d429b8fd6824b040c00281251f6a587471e412580fe58d43ea887b0206001401d81251c823a1c16281f38a6e3a747e4412580fe58d43ea887b020604942958549058a3832092c103024a00ec02196191c19049603f96350faa21ec08182c50a6e41ac0f98493007661dc7ed410380fe01f429d884f1d2201fc29d884f00fa194c1628b0710f6061c3ea8f47172e4fac761407f80fa07f4002803b1ee63dbc7bf9635111e22244128893185a01fc81a8e2b0206365c99a8f4f1ce246646e9410383fa00ec03e8f7f2c6a00147b9807f206a38ac44787e700b22c546f2407f83fa00147b9803b1ef201fc6cb81f91c56022e024961a80ff07f47b7807d1efe58d44448893007630b40028f73021a008cbc4807f1c561d14081407f83fa00147b9807d1efe58d444588b5007622244498c2d00fe3aac738864d007a213203fcf6f0076043402185f90bea04940318e2b0a7215d40c3808b055e3cca03ec07d03fa3e1403f803b0bf217d41d78dbd08e63b145cb888f1116209445a83051ca614ec2ba8187162d0ebe0fe807d1f0a01fc4c8888f104a0c14729853b11550c163808655007601242a4812d0e7a366c7a58e951b9a3d7a03fc07d000a3f4203ec1fd000a00ec03e807f1ee63ed42548d5d1f9101fe03e81fd00fe3dbc2498fa10076009c38980a90046010c22787330cc256e4c46407f80fa01fc01383051cae238a182c0272702009c011803b0086113c9fd41f3807638dc0018e4680ff01f401d8473004e0014295854100fe193c254821b1d7a00fcb3b8b9680ff150429580230076010c0fe85f70bea3aac7bc8b97111622244618893185a5e240d783b10ba2125c3b38f691e9e130455081d503921f8cb3d93490e5901f60fe800500fe01f429581f31ee6365c2a488ab1c5507ce32784a90a5600140f98c05088621ec3ea89911b5615046d8421b83e639042a08e4683e7153c2a48fc880ff07f40028f6f1f6a369c32784930e0226447d087d510f63b4c2548e3d30de3ee203ec005007601f424984a90c9e07cc4c887d510f601fc7e48ed3118e390203fc00503e600d44c887d510f6110c44787e700fe3b4c05b8ebd0e7a086c1d741f3807636ac6d880031b4501fe32a80351322016444787e703e603bc00e807f0506247a0f9c9910faa21ec002803b03e63e947e48ed3225239020f9c9910faa21ec01d8ed3016e3e9c72380a9024902de01d8003206a307203ec1fd000a00ec2fc85f51ee6365c02c8991111e222c44487e7116a224c616807d016e0494c318e2a824b04b43d794c8816f1954077801d123e0a0c5ba8e7080fb07f46cb81fd1d56264444788251ce2) (ReplayFast.packedGroup 6 0x9c00e873d0f3e1e5c1ff96ed0cce13c411e8613043207043028247020e0cec00d88e30b622ccca3883348677007439e80270f3e1e5c1ff96ed0cce195412385b116660324a3887a5059a004c0108c170fc606a42f78787066b02e4370844e848f199c013801d048d0b3600e94ab048f4554b9041c197da532c0b981c084331e5c23284612f5e006c2a089a5236507ce33389e128e9046625f84f681db252c36584a0814b2944042d64100c2115a037c9e30e025a8a01dc06f003a13dc01d8071925e526cb21403b807626d403784f7073a1a5400e807105760294b824071abe200ea037c7d3007700ec3e386eb2a0e1f1c01d86eb0d7a5c0435c863b1256136400e8023070a01bcb2080852efa47bc342932313c253a427c8b2b17e62ef45fe83eb028a37f40fc82470432052405c83ef24fa1032037c0cb0f8e00ecaf186eb003a008c28b80c30d7a24ac27c80930472520474b84f30396078410c973f01da0cd4a24403b8e7a01c437286890f8e007401189e1007613dc1d88093085e590410a94b117fe046416989e52ef100ee00e802300e21a3c34487c713c218f4372803b00de0b32052c7b129365902038c6e50d120074011839080df01bc60d86a50982510c393935f252501be26b93591c5d019e03382770922135a036c727252501a6373853921dd00ee00e803b2efa01a400e803b0d12008c0e781c303e6148c2628623259d01a63e3801d0076231cbbe949b09f100ee31d803b003a01a4aed84ef2ee901a63e3801d04c613e4af8850b0e7a130a01dc069003600ecbf395f0807718ec00e9617003641d428b87c72fce119c37584c302de0ea401d84cb05c501a600e802300d21a24372839080d31f1c03497e70dd501a6a74801d0f8e01b4034806500de59045508835042a520403888e30e7a1cd419d859f09c602942fe407180de0194038450b80866032002c005165d0cee60d833a8a071e74392895a89c3275caca44d1a0a2246a265c01d00461a2434787c712361d54393872b0d2a1a9c1e395950e0a4de49438ed726c5130e3478695096308544aa93728957599448a44999e5e1002248c5b50eaa2ca223cc185107911ce31e870888e312a424f91a488bb032c027445b942617142e78a8288af017c550445588ae53c2229c2690196030c011826f269254b44a3444986a62b2a1e2c70d0bb10cfe6328a06851f0a6c14790d481bb1c541dd80dd0e061d4c23891d1067e0084a8582e281bb1efc06e4137827e0f9410b40dd87761df409b80dd0776042c17441378b4e04dc06e823d077650140eb801d070a1c0c12681171d6e5dfc38b8ad9129e506405c84e1138a34fa09bc0dd0402080c5a3844880e301c427b40dd87761c0c06e8c21179a0dc41e2821c81bb0eec12680dd01b6112408380c729560b8c09b824d0e2e30bcc4d893f042111261dd82e88667008419982dc87771c0c3bd87790eea093438b871508a6246ca249419077611549bc82e5089252141084455826e4eec29293d30a4d0eee38183bb1b720084457445387ea5802227d027245643ac46a922488930fd438181d72ecd0ffe32a88bd0d2d0ff6791827c875f00740119448804b0bac0129418873f1a142fe434b85720afc03192d883c7487c8b8834d21f9001600281e2866f001475f432b800a203a079c00501e50c36002881083ff00140ff4303800a1f7a17fc7790eea16d212fcad9057d086e32a932683fb07f480c916283fb010401e90ee83cf28741a5903f21ad075e2f281e70ee61ddc0fe8449061a008c1fe81d7043618ac31a863704be250c480421b87fe0b8c61791b483af112410d82bb03ce0c341ff8cfd05d2032c0e581d700461e9c519802a8437079c1ff82e903ae072c171877308920c3425887b104360b4c4a1421b84fa351439141e79dea079c1ff82e3073e0ff438a8c2f04360cda0f3c3af08920ffc1498f151dea0c34011819d1eba0bfcab88303266e079cace84d11c9e13f499985dd08ae0cac2d592f4875f0ffc77a839f066e0b8a1cfc0c3252e245219bc7bf185e23ac16e41fd87fe17940fe82e315323914149875115b10c16182925d22664992182c3052482128c9214305893e47b210dc5b3107107f6224830d033a07f43e084f883fb0c340ce85011dea26e20fcd0ef21e6124c87e4189a8f251820afc2f713190496716891a823338b45ff41038232038419b40b7ab4e34c45c085cd1a350296803905f0b5637f41aa919481171f1c38a801d00463a8a03fc20911fe247203ec0b90e5100fe32a89110c8d00ee0e48d4c800b00ec01f8e910e7a00fc002807d014a14ec09d85f70bf225946bd986915fe2bec57e85151d0d00fe002803f1b0a01f401f800500fe363c1a98187014a14ec2fc85f5053257b441188b70aed01fe01d8005007e1cf46db403f80fa029429d8185024900ee002807d014a14ec01f81851af6311c6c2400580760014741403f80fa029429d803f0bf217d4a208508807701fc03e80a50a7600140458fbe800b00ec83a800480ff0014032803b0086009c0464005800a02dc6ce807d014a14ec73b8125030e3ce4a04807f1f3102de002807d014a14ec0c281251ced0296002803b014a57a47b140a5807607f47b780a520ea365a052c1fd1dca07f473880a51efe01f40c2873d1e660a7c1a980311ede00ec2fc85f52bda))) (q (ReplayFast.packedGroup 6 0x523c696439dae6e0db60b6916085cf4f24a1c40cd809633f40664247848e43a2152c4eb09ba283a147ced7056d06b632f81ac850b010c17442378d2a33320f8c6bf003a008c3e3892b0d12609c01d823713c213440f84263832607fc43283b8846f24ac34787c70d7e007401181f1024a246c37f871a83e324ac34486950d7e06e479d41ad853a193433f41738aca15840b98e5a82d70344080947d2a3102c61f4981a8007000c88485f302d5000e88980b11fe6000c87585e921b102c6256906f016244346ae816b82d641bc88884af222505ae88895e9221212a488940b182d6442426c80b082d7127c889415591d247ca058d113221a128c25391111d6e41ba001c52b2c5a442425684930952127c837910b22224434001877080cf1e341b6402f8e6a221c17f400d80ce0a0c06b826300ce1a140aa828301ae1f2c54280b11e460a3c1fd83ef1056166c85e8423133e2a944c581f102aa0a0c0338685150a13040588285051e0fec3e58f2307de20ac2cd85990b260b6c3f78eb301ae42f4211899f0ed60b7c4f18937035a607c0b58237001a0d3480a900b005e362c80986d30aae2e6a147c15501621b14033868505061fbc3e58285281610b49ff82050a021352058c2850506019c342815504f62cec3e580b128164ffc28040b18f960a0c06b806702aa1a1413d94790c060b4c364827f1d6a1fbc211899f0e6a02c2142c06702aa1f2c267426387463bb211bc29b055228ac22d91ae80cf227401181550506035c3e58285040a08dc11f82a50a02098c34786890076019c1d1873708462eb43cc89dd0eaa254c2f68f6d051e1fbc8e2428f89ae4d1c5f282e680cf0a9444e8285047e1404344868f04c6008c0aa828301ae1f2c1ce828f10c650a413e87270032019a1cec6890d1e0a0c06b88630fde2364a9842a5850a08fc44e81550506035c3e5839d26da4cc4152439d850a08fc44e81550506035c3e583a316760e72142c89d02aa0a0c06b87cb219e0a1459d8617073b50a49b6933117a10a163e593cf219e10b444e802302aa0a0c06b8eb307f60a14277863b0d7a1a3c01d87990eaa17b47b6828305ca0f2c7c342858f964f3c21683fb07de3acc867889d02aa140430982850f321b2437842858506112c62680d70ebe174c2cb8a25012a3504142430b947228245228867149105ae6498ca082ab1f2c14181550c7605ac34286eb0dda516413d827d0d7200ec93e801923a905ae3e5816b08520c2c1f7828301ae218ca1494b124fa006cad9430b82d60554147c63b0f964f3c10286bf037251ea0b5c1550d1e0074011863b0f960a0c1d1816b1ac650a4c1793671d6a1bbc3cc9837003600ec3aa86db05d105ae0aa801d19ba05543e5801d0506035c0b5873707461a3c00e80230c761f2c01d86e505ca0ba43cc89dd015e108c35380ab0a4611ccaca416b8c2e307a0aac1550e7a05aa142c28f1fda0a147f7416b82d60f1a0d6d43d0ead05ae209868502aa0e8c1c287cb1d660a0c06b8b6b04762a5ca0783ef08ba45240d684f7017a05ac08f830b1a3905ae14180d7067611940b58c8686770cec1ce8a9288cb1d5c14e854a88bb2b7c7f4827888271a140aa83a30f963acc141839304f20f1c11d80df18ed0f1e0aa828301ae0f1c3f09333047e574a1e3c7cb078e13fc21195d282d72e0c66b8cbd171234ca0afc16b1a65055614180d70f9651c4217815502bd0f1ea05842d047613fa0afd33305490556a38842f09fd054e23281530d2a035c1c28413042a19b40eb815508ce0f1c139849105a211740af44918f8e246c23097fa878f1c9c34a83c708f5119e23283850d2a035c20982150cda1afc35e86b918f6475c6bb82e288cb1a3c34a80d7070a085400e802303ae080c0aa826525ba0f1e393868f0f8e19b400e802312361d54bfd83c708c300ec1724155870a3dd434a942e82a7054c1c2869501ae0854336801d00461b3c13e86bf0721054e1c287c728361a5406b821502aa054ca1787270f8e19b434a801d0046278440a871f0e15104e1c287c72836104c34486570d2a0074011946b088a4d5c17489e1002613d41f9910488271a2420986e508af51ac227c1b905c9104ea3586890f8e1a54c1386ef04fa1ae400c972c881b1dcc3bb85b4861b551c18643ff8f7e25721d8d247115248fa1cec141028a2b2a19ac3350a6214ec82b433b8282050c5a543359fee14bc7fd4247a04a486446a921483e32cec13c41d38ed61a120d3c219034e1b0427b41a7804e00743cf879707fe178c32a82190cce1e944f080170c8e1c040e981f1034e046470c41f1812a08d44be41d3803a038406f8682834f199c013801d0f3e1e5c1ff85e30caa08640e981072e7a199c013801d0f3e1e5c1ff85e30caa191c380821903e61cf40e993ef0b3a005c4f081f10e0651c42d481a7268625bc10b92c724e64a741a38e9e834f0074013879f0f2e0ffc2f18667002e195432382190e7a074c4f0870328e20adc20081a7018e53ec334821083a7191c38089e10f2e532c0e9821083e70864013801d2fae178c27b86c103e5086611e84f10c0a199c3cf8797004e007439e83ff28e25bb43098219048e1c5c2f089e10a9e1504361892d2dda041c2d88334848f199c278823d003a1e5c30982190e7a1e7c1ff8605048e041c19d80c700360e744928412873b) (q (ReplayFast.packedGroup 6 0x14e45df82cd1c1101d610d925b205e051c87a818523b604848b4864d035219640a49327246e382484c80811f7a06c403a4121a2d2006c10d925b035219640a390f51de6485c090834d054e4704124833105ce40bc8ed82db030a3c9c76685311afe206c41192572492001c08e87e5264e1c0433b95310fde379404190990c8e0bac1ae800900aa014c11181b10d320b24196832f0e92098a173d21705ce0cc600d852b01ae0b6e8b4821b24b6051c87a902f23b6550a153d217028e43d41a6821b24b600f414588d110461f941539427205d006e00d82830436496c0d48659028e43d48b4803d0c9a0ce481782db030a48dc70488d110461f946f2808300ea4c9c198433980360b9eaa481a885b745a400d82830436496c0d48659028e43d48178185059a485c1a085390a6249646199256859b1c0c1dd871a80370a0c10d925b0352051c87a852b0a8a495c09182a7205e06141669169057e19341a09629242e3824381836f1be60b6c00d8ad91c4e5c12166c2a704360aea153d6330351086e0a390f503523aa481780310e7a48a48b48923130657b441187f908de272492b41a9828e34fc920821b2452248c0d482a722d1086e39e821a854f356c314421b828e086c8b492411a7e06a49f586851e2506a60a392411a7e06a48b491db1e2506a60a3902f1a7e49048b4873d2452248cbf741479062051c12781a922d23c4c920424f8506091606b91da835306a492085370a5e49641279256835314acc034147854e495c0a3852f0a5a0b349204147a2d2091492c873d24520b9c15392570672485c1bb924103524924bf78147205d0dde12282cc8673091492c8831096a1282173c345069e485c91b86550a9e0522166d46f24b1091639e91692c8a490412289831e25091601396450b4e0912153c6550a92497415392590952624492042a790624904127cf170ed909162a6909484370a9c87a922922d247a492041a98cfa51441624177812a000c0b6c33b265104c604a8aed0005049e65e84e71975044e9a0810502c101ae9b38127000606a403582130406082c33686550262044c2a2901f02da0a0c34a845b2b7a2304a0e8a1f06ba0ddc122416d88b652c2089c2130406044c1bb8bcc822704c4b089367024e000c0d4806b0426080c105866d02ee230413e835d02ea05b414186952dfa091410d81132b7a287a122d027241e457c91580311052093a0bbc66d02ee090e32a81f10d2d05de09886550cda090c22e413180d6080c105813102ea05bcc17845d174104c632a806b0426080c10582cd305e2e847d986ff0de601ac166982f0caa084c105820317423ecc3889367040601ac166982f0f2e4f3c1058ba102ee04c417586950506049c0d48771048a047c76e42cd8caa082c336824902da0ce41bc936704060ddc32a812703521dc41668acf0f2e407c9e78f7107a21a5413482e687a311dc94842cd8cda09244f0879706ee05b4093806b26ce080c105866d04921b0c36086a30cb609f423493cf059a0b941718453157a154a1bcc70111c6150429486470d4227aa19cc73906710cf60f894b086730ce41bc85b50cda092401f86a702da01ac96782e486730de42da866d049200fc353820b06ee196c32a874d26ce080c17193cf080109168af930f0c52488a093d367024e0f44122833900921fec17281c5afc242a4855963d0f460714633829b10050ce6093806b07a2084c10194b127161b0c124866d13c217fa13fd15f24464a2431441a984fe0acc03593670426080c105866d03520ddc0b093af067a0ce466081770e0e0b3ca3c96d08353195413f820326ce19b4ade8467212e06a423282438426080c1058013004211344b187f283534d9c13f81a904860acc14187a288cf09fc1e8c2030cda56f414193670416049c122845d118205d46da80b922be488c1a8922a848701ac3369621186a4de421441a9a6ce119c09380130cda080c109820b00421fcc0b6816f0262195413f806b04923ecc31e83d1106e116c3879479264e4f443b881a9048511ce6008aed063237ba233c27f040656f4035936704924b3c9cd909708cb02e422ec65500d6084c1348fb302ee10a438089e284ff117423284670cda01ac13f816d02ea52c49b382030006457c471847322fe1e5c35f93cf0a624a42239c66d04920e42233c45d0cda01ac13f837702da4d9c10982030492035c2328003212e0d3481c829b08ce4b3c8cd8a87028a2aba233c0d72072044c84f80f71446050c4f944658cda01ac13f816d296250cc41b82e488bb01aca58821308b7195441b871108af00949af444fa46a48cc249923c8897035c8174411812a085a0f9c8f511f5056e0ad86e50cae4d5c008946b0de607c49ae841082b71cf4225842f0e7a195cb0981f3123e218c0ad41f38cae4d5c00a84450d1a278431e84570cae4d5c00a81f321710c9e05d94c682b71cf432b844508961f24aed852b26ae005400980112fae30dc626891f0e2e17cc4e4981f216635441008203040a1cbc26b974f285e12140ad832688971cf432b9357002a004428084f7034e112c61b8c4d123e27540f68485088a584cad5904c889714040d3946b0d1a113a216cc2315a22b545858ad2810300f46b980808853592441b93b688270e9c05c43cb96ae050456b43c7a69e30442e48c0287730ee42dc94bc8773) (ReplayFast.packedGroup 6 0x6a41578129006e02e46e29304875b042c08680d7010e041400e95e9091a06a436989b70926272c5818b8329560abc3f1862302c2478c979912724f2197c01e813f17a50e0629d8002867b1b943794337947a481452d416982d2500217bc33711a509f627f827c85eb45b4789924284fb4ccc03a404d8022013402482e91fba0d8a0e2c33d0429004600880b903e20bd4008c1c5074600420e2c27d038a0044024800f219e080c1d687a50f2e1e7c1c0945307f909f613e82f5889602540248717138202e213ec1c5008a003c10a863b04f90b3635490c084f334cc53a83111889071602282bf0d2a112c02482e505d2011415f82b70cda004400a8693038a1a8c16b84b9076e10020e2c045057e0adc336801511ed068e0f880b8802301140e282790576068c00896d50092005400782e50e3a109422580b904da0b344e042798e7a068a008c1a304f20714026804900220e9c17a8695056202e42f3957109fe452a17ac04905ca07140d183a70172071402282bb05ee0bd44b1809485eb24ac2254279838a01140248011001e0ba417287350e7a1c7456c82ff1e220f0421f88ee8347071402282bf001e0adc33682810092068c02482e5038a011415f800f056e19b4140804905d2011415f8693002a0b4c0f682b7079e3d4c34a844b0cda10043e58330838b01140268049001e113417a9173085e114c70f82e905ca0fbc16082792fa2071455c8bb9178e0e2c5ea8bc910ce2c9a13cc215305e09e4a298b9885eb0124174844d292600341f783d705ea0e1409d8bcb14422f645958aab02ca03ca229ce591dd911361d4844d008a003c10a982f125609e2226c31301720ea4a178045009a0124007844d305e1fbc77687a2889b037c022804d0092003c4318dc50f45112e02280492926112c21f80b888970054008800f284a012417494e72676526c226844b13fa15c4538444da74233aa225c31907c32c0c2b88d2e87a3075ca7743cf85a616ca1dbc7270d261caa1d6c7cb23ba49f448d83bf1271010616b83ce80730eb40208039216d0eb68369192873b1b0462743918d1a0e421bcd3fb04210dde41b80b884fb07c413e4341ac661ca219cc1290682066c19c434196561cf4342812916da00745c187bb15262cac44a8875119e0c5406b97ab12c20d04174845126a613645c08c130752613c9bc802f282e02da1a0c12906820f5c17182cf13450d0606b83a904e652ac39e907905be3fa48fc802f08010ce606f8b6d070a00745c197ab2eae21c442b896106720d0416f80c7018247fc9af94470f4a09641348b5b2b9a56e45be434196da037c1c2801d17065eacbab8875119e0d041579353022e2e0426c984f0f0e258c05b434196da0ce406f89610bce0bf4167888d0d8e005c200433986720f4c5b0801d17065eacbab886d10be0b8c16094b916fe0d045c286ad0df10d063c88b812376399438b8b7a86732a4c1c2838f03e62d6a198c5b503725042197c39d0c850cb63938dca85cf1c444a786f285b7169ca4d42cd985e005a153c7bf0a0628d2143c7b7130e600a131c747064a0f841db412f8f2e5dba094c23b025204bc1d3821389b2007424580e12f7904be09484d904760a0c24580e10c2e2712094ce6f04c608ec1438213054e0b34ae580d707462dac3e583ef025e04a416d800d00ea45d41ad86ad03c50b6e54b937a82530b345b583ef2b960a9c1438e6f02520e8c2bf85a705cd04a616d867b059a04a41d187cb04762dac1f7812f2b96035c143800d0d0a45743f78a19069a519a16dd5cb01ae521c166812907461f2c11d8b6b07de04bc1eb82a704260a1c7378a9705b6003439e905285b70b6c59b82e797964dfc59542db85b62cb4597886b017a2cc216dc221027e0b6c5ed8bdd294e02f45ef42db8f661ab49b042cd84260a9c3d982871cde098c54b801d2b96035c5b583d707de2d2c62f8c85290e353c709890f017a31fa153ca9719120a1c7378263152e08ecae583a316d61f2c1f7812f19b234c45c28bfd197e04a409f800d167d04be09780df1059084e54b801d1a66084c00e8c8684270a1c737801d07462dac1f78cd717064f7465e4129ab962dac1d18e6f0476007417a8ef118ee04a41d6821301be626c5528b470d0a31344df428784c62a5c00e8b03160a2c04a0595912b0a2b2c1eb8a9329662b943a38c251206217c12783a315b5098e3028a97074636545b583ef050e098c5828ae5152651fc7f14263ab96035c6ca828716d60fbc3028a97047600741318d33170a33643dc813f032645d405a84e726d5098e1168d95050e2dac1f783d70c0a2a5c00e826317062d843a391bb1416418a131cb6b07de0f5cae5801d054e2f641318cd6854f171c302801d14fa049c7f1428796d60f5cae58a97003a2ef46448c871696098e00693c2849f064cabd4245895240da10dc34d1fe105260c290fc828f4d943548578824319749c14081868a3c9203ac01b043609140d480750a8a495c295821b24b645a4326814900360204817908f249250544708df8810304840a38081124648a410d925b22d2193487a803d0292006ca16924927d20a1c8e04081828e43d40d480750a8a495c091852b0436496c8b4864d02920204b1441498036051c87a81850895020610d824e80eb006c06b81210036086c0d48659028e43d48ed807524b2))))) (q (q (q (ReplayFast.packedGroup 6 0x74be844c987d63582261c7d7115a3f1a23bc0951802000a22ac6071af910ae1fd842a807f1ce401f43b18dce01a4921432d8d2a01c2147c0272dd9029e37080b924410296607828e81230ec431f4071812202940138070814b009c754901f2702029417282e92ae23c443798027203e3aa4052957105ca0244a04842f27021e9433386a323aa0df405380ed096e42aa053d01f28121e941be8091085e3aa401384bf014e12dc85440a7a03e199c75480ec814b0b9427d8da48123132404880d7004e010c15a887d004e4e02048c0910d26035a048d01f0992009c04880a505c5024623b84c300ea13240218027014e024448096f11b0d029e01384c9014e010c23b84c300ea3aa415a832d0996249c22a8155096d132e013892e899311dc01380231d52035c15982b50d1a430425284c905ca369405986a91c8a3cfcab8972d05d23a244f0853289933aa486080272d224e048f98a3e8987009c99843b18f5a0ec2230cbfb12fe130c26484610c2d1326264801d0582502c1fd83ef17d5132639e84c904fa035c31d94e3076e103c04a91650be23ff2264c73d2645130e28b8bfa86bf1f1c7844329844a16bc194421d843a3c3219fc35f067e49da25ccda505c912d6064801a896702e403a42618d2a54c413044a7803a008c39b89dc89231cf493341d19cae56040e8892087973cac6348b55148e53fc6544375803a1844591813f11890d5e6cc8d92861b1ad43d5428b8e8e31620c0c5cf2f3104e60c9830c80cf10bc1d1823f2b7a035c6f7838528160fbc1eb87d1305615fc9b485a709b20934600806715f606040c2919b02720c5c09f8b950d5a40da033c53b0a62019c1e586ad0ede243444b84b301762c941ba8317206230248154067828a050c5478a8d153e2a1c8a383250d5a1ecc18b89091206242c428885710be23cc1ab95d70dba1b7c14581f500cd04e65a78c63193602ec09c40e981d2378c96a848925950f1e1ee81d707ba124416d83c6892312445fe85c317f11246aed83dd96560f742e78bfc87bb2cac2e5871717e50bc68ec802a843b591ca5441d3920e535417841cf8f4223c435d91b483871dcc2f5415d8506074a072d49d05520a7480a40c3999e0f72024c0c9009200ec0ee949b0a0101260ed904b03ba070c0e7804924f60574a9384910e7a032425383a9096a0394061821c894f076c0e781dd02ba549c82581c3094e1e9c96744a782ba1cf425344b58f8e1ba43888719075d129e50d82ba8187030c9a4449183b658da0aec0492c3205748e6927b042109f601d86ec81cb008c82d80e5120209f2246c2e303b60b921eecc7907ba31a2245d33100e907ee1cc81fa849f0f7c12744858eb62ac2067c3eb019d0f162a083c488ef009c280410389b2040a130c69504c111be26e876888cf3ddc4f6444d89be1132232c1292ec901ee03d80d680831d6c02040858a86021222ec0331301116e3dd8894886710cc5864453978616d20fdc22b03f511362dc878888970e5440044378caa352a1e7c38509e90ede1258c90875b170c83143938b9e1ab495d94be84ff0e4c026897684b761045de424d8fa20906094947083531c9407a416f8a0201d209cc6ad100d00de06080d700360e140138ed90086021c015810b020a0b1c00d83850d5d007e02180a90e26009c0828087021a042c03d8ed9057200ac494801f1c8a4d940ac854702de3faa00fcf59003e4b7c9af401f803e18d431e87f3231e1b5200fc02b0906450cc4981391341006e06b8043003e02a43898105010e04340858037055e47cc03d81a912be006a0d4c1290fc652ac32086331d824d5c05c830480f7042c12681128037007c38980a901ae00dc15791f3021a009c14181590352006c12d82e1008609048e490e3236e470c01e960f1c7e206c8df88a5093e01ecc2f91bc84830b8413f8241243e127caf4921284ff43f424f95e921dd090632f80a90482583c40d88a504fe498421b86fb10321a64242857d0a2214ac29a9549248d09fe1a6803d0da2254212dc2e10482414c93391fd238e487492f90fb2bda1a7437d881b04b62294925807b0a565524c0541a9803e02a438980d7006e0abc8f981290171056616f8be480f7587c28885550afa4a0475d4037821604340438105004e02a414180431db200ac08989290fc600dcaf4807a82a30c8418f82eb029d01ee00188db2c1e20743ec877102b23b8c78d92aa806f0a0c84b95e904fd007eb2180d70086021c08681510a3625ac01b844726de18cc00f4037806e0434013804300f505460868027006e035c021815100f505860949447017101ee290807b263612249814151821a5d34013801d0086111c2908f1f0992520c30b860f0a7e1e5c0a880b900f6223415792c082b30e047894037ac8657a401b810d137100de06b95e9006e0eb40ac810b021a021c08282830db212244e594ab0c4605844db82af23ce39ac32f8e7482b3043414181a9076e3b8c952852b02b20e021dbc10d055e04a405c944703360b7c96d43ad806e043498980370216035c0438105003a57a41d68249055e489c95186d9188e2c0c5c194ab0282188c00143ad81ae021c082867b05060ae409492550db202e41758dc525e247ac3179306806f043408295e901ae0eb401b89b7093e5e7415781290172511c0cd82df258500de04392b125d2) (q (ReplayFast.packedGroup 6 0x54c4342913b17f5017603a805d01024bdc376913b17f60a748c9408180ba048401c8075014a1bc404040a5824201d405c805d0072008c03a88fd0c2e1ae435e800d13ea13847524081aa02288202ecc2900ba0484259405d80ba0e9c952405d870a06b4141812125ca017497b865d06c20fbc8c98dd9014a36a40409278814b49f40528e4f007a449a02ec385035a0484972846923c6199402e96912326044423491e3070a10bc8b98e1f050600e403a83ef0362074489341b186a600f41e58c9f06220bb418541ad85064be48c99055035a06c4125c73d254906c6328803304a6208c3f28ec925c906b603a92f720aa4b9489d900f232504860908283202e464c17592e5007206c495281ad235a010c72b81110566337c8f182df1d024b14413881b04a106b69528283232601d482a8033035906c614192e500ea4be432881b120aa117440d881d104e1f647408e8b23c60ac497b41b1a5ca01d4a0493eb25ee44ecb4991e28243464c06b9055006601d409092a505324b940d6d2f90ca23e5c22e412180ea00e409081f10625048617592e500ea464c06b905505364be4328845d1036209c74091e3103a1f6474592f726ce2fb47e140a5a5ca048497b4039a326092c14182f1014a009c08592f7007206b409092e4835b029401381ad2a0e0bc410181ad06f20294013824b05725924132983f0216224417281b11e5e598a1bcc2f1014a042c01c80752326092c141802725ee5a0440f884701de0bac47292f8835b0bc4052810b007201d48c9802725ee4fac89d81ad23c502961258283232603bc03a9055014a4be439e865125ee11745f7881f25ca211c47282eb0b09029608b80c10496537c15f82b706f20294a398f4108510de68c9807520aa4be432880ef1b1a4b92178c2f123260b1c2328075280e02e2178c07527ae0b6623280b8858f032401b424b80ea464c06b9055053600745fd913b04964a9406b801d2dc61194a178d070c85092e00e80752326035c82a829b17f61cf489d4175a72e49e2088c65125f1043601385588213137ca9d406b80d60df2055c6bf084902265748acb2dde2a4a043c0d72b96111cb19810d003a50fc0558d6b058e4fac04380b912960d8c0768e450b262b62043c10d01ae0b1c39d93eb021204440ba8bcd011202ac2ff943f0496572c2239633010e009c00e82eb2ae205544e082d1023e13dc8598cb318d6175c37e853b0a62605446b898925f60d3445142c781ae572c0ba86e10156111c6b59633021a0b1c78290a8858f035cae581750dc20224055943f049658cc08690a926ca02ccbac837882eb035c0848111015650fc1258027074a0b1c4c2934112f605d410840aba87e035cae59633021a042405584f126ca258c05c894a814f25bc05340ab8e221c64a1f824b004e02aca83851b2886278412580d7010e022400e90bf05b20bc475d451b8a36009c05580d72b96376406b82710dc1146e05580d70212258c06b95cb2c66043405c97e0815750fc06b810d0222009c9f583b7074a30bc2c382e90a460fcc28d80aa8a47043422380d7287e4fac174873b0e6a092cae582d517ee0e7427b451b8cf213da223c109021a035c04487170e2a1c3c2238fb305d20b941fa877b0955144e02696188a232e0c506831916d914361678f1c8a174ce48658aaf072a2f9a281c5b50cde168a27ac73d2d21033606682e889e7105cb98428f8e7a008c1478840871f13cc5a48a8b071e2d12279c4f315220e1c54644f3872a0e2c5ac433d803a0cf401186ff05ca1a9caca44d7a5be19ba264c68d049630fc4f044c3812a0d5a143cb0515fe0a1c57444b1ae0605040a18b52881f1e7c32a82e726490f8e3a786f286ff43f487c84a921dd0c5e0268624859b33b42728a5a846727a49f341c5a67a419207cc22901f106d632a866b0d2e1b9425841b1859a0b920a5c01d2c820712092c727285101ae035837e80cf1b9400e80230f821a5409281f1175a3334a148214800b0014033821081e303c40db4067800a346c6ca8b7b00ce34740a587631879052e11984f300ce365404a8afb2ac253e40a5840f177e28045ee414b81ae347426b8079029640a40d881b4846713cc6ca809500ce001457d84c31a3a0d8418b8c3d29f208cc27a814b180d08ce11984c907c6318a18bcafb012a0d8427687b9062e245c26493c7177d0c5e04a8afb09ea326c60380792196359c18b800289e7019c6ca83ef012a2dec68e8afb07ae08cc27983fb19b513ce68e87b907ae064c724423389da171c48b88cb11921ffc4768503184a318c656813f071605949538003074e2f72033c00515f636542618a7b1422019c53f80951802290427982171a0629e41f782330a070e8cb6c406780ce1d4c6ca87cb012a3004520956129f2288c61e84d7219611dc1d18a4f252658ba033cd9514ae284404a8c0114820f7c1fd8216800b3654033800489eb2e5409f8c9a800b10bc002940a89e728441f58a40800b0e9c04a982b1a3a001453f8a2309ae13ca002c3a3074e0e1404a982b15f634740a58c07177e13cc1f7800489e71ab487e414b89ae052a18bc3a3074e293c5e78317029701e40a544e3812a37bc00140f981a203e221cc193072a08941f28165064a0dac20e877f0f0210e412744d7801a4a4226ad5a1017113461369570899f285c8e944cb9bbe) (ReplayFast.packedGroup 6 0xa62f28717012a06d42328015002e021c26c801d03861c9c392942f02ea138c09885fd00520c542d380691ee22bea0e1c5e50e2e1efc00a801705fe16d4171874f0ea21d4c0e181db111a25543a041db9b0212aa0dac0872dda06d43df87170e8207060d38390836b021c39982be82e305c41b641b1802a07e20d6c6c9087905d604a8003029b12c42634121a0660914815411f806a110a072c6c92985030e11a801722e902f65828a9315d2116458040af9c46526203ed4cb00fa0ba424c8264814f532c17291d11f460ccc975407f8182036c9d582d480fb08d4b9e80c9041a0792037c72500dd005600b84f700fa0e1409495e913921964b169357002a0e7456c87430e2e005c27b80e1010e45d49c794cb2eb6087cc4f801700fe082448e8c13002e136400e86ad08b234ba052c0e52b8501f6043815b057e005cbb285f3139220c4b1687110a56373c4fa83c726f2264ca17926f0006460423c9048802f005c27887c9049a01f405c8f2d1fa6252a03ec017047a021c8aa4017abd2005c03e80c701820074126883f014e030c064835b014a02f400b80a712260324083823d049a02ba07bc14d111902be10587c90e6a1c4438c8ad907860f241d482e30706053405740bd802e01f400e824d107e388c05c40a58182029c2788481003a01f41268017252202f4083823d010e02943f191b30b22607a052ca2d066a029405040c397d22d1a03ec07d017b1cf4053407d803a021c03e80f7019202d412680bd122651a4a2585d3099d02f600e8087018601f458180c9170626640908d1c80fb029c07b80c90d0a09641c2824d09e202f45748af915265eac21a836510da2c149ef891328ee53a44cc8afb158201f419d81f8817b03dc3428259014e093427880bd16f22db422d886d27be51dc19c8b3c817b0d6c08f8913010e093405e8cef0d5a05260a49036817b047c489822109e2136405e8d1507d20e4a05ec7bb014e047c4898221070a02d426c801d0d6623e405e83b913ce353a08fc0f70d0a096404380c3014e0e1412684f11332048408f8d0b19ca036412a40f7810e030c0538385002e093427884d9003a2fec55580f721ba075c4898b2b13322fcc090c1411431030e278824d016a005cc1f8685019200745fd8be316562aac3dd83c7018503de5f18aab17e208acc1e40c393ce2ef2053c017049a1adc00b80c9014e19ec1ad80031b9e562a053c0a7018603dc050926681ef030c053815b01ee021c00b81b5003a2104126942f1a0e0cba07bd231244e124c91140c3814e005c126801d0186086405c92b706ee5262061c0a125822614a1740a78f92005c12684f1003a4fbc0548f35090601f448d8c4d017250bc91740a58552029203ec4f127de2c7a00bc087002e1cf415d84f1002e021c083824d019208f418b983f049257a439e80b50c0a00743e481c1074a184c5e6807d07ae0b7c3bd88ef1e3a384c2f7899d12c602e41238a191fbe0d34a32407d85060074171908115b21dcc4ac8217067601f41758963023d005e04382bf01ee19b42788219010e5bb40648107047a09340908175035a431400b80c3014d06b6336803e82eb0324200877b27810486083823d01ee19b42788219010e5bb406380c129861fcc0d593e7090a00fa07bc087056d005e1f18016818719cc2d840ad906200ca052c6d317f50206ab880b880bb0a6c03a4039a3b61cf44c1403380ba00e404080330cd6090a01cc03304960204052947905a61b2402e80330cd600e4011803e814b01741c2983f00ba00cc04082b715de517a040c05d006600e403a8081070a030c056869500e201d401c805d01020e1406180ad232600cc01182b72c9209bc0528353069e0d1489392c524f2393c0958f2f07e60efc39c891b081e396a056c0ad2a621fd2061d1930102030c052c039014a28f2061c353069e0d1489392c5229a49e2052c081070a017401c8075014a02b4a988215174d029601980750d2a398a040c081254a104c03a408180ea017405695311bae478c82a8033007228845d780b901ee0bb485b920b05be13d2019c6ed00ea44ec019808125ee030c03a90c1014a0a0c85b82eb23265a1c40f8847063e03dc82a82af02a9030e040805d25ee00cc85b8463014a0bac03a92a5283e464c18e841515c100ce02e803927ca048416f92c52326020416792f700ea44ec052828325f21924175905500661174b34881d0fb21a0420a82830c3e030c473412180ba47fc04040a580ba01d40568bfb05524152040c03900ea464c0908081258a05d405292a482eb02049628121232601d401c81751266449a0bac08119fa0ba401c804929910206090919300ba00e403a808121820b9433796651e5e0f0493c8a1f068a2b649524081a5f2020402e8175070a06b41578584835b0b7c905919325ee1924141807523c60aec148881b2c1e006c0ed912682eb04848c9807500724a9450f8353068a05d48934121a32601d489d808100ba162c09082af2c924a9470f9173085e06b417282e3016a0fbc0d88353068a449c7279278836331a45aa8ca9044e329a0d6c05d00ca464c0d892c5050a33f41a7879b16e64112090c05d0102162c20a807522764be414192f723c6048490581ad036333fc16f90c0835b01740328039050a0232090cfd502230a4442140a5869e287a040c05d00ea))) (q (ReplayFast.packedGroup 6 0x207c966884700f619ac17180e90d52135c01f407b996a054200bc01700f62dac064819b017101ee00a802b0192005c039954b16d600e605c97ed181a3542015c015005600ccb198029002a00acaf480328057110401c807d0086042c06b81050a860324060807f00f60924157802b01031f8c00f407b8882356c03e807f018201ec00a807501ae009c07791f302b20ae41c284b5234e4544a27915b23520444472407f8192005401b919c80fb110400a807501ae01f409482af010212e203ec01500ea110403e84b91816135203ec0271bb20054c1f94eb2eb2356c174844103b21294789852b1dfd00e600a8039002a40346e0881f108e00a475380c1038a069400e80ef00ea01f482782df1fba3fe4043904702a231741478655194614ec57d8733015e0b9c03f407d802a01d48068dc1103e211c41088691d4e419407783d705c601f482380878e7a31740a8407d882e0d3c190831b0d5a0bac89283ec80d3005407791a52e924c2a02dc015313500a600a8116802f01d400ac0150e6600543d2879d010e097c00a80170e6a373c7344015810e016c061801700d202cc08c807d0b4e016c0148465002a136405b80b9014e2c7205bc02908ca256400b84d9298602f405b8161087a1b8205ec40112de085a059c465016602e402d802908ca270205bc9590ad206f435b969e8167016c00a894a814f25642b49491037901fe39c82c280fb01a42a7809480d3016c00a891500d2016c043807d2e7a10fc06d972c80fb01f4034805b00521194043801d0caa0ba417289c100fe10047888e45014e0afc15d873b016e4ec2053c05b05ca119401482e90932021c03f89c11e225ca400e80a707522b645dd84bf2101029e014846505d2126404394cb002a189c322407d80d2016c23280bd01ba02cc72280f7014e01f4a1780150c8901f60148069010e016ca65846506f609fc03e40a78c6e3914059805b2e52021c232873b0752029c338827527620b7207bc63700521c6c03480872396132416e875d057e0aec3388ad881bb016c17240bd80d2016cb94808727fa00a423286470e02168472281ee816f12fc639406980b600a42328017010e4c54496405b8052119400b8107021e032418b806908020b7c06e862d0c7a19043ad845710de52ac02d80f71eda05c405b80bd285e000c1ba922c817b02dc04382bf016e119401480c900d2100416f8107021e037431e862d08ae19043ad886f2956016c07b80bd0e72306a05bc17100520324232806908020b7c083810f01ba18f431684570c821d6c43794ab00b60f5c18b8133016d05c601480c908ca01a420082df020e043c06e863d0c5a115c320875b10de52ac02d80c1018e4d245a383bd20d2061c099c73b1835016e23280290802005c04385ed0f5206ac629813300b65cda06ec06905be119401480c90802041c0878017010e03742f687a90356277c5a381711799037603482df08ca00a4064840107ae041c0878317002a021c00e80f7278a037405b8301030e09241c18091107e1cf4bc340b7870a00a42328015002e13641d48091017237f44b180b6830f00a4064846500d21004083810f0182031c9a48301168e420c4e882730172070a07bc0870356277c78e8b4702e230e206ed3c5017b032403482df07ae041c0878317002a024423280172e5600a400a8087003a37f48ca876506a60a640c38663154610b415f80af038101a608380c9021e0c5c0148465002a005c03480bd01ba17b49e280911bfa03dc3b2818709e503de00b80c9005203742f6801508ca4f140488f6d12de021c39e80f7099e354207bc46507a602e206ec0c908ca00a44b7810f020e03740d584cd168e0dc45e640bd820e03240878317042e01a40148465002a005c26c80bd246648f422784a9247203dc0b040bd802e00a40648107021e0c5c10b846509b202f41c281618ad2282cb4f81bc817b041c064810f062e085c23280bd0d6e05b44b180b881ef412c0878465010e4f442bc81710dc102f6064802908ca005c04384d906ae02f206ec0c908ca00a44b7808703563ab42668b47268a0adc4318d50816f02dc0da4069805218b431e871b020e032408783170052119400b808709b201a406e82e305ae30fc617896f200e0d5c55c40dd805218f408380690a5618d423280c9021e005404380ef01ba1cf41db83a5026601044b7816105e5037601480690c7a041c064810f0182031c2328015002e021c6e582bd0266132439c81a70082306c4b786ab0c621d642f640698c7a18d406080c7021e041c04382e3060e30bc35182d30372308415f906904f500a601484650e2a1c3c03480f703621dec0e181b107ea00a439a82ff0ef61dd40eb8717012a1efc07b80dd08ca005400b801d183612fc63983b119ca2dec63f8afb19a6084421c873f197106c601487350f7e06c40ed877d0ea21d4c5408bd683b71a6c20641b183ae1c5c04a802901ee0e14232801709b2076c2d381b1029a1bdc57641db81ee070e00a8090836b0534b4f8aec81ef119405c870f0e2a00a423280698f0e119c01280f7075100a60da8465002e1794b9584d9003a1c5438b870f012a00a43d286b1004a01a400184e302620dd41ff896680d31c3c38a8029004a1e940da8465010e0074a1780692db60eecae0817105c642041c64069a85e1e94b728671079d) (q (ReplayFast.packedGroup 6 0x216c23580770866148201cc03300f6004466180ad195e296c0158165015e144495986e1007102be019807b03ae33bc0578ceb2bb64cec05680870022330c2e482390f9200ac65792b317521b8417d8325028626c493781df000502be019807b0022330c0eb8cef0e8e296c015822900fa13b4afb83ac802300cc18980b9010e09b4056807b00460b3c05782b10d263d0cbcd86e1037a000c008815702562ada057c0af006602e4aa980ad00fa1b8427d933e815f00cc18980b9256601ecaa98ce3059a0b3c05680b312e60b946778511037a2edc05a960719d602bca608e2700fa00cc03d80b912e606f4aa9809509f644e2057c0330172554c9a8408780660c4c05c80af010e0b3c17e82e50576039c528408780fa00cc03d8313015a02bc95980b7016633bc3d9802b070a02e4ab88ce30d660b346578cc3010e0c943a38b6d10b6339c28f80bd2bb613fc946928e817b02b4019831300f602dc1c28cc3256602cc657802b010e2db45d4933b028615c45598ceb0e765e3467440b780660c4c15c80af806602e4189869300f655c40568caf256602bc0088581198655e4192873d0dc200cc03d8ce3059a13ec93640af8e7a02b4019807b015e1b840de8002815f00cc05c85e700460c4c60a807b2ae201f40eb80a719de330c3d9874700664acc03e807b19c61acc0568caf00561b84001885b0286339c4eb933a815b00cc18980b9004609a42f383a52e5e3edc3818c14814f0b3c62d979a806701f4019800d14420c445d780a729f236541d18bbd085e387cbe8939e814f00cc006807d14420c445d794f917b22f2c6ca8b2b15562ef41c48165007101f603d8ced006600345fd407b882a00ac20a92b300fa02b4189814f00f60b3c4d98337041e29d4afd8875101621c442b8a4d014e0c8c4ab850d0a22033c53740a7a3fe55bcba98a6d04b2125417e407b80fa02b4539841525660c4c141814f05d629541ec807b28f226cc5348a4d066e1acc192975710e221d442b88a12e0e00ac0b2975306d65aa40fb80a6815b1054115802a80f701f420a92b3058202b40158a4d14aa1054115807b01b602da056c14f082a0374189407d882a4acc189814f045e0c6405e807d015a0b0405780dd84d20e943938b5f06f902be20a8cbd070e036c0578d3281b70c941c383d9076a57ea056c415256602f403e83d9063208bc1898283029e0baca3c89b31a2632f40698387064a02b45c181d71a661d1cafd95f510e221d4976885711421e3401597532d52137c25d40bd863210549598313029e0b3c05e89b3041e0f9c69940af83ae02ba061c3d707b20f3466b40bd882a0c4c18c822f029e0b3c8ff89b3197a02f469581ab0a1a303495993af064634cc1c387b7083a21c442b956f13c6349205ec415017a14440ca831901860fd49598d330b7654f401540c392e2053a05ec319029e554c68983f32f363abc071875b090e34ac27d813d2d8102de53a81d7141902ce0eb803300d202e4bcb8385015f1444056c0870055029e26e84ba810f01ec03e803902ca4c04657407d99860c6466b407b949a296c21c8a5480d300cc4da80b880bb064c0ff403380660e9c44f403380fa017403480332daa58245388cbb00f62e040b2838b0072335203ec0332daa321202ec0332ab60e84217805c80f753e402e406980665b545804039827e0f7c079403380d22b2c1d396912b7a087cb0480390c0a4ccc019956107de31f451e8c5f1696556c64480d30326315417b891680d30e9cb4896092ac20fbc0348b0313fa2b94549913f160901a601995bd040a15c44b18004807300cc7a4955300725b546ca956114e232145808569197633545c08b6702ca0e2c0794039806651e416095530c0a01a401c89fd22062b941188d952ac22a4ca7e8b0480d318142df8d952ac22eca01cc03328f20b04ab882592aa63d2401c8a4d14aa05941c5832506ce3654ab08855141a29d443094f2807300cc7a49553007251e426886c901d636541d3956100d2232c42b807b197e2d6c89f8caa80f71f2c0b2838b30920cc2034c6051416500201cccbd19ae3654ab0815f170500ce019956104f100ce01996d500b900ce1d387b52ee208b49fa9173007204fc2e3969107de00cc53e8fe32b0e40f419186d724fa32f202ecd2f189229c201cca0d17060c4459e403399ae29541888c2a80572ba4581831913f9005e00a802b00e6045c00a8075002e03040158073003a00cc16f803923b653dc5fd95e9057e467409485a5017100e600b801500660b7c03a80c128d646742d282d88067005403a801701820324825918916d600e4a35803301720b8c8d4919d059e0b4c23892df086e25ba01ccb6b002a005c8c48075019200ac03991db002a552c05c819b0071005e015801500ba00ac039801501de005c16f807500f657a401986532e9201f4034807f307e03849de80b880ff043415d406980560054af4803301de194cba4930d09524c1403482330b1a0d44984407d802a47fca4c9479261a5c04982407b802a01eca3580331b82208c440865308ca00ac03980751556047c05c857127ee2fe203dc01d17f600ac00a8075019201ec01996571b82208c4408aab1656047c2958141012a44e203dc441015a44e40c28aaa807f005465a4017802e412c060802b002a007407795e900ea00cc3298dc12e92) (ReplayFast.packedGroup 6 0x2fc2058c727003200ec3e3833d0e8102060408019002e02f2040c0810e4e02c41c280bf82a63a4a058c0170f7a02e400688528103003400b87bd017202c4302841501120204549839910a502e605c8a74817b008c0339322817308bc006841501122ff443b842110ea1fc4582801d017a00643e380b9017e2e1405d80f9273a311205fc7c7295d02f60448bfd045e105400e800d09b22c1443b80790842064443a8d150fe213bc07e80bd123a35a45c28d2d0e4a1454ad585db097a167a05ec00d1a62594c05cca7509d234c205bc22915d1022634a801d0f8e022427c40ad812a05b410b40898d9a272caf8863b0d722784af8869504fa5f8c3e3800d2c5a022404a816d16390226006978d2fa6252a019cb0300721f2401780331a3a321c0a1808919da0e542b684e3000634947088b770e4a526cbc68b2903ba1572044c039085e00be017803980660f8468e402f807200cc68e8089170600bc676812907f60fbc1d18a73190e05b46998cd72dae32f2017cb03001a00e41c2808917061f240198d1d1396321c300856d1a56349439280ad1a6617543a889ab005e0804101850317d902260ce83f907e62c0c6998ced19ae321c3a382db300900e60198d1d190e2c0c0a18039170600340eb8d331b2a33b41f38217009220c44fc4039990e00cc68e803907ca33b4a0583e0807300cc68e8c87028a06bc208403381120034019803901674cc40b7403999da007c00a93a9160600e40598b8300665f946978d7d190d02ce00b801f006608d4064811481131194019800d09161404019c0391a560034aed8b830112169c2ef8d33015e00cc67640af844a2b1410e83e909363ba2044d5db0afe2c0c6768717015a34ca01cc0390e2e34ca01cc0392bb62c0c04480ad19d90226ac98039811234bc27480ef00710226539801508ca33b40448d33191e02ba044ca731606005c04481a1002a61cc11a8b03002e007c4e58d2f138a04546ab80c5017e39fa057cb031a5e15bc0d48d24815b00345c1808904561edc3b0841522fa107c43a8017030229ca044c22b0f6e00343b0841522fa107c43a880b170602240578d1d015a34bc22a8c86815f1734b5a40ad801a022420a876128d213642e9987e811302d426c8b83017629cc00f8116805304d457d8cb1071631c2013c029003f005c00680ad2bd2007c1c284b50111007e05680d72bd2150c082810b0192005c0068027058e3b648b194ab0fc6007c2449166815b58cc00a800d094102268b8849f22c5021e65a8d1c81032fe45f1918b1aa2524203ed42f2822246a03dc54f038d01a611b9072807f0ebc3774039801a05ba01bc0bb021100ce21783851606185c26c85cf049a29cc11f8c8707d6202403c95bd17f500ae11283db083d00660068074802303440698c3a801b003416c800d002a004414180d72dc6114406380c1002e4fdc4e2957128f2134cad08feb16760b4c9e294730e6214742b2401180220ba40068019058200448258b6b017200ac00b80df002a52d400e8039070a0ce401b825927d6046c9fb821f006651fcb8d84cb035a0ac40cd8127007e32040b2891919ad00de00b8015296a2dac00e957102aa00ccbde93f7033600dc8c34039801a00445b580b9002e007401c9571184e5ef201cc00d00222dac05c80c700320b44169904b002e005401c80330996134c7f5826b22864d2c49a8377057d00e600c800d00222dac05c82d1209600ac00a94b5003a08f49fb91ab004e00dc08981f329ee2c0c6438cd719da030c4d88cbc803300340088b6b00f500460068015002202e401c801927d6045c9fb82df00d101ee05c801500f500e606f80152ae20bf401982df21a50066006801d002226a405c802b07ae006401c8c87177a31b462f948b03e6064c3708c552eae01f412c8c2680fb2b2c0b28015120a0b0403dd89b00d351e40194039801a0f5c00880b9003200744d4802b002a52d401c8ae516062ba455587bb03e61b8456d8089064a21c4436885710be0ecc1b4824e8073003400880b9002a52d400e89a9005610041eb8019002e037c09f8039047a323c9fb90d3101a0c5ca7482c701821f748c890e08073003400880b9002a52d400e89a90056100401986c91f3656847f5845f054e55c2019c9c5002d00ae00b80df298603941679447138a005411e90d32f2a4524a554019802e0054a5a801d16da2e0c5958a9316965eac3dd81f3072a10745ad887110ae00645b080e523e100665498015003a0c94ba98259313655c47584011801a09043cb8129085e08ec00a801d002e084c1fc810301822714bdc889101c2046c0409340801b00cc00880690056145c00c8e55085e387c1f78309001a132c9cf40198066004401587cf00d201ec01c86eb30021ae403e86851ac60dbc1fe801905ba26fc1f7812e80fb004403480390dda136403d82c10056145c366827d08c2559417483ef1e0d00e601584f500560fbc1eb8385007101ee1c2802b05c60f5c1f78039801a004403480330056145c5108bd92b162cac55580f302ca059c5e591a317e900ce0f880108057068c008c07b006602b465789a714b60c4c05c807d010e09640088cc300720e1415892b300560c94059975319de2ea442c88550f661d1c3f888a110c25afc13182c1013e07dc0cb947905ca338c05a82cd0d663dec2c180fb09f6)))) (q (q (ReplayFast.packedGroup 6 0x27fa06dc0151481035600a8a38819f005452440c9802a28ea063c0151485031600a89f68187005452940c1802a296205fc015145d02f600a8a5c817300545024093802a29d2046c01514ed01fe00a8a1080f7005453f4065802a293a031c01514bd018600a8a5680bf0054532405d802a282202dc0151495011e00a8a14808b00544f84039802a27ea017c01514c1009e00a84fa8047005427e401f802a299a00ec01514c5005e0118015804e0074017805b002e271400a801f022e009c09480172e320e14006947f1a8e21b49ef887510161eec2738039008e310435a801d002e46eca3f822b016a0112023c01d002e00e48dd80b5001a0394a3c8cd501aa0b7c1ed84a3247901160228cd507b6064c0234045803a005c8dd947f016a01741fa804480bb007c00b800d004e007417182c105de096403f97d10e7a1a12023c569036d009ebb280268073007c3e2402780b6005c00e80272e36011c00e805b00721eec00b80c9237651fc05a84e7190a15a4b8b89e7000606540c985a7273634a466a812d2bbd011e00b801d2e3651fc01c839528b5011650589e719090086203805c8027000c3b885390702238cc0a87012552004c01085d71d962f02021c01f2c8500b600f8093065a00b438c871100860ebc0304043801a00b4295805f008e011400f809300c60abc56c805f0086007c049975b2be214ac141938105ca4adc788834080c7007c04996d50506395c4c2974f0dc2425c2134061805a007c011839d09f500b602f804700860114016801f01260a0c0309507055e0224006806302da435c87d8aa921c5018e0eb8d6b01d90186212805f008e010c022800f003e024cb6a87c91cae4e040308063303e019403d808d2ae21a2c659408da7d609745bb94d280f7007c04993811cae1f2402f800f00c2018cc0f806500be011c021894a80cb13040d2845312362b640a3935f0695018e02f80470086183405b4061803e13ea02fc01f01261f249c0808d00ca017c05c860d0f4e018c39a806115b257c42cb8b291f01018600f80b90c1a008c03087190e220e741d78d3880c3007c72b808d017218343d3806100be01ecb19806517da238c05e81cd03960ba205ec01f01260a0c006816d21ae43bc1a890f680c7007c046806300d201c46ec40b98f92007ca4093812f1258cc05bc00d06c502c600f8ece815f007cac040ab824a11ea045c00d205101b63e38e93282251640364085881a11fc48a4081aaca00660eb8019003a1dec1ea827d0e7a1a540eb814a803300641498f150032204a033c01d0046577200cc0190d2a022a00cc0190e7a022a00cc019010a5b3200cc01d03ae590410a87c10eea07c41fe401180ce00441d1842e8023022400b80190022019c04984ef001a2f8c52d8ae919c602dc03c80d302021fb43f4882f27be020405580af02b640dc81584ad09263f9c0b5902d18624f9c9e8847d23e502be00b801100ce006404484ef19c62f8c52d8ae900f2034c00680b702021fb441787e927be020434280ab870a02245f1800d04b251dc1568c310cf602aa040c0170022296c006808917c62ba403c80931f81019e04083850112019c28b8e551c3e0fbc9ba80af016232241cb8b04816302c41cb8b0129a22a4a058c017147a2d2ca7f8c84815f317c1cb8ae480cf02041c28727017e019a040c0810a2e004457480110102145c00b8a5b016e33ac0448be3001a01e40eb8cef0f6a15bc67380af02024d3446686090ae216b4aab8ce4815f005c52d80d103e230c2040c0670746022400680170126020470f8e5524fa409c12d827f07de0a24001813f160a534457240818112024c0068bf914e2515c5804067802e00445b68a5b01122f8c0068ae900f203f40088ae916da33ac3f5934d100a233448b8cef0e4e31b405c8505041215c467480f519c90046044800d002e105404080b1070a0044103806717f229c45808b8100f203049a6887308320f946424067882a005c008820701620e14044800d003213bc03380af017a4d344398959083102f60068017017a0a249ed8b78815f019c00c84ef082a005c008820701620e14044800d0e4e02bc05c841910ea1fc405ec0bd001a03f205cc3d7039e268a057c415002e081c044800d05122de45a593db269a21cc20c83d7039e453a033c01909de1f3420a80170022081c0588a0d14d202bc1c2800d00ce28f41f2841910da4f7c06140af89de29a44fe8a0d0f9a003453a8f0d0b9e21d443680af10164f7c5378727147a0c3c52a93b10dca030a008c089010200445fc801714e22c0403c80b1070a00340eb8d31139a03440f88c40802302c41c280c50e4e576c00c803b045e067420a800d00222c145658afb07ce1724145828715ca0fcc0f44011abb608bc0ce801909de022400680110f061edc5fe8d151912347c03c80d302864f6c3f687e90ffe22640c5856d0976058c4ba8d2680230064277808901720044006801704b6064463e40b9801a005c5d281911a15004600b819d01720f9c117800d084221c4428801909de02242e4814306b20a2c20d83230e865db42018bd900225742062c19d01620e14006801713fa29d411587b7084221c442895db147a29ac1f385c902860a2c20d835914aa1d0c191976c81870224510800d28b21a1421d8a308183003407e8b80817b003401b8af900f2) (q (ReplayFast.packedGroup 6 0x33e47bd85d5037d025e38b8005011e018c05d808a811f022c0158717000a1c3c38a8025075e500c68e8c3d01ca075c112949f10ea21b440593df011e0234a4682c1012a03dc10b81bb289a0eec0c6982900c1023e045802b0e2e1c3c38a83af1a3a00140129403293e21d43dd80e5003202ec9e689e7024d022e0158717000a1c3c38a8025075e500c68e80e503ae01fc5b78b87021a08bc3dd841f1d1a21d4450849b1ef500ae38b870f0e2a0ebc68e80e5003200140eb802b00fe2dbc5c3846f072a2a52043c7210c1100ae1eb8717000a1c3c38a8025075e500c68e8c3d01ca00640eb83e5135a48444d7806319e21394043802b1a35021e031879119f20206584803680d7246c2da853d05ae03ba015c7212941006638b8c7e80131c5c00281d70ea61d440048b4f01b6318c638806b192e006468e81070f7600ac43a880b20f60f6c0c995ea80d71c5c002800918e2075c5a7875318c60f6c3a88c9501b616bc7c68e4b1a3900263a98717000a075c00480992421002638b81d70eea104438b800503ae0204035885f10da1d4c3ba814d001221e4a4a83850a16023c092408180d6217c43687530eea1c5c00281d70032025408d80091a3a02643dd8217024a107a035c7510ea61dd43a18717000a075c035809b012a002404c8217010a025c6c483470032019c04a8217024a48841d28845023e022a033d6f715b9006638a87170f7e019c00c400581020012035c7510ea61dd43a1871703ae0254004809900d6085c07b80851b120d1c043929909da34740338792810f075c38b87530eea002404c806b0f3e1cf473d808680130254004406b89b2075c38b80952e86181438a80df0ea21d4c3ba87430f3a1efc3de8099042e01ac0428385012e362420e832310ea233c04e8329026e2c4204ec71501be1c5c0eb8b8d16ba455c70a406b812a085c0428d89012e01acb558adc810b2b9c09f8b6280d70c8c1a3837d00d609c413b8d42803300643cf879d2fc61114042409b99f62e4404a8137162502661ec83e516c5025e127957d171d01e60eb857100f2020c2de949081070f641f28a8e80f3075c2b88a8b158e1704b2a402b969e00ac6314037844600da02dc049020901561109626804f26948d987e3098a5c2431d802680a72b8c54883df1591012e013807480871b24b82402381f204cc1ca838b00b5006e5828bfd00f2024a00ac19d08561f0c054801b0f222ca4393801480370674af4877b012a00340b6837e802b1b840bb400995da484410b4007a8d6001c13e80b2800f001c0ea81c903c2576c83f4007abd2010c00680150506041439e800900362864003924722e2499c81b924d03c63c4c7d781411695001e00a83a50e7a010c00a80890036001c15d800d0506041416f80e905025c1431586350c6e19d417f871b1a9e14ac47789791e3a3c4c24993c522cd006e00a808900861cf415d800d01c603a400d800700a5002600a80430e7a0b7c8ff8584800f0bac16f9479002a0aec02a800d1abe04140fe828307ae02d4004800722b245bc801849322ce518434e90d71cba12a48b6858d1e6e012a003c0b505be041400a8283001a0aec02a800901d2124c24f807500461f2400391f701521202003cd5f03fa094c40d800709521a74164809724a243e450c81f92162305a004cd5f03fa3b848b191f5205643bc922897904a61a7440d80070592002404f809d13b6280c0bf817902020caa02ac0e308e9014e74292708037038c1c29171003611d415d404b80a6142200ac00d01ae0414071804b00aa1cf400a809905c207f412988231102020c23a8b2b14322ef40a282c512f1026602580550e7a041400a80d705be266c041c2e1010649447f890e3052e43ea041d02b237a4e9445f40159d6e005202ac73d01ae041486b82df22b2012c00a80b51d6e400c8b1853b22c645c48b786490d3a39742d383d70862014e44187e710f6001c0c2809b1bca020c004805300aa088c09c82ca8097005406b810505be038c074804b22e2400c86b873d1d6e357c34291631c0a3b4c29d887b114a124c8b3809906862ab2025c01501ae0414071873d1d6e1a14804847522ba012c29d94a4809704f410d8816802b035c08282df01c603a40068015009603cc09780a302421cf4a7485450d0a0b840ae834308ea0d741b98a190232457401e8423069a095c40d811d0e2e58ec6e84121a2e245b424b91668097012c09091710952458a090c1210e7a4022090c3b1024204f615188170e7a1a1423a905280971cf42674015801a041400a83b107ba0bd200ac3dd020a0034025985f025e025c06b82df01c643e48b691fb24ca40cc32884792c1e486c40d800702f60eacad94013802a004a059c015016504ce00a8294819b0054066412f802a186a096c01508ed001600a8004825700540e84129802a0a92093c01520c1049600a8472802f005c0f5411f802a2e9208dc015040d046600a8518822f005419f4115802a28a2089c015233d044600a84b6821f005472b410d802a426a085c0152769042600a8e6c820f005476e4105802a5df2081c0152185040600a8a2681f7005c90340f9802a28da07bc015180103d600a912881e70054c4240ef802e07b2076c017219103a600a964081cf005452840e5802e253a071c0152c2d038600b86fc81bf005c3a640dd802a) (ReplayFast.packedGroup 6 0xa0c7899170803b208c440924720463b4a005d24722e2194c00590fd1da6220c41291710ca600d403982532a560a7c39e9230801745c4005801d249a008c4dc88c70121008e08180f5091a58f4182400ba48e45c4329909d12960d8c01182c5110620947ee923d0692002c6e6921f2392380c91840238a5e3c5c930401da48e194c02c805b1b0648c2008c011003a00940118029084a1aec35c80fa80530d7c011c011003a00a40ad8022805300740088025801a252a011c00d211900460128029011207c40118261285213640084023804600ac10a4025805600a401180892fc6009415593f113e90096012802b80521af401587c70dd500ae01486bd003a129c0f895ee80534d9400e82e4804b0224036401d803a008e04480d6803b007439e827c803b00ec10a87c701124e74036868f01561c0c01f401982760e040c28015802a00349114015ac66004e0069026801303440c9818f03a500161e88009000a1c5438b8445001a0ec2004c0090ef61c5c0eb80ac801300140098015001215c4642400980261c54387800901ca0ebc00a89d9004a1dec2d3800503ae2a2c0628941128a042c56a8ad315765004a918721154601e4ab08052802b004c387871500120ebc01280e503ae175400a8a8b018a042c56a8acd01022b4200ac77b2816004c387871500120ebc01280e503ae37fc00a805d16aa2d34272804a802b00142b680150e1e1c5400483af002600946ff85d50f4a1dec38b814107b6008c00c80c7003a0352011c7150e1e03943d2877b0e2e3234630801dad460f1407689930081006601b844d0fd23274652889922d65a8a00ac5d500261c54387800901ca1c5c0eb8aed18ea31bc5a4844d0191004e387871500120ebc01280e50d621e9400281d70026046c00c83e5028a0f7c01185d5005215b400a80bf003a02f401780c30816065423680d9078a15940b1805f09ba55a200ac005028a0f9438a870f001203943d2877b002a00e41e2802b19e500e6002814507ca1c54387800901ca1e943bd844d002a34041e2802b8aca264c9c8402995d600e42268af0804700641ef83e503ae004c08d870f0e2a00241d780250ef6169cb8d802900462bd2014c01907ca004c002857119d5008e5798039157e25244a68ae30f72021a00cc01303ae1c5c04a870f0e2a00241d7802501ca1dec2d38005022e00640118eb1005200ac548893b127a011454d8a8902d201e2015c571170100a654e85711745008e0eb80050e2a1c3c00480e5075e004c38b877b012a009408b80190f4a1754be9802316d22e7c54e8b8b1686011c4b68def12d20f14236856d09be44c489b97f70d222e6c28381730142192434e8f208047075c3878715001200941d7811701ca04a40254019875e0a0cb7882830f4a46e434283a906de079a009c70f0e2a00243d2877b000a1c5c0eb84f523720e9c009801919921c3c38a80090ef613d46aa80250f4a1c5c8dc83a71a921a1200cc77b2815004e3bd940b07be00243bd84f51aaa1c3c38a80250f4a1c5c8dc83a71a9200140098c1900461a1400c40238bb2620c1f84019954e15c45f0401380121dec27a8d550e1e1c5401287a50e2e46e41d38d49073d00263bd877315b2614c3b987bf0ef6002438a806a801300243b987bf0b6a1c9400281d71632004c2b58b5080271dcc3df85b50e4a00240eb83d10e2a03bc3798ad912361dec002870f0e2e1754c0a801315b20064066877080331bcc56c825f00f9004e2ea85a700e601a42878b6900260e3c03e801902223ecc24e80eb28c1006601184eb01fa1fa49a688b910e616247ad8c5080131c543b987bf0b6a1c943bd800503ae00241ec83e500d62d942b6808280131dcc3df85b50e4a2b6448d877b000a1c5438b81d700d600245b8401587be332c2268cc4801304c41c783df0ada2b8a002c7150e2e075c3df80050012006401580630ef60054030806b2421005603185a7002a00243df802b0e2e00143798ad91236075c014813102ea04b4b4f8f8d09b239ec68e406380121efc0158717000a246c0148717000a002401587bf0efa075c00a85b50e4a2b6448d801907ae02540988175171a000c43c813f00ce21c458788572e0e0fd404240158e2e0014004802b0f7e2b6448d80190e2a075c03180150efa61ec1dd8135012a000c032803b024a425a032c4450c8900560318717001200ac38a87bf15b2246c00c81d70ef6018409a8065264e0054bc54065825a44bc85296330176130c54a406180d60262015c717000a339438b800503ae00ac2d3808b02361c5438780e500121efc3be83bb07ae00941d794031a3a30f43d280190f76107c43693df011e01fc04680dd28ee523412c82c10c26080410198290706018421c8064811f1c5c01585a70e2a1c3c00487bf0efa0f5c1d78d1d004a30f4068808f09d60c9a047c7150e1e039400487bf0056169c3be83d70e2e0ebc68e800503ae2e1c08684af1d19022e38a870f01ca00243df802b0b4e1df41eb8717000a00941d78d1d187a075cb9584db1a36018c2e2830d00fe034425794c680c71c5c0028ce480571c5c002870f0e2a00941d794031a3a30f4072802b0116018c26d8d1b0ec6044a031c08b00561c5c002870f0e2a00941d794031a3a30f4072808f00c633c411180d109ca025c07f8d910fd2064c0ca8899198e))) (q (ReplayFast.packedGroup 5 0x5c00c8b8508de3454aa98c450d6a03447cf8303013e002434e88328033001c0058d30802f024c0088cef228a21d40038d3119b22ea400b801c80073224049801119de45140038d3100322ea40018015827e0072001c073002a110443a87f110e21ffc0068003227a04ac05a912e8033043c64480071a6200640018921015e08e40cf87a68033001c698813b003204fc68f8b850bc208e40cf8bab0f4e039a00ec00b1709005e405819301e20082003c605001a001a005c00b03ae00740178075003e00940168023002e004a012c02d1fe1007e0eb8b052bb6347c0a18c88803b075c58295db1a3e1f2400582390ada349c39286132f1a0074a5785f327e6123c013806e803b0134289898e802f075c5829591001f33bc1ca8c888017564400581d7006200d411c801d004a003c1f995db0f92607c330801f2f1a07840198cb32a92056c17282bb057e0b4c17c828c801f00c401a82390052007c2f093b3002e549c3cb800f11b900a6018821707b200e2012d49b03be178474c82e8803f007c18c80b9028601ea00fc029028600da00ec01d0055002e11c800b007a607a005c1d7003e0094018803519ea526c2d385d71a0a00ec55a8cb7113609a445d80a70e96002a01ec1d7006200d4ab8826b28f20b4436480eb0472175c42480e1009a032c4cb85f3055e013a01dc1d715ee05942048025003e13ac114803119ea1acc069949b0bae34142369569033200e64b9800a806739140c44011802200ca01bc0111a3900d600881148063004483b402f80220422015c011195100a60088b20804b0044684402380b6008c04a85510a9e02da011c00d00922ce4a4d8006803b0c64067400b80223344060831919c1001e00880b2800300040059246800345c400390370002035cb0e828306a24982005c8310001001e00088310015000601284910002008c81b90fd22e200747b24001804a43f40119037006245c4014926705c20294015800106aa078c91e87030776196438d8c090a5649844c9942d02464934003839b00a2015c8e4836f1af251540218ad8800f45c487e800106aa48f40f183bb07ee499401281b3000e4272000c02b004645c401480a524ce43f481b803111a2208c3fc87e51bca000429c85f324c900ae011814880531cf4012d23121fa008c81b8183089245c2011d0fd01ae009493380230162493432e802b246200a48b8402b80564fac8e480d70506008c058924d021e3a84ba7926106ba099a015d0fd22e200f406b802524ce008c058924d0506078cb4a4023a1fa491c29d8022804b0ad4754923122e2491c00882a1004900a601e9510804b01c4933402381ae) (q (ReplayFast.packedGroup 3 0x4c00183a5197e05948a2886d045210140688303013e1ad464493df0f76274c4e7800d0896063c03b81d30d3a3d9a005c01300060e9465f8c89001233bc0038d31012600440058b8508de10e468a955319b1004e00d8bfd001233bc0038d3101260044644801309b200540fd40139912001c69887c9012600440048cef228a21d4405800d295e61fc5c289590b4e112c0fa958c8013000c0038d31012600442bf86170b4e13641d38bfd00360e8c6448cbf02ca2ed4622959129f22e1466c80550ffa0c3a001c0071a6210bc049801119de451443988f310da4f7c3dd84050452274c4e7800d0006004c03b818502fa) (ReplayFast.packedGroup 2 0xd0022000400286ad160a000c00780071a6218e4001c003002a3362001c01300060e9465f8165012600440048cef228a21b411484050016311406883031912001c69887c9087206645c2978d1a5900560038d31075600740088093001233bc0058c451f3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38175 : (runProg 6 (evenMask 217) (s38175,get4 s38175 0) p38175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h36 h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h118 h122 h124
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R Z6748 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R Z4747 u76 76),Z7413,(R u79 Z742 79)⟩,⟨(R Z1549 u90 90),Z5292,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6091,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R Z165 u36 36),Z3639,(R Z6909 u82 82),(R Z165 u36 36)⟩,⟨Z969,Z4890,(R Z7595 u118 118),Z969⟩,⟨(R Z1919 u102 102),(R (R (R Z5545 u36 36) u90 90) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2670 u36 36),(R Z6206 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z378,Z3868,Z7097,Z378⟩,⟨(R Z1179 u88 88),(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z7764 u118 118),(R Z1179 u88 88)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5738,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6390 u88 88),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u44 Z578 44),Z4250,(R Z7234 u82 82),(R u44 Z578 44)⟩,⟨Z1392,(R (R Z5153 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2303,Z5970,Z2303,Z2303⟩,⟨(R u63 Z3233 63),Z6560,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,Z6775,(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R (R Z4774 u36 36) u100 100),(R Z7501 u88 88),(R u15 Z759 15)⟩,⟨Z1631,(R Z5428 u90 90),Z1631,Z1631⟩,⟨(R u49 Z2515 49),Z6123,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3686,Z6961,(R u1 Z213 1)⟩,⟨Z985,(R Z4922 u76 76),Z7643,Z985⟩,⟨(R u38 Z1937 38),(R Z5574 u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2738 113),Z6246,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3994 u90 90),Z7125,(R u1 Z414 1)⟩,⟨(R Z1208 u22 22),(R Z5055 u76 76),(R Z7830 u118 118),(R Z1208 u22 22)⟩,⟨Z2130,(R (R Z5774 u36 36) u100 100),Z2130,Z2130⟩,⟨(R u63 Z3037 63),Z6435,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4482,(R Z7269 u82 82),(R u79 Z648 79)⟩,⟨Z1425,Z5186,Z1425,Z1425⟩,⟨Z2344,Z5998,Z2344,Z2344⟩,⟨(R u127 Z3255 127),Z6603,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3542,(R Z6816 u118 118),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4819 u90 90),(R Z7524 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1712,(R (R Z5469 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2536 113),Z6147,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3741,Z7009,(R u86 Z276 86)⟩,⟨Z1023,(R (R (R Z4956 u36 36) u76 76) u100 100),(R Z7685 u118 118),Z1023⟩,⟨Z2007,Z5639,Z2007,Z2007⟩,⟨(R u127 Z2846 127),Z6282,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z472,(R (R Z4065 u76 76) u90 90),(R Z7168 u118 118),Z472⟩,⟨Z1287,Z5098,Z1287,Z1287⟩,⟨(R u122 Z2168 122),Z5825,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u124 (R Z3122 u108 108) 124),Z6472,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨Z697,(R (R Z4566 u36 36) u100 100),(R Z7313 u88 88),Z697⟩,⟨Z1482,(R Z5229 u90 90),Z1482,Z1482⟩,⟨Z2361,Z6030,Z2361,Z2361⟩,⟨(R u127 Z3292 127),Z6644,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,Z6865,(R u65 Z116 65)⟩,⟨Z938,Z4853,(R (R Z7555 u88 88) u118 118),Z938⟩,⟨(R Z1812 u100 100),(R Z5524 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2607 49),(R (R Z6180 u82 82) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3797,(R (R Z7051 u82 82) u118 118),(R u79 Z335 79)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4988 u76 76),(R Z7730 u118 118),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2038,Z5706,Z2038,Z2038⟩,⟨Z2884,(R Z6361 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4150 u36 36) u100 100),(R (R Z7204 u82 82) u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1355,(R (R Z5128 u36 36) u100 100),Z1355,Z1355⟩,⟨(R Z2236 u108 108),Z5874,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3177,Z6534,Z3177,Z3177⟩⟩,⟨⟨Z717,Z4658,Z7354,Z717⟩,⟨Z1507,Z5254,Z1507,Z1507⟩,⟨Z2387,Z6063,Z2387,Z2387⟩,⟨Z3352,(R Z6703 u118 118),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3455,(R Z6754 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z746 79),(R Z4754 u90 90),Z7437,(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5299,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2478,(R Z6096 u118 118),Z2478,Z2478⟩⟩,⟨⟨Z179,Z3645,(R (R Z6915 u82 82) u118 118),Z179⟩,⟨Z973,(R Z4906 u76 76),Z7609,Z973⟩,⟨(R u38 Z1925 38),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u124 Z2678 124),(R Z6212 u82 82),(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨Z386,Z3876,Z7108,Z386⟩,⟨Z1188,(R Z5030 u76 76),Z7776,Z1188⟩,⟨Z2095,Z5751,Z2095,Z2095⟩,⟨(R u113 Z2955 113),Z6404,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4370 u90 90),(R Z7241 u82 82),(R u44 Z585 44)⟩,⟨Z1396,Z5166,Z1396,Z1396⟩,⟨Z2318,Z5978,Z2318,Z2318⟩,⟨(R u63 Z3238 63),Z6570,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R Z6795 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),Z4783,(R Z7505 u88 88),(R u15 Z763 15)⟩,⟨(R Z1654 u88 88),Z5440,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2524 49),Z6130,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3703,Z6974,(R u65 Z227 65)⟩,⟨Z989,(R Z4926 u76 76),Z7648,Z989⟩,⟨(R u38 Z1941 38),(R Z5585 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2745 113),Z6254,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4010 u36 36) u100 100),Z7131,(R u65 Z437 65)⟩,⟨Z1242,Z5062,Z1242,Z1242⟩,⟨Z2135,(R (R Z5779 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R Z6443 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4514 u36 36) u100 100),(R (R Z7276 u82 82) u118 118),(R u79 Z659 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5209,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2349,Z6006,Z2349,Z2349⟩,⟨(R u127 Z3259 127),Z6616,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,Z6825,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4825 u90 90),(R Z7532 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5491,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2542 49),Z6156,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3759,(R Z7014 u118 118),(R u86 Z287 86)⟩,⟨(R Z1046 u22 22),(R (R Z4968 u76 76) u90 90),Z7694,(R Z1046 u22 22)⟩,⟨Z2016,Z5657,Z2016,Z2016⟩,⟨(R u127 Z2852 127),(R Z6294 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z481,(R Z4077 u76 76),(R Z7176 u82 82),Z481⟩,⟨Z1293,(R Z5104 u90 90),Z1293,Z1293⟩,⟨(R u122 Z2172 122),Z5840,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u63 Z3137 63),(R Z6486 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z705,(R (R Z4576 u36 36) u100 100),(R (R Z7318 u88 88) u118 118),Z705⟩,⟨Z1492,Z5235,Z1492,Z1492⟩,⟨(R u38 Z2365 38),(R Z6035 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6659,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3602,(R Z6879 u118 118),(R u65 Z127 65)⟩,⟨Z948,(R (R Z4860 u36 36) u100 100),Z7567,Z948⟩,⟨Z1817,(R Z5529 u90 90),Z1817,Z1817⟩,⟨(R u113 Z2622 113),(R Z6188 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3813,(R Z7082 u88 88),(R u79 Z344 79)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R Z5002 u36 36) u76 76) u100 100),Z7741,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u38 Z2045 38),(R (R Z5712 u36 36) u100 100),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2906 u118 118),(R Z6366 u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u15 Z524 15),Z4177,(R (R Z7208 u82 82) u88 88),(R u15 Z524 15)⟩,⟨Z1363,Z5135,Z1363,Z1363⟩,⟨Z2241,Z5930,Z2241,Z2241⟩,⟨(R Z3199 u58 58),Z6539,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z721,Z4698,Z7374,Z721⟩,⟨Z1516,Z5262,Z1516,Z1516⟩,⟨(R Z2396 u102 102),Z6068,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3392,Z6718,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R Z6760 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z750 79),Z4761,(R Z7490 u88 88),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5309,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2502 u108 108),Z6106,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3661,(R Z6947 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z977,(R Z4910 u76 76),Z7619,Z977⟩,⟨(R u38 Z1929 38),(R Z5563 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2686,(R Z6223 u82 82),Z2686,Z2686⟩⟩,⟨⟨Z397,Z3880,Z7114,Z397⟩,⟨Z1192,(R Z5037 u76 76),Z7800,Z1192⟩,⟨Z2108,(R (R Z5764 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u124 (R u122 Z2994 122) 124),Z6412,(R u124 (R u122 Z2994 122) 124),(R u124 (R u122 Z2994 122) 124)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4406 u90 90),(R Z7249 u82 82),(R u15 Z620 15)⟩,⟨Z1402,Z5174,Z1402,Z1402⟩,⟨Z2328,Z5984,Z2328,Z2328⟩,⟨(R u63 Z3247 63),Z6580,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R Z6800 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R (R Z4803 u36 36) u100 100),(R (R Z7510 u88 88) u118 118),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5454 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),Z6135,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3725,Z6979,(R u65 Z238 65)⟩,⟨Z1005,(R Z4931 u76 76),Z7660,Z1005⟩,⟨(R u38 Z1946 38),Z5601,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2806,Z6262,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z447 65),Z4026,Z7146,(R u65 Z447 65)⟩,⟨Z1260,Z5068,Z1260,Z1260⟩,⟨(R u44 Z2140 44),(R (R Z5785 u36 36) u100 100),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3063 127),Z6454,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z688,Z4530,(R (R Z7288 u82 82) u118 118),Z688⟩,⟨Z1465,Z5215,Z1465,Z1465⟩,⟨(R u38 Z2353 38),Z6015,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3263 127),(R Z6623 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z6835,Z88⟩,⟨(R Z886 u22 22),Z4835,(R Z7542 u88 88),(R Z886 u22 22)⟩,⟨Z1783,(R Z5509 u90 90),Z1783,Z1783⟩,⟨(R u49 Z2548 49),(R Z6162 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3763,Z7031,(R u15 Z308 15)⟩,⟨(R u86 Z1052 86),(R (R Z4974 u76 76) u90 90),Z7708,(R u86 Z1052 86)⟩,⟨Z2025,Z5662,Z2025,Z2025⟩,⟨Z2871,Z6311,Z2871,Z2871⟩⟩,⟨⟨Z485,(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7181 u82 82),Z485⟩,⟨Z1300,(R Z5109 u90 90),Z1300,Z1300⟩,⟨(R u122 Z2182 122),Z5849,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3153 127),Z6496,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z709,(R (R Z4586 u36 36) u100 100),Z7332,Z709⟩,⟨Z1496,Z5243,Z1496,Z1496⟩,⟨Z2371,Z6042,Z2371,Z2371⟩,⟨(R u127 Z3300 127),(R Z6667 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z139,Z3616,Z6890,Z139⟩,⟨Z952,(R (R Z4864 u36 36) u100 100),Z7581,Z952⟩,⟨(R u38 Z1879 38),(R Z5535 u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2633 113),(R Z6195 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z354,Z3827,(R Z7086 u88 88),Z354⟩,⟨Z1153,(R Z5007 u76 76),(R Z7746 u118 118),Z1153⟩,⟨Z2065,Z5725,Z2065,Z2065⟩,⟨(R Z2910 u88 88),(R Z6372 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4198 u90 90),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u79 Z555 79)⟩,⟨Z1370,Z5142,Z1370,Z1370⟩,⟨(R u44 Z2255 44),Z5956,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3203 u58 58),Z6546,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4733 u76 76),Z7392,(R u15 Z728 15)⟩,⟨Z1530,(R (R Z5269 u36 36) u100 100),Z1530,Z1530⟩,⟨(R Z2400 u102 102),Z6075,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3397,(R Z6734 u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,Z6766,(R u65 Z24 65)⟩,⟨(R u79 Z754 79),Z4769,(R Z7495 u88 88),(R u79 Z754 79)⟩,⟨Z1627,(R Z5420 u90 90),Z1627,Z1627⟩,⟨(R u49 Z2509 49),Z6118,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3680,(R Z6952 u88 88),(R u1 Z200 1)⟩,⟨Z981,(R Z4916 u76 76),Z7636,Z981⟩,⟨(R u38 Z1933 38),(R Z5569 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2700,(R Z6238 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R Z403 u88 88),Z3886,Z7120,(R Z403 u88 88)⟩,⟨Z1202,(R Z5042 u76 76),(R Z7813 u118 118),Z1202⟩,⟨Z2113,(R (R Z5769 u36 36) u100 100),Z2113,Z2113⟩,⟨(R u124 (R u122 Z3005 122) 124),Z6423,(R u124 (R u122 Z3005 122) 124),(R u124 (R u122 Z3005 122) 124)⟩⟩,⟨⟨(R u15 Z634 15),Z4454,(R (R Z7255 u82 82) u118 118),(R u15 Z634 15)⟩,⟨Z1411,Z5179,Z1411,Z1411⟩,⟨Z2338,Z5992,Z2338,Z2338⟩,⟨(R u127 Z3251 127),Z6591,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z6806,(R u1 Z41 1)⟩,⟨(R u79 Z788 79),(R Z4814 u90 90),(R Z7518 u88 88),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5461,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),Z6140,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3733,Z6997,(R u38 Z256 38)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4936 u76 76),Z7669,(R (R Z1018 u82 82) u88 88)⟩,⟨Z2001,(R (R Z5610 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u127 Z2834 127),Z6272,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z455,Z4046,Z7155,Z455⟩,⟨(R Z1282 u90 90),(R Z5088 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2149 44),Z5820,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u124 (R u122 Z3108 122) 124),Z6459,(R u124 (R u122 Z3108 122) 124),(R u124 (R u122 Z3108 122) 124)⟩⟩,⟨⟨Z693,Z4550,(R Z7308 u88 88),Z693⟩,⟨Z1471,(R Z5223 u90 90),Z1471,Z1471⟩,⟨(R u38 Z2357 38),Z6020,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3272 63),Z6639,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,Z6845,(R u1 Z92 1)⟩,⟨Z917,Z4848,(R Z7548 u88 88),Z917⟩,⟨(R Z1789 u36 36),(R Z5517 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6172 u82 82),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R u15 Z320 15),Z3769,(R Z7041 u82 82),(R u15 Z320 15)⟩,⟨(R u86 Z1059 86),(R Z4980 u76 76),Z7715,(R u86 Z1059 86)⟩,⟨Z2030,(R (R Z5671 u36 36) u100 100),Z2030,Z2030⟩,⟨Z2878,(R Z6342 u118 118),Z2878,Z2878⟩⟩,⟨⟨(R Z507 u76 76),(R Z4110 u76 76),(R (R Z7188 u82 82) u88 88),(R Z507 u76 76)⟩,⟨(R Z1311 u58 58),Z5116,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u44 Z2197 44),Z5856,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3164 127),Z6518,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z713,Z4634,Z7340,Z713⟩,⟨Z1501,(R (R Z5248 u36 36) u100 100),Z1501,Z1501⟩,⟨Z2380,Z6054,Z2380,Z2380⟩,⟨Z3320,Z6692,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z158,Z3620,(R Z6899 u118 118),Z158⟩,⟨Z964,Z4883,Z7590,Z964⟩,⟨Z1911,(R Z5539 u90 90),Z1911,Z1911⟩,⟨Z2645,(R Z6200 u82 82),Z2645,Z2645⟩⟩,⟨⟨Z374,Z3832,(R Z7091 u88 88),Z374⟩,⟨Z1168,(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z7752 u118 118),Z1168⟩,⟨(R (R Z2078 u100 100) u102 102),Z5733,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u49 Z2929 49),(R Z6378 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z567,(R (R Z4214 u36 36) u100 100),(R Z7227 u82 82),Z567⟩,⟨Z1387,(R (R Z5149 u36 36) u100 100),Z1387,Z1387⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),(R Z5962 u82 82),(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R u122 Z3216 122),Z6555,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4738 u76 76),(R Z7404 u88 88),(R u15 Z734 15)⟩,⟨(R u86 Z1540 86),(R (R Z5273 u36 36) u100 100),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6086,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,Z6741,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R (R Z6750 u82 82) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R Z4748 u76 76),Z7424,(R u79 Z743 79)⟩,⟨Z1553,Z5294,Z1553,Z1553⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6092,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R Z166 u36 36),Z3641,(R Z6910 u82 82),(R Z166 u36 36)⟩,⟨Z970,Z4900,Z7601,Z970⟩,⟨(R Z1920 u102 102),(R (R (R Z5546 u36 36) u90 90) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z6207 u82 82),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩⟩,⟨⟨Z379,Z3873,Z7100,Z379⟩,⟨(R Z1180 u88 88),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z7766 u118 118),(R Z1180 u88 88)⟩,⟨Z2083,Z5739,Z2083,Z2083⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6391 u88 88),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z579,(R (R Z4330 u36 36) u100 100),(R Z7235 u82 82),Z579⟩,⟨Z1393,(R (R Z5154 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2304,(R Z5974 u88 88),Z2304,Z2304⟩,⟨(R u63 Z3234 63),(R Z6562 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,Z6776,(R u65 Z29 65)⟩,⟨(R u15 Z760 15),Z4777,(R Z7502 u88 88),(R u15 Z760 15)⟩,⟨Z1644,(R Z5430 u90 90),Z1644,Z1644⟩,⟨(R u49 Z2516 49),Z6124,(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3688,Z6962,(R u65 Z221 65)⟩,⟨Z986,(R (R Z4923 u76 76) u90 90),Z7644,Z986⟩,⟨(R u38 Z1938 38),(R Z5577 u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2739 113),Z6248,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3998,(R Z7126 u118 118),(R u1 Z415 1)⟩,⟨Z1235,Z5058,Z1235,Z1235⟩,⟨Z2131,(R (R Z5775 u36 36) u100 100),Z2131,Z2131⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6436,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4498,(R (R Z7270 u82 82) u118 118),(R u79 Z656 79)⟩,⟨(R u124 Z1427 124),Z5187,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2345,Z5999,Z2345,Z2345⟩,⟨(R u127 Z3256 127),Z6604,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,Z6818,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4820 u90 90),(R Z7527 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1736 u36 36),(R (R Z5470 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2537 113),Z6148,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3746,Z7010,(R u86 Z281 86)⟩,⟨Z1037,(R Z4963 u76 76),Z7689,Z1037⟩,⟨Z2009,(R (R Z5653 u36 36) u100 100),Z2009,Z2009⟩,⟨(R u127 Z2847 127),Z6283,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z475,(R (R Z4066 u76 76) u90 90),(R Z7170 u118 118),Z475⟩,⟨Z1289,Z5099,Z1289,Z1289⟩,⟨Z2169,Z5827,Z2169,Z2169⟩,⟨Z3124,Z6478,Z3124,Z3124⟩⟩,⟨⟨Z702,(R (R Z4568 u36 36) u100 100),(R Z7314 u88 88),Z702⟩,⟨Z1483,(R Z5231 u90 90),Z1483,Z1483⟩,⟨(R u38 Z2362 38),Z6031,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3293 127),(R Z6646 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3593,Z6866,(R u65 Z117 65)⟩,⟨Z939,Z4854,(R Z7561 u88 88),Z939⟩,⟨(R Z1813 u100 100),(R Z5525 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2609 49),(R Z6182 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3799,(R Z7054 u88 88),(R u79 Z340 79)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4991 u76 76),Z7733,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2039,(R (R Z5709 u36 36) u100 100),Z2039,Z2039⟩,⟨Z2885,(R Z6362 u88 88),Z2885,Z2885⟩⟩,⟨⟨Z512,(R (R Z4152 u36 36) u100 100),(R (R Z7205 u82 82) u88 88),Z512⟩,⟨Z1356,Z5131,Z1356,Z1356⟩,⟨(R Z2237 u108 108),Z5883,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3185,Z6535,Z3185,Z3185⟩⟩,⟨⟨Z718,Z4678,Z7355,Z718⟩,⟨Z1510,(R (R Z5258 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2390,Z6064,Z2390,Z2390⟩,⟨Z3355,(R Z6704 u118 118),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3456,(R Z6755 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),Z4757,Z7446,(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5302,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2494,(R Z6102 u82 82),Z2494,Z2494⟩⟩,⟨⟨(R Z188 u76 76),Z3647,Z6919,(R Z188 u76 76)⟩,⟨Z974,(R (R Z4907 u76 76) u90 90),Z7614,Z974⟩,⟨(R u38 Z1926 38),(R Z5559 u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2680,(R Z6218 u82 82),Z2680,Z2680⟩⟩,⟨⟨Z390,Z3877,Z7110,Z390⟩,⟨Z1189,(R Z5032 u76 76),Z7778,Z1189⟩,⟨Z2104,(R (R Z5761 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u113 Z2956 113),Z6406,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z586,(R Z4378 u90 90),(R Z7244 u82 82),Z586⟩,⟨Z1397,Z5169,Z1397,Z1397⟩,⟨Z2319,Z5980,Z2319,Z2319⟩,⟨(R u63 Z3239 63),Z6571,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R Z6796 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z764 15),(R Z4799 u90 90),(R Z7506 u88 88),(R u15 Z764 15)⟩,⟨Z1655,(R (R Z5444 u36 36) u100 100),Z1655,Z1655⟩,⟨(R u113 Z2525 113),Z6131,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3704,Z6975,(R u65 Z232 65)⟩,⟨Z990,(R (R (R Z4927 u36 36) u76 76) u100 100),Z7649,Z990⟩,⟨(R u38 Z1942 38),(R (R Z5588 u36 36) u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2750 u118 118),Z6255,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4012 u36 36) u100 100),Z7133,(R u65 Z440 65)⟩,⟨Z1248,(R (R Z5063 u36 36) u100 100),Z1248,Z1248⟩,⟨Z2136,(R (R Z5780 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u127 Z3057 127),(R Z6444 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4522,(R Z7280 u82 82),(R u79 Z660 79)⟩,⟨Z1447,Z5210,Z1447,Z1447⟩,⟨(R u38 Z2350 38),Z6007,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3260 127),Z6618,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3555,Z6826,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4827,(R Z7536 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1762 u100 100),Z5493,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2544 49),Z6158,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3760,Z7018,(R u86 Z290 86)⟩,⟨(R Z1048 u22 22),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R Z7695 u118 118),(R Z1048 u22 22)⟩,⟨Z2019,Z5658,Z2019,Z2019⟩,⟨Z2855,Z6302,Z2855,Z2855⟩⟩,⟨⟨Z482,(R Z4078 u76 76),(R Z7177 u82 82),Z482⟩,⟨Z1294,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1294,Z1294⟩,⟨(R u122 Z2179 122),Z5843,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u63 Z3140 63),(R Z6487 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z706,(R (R Z4578 u36 36) u100 100),Z7320,Z706⟩,⟨Z1493,(R (R Z5237 u36 36) u100 100),Z1493,Z1493⟩,⟨(R u38 Z2366 38),(R Z6036 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6660,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R Z6881 u118 118),(R u65 Z128 65)⟩,⟨Z949,(R (R Z4861 u36 36) u100 100),Z7568,Z949⟩,⟨Z1871,(R Z5531 u90 90),Z1871,Z1871⟩,⟨(R u113 Z2623 113),(R Z6190 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3817,(R Z7083 u88 88),(R u79 Z346 79)⟩,⟨Z1129,(R Z5004 u76 76),Z7742,Z1129⟩,⟨(R u38 Z2046 38),(R (R Z5713 u36 36) u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6367 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z531 15),Z4178,(R (R Z7209 u82 82) u88 88),(R u15 Z531 15)⟩,⟨Z1364,Z5137,Z1364,Z1364⟩,⟨(R u44 Z2243 44),(R Z5947 u118 118),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3200 u58 58),Z6540,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z722,Z4710,(R Z7375 u118 118),Z722⟩,⟨Z1519,Z5264,Z1519,Z1519⟩,⟨Z2397,Z6070,Z2397,Z2397⟩,⟨Z3393,Z6719,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R Z6761 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),Z4764,(R Z7491 u88 88),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5311,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2503 u108 108),Z6108,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3665,(R Z6948 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z978,(R (R (R Z4911 u36 36) u76 76) u100 100),Z7633,Z978⟩,⟨(R u38 Z1930 38),(R Z5566 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u124 Z2688 124),(R (R Z6226 u82 82) u118 118),(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R Z400 u88 88),Z3881,(R Z7116 u118 118),(R Z400 u88 88)⟩,⟨Z1199,(R Z5038 u76 76),(R Z7801 u118 118),Z1199⟩,⟨Z2109,(R (R Z5765 u36 36) u100 100),Z2109,Z2109⟩,⟨(R u122 Z2997 122),Z6414,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4410 u90 90),(R Z7250 u82 82),(R u15 Z621 15)⟩,⟨Z1405,Z5175,Z1405,Z1405⟩,⟨Z2329,Z5988,Z2329,Z2329⟩,⟨(R u127 Z3248 127),Z6587,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R Z6802 u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z768 15),Z4806,(R Z7512 u88 88),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5456,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),Z6136,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3726,(R Z6980 u118 118),(R u65 Z239 65)⟩,⟨Z1006,(R Z4932 u76 76),Z7663,Z1006⟩,⟨(R u38 Z1950 38),Z5604,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u63 Z2814 63),Z6264,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4030,Z7148,(R u65 Z449 65)⟩,⟨Z1273,Z5069,Z1273,Z1273⟩,⟨Z2141,(R (R Z5787 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u124 (R u122 Z3099 122) 124),Z6455,(R u124 (R u122 Z3099 122) 124),(R u124 (R u122 Z3099 122) 124)⟩⟩,⟨⟨Z689,Z4534,(R (R Z7290 u82 82) u118 118),Z689⟩,⟨Z1468,Z5218,Z1468,Z1468⟩,⟨Z2354,Z6016,Z2354,Z2354⟩,⟨(R u63 Z3266 63),(R Z6624 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,Z6836,(R u1 Z89 1)⟩,⟨(R Z887 u22 22),Z4838,(R Z7543 u88 88),(R Z887 u22 22)⟩,⟨(R Z1786 u36 36),(R Z5510 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2551 49),(R Z6163 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3764,(R Z7032 u118 118),(R u15 Z309 15)⟩,⟨(R u86 Z1053 86),(R (R Z4975 u76 76) u90 90),Z7709,(R u86 Z1053 86)⟩,⟨Z2027,(R (R Z5665 u36 36) u100 100),Z2027,Z2027⟩,⟨Z2872,Z6316,Z2872,Z2872⟩⟩,⟨⟨Z492,(R Z4090 u76 76),(R Z7184 u82 82),Z492⟩,⟨Z1302,(R Z5111 u90 90),Z1302,Z1302⟩,⟨(R Z2184 u108 108),Z5851,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3154 127),Z6500,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z710,(R (R Z4587 u36 36) u100 100),Z7333,Z710⟩,⟨Z1497,Z5244,Z1497,Z1497⟩,⟨Z2375,(R Z6046 u88 88),Z2375,Z2375⟩,⟨Z3317,(R Z6668 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3617,Z6891,Z141⟩,⟨Z960,(R (R Z4865 u36 36) u100 100),Z7584,Z960⟩,⟨Z1885,(R Z5536 u90 90),Z1885,Z1885⟩,⟨(R u113 Z2634 113),(R Z6196 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z356,Z3829,(R Z7087 u88 88),Z356⟩,⟨Z1154,(R Z5008 u76 76),Z7748,Z1154⟩,⟨Z2066,Z5726,Z2066,Z2066⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6373 u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z556 79),Z4202,(R Z7217 u82 82),(R u79 Z556 79)⟩,⟨Z1375,Z5144,Z1375,Z1375⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),Z5958,(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R u122 Z3209 122),Z6547,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4734 u76 76),(R Z7395 u118 118),(R u15 Z730 15)⟩,⟨(R u86 Z1534 86),(R (R Z5270 u36 36) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2401,Z6078,Z2401,Z2401⟩,⟨Z3399,Z6736,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z6767,(R u65 Z25 65)⟩,⟨(R u79 Z755 79),(R Z4770 u90 90),(R Z7497 u88 88),(R u79 Z755 79)⟩,⟨Z1628,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1628,Z1628⟩,⟨(R u49 Z2510 49),Z6119,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3682,(R Z6955 u88 88),(R u1 Z201 1)⟩,⟨Z982,(R Z4917 u76 76),Z7637,Z982⟩,⟨(R u38 Z1934 38),(R Z5571 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2706 49),(R Z6240 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z404 u88 88),(R Z3974 u76 76),Z7121,(R Z404 u88 88)⟩,⟨(R Z1203 u22 22),(R Z5043 u76 76),(R Z7815 u118 118),(R Z1203 u22 22)⟩,⟨Z2116,(R (R Z5770 u36 36) u100 100),Z2116,Z2116⟩,⟨(R u122 (R Z3016 u90 90) 122),Z6426,(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4458,(R Z7259 u82 82),(R u79 Z645 79)⟩,⟨Z1415,Z5180,Z1415,Z1415⟩,⟨Z2341,Z5994,Z2341,Z2341⟩,⟨(R u127 Z3252 127),(R Z6594 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,Z6808,(R u1 Z42 1)⟩,⟨(R u79 Z792 79),(R Z4815 u90 90),(R Z7519 u88 88),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5465 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),Z6142,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3735,Z6998,(R u38 Z262 38)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4952 u76 76) u90 90),Z7670,(R (R Z1019 u82 82) u88 88)⟩,⟨Z2002,(R (R Z5613 u36 36) u100 100),Z2002,Z2002⟩,⟨(R u127 Z2837 127),Z6278,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z459,(R Z4049 u76 76),(R Z7156 u118 118),Z459⟩,⟨(R Z1283 u90 90),Z5091,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2151 44),Z5822,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 (R u122 Z3110 122) 124),Z6460,(R u124 (R u122 Z3110 122) 124),(R u124 (R u122 Z3110 122) 124)⟩⟩,⟨⟨Z694,(R (R Z4558 u36 36) u100 100),(R Z7309 u88 88),Z694⟩,⟨Z1478,(R Z5224 u90 90),Z1478,Z1478⟩,⟨Z2358,(R Z6022 u118 118),Z2358,Z2358⟩,⟨(R u63 Z3273 63),Z6640,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,Z6856,(R u1 Z101 1)⟩,⟨Z922,(R (R Z4849 u36 36) u100 100),(R Z7549 u88 88),Z922⟩,⟨Z1791,(R Z5518 u90 90),Z1791,Z1791⟩,⟨Z2594,(R Z6174 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R u79 Z328 79),Z3774,(R Z7042 u82 82),(R u79 Z328 79)⟩,⟨Z1063,(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z7716 u118 118),Z1063⟩,⟨(R u38 Z2032 38),Z5692,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2880,(R Z6350 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4122,(R Z7195 u82 82),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1314 u58 58),(R (R Z5117 u36 36) u100 100),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u44 Z2198 44),Z5857,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3165 127),Z6519,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z714,Z4638,(R Z7341 u118 118),Z714⟩,⟨Z1503,Z5250,Z1503,Z1503⟩,⟨Z2381,Z6058,Z2381,Z2381⟩,⟨Z3324,(R Z6695 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z162,Z3632,(R Z6901 u82 82),Z162⟩,⟨Z965,Z4885,Z7591,Z965⟩,⟨Z1913,(R Z5541 u90 90),Z1913,Z1913⟩,⟨Z2647,(R Z6202 u82 82),Z2647,Z2647⟩⟩,⟨⟨Z375,Z3854,(R Z7092 u88 88),Z375⟩,⟨Z1174,(R (R (R Z5014 u36 36) u76 76) u100 100),Z7756,Z1174⟩,⟨(R (R Z2079 u100 100) u102 102),Z5734,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u49 Z2932 49),(R Z6380 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z568,Z4226,(R Z7228 u82 82),Z568⟩,⟨Z1388,(R (R Z5150 u36 36) u100 100),Z1388,Z1388⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u60 60),(R Z5963 u82 82),(R (R u44 (R Z2267 u36 36) 44) u60 60),(R (R u44 (R Z2267 u36 36) 44) u60 60)⟩,⟨(R u122 Z3222 122),Z6556,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4740 u76 76),(R Z7407 u88 88),(R u15 Z735 15)⟩,⟨(R u86 Z1541 86),(R (R Z5274 u36 36) u100 100),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6087,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,Z6742,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R Z6752 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R Z4750 u76 76),Z7426,(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5295,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2454,(R Z6094 u118 118),Z2454,Z2454⟩⟩,⟨⟨(R Z167 u36 36),Z3642,(R Z6911 u82 82),(R Z167 u36 36)⟩,⟨Z971,Z4902,(R Z7603 u118 118),Z971⟩,⟨(R Z1922 u102 102),(R (R (R Z5547 u36 36) u90 90) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z6210 u82 82),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩⟩,⟨⟨Z380,Z3874,Z7103,Z380⟩,⟨Z1181,(R (R (R Z5020 u36 36) u76 76) u100 100),Z7769,Z1181⟩,⟨Z2084,Z5746,Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R (R Z6396 u88 88) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4332 u36 36) u100 100),(R (R Z7236 u82 82) u118 118),(R u44 Z580 44)⟩,⟨Z1394,(R (R Z5156 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2316,(R Z5975 u88 88),Z2316,Z2316⟩,⟨(R u63 Z3235 63),(R Z6563 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R Z6793 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z761 15),Z4780,(R Z7503 u88 88),(R u15 Z761 15)⟩,⟨Z1645,Z5432,Z1645,Z1645⟩,⟨(R u49 Z2518 49),Z6126,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3697,Z6971,(R u65 Z225 65)⟩,⟨Z987,(R Z4924 u76 76),Z7645,Z987⟩,⟨(R u38 Z1939 38),(R Z5578 u90 90),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2743 113),Z6250,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4002,Z7129,(R u1 Z426 1)⟩,⟨Z1236,(R Z5059 u90 90),Z1236,Z1236⟩,⟨Z2133,(R (R Z5776 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6438,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4502,(R Z7274 u82 82),(R u79 Z657 79)⟩,⟨(R u124 Z1429 124),Z5189,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2347,Z6000,Z2347,Z2347⟩,⟨(R u127 Z3257 127),Z6607,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,Z6819,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4822 u90 90),(R Z7528 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5472 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2538 113),Z6154,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z284,Z3756,Z7012,Z284⟩,⟨Z1038,(R (R Z4966 u76 76) u90 90),Z7690,Z1038⟩,⟨Z2010,Z5655,Z2010,Z2010⟩,⟨(R u127 Z2849 127),(R Z6287 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z478,(R (R Z4067 u76 76) u90 90),(R (R Z7174 u82 82) u88 88),Z478⟩,⟨Z1290,(R Z5102 u90 90),Z1290,Z1290⟩,⟨(R u122 Z2170 122),Z5838,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u63 Z3127 63),Z6479,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z703,(R (R Z4572 u36 36) u100 100),(R Z7316 u88 88),Z703⟩,⟨Z1490,(R Z5232 u90 90),Z1490,Z1490⟩,⟨(R u38 Z2363 38),Z6032,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3294 127),(R Z6647 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,(R Z6867 u118 118),(R u65 Z118 65)⟩,⟨Z940,Z4856,(R (R Z7562 u88 88) u118 118),Z940⟩,⟨(R Z1814 u100 100),(R Z5526 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2610 49),(R Z6184 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3800,Z7057,(R u79 Z341 79)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R Z4992 u36 36) u76 76) u100 100),Z7734,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2040,(R (R Z5710 u36 36) u100 100),Z2040,Z2040⟩,⟨Z2891,(R Z6363 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z518 15),Z4158,(R (R Z7206 u82 82) u88 88),(R u15 Z518 15)⟩,⟨Z1357,Z5132,Z1357,Z1357⟩,⟨(R Z2238 u108 108),Z5911,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3186,Z6536,Z3186,Z3186⟩⟩,⟨⟨Z719,Z4680,Z7359,Z719⟩,⟨Z1512,Z5260,Z1512,Z1512⟩,⟨Z2393,Z6066,Z2393,Z2393⟩,⟨Z3357,(R Z6714 u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R Z6757 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),(R (R Z4758 u36 36) u100 100),Z7450,(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5304,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2495,(R Z6103 u82 82),Z2495,Z2495⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3649,Z6922,(R (R Z189 u76 76) u100 100)⟩,⟨Z975,(R Z4908 u76 76),Z7615,Z975⟩,⟨(R u38 Z1927 38),(R Z5560 u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u124 Z2682 124),(R Z6220 u82 82),(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨Z392,Z3878,Z7111,Z392⟩,⟨Z1190,(R Z5033 u76 76),(R Z7780 u118 118),Z1190⟩,⟨Z2105,(R (R Z5762 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u113 Z2958 113),Z6408,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z618,(R (R (R Z4382 u36 36) u90 90) u100 100),(R Z7245 u82 82),Z618⟩,⟨Z1399,Z5172,Z1399,Z1399⟩,⟨Z2326,Z5982,Z2326,Z2326⟩,⟨(R u63 Z3241 63),Z6572,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z35,Z3505,(R Z6798 u88 88),Z35⟩,⟨(R u15 Z765 15),Z4800,(R Z7508 u88 88),(R u15 Z765 15)⟩,⟨(R Z1656 u88 88),Z5447,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2526 113),Z6132,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3706,Z6976,(R u65 Z233 65)⟩,⟨Z995,(R Z4929 u76 76),(R Z7650 u118 118),Z995⟩,⟨(R u38 Z1943 38),Z5591,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2767 38),Z6256,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z441 65),Z4018,Z7134,(R u65 Z441 65)⟩,⟨Z1256,Z5065,Z1256,Z1256⟩,⟨(R u44 Z2137 44),(R (R Z5782 u36 36) u100 100),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3061 127),Z6450,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z669,Z4525,(R (R Z7281 u82 82) u118 118),Z669⟩,⟨Z1452,Z5211,Z1452,Z1452⟩,⟨Z2351,Z6008,Z2351,Z2351⟩,⟨(R u127 Z3261 127),Z6620,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,(R Z6827 u118 118),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4828 u36 36) u100 100),(R (R Z7537 u88 88) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1763 u102 102),Z5503,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2545 49),Z6159,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3761,Z7019,(R Z295 u102 102)⟩,⟨Z1049,(R (R Z4971 u76 76) u90 90),Z7698,Z1049⟩,⟨Z2022,Z5659,Z2022,Z2022⟩,⟨Z2859,Z6304,Z2859,Z2859⟩⟩,⟨⟨Z483,(R Z4079 u76 76),(R Z7178 u82 82),Z483⟩,⟨Z1296,(R Z5107 u90 90),Z1296,Z1296⟩,⟨Z2180,Z5846,Z2180,Z2180⟩,⟨(R u127 Z3151 127),Z6494,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z707,(R (R Z4580 u36 36) u100 100),Z7322,Z707⟩,⟨Z1494,Z5239,Z1494,Z1494⟩,⟨Z2367,Z6038,Z2367,Z2367⟩,⟨(R u127 Z3298 127),Z6663,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R Z6887 u88 88),(R u65 Z129 65)⟩,⟨Z950,(R (R Z4862 u36 36) u100 100),Z7571,Z950⟩,⟨(R u38 Z1873 38),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2624 113),(R Z6192 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z349,Z3823,(R Z7084 u88 88),Z349⟩,⟨Z1130,(R Z5005 u76 76),Z7744,Z1130⟩,⟨Z2050,(R (R Z5714 u36 36) u100 100),Z2050,Z2050⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6368 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z550 79),Z4179,(R (R Z7211 u82 82) u88 88),(R u79 Z550 79)⟩,⟨Z1366,(R (R Z5138 u36 36) u100 100),Z1366,Z1366⟩,⟨(R u44 Z2246 44),Z5954,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3201,Z6542,Z3201,Z3201⟩⟩,⟨⟨Z723,Z4718,Z7379,Z723⟩,⟨(R Z1522 u22 22),Z5265,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2398 u102 102),Z6071,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3394,(R Z6731 u82 82),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,(R (R Z6762 u82 82) u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z752 79),Z4765,(R Z7492 u88 88),(R u79 Z752 79)⟩,⟨Z1606,(R Z5418 u90 90),Z1606,Z1606⟩,⟨Z2504,Z6110,Z2504,Z2504⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3672,(R Z6949 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z979,(R Z4914 u76 76),Z7634,Z979⟩,⟨(R u38 Z1931 38),(R Z5567 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u124 Z2691 124),(R (R Z6227 u82 82) u118 118),(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨Z401,Z3884,Z7118,Z401⟩,⟨Z1200,(R Z5039 u76 76),(R Z7806 u118 118),Z1200⟩,⟨Z2110,(R (R Z5767 u36 36) u100 100),Z2110,Z2110⟩,⟨(R u124 (R u122 Z3002 122) 124),Z6416,(R u124 (R u122 Z3002 122) 124),(R u124 (R u122 Z3002 122) 124)⟩⟩,⟨⟨(R u15 Z622 15),Z4426,(R Z7253 u82 82),(R u15 Z622 15)⟩,⟨Z1406,Z5177,Z1406,Z1406⟩,⟨Z2330,Z5990,Z2330,Z2330⟩,⟨(R u127 Z3249 127),Z6588,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R Z6803 u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z786 79),Z4810,(R Z7514 u88 88),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5457,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),Z6138,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z247,Z3729,Z6993,Z247⟩,⟨Z1016,(R Z4933 u76 76),Z7664,Z1016⟩,⟨Z1977,Z5605,Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z6268,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4034,Z7149,(R u65 Z450 65)⟩,⟨Z1274,Z5070,Z1274,Z1274⟩,⟨Z2145,Z5817,Z2145,Z2145⟩,⟨(R u124 (R u122 Z3101 122) 124),Z6456,(R u124 (R u122 Z3101 122) 124),(R u124 (R u122 Z3101 122) 124)⟩⟩,⟨⟨Z690,Z4538,(R Z7293 u88 88),Z690⟩,⟨Z1469,Z5219,Z1469,Z1469⟩,⟨Z2355,Z6018,Z2355,Z2355⟩,⟨(R u63 Z3267 63),Z6631,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,Z6841,(R u1 Z90 1)⟩,⟨Z888,(R (R Z4839 u36 36) u100 100),(R (R Z7544 u88 88) u118 118),Z888⟩,⟨(R Z1787 u36 36),(R (R (R Z5511 u36 36) u90 90) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z6164 u118 118),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩⟩,⟨⟨(R u15 Z315 15),Z3765,(R Z7037 u82 82),(R u15 Z315 15)⟩,⟨(R u86 Z1057 86),(R (R Z4976 u76 76) u90 90),(R Z7710 u118 118),(R u86 Z1057 86)⟩,⟨Z2028,(R (R Z5668 u36 36) u100 100),Z2028,Z2028⟩,⟨Z2874,Z6318,Z2874,Z2874⟩⟩,⟨⟨Z503,(R Z4098 u76 76),(R Z7185 u82 82),Z503⟩,⟨Z1305,(R Z5112 u90 90),Z1305,Z1305⟩,⟨Z2189,Z5853,Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z6502,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z711,(R (R Z4588 u36 36) u100 100),Z7336,Z711⟩,⟨Z1499,Z5246,Z1499,Z1499⟩,⟨Z2377,Z6050,Z2377,Z2377⟩,⟨Z3318,Z6690,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z146,Z3618,Z6893,Z146⟩,⟨Z961,(R (R Z4867 u36 36) u100 100),Z7588,Z961⟩,⟨Z1886,(R Z5537 u90 90),Z1886,Z1886⟩,⟨(R u113 Z2635 113),(R Z6198 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z359,Z3830,(R Z7088 u88 88),Z359⟩,⟨Z1155,(R Z5009 u76 76),Z7750,Z1155⟩,⟨Z2076,Z5731,Z2076,Z2076⟩,⟨Z2912,(R Z6374 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z557 79),Z4206,(R Z7220 u82 82),(R u79 Z557 79)⟩,⟨Z1376,Z5145,Z1376,Z1376⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5959,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u122 Z3210 122),Z6548,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4736 u76 76),(R Z7401 u88 88),(R u15 Z731 15)⟩,⟨(R u86 Z1535 86),(R (R Z5271 u36 36) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6079,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3413,Z6737,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z6768,(R u65 Z26 65)⟩,⟨(R u79 Z757 79),Z4771,(R Z7498 u88 88),(R u79 Z757 79)⟩,⟨Z1629,(R Z5424 u90 90),Z1629,Z1629⟩,⟨(R u49 Z2511 49),Z6120,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3683,(R (R Z6957 u88 88) u118 118),(R u1 Z206 1)⟩,⟨Z983,(R Z4918 u76 76),Z7639,Z983⟩,⟨(R u38 Z1935 38),(R Z5572 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u49 Z2707 49),Z6242,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3978,Z7122,(R Z405 u88 88)⟩,⟨(R Z1204 u22 22),(R Z5044 u76 76),Z7827,(R Z1204 u22 22)⟩,⟨Z2122,(R (R Z5771 u36 36) u100 100),Z2122,Z2122⟩,⟨Z3018,Z6428,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z646 79),Z4466,(R Z7265 u82 82),(R u79 Z646 79)⟩,⟨(R Z1418 u60 60),Z5183,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2342,Z5995,Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R Z6595 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,Z6811,(R u1 Z43 1)⟩,⟨(R u79 Z793 79),(R (R (R Z4816 u36 36) u90 90) u100 100),(R (R Z7520 u88 88) u118 118),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5466 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),Z6143,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u38 Z265 38),Z3738,(R Z6999 u118 118),(R u38 Z265 38)⟩,⟨(R Z1021 u88 88),(R Z4953 u76 76),(R Z7671 u118 118),(R Z1021 u88 88)⟩,⟨Z2004,(R (R Z5614 u36 36) u100 100),Z2004,Z2004⟩,⟨(R u127 Z2840 127),Z6279,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z465,(R Z4051 u76 76),Z7159,Z465⟩,⟨(R Z1285 u90 90),(R (R Z5092 u36 36) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2161 u58 58),Z5823,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u124 (R u122 Z3112 122) 124),Z6462,(R u124 (R u122 Z3112 122) 124),(R u124 (R u122 Z3112 122) 124)⟩⟩,⟨⟨Z695,(R (R Z4560 u36 36) u100 100),(R Z7310 u88 88),Z695⟩,⟨Z1479,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1479,Z1479⟩,⟨(R u38 Z2359 38),(R Z6023 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3274 63),Z6642,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3585,Z6860,(R u1 Z104 1)⟩,⟨Z934,Z4851,(R (R Z7550 u88 88) u118 118),Z934⟩,⟨Z1808,(R Z5521 u90 90),Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R (R Z6177 u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,(R Z7046 u82 82),(R u79 Z331 79)⟩,⟨Z1075,(R Z4984 u76 76),Z7727,Z1075⟩,⟨(R u38 Z2033 38),Z5694,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2882,(R Z6352 u88 88),Z2882,Z2882⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4134 u90 90),(R (R Z7202 u82 82) u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1341,Z5120,Z1341,Z1341⟩,⟨Z2229,Z5859,Z2229,Z2229⟩,⟨(R u127 Z3166 127),(R Z6526 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z715,Z4646,Z7346,Z715⟩,⟨Z1504,Z5251,Z1504,Z1504⟩,⟨Z2384,Z6060,Z2384,Z2384⟩,⟨Z3325,(R Z6696 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3633,(R Z6905 u82 82),(R Z163 u36 36)⟩,⟨Z966,Z4886,Z7593,Z966⟩,⟨Z1917,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1917,Z1917⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z6203 u82 82),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩⟩,⟨⟨Z376,Z3861,(R (R Z7093 u88 88) u118 118),Z376⟩,⟨(R Z1176 u88 88),(R (R (R Z5015 u36 36) u76 76) u100 100),(R Z7757 u118 118),(R Z1176 u88 88)⟩,⟨(R Z2080 u102 102),Z5735,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6386 u88 88),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u44 Z574 44),Z4238,(R Z7231 u82 82),(R u44 Z574 44)⟩,⟨Z1389,(R (R Z5151 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2295,(R Z5964 u82 82),Z2295,Z2295⟩,⟨(R Z3227 u118 118),Z6558,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z7408 u88 88),(R u15 Z739 15)⟩,⟨Z1542,(R (R Z5276 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6088,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3433,Z6744,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,(R Z6753 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z745 79),Z4753,Z7427,(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5297,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u44 Z2465 44),(R Z6095 u118 118),(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨Z173,Z3644,(R Z6914 u82 82),Z173⟩,⟨Z972,(R Z4904 u76 76),Z7608,Z972⟩,⟨Z1923,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1923,Z1923⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z6211 u82 82),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩⟩,⟨⟨Z383,Z3875,Z7107,Z383⟩,⟨Z1187,(R Z5029 u76 76),(R Z7774 u118 118),Z1187⟩,⟨Z2089,Z5747,Z2089,Z2089⟩,⟨(R u113 Z2953 113),Z6402,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u44 Z581 44),Z4354,(R Z7240 u82 82),(R u44 Z581 44)⟩,⟨Z1395,Z5165,Z1395,Z1395⟩,⟨Z2317,(R Z5976 u88 88),Z2317,Z2317⟩,⟨(R u63 Z3237 63),(R Z6564 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R Z6794 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z762 15),Z4781,(R Z7504 u88 88),(R u15 Z762 15)⟩,⟨(R Z1653 u88 88),Z5436,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2522 49),Z6128,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3699,Z6972,(R u65 Z226 65)⟩,⟨Z988,(R Z4925 u76 76),Z7646,Z988⟩,⟨(R u38 Z1940 38),(R Z5581 u90 90),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2744 113),Z6252,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4006,Z7130,(R u65 Z434 65)⟩,⟨Z1239,Z5060,Z1239,Z1239⟩,⟨Z2134,(R (R Z5778 u36 36) u100 100),Z2134,Z2134⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6442 u118 118),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4513 u36 36) u100 100),(R Z7275 u82 82),(R u79 Z658 79)⟩,⟨(R u124 Z1438 124),(R Z5208 u90 90),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2348,Z6003,Z2348,Z2348⟩,⟨(R u127 Z3258 127),Z6615,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,Z6822,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4823 u90 90),(R (R Z7529 u88 88) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5485,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2540 113),Z6155,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3758,Z7013,(R u86 Z285 86)⟩,⟨(R Z1045 u22 22),(R (R Z4967 u76 76) u90 90),Z7693,(R Z1045 u22 22)⟩,⟨Z2015,Z5656,Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R Z6288 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z480,(R Z4070 u76 76),(R Z7175 u82 82),Z480⟩,⟨Z1291,(R Z5103 u90 90),Z1291,Z1291⟩,⟨Z2171,Z5839,Z2171,Z2171⟩,⟨(R u63 Z3128 63),Z6483,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z704,(R (R Z4574 u36 36) u100 100),(R Z7317 u88 88),Z704⟩,⟨Z1491,(R Z5234 u90 90),Z1491,Z1491⟩,⟨Z2364,(R Z6034 u82 82),Z2364,Z2364⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6648 u118 118),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,Z6878,(R u65 Z126 65)⟩,⟨Z941,Z4858,(R (R Z7564 u88 88) u118 118),Z941⟩,⟨(R Z1815 u100 100),(R Z5528 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6186 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3810,Z7071,(R u79 Z343 79)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4995 u76 76),Z7738,(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u38 Z2044 38),(R (R Z5711 u36 36) u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2902,(R Z6364 u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u15 Z519 15),Z4168,(R (R Z7207 u82 82) u88 88),(R u15 Z519 15)⟩,⟨Z1362,Z5134,Z1362,Z1362⟩,⟨(R Z2240 u108 108),Z5915,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3197,Z6538,Z3197,Z3197⟩⟩,⟨⟨Z720,Z4682,(R Z7360 u118 118),Z720⟩,⟨Z1513,Z5261,Z1513,Z1513⟩,⟨(R Z2395 u102 102),Z6067,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3359,(R Z6717 u88 88),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R Z6758 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z749 79),Z4760,(R Z7489 u88 88),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5307,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2501 u108 108),(R Z6104 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R Z190 u100 100),Z3651,Z6929,(R Z190 u100 100)⟩,⟨Z976,(R Z4909 u76 76),(R Z7616 u118 118),Z976⟩,⟨(R u38 Z1928 38),(R Z5561 u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u124 Z2684 124),(R Z6222 u82 82),(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨Z394,Z3879,Z7112,Z394⟩,⟨Z1191,(R Z5036 u76 76),Z7799,Z1191⟩,⟨Z2107,(R (R Z5763 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u124 (R u122 Z2992 122) 124),Z6410,(R u124 (R u122 Z2992 122) 124),(R u124 (R u122 Z2992 122) 124)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4390 u90 90),(R (R Z7246 u82 82) u118 118),(R u15 Z619 15)⟩,⟨Z1400,Z5173,Z1400,Z1400⟩,⟨Z2327,Z5983,Z2327,Z2327⟩,⟨(R u63 Z3244 63),Z6576,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3510,(R Z6799 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),Z4802,(R Z7509 u88 88),(R u15 Z766 15)⟩,⟨(R Z1657 u88 88),Z5451,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2527 113),Z6134,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3710,Z6978,(R u65 Z237 65)⟩,⟨Z1004,(R Z4930 u76 76),(R Z7658 u118 118),Z1004⟩,⟨(R u38 Z1944 38),(R (R Z5598 u36 36) u100 100),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2775 u22 22),Z6260,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z446 65),Z4022,(R Z7135 u118 118),(R u65 Z446 65)⟩,⟨Z1259,Z5066,Z1259,Z1259⟩,⟨(R u44 Z2138 44),(R (R Z5783 u36 36) u100 100),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3062 127),Z6452,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z671,Z4527,(R Z7287 u82 82),Z671⟩,⟨Z1464,(R (R Z5212 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2352,Z6014,Z2352,Z2352⟩,⟨(R u127 Z3262 127),(R Z6622 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3560,Z6832,(R Z87 u82 82)⟩,⟨(R Z885 u22 22),Z4831,(R Z7539 u88 88),(R Z885 u22 22)⟩,⟨Z1765,Z5505,Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z6160,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z300,Z3762,(R Z7020 u118 118),Z300⟩,⟨(R u86 Z1051 86),(R (R Z4972 u76 76) u90 90),Z7705,(R u86 Z1051 86)⟩,⟨Z2024,Z5660,Z2024,Z2024⟩,⟨Z2860,Z6310,Z2860,Z2860⟩⟩,⟨⟨Z484,(R (R (R Z4081 u36 36) u76 76) u100 100),(R Z7180 u82 82),Z484⟩,⟨Z1299,(R Z5108 u90 90),Z1299,Z1299⟩,⟨(R u122 Z2181 122),Z5847,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3152 127),Z6495,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z708,(R (R Z4585 u36 36) u100 100),(R Z7330 u118 118),Z708⟩,⟨Z1495,Z5240,Z1495,Z1495⟩,⟨(R u38 Z2368 38),Z6040,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3299 127),Z6664,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,Z6889,(R u65 Z130 65)⟩,⟨Z951,(R (R Z4863 u36 36) u100 100),Z7574,Z951⟩,⟨(R u38 Z1874 38),(R Z5534 u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2632 113),(R Z6194 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z353,Z3826,(R Z7085 u88 88),Z353⟩,⟨Z1151,(R Z5006 u76 76),Z7745,Z1151⟩,⟨Z2064,(R (R Z5716 u36 36) u100 100),Z2064,Z2064⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6370 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z551 79),Z4194,(R (R Z7212 u82 82) u88 88),(R u79 Z551 79)⟩,⟨Z1369,Z5141,Z1369,Z1369⟩,⟨(R u44 Z2249 44),Z5955,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3202 u58 58),Z6543,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u15 Z726 15),Z4726,Z7380,(R u15 Z726 15)⟩,⟨(R u86 Z1528 86),Z5267,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2399 u102 102),Z6072,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3395,Z6732,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R Z6765 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),Z4767,(R Z7494 u88 88),(R u79 Z753 79)⟩,⟨Z1617,(R Z5419 u90 90),Z1617,Z1617⟩,⟨(R Z2505 u108 108),(R Z6114 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z194,Z3677,(R Z6951 u88 88),Z194⟩,⟨Z980,(R Z4915 u76 76),Z7635,Z980⟩,⟨(R u38 Z1932 38),(R Z5568 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2696 u100 100),(R (R Z6228 u82 82) u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z402 u88 88),Z3885,Z7119,(R Z402 u88 88)⟩,⟨Z1201,(R Z5041 u76 76),Z7812,Z1201⟩,⟨Z2112,(R (R Z5768 u36 36) u100 100),Z2112,Z2112⟩,⟨(R u124 (R u122 Z3003 122) 124),Z6418,(R u124 (R u122 Z3003 122) 124),(R u124 (R u122 Z3003 122) 124)⟩⟩,⟨⟨(R u15 Z630 15),Z4438,(R Z7254 u82 82),(R u15 Z630 15)⟩,⟨Z1408,Z5178,Z1408,Z1408⟩,⟨Z2331,Z5991,Z2331,Z2331⟩,⟨(R u127 Z3250 127),Z6590,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R (R Z6804 u88 88) u118 118),(R u1 Z40 1)⟩,⟨(R u79 Z787 79),(R Z4813 u90 90),(R Z7515 u88 88),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5460,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z6139,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z249,Z3730,Z6994,Z249⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4934 u76 76),(R Z7665 u118 118),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1978,Z5607,Z1978,Z1978⟩,⟨(R u63 Z2826 63),Z6270,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4038,(R Z7150 u118 118),(R u65 Z452 65)⟩,⟨Z1280,Z5072,Z1280,Z1280⟩,⟨(R u44 Z2147 44),Z5819,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u124 Z3106 124),Z6458,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z692,Z4542,(R Z7307 u88 88),Z692⟩,⟨Z1470,(R Z5222 u90 90),Z1470,Z1470⟩,⟨(R u38 Z2356 38),Z6019,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3268 63),Z6638,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,Z6842,(R u1 Z91 1)⟩,⟨(R Z889 u22 22),Z4842,(R Z7546 u88 88),(R Z889 u22 22)⟩,⟨(R Z1788 u36 36),(R Z5514 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2570 113),(R Z6170 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3767,(R (R Z7039 u82 82) u88 88),(R u15 Z318 15)⟩,⟨(R u86 Z1058 86),(R (R Z4978 u76 76) u90 90),Z7714,(R u86 Z1058 86)⟩,⟨Z2029,(R (R Z5669 u36 36) u100 100),Z2029,Z2029⟩,⟨Z2875,Z6334,Z2875,Z2875⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4100 u76 76),(R (R Z7186 u82 82) u118 118),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1310 u58 58),(R Z5114 u90 90),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u44 Z2191 44),Z5854,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3163 127),Z6512,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z712,Z4630,Z7339,Z712⟩,⟨Z1500,Z5247,Z1500,Z1500⟩,⟨Z2378,Z6052,Z2378,Z2378⟩,⟨Z3319,Z6691,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z152,Z3619,Z6897,Z152⟩,⟨Z963,Z4876,Z7589,Z963⟩,⟨Z1897,(R Z5538 u90 90),Z1897,Z1897⟩,⟨(R u113 Z2636 113),(R Z6199 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z365,Z3831,(R Z7089 u88 88),Z365⟩,⟨Z1167,(R Z5011 u76 76),Z7751,Z1167⟩,⟨(R (R Z2077 u100 100) u102 102),Z5732,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u49 Z2926 49),(R Z6375 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z562 u76 76),Z4210,(R (R Z7225 u82 82) u118 118),(R Z562 u76 76)⟩,⟨Z1381,Z5147,Z1381,Z1381⟩,⟨(R (R u44 Z2265 44) u60 60),Z5960,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u122 Z3215 122),Z6554,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4737 u76 76) u90 90),(R Z7403 u88 88),(R u15 Z732 15)⟩,⟨Z1536,(R (R Z5272 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6080,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,Z6738,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,Z6772,(R u65 Z27 65)⟩,⟨Z758,Z4773,(R (R Z7499 u88 88) u118 118),Z758⟩,⟨Z1630,(R Z5427 u90 90),Z1630,Z1630⟩,⟨(R u49 Z2514 49),Z6122,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3684,Z6959,(R u1 Z211 1)⟩,⟨Z984,(R Z4920 u76 76),(R Z7641 u118 118),Z984⟩,⟨(R u38 Z1936 38),(R Z5573 u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2719 49),Z6244,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z406,Z3982,Z7124,Z406⟩,⟨(R Z1205 u22 22),(R Z5051 u76 76),(R Z7828 u118 118),(R Z1205 u22 22)⟩,⟨Z2125,(R (R Z5773 u36 36) u100 100),Z2125,Z2125⟩,⟨(R u63 Z3031 63),Z6434,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4470,(R Z7268 u82 82),(R u79 Z647 79)⟩,⟨(R Z1420 u60 60),Z5184,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2343,Z5996,Z2343,Z2343⟩,⟨(R u127 Z3254 127),(R Z6596 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,Z6814,(R u1 Z44 1)⟩,⟨(R u79 Z794 79),(R Z4818 u90 90),(R Z7523 u88 88),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5468 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),Z6146,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z275,Z3739,Z7001,Z275⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4955 u76 76),(R Z7683 u118 118),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2006,(R (R Z5616 u36 36) u100 100),Z2006,Z2006⟩,⟨(R u127 Z2841 127),Z6280,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z471,(R Z4054 u76 76),(R Z7161 u118 118),Z471⟩,⟨(R Z1286 u90 90),Z5095,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2167,Z5824,Z2167,Z2167⟩,⟨(R u124 Z3115 124),Z6466,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z696,(R (R Z4564 u36 36) u100 100),(R Z7311 u88 88),Z696⟩,⟨Z1480,(R Z5228 u90 90),Z1480,Z1480⟩,⟨Z2360,(R Z6024 u118 118),Z2360,Z2360⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6643,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R Z6861 u118 118),(R u65 Z115 65)⟩,⟨Z935,Z4852,(R Z7554 u88 88),Z935⟩,⟨Z1809,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1809,Z1809⟩,⟨(R u49 Z2598 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3794,(R Z7050 u82 82),(R u79 Z334 79)⟩,⟨(R u86 Z1110 86),(R Z4987 u76 76),(R Z7728 u118 118),(R u86 Z1110 86)⟩,⟨(R u38 Z2034 38),Z5704,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2883,(R Z6354 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R Z510 u90 90),Z4146,(R (R Z7203 u82 82) u88 88),(R Z510 u90 90)⟩,⟨Z1343,Z5127,Z1343,Z1343⟩,⟨Z2230,Z5865,Z2230,Z2230⟩,⟨Z3175,(R Z6527 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z716,Z4652,Z7350,Z716⟩,⟨Z1506,Z5253,Z1506,Z1506⟩,⟨Z2386,Z6062,Z2386,Z2386⟩,⟨Z3327,(R Z6702 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3637,(R Z6907 u82 82),(R Z164 u36 36)⟩,⟨Z967,Z4888,Z7594,Z967⟩,⟨(R Z1918 u102 102),(R (R (R Z5544 u36 36) u90 90) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2669 u60 60),(R Z6204 u82 82),(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨Z377,Z3866,Z7096,Z377⟩,⟨(R Z1177 u88 88),(R (R (R Z5016 u36 36) u76 76) u100 100),Z7763,(R Z1177 u88 88)⟩,⟨(R Z2081 u100 100),Z5737,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6388 u88 88),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z576,Z4242,(R Z7232 u82 82),Z576⟩,⟨Z1390,(R (R Z5152 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2300,Z5968,Z2300,Z2300⟩,⟨(R u63 Z3232 63),Z6559,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4744 u76 76),Z7411,(R u15 Z741 15)⟩,⟨(R u86 Z1546 86),Z5288,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6090,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,Z6745,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38175 ok38175)
