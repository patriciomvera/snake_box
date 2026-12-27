import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s31252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 30239724199943) (lf 7526974227183351070744) (lf 30239724199943) (lf 30239724199943)) (node (lf 7315497035) (lf 9298140910026889052236) (lf 7315497035) (lf 7315497035)) (node (lf 16577896691) (lf 1098969576328855590) (lf 16577896691) (lf 16577896691))) (node (node (lf 110511187435657) (lf 107212853018652) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466419) (lf 9298086838244058185752) (lf 1466419) (lf 1466419)) (node (lf 2007251) (lf 122607492366386) (lf 2007251) (lf 2007251)) (node (lf 136905775456441) (lf 8560181064089500958776) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570256915) (lf 1080962877555081268) (lf 5570256915) (lf 5570256915)) (node (lf 12416639129) (lf 963869282075574312) (lf 12416639129) (lf 12416639129)) (node (lf 1827031) (lf 8560036922513145774088) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 1044943972181147718) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361547) (lf 7600743184681767469072) (lf 10537361547) (lf 10537361547)) (node (lf 118211393167559) (lf 9150485879449511854132) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129453998121) (lf 828739301277106188) (lf 62129453998121) (lf 62129453998121)) (lf 3506487))) (node (node (node (lf 1204363) (lf 10939293736) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 1116976278524985368) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 9298276025712291807322) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724936103172250566708) (lf 882798991359115306) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13624270987) (lf 1134996726765027356) (lf 13624270987) (lf 13624270987)) (node (lf 8929061900174174208146) (lf 1116978477548240924) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553951382) (lf 1099000916973879352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 990899676335603772) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147990681) (lf 918836589504331834) (lf 12147990681) (lf 12147990681)) (node (lf 102816283967642) (lf 927851479636181032) (lf 102816283967642) (lf 102816283967642)) (node (lf 1876131) (lf 828737104132898824) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 127550597431384) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 837748699420753936) (lf 121506572230797) (lf 121506572230797)) (node (lf 7047028807) (lf 9150666023434607001652) (lf 7047028807) (lf 7047028807)) (node (lf 1117020816129425608) (lf 7748515293456293724172) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211591))) (node (node (node (lf 1613957) (lf 927848735286345744) (lf 1613957) (lf 1613957)) (node (lf 1053944579064422562) (lf 8043591147639215128600) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998051014) (lf 1004400582834143244) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443547829) (lf 828760195219259442) (lf 16443547829) (lf 16443547829))) (node (node (lf 112710479126669) (lf 119859854393384) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499191) (lf 7600959364060951412764) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 1099000917779185732) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 990907372917112892) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268893319) (lf 1117002671837872200) (lf 10268893319) (lf 10268893319)) (node (lf 516151) (lf 1080981565829988392) (lf 516151) (lf 516151)) (node (lf 860261) (lf 882780301003620360) (lf 860261) (lf 860261)) (lf 3473693)) (node (node (lf 1826977) (lf 7527082309176361648144) (lf 1826977) (lf 1826977)) (node (lf 110514274869385) (lf 9150503897146556252218) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389533805) (lf 1044912086343942156) (lf 8389533805) (lf 8389533805)) (lf 3277149))) (node (node (node (lf 22541666164741) (lf 837759151089598488) (lf 22541666164741) (lf 22541666164741)) (node (lf 11142328850567594852390) (lf 7527172385566955733016) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12396716463577138528272) (lf 1004418176765280294) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2039929) (lf 1098976173398622258) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 1116988376039227438) (lf 13892706443) (lf 13892706443)) (node (lf 1107986675685277846) (lf 9150548916650155622428) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6241755165) (lf 122610311331932) (lf 6241755165) (lf 6241755165)) (node (lf 2105591) (lf 909834882774548548) (lf 2105591) (lf 2105591))) (node (node (lf 84628054252200188107210760) (lf 1117010366271782998) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11953940561512800755778) (lf 7600977388355065577518) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040927463) (lf 1098953083654602760) (lf 16040927463) (lf 16040927463)) (lf 3326247)) (node (node (lf 10805780625) (lf 7600977371862391160848) (lf 10805780625) (lf 10805780625)) (node (lf 113813212455051) (lf 8855401035659521736776) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911055) (lf 828753596807315494) (lf 16040911055) (lf 16040911055)) (lf 3309929)))) (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 9150287705672744402968) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336231399437) (lf 8855401038958056620110) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880243) (lf 801734198066298922) (lf 16577880243) (lf 16577880243))) (node (node (lf 900803497552822404) (lf 819744752848519196) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 32439284424723) (lf 8855419023669752184856) (lf 32439284424723) (lf 32439284424723)) (node (lf 2007237) (lf 1004418177570586674) (lf 2007237) (lf 2007237)) (node (lf 141303956185273) (lf 945857084065988664) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1466515) (lf 1135014320561684532) (lf 1466515) (lf 1466515)) (node (lf 16711622837) (lf 1135006070465789992) (lf 16711622837) (lf 16711622837)) (node (lf 1585337443753328672) (lf 7231889363602151653384) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2105593) (lf 945866979670638666) (lf 2105593) (lf 2105593))) (node (node (lf 14698111123) (lf 9150269686876188377104) (lf 14698111123) (lf 14698111123)) (node (lf 118210990497927) (lf 8855355988668131672116) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751456828358694338600) (lf 8560117989505461846028) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440955))) (node (node (node (lf 1597587) (lf 734172510832263184) (lf 1597587) (lf 1597587)) (node (lf 7046766601) (lf 6862972505321892069400) (lf 7046766601) (lf 7046766601)) (node (lf 121509793849485) (lf 1004393985495842824) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980549875) (lf 909820589123387434) (lf 16980549875) (lf 16980549875))) (node (node (lf 7453250302387237781643) (lf 107214463729704) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 9150368772665060474908) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120901719) (lf 122609640030268) (lf 8120901719) (lf 8120901719)) (node (lf 16846315707) (lf 909835981346619452) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286277) (lf 1080966176089964602) (lf 1286277) (lf 1286277)) (node (lf 1126002723126591642) (lf 1117002666804314152) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892515) (lf 882780298319200264) (lf 1892515) (lf 1892515)) (lf 3457297)) (node (node (lf 14832345229) (lf 963849490866176016) (lf 14832345229) (lf 14832345229)) (node (lf 57729259986953) (lf 7896107283534492270646) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 882782500026875916) (lf 7315742795) (lf 7315742795)) (lf 3162443))) (node (node (node (lf 4765048839) (lf 1116999919636250640) (lf 4765048839) (lf 4765048839)) (node (lf 499755) (lf 6863008534118911098904) (lf 499755) (lf 499755)) (node (lf 8781650092016033906830) (lf 1004413776973873164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 97862440943666) (lf 8121147447) (lf 8121147447))) (node (node (lf 918813498284261508) (lf 138549404860456) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730989123407757334) (lf 9150485866255372320796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 1004423676470984774) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975708) (lf 134148203937852) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642899) (lf 963882483530252364) (lf 14429642899) (lf 14429642899)) (node (lf 2105505) (lf 1117012562409111592) (lf 2105505) (lf 2105505)) (node (lf 7852564549) (lf 909801897425715208) (lf 7852564549) (lf 7852564549)) (lf 3408159)) (node (node (lf 1237135) (lf 8855247882485865283600) (lf 1237135) (lf 1237135)) (node (lf 110514207752328) (lf 9150666026733141884986) (lf 110514207752328) (lf 110514207752328)) (node (lf 110016824881924623630630988) (lf 1044912086612508684) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3440993))) (node (node (node (lf 40134926082057) (lf 918823944382414872) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745452175) (lf 8855337958876459368472) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668770955282) (lf 122606687453222) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528306077785) (lf 101160975827000) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7600842263877932630150) (lf 819754099167117364) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772813353) (lf 9298140883638609985564) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853197) (lf 6124949611188743929864) (lf 14832853197) (lf 14832853197)) (node (lf 2056431) (lf 945863679793578052) (lf 2056431) (lf 2056431))) (node (node (lf 101715094462601) (lf 1135026965952036954) (lf 101715094462601) (lf 101715094462601)) (node (lf 11953940561512599404548) (lf 7379517383576880857140) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 747674507984289804) (lf 16040911047) (lf 16040911047)) (lf 3408175)) (node (node (lf 1400995) (lf 8043708236831480463376) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 9150566955237920948296) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 882796790993616934) (lf 1974385) (lf 1974385)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652258) (lf 819738698689347608) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6241755205) (lf 9150666037728258162766) (lf 6241755205) (lf 6241755205)) (node (lf 9224480056519836713138) (lf 8560118005998136262698) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033271307) (lf 918820090991370268) (lf 5033271307) (lf 5033271307)) (node (lf 102816619602099) (lf 9298239960631389061144) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426915254355) (lf 122607895019576) (lf 65426915254355) (lf 65426915254355)) (node (lf 1121531563521933496) (lf 1098979471933505592) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013756563) (lf 963877534855512118) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1080963973643681832) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 801715504489578504) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 8560280153176907939914) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 6715317483540607893520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486430125394151096454) (lf 8855364995867386429492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 945832893065166860) (lf 136904835915977) (lf 136904835915977)) (lf 3547567))) (node (node (node (lf 106501) (lf 810737552788455440) (lf 106501) (lf 106501)) (node (lf 3154468875) (lf 8855220865286147522584) (lf 3154468875) (lf 3154468875)) (node (lf 112713499443340) (lf 1004410478170505224) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980582645) (lf 1044928579018358826) (lf 16980582645) (lf 16980582645))) (node (node (lf 42333143965709) (lf 109962102112296) (lf 42333143965709) (lf 42333143965709)) (node (lf 7852204085) (lf 8855247889082935050268) (lf 7852204085) (lf 7852204085)) (node (lf 8120901705) (lf 14966161468) (lf 8120901705) (lf 8120901705)) (node (lf 9298289549712696230074) (lf 1044943972181000252) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 1135014320964337722) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 981896874993221672) (lf 4094124061) (lf 4094124061)) (node (lf 1990851) (lf 1044909887320457224) (lf 1990851) (lf 1990851)) (lf 3424537)) (node (node (lf 221207) (lf 1134986279256391696) (lf 221207) (lf 221207)) (node (lf 57730333745221) (lf 9150503894947532996662) (lf 57730333745221) (lf 57730333745221)) (node (lf 7181262891) (lf 7748542315054057996300) (lf 7181262891) (lf 7181262891)) (lf 3162451))) (node (node (node (lf 13355786375) (lf 878287699444989976) (lf 13355786375) (lf 13355786375)) (node (lf 7315365931) (lf 7896026202248525037592) (lf 7315365931) (lf 7315365931)) (node (lf 647185) (lf 1099000914021089292) (lf 647185) (lf 647185)) (node (lf 16712130775) (lf 1098976173398392882) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171471) (lf 837765199141748782) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 8043699236229295472668) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 122609103208522) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105000128732) (lf 127550597431356) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 7896026202252887867526) (lf 1135019269370642508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 581699) (lf 1135043453861691432) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1044909887320686600) (lf 15638241477) (lf 15638241477)) (lf 3178789)) (node (node (lf 2214830105) (lf 9150404794865009737744) (lf 2214830105) (lf 2214830105)) (node (lf 127556839309448) (lf 8855355999663247949896) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449927727) (lf 765703202024013862) (lf 7449927727) (lf 7449927727)) (lf 3539297))) (node (node (node (lf 79791760605869320014209030) (lf 963877532842246168) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 131403384971431) (lf 7896125281440327368728) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309248211) (lf 1004410480452206634) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950943320) (lf 1098979471933276216) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9731956877) (lf 900827139937992756) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136297) (lf 900815587817930792) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733389981) (lf 630578720528236552) (lf 121510733389981) (lf 121510733389981)) (node (lf 1958111) (lf 107759388000324) (lf 1958111) (lf 1958111))) (node (node (lf 101715631349897) (lf 5756068777307456864272) (lf 101715631349897) (lf 101715631349897)) (node (lf 15369609413) (lf 9150404814656219037748) (lf 15369609413) (lf 15369609413)) (node (lf 15503777959) (lf 765688906493804556) (lf 15503777959) (lf 15503777959)) (lf 3162419)) (node (node (lf 827433) (lf 9150548910053085855760) (lf 827433) (lf 827433)) (node (lf 8634058124478226456770) (lf 9298276015816687157320) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194345) (lf 91266713354278) (lf 16175194345) (lf 16175194345)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 927825091356852248) (lf 3825541159) (lf 3825541159)) (node (lf 6241755149) (lf 9150666042126304673878) (lf 6241755149) (lf 6241755149)) (node (lf 68727597867061) (lf 990885382684377130) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10403029131) (lf 981891931620196380) (lf 10403029131) (lf 10403029131)) (node (lf 133603213615283) (lf 900805692213231644) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804116164807) (lf 1004418177973239864) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 891820483057057852) (lf 8389615707) (lf 8389615707))) (node (node (lf 1253523) (lf 1116999922186387510) (lf 1253523) (lf 1253523)) (node (lf 102816351084699) (lf 1080966172666970152) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 801715507710803976) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 115455969394770) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020239958042) (lf 8855139796094808195088) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4899528773) (lf 9150548929844295155764) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803273) (lf 76973062193164) (lf 136905372803273) (lf 136905372803273)) (lf 3260741))) (node (node (node (lf 1122437) (lf 900809545336029200) (lf 1122437) (lf 1122437)) (node (lf 10994736881380318601226) (lf 7379508360984463310872) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1695823) (lf 122604674187272) (lf 1695823) (lf 1695823)) (node (lf 16712114357) (lf 1044928579286925354) (lf 16712114357) (lf 16712114357))) (node (node (lf 112709673787531) (lf 113262784528424) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025331) (lf 7600896313666168111132) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278219) (lf 1004418178778546244) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 111056580591676) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838659591) (lf 963880284506996808) (lf 5838659591) (lf 5838659591)) (node (lf 8389107765) (lf 963883575726948392) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 7748515291257270468616) (lf 1876069) (lf 1876069)) (lf 3326235)) (node (node (lf 10551816850932691550222) (lf 9150368766067990708240) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 5973286921) (lf 9150666024534118629430) (lf 5973286921) (lf 5973286921)) (node (lf 16846250155) (lf 909804097791148044) (lf 16846250155) (lf 16846250155)) (lf 3359063))) (node (node (node (lf 13355901063) (lf 810737553325326360) (lf 13355901063) (lf 13355901063)) (node (lf 892941) (lf 7379535382582227583000) (lf 892941) (lf 892941)) (node (lf 7583932433) (lf 122606687060006) (lf 7583932433) (lf 7583932433)) (node (lf 16577781975) (lf 9002920932959310135346) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956871) (lf 963865988708352046) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 8043708243428550230044) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369947) (lf 122609640243282) (lf 8389369947) (lf 8389369947)) (node (lf 1007727) (lf 891820484265033796) (lf 1007727) (lf 1007727))) (node (node (lf 10330428900450345598984) (lf 1117005970372755534) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1630403) (lf 9150395804158429397038) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 990866692060708872) (lf 7047274567) (lf 7047274567)) (lf 3326245)) (node (node (lf 270361) (lf 8043681215233716191248) (lf 270361) (lf 270361)) (node (lf 99740291179273090748661770) (lf 8043708267617806041160) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 7453286337776762372134) (lf 16175194319) (lf 16175194319)) (lf 3506535))) (node (node (node (lf 110511187370119) (lf 1116999920173121560) (lf 110511187370119) (lf 110511187370119)) (node (lf 1974447) (lf 9298077831044803428376) (lf 1974447) (lf 1974447)) (node (lf 16443482323) (lf 122606955724842) (lf 16443482323) (lf 16443482323)) (node (lf 113643749955258445145505848) (lf 8117450199120411656248) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10805715085) (lf 963869287243235380) (lf 10805715085) (lf 10805715085)) (node (lf 66524279119897) (lf 837768490630152232) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353181) (lf 6789149491433807593480) (lf 16980353181) (lf 16980353181)) (node (lf 1056893) (lf 1044942872938086468) (lf 1056893) (lf 1056893))) (node (node (lf 6107144219) (lf 6715299469142098378768) (lf 6107144219) (lf 6107144219)) (node (lf 47834058006599) (lf 7600959377255090946100) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500754985) (lf 8117333081340843999244) (lf 66527500754985) (lf 66527500754985)) (lf 3424565)) (node (node (lf 1368103) (lf 702645107438092312) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 9298086866831360507980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 945847187119161382) (lf 7852679251) (lf 7852679251)) (lf 3309941))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 7600761203478323494936) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167996941) (lf 9150666036628746534988) (lf 5167996941) (lf 5167996941)) (node (lf 16846332147) (lf 8560280133385698639910) (lf 16846332147) (lf 16846332147))) (node (node (lf 684626317392527492) (lf 783715955829489692) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 32439284441139) (lf 8855401009271242670104) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482309) (lf 1004410480989077554) (lf 16443482309) (lf 16443482309)) (node (lf 141303956283625) (lf 909828285704781880) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570453523) (lf 1116991674574110772) (lf 5570453523) (lf 5570453523)) (node (lf 16711622839) (lf 981883680853491752) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 747672312182259720) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 108858899628102) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 7895891089861657165840) (lf 12550643867) (lf 12550643867)) (node (lf 127007486189767) (lf 9298059832039456702516) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500509225) (lf 7231952416195958210572) (lf 66527500509225) (lf 66527500509225)) (lf 3178809))) (node (node (node (lf 1335435) (lf 95668450910254) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 1134990677302902808) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468941) (lf 9298276037806919712880) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104933028083) (lf 8560172049193664806954) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476885643) (lf 1135014318951071772) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 1134992876326158364) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553853078) (lf 122608700391484) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 1044942872669356092) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286297) (lf 918841538850160698) (lf 1286297) (lf 1286297)) (node (lf 137451504287914) (lf 963880277192015912) (lf 137451504287914) (lf 137451504287914)) (node (lf 1925351) (lf 8117396129536604045320) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 1099005860212703320) (lf 3375377) (lf 3375377))) (node (node (lf 10805813389) (lf 900799095143464976) (lf 10805813389) (lf 10805813389)) (node (lf 4899528713) (lf 9298239976024551850036) (lf 4899528713) (lf 4899528713)) (node (lf 1117024664621465800) (lf 882782498684698636) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260743))) (node (node (node (lf 1105927) (lf 963877532305375248) (lf 1105927) (lf 1105927)) (node (lf 1053937981793255562) (lf 8855247886883911794712) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 999912930287337614) (lf 1004403881369075724) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298276040563618513076) (lf 9002839868166017318962) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 112710479093893) (lf 131952334995496) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772796967) (lf 7896107269240841109532) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 1004413780866187334) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792886373586534460) (lf 120952453791804) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282175639) (lf 1135017068199903304) (lf 12282175639) (lf 12282175639)) (node (lf 516143) (lf 1117010363385823272) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 9002893888271801679880) (lf 7852630117) (lf 7852630117)) (lf 3490077)) (node (node (lf 1269911) (lf 7600869285471334072336) (lf 1269911) (lf 1269911)) (node (lf 128106595147913) (lf 9150512904345811009594) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194637) (lf 76973062422540) (lf 7584194637) (lf 7584194637)) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 878304192119652376) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328850567594852366) (lf 7600959361861928157208) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 122606687289382) (lf 1728595) (lf 1728595)) (node (lf 66528440393833) (lf 9003001997752602951730) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745222791) (lf 1116999921649516590) (lf 11745222791) (lf 11745222791)) (node (lf 1107986675685179542) (lf 9298122869240100470812) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8389369885) (lf 1099000919389798492) (lf 8389369885) (lf 8389369885)) (node (lf 2105583) (lf 8117477227315245695044) (lf 2105583) (lf 2105583))) (node (node (lf 10330573028833030774792) (lf 1117010368419266646) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 11953832472922519257092) (lf 9150503890549486485550) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577798375) (lf 6272640659568023879692) (lf 16577798375) (lf 16577798375)) (lf 3162411)) (node (node (lf 1319065) (lf 7896125277042280857616) (lf 1319065) (lf 1319065)) (node (lf 129207314784459) (lf 9150548940839411433544) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911023) (lf 8117396146029278461990) (lf 16040911023) (lf 16040911023)) (lf 3342697)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 9297861658262689251352) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625469003) (lf 9150548944137946316878) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846315731) (lf 828755793951522858) (lf 16846315731) (lf 16846315731))) (node (node (lf 900803498022609030) (lf 878301993364799516) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 63225878470707) (lf 9150566928849641881624) (lf 63225878470707) (lf 63225878470707)) (node (lf 134155184259268) (lf 122607492595762) (lf 134155184259268) (lf 134155184259268)) (node (lf 1153058410315284712) (lf 990893079266000952) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1728659) (lf 837769597188259894) (lf 1728659) (lf 1728659)) (node (lf 136901614280857) (lf 900819985864507432) (lf 136901614280857) (lf 136901614280857)) (node (lf 843877) (lf 765686709349597192) (lf 843877) (lf 843877)) (node (lf 2105585) (lf 990902974870650954) (lf 2105585) (lf 2105585))) (node (node (lf 12550627467) (lf 9297843639466133225488) (lf 12550627467) (lf 12550627467)) (node (lf 118211393151111) (lf 9150503893848021368884) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205353373736) (lf 828739304498331660) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 89619861667856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 7527055291976643887128) (lf 57728185999369) (lf 57728185999369)) (node (lf 121509793800333) (lf 1004400582565707784) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664576181) (lf 909820590465564714) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1155085) (lf 100066497314856) (lf 1155085) (lf 1155085)) (node (lf 4094074931) (lf 7379508363183486566428) (lf 4094074931) (lf 4094074931)) (node (lf 5973401625) (lf 14965997628) (lf 5973401625) (lf 5973401625)) (node (lf 16846250203) (lf 945864778902454332) (lf 16846250203) (lf 16846250203))) (node (node (lf 1482909) (lf 1116994973108994106) (lf 1482909) (lf 1482909)) (node (lf 4094124085) (lf 1135017065582231592) (lf 4094124085) (lf 4094124085)) (node (lf 1990891) (lf 891787497708158984) (lf 1990891) (lf 1990891)) (lf 3326231)) (node (node (lf 990879889489084556) (lf 981863889644093456) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5973286981) (lf 8855337975369133785142) (lf 5973286981) (lf 5973286981)) (node (lf 7315742763) (lf 9002893890470824935436) (lf 7315742763) (lf 7315742763)) (lf 3195211))) (node (node (node (lf 9597689991) (lf 1134996725959720976) (lf 9597689991) (lf 9597689991)) (node (lf 352269) (lf 7379517368183718068248) (lf 352269) (lf 352269)) (node (lf 647245) (lf 1004418175020449804) (lf 647245) (lf 647245)) (node (lf 7986667575) (lf 990889780730888242) (lf 7986667575) (lf 7986667575))) (node (node (lf 918820095555379338) (lf 138551552344104) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 101717107957927) (lf 9298059818845317169180) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 122608834936902) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140754468946164) (lf 1044956066809086012) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12282159239) (lf 981896882039767116) (lf 12282159239) (lf 12282159239)) (node (lf 17181376672) (lf 1135026961187029032) (lf 17181376672) (lf 17181376672)) (node (lf 958565) (lf 945830695786921992) (lf 958565) (lf 958565)) (lf 3440927)) (node (node (lf 1826967) (lf 9150395787665754980368) (lf 1826967) (lf 1826967)) (node (lf 1044945627757707400) (lf 9298276008120105762874) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 1098955282677858316) (lf 1957999) (lf 1957999)) (lf 3473761))) (node (node (node (lf 79791760533807327459983364) (lf 918841536568459288) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 9150485864056349065240) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 1099000915765919782) (lf 14698602707) (lf 14698602707)) (node (lf 66528306077753) (lf 990893079265771576) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187857) (lf 878301994975412276) (lf 1187857) (lf 1187857)) (node (lf 31339772813337) (lf 9150666010240467468316) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353243) (lf 6272523563778688778248) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 945863681135755332) (lf 2056415) (lf 2056415))) (node (node (lf 10805780617) (lf 1117024662070427760) (lf 10805780617) (lf 10805780617)) (node (lf 13758963909) (lf 7527091336166825705524) (lf 13758963909) (lf 13758963909)) (node (lf 16040911015) (lf 8560036924712169029644) (lf 16040911015) (lf 16040911015)) (lf 3440943)) (node (node (lf 1466531) (lf 8855364976076177129488) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 9298140907827865796680) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211049) (lf 91265371176998) (lf 7584211049) (lf 7584211049)) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 837753097467265048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315497029) (lf 9298239990318203011150) (lf 7315497029) (lf 7315497029)) (node (lf 2007157) (lf 828755797172748330) (lf 2007157) (lf 2007157))) (node (node (lf 5033287691) (lf 918841536836894748) (lf 5033287691) (lf 5033287691)) (node (lf 100617462112403) (lf 9298275989428408090648) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106587159) (lf 1004410481391730744) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315186360) (lf 990893080339775544) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161240211) (lf 981884785264377910) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 1116992771199516712) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 7231925392399170682888) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 990902975944425546) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 7379400270195359711248) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 9150512901047276126260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 76971720015884) (lf 136905372803301) (lf 136905372803301)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 878300893047848976) (lf 4630618117) (lf 4630618117)) (node (lf 7181033515) (lf 9150368770466037219352) (lf 7181033515) (lf 7181033515)) (node (lf 120960038027404) (lf 1004411577682149384) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104933028021) (lf 93465736839210) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5167521805) (lf 109964249595944) (lf 5167521805) (lf 5167521805)) (node (lf 7852236853) (lf 9150395794262824747036) (lf 7852236853) (lf 7852236853)) (node (lf 5973286937) (lf 134155384815676) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 108858899480636) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 918844288233209928) (lf 3691192343) (lf 3691192343)) (node (lf 8389107771) (lf 1080976068271767592) (lf 8389107771) (lf 8389107771)) (node (lf 1990819) (lf 74774038937608) (lf 1990819) (lf 1990819)) (lf 3473689)) (node (node (lf 221199) (lf 6641611572038928285712) (lf 221199) (lf 221199)) (node (lf 48933166948361) (lf 8855364996966898057270) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 909804096448970764) (lf 16040943819) (lf 16040943819)) (lf 3277139))) (node (node (node (lf 11208351879) (lf 89620398538776) (lf 11208351879) (lf 11208351879)) (node (lf 7315218445) (lf 8855256894083166552088) (lf 7315218445) (lf 7315218445)) (node (lf 630857) (lf 1004396186532397094) (lf 630857) (lf 630857)) (node (lf 16712130743) (lf 882803389405626418) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 900815593925050414) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669479) (lf 8855355975473992138780) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 122609103372362) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468896988) (lf 1099005860212703292) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1253401) (lf 963883583041880142) (lf 1253401) (lf 1253401)) (node (lf 614467) (lf 7379508373079091216430) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 74774039166984) (lf 16443547845) (lf 16443547845)) (lf 3195173)) (node (node (lf 2214830097) (lf 9297996761853464100880) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 9150503904843137646664) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 8560054953404329705510) (lf 7449731119) (lf 7449731119)) (lf 3162467))) (node (node (node (lf 79791760605869320014209028) (lf 981891931351760920) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 131403384971407) (lf 8043699234030272217112) (lf 131403384971407) (lf 131403384971407)) (node (lf 14698569875) (lf 1004411579963850794) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445950943288) (lf 7305793459875714990136) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956873) (lf 918833290969448500) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136281) (lf 1080959575597105192) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 8559919828922833928200) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058960071049438) (lf 1098986069003272260) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 828750302635278472) (lf 684626310882066448) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 13758931077) (lf 9297978767246163886132) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266164902) (lf 7305676342096147333132) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195187)) (node (node (lf 434181) (lf 9150666003643397701648) (lf 434181) (lf 434181)) (node (lf 8043708269824413548682) (lf 7896134317226884448332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248952553) (lf 1098969576328626214) (lf 17248952553) (lf 17248952553)) (lf 3506545)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 963853888912687128) (lf 2751782921) (lf 2751782921)) (node (lf 7315496973) (lf 9298239994716249522262) (lf 7315496973) (lf 7315496973)) (node (lf 13724936103172250681444) (lf 1044928579018129450) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476770955) (lf 1080953531236483100) (lf 11476770955) (lf 11476770955)) (node (lf 6863008549520194945170) (lf 918820090991149084) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 122607895248952) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 909834881834975292) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286291) (lf 1135007172595253302) (lf 1286291) (lf 1286291)) (node (lf 138001260109995) (lf 1116994970222805032) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 9002812823478508863496) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 1098993765584666706) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 9150287701274697891856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933166964805) (lf 9298122882434240004148) (lf 48933166964805) (lf 48933166964805)) (node (lf 9150666052579048063176) (lf 1098955282677465100) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 900827137522073616) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649227) (lf 7527082313574408159256) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302214727) (lf 1099000913752653832) (lf 5302214727) (lf 5302214727)) (node (lf 16980549861) (lf 828760191998033970) (lf 16980549861) (lf 16980549861))) (node (node (lf 112710479093899) (lf 117658683621416) (lf 112710479093899) (lf 112710479093899)) (node (lf 16443154611) (lf 9150422815860589019164) (lf 16443154611) (lf 16443154611)) (node (lf 51133398278171) (lf 122608700555332) (lf 51133398278171) (lf 51133398278171)) (node (lf 68726792364093) (lf 990902974870536252) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 1080973869248479299) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810909) (lf 1080977167783411752) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315726437) (lf 882780299661443080) (lf 7315726437) (lf 7315726437)) (lf 3375389)) (node (node (lf 1319067) (lf 6715425569931664982032) (lf 1319067) (lf 1319067)) (node (lf 7047028745) (lf 9298276005921082507318) (lf 7047028745) (lf 7047028745)) (node (lf 15772246187) (lf 945832893468000268) (lf 15772246187) (lf 15772246187)) (lf 3424599))) (node (node (node (lf 13356032135) (lf 878300893584719896) (lf 13356032135) (lf 13356032135)) (node (lf 7315365901) (lf 7527109335172172431384) (lf 7315365901) (lf 7315365901)) (node (lf 925769) (lf 1004410480183771174) (lf 925769) (lf 925769)) (node (lf 16577781943) (lf 9002956961756329164850) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745239183) (lf 963877534318641198) (lf 11745239183) (lf 11745239183)) (node (lf 135801968320663) (lf 8855364982673246896156) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869853) (lf 1099000918718709842) (lf 6241869853) (lf 6241869853)) (node (lf 974959) (lf 8560181070686570725444) (lf 974959) (lf 974959))) (node (node (lf 10330573015638421454856) (lf 1135020368882270286) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1663171) (lf 9150404811357684154414) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 9003001974662858768392) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 270353) (lf 8855337954478412857360) (lf 270353) (lf 270353)) (node (lf 99740291233316286277107722) (lf 8855365006862502707272) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 801731999043043366) (lf 16175194287) (lf 16175194287)) (lf 3178857))) (node (node (node (lf 84122371432581) (lf 1134996726496591896) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174669969) (lf 7896134288639582126104) (lf 16174669969) (lf 16174669969)) (node (lf 1810643) (lf 122606955888682) (lf 1810643) (lf 1810643)) (node (lf 113643749955257345633878072) (lf 8560172056890246201400) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10805715081) (lf 963877534721294388) (lf 10805715081) (lf 10805715081)) (node (lf 66524279021593) (lf 900818886352863272) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053652125) (lf 747672308961034248) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658034801) (lf 1098986069003436100) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107389979) (lf 6862873421732043227152) (lf 6107389979) (lf 6107389979)) (node (lf 98530627489893313900199942) (lf 7896107282434980642868) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 8560054939110678544396) (lf 66527500738601) (lf 66527500738601)) (lf 3359031)) (node (node (lf 30239724216359) (lf 6420169582758764707864) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 8043744298613848326220) (lf 1679437) (lf 1679437)) (node (lf 7852679219) (lf 990883183661350950) (lf 7852679219) (lf 7852679219)) (lf 3342709))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 10847144907794660253702) (lf 8043483061248158040088) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 51132458688581) (lf 9298239989218691383372) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443662515) (lf 1044926380263669798) (lf 16443662515) (lf 16443662515))) (node (node (lf 7379382255801213173892) (lf 810737553593761820) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 30240126951443) (lf 9150548914451132366872) (lf 30240126951443) (lf 30240126951443)) (node (lf 1810629) (lf 1004411580500721714) (lf 1810629) (lf 1810629)) (node (lf 141303956283577) (lf 909828287046959160) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237139) (lf 1116999922052169780) (lf 1237139) (lf 1237139)) (node (lf 136901614297241) (lf 1080962874132037672) (lf 136901614297241) (lf 136901614297241)) (node (lf 761945) (lf 6789167505832317108232) (lf 761945) (lf 761945)) (node (lf 2105597) (lf 1098987168514900038) (lf 2105597) (lf 2105597))) (node (node (lf 14698127515) (lf 8043465042451602014224) (lf 14698127515) (lf 14698127515)) (node (lf 113812943986823) (lf 7600977391653600460852) (lf 113812943986823) (lf 113812943986823)) (node (lf 108807751488355205487820872) (lf 7453313345080875483148) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211577))) (node (node (node (lf 1597579) (lf 734170311808974864) (lf 1597579) (lf 1597579)) (node (lf 3825541129) (lf 6641611576436974796824) (lf 3825541129) (lf 3825541129)) (node (lf 121509793849541) (lf 122604673818632) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712114419) (lf 882798992701292586) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624369291) (lf 95668450738216) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 7527055294175667142684) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 108856349286460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 107759387836476) (lf 16980598971) (lf 16980598971))) (node (node (lf 1253509) (lf 963872585778118714) (lf 1253509) (lf 1253509)) (node (lf 137451504287898) (lf 981894675969933352) (lf 137451504287898) (lf 137451504287898)) (node (lf 1990887) (lf 8560117987306438590472) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 134148204101720) (lf 3408145) (lf 3408145))) (node (node (lf 14832378013) (lf 918813493921382416) (lf 14832378013) (lf 14832378013)) (node (lf 57730333745223) (lf 9298276004821570879540) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117024664621449416) (lf 8117450174931155845132) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3293511))) (node (node (node (lf 2617319431) (lf 1080953530431176720) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578863022218) (lf 9150395792063801491480) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998050958) (lf 122604942229516) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023543) (lf 882803388063383602) (lf 2023543) (lf 2023543))) (node (node (lf 702640716170477700) (lf 136350381572136) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 65424633258023) (lf 8043681221830785957916) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733373595) (lf 1004418178912763974) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 127550328864828) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429659287) (lf 927853684363739212) (lf 14429659287) (lf 14429659287)) (node (lf 1515681) (lf 1135024762163740712) (lf 1515681) (lf 1515681)) (node (lf 7315693637) (lf 891787498916200456) (lf 7315693637) (lf 7315693637)) (lf 3522845)) (node (node (lf 1269903) (lf 7896017190651223769104) (lf 1269903) (lf 1269903)) (node (lf 128106595131529) (lf 9150548933142830039098) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501029) (lf 8560280119092047478796) (lf 8389501029) (lf 8389501029)) (lf 3375457))) (node (node (node (lf 40133852274697) (lf 900809545872900120) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594819598) (lf 7896107267041817853976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 1004423674323501094) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528440393817) (lf 9003056040948131495986) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 13892706439) (lf 1135002774548742190) (lf 13892706439) (lf 13892706439)) (node (lf 1107986125593821334) (lf 8855419025868775440412) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718491165) (lf 127558314983528) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105567) (lf 8560199085085080240196) (lf 2105567) (lf 2105567))) (node (node (lf 10268893321) (lf 1135024766928781398) (lf 10268893321) (lf 10268893321)) (node (lf 97926681079912863791333380) (lf 9150512897748741242926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 6567788564747913576460) (lf 15638257863) (lf 15638257863)) (lf 3457325)) (node (node (lf 1319057) (lf 8855355968876922372112) (lf 1319057) (lf 1319057)) (node (lf 120410282221707) (lf 9298122893429356281928) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040714415) (lf 8560118003799113007142) (lf 16040714415) (lf 16040714415)) (lf 3244397)))) (node (node (node (node (lf 9518817189505810874372) (lf 3391869) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 127005875298439) (lf 783709901133512728) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132458688525) (lf 9298122896727891165262) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315699) (lf 7231952432688632627242) (lf 16846315699) (lf 16846315699))) (node (node (lf 900803498022609028) (lf 837759151358033948) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11289920813158069854226) (lf 9298140881439586730008) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1761367) (lf 122607492759602) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360888) (lf 1044936275599753272) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013723795) (lf 900827140072210486) (lf 12013723795) (lf 12013723795)) (node (lf 16711622809) (lf 918834384642424872) (lf 16711622809) (lf 16711622809)) (node (lf 876645) (lf 8560054936911655288840) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 111057922883658) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 702640709391581200) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489772093634) (lf 9298077846437966217268) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803303) (lf 882782497342455820) (lf 136905372803303) (lf 136905372803303)) (lf 3506491))) (node (node (node (lf 73733) (lf 107212047712272) (lf 73733) (lf 73733)) (node (lf 1400875) (lf 7600842268271616311320) (lf 1400875) (lf 1400875)) (node (lf 120960038027460) (lf 1004403881100640264) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662517) (lf 945849386142416938) (lf 16443662517) (lf 16443662517))) (node (node (lf 1140957195) (lf 107214597963816) (lf 1140957195) (lf 1140957195)) (node (lf 7852171315) (lf 7527082315773431414812) (lf 7852171315) (lf 7852171315)) (node (lf 48934106505241) (lf 122610311200828) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846250171) (lf 108857557303356) (lf 16846250171) (lf 16846250171))) (node (node (lf 1482885) (lf 1116999922454822970) (lf 1482885) (lf 1482885)) (node (lf 33539064504349) (lf 927853678659469352) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925315) (lf 74772696760328) (lf 1925315) (lf 1925315)) (lf 3375385)) (node (node (lf 270359) (lf 1080943082922639376) (lf 270359) (lf 270359)) (node (lf 7047028805) (lf 9150485880549023481910) (lf 7047028805) (lf 7047028805)) (node (lf 7449960523) (lf 7453376395475658784780) (lf 7449960523) (lf 7449960523)) (lf 3211601))) (node (node (node (lf 10134560903) (lf 1135014318145765392) (lf 10134560903) (lf 10134560903)) (node (lf 892971) (lf 7527091320773662916632) (lf 892971) (lf 892971)) (node (lf 647241) (lf 122604942458892) (lf 647241) (lf 647241)) (node (lf 16712130803) (lf 1044932977064640562) (lf 16712130803) (lf 16712130803))) (node (node (lf 918820095354028164) (lf 810743601377476654) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717107957911) (lf 7600977378459460927516) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 1099000917913403462) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975708) (lf 120953527566396) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642887) (lf 1080976073842098252) (lf 14429642887) (lf 14429642887)) (node (lf 1597507) (lf 1117024657037197352) (lf 1597507) (lf 1597507)) (node (lf 827461) (lf 9002956938666584981512) (lf 827461) (lf 827461)) (lf 3473695)) (node (node (lf 1826959) (lf 9297969740255699828752) (lf 1826959) (lf 1826959)) (node (lf 1044945627757707400) (lf 7600977402648716738632) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 6789167522324991524902) (lf 7584210991) (lf 7584210991)) (lf 3490145))) (node (node (node (lf 79791760605864921497911300) (lf 927848735823216664) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745419407) (lf 9298059816646293913624) (lf 11745419407) (lf 11745419407)) (node (lf 16309215443) (lf 1004400584847409194) (lf 16309215443) (lf 16309215443)) (node (lf 66528305946681) (lf 1044936275599523896) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1140957193) (lf 837768497676632116) (lf 1140957193) (lf 1140957193)) (node (lf 66524279136309) (lf 9298239962830412316700) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853149) (lf 6789032397843495747592) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 990899676335767620) (lf 2023663) (lf 2023663))) (node (node (lf 12416458905) (lf 1135039058432458864) (lf 12416458905) (lf 12416458905)) (node (lf 15369576645) (lf 7896026217641687826484) (lf 15369576645) (lf 15369576645)) (node (lf 16577781959) (lf 747674511205515276) (lf 16577781959) (lf 16577781959)) (lf 3457327)) (node (node (lf 434217) (lf 9150512881256066826256) (lf 434217) (lf 434217)) (node (lf 129206509461643) (lf 9150666034429723279432) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584194665) (lf 990883183661121574) (lf 7584194665) (lf 7584194665)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 900803493189976088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167947789) (lf 9298276019115222040654) (lf 5167947789) (lf 5167947789)) (node (lf 68727597867123) (lf 882798990016872490) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033517067) (lf 927848736091652124) (lf 5033517067) (lf 5033517067)) (node (lf 133602945179827) (lf 810733698323644444) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104419557713788950) (lf 1004411580903374904) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1153058410180968632) (lf 1044936275868319800) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14161436819) (lf 981891933365026870) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 1135007169977434152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 7748434226463977652232) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 1044946171472969802) (lf 3326211) (lf 3326211))) (node (node (lf 10478020867438799962124) (lf 7526974222785304559632) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486466157489704943750) (lf 9298086853637220974644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 990868890009960460) (lf 132506789388489) (lf 132506789388489)) (lf 3195205))) (node (node (node (lf 565253) (lf 819744752043212816) (lf 565253) (lf 565253)) (node (lf 3959775243) (lf 6715425574329711493144) (lf 3959775243) (lf 3959775243)) (node (lf 990904631520952460) (lf 1004418174752014344) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712114405) (lf 1098971775352111146) (lf 16712114405) (lf 16712114405))) (node (node (lf 5167620109) (lf 112161125400616) (lf 5167620109) (lf 5167620109)) (node (lf 11363716799950966136882) (lf 7527091322972686172188) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120901657) (lf 1004411581708681284) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084797) (lf 1098987168514752572) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5838675991) (lf 927851487487967304) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 1117004865827602472) (lf 68723570860061) (lf 68723570860061)) (node (lf 1597603) (lf 1098953083654209544) (lf 1597603) (lf 1597603)) (lf 3490073)) (node (node (lf 188431) (lf 7527055287578597376016) (lf 188431) (lf 188431)) (node (lf 57729259970569) (lf 9150512902146787754038) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 8117477196528920117260) (lf 16040943787) (lf 16040943787)) (lf 3293523))) (node (node (node (lf 13355835527) (lf 783715955561054232) (lf 13355835527) (lf 13355835527)) (node (lf 499725) (lf 9150404799263056248856) (lf 499725) (lf 499725)) (node (lf 925773) (lf 1004400584578973734) (lf 925773) (lf 925773)) (node (lf 16577880279) (lf 9002893911361545863218) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301985295) (lf 900827139535339566) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669463) (lf 9150503880653881835548) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 1099000918181838922) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 134148204101692) (lf 1056887) (lf 1056887))) (node (node (lf 48929945346057) (lf 1080977171206242382) (lf 48929945346057) (lf 48929945346057)) (node (lf 680003) (lf 7527082325669036064814) (lf 680003) (lf 680003)) (node (lf 134155989721284) (lf 1098953083654438920) (lf 134155989721284) (lf 134155989721284)) (lf 3260709)) (node (node (lf 270365) (lf 7527172381168909221904) (lf 270365) (lf 270365)) (node (lf 50033081294923) (lf 9298077857433082495048) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 765703203366191142) (lf 16175194347) (lf 16175194347)) (lf 3260771))) (node (node (node (lf 84122371432583) (lf 1080971123154092056) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071952929991475342) (lf 8855355973274968883224) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8929206034056095482002) (lf 1004413778987139114) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950812216) (lf 7453367412465659838520) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88520417976457) (lf 918841538447507508) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638497305) (lf 1116988373152940072) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980353229) (lf 630578721870413832) (lf 16980353229) (lf 16980353229)) (node (lf 8658067577) (lf 990899677409542212) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269787) (lf 6420151563962208682000) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 7379535397975390371892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 7748398199865981878284) (lf 1908841) (lf 1908841)) (lf 3309875)) (node (node (lf 827445) (lf 9298239956233342550032) (lf 827445) (lf 827445)) (node (lf 8634004080183119200394) (lf 8855365009061525962828) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140753663541480) (lf 882796792335859750) (lf 140753663541480) (lf 140753663541480)) (lf 3178869)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 981868287690604568) (lf 7046766631) (lf 7046766631)) (node (lf 59929625468997) (lf 9298276023513268551766) (lf 59929625468997) (lf 59929625468997)) (node (lf 13724918087124272316468) (lf 93465736609834) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13624254603) (lf 1116982328255512604) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273753084066) (lf 981870486713860124) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553951430) (lf 1004423675531460664) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 945863679390810172) (lf 8255135803) (lf 8255135803))) (node (node (lf 1482899) (lf 1135014320695902262) (lf 1482899) (lf 1482899)) (node (lf 138001260109979) (lf 1135009369000722472) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 828737102253850632) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 1044956066809086040) (lf 3260681) (lf 3260681))) (node (node (lf 10537361549) (lf 810727101253877776) (lf 10537361549) (lf 10537361549)) (node (lf 57729259987013) (lf 8855419039062914973748) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621465828) (lf 7305793435686459179020) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342661))) (node (node (node (lf 1155205) (lf 918841536031588368) (lf 1155205) (lf 1155205)) (node (lf 129204361715851) (lf 7600869289869380583448) (lf 129204361715851) (lf 129204361715851)) (node (lf 7449731143) (lf 1004393985764278284) (lf 7449731143) (lf 7449731143)) (node (lf 139104664461493) (lf 828760193877082162) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86321394720901) (lf 117660831105064) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443187381) (lf 9297996768450533867548) (lf 16443187381) (lf 16443187381)) (node (lf 12765696388745191374874) (lf 1004423676336767044) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 114852675792889672658419772) (lf 1098989367538040892) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84023517546404981246148614) (lf 1080973874818842696) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107741) (lf 1117005965339246632) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 8117450172732132589576) (lf 7852597349) (lf 7852597349)) (lf 3391773)) (node (node (lf 1319063) (lf 6862999522521609830416) (lf 1319063) (lf 1319063)) (node (lf 57730333745161) (lf 8855337977568157040698) (lf 57730333745161) (lf 57730333745161)) (node (lf 1126030764498567338) (lf 945832894810177548) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 819744752580083736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351139265865924620) (lf 8855274908481676066840) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 598033) (lf 1004411579695415334) (lf 598033) (lf 598033)) (node (lf 16577650871) (lf 990889780731117618) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892722831) (lf 981880387217866798) (lf 13892722831) (lf 13892722831)) (node (lf 828762948696850582) (lf 9298086840443081441308) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718605853) (lf 14966161496) (lf 68725718605853) (lf 68725718605853)) (node (lf 14093889000144529899582) (lf 891820485607211076) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10330573028833030774806) (lf 981902379597906006) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1728707) (lf 7600959373956556062766) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1044909887589253128) (lf 6912794663) (lf 6912794663)) (lf 3211559)) (node (node (lf 10805813393) (lf 9150485859658302554128) (lf 10805813393) (lf 10805813393)) (node (lf 120410416455883) (lf 9150512912042392404040) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 828753594928267302) (lf 16040943823) (lf 16040943823)) (lf 3211625))) (node (node (node (lf 110510650499205) (lf 1135014318682636312) (lf 110510650499205) (lf 110510650499205)) (node (lf 1974417) (lf 8855364980474223640600) (lf 1974417) (lf 1974417)) (node (lf 16443400389) (lf 1099000916034355242) (lf 16443400389) (lf 16443400389)) (node (lf 136905775554793) (lf 882806689282687032) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 720655664502898824) (lf 981883685752750132) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11511308765289750364200) (lf 918833285130780712) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1135028616763637916) (lf 747672310840082440) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056889) (lf 909835983628353606) (lf 1056889) (lf 1056889))) (node (node (lf 85232590957988797898440714) (lf 7379382255796850196496) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 98531217785703672605851654) (lf 8043681235024925491252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 765688909715030028) (lf 66528037642313) (lf 66528037642313)) (lf 3424567)) (node (node (lf 30239321546759) (lf 6641530511643681980440) (lf 30239321546759) (lf 30239321546759)) (node (lf 5167996997) (lf 9150548943038434689100) (lf 5167996997) (lf 5167996997)) (node (lf 8255332403) (lf 1044926379995103270) (lf 8255332403) (lf 8255332403)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 10847144912192706764806) (lf 8855139800492854706200) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 59928551710789) (lf 9298276018015710412876) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880275) (lf 801734196187250730) (lf 16577880275) (lf 16577880275))) (node (node (lf 900799099506311300) (lf 878300893853155356) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 63225610018867) (lf 9298122867041077215256) (lf 63225610018867) (lf 63225610018867)) (node (lf 2007261) (lf 1004413779524010034) (lf 2007261) (lf 2007261)) (node (lf 136905641238713) (lf 945857082723811384) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269907) (lf 1135006073083625524) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 1116991671687872552) (lf 12416622745) (lf 12416622745)) (node (lf 1056861) (lf 765686707470549000) (lf 1056861) (lf 1056861)) (node (lf 17249018097) (lf 1044943972449714246) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550627475) (lf 8855121781696298680336) (lf 12550627475) (lf 12550627475)) (node (lf 127008023060679) (lf 8043699249423435006004) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 828739303156154380) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359035))) (node (node (node (lf 1335443) (lf 878285499884830736) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 6715398552731947221016) (lf 7046897705) (lf 7046897705)) (node (lf 112713566560397) (lf 1004379691844468744) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905641320629) (lf 891806191956049962) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624500363) (lf 98966985670696) (lf 13624500363) (lf 13624500363)) (node (lf 3825639475) (lf 7600842270470639566876) (lf 3825639475) (lf 3825639475)) (node (lf 5973401673) (lf 122608834625596) (lf 5973401673) (lf 5973401673)) (node (lf 16846315739) (lf 1098986069003108412) (lf 16846315739) (lf 16846315739))) (node (node (lf 1482905) (lf 963877535123947578) (lf 1482905) (lf 1482905)) (node (lf 137451504222362) (lf 1080973869248479272) (lf 137451504222362) (lf 137451504222362)) (node (lf 1892547) (lf 828737105475076104) (lf 1892547) (lf 1892547)) (node (lf 3440913) (lf 1099005860212736104) (lf 3440913) (lf 3440913))) (node (node (lf 121506840682637) (lf 927820693310341136) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933166964745) (lf 7600959378354602573878) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 8560172032700990390284) (lf 1925227) (lf 1925227)) (lf 3342663))) (node (node (node (lf 4764803079) (lf 1080971122617221136) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 9297969744653746339864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998018190) (lf 1004411577950584844) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147479) (lf 909824986230259762) (lf 8121147479) (lf 8121147479))) (node (node (lf 7526974222789667537028) (lf 136352529055784) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93696104730989123407855638) (lf 8855337961075482624028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 122608834773062) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719069) (lf 7248478268) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282159251) (lf 927853686511222860) (lf 12282159251) (lf 12282159251)) (node (lf 2105529) (lf 1080983764853276712) (lf 2105529) (lf 2105529)) (node (lf 893029) (lf 891787500258377736) (lf 893029) (lf 893029)) (lf 3359007)) (node (node (lf 1826971) (lf 8043591143241168617488) (lf 1826971) (lf 1826971)) (node (lf 127556839325892) (lf 9298140900131284402234) (lf 127556839325892) (lf 127556839325892)) (node (lf 8389501005) (lf 990868891083964428) (lf 8389501005) (lf 8389501005)) (lf 3408225))) (node (node (node (lf 40134926016521) (lf 900827138058944536) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745452199) (lf 8043681219631762702360) (lf 11745452199) (lf 11745452199)) (node (lf 12470512451469747699730) (lf 1044957720237375526) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528440295481) (lf 1098976173398786098) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13892968591) (lf 1135014320159031342) (lf 13892968591) (lf 13892968591)) (node (lf 1515577) (lf 9150566931048665137180) (lf 1515577) (lf 1515577)) (node (lf 12839492372788972978204) (lf 134155384815724) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2056439) (lf 909834884116725828) (lf 2056439) (lf 2056439))) (node (node (lf 12416393367) (lf 1117012567442522202) (lf 12416393367) (lf 12416393367)) (node (lf 11953940559313576148996) (lf 9150666020136072118318) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 6789149493632830849036) (lf 15638257831) (lf 15638257831)) (lf 3359023)) (node (node (lf 1368227) (lf 9150503874056812068880) (lf 1368227) (lf 1368227)) (node (lf 129206375243915) (lf 8855419050058031251528) (lf 129206375243915) (lf 129206375243915)) (node (lf 8855513644349823500462) (lf 828753598149492774) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260781)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 810731499300388888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710733) (lf 9298140911126400680014) (lf 59928551710733) (lf 59928551710733)) (node (lf 16309182643) (lf 828755795830571050) (lf 16309182643) (lf 16309182643))) (node (node (lf 1138699) (lf 878304192388087836) (lf 1138699) (lf 1138699)) (node (lf 11289920815357093109778) (lf 9150666008041444212760) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 48934106587207) (lf 1099000916571226162) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284664) (lf 101162318233656) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161207443) (lf 918841538581725238) (lf 14161207443) (lf 14161207443)) (node (lf 1116994424628740248) (lf 963870381587218472) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 942181) (lf 765686710691774472) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 1098989367538155594) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 6641530507245635469328) (lf 14698373275) (lf 14698373275)) (node (lf 7896134315035445444742) (lf 7896134304032744914996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404873) (lf 891789696731414540) (lf 132506789404873) (lf 132506789404873)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 783715955024183312) (lf 4630585349) (lf 4630585349)) (node (lf 3959808043) (lf 7895990173451506008088) (lf 3959808043) (lf 3959808043)) (node (lf 990904631520952460) (lf 122604673794056) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104933028069) (lf 990885382684606506) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946296333) (lf 102265520603176) (lf 1946296333) (lf 1946296333)) (node (lf 4094107701) (lf 7896017197248293535772) (lf 4094107701) (lf 4094107701)) (node (lf 66526426882073) (lf 127558314950716) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846119099) (lf 990900775847247932) (lf 16846119099) (lf 16846119099))) (node (node (lf 810733705035399300) (lf 1135009371618508858) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 68723570860085) (lf 963882476215304232) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925283) (lf 990866690986704904) (lf 1925283) (lf 1925283)) (lf 3408153)) (node (node (lf 516129) (lf 1116971880478474256) (lf 516129) (lf 516129)) (node (lf 4899512329) (lf 7600977392753112088630) (lf 4899512329) (lf 4899512329)) (node (lf 8255266891) (lf 891789699281633292) (lf 8255266891) (lf 8255266891)) (lf 3244369))) (node (node (node (lf 11208302727) (lf 734172511369134104) (lf 11208302727) (lf 11208302727)) (node (lf 4093992973) (lf 7600878297068635340824) (lf 4093992973) (lf 4093992973)) (node (lf 925775) (lf 122604942622732) (lf 925775) (lf 925775)) (node (lf 16712130791) (lf 97863783120946) (lf 16712130791) (lf 16712130791))) (node (node (lf 918820095555379332) (lf 819750800632234030) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135802102669491) (lf 7896125283639350624284) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 1004418179181199434) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754468946140) (lf 1098999263142838332) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14429905047) (lf 1117004870861127756) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 1135039055815114792) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 990866690986934280) (lf 16443580645) (lf 16443580645)) (lf 3490079)) (node (node (lf 999887088542466190) (lf 7527091316375616405520) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 127556839325832) (lf 7896125307828606435400) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449960495) (lf 765703200144965670) (lf 7449960495) (lf 7449960495)) (lf 3514795))) (node (node (node (lf 79791760605869319544422404) (lf 963859940656201752) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040452263) (lf 7600977376260437671960) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1004403883382341674) (lf 14430134419) (lf 14430134419)) (node (lf 66527500640313) (lf 101162318004280) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10035172900632860393480) (lf 878304193998700596) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772715033) (lf 9298275991627431346204) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766861) (lf 630578718649188360) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023647) (lf 1044942872669519940) (lf 2023647) (lf 2023647))) (node (node (lf 12416393353) (lf 1135043458626453624) (lf 12416393353) (lf 12416393353)) (node (lf 13490495621) (lf 8855256909476329340980) (lf 13490495621) (lf 13490495621)) (node (lf 16577781927) (lf 6789167508031340363788) (lf 16577781927) (lf 16577781927)) (lf 3522863)) (node (node (lf 335877) (lf 9298086833846011674640) (lf 335877) (lf 335877)) (node (lf 129207314768011) (lf 9298239987019668127816) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132323242088) (lf 1044926379994873894) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 918817891967893528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315628109) (lf 9150566962934502342742) (lf 7315628109) (lf 7315628109)) (node (lf 68727597867109) (lf 93464394432554) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9597722763) (lf 963877533110681628) (lf 9597722763) (lf 9597722763)) (node (lf 102816485367955) (lf 837755296490520604) (lf 102816485367955) (lf 102816485367955)) (node (lf 12618104419557713690646) (lf 1004413779926663224) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2056315) (lf 1098979471933669432) (lf 2056315) (lf 2056315))) (node (node (lf 10537345171) (lf 1080963977066709046) (lf 10537345171) (lf 10537345171)) (node (lf 94905178124558541550600218) (lf 900822184887795752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13060808272824844976194) (lf 801715506368626696) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3350935) (lf 1044950569250914386) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875817996) (lf 7600761199080276983824) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1646665) (lf 8855401024664405458996) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 1044912086343712780) (lf 136904835899593) (lf 136904835899593)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 837759150552727568) (lf 9463472261) (lf 9463472261)) (node (lf 7181131819) (lf 6862999526919656341528) (lf 7181131819) (lf 7181131819)) (node (lf 120960037978252) (lf 122604674023432) (lf 120960037978252) (lf 120960037978252)) (node (lf 136905641205941) (lf 990885383758381098) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 86321394720907) (lf 112163272884264) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416622771) (lf 9150404801462079504412) (lf 12416622771) (lf 12416622771)) (node (lf 1794139) (lf 1004413780731969604) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 945866977925742652) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691175943) (lf 963880282359513160) (lf 3691175943) (lf 3691175943)) (node (lf 4094074909) (lf 1135019264605519912) (lf 4094074909) (lf 4094074909)) (node (lf 8929278100447367282850) (lf 7305793433487435923464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522841)) (node (node (lf 516111) (lf 7600842263873569800208) (lf 516111) (lf 516111)) (node (lf 7047159881) (lf 9150548930943806783542) (lf 7047159881) (lf 7047159881)) (node (lf 16846250187) (lf 8560199054298754662412) (lf 16846250187) (lf 16846250187)) (lf 3342675))) (node (node (node (lf 11208417415) (lf 878297595049787416) (lf 11208417415) (lf 11208417415)) (node (lf 892989) (lf 9297978751853001097240) (lf 892989) (lf 892989)) (node (lf 630801) (lf 1004403883113906214) (lf 630801) (lf 630801)) (node (lf 16577880247) (lf 9002902918560800620594) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956875) (lf 918841538044854318) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 9298077833243826683932) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869901) (lf 122609640079442) (lf 6241869901) (lf 6241869901)) (node (lf 1007735) (lf 7453376426261984362564) (lf 1007735) (lf 1007735))) (node (node (lf 48932092846089) (lf 1080977173353726030) (lf 48932092846089) (lf 48932092846089)) (node (lf 1614019) (lf 7896017207143898185774) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 8560280116893024223240) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 2214797329) (lf 7600959357463881646096) (lf 2214797329) (lf 2214797329)) (node (lf 99739700883462732043010058) (lf 7896134315027861192776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 7231925408891845099558) (lf 16175194343) (lf 16175194343)) (lf 3309923))) (node (node (node (lf 110510650499207) (lf 1116982327987077144) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433745) (lf 9150503878454858579992) (lf 1433745) (lf 1433745)) (node (lf 14832787653) (lf 1004418177033715754) (lf 14832787653) (lf 14832787653)) (node (lf 113643491687329514818043960) (lf 882806687940509752) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731940489) (lf 927848737702264884) (lf 9731940489) (lf 9731940489)) (node (lf 66524279119913) (lf 819754091852234792) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832738461) (lf 6272640657369000624136) (lf 14832738461) (lf 14832738461)) (node (lf 8658067569) (lf 9003002007648207601732) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 6641512492847125954576) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 9150422829054728552500) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 765688908372852748) (lf 62129454243881) (lf 62129454243881)) (lf 3326259)) (node (node (lf 1315106070263562244) (lf 9298275985030361579536) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 8634058123378647646346) (lf 9150512914241415659596) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990771) (lf 891803991590617126) (lf 1990771) (lf 1990771)) (lf 3277173)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 1080947480969150488) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458639373) (lf 9298239996915272777818) (lf 51132458639373) (lf 51132458639373)) (node (lf 13724936101522781798452) (lf 1098971775351881770) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11476787339) (lf 1116999920441557020) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 1080949679992406044) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999917328870719638) (lf 122607895412792) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 107758045659196) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537345157) (lf 900822190994817082) (lf 10537345157) (lf 10537345157)) (node (lf 138001260044443) (lf 918844280247222312) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 7231952413996934955016) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 120953527566424) (lf 3293449) (lf 3293449))) (node (node (lf 14832345243) (lf 819734300642836496) (lf 14832345243) (lf 14832345243)) (node (lf 5973286983) (lf 9150566944242804670516) (lf 5973286983) (lf 5973286983)) (node (lf 1080992019110461640) (lf 7453367388276404027404) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3162439))) (node (node (node (lf 13221601413) (lf 927831143100301328) (lf 13221601413) (lf 13221601413)) (node (lf 837765199679471754) (lf 7896017195049270280216) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717255) (lf 1004396184787566604) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549813) (lf 8117396152626348228658) (lf 16980549813) (lf 16980549813))) (node (node (lf 112709673787525) (lf 119857706909736) (lf 112709673787525) (lf 112709673787525)) (node (lf 134152768102578) (lf 7527172387765978988572) (lf 134152768102578) (lf 134152768102578)) (node (lf 12765696388745191309338) (lf 122608700719172) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 114852675792889672658288700) (lf 115454627168316) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893331) (lf 1117002669690388552) (lf 10268893331) (lf 10268893331)) (node (lf 516155) (lf 1135020364117164072) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 8560172030501967134728) (lf 7047258181) (lf 7047258181)) (lf 3440925)) (node (node (lf 1319055) (lf 7379508356586416799760) (lf 1319055) (lf 1319055)) (node (lf 128106595147973) (lf 9150485882748046737466) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389501035) (lf 990868890010189836) (lf 8389501035) (lf 8389501035)) (lf 3490139))) (node (node (node (lf 1122313) (lf 878301993096364056) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 9150422813661565763608) (lf 1433647) (lf 1433647)) (node (lf 925713) (lf 1004413778718703654) (lf 925713) (lf 925713)) (node (lf 9150697582724241866934) (lf 97863783350322) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 1080959579020197934) (lf 11745222795) (lf 11745222795)) (node (lf 1107986675685277862) (lf 8043744272225569259548) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8389369933) (lf 134155384815704) (lf 8389369933) (lf 8389369933)) (node (lf 2105595) (lf 7748542345840383574084) (lf 2105595) (lf 2105595))) (node (node (lf 10330573028832560988168) (lf 1080981571400237142) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1613893) (lf 8855337970971087274030) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118569510) (lf 9003056017858387312648) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3309863)) (node (node (lf 1319069) (lf 9298059812248247402512) (lf 1319069) (lf 1319069)) (node (lf 129206509478091) (lf 9298086864632337252424) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943791) (lf 7231952430489609371686) (lf 16040943791) (lf 16040943791)) (lf 3260777))) (node (node (node (lf 110511187370117) (lf 89620666974236) (lf 110511187370117) (lf 110511187370117)) (node (lf 16107552912) (lf 9150512885654113337368) (lf 16107552912) (lf 16107552912)) (node (lf 1728709) (lf 1004403883919212594) (lf 1728709) (lf 1728709)) (node (lf 136905775554745) (lf 891813887195267128) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570224147) (lf 981891933230809140) (lf 5570224147) (lf 5570224147)) (node (lf 12416639157) (lf 927840484519739432) (lf 12416639157) (lf 12416639157)) (node (lf 1827035) (lf 8117315064743311228936) (lf 1827035) (lf 1827035)) (node (lf 1056881) (lf 990900775847395398) (lf 1056881) (lf 1056881))) (node (node (lf 10537361555) (lf 7526956208386795044880) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821732469624815622) (lf 8855337974269622157364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 801717703512834060) (lf 66528037642281) (lf 66528037642281)) (lf 3473719)) (node (node (lf 56628540153895) (lf 6862891440528599253016) (lf 56628540153895) (lf 56628540153895)) (node (lf 6241755211) (lf 9150566957436944203852) (lf 6241755211) (lf 6241755211)) (node (lf 7718199347) (lf 91266713583654) (lf 7718199347) (lf 7718199347)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p31252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x145a3a5c7d30a2d1d1e3eb851683731d3c0dc47398e9a06e2395c74b03711c563a381b882fb1ce40be413d8e5604f2006c71500191c4e389800c862b0cfc18a4317867e0c5a1ebc35307ad0f6e1a983da88d30d54234502f83d240ba7abc4ff1ead3fe63748ff89fef079c7fb4fd58a023f52803c1e9200d41161838fe69f570d6c7d54fb38c1e3eca7cdc35b1f353da60f58f689f2b0cfc7ca4f8586a23e127c6c3571f193d861ab8f608893140c224423f83d208fa121c1e9048509060f4824086eb0d5c1ba44cb89fe132a1fcc35b07f10fce1ad83f287e30d6c1f84f3b83d63cea221c503088511062818440888f140c223421583ce0852108c1e70421085e0f38216848b07a4122429b83d60a6a14fc1eb053d11d61ae8474841f079c107439386b20e4a252c5010949128e28084a28943140425042a383d60a8a14ec1eb05390a860f582a0848f07a4123439586b20e521c8c35907210e361ac838c871f0d641c743f586b60fd21fbc35b07ed1276280849c893f140424f50278bb23cfa269c4ff09a5133e27f84ce899b13fc26644d189fe134234fc3590d3d400618290269fc707a47f145358a6a40027b3c5011ecd3e260f58f88a08700e47fe812ea083153c321503f82ba1f24398c8030e6106560e980af1e7206cc0ca503d9e8208542b383cc8e931d240dc503b8a9e167481cc5250c851dc63b888070fea18723bec8030ef940ce819861ca06f187481ac36720671e6c3fc503184fa272a817c269013e090a816c05301be084a815c04f00b60f3234fc05b0ae20e52071c1eb0d4a1a7c15140df81c6037c0154367869e0d9a814c527003e084a813c65302860b827d4c4551f5140960bb81988e8b1e443a250238332096c0cb50218d4a0c8a80fc5670b4140762eb85d50a6d406e0a182dca03305fc01550178f9220064018800a02b159c2ce5013809e404601c8082a01f28241988a5ea01b1b8437386c8a017140432c838709454026535806313b9401e1ad85bb0a6d401601e808ca007159c13c859ca003149c00f82149fff005c00f80829ffb006c0414ffb854600ac11d818b064d3fe637186ce9fef013c10a4ff58ade15ac3794ff38d4a0c927c8c7031f213fc6382834a9fdf01bc3f0871f8f861c7a7f6c1e102e53fae1718143029602227f4c1e70ace08427f3c1e306953f960c181aa9fc716ec05382449fc31bd430c86be9fbf14fc2c44fdb8bc6177c29b440b9fb6102c6d284071b8d102e7ed840b080a36a27eec3b50a7e0d9a205c40b1fb736e46da841d1b3d3f6637386df0d253f5e37b86be9fab0514250440d881a102477a43698a8a0da23cdc7c30f353f4e0dd81c302e53f462f985f10de53f3e29185250d613f3628d851d0d613d062b88f409f971ba4373820b05ca072413a4fc989b628727e3c7050d9d3f16406880f0fd93f0e1a784130a8a0d927e0c0cf0e021bca7dfc3590a0614041ca4fbd8d021a243794fbb900e1dc27dcc0dd01f93ede112821b1bbd3ed62a585471df53ece08a8474858f0d041634fb1805e0d94035871b8e361e527d7c02f06c93eb61ac805501ce0e527d5c09d07e53ea622f844f13c11d9e40c87669f4f1f1c39ec80f0e793e960f18fa3828a05ca0dac6490369033e350869f0a6d032e0658011019d084e0f382129e83079c7a04fa18a9e18c42ce4f9f8a9e1a1c2ce44f38d4613cc3674f9d82f212fa222c50301ce11127cdc09d07ed1f363e787cc836b0d040fd85cd04ca06d41644f99807a1eac0154f978286078c18081729f2b1a740bd83149f271ab47c8c5d50de53e3e27f86af0de53e3602083749f1718c43664f898c1e045414f4f878a8207da7c2c55d00920dfa7c1c06d1f031d4c38dc8090e351a5635286f28d231a5437086909eff1ee440c872c9efb1c343c94361869e0d827bdc2591b0d3de601b80f701913dde1a783689eeb03140ce81a3039d3dce07b808c8fcb1ff43f24f71849a383a7b7ce8f04ae39a2388c7110fee187a7b6c65d029e0b827b5c16b02ca073a7b4c60d0d5e0a827b3c65d029e12827b2c1d5037214243a388190f893d8e33e86830de53d8601f83749ebf04d432381610cf23d7639a87cf10093d6e1a081330c920b247acc6790ef620643ff4f578d46133a046c09b0189022e046800f01153d461ad8f509eab3d4c0b6812e9ea71eac0e78167025d3d462dd80a707e93d3e04d826704853d3609780210f5603e406247ab820e04140e7475b8f561d6a222c5e508891b4e28185e508911b4636886df0da53d2e02c802a9e6f07ac15d8f368ec3140c22247178e2e1d823d2c75f0f861e923d4c26704fd1e7e40387a88e1b1c343cf47ab900e1f6a3b1c8070ec51e863d087aa8fbb05140e747b38e221eca387c70f0fb93d262c485130c351e8638787a08ebb20243ae4f47900e1d6a002c0050006119a394c7f10e513d160a4814d00553d0e0a58147005504fe0a0813f00553d0602d82149e7f13fc1ee8444836f06dc0d9869b062e1b0479ec7871032202a79dc2b702120a7a79cc0af01dd3cde0848605053d3cd60de81c303553cce53b84ab17f93cc60df81c50355390e7218f331e6135fe6bf82ad1b353cce15882a71ca1390e1578e429e633cc4721c2b30556390a798ce3b055a39c2797c45f13a93cb622b89da9e571b94794c05300ae073a1b1c34f06c5) (ReplayFast.packedGroup 6 0x42e2076c0ed04fa2e820bfcf310356419c07e40ed9742272c0768b99174903b639281df0e4a2e844e58457171603b405d80c308a22e4c2ec845d17022414481870b069642fc0bf80e50e8d05fe2818447039e0e1480c40ed97421c9483184511726176422e8b81120a240c79881ab1fba3654223817f030203b41c2802b007234ba5d0cba108be272c2278b930e4a077483189051206115422d8b8b170203047dc81ab20cf00e403b90b2a0c7418c8339030a0c7418c5c584551741419e83184571715418e27b87249f2300e47d7802a973f1ca40774b7182de00e45accfaf01052c1e7fd8508956734bc10d8dec903f16ec3b047258e4a2acc40f80ab04fa2e840f289051206075422a86ff089e2e2c5c980bf0172140c06e8b71174a1c147f8827701ee42fc5838b59039e05d45cf909f1f220cc48555051870a110a7c8c5cd033634bc39d87410452086c3b387d904c209342f74b9f88aa41425b8c27d1742138c19e85c11d9a09f45d0844f1726037422a8b8b08b62e0421484450ec2110c2f0838501ee084c5838a459a66086c6f8481f8e4a09dc5ac827d1742079455989051206115422d844f17162e045c9850301ba3ee4040807700fa207c5d28ff1061e13d41b5842f07ba0f7c1f08b9f1e8600ac12184db039e061c5bb8331045e386240fc72504fa2e8422d8b8103ca113c5c98fb908aa2e2c06e8081148a1bfc13b8b590b9a2acc271881f067a17046ca906304962e7c0db906716ed207e37c81e51566115422d844f17162e045c980dd1f720204522833d0b823e42392cab31396074c22f8ba121862e945b889cb1566117c5d0870b04f22d6406990c3174a0cf439280cb069611442718b93219e41dc3f48d2f0e4600dc3de80c501c2207a83bcb0700c608a410d8a451d9641dc6f650cf939611445c985d9019610a43b080e1219b00f406250c388be2e845ccc70b120a240c22e845108ae2e045c98b8b0bb217d42c78595019e430a392c45f1742074c3928b71837e078c522845d08a2115c37c84e317022e4c5c585d9103e111c3de83810f8a2e6425585088e4b02bc19e872509c63652392c4d508be2e8413c8b5901a60cf405781d308ba115c5c08b8b0e4a117c5d0870b067a02bc583827916b20d2c6778063148a0c045b881fb1ad2432e7f490c99e820f3a863c4890da1431638286a5218713d4367508b848608fc2dd908aa1830e1422350bf827e3d0c18750bd8d42091285dc7030d9d42e63688489086d42de27a8436a16b42541b3431782ee0c5a859c17f030200aa18bc335062d42c60c281aaa15f073c16b8274a15b1b8437386cea1572ddc35286cea153195437950a78d520c94304c6090de5098e2e98262a14b077c7f250a38b121c3c3a950a18d5a0c9a7eec4d509b23f740d5509f89aa136c36786a3173d42760bb83178d360c5a3eec5010fb9426e1b5842ca133047c08b802aa12f0dac1e8506d830a41b284ac7590f39424e7a182e2a1231abc269508f8c9604ec24b508d8f7a1cea845c18f09a11d2639e8748902b1b043a2c745102942266bb82591c65416e82d8262a10f18a4364508586d60f2225fc17b097d420e27b905ca1030dac218414382860b8a83fc5671f3941f61ee842c9f3b013c109472580be1fa4392873d1f3a066a83dc3dd099941e62b38212a0ef0c047f45075826a0582839c18509a141c60e280fca0df05e426e8699097d41b61ee84d0a0d70f74222506986ee0f22826c7eb0ece1e1c8268262836f1a6c36081b710161d9c131506787ba41960c786af09a13e467c8906383aa138c0bc86990d82204c3e6878f0a1212fc25583d3173241861c08442a0bf0e0422386ed094541761b58436a0b71b6418b50599f4e066a82bc04b010541562a785a0a0a705dc0cd505189ea2e2a827c09d019941360d98316a097174c13250498ace3fda823c7b30f3140f634c84bca05b07240b950278a121b047fdc7d70f8d207e2ec9027103e1d827eec185173d3ec605387609f5f012c02681ce8e8f046c01547138e261d1a7cec1791f2313a45cf4f8b83721f4a7bac5d9088d3d7e01b80c51eb700640414f4f8a9240da7a6c47b1ecd3d262ec85f49e730e04251481f973e0f4c40ec6991f39206e37c881989c6142240bc1150c1e0a82407c1eb1ff5203601e8f4c901300f47ba48078a7a3d22401c1e720791ff61a78fb0836b0bc40da47f7895e3d7a3f8c1e720591fbe1798f5a8fd3074c79c440d881e10323e7c02f1fb91f0e3508f9086d30d3c1b447bf869e3eba3c8c7011f150f660f48f4e84c70d0c131437f86a20dfa164c341059109961a1826486a70d4c1ec4261868609821b2c34f06c9119e1aa846686f70d441bd437d86a20df2232c35508c91dbe3c8876e8e6f1e4439b41b98f9e06e23a1c7cf0e851e3e3e787be8e6b1f3c39a417d8f1e05f209ec78f027900363c7800c8eb31e3c3ac47218f1e1c823bbc78f0eed1c4e3e187128f6b1f0c3da47d98fe21fba3b6c7f10ed91d963f887648ef3200c3bc47bb90061eea3ebc80f10191d3640c874c8e2b206438a47bd90321ef23dcc8190f711e1e40c87868ef720643bd47d58fd21fda3e0c7e90f811ebe3fe87ae8f5b20243d6478590121e123a5c8070e951ec640387b08dbb207c36e47d3903a1b723a7c81b0db91d3640b86dc8abf1f642af45178faa)) (q (ReplayFast.packedGroup 6 0x8a48aa51e7807205bc8f2c04f0111478e634869f19954786280850318d61a7c66651ab8a0213fc8d54c0b82120a825fec50109fe140c60b8be318160dac1ea8bfca3bf1404281855b0ab2319434f8cc8978f12e45e351dd8c0a042415d82a09ffb004c7fe51db889e2f828ecc2bd0695475e2148faaa3ab01242ae837ca3a712d4605503f83b21bf428490170cf1339609a81d909561be481f85088fef0bec3fb4caf99ca095c65751d180a23efa8e5c5010a06472a388c7110f31473e55684db170d47368db848aa39701441e0838ea39314ac23a51c7890e1b2a8e2c4ff0a06470e05385bb07f1470630282a0a37f006406251bd8896113c53a51bb94de115453e51b982562812893c4ff224d46de28084ff234d46d628084ff0a060e341c7852300320fe28d9c6eb0dca1b228d8c4db14e52a3610d911694132a2c26d812b1411281650284db09c62a32131c0d504c546be37586e5235b18fc36451ab821611d28d4c7d50fbd469e1ae8fb2a34b311c34f8c3ca34701441c751058df21b0a881c6af031e0c9a87dc4b509be19d480b8508958344148818ac0940b43ec50251a18e0e1a4a34ac7030d29467e3928586a33b19bc1108588a0e306ec83849f1896a27c28cdc049040946662b39180a32f099c10951958496343a8c9c565072146462958244a31f1ba426547758f6a1dd28c6c7070d16462e37685f4a313119c004837ea30f1a8c26551858486148c10951838b760fda8c0c2cb042945fe35286caa2fb156c85f517b877617b42c35179814a029c19350fd8cba43f28bbc38d072a01441e85175a08e3dda3aec75d0ea545ce19a861e83ff3eec3a841fd83fa07fc3894bc7820617fc23447d383721f4a55ecbc709b62af28b8c013004203228a1c037228545be0098021018d45b61b3916ba08e119a8b4c013004203328b3c66b0c3945962ac85ed0742161a3d0c7a106a5458e0fb909506c945862958246a2bf00bc1b3871b00d94576115802f0f3a1e54390870f00de0bcc7ef515b8e4201ba8acc13521ea455e7ae815ca2ab011c03751538a56190a8a8c035216b42d40fb514f8b76029c1234113a296044c538514d8b620d4a8a5c48d09523cca851c7b30f453e1e2a090a31f0d452626b8a8a93e327c42558988837303540dc51478ae2016c10b51458b321a2a8a1c08522830064063513f844a44f60ab806ea27701441c95139878a1dbe01d83748dbb1734130876f0db91ce63b68738a26f181414e513587660d9a899c66901d944c604d823ea25f0e742ac8fdea25b00d4883512b8aca0e4a894c5ff0206119a893ca4109b2291a892c61d22471f543aa51218bf6187288fc04f041d12562578494867f0cfc34d874c93af447c22f844f13ad447e4ed845117b518263068608a23b1a6c360511b87623f7a88cc02d044a152c1588f8180de3e040fb5117808a00bc03791158e360d8a7a5c1cf021e3d2a889c18f0d5e133a888c7010c621a3a7fdc6f91ff5443e06b80d90055443603d807500550c560bb869b0629192e32d82e48277192c09d82c8a13b0cf4117909ca217138c0cd4495826a191c24a51099446170450f51078a9a0d9a40ac3351029439e25a84ab183930167a1802b05260b825fccbf9089e30127ccc09b03d23e625eed0e708b6113c5ee510588b6113456d5103889e2b1a880cbeb08b6307a82cc1d502f2136c82c85089e4f0bcc099864905912a165428e950cda3c9a542c6690cde3a5a3f7c57f0fdd29965428a64a1ff43fc88084a917d213645f851019586138c5f250ff8962129c60b84d918392a162598a84a1fb053c25250fb89b2282a87cc1d902c1299687b8be3096a299287bc4a9095629aa542c4b1094e2a1287ac6470ce93b8e205840d1dc610847894113896a3cca087c113021e073a879ca9309522a1a878cf0d1b8610247784ae989be138426b8ae8a1df11ac24e49ed88ae112c4f650ed8306073a860c0e50bb24302875c183064d43a60c283e309a1030e27b80c306e610da3a3c1290e8d439e5f6844d1821439637f85c10d321364360481f8486177440f50e3a1c627cc2288c10a1c7117c22789eca1c3179407384469a5f04ec69750df81760f8421750dd854a418c72144bf8d3a12fa86dd0db13da11344ee50db88ba11445ee50d98896115c22989d6a1ab43544f9845513cd435e0c18ff2a1ab115c22f8c02974b2e940c7908b064d16961b584f520f9168e2d185190b49434e09d864b03721e0416350d18232049401550cf806e0312861c46b0941427e84f8189053542fe0228206a13f3e2484f829ca1731a643604b8197020662855c4e309be2b5284fc60d099d41de01c8084a0cf051c16e4f9585063e52831c109053540c60a784a2a03305142514ffb8a123fec35f41b7845e06da7eec29b0506392a1f2c3e508d61b9c2674f8b86ba0d6c2664d2f8c960b1a1f2c46b099a12841f28f44974b0f940c684d09743006c0974b7796ee05825ccc13b0c963e2a5c9c189039d2e2e3a2819a97031d0c3c6481582ee1a6c40a819a96ef1cc43954905867e1e1c38a831502620a041704903838a1342392c70f0f2903b65d090310e4a430c5d281df0e4a418c5d084511726140c22b8b8b120a240c0768b7703063f9406180bb0e1609e41a590bf039e03940158109064a0c84356824281db0ccc07649cb8182) (ReplayFast.packedGroup 6 0x446a3f2c35506ee0e7465e857524021d4479b82cb09021f6c85a853f00061f948938c99193e325c01a848f0b52101c1b387930e1a1e7c1bf800707b612e42438c9ca24f0d541bb8cbd24020e7424087511e6e0b2c3ed90b50cde14fc0018035044e446e902911aa16b14fc2ba8c4d19ba326c3f28035044e334420383650f3a1d640fb8fb3855e32aa3edc6ef0aea1b94349853f073a3ecc66e8c9b006a089c3ed8fc29f671bc437285030aea17d47d9866f17b93ece37886e50aea17d42808c99193e123c2f68be0997b32ec2438505197931963028642987f47141268c3e987308a461c4c3d8e96169c90d4be38dfa41623edc7950e1e45923a8cc6306aa0e943ed875117c6316a5fec47d0d152f8e2808503240230f423f921918c2317c247843b17ad1d463ed8355074a000c37286ef0aea14fc01a9201187a2ff4630847b09023194345875117c52ff61a88501091e24dc49c83670f261c343d8918906fe1d2c02185f90bfe31ac9118c548fb70d541bb85750fb60f1a573c021002603123edcae718be0d541d286e50dde15d42828c6509061a2c3a884770fb62ff2573c35506ee15d43f2920118791f9690c83c68fb7123c630475198d619a4631455984ce0c9a272c36b01910d5627292350452150428084ff06aa48e41ae8fb3090211fc3f291e123d6332415690b486ab48048d284e5246a00b42a0800306aa44cc8f085f90fb631742ac874b0ea22b9c28545598b4e486c2ac8cc28fb71404281869f226647842fc8355240246942a0800318d245243a587db224d45262d385a92436317a899c35522661224664513389ca48d411485410006140428187cf0f2a1c3c893869f22f6332a893c4e5246a08a42a0800322f631a2664c5010a0647ba272ccc918ba449c8d284e50a460f6481b5127999209646654cc98a06140434f8c2198d2095c62c45598b620f6463944e58ab21f94272922d23a2000c2a0822718420ac48f08489090e32d46648ccb006a10748f5866f242530868e88c21206f31cc1248ca6984315643f284e5245a089c2a091d118ba013c0f39201234a00e4084809b00560d5c65a803503ee1d5c3cd8f77238a0ff46614559a3a2317402781cb0dde0a042ac82e1042915668e885588aef00dc07b80868ab33174900921f2349000e2ba85570ab615640018577246a474462e90370fca3084156922d23c2479c24483c6a06f155c2ad85590aee48d48e8800309ca48b47dfc2af194d3cce1268c7289cb474427245778ab615647998c5d0aee1f9400182ab245d3cce2ad85590aee1f9400185010a061a7c1558ca698430a9c0014577a42e0ef402f8003054a15642ad855703961b9428081c10dde13fc2818575184248b40b9869302ae15dc3378a6b23c21814799869f079a0dac53b84832292477a799c1cb0dde31741718fbf00360a7a610c5590ab6478c61091e11e6e0b2c62e8257245d30862ad855900062b9e15992308fcb1404281923a8aef0ac4001c5590ab6000c8f5451180764792285c22903ed139662e804f2301000e2ad85590a2248e437785750dca000c34591e10cd244cc37584ff24024694095850b23e2121490c91df0d9a47d425c8f3315ce1394610450b8cd2142c28990368a2315642ad800323c219a4285851308fe48f2001c5590ab6000c24092388007122424391f10762000c2ac855b0a16144c28891df057a48048d291e3006a42d4919841d045215dc2bc87930f2e48d407687b10fca05bc31885c9224e136425584648007156c2ac923f247248b41139201234a47ac2858513216a47c490c91f50912478491b87f50ff61ec43ac81f7000611a425c848523bd42d601a83b1216948fe2ad8559245a47ac337850b0a26120423f91e1247b47c481bc035206d48ee642869f18a948e6280850318c21a7c66252378a16144c8b352358a02140c619869f185148ce28584ff0a060d941fd84071f5647d2899c6130ab2156c37286ef0aea1a2c89991eaa463329c917c5010a061a7c62c522d8a02140c64a869f18ad46962808503234948ae160830ea06b187c01a9034a453026c12152278a02140c8d1522581ee020a911c03d0dd6071c08491dd0056026c1934f81808a3e02910c4a9096a28fa60bc48f182d487e0b7921d81ee404a90dc4ff0a0602741fc521989fe140c2138faa873b0e941ce8cba989330fc8e28c4899c7339c67186bb1965307e66984b919b12bb660f8aeca42f156c2ac91ea9fbf1c947ef52158d6e186a909c3b122361c941b252118bf21872907d1c518f5478e28085030ab615648f1520d804204ba60fc4db183d31ee12c824b18f5482e084812ea413040c1475207887647528b9c32d22e548163928366a4070ed43df42058ab601141118204a403096412a8cb0a2bb0ed48ae51ff82de020a8fec5b10e9540de1d89036a3f710c427e51f989b62b228fbc50109fe305c5ff84a706d62fa2799c47f0a0247dc25c91f917c60dac799812309b62b528fcc3bd074a30d48e58cc4a3ef140427f8bff182e0dac2538be2a1ef43dc3358669193543de66f866f19412f8e28084ff17d22f8c87b84db02462b228fac5010a06156c2ac8c5f0d3e330a8c4c5150a224622004c00908cd47ce29f83b5045216228f8c5010a06156c2ac91ef98b61a7c65a51ed843a16228f5c5010a06318c34f8cc6a3d3))) (q (q (ReplayFast.packedGroup 6 0x36402e531788de128298ad31507760e846a253159aa20e8c7804b7d970613645be53139de60ab47295311a0622992987c13502662ea236ad2bf0da94c2e985930d896212a449c530b92c6129c4a05309889a112c49953078c76449a982c099012e073a911d223134e112c4d25303889a269a980c5b5048534be1418d2ea5ff129c5a152fd8146073a97dc2b11e494be60ce80cca5ef070c17052f586ba0d5c245462d853218b2979c00f00320332978c14f0c1e0b92977c6f5096a137c28452eda13a3cf679e911ca5b71a6426e817925b52e1e26f84d9170d4ae630c86fd25713d9626d81791ec93e9e2718fa72215455e2da82408cf3191c09a91570cf14bae0268150a5d317042e18b8ca5cf113c53152c389da4b0a972c63f0d95178e2ef85e30dda0d743078fdb03ce0b928bbd177078d4b8e0fd813aa5c315842cf52df872a0f2296ec5250a56179a96dc1990e8b1d147f052a98266192495452d985c20b7c0a58212a4270c8c909832483631be427181b0a5af11b425052cb8dea075496552d587021272238c47107ba132a969c03d025d4b460f381eb05bd4b3e2da9228a59b1ba437186caa5970cec96541b183a214243e487c70e621cf40d8815ca597138c30c92b9a5721422964c5610b392e0618a833502ee2e02963c381257945962f09164a58b005c01280cca58711c48f8462d8dd21bb4236862d0c214b06250849d029a0e4295fc35d06b21272307c1eb06ba183c29b4295852a0b8236acf45094519ee2368fd48cef19ec36a8676a57b11b424e52bb81d2073a95cc7c90f8e20043eb86750dae3f8295bc09f04853dfe7bf90f8a56b1a640bc86bf25671d140cc4b07960e4472958c0c115314abe30c92aea1f71bd426f84b503b23fec36b90faa55f1bd425a92ad89be076495152ab89f61b3a4dbc44b136d4aa68ab867496c3114422b8b60a54f053c172522388ae488a952c1d10dea138c25a92a3960e4412950c16f07a14a7e37186ed0d154a76181868c9f4f3e9c284529b8dfa2d3294cc4ab16854a5e028844282c33dfc0b0529583860b92949c13313d14a460ea90538662414a947cc110896300a24bc647092d4a36099815ca4f349e43964f77806a3dda945c7ab02a14a2618c81cea50f192417986788c830db42aac6410aa94a1608881cea50713542165281896a1bf40b08f5d0ce949fe0a782e2a4fb00d40fb527b803602128cdc55d23353d667ac813aa4f31dec164527782f22e2c85c41ad88962cca0b1c4791ecd057e0b181ad02bd06c60d8819898332a3c2558c18a4eb2e4422889c8a4e726b422789a6a4e3015c10a526f861a022a936c81705c949ae02684a497ab17042e18bd489df13bc3645269831e0ca2933c05b0425499638d8072a4c717042e18b36a4c312d44c349eb93d6112c4f2525f896612d45f6525d89d211ac245525b896a2f8a92cc4790939495e1219255802200640445253809e013417251bf801e46fa920c01124814946084829ea49f1eac097524d89ea13e4065524b8cd63c92087c10f08e949263248678a48f0f0c0289192a48b1c6c3df427184e2179a921c09b0191490600c8084a47f0c9c875818b019948f601b80c8a4772ccc2e38b4ea47301441c8519fa33e0d9291bc6b91ab1485600c8242a427028c121517b8a7e484a8acc4af22b1272e27d89caa2cf14f48b345438a86485229dc53b22f5442e0ea910a974b1abc5d251d188ba47428c4c111231121c60ea88709883136c620450b8a82142a919c0f7219d06e61a181b8a46315341b0517d844645f218ac335062943a627890e8a0db13c483647cf869e1f3a822c7052089319e3a88c66a40714fc901522f807e109c827522388a22cb289ac5492269487e093808282ff07740bf521787c2038422150318cba40c2902c5610ac61bca8cbc567232d44e62a89138a3eb15447b049e98c920b1a4ecc9e913b211445ec49d7a3d2275a8f8c185099d27a622e844d13d10e3e02c838ea3df47bc1d783a31db147be6a283991a7547a622e845b089a27aa8f1c055039d2786229845d089a27828efc45d08b6114c4f251d188ae117c5e851a583ba03640e75189838e45b630482a090e3136c284486f90de21c429b514b8cc2452c25a8a7097f712a45fd516b8956258215ac283056945962ee8536a2931ba43b05133814a13141fb512f81360912893c6e30dd21b2288dc7010d152e4e27f8b9299ab07740608fb8997b077c1a54c9d8c721a42620c179188131f60ea8198988307540cd4bfb8dfa43d256fccd5238a31f23f2c4ff158a138c5f54585891216123edc7db0a0213fc27084db17f51f6e28084ff159e135c56f458586aa0d4400184ff0a060e7465e853f240212043f28585189a337466b8c8b006a17fc3ed874b0f260d941fd84071f5633423edc5a70b52486c66845858fca12049008cbd0a7e0d541ce85851882312c2ff8103091e00d48b645858fca15d42408355197a0ddc1e3858506aa0e743a887db23ce327285ac48f0bfe040c8b54c9d8a7e00d41b387930f3a1ec439091e9186a30ac61cc48f2251161629f8355073a1d4464e84b50fb6479c2c287e10f3600d41b345858a7e000c89785850bda30e264ec15306aa1d441bb8575243a0f323f2c48106aa0e749008cbd0ea20ddc79b82cb0fb642d43f2853f0006310c01a82270cde) (ReplayFast.packedGroup 6 0x14da3fcc26724cd1ed63da87f8a80f01441e08088a80b0274064540383524332a00c25f04fd4ffe0279196a7fb027401540f581324c147b580f501094bde04b809d0ec14576085802a851b17fc146514f80ea3fb286cc5a907b542fe2ad80450f2645747a390be979b4bdc86c8451179918be8ab914f0ec1188e311862f22c9460e32986f28fef075c03187f68ae3029c8c1405b80b615c29fdc5930b1a14da794cf29042d4fe64ce8065141d4fde51c8063137d15c62b88390a7eb01a40338976a7e7196425153f18a46146c2d053ef8c120a729f6cbeb06f2303a9f5c37915b9181e30586070de527562b382148f5f29844ea8063163d1e5e3d78796a7d3180c30086f2a7cf074c19e80af033511c63538470a7cb16642fa53e3823604a406f504b81aa412a64dcc9b039d4f86327864d0a6d4f7e384830919790c161828142a7bb194434553db8ca24f661c08f390392111a9ebc5992341125e09a84af092d4f2e07385e5279611129eac5910b2e033a9e9c38121c138f601183f680e738f41568e9080e31944251400180e6000403853d18ada1bca9e7c57d16094f360f38274a7973f8c13a53c986b60d5c21653c780aa11029e2c087009601442234055872601543b053c380a2021a9e0c1d3067a02bc93b53bf8b6e0fc29dec30719794eee27c86d0a7731ba436f85f4a76f163c2ca80cea4db053c8188f6724ce49b29dac4f9276718fc36853b18c62446a9d7c5930b1a033a9b0c585195d3a062b283c30b3d39ce7398e7b07323a02138c5b504e14b5e32a92d6852b195c14a529385e64a4a95ec655257944d601791348a1700b428552c38d4e4b0a33dc6550cf549fe32e927ea4cf15c493350e98d5643a290fc12d243d3d2e1ac8f4a8dbb0d0c36e43e59f160f92935c05124d54bfe97f9360a75b3a3410e8de0a7572f9c26d8ac6a753089c10c8dfc9b0b106c2008d84a67308646fa4db9a672300a6cfcdb90826367a9d3d3a70826106c6c153a79cfa10546c553a58dfa142273ac4011ce94ce625a8a74a2d7004c00d808890ef4ce48b58876a67312d4254886ea09f35c499c4ee78852413a6cfc4010836367a6b8c2571ae138e671c8dc89b7336e420184151dcd36e66d483fd1b7135c612c824d1ae14e8e2f6933aa74337c410e8ed0a73f2c9c22a8b1ea5e34bc47b3539d88b6114c2268bf4a737005400e8088a7333a7c6f59162a72f15842f35395870240c26f5cec5043a37aa9c9c399075a3ac2891d1230c414e46027936e899f070c26751638a9a00d48b1538f84aa09246b1821d1af54e36769821d1be506b60d68b2d88aa2cb29c0d37b07560ee468f535ba6b24d6a701d0892701355e6ab82290436380a2b5c56b04214e2e6f5821b1a594a6694c8a210952286a94cc4b5253109c62b58270a71309546be5387a70e089410c8d02a70f349c10d8de6a70b362c1258e12a707354410e8cfca6ab09649aa41ad835a2cea596c44f16594e06719824b1b854dfe20d84011b654df69be8e05043635729bec229043a340a9bdcd2107763a329bccb21089e2c9a9bbd2e714d14cce9998bd0a29b02548a64d6384aa09246b153759b26092c70b4ceb849233aa6abccff043a355a9b9c21b1ad54dc60f28ff09bcb33cc125936899e733a410e8cf2965f2cbc2558a169a03214c25588ba99f3379467c82270432340267cccf91a4937961128229043637929b7c56b04254db62b5826f042533e610e8cf89a2b17e42fd8d149b9b379c1268dcca6a7086c9a9536b8bf6187a9b4cd0d043a33da9b3c5f90c3d4d969b28d31043a33ea9b2c21b045237ba9a7c21b269d4d8e690821b1bc14d8659484a916454bfe25892fea5cb1ba437192e4a6bf17747cd931ca6bb112c5ed4ea19d422f4a9adcb29096a28529acc4b1096628823f7c1fb0fdd388e2c185811805374e114821b1ba534267118d09075a3432711c3bb1c454d5e9ab8d31075a34a29abc3bb075e3a8a9aac24d19d538e61258e38a32b465467a5353808a3e0a844c24d21114d3e022934ea6a33c841dd8d52a69f151c7c1c02d1f0607da932c13f02e51efe3df802f24c94d361248ec6a64b07ac992534b8a8e07da9a4c5451f6934161268d04a68f093470653458b6a179a9a1cd8b08063a129a0cec704b2364a99fc2591d2939ce1d683a11ce54cf63c5876d04c54cee12c8d96a67336641258e1ca66f005401180cc98fb05e426d8c7ca66b10ec49a5333889e2f3298dc4a314c9388e1d78e228eff0b243bf82608fb31f642f752b38c661a3a771c3dd08853aee0de81c901f93a8625a8a609d373a8420883ff1d353a8675d83fd1d411de61ac8357079112f634c817909ba12f2211d2b30d81107e98d928e856b1de415a440d89d61b22205c40b1dc61034211841f1dcd4cc64e1844d137d3cf6024820690331bd425a881883630be425a81b0862f3cf418b477f8eda1dfa997c6d514c94b6e19d92daa64b4c9401552f7a1b227844ea438b85224bdc1924085806e021202ec38b00b94cb622689eea58f1bb4963916493e3054c4f8532b8216122a994c38500b945060079140a64f17ec90450878dd21b8c8435309a61224d42298946a5cf116c9734b0789c62c1a992c6f1021a4a12991c93f096621da990c1d92501306660c84b509522a0a98fc56907294c7606e8442a63711542278bf6a633)) (q (ReplayFast.packedGroup 6 0x153493e4785a9c6231a154c2a905820b0c29a8e01118e18e445441ff86ba37e42a6828d03fe49f23b9c3570ee60b0416185351be91dce1ab877106ba3ba414687730f0a0bf23b8c357003e089c89293388553007c1ab82a929be37dc29a82c11e2e1dc4892ceef232e38841268ef09e2f007c1ae8f17232e38b41268f188ee315242fd87709bef449415485fb043237da3b8c771051937de1ab933906b237dc0f783991e9d449615485fb118e538c99a8549224a49f299ac35706b20d6c76c8ee11bea40a4a549334a9c70b9c14081f9058622b4a70c65305bd537e30982e70aea1a4411388c6a9bb060c1904e7f86b239fc46a8017072e007c0b780889e030e641d68f00840f01242ae820705820b0c79b8e529cff0e6473f50f186ae0d6c486d0f1121a3b842078da2a9b7009491954d9908240a27b2c6f91ec92436203890ca9af532c13f5335887622e26a4c8410485351637c8fa6921b10846d948d586ae0d648f788d491e30d5c1ad843091ab23c43bc8d49121a14d46a293350a3e1de4293859f0b42351445980250a5a535c185886700c620ec13d88d5048607ec6e8824d1bfd4cd699a88b31bfb086c6fe5335845222ca6a2c779116635149c14d498ef222cca6c94db1a8a089c6a84d4586b635241ac8d450ef2147c293859f29964cd2a6dc8f105fe3482a6cc8f105fe535e3bc94d711660d641ad8e831cfe4d8c81494a92669535e11288b2a9ab136467248f18ef223c40f688b2a48b491403754d38dce1b7c34752b38e024aca79ec55d1e79534637386ca923b247487e8964a5970bb496554cf86b20d6c98e54cd8b320f1a0dbc333036d532e1ac835b2941532617a82f9118d531e1ab835b298b13d4216484184ee2102a61c7310f924e92a60c1ed119547ee25a84ab12b252b44a9495786ae0d6c8fd4841908209e4a548956a6e708a49b9511d8b824472423c1bb0695210613c88472952113c42046bba6fa355c35d9364a96714c428f835706ba52cc24554bf9ffe1de2a5ec1df1fe152ee0148357002e0d742458639025d255e228845f12ad52e644590fd112d0c5e19a831699d733ac67754b7895621428c3c35b06ba461a44cc4e309b22262a5ac0b1033552ce0958642a9630d641ae94af828a127aa56c651257d52ae1ab8359288a0f1aa54c5e506b20d6c0738448a94f06fc13a54a582de1a42a51ce371d9a093470c4e378492095c71b54a18bb21102a4fc1851f151b4e07386d2a6db0c0c32982e105be072c0a5936d0de5282e57782fb1415527650784b315f5526e25884b514711e5e3cb8460a9330c0480d5497860249faa4ac44f1641524e2b6865122750f9627483e4a92312d409982f321f14aee98292ba83630cec0d852f1870e1974978528985620abc76442d785ae4a22a47d483143d0c5e37c84e3062d51062229440a2a7146c8a9548d88a22ceaa45d2a7022b04547b354898292519a98bc651262d521e37686e30d250fb607083eca90b115c4e4524ba4963c82a2bc70928ad520e5a682f91609520655084b513f151fe50b84b5166951f6328865d061d45fe382917ea8f7090c11f94798b720c92a3bc56d0ca20e52a39c41328e551d61ca852307f151ce2008ee4a8e312d450f43f581ba035c1fa49b796c226da1f6c3ed0ec145462a69150a8df114453e4161895e04d40b084969eff12a417d81351efe125aa36c5d9263d51ae3288692a8d30374a0654678ca21282a32c69f0791518ea1493dc9f8b3f142f752a78cba4a9a7efc3b51fbe480aa30c38128155106a20869ea8bf164c9f053bf814e16ec12144c389864efa182c65306091b0e19d86190d85066e0bb8335033549de26e9276a83b1c24a0e52ab8e0a4aaa317c23f01c218baa2ec5250a3a1682854c501215111ce30482a28313062423984cca37b09b4109505f81ba417c1c08ebb0792109c98e515d807245728ddd1bd2375516e3528fc6a8b308441078523242950963849424a5fb08fc04f92fca8af0c0c3298692a8ab148c29582a125b13bee77d8dcb082636aaa29d45301da0bec57e545385ea0be459a486b90d621a401554518832105c6d4428d82060a3277dc41508363beaa27c6ed27220b8aa26cea307423a62945d28b039d512e1248d7ca873104ca1c537f8836104c6d14f1588063c52786d37f1b86100c78654498b86171c61154478a46146c2ce54458a4e147c2ce54438a5214842ce53cd83d24f32a20cf671e8150fe818926724fd4a160a39285287b194c170429385260b72a1dc5510aca0efc2d05439882a10446e3543786d62992a1ac5010a060efca0a4ce1a356122a656ccad04ae3382951c6f9254550ce2fc8468a863109c01f80c68f131c2c2fa42b5856a1e22a17c4e303aa3feaa16c651093950ae184834aa85318d43128536a82b15941c6418d831a50529fec03727f9509e23584cc97172e2c35f5425860632f2a11c6a70a6e0fa4268542187025042a0fc18f0d5e0c92a0ec30d1fcd506e2b2913aa833194479c53d98dc61b849ec54178dc61102a0ac18900554af623592bd21de127c373865903863d1429b83ef09a5504e2ec92e0a293070c0e4914909a5504624f849d03921bb42234e3d9c7a14daa07c44108861bb40e484a49207110422186e9120542460c790908d4f1a9c3558536a81b17643b0540b81ba111aa04c5630caa) (ReplayFast.packedGroup 6 0x10246de848f1b5d10862478d9c87af0d5c1ac835b06ba0f5a203c421080e14d22d7c35706b20d74775848f1db914d61ac835b06ba36b42478db084f709eca5694b10a6a1dc4014801f004a005c42b85af10d5215e42b84b509ee214242bc4f7113d1dc61ac92bf06b60d7424f81c30dce134c0c9877112ad1dce25a89408ee352c4014801f004a005c3b884f510d51dc6a5684f50b5f12d44a7453584f60d6495f86ed06b60d7424f81c9089252c4a568535096a112c4ac4535889621b21edc5d30ee10d3625994b1295a12c443c427b84f60f6c4b2427b869a258c13d889701220a04298851f0a5a149c47889490a6a049c25a886e8a6b1acc4b185310a3e0d5c1ad88fb0c860cec30c8d7f1d4e102475e43db869a258c298851f0a5a149c27a930b129212d41ed886e869b198413d8029002e1c24a0e834d12ca1be429a81bb06960c24097453584f6225c330834d12ca210446d809105021354012852d04860cf41908d7125da249a1a6c4f507aa23fa13dc09105020094296827b025623ec420942512220a0c493818304860c8213dc5310a3e14b429385ae812314c428f852d0a4e0d34048827b112e14d42d7c963096a048c437453589ee252409585310052007c1ab852706b6210446d942512220a7c10b88bd03f6375c6ec84091ac914361a58687078d124624884f709f22542248c89309ea228a13dc09104f61244014801f004a005ca5b84f7095621aa248c1230952507444f427b8122143425484ab04f6048c43c427b81221244286812b04f6507442d427b825614c4014827b284a0a7a13dc2b3090e09ea286c4a90956227ca0e885088d30d641ad835d1e12123c77e4091812212a423444918a6a23ac204885688d302441a685310a3e14b4293930d096a21bc1ed88f112910f6e22b8779108502461a684d506b60d743b9809112ba075484884eb124e2e044b240918ee6024447580250a5a0d741ed848f049221041218d7487b700942968359049235246b9409184aa02421ebcedf091e3b5a048c4a706b20d7429a809110ae00cc20483630f261e643cf87b10faa0f6c1eb850d0a2a16b42d7846908763aaa234c1d509aa123c2488469194a04040cc873b090e1d3475a86f90c35215e1ab835906ba3a742478e988ee71dcc0bc834d10ad1de6040877891d70d641ae8d8f091e364242bc1d506b20d6c42088ff0956129c475887911c62564a6781e30686215c0698bc7282e0d2a5e3c2e70602434c48c48eba83a21b4475886691ff14c428f852d0a4e258c4a9941d10de12cc49c88eba99e52fa3b9c8f10ee5215e424941d104d1e164af827d10851dce1a683d48a6b0d641ad835d1d52123c75b43d587aa14d4225941d129d14d6014801f004a005c225886a87ab12ac2258948869b0d641ad835d257e127ca5694b10c8a1b8437386ed0262070c0de81c909a611241a68535058e1e041ea887912ce25643b9889f03a205e43bbc1b91082238a3b9d4ad06b20d7424f81c906b64afc376844912b213dc225894e87ab0d641ae90fd29624afc370849f037a0d340e4835b0dda11240e186e709a614c4014801f004a005c25a887310da1dcc42884f7025621ac243829f07aa216a3b9d4b1096a0d641ae849f03920d6c95f86ed089221b40e186e709a621cc32281310a6a0b1c3c081d502f206e43b8c84110ad0f561ea8e590566391a29ac35906ba52c4a5690fd10be12d448c434d85ce0d2a154c6530d1d09ee1ac835d1cb6123c72b420784aa09246bb41ff84f6021a024c1c70de50036006804903fe2354173861306b20d7415e816f10b61bf40ec92a922b223ac87e88fa83ff184c0f982ab03ea1dca024c049054e01240ff835706b63b84776835d1dd21dc41ac8ed9003e149c5e387b70e2e1ddc103828d1bea0b04420821683ff0034330828111aa14c428f80250a5a0d741a686430f0a07fc12a824911fe0aa414785351c590aa6012852d06b638a415490d7048923fe1ad835d1b760a3c6d94785801a1984298851f0c860a0476188d5004a14b412a82491b7e38bc29ac0f7048a435c802434d91aa009409581ff04aa0d349198dbe869b04ac15488d5003e0d74147921f01ee36ea154c8d5004a0d6c9198db2851f00d42a682a883ff00d42a6835b06ba3afc29a8eb880930d5c1a6400d86ae07fc6fc800d00920a3c1a6ce770a9a00d43c2428f91aa0af407694ad0c6223ec0b789092976216ca4f94d511fd012697a800d86ba121c7008df911aa0094296834d06ae149c1ac835b001a3b647708ee91de6040c2a5861d0fea3eec146828f05820c447fb82451bea38842ae91fc801b153401a835d1c0237e446a80250a5a0d341ab852706b20d6c0248ed91dc23ba477981030c3a1fd43fd8fbb051a0a3c16083111fee09146fa800d1c4101261ae8e0103fe39fc1b387930f3a3eec0244e018bfe17ec78d40499bf22354012852d069a149c1ac835b06ba3d3c7878f1b1e0a040c146828f05820c447fb82451c0238d4006c049012a00326fcc1f3055607d415687728f0b0d5c1ad835d1cee3a1c74182a91d151dce1ab835b06ba3a7c75f8ec91d72121c29acec3055310148ba8bc683ff0a9c17381ff29b24ea442080250a5a090c46a8e0301ee3ffc13f81e30be60d2a0ffc77305022354154878503fe14d446390292002099c90e8e029bef)))) (q (q (q (ReplayFast.packedGroup 6 0x1354a61815a82bf057c006835906b6149c419931d11ee112c28f452788ae147ea6388f482bf0034a63815f0052007c012801710d6143622b844b104e533c436415f854a0034014801702be13e4097415f8122235402f82f906ae0d74245861302be1cd44028bfa89230be4234c73102b9065e9aa9194801b065c00694c112110f5e1eb94c9115110f60578be287af0d3443c82f710b50d3617a82fb01d906e6062904e832f003400b8197005206e4097420783b24bba0dcc00d037200942968841048614c428f800d0c8602441ab835d091606a49ba41b9812214c401480250a5a2104121833906660cf44778887030643ac0ef83210dbe1bac14f8cbd059a43b4103801f01e2535c95d4197832e05bc0cb8123001a0d5c1ad81b9069a536c218434d812200941ab801706b603346cf88f5129e224c965890e8373078c420902902861b841a5419781222352006c00d07ae065c0dc834d1166533c22688b8869b22cc22e882c837302440128357002e0d6c46a94b3010213dc064890d116d065e0068197108240a49de83070e16511404893ac832f02444209029277a1c2ca2293a881631c2c65e400d801a06e41fd819306ae0d6c9628d9e801b02c4048800d0372138c37c81d50a121f143c3835b06ba065c420834d11ae252c848909d12450d3621e89670122138c37c81d50a121f24398835906ba11a40ae8ce502660d32234c2fb118110f604884e30df2075428487c70e7a0d641ad835d212213a47c584cb02ea06ec0e186e70dbe06642528335124e0d2c1738ce4832f05e434c809109c61be40ea85090f8e1f5c19e8fa704b21b02058c091001a06e427186f903aa14243e3873d016210f44398179067a024437c81d5032e3e9a21ec35b06ba42444318421866a40920cbc0ab003e005c014802511e221aa058c09109c61be40ea85090f8e1cf41ad835d0842209ca5a80b110c642444398179032d10861ac835b08964c7443641b9837204ac42841b9837204ac44f41b983b2003437c809106b20d6c1ae81b90e5a1cc43dc87c90a1213540958421113242447c584cb1206223c0e186e7112a0cfc252843d092e225a0dcc35906ba11a487e84910256024444b8135037243e2248c2fb02562202234c46905f60bcc456446983b20244095815d0266222a0dcc05f11a90036006812b114500361ad835d001a05e40bb8969212224c2006c09110fa07644b786fd001a135428487c510fa06e40ec84691082239a234c3430e2a034c06a850c801b003497a41b986b20d7409a8133123900360488613001a21f44b781d90dfa06e4248949f12d211a428484d727922542248c193012200941ab835b09ee124446a8f79121906e6006896f0dfa21f40ec86130122228c0dc84d50a1211a63e4880108d106e642088e703722014234c46905f6232a0dcc6fd03b202441ac835b06ba1f3443889691f16132c481817503861b9c4ad81b9094a04d44b244698dfa02441ac835d0cea2fec324891c88430d641ae86470c9252e2203c6df06950f6e2e987d287af009429688410486024446a80252466380a006c487025600321a6c95d21fa2452006c09106b60d7400682bb1cba3924271889906664244447409180520d5c00b835906ba02441a692bf093e52c437081bd09160f5c8ec812e87af02441a694ad025652cc1a6835906ba43f42988029053e435c1eb82e729790f5e1ac835d069a127c04892bf29621bb41ad81c90892108437384cb02621914a5690fd07ae21e448c896701da24b40ec817b05060b1c3bb878087af0d641ae834d093e024495f94b10dda0d6c0e4844908421b9c26581310c8a43f425a86fd10be21cc42d886306821a7414189e90efa0f6c3a7434d880e0f5c1a680910a62147c1ab835d095211a444f848b024e03b4321918712ce0cdc63e873f0efa078c42088e3118e149c48c83011fe1149e17492e28a1b2134a67895a88d350741a6440787ae0d34048835706b60d7444b848b0c26049c47d81d5080e18c44b284e30df20cec95a895d2122249c8ee8b8120020a0c4884407869a4c2c13dc35706b20f24a558081299609ea1ebc123069b02441ab835d09160f5c1a6850d080e11a2286c3d7069a02441ae8357091614c428f852d0a4e21bc25a8963080f52ec0ef870906ae0d6428643d78a62147c2968527094e12cc437434d927212ac4334091869a0f5c04884070956129c4334407869a0244a0e930a8123101c0488779004a005c0648025002e13dc0624407880e0d341eb84ab10ea52fca67844f0841101e1a683d7080e103c234c4a9095621e2210d1fb10d9103e1ab83592999101e1ab8359299a1de41a683d7080e12a4a65840988a22562203c34d07ae12a4424434d869a0d5c1ac83c9080e02440128f78880f101c0c994b1295a215a203c359012200941ab834d24660f221a6c34d296252b43b9886687af0d641ad83d701d61e1498e844f12a50f5e1eb8091004a005c06243d78352024213dc84308a2254a048c27b07ae02421eac3b71db50246478827b091a0244014801f004a005c25484ab094e253c4358933080e18c42048599129a117c41e94cf07aa251a204c35706b252941e64407850240044878407024613f2203c35b06ba42444918283024e23d21ebc35706b20d74204840707ae103c2108da088130d641ae85af08d2) (ReplayFast.packedGroup 6 0xcdc446481d91da0cc444247d18fa223b419989068fa30ce4195892e8f1b07ac0f392a70a66148429785292036538443b4237828a01c2049c09304f208da39bc7030be91cbe38393e48e2b18e415f42378e2a1cdc049823708be1cba39fc36b078d1cde0498715046e211422889548e5f113c41f471584ee024a30bcde7043a3a522d6c4fb20b90c560f481968627019c034882485bb079c145d37319e50a266b3821b19d908de07385e5279908d626a905c83fb08746cb419586d638520acc5991e91040e76782ad1c95024e452810310aa0b7446781950126234441182ef0626056418485ac82b3040c0ca801d03ce07a400a81fd1b9e086c6838159010507f60f781f11046024c468819505ba233c11b8235049a0c5430b828b051207f230bc1eb1c9d0c560818855032a00740f3801502b220bc041806319f50c4e0f581e703d238ec70583131bb90b7616e82ff0b590b760f581e705be0b74182c6e1033306f41a5410383d6079c0819499119d040e0f181950206024c4688199061a0c14466904502422394441869b02ee0c5441786170e86204c38a832d11bd0c5604988d1060a233482288e503320c3409088830e5e0c54290802303ce14a40f4827d114a237c2e09387246602049c288d30b3e0b0c2c08e048e5f024c4688305119a04844418177208a239434d819502061e343c387431016185c417827d11be1c5637b85c10d79185e057910a833306640f188a511c207a4178832d11be510c2bf8e11049a3a52196c70b06950c4e11b823505160a240f881ef03f9066618385ac832b024c4688199032a0bfc467830911c21924452830710aa0b9c081809311a2079c0f4832d04fa237ca2186fb0afe19cc3ff877b25260c4c6e98d0d01ee4e3a196c19505fe233c183885502660c244708649114a0b9c081882f03ae018c9404195812623440f5832d119a0afc31f88e5066a0652196c09311a20cb41978883297a23920ccc32b1199040e081809311a2066446683310329185612b8d0e8333040c049832b11a1040e2d68103032b04ac4414159914a23840f381e90329040e30981eb03ce07a40cc88e10206215430a88cd057e0b9c17f88a5119e04cc0ac819584fa237ca21857f26ca386c12580f71b2d0566452885503a220bc03181590e5e1ccc39e8729032918560818193004e0054152812e8207040c47290450b5b2334182c1ed1149066608188e50332135426d88dd0d461e420ccc10311ca075430985ad119a024c468817703ce066439f877d0c2a0c341829111119e194446c82b11a5d18560c98027002a04ba2d6c1eb06120afa081c193012623440f58027003a008c0f380150206185442a81d1025e0c24a7088cf09c610843a188130b5a237c13e88a5105e031404182ef015e018c6764615a83a040a2d6c6f72239040e30988e10c322334081812710a9040e45288e105f607ac39b82be8127208c0f581e703d20094a6e88dd110605e43e8882711ca0c8419184dd0d3206ec0e186e70dbe0b941a588cf05ce0c24183834111c2215445286f50c92074409988330c2a185c41d81990e7e1cec398877d0f7a1c543a6815925263c9c40e903d012616b4030810303f920ee0f581e929ba220c413833d11c920ce0f581e929ba220c3e8832103760c8c36f834b060e215441388e50612238401288dd067a074437a882d89ba4ad23e8c1eb03d253748108321064606ec0e281c70dbe0d2c47287d11106233419d85330a42079c00a924f02de507432188a51be6086c69a47d1919a009c00a861911c20c340974025831e009239bc7370fa20754184830711c2206442a473783aa1cdc17f8309060e233c4708855026612d40ae482783d607a481048058bbe09d208fc00d03c2047c84c910f016e03f23e9c4b525711e1617f8cbc8ef308bc2e6904d0bdd1dde0e884e317011dce37386e1108e0c923b8c6fd249111a609984688e9f2fdc227928e8e9315341d793528d83003431886e727aa446a34ec325064216e491445d39486170452345af8ab615048f645358076021a298d1ef01230eac048452d801a1aa435693fa8a4f22bc41b8067123d143668a8d1b0bfe3532048c3b9073e34da012c1eb03d21abc194401789c61b02006c84101222354012852d0486380c00b800d01ee3ffa006c30d0019005e04880170a133dc4747440f8e0e4512204c063003f341469340178812024400f8017081e021c46a440f8a12103c0064509908209fa204c2e7001a0f5e384835d83ca0d2a1adc70919790d6632982e286af1be4284427b81a61d249f34029805e4912006c029001a21242048029001a212422f94cb12d50036014800d06b20d6c98e89590896531c4a7415f83da03b2014c15f005252c413d80292962057c49c835b08ba113422d884312a651a44af4029801a00a4048850d11aa0d641ae849f02624afc322805f001a07641ab86130c7e0f5c940450d82be14344af800d298e11544a4450d82be0034a6394cb1292112c4a9415f82be0034286845d08a6531c41e450d82be00340488025002e1434a5594cb298e0324878883d08a2251a286c83b08a2117c49a94cb1279057e006815f06b20d6c3bc931d298e4c220afc00d02be00a6014801f004a005c28694c710d5147e37e887082bf00340af863f026a0d5e0ec809106ae0d7446a848b00be)) (q (ReplayFast.packedGroup 6 0x79c0f4875b0c2a07ec11782308c2b0cac30a881da77a0a1447446158656024c117801d03d20054041881d0f0a21740318614903b024c06982e7068607ac0f3830f11fa03b442c92a702f6075c03188f9095e04d45bb475b832a124400e8015283a1c54a1280830eb60cac474475b812608bc195875b10b112460f581e9004a4084248892b0e2a2072248c1eb03d20094810849110c200940dc8703032a07ac0f49021277a207619788ae892307ac0f48025204220dc0dc881d121607ac0f480252042079c9538925026a1c0c0ca84910f0a23b2248c4b503ae024c069819503d607a4012902106861244393872b09f205d40ef81ab115e02ac03180ee903b054c0f581e9004a408441b8093003a0054457808300c607ec14347ef832a2314a1288aa8eff0bcc23487c885bb08bc16e475b8126079c0f481fb00c633da21ec4f5215906e6a008092832b06540f48023002a092412681b903d607a40129021106506560ca81eb03d200948108023002a10f406288451ae235f221ec1eb03d20094810809304fa07944948ff10dfe22bc21e881d208a1c5417f88611256242c25a87ee887b024c0f381e91b9e07ec3bf42c583d20b120cac75b066210f4012827d03ca3fc40ca877f83d2079c6e785210a521dfc0f68829043a1f464748e1b0e2a16723bfc027002a22ac14282ff025d06560f4833103d6381c0f38dcf012607ec14188c308b611544589151032a22d23adc43d03d607a40129021012609f444d85cd0eb62074822871526e20bfc427889d05ce21fc44481fb026619243bf475b812609f40f381e91b9e21fc0fd8829111110f60f48023002a03146b8883d05bb07a49c442c58a4e07d668380f7209d009616e875b03ea024c0f381e9004a0b142e08833107607ec21e42c5804a0b7404981e703d2232449781fb045e373c118c2571ba9009616e875b0126079c0f48025119207ec410809305ba07d413e875b004a23240fd81eb03d2537445081e7066e358c48380f70e2a0a1ca21937d04a2374a012c1eb03d20c8c34b94dd004a0b0404985cd03ce1bdc2e082c5046210f61248dd4858b024c1a181eb03ce37c472781fb058a22fc43f874d09ba202c85c42dd81261d6c2e681eb03ce07a416e802529ba208c48988891156246c26e833d0dee17046f8821d08790b763ad81f50fa2246c16e85c1106508ce0f581e7046520a629081e70a5207a46e7821d0432386c4178e0a8fa307d413e809303ce07a441c88c9125e08bc3e8904f1b9e149c41447d1907224bc3e883310256228241cc1f50eb6170441987d1067a0ccc095888c9067024c0f381e9209e37c470e80f7045e34cc10d88ae8eb707d413e809303d2230c4b6875b03f6245c4118929045e0ccc293904f1053086407b8832904707ac0f381e906460c8437392948eb707ac0f381e90eb624a4a6e889b067a20866e7824d1be11d6e04981e703d208bc1998dce8e270ccc1178e1c8b1707ec48b443d9f8a42e2211c1df216107d6049825f03ea09fa119c30329c107d60fa870b003a005411983150106078c0b7834a862b07a4683824d1a650a160f581e7293108ce0fa870b0126007400a82330fa2049c04182850f0a0a1c16e81fb1076232216ec91b0666242a143c1e703d2092467b4285804607a400a80c5107e33ac19988448467024c0f5802303ce07a400a94dd06460c8406286e70386358c1728231119207ec48d4231812620ec19e81fb111107d60f581e903ea212c118833d066620a2118c82b012607ac01181e9002a149c117904f106e537406241f585ba1c2c0f581e9062a232441d823110a607d41528715118a12d422b88b5046622bc01294dd117e10f443f4233872e024c0f4822f22a206520fac3150e16232441d823110a61be40ed82dd072e17a404981eb03ce07a445382330cc2166414288af045e373c7038e1b050607d48be875b0b150a1641d81eb004607a400a802529ba0c8c19088bf018a21fc34b817509ba35c42114233914e2324049853303d614840f488c50c8606c430c887f1c3e537411788ae8463232441080930a6607ac29081e703d2078ca0e8127069623144538643060218644558e511be6387c1008203005a07d41428287046608c438943158e1607ac0f4806310460c5443d8127120e1f4419b94dd1141208e04981eb004607a400a904f018a5374293822f10c2049c197452783ce07a410d8dce865f07b44764315867a0ce41998315110a049c427431583d607a4a6e87d1277a2182189c1e703d2092412b821b1ba90b7642083150626024c0f5802303ce07a400a82dd018a53742938333045e373c10d845d11610b7642083150626005400e80870a4214a419788b100c62194a0e85a105ba208a197c841062a1174189c015003a021c2908529105620e4189941d024e16841978822862b210400a801d010e008c42180c50629211644680af106d210e0f581e929ba005400e80871086247c22e88369087024c0f48333045e341a420c84b08ba250a41fc84b004607a400a80c5114202bc675483d83d2413a41dc1eb03d20cf419988af29ba21fa197c1eb03d220c4197833b105320dca6e88289067148429488231a3a20be181859c904f078c7f84825a7524eb2411c1e726c90b760f381e905b91c560f583090e290b7616e8de5049e374a40ec81d0656) (ReplayFast.packedGroup 6 0x13fc64691a719b11bc66578c67043a234c2a088cf196632bc2a08c6711a6087446783ff0de21b9437785031962201c651836b0bea1a2c655866917b9201e35b83ff07f6201c65548cf89aa233c37586e509aa1b341ff86f109fe23641b5842708fe17d412b8c1f2201236646c825719cd23661ff83fb0566235446bc257197d23567bb90951bed234e45d88d3195e0ffc1b583fb0dca140437792010d163134532866902de048c8fb91f9077a309a469d20118a122ee90088ba91a315f42c08aa0919f1ae467148cda44e331a45fcdf70a9a42547bb4469995e4d8423492028a9315248198f7691770ffc26a8435187e313a45bcc89091e3212457c6b711531ae465848a5844a01ba3edc7db241e096460f47db989e312c12684b91891141e45d8cde87ff0ffc26a86eb0dca13fc45788a9116e1f6c46688cf114a22fc36481d90c2618c45ff850705f2456245fc3ff1152233c45284db117d233e45488b709aa46ba466d1b11401232e65582b319bd22b666884b919ad22a645683ff09fe22a446348ad825622a40f688ac915f048c45748c7966e136459848c18032021a457c8af07fe135445b86eb1102229445fc1ed153522be27f83ff09b6064c45784d50dd6220445281ed166122f626a91b291770ab464548b99976322c66b828f19a122de1ff84ff116722bc56b84d915a122be26d84e3180122b61ff84ff170e2e32455c50519a122a637586e509aa1b3a452c3ff09fe473a451c50109fe12e460b44198bf217ec65c91b719050ffe20c841707fe334a20cc4ff0a063eac20b8419189d228627a86312019204637686e30bc21774313c6270d1d1dce6b18dcf049635a200bc6f7067a170400b438b85fe1dcc1c582e10dbe06622f5c6f91fae204440588010e9a17ac338489f8e120664a1e4637806e2d62313c6370c4e14da44ec70b0c0d226e93390309133226453f84a914f5226625591d2912f13d4089471181c2039441a441d8a9a40d21b4c549083a1adc38883688cab19540a4849e912b153c3438c64900f19a41d883610f321e543ea870f100d224e235839289df1a8c277488f8ca21a3a446d2a70729222e235849e911308bc99e909c910f01648f148858b2e164429b488389ba4f02440c705235921fe1fb85b70d9d21f60fc8ff50ace4d8215ac2b51f2913ce38284f290f7039401548798d821e4243bc4f50da121d626c8b2490e7499c222805a8cab12748188655053d21be6a983af1de1047e04c92f8822f045c08f486d817203f2435c56927a11e963d2919a90cf0ce47f0400d801a517a431c00d28c52186006915c90bf0034a14485d801a4ff242dc00d28451a9e00686a690af003495e4855801a50220c6c00d0319214600693e2909f0034859484d801a4eba425c00d27c1212600690928c4700343114847801a4eda422c00d27f5210e006926490830034992483f801a4b1a41ec00d22c905fe006817e907700348864839801a443a41bc00d180920d600690d08e8f00343a34833801a3e62418c00d1fb520be0068f908fe300343f8482b801a4072407c00d101d20a60068fc0819f00340674823801a3d0a09fc00d027d20760068f44805700340154537801a14da40cc1ed0ffb488407647ef801a3d8c2dc94288fa30f7424847858ca218e434741598e0e05623adc75b127e12a449b475b8962129c4b0471584fa167a30ac5450ff9162e6e993688a6703dc21b452f8b3219448d045299ace08746c4428783aa0a1a293c1d51a8911c6384936c88d3087c85f440d8d4610321f6c9e117990cbe0a0914e862b1c24a154313813a50c2149c14705250b762748470858b17741f640df801a097c04980de850f1be458342858df24ab2118d35f281506e60e88818832b03949944025849a342a011c093003a079c0f48015004a0654011823103721c0c1178dcf050a0b1429381fb03da0c5440e8082850b0a14415827d03710a1622b88b5012608c411781e9004600940ca84fb1c3208062828e1683eb0efc22041b9837203ac1188023012607ac0f381e9050e0a141178dcf1c0e07ec1008283114e1c54a2188c51c3615042be8f8303e90a161188093045e0b7414281eb03ce4a9c01181e910521fbc42988bb095e385a16ec2310046024c29081e70a5207a4455822f1b9e08740f687d0850f08c4011809303ce07a4461822f1b9e20a42c54231850e08c40dc428783d607a40129021046220dc011801d002a22bc143808310c2018c18a428783d607a40129021032a22bc38193bd065d08c60ca82310182008c41e423183d607a4012902104fa24a449080230b8620ca011c00d0462065416e80c1004a07ac0f49021012614cc29080230a5e079c294827d0e0a11a47bc84f3045e0cac71e831325ca1c542489443035a18546e98785050d0b760f48d71004a08c40f5902101261d6c13e82dd08d11e160128705032a07ac0f49021012624a4461832b03f624043c289168eb7065401289cb0461185622a844f1289124606e876088d324a422a89208627240422a88f28463124401281b90e060654049801d002a08c4415832b10624ef43c28083106a07ec1898286846300940ca94bd05ce06e438184f30922024c1a180d3046222fc195817b114e4ef43c2871510a622ac46281d702661cac25a84688463065401281b90e0613cca5e84910126))) (q (q (ReplayFast.packedGroup 6 0xda6280839b18b6320c65c82c3054e123c5b6435187fe0fec65d8c8b03ff153415388d48217159c1aa859f03f20d440ff8253021507fe0278f9d007207fa1a8c355203e1bbc00591110fca04a41aa901f06a2048c8f243558a9e201a1a8c00b038e07340e581c103f2042c2828c9b04a61b9437784ff0d1e444431c8fb316f9094e1cf83a3186d042e28291ea8017042c280850300161a7c1b484e7199a152c0fc8355195e22a433084ff19961adc12987e70faa186c2ae85f9190a469c662425386a2042c280850300161a7c1b484e7199a332c35b81f906aa32bc2b388070b3e17a42a583ff07f6172412985a919850d4608585010a06002c34f8ccb06d2139c66681f906aa32bc26a8cb50916338401a835086d3002c08585010a061a7c1ff84d506d6332c21691c51e650d462d585f706d1042e280850300161a7c0fc83ff0dd61b941a8836b021621f49b0854f0d0e40541e482791f39042e00583ff0a02140c34f835106d6042c1e4430b8e9622e2085c4d507fe0d441b5848b0016042c185816f0072404c09780c121050d46185800b09aa1bac37285010dde479c2738351195e1a2c1d483a709722994091837e8973002c27388ca874f135437586e509fe1f021a8c00b09ce479c18584ff117a0e9c5be83a306a10e9e00584e723ce12e461b88af073e0e9a25cc50707460e9e28184ff00160b2c79d852b0ace460400c83f9074e11fc25c45078016139c2828506874f002c27388a90cc2479c26a848b19c246dc2fb88ad0a0e0e9c2a188b9991e0aac659454387fe0fec2a582ad19060d843cc87d50a863232457cc3b055a30aa456c00b09ce22f4454866123ce0c2c27f8b7d0fea0e9e1d3839b1861201e26a851d100d22a600584e709aa407ca2e88078aa23382273c1f909ce4d823e0c6c916f9139e2a78687203d0c2e18582bd09cd155e2b3859e86171f0426a91af00161bac0e382bd02560adc192830b19c2149428e85570a02140c34f830905fe3fdc10890030799155e3f288e10aad0c2e095812d09aa46bc00583ff06d60dc418587e487530e941d48c368f83141465545578a02140c9f58ae286170e7c1d183a1186e32bc8f2856706161682273c4d5115e338a1dac50109fe140c00c801b073b47241fc437f8d921f92005c50506fe1f04454839d195e002c65d847d112a331c1da84b886ff1f04005839d195e1a1c2a788a907fe0fec280854d06c21e4c386880709ce29940a9816f0902237c0238a8d18c21684247855706fd139e1af800b073a32bc34388a909fe140c45693f109ce33441fc816f24a922b640383ff07f615343e083610f263d1c386800b073a32bc34388ad02a6318c24088df04360af49158f3c915b201c1ff83fb0a9a1f041b087930e1a002c6318481151a237a403c7c111520e74657889500161a1c62e8cc707fe0fec2808a6502a605bc5468c328f8322a41ce8caf100e1f041d58895073e32d244ac5010a0650523e0c807119a139e1e9800b073a32bc45483ff07f6318c65d854d1eee1e643e08481117222b415e889511761acc46a84e7066e32aa466c807115232ec66891b50732331a45dc3ff09aa13fc281821b186e10cc07b89d8900f1224005458587760e8440343b5a38a48648448cdc811f023c015439d9152002c2448585073a0ef41da83b1100f233461b43bd873a14042818cbb196a0ef48d18c308b0b002c24482bd07fe135437586e50b0a198440388ba8b0b15d424488e90b0923ae8fc8be891d332bc1ff83fb0b5e1f843cd923111ad239e26c8a9c91530ffc1b584d5085a22a41ff836b09aa140427f8503086e0f441e3809d00a251d2472cc59043630ba46bc8d71945238627f8331067a2af246fcc37185230d4469c48f1f0922ae40c929891530ffc1b584d5086e0ffc00582bd0d0e0dac26a86eb0dca201e216921b0d9e454a3fac4d519c217dc1ff83fb19be152465d47e58fca136c26c8aca8e970ab41598c808de305bc04544b9897210ec45544b989fe140c5ec850511590d462828c3680171bc41ff84d506a2002c6669435100d002e1a886e50dd6135436486f107fe0fec2a5874b11520daca1a8ccb08fe1adc6628cc70bf2239430d87f50f3e1ec41298cc309724364005943284a7471490c8c7304a6311a454c3ff09aa201c65a474b86a21bc41ff84d506be1d2c35b8ccb100f238446e474b87fe0fec2a58f770f321f541af83510de213542ae848b0b570ffc26a91b7190a23748d588df086d15762a582ad26d50d463ed88a911ce0d4426a848b19c2118c8db85f70b5615746348c5b18aa00d41b4c2ad06d116ae2a583ff07f6201c7bb8cbf19060ab430f87f50e9616a42d58cb7238a31c2403c54b0f261e643a587d50c3e0ab440385a90b56234c8e28c6c91cf1f6c1a883ff07f613546358ce7198215749a48f770f2633842fb88e691531f6c1a883ff07f6135467085f711524d2435b8c6b198215747bb879311cf1d2c2d485ab15bd22a64548ce68fb71f6c2828cdc8fb71b9437584d50d921f6c2828cde8fb70ffc1b584ff0a061adc282847f11ce4fb445692190fb5239e1ff836b0a02140c606844d17c9239628088e3896212a45f248dd87fe135446e48e1886e338446fc52b24352376a1a842c91b7339c12b8cb291b346dc64048d38a0213fc64391a7199d233e12b88078a02) (ReplayFast.packedGroup 6 0xa560058005195e43dc1ff83fb09aa0a541478ca1192633842fb8548852b042c0058005195e43dc076812b0a82088c0a9800309aa072c280834f19c21fd429285f7052a29941cb8351233a1d44815821486a30014657854107fe0fec3f087df0f361f541b0916719810d3e08580050446054c65783ff0a0213fc1b58a650b0a23aa147c3ff06d6088c0a98005001607340e586e50a0207040e386ef0d2608e65328c9a844708e400586ef03960014111936103f20b8c657854100060ffc1fd92010912120479b8c431926326463f834f1eee0a3c2ff8793187a325a11cc00b0dde072c002822326c207e41718caf043a000c1ff83fb0216122479b83510cde08e407682a7190600d48bd4239844613fc31f81272371088e1aa822309aa140427f837f05620a9c11c8c8e86ff00146578355044e088c377800b0dca1a342a083ff07f613fc46a8cc10cd603b40938a0886ab088c0028caf0a82002c1ff83fb192632847bb87990faa0d5463f82ad0bf643dc30e435589aa473211cd1a7091508ae8db8c7e84470ffc1b5822323960014377800b0dca1a34657850121ee08ac076812714ca1614535422b800a1bbc00586e50d1a11fc9008caf21ee08ac11ac2b1055e32ca115c00b07fe07340e581c1038e32546218c991936109c4518c9684470014377800b0dca1a341118caf185a30ec158866b01da049c002800b0dca1404377869314ca30da111c005195e08d411583ff04460dac1cb80030016072c377802d0a8208e41aa81f9008a0b8c03791190e4233043f1919d074d0d566649361008e44646604239800a32bc11a822b04460e5c00183ff07f611a43e78fdf222e1e743358238846b0ffc111836b072e0014657800b07f6324c3e7802f04522a343ce8235245908e68f082358e424552111c005195e088c2a0810b00be002c0e681cb0a0207040e384ff02e643dc5328a8b1936337c26c82b12246142a111c10b00be0014657800b039614040e086ef26c207e4111817305c629941d4410b800a002c37286ef0d25023e7dd828c800b002c1ff83fb03961404377850302160e5c1b5837f000a023c34f9247046a0b8c021823906aa12042738507006a48c43c98fbb0a1e30d461584b92469143e112913d0751141e65d8cc9186208640ab802d00dd139e38c87211f761e749188cc9190632e425cc2c3054e0a321dac12b21990d56047823509aa0ffc085836b09160ed446e423989aa140427f84b8811f00141bf83ff02160dac1cb800b07f613540e585010dde13fc6638cb5011e010c11c91a709163cdc17180352462013c3ce8c330e4244fa11cc00507fe042c1b58cb506fe0e5c00583fb03961bbc1708506811f023c0028fbf06fd023e00283ff02160dac65a850f06fe0e5c1aa800b07f613540e585010dde13fc2738c8503d6469c2458f3723ba181417183112462458c2b38793044a14dc3b182131866465c2d3825f007231cc047823889cf00141ff810b06d632d41bf839700160fec0e586ef05020b84273450f800a0dfc1ff810b06d60e5c00583fb03961bbc00d8109046a0b8465a8507990a0a9c273d1630432089462e9049186508d6280850306d1001600283ff02160dac9414005800a46ac295921b07fe08d40854005800a0d8e66e8257195500161aa810b09aa0ffc1b5848b06fe0014005836303ce159c0e586ef09ce0b84302853702120ddc1e481e707fe0dac26a804f007200ac1f3842c89cf042c26a83ff06d6122c1bf800506c60e5c79b904907fe0fec2738cb9191230d4153822522c5139e2738c83186230e40ab8047044a00b48ad87b689cf0ffc1fd803524621e4c3ce87b10e4230e46158157008e22921b1c3ff06d60e5c00583fb03961bbc1718c6118b63cdc91890b518a9001626a83ff06d6122c1bb839700160fec0e586ef03f20b8c79b80051f0a0d8c46988b719720b0c10c8f3d0ebe1e6c1b0854519b10d8e26a83ff06d6122c00586ef039607e41718f37072e0fec65d8c8b05860d8c1b087931e8e139a1b1c3ff06d60d8c65d400589aa122c1ff83fb0e1a1e4c0028cbb06c20d8e2a28cdc800b1c343c987a30f66002c37781cb03f20b8c79b837707fe0fec28388b7190632241b083630a1e0012283c7a70e2e0b0c273c2191e7912e68d38f3709150dfe08583ff06d64a0c00591c518de093464f43698aca0e520ffc48f11a6428c894410b8016042c0e381cd039607042828c9a8217002c37781cb02160b8c37284b906fe07fc273868f0c720da2273c4b906fe07fc00586ef0396042c17184d50a022994093836928ba1f6c67041ff912a042c25c81ff00161bbc0e583ff09aa14040e084e722222994092812302e6168c45e827d0912021c8df843689cf13fc3f2812314ce1364536437f8972002c37781cb02160b8c44a86e509fe317410c84e70d1e18e41bf8f37190a0a9c8888b7c89cf140497f437f80161bbc0e582e30dca1a3c31c848109120dfa0ffc00b0dde072c17186e50a02054c532868f222218e424084891e6e139c1b481ff04323172273c50109fe2df417584ab175112e60858c63112a331c00586ef03960b8c1ff83fb04320e9c66f82b10a9623543ed8cba86d312042448f3706d10ea600581cd039607040e38c9b074f122479b835086ff3cdc0ffc00b0dde072c17183ff07f60da465a81ff1909)) (q (ReplayFast.packedGroup 6 0xec600187c28753000c7fa439980063ef21bec00310510dee0018f6286c7000c7c9436180063d521afc0031ea50d4e00187aa8617000c406428f80061bca0e7c003039d043e0018607021d0a3601c91fe8473212c34741e7806e48920e6c003033a493a0e3c445103d063e0018887072100c600185b50fdd002629e861d23521622003cae9116500160018fe3277e16ec05381e9007e109c7cd922f24863d441fa9113031e07747a590e0800748040e680030062001465683530a9a00d423d8007195e0eb41479151220e4d8411387990faa00240b78c99194243dc9084009800e32bc0e683ad051e319c90e8002800f07340018503248e001c1cc83ab198d001e2818003248e0014656847b039a00d401b803122a2441c3c98fbb000e33140048c5d03ce013c82482c1051a3214084802b013640da004c5030006491c01b8005195a086464a816f01ee08e49124007839a00d488387931f761c340028cad038e11ec0038ccf0012317c4698cd080130014656847b038e333c00180370062079c027904905820a3464381090056026c63a824d19a5001e0e68035220e1e4c3cf870d000a32b40d48003006e0ff421d9207229a001c7b98c52800f07341fe8035220e1e4c3cf870d0876001c8a687b1000a32b423d835f18ee31e4247800906150d7e9ff800286a7313c12b8c448617123c21d837a800f14542898353000e0df2147c1cd006208748a8422393da07e65fb845113cd07360028cad090a235a0e5c5250a3a167a0e0c4a916f5042e18680ec80170c2434740038216000c1118c308007042c61b8003000a32b41af800b187619b423d810b1876070461a85f903f107061cb810b00060b9c0e586e50a0207043778173186e299414786928217000c005822500620014656810b02ae0ee48a881cd090a33020e6c003044a00c48a88005195a152c88c81cd008e1214664410b800608940188005195a042c8a884851975094e2fc841c838f001465684ff0a06475a001c00306c5042e1cb810b0b0a32ba085c397112a094c6634003838e000c085428f872e0c2a0fccc31006a0a3a085c031000a32b40fc86130a96042c1118c31006a441c8a887930f323eec3d887d508f630d42fc9367051e19941b082b7185e30ac199920886c3198437a8005195a11ec61a85011032048c2548c2500621404281846708ca2e3c55780ff02021a6422781d507b62e5c13c8b5682170014656810b090a30c2185c895073e30ca085c35f021507e60028cad090e30ea085c39b0215000e1dc830b038e0d8400181f9057a236a0fcc031000a32b428080ed2442054c243848520d207e2001c005195a121428080030062071c185836101da488409181c707720c2c1b08031000603b428092210a96054c0e68005195a11ec28183a9155e2c04a32803111ca316c63085f9067a10721d4c031038e0c2c1b0834f0007049c00143a7879215942ce4003838e0c2c1dc8031005a0e9c65780030cd208a47c343a78a020d8494c821b05fe30840028cad090a200c7f4801904ee099ca018c7b1ae2313a1d2c51d0b390dfe13c8fe886c319841dc803106c21a1c016822311b6152c1bf84190c3a1fec3ac81f7043641a4664437f8cc21a1c46d802d00623d3c2fd85f9119e236465443618dca1bbc005868a86a310ac8fa430b8772071c1a8830d06160c24018850106ab12ac5bd435180621404532812716f60d3e25480ec861700c41848a3884730064a0141cd805a086c7c041c7839607040b98005195a30b401885010a06121c24281c719260e5c8a8821b28ca315a0e3c1cd03961b9428081c1038e1bbc3478238852b0f44532428f806230c47a78c3a83f3330461d806f23c1042e1cb810b195e225461983b3196901be016806f220d042e1cb83b1077901be38d806e8063002c46d82b319560acc18581f919020a3c08582a5000a32b428182950072491c0b7920b194e06a42428c45194600c41cd91070f261c344698c59009e466214ac2b3000a32b414a848519450a56159830b185e0ecc89a879d0e420a540a981f91902042c280834f059623941819298869f0acc1858c2f076644d43ce8721052a054c3c9870d051e07e464081090a96042c15286ef20c60a7c1878525069e084462c88e511a601148af8ca701d62254207827e869f1bac0e38327000a32b411d8277280632c412c8c44852b07e4640810b054a1bac0e3806f052a3162037c02d008a086c037430b83f23204084810b054a00146568caf2402000c62281a925a612140b78cab194630bc33491350e4a47ca14ac2cb1fd21564831428f851e336c1598ca8851f001423d8cac8217042c0058ca1056632420ffc3a503fd08d64c184a9131107e614081f88457003c5d04223800a121465641f980160c2a085c235001700142438cac800b072c28086ef00160014111810b04564d840fc82e3051e0a5417582f505f22edc25583a8852b08ac00581cb000a4d84085822302a632bc0e685010382071c64d821d25310a3e1158489000a4d84657800b07fe0fec1478c930a82087446a428f80161bbc0e5800504564d840fc82e30912042c1118153195e140411083a90cde29941cb88e88457042c111815307fe1354280829504560a3c245836b14ca0ac466f428f852a002c8db8e4284570a5400584d5051e328424582ad0455) (q (ReplayFast.packedGroup 6 0x9541248d78966f070c0548822953b135c2708a9c95bf02dc05e8ade960f4bdc1ca4aeda5ee2592574d35704923422572c31d02220a8a191c327030e1fec1914ae39c32092c6ca4adf904600ac0e7811105c9043e087848a8ec706343b14ac587fa36da55ec6f9204d2abe06081dd1d7641c407e8503123924068388fb912012a365a284ab144522e61ed88b887ab3e8c97f43a195f62c7c50a8b29255e2caa1cfc39f1e023b641d08eee873f0eac1cf83d4951700eca0349238292248a476c65911d92a166ef821d1cf529ee2ed93909413095c1268e1a93e301640a2839493db093412b8dce92c7258c68749eb9c16093473749e98dc2462a3eec24301461f7492a49e18646064229fc0350ab614fa4ecc24d04b235ea29fc21d0a7d272e12682571a0d25be827825528951f6e3ed8d9283fb07f46b4496da77e380a4b5c3f9098a10da4b4c0a5031a0fe24b3c9671e0e0eec6a3496787420e8c6ae47f587421fd24b2c03d1085258e1248d328f2f104c3cb8fc292c3109c8fa495f9a560e7c696495da69a38ca4adc36b02251e8601f836b019916c61c4802a887712d481f40958b62025421d87a1240d256670982491cdd255e6ea82491be122fe1fd88be92ab12ac5e7495386a600aa4a8cf8d090a10ca4a7c5b90481253653289170b41252e017911500d525264988947844a065a4a2c5370cae12e496c49438b720a3a4a0c2251aa524fe6c29342927b09546c5493984ae09646c04937847e235c2c24935942a12ac59149339612288c17c8b5092634e1412c824d1add24be7bd8e8e925b4d9412b937c9253158c32f49278e061b2a289c1e31f2e3f4c289492587be16f2122c0a30489248e237849e91d71ab4354888486530ca435488ea9243153c28a86428a27159c289411f807a047a48fc09d0b79247606b874692372bb427184d915c9246637686e30d1d045608a8f6c922f15949f94915851e23c61b188f092270474015486f90de0ee41d58d408eeb4c9c3ba9128921f1b9c487491190961a2a487c5bd0cad243692f8a8f096229a2357c6af24d1242e384946a921315240664907933e0bac4b948d78032235a480c5fb072923fe1f087608fa707643e948fd8e12143a31bc7090c6d23ee02b820e91ef195c14748f58b8648ea479c3a9042919567c4865491e31aa429b48efa152196429b48ed870e15ca475c6ad0a6d236629188d891d32a1492548e5a1c2470a32dc5c90721195e32d86570a6d08d64f8823491c3063426844e5807e139246dcfa911b5237e42f929e91bb16dc14748db88ae27aa46cc52b0cbd1a1633f8685051d234e4698d8891af00840a848d589723cea465c8cb11aa3b4c3368ec491ab19ac3378ec891a70eb46c148cfa7265132466ce0d075a3842465ce711cda19a4734469d81361a7411f409981320312004c55b0cd2002245ed2f70d3d18ce31988bb8e021b2a0d3cafb06722caa0d0c1a70342073a45cc151039d14fe29f919e82e305c40b48548916f05c40b481ce9167042401548af81f203c40e748ad82f21a645c548a980964a5a2a0c5410a8e37222cdd1c1053a051c2cd46c9819e1b22452c6a70f85228ea4d80ec913b02940e7487d88b621f244ac6a70995221e08681508b370d6417185630b3521f62268bb290d7207424f483390aa1272417c651258107060e080ec8473217c11c47598c921d62414c80d164612cc50d480d894e12ac50a48098e120a3a38ac4850e29201e6e182551d8d1fee25c829e8e2b1c5437880fb0ff60f6a3d8c7b1089a1ec422d8b908ff715441e287fb0b3e148c2d186f10e2a03dc00c913908660fe426488038e1214023fdc27d0de11fd63fa8daf0496389a3fac24d04b235ca3e1c5b707f11bc61e286f10f850c7e18f82448f870f143e185f31fce022a3f7c9a308a22c823f3c7e708ba4cb23f3c9df08a22f7a3e1c3c5011615442d187c30b3d091e18f82468fcb1a8c0c847e38a5a0a3a3efc81720ca469a0e0c4b103811f6e12b82551b851c561e2853504fa00ec1e280890e2a168c3e1c4890ac60c343d547c183da4bfa3d8cb7f089e2de23d5c7090d1d1e9e27184d915891e8e0c5818700551c561e285350aa21c523cfc551078a504c01d874a8f2711749814763814a0fda3afc50325e51d660fd82f11eb11d4641c80fc8e97502c9e247258e4a116c4d1940b29291c9659389ad089a502c59d438b85220e2a38dd00708611c6623584e922251c5e06f827480af015c02981ce8e1b013403b86f380960ef2377c0fb039d1bae18c81ce8dcb00e42d346cd8d4a1b3234ac0e71ee91a3625a86fd250e3d74a4846658146073a31bc6532539187634d8335285d186e5ea8bd10b8e2fba304c1cf109e169a303c65d029e49b4a45802b1072062c0e745ff8dda15b424883908007000c44e45fb8006221a2fbc00316b117a600186368b93000c43545ab80061fba2d4c00327dd169e001924e85af000c16b458980064a2a2c2c00325f911ce001847281eb000c07a455d80064a122acc00322d9152600193048a87000c303451580064fa2289c0031e51143e00191828a0f000c7b5450380064692280c003240913fe0018fd089cf000c34a44b980061822247c0031e9511a600190ec88cb000c419441d800620ba20cc00316e10ffe00190ae87eb000c85343db80063eba1dec0031011) (ReplayFast.packedGroup 6 0xd2c0df835b055e32ce18587da99632da451c82ef15f532be12b83a2855f534c60f87090d1e194448c850f0d22044426382af04f23fa45eacbd504ae4e1a157c2af29a61c241a581bf0d2214041ad859f0aa20c2c21b4c1fa9a6246472187090a1e32921d0c27d07ae307c1d08ca98c36328e0f6935a983f09f42d1827703ca32a47f8928901da31cc4658f231aa23c7435c8225126523a673582571d25131e2598a0e855f328c26380cb01620aba208c8a31edd0abe1578ca3098e032c65783a11c8609fc0ef8cbd297a1b7c65884108c3739a41598e90898f328c65782af04fa0e8472180f901e209dc1a58ff10dbe104401f8f610a3614749148c1e8823168c9c084110c36131c74a43a18b46228c6398e8c855f32bc65188e90196077c65e94bd0dbe1c2c13f8c691c860abc1d08cb1a2e200fc7b080df2486147460fd23f11e90abea2982af183e2982474ccaf194609f413b8ca9055e23a40f2834b0dbe1b840788277007e3d8428c851b0a3a48a491f88f51c864b644fa48f5821a0a82157c5a3098e514c76282af147523a613e8caf03ca3fc42d183a101da232c12b88e8874323d40f682af0c360e82657cca3194f0f5c1ad80ca91eb21bc0f688f49947329c1eb8ca2995b360412c8e6e9957498c91d47df8fbe4efc8814ca799461c24a6989190d220d2c3478501037e19446558279194d32ae2cf855113de23bc3ed4ca994ca4d6c451943f14ab0d3417b8a54994f25bc1f693bf0ec1329608487fa99471f6c650d35b03da228a64fc83d0881326e22f89ae882b10547524c999fc61112403d33b1da11f6e40382590fb5325e12a82571b91325676385ed1d89324e1998abc93df50e44f74b6188ae08d24f7d4511dea106c6d249b596c226d2476c8ed089e117c4f74c91807206940cf85f6991f100c789496f9ae225ba402c5231fee2012646c21d1d95322e15982ab1ca92b1620a8ac49913179498f4c878ae2111212ec0b504b932161c183df0a6d226622888989907110ca0585dd226532064c0845f28dd032601b8c2b019131fe06692f7035931f6a20926698f70434833490f8dda243a51ac519207127d60768a3501da2bdc1798a0e91db27d42288c128baf23b406745738bae15ca63cd453142d1a16342885e946b0bec51a4c7795f60be450a4c7592ee12ac4e24355948612ac5cb411186aa28e2086c111021a073a639c0ed18e62bec2bf8b7e98e7160c9e744c7898e388c599857d166931c646e83f694ab0ba452a4c6f869a0bac5894c6981da31a417d8c6d92ee117c5214c4b8d2224646254c43988648c25fdc70517f531ae96e851491bb16cc46e48df8b66178446f4c69933a117c5824c67a73e116c5994c65a6ee4b9c2268a7c97eb4e44a0549e59f5227942288bf498c7115c22a89ac97134e749994b85970a113c5c449c3a4ea117c22789c298c32bfc2278b049723112c5c84c5f95161e7a62ec50f11e5316e376849128ed181e30381eb254d31662228c3c9303261c22789808d0b16e42da8684946b0bc451a4c578e12223a62ac97f08be29d24e0cb8908be2702629c41b080236d2624cc49277d116611a84591831314618c91610545313e291851b0a561c6a30ecb2b162e187454c4c4d8a46146c2cf4c3f987e3062625c3c3281531268708f50988f1b9c36f868a988b111c308c6ed0dd2184441e4c439efa47521d2c525074930fe227889891a323445758583153d266656d8451133130f6939948d08be49ca61dc83d088d2f4e599845f1349131e58f8bd30afe2f42260c4c7098210ba61ccad3089e2b3261bcad30afe2b52436cfcf0751144e83f85128fc71c1c3f1470d80321c3207ac09701e9035e06b886c9037075440d479f8f3e1c52366c7050d99227e181889e95cb18345724c358786506a0a4c149262d09ee0e9827a90cb219499740f5803203d2619c34d290530c697890308d871bd43614c2f8cba49b20bfc02302fd20de9688836985b11149334bf7985a11445fb84b514dd30b64bf84b513cd02567178eff1bf60254785460f9eda082c3074c2b80223d6a313d37f1de210546e143fd88260ff474244118822189a614c09f0146141a4b5c96b0861309e21883f9184b13a421b48c180222302208c411082e39f2610c5230032084a600d255180121269688848983f12c453b4865a64612d425888648c4f3a4c2098e78801b1634383800d0c4d305e011883894e318ec41549558a5616e4494828e881b20742504191881a0642477c8ef094e12cc53848ef92aa298211bc237028a491c0b9433591de0a3a143c335050d0fce05283f2981b165429b4c05816e02f40154c01a2d610725ffc19d20e12fee351828e97d74e0c1148dfc97d3077406080fc97cb4ee43654be3a8da17d25eccd2d07763b125eac225043233ea5abcb57044e08946984b579cda08a468e495f96ae089c10c8dee9077104c20d8d8c830f061c41d43a392be0ee41d18eac979f17d42ea85d710bd2f3605c8964978f08746f34bb78c0a20aa5d4c707290e17d25d0cfb71a3d2e3e74682291a412e2e93383ce970f089410c8cfc96ef4c1c5bb4b81875208425bbd0871055036606b80d910692dc6291852b0cbe0d8a565c7070be21a043f1489b91364a9a3d3c7a71596136c5f54b599656138c54c4b579bba0874736484f804606ac01c884e968b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x155e25587090a5a07b403685970b22155c08a84a70046166c11c8031003e018c1eb89c88b37008c9c385910b2e4ba42e082390062007c03189cd20be113c5ca455786aa23e45cd8239006217044ac41158b2e1e3493f943f1eda04547b3860f2382177c475837a8a5b07b403686910b321c24347865106aa0f5c263c45f18e9129e7a0927100e1120e9eb85990ca60abe8648cf8834f12241e8417b8e120aa2036c17b00da2bec25387e115f501b60d3806d02f64d6c38f9288834f01b40bd935b0e3e186a0bdc06d03da228c0768f6f05f6178c24180ed0bc6160c45185a3022308946a84091896a4022036c11102f602440bd806d02220abc65c928882f701b4348891929a6044415781ed1966069c0bd848384fa330a0bdc22502f5069e03482ef02f609f4383850f08ba26ea0bdcb87189a250412c824d19e20f64685406d82220abc036817b034e120a253c27d1981120e1eb8cc0834f0abc088806d02f6069c22e83d712e5069e175945707ae11744cf417b90de245a048c45d133a09f43f0406d81220444667854f0cfa1a0c03680230966129c50d847928ce50b40e181bd039215940c7859f10be17642d740918a9e19f43418111055e01b448b8023044a07b4663858d19b2180c29b88dd0b72120c048887319b50446157870902f6515c32981110d1d05ee6588a5105d20bd4525411182220abc03686130a9e05ec4588afb142a0bac0ec8b0b098e16345db86c5034d131e66883d7134505ee3098111055e01b426a855702f6008c51c8cb1176e076434b86c50a5a2e0c5ba83331ff5044615787090222534c48c868f0a1e194465884c712690446157806d022205ec49a8a1505d6058c585417b855e01b41eb817a822332c40b1811082f7008c2a7867d0c261c2426a82e905ea292c4be859b03b616345db86970dd2180c362852d0d4e14dc5368a5914ce237419c86f902f61afc405890508a203443b08a62855f0abc7b7436384fa26fa157c2af06c632e4157806d109a120c9c04363855e0d8ca69891903da28fc328880886c70abc036884d19f207b41b18a3e855f0abc49a86510f561c7e243806c8b5f23743b042af855e07b465b42af80da0abc67c81ed02220d8e23c856e855f334c13e81ed147226fc0318cb480db01b415783630e3e16bc65087350f0209f466082af00da0d8c2d7871f19421cd43c08b2304fa3322591c27d05f221d622e89ae8fc3116c58247819996116c619473599f2155c13c926726291c7e03685af0bc731dc1a68a6b05ee28e22d7c06d19423dba2b7cf671e82127424f856f24e10d8e03685a31942307a09dcd230436378a036c8750bc60d8c0368f6f234219445be893480db0d8c43a85e30cc2335c6908b8f1d1a285459381d900da1c247ec94870d26143c3288b0b16464c3c09d87810e6a0572036c02d0b5e01143f0871f08be01b266bc36310ea335c485893499af0d8c43a81ed121604421b1c8750bc60abc341867d1ede334c2c6802319ae24d457d885f02920d8c8e08b171eda2c2c14185051c7d335e13e81ed147226fc03185051a45334e2a7859f0ace335c6698cdd996a095c10d8ddc99af153c2cf85651ede24d4240942c90eb0abc2f1884d26f60abc2f1884d07720edc692484d9ede213443a81ed198d21364268875804616342f885ab0772007a426c4b31995178e15788750bc6155c4268b7d8e0e33e47ec945704f22e02426c2af10ea178c48b855707ae008c2a7858d03da28e44df8cb100c62edc6a786a7109a2df248bc3d70aae1c1c48b8cf9290e3f642878f412629245e2ab80230a9e163466c86030a6e00c44a081ed27ea00922f1c87519ae178ca2b8cdd1961178e66b82af10ea008c2a7867d03da32c40888115029e3db47b3943f25ae245c8e085e30fc6167a2cdc54f25c2072c2cf8cd314d20dec2b385c129c229b4352859a99af21d466b886f99ba1c24a2b86930ca221ba66ec70928ae1a4c32884c699af0abc43a83d70046153c341867d19ae4fd4663858d19b2180c422803111ba336c4398531193e11f44178a3f894e12cc51f4cdb93964e1a66cc67d09fd331e6638cd299af07b443a4557970e08941138d510a9e155a669c54f0b3e159c9c34cc7896618c42e9490799f23f64384945704ee2e0243ac2af0c26331c1eb8023120e268c57d8a1503b60bac58594570a9e33442c68bb7109a069e59581a710e92ede2a7837b176e11c243ac6970d4e21d47fd4cd188be2c9a483c3d719820f5c668945708ba241a668c2af198e333e3418cbd06961f6c0df830a999b18c45844ccb88b6287a663c2af293a0f5c0118ccb126a2854384865105d61a4c585854f198d332e2598cc988ba25ca663c625029250fc7b6927f041620c48e089150b3d33163848692998711744bb4cc188ba267265fc2b11aa931de63b8b28997730cc2e092fa9007200c2cf4cb98966129c62b8a1a996f315c0884cb38966129c62b8a3e99531544651c5650b3d294650a82eb161521be43784a7147d21be25682ef16d9131e17a82e91496129c528441188220bac88444119622170458a43a1995621ba06dc0db256d0abe1d082af08220e841578ca887430abc1d084c7114631a460fc70b069606fc0588cb2898f328c94442af87420abc60f87090d1e194465a8f6f02224fd42634cb59a3a095c69342af8e12) (ReplayFast.packedGroup 6 0x57a17ec031004a09f4455806d096a0b0a175c023218217641c0844712460f24070836f00550b0e4d7845108ae2cf4a3f8381210900c601282c301da00c417e8a430afe01b417589f506fa0c2c3fe811086fb03b452186fb06fa2e1c80a854f1282174c2e18705297a28ec27789fd1482075426d817910e21f1c39e902286fb27d452187fd06174e5435f42eb85860bf4521806d05d6425c2cd42eb9ede0094a2382c305fa00c403687fd18da0c2c521885905d6166a185c5d3148e4e1c2b7846b1482136423d8e9285fb009416180ed00620d3425a8f6e85d70dac82f84f500de2abc21680b9017e08ac4b483e507f10b0e0f68030858311fc1df8832856b03c4185406f86d642da018c02500620ad4a47806f05821c141a581e518d10b06507948f126603b40d38a95089e117c57f899d08aa3354a2941a78b82076437e84e303720cf49528abd0f9619ac36c87d880df009415a803100da069c16094bd13f20cdc94489f9090218ec243848905860a9c03742c3a3ba444c7e48ec280df0e5c68b8e5300de376c80a83d08583155c49941a7856a01b40128031034e0be4382835d1935069e4998cbb2076069a15acf6f006300c4012806d011e0a1684b81f788aa51fa018c02503ee4a64036803104da4e54a1f8277187909b61368a2105da2842136c2f918dd07de07684b5141d00c603680250061066674b82ad24a23902018c03125321c140fb8fa10332402a0fbc03110ee51fc22a808fa8e22d32018d03b00622d342418b50806312d450f8a230c32170474b402580da00c4a43872f011e00c401281f7160a283c34887090d26193c66687090b8209b419e835b152909b60ec88a70c264a8c14284e309b22bf454a8b0321d218d411c41f780621a4431881f7011e00c4348802528ae10420fbc08f00621a44012806d0c6207dc747408f806200940478a0f0956242c580408f811e01b401894870e5d023e01280310d2218c404786350d22521c384945728d61a4c28a82b4811f00c43488635011d07de84b8caa811f00c43489487004a1c24a3586930a2a3404425840900621a44384946b004a2a34a2b84ab1682170474a8d271e6e12042448e411d1239f489490470f9d00c6012806d0b2e16642c8803105d614b445381f70cfa023c1be862318c1023e2cc81f70b322c1458485c1114e1644330826d058211c417e8481098e1e0c0478f1884db2bdc79b8e5f058637fc4ea8fe924e2099c136801904ee0ef470141f7a9a61c24365870929a624642878b050cc22c242e08f251aa6152c01681f70eaa1f54792854b2242329472f452d85d600c4944863100da009401882eb0a5a4a222abc3390b823b1a296c67d0b3210449688471054e131a238c67d25a2165c2cc8470898f16441bd85ab11d6131c12691dd1c11131e8ee8e5e882310441538f371cbd129e15382b11cc10bae0188f6e8467026c08ac26b260100c6018806d0b2216642cb80250e1208cc4538a0f160a12ac0ab8b010ca208e40a4868f222214ac08a8b09094e2bdc14f85c11a320b0c68142338e1200c403685990b2e0094119863105d508ce018806d0b2216642cb8025098e14b41198a1e8a5b16640ab84ab0aae04542968b408aaf104479b82a71a3114b60ab8a8d0672170469944c78e120baea6989190d1e143c3268651056b3404425840905d612ac587403180da1664012839700620ad45828631161217048a884891cf90ad60368599004a0ad450f80310b22165c119c8530c4a08cc42f42b5806218c425580310c2601b42cc8597004a131c4618b4f1682189419c811516220ad4307837a856b166446185910b2e23ac3538b19056a2d1a263c03100da165c3098025098e045429688c9162a155c1bd883f089e2cfa2abc8c90b22165c47586a7163a2d2c19582b48a5b170424385051d25131e546848386721704737403180da16642cb80250e121a3c32686511a02212c0188409943e08ce22f8455089e25cc50b8a1907be0ba2018c70900da1a3c01286510b3212ac5a0845f07ae26a2012c06d006200947ec8b8f19f2515c7a083cd0e12241c5be88f3046609fa012c03100da3dbc5c3859907ae09fc1338941044a0092174c83d092100c603684830e12102403680311fb2515c349864f19f2241c7a088f304220f34119c01904ce13944a3403185d218c40f6840900da164417480310466290c2e993871fd2129c263423385de155c5b784a70c622dcc2e09386806307b4174867d00da16442cb8709046604541aa80310c4a18c411c85d3270e14b41bd883d0d7f113c51e452d846623ac29684c784ee131a018c40902ae07b403682e9022a0d541198597006211c637484710c0a183e41885e387ae09fa018c115046619f42c885970e120dec47582390062065c26381e504ee03c4a2a852d18f516be22f8445130114b683c801b28a90ba6384840929a62464347850f0ca20ba41aa85570a5a22842cdc455147514b61aa87090a1e174c29684c68aaf0bbc2558b6c85d31c2428782e905ea294c2ab8455114229322abc2e90e12143c17a8a5314ae1704296845f12f114b613b8fe9270d102603684830a5a18c40f6840914861c242ab890728d6131a2abc1ed081214b403685970b22174c3848859047200c44ac44098a5a18c4255870903da155c4838cf928d609fc4e282670811)) (q (ReplayFast.packedGroup 6 0x14b42e181a903e1174e01284c71232534c38493df0a1e155e4ea8fe904ee46fa2a2c0cb25e609dc83c452d8e120f5c1a594a704fd131e047802f12de089413385e286f70dac4014225a70e0864112825919d10d9e870827e83e31414112821919fd037e137862304fd03362da85b906f500be01781f1011d01ae64e8024805f009429685a32886125c263802f00c3047404d803d0056155c307812b011900be2968cb5011e2564017854f202a086c4f6402f804a04ac01282bf021214b465a84c712b24d1c0178545092e00f42d1839728860e9403083670f3a1c84035860f04fe43348df80df013a16bc142827524fe1ba4407406b996a25649a3802f092e00f41cb811f0196033445780eb013a01ac1e483fd008a29dc8a589ed093615ba2d7c5af183114b601286390a59170e1eb90048aaf00f408f92430ebe01641e4452d857e042448c94d3092e00f49ef852c898f121428288e8892f24e449e8cac85130a249c34061811e01840f8c49703e107de5328ac90ade0cc423d86cd177d0186263808f00c2153c243855680c3023c26385c3004a047409694430b4612d403081f72892174c65a893900c618cc307c0b90c1d18ce4fb85c113e5188e13b8621a4ce0f22307c02b07920e241c28c3e8ba736e42e08c0683ef023c26385c3074a07da2e1c551090a155e80a813a898f009431c84c7011e009448c94d3096a04b4095811d00c20afc49c852d91fa1c241eb84b904fe46fc40744ef81360332144c2590511131e48c94d3011e0094277859111fa131a277c5511005131e095836b090a04ec7f4821525e6099c498413b8a0a04ea24bc25716ad120e2b78a6488e311fc917856f18fa0f3c532439b844a357a185c26700610a16018856f04ce11ec4988253813a10b20fbc025057e0424368847b004a0afc36886b3011e0a9412981f71ece45fc15141f79832170c44b41f19d2a08a469341ef9ac24e1c6a081ef03e20a141cd8d470ff2258a030cd2700d201840f881f6858318e4a69863284a7349c74b8e7d1d1201a41294285854a3d3c1b385f90f32352c3ea847b0c4248dc69941f79d2e0a9473e81f71e9e1e642fc87d51d12188423d8e6f0d7223a20fbcd271d2e44d473e41f5985a1a7a047c1f703ea023c142935a83ef07d4047929926b24d6c01282c114420c2c336847103ee18fc152836b09ea04ac92e89f9143a136c8a88ef688e32884336808f25324d6c511848308e207da241d443288e153c2ce88550aca120424e447186d61bfc095925d13f228740ea833d10590c2e16081f5011e4a649ac935b004a0c2c0fb863f054a0dac27a812b24ba27e42418a1c861707d4160808f26b24d6c01282a5144617040fb836b06150b060fa808f25324d649ad8025096a0b040ab847103ee18fc152836b09ea04ac92e8aa11692136c8a88d3c88e30a945a885c102562a842718d5922a212146a042c1896a07d4a219447011e4a649ac935b004a0b04238863f054a0dac27a812b24ba2a845a4848389b6454473c42c1a886511c5a885c1058111c6a3f85c305810bf631f887685830a948a88e7d0aa20b020fac025193a009417e81f5101a120c01282fd03ea11c217eca1f0c7212ac29641f5804a07d495986511142115459741f583ea498c17e84970c46055c0118556892f11545e941f5804a125c0fa836b098d07d624b84ab004a0dac1e481f509dd125e012845f092d155e1cb8025054a06b420883bf22a2350217ec025193a009417e880d08e2120e2418a1a88e312cc241893485fb0bf4075847117a603ac6314471804611c217ec55705fa0efc30785d28c47115450b460f804a183c22a88c30822112c59d460f966622d42088b2c8ba726b422a89a485fb155c01283c905fa174c22a8a1e8ba70f241cb82a50956174c5a083810359174e2e1830a85fb2ccc17e8b2e8aaf0dac01284970aae287c263c4c70b37113c50c4557804a125c2558025098e18e4277852d98ae2d02277c639089e315c59c44c7879207d682f8d0103e9125e4b984ab1352120e32886390f5511c607585910b2e30f413f8709088a0f7c11c44119022502a185d1511cf90bf61c08b2c83eb2044248838507c2057e096891280db09e4018d43f1fd10096018806d082200940af83cf06162faa0afc02502be00c413e806d12e60f4422b836b142d0096208815f006209f403682fd004a07d45c382f704f225dc83c90c108a228f20fac4111edd009617e841102be00c4012806d1ede1c2c507826d0dfa09f44b9858f0b2a15d401185f104f22514a1f84571436285c32381f50f922004158867083eb076c9d2845109aa28641ef81f5085910460af8031004a01b4204841108a207b43fe82eb1479104613e81ed12ed102613e929912e60bac1bec45114310bf60af802501da07b4510415f804a0bf41a6815f006209f4036840905f20df44ce440982be01b401282fd069a00c413e89af06fb425c22b9452861709e4933415f806209f4012806d02be0bf41a681d906fa0be44fa899d08a2115c57f9453272a163c2ca85751602191c2ec86fd00460dac1e48377092e1ee43e287ff274a19c426a86130916000c185437d8062057c17e802500da09f41a689af01da114422b8b3d28a61764385858f0b2a008c1b592891242145427a830b8a6e0f7c21642fd9ede057e25a82fd004a) (ReplayFast.packedGroup 6 0x82e83c83ce805b00bc01687da832f09f47a48792812b039c13a402d805a09f401780250e1632f48df80cb07f6065c01f922f08560264046820b17d64ee47a484d10cb64c5454c809509b62c92105c70b197a50ec7b78b872766082c657895c84172d6404a4197804a00bc016820b054a09f43858cbd01960fec0cb8b8704f20d2c0de85f50dda176496782e306fa2ba4140cb0b05e62ca2105c2a504fa1c2c65e80cb07f6065c5c385f1197a0d2c0df820b0a62111c3f7420ba37e0a548c941979a424d8c73b83af22c500b60ab802d04fa1c2c105402d87a209f42f9802d0416055e01787da805b0f240178025054a00b45c381570fb617cc65e858f0be209f48df819705010a5697b90cc832f09f42f9858f0b2a17c493f8cbd00460afc1a59005021212e415181bb214214da0abc3c90b1e16542f885f304fa008c01785150a6e055c3ed8cbd019646fc1ca83df0ec206fc1a541578b1e09f42ca85f30be200bc28a83c90702055c701871b2445055e13e85f3197a055a047c2571d3d00b66909363005a0e5c13e8e8f049a09649a58e0f1b0e1d5c04d879b1f86139473b403185de2ec2017c031011e00940cb929919f200bc4a4829184ce087c1c58241184208fa017c02f0062065c0478a65253233e41e8827d09ca00641e7946d1179065e0cb8295011e00c467c8025032e0a44017896f26b60db4011870b04f217d4415862d22ad0a46018808f005e065c148829588fe15ba148c27d004a33e49ad81f786d604ac0654197804a065c2b78031005e008c2368555105600c43c4802e832f00c40478cf907a24d6a036cd9f022500c6018854f011e00bc2f985f10a2a01b40cb81f683f30e2c11f41f794ca163c94c8949200e420416141978062153c017827d004617cc2f88515011e01b4532858f0a6e065c0fb81f904160f220fcc69f24ce4bdc073844511ba0b6c1de41f79e8227541e4801909c907c61338091043d065e018854f005e008c2f985f10a2a023c0368a650b1e14dc94c8025270e065c0f8821504f202420f8d299270e255410a4197811e01b414a929881230e2c898406d80da07dc018854f011e4d6c182834880db00bc03681f70062153c017827d004617cc2f885150b1e14dc0f882eb011e49fc0cb9007210202442448d9e812351fc04881f883ef00bc2f885f30062153c047827d004607dc9f885a1129a215419a85650392111c877849d07da11f423c842d04a702743e141f7806200bc13e85f3197a032c1b581578196121c12990cc81230bec178897908a2293a018c091011e00bc0ab81f726b64fc45328279245200c418541f782ae00bc2f9827d03ee32f480241f7805e163c2ca85f10be6008c01282bb005e055c14885f1004a14ac0fb86ad04f250fc1cdc11d05460afa185c215270d0a462c785f10be609f4012820b05220f220fbc1f70b79055e0488157060b023c9ad8a6512920c2c1124157805e17c42f98023004a16542c782bb005e0244047827d02ae16e42db908105860bac0cb42c384fa0a120abc02f0122023c13e830505d6065c2dd802f210209f404882eb09fe19742c7808f04f208442f98025197a1654011812d044a51fc6cf943b090a215c806800706fa055c6ad866d0585065e0cb894902ae0df61be8972860b09f494c89470b764204142cb610225024624b802f0be2023c13e8025050a4d6c65a83b9012225f4095830521990d2680f8294860b4bdc2288a62850b0a1401785f10be6008c01285950b1e0aee29b84b9057d0a1604793f1005e009413e85f30be2125c10583c90a460a441c48023023a04ac096802b01960a1414a82c3096a102214accdd270d0a4609591bf05032c1c866420b86d632f406541f784fa02741da41f1805e24c404793f10b7616e4840893f09fe07c4a3f865d043e0a220f8c93f0225023e0128639005e1c1c347864d1232534c2878025011e038e13e82bf023a04ac09682a3200a0264193408f805e1a442cc87070d1e1944414864d0b2616344a4900712a2023c6cf88ee811f25442184061893a0c1424f402f805e009415d808f1eda018431c84890529023e030808f005e33e40128f410c72122424083cd090500be030808f19f2023c017806103e2038c01282bf05220a045ab86910256403c255815703ee082c81887f905b3272c4b1420b95c230743bb8bc483ef0184348808f16ae038c01282bf052200bc0f8812b201e12cc16c802326e21c140fb827f041609bc14780cf06da0f420f8c66d0cde0e6a071c061011e33e47a0802f00c21a44047802516ae0afc084821f06920f3453281f10ade04ac23d846b01c6281471b434980c20094348821f025611c44b7421f84ce5162071c0e3110107c625984b505de2eb20f7ca4b05e229aa06fc28f0b92197a030c08f005e131c030854f202a2f52030c4c72886168c017808f004a037c0f7938703e2018410ac9ed043e272a0f8c48503e107be047802f044a037e01284c70a5a40542a88567288e168c1ec80df057e00f408487f10c4609fc0f78cbd03be067479583ff042907be01284c70b4640542a8808f005e14b4a2182bf007a0424311827f0ace1fc406f944707b215142ab90cd01320b641c5809d07fe0d2414788771f9a0f942d784b502ae272c0f7452da88e25bc8cb82672429131e0128639098e00bc04789190ba6))) (q (q (ReplayFast.packedGroup 6 0xea400c801b0fc90c7e051831e88e31a9c269446d8e062f9214ac0450ab60a5221fcbaf08a2273a21dc6fd0ce1104606786ca8813027c33243ff8a9243321fec1090ab10b0e59a82c3142d0f660118bce87ab2a04228898a82830c6c0a0418f831e2a6c05789a4879b1c1c01187e30ab101760a6805c86af076c1ab43b58c9210ea02ec0e500b90e863d291d4871f250c897438d8f261fba1bec1c9166d0deea298c7914760bdc53b434f910e1baa160c2c108610d2608d819d0bf600aa185c1db03aa25c2182c33117950bb619e8333157507c60f88a5513e90ba62dd80a7114a0cd2160cc2523850abe27188e6853f256412b89ea852b3fbc2c3426da2de4b4a11ec549018d07c613689f480ab0154a0a419987fa39d473e419784aa33d20b9c2f1149905062dc86b0811f2c9c2e08b2a80b74cfc6c4402f80b607c200fc10d053d0016002941d005e00140f1834b0dc6007c0118aed12dd007e017808f000a3f4c0f18f971f4a0d2c7f881730dbe0c9c00f83d50575007e00f808f000a0aec093821521ba28d424489f1079900be00281e302e605041a586e3005e08f40118fb1106900be00281e302e605047d28f97004600bc0cb808f0fb6125c0938835042a30f406b8198805f08f4017809b03c225920cbc197003e093e3858f48832f00140f1817302821c2c7d2827d003e023c5f183cf032e1fba112c5d904fa0a5208bc3bf086102460f485aa803f0014a0e801e805f07a401e809b027e0ef200fc2250b460e5ca2183a5288e001411e808f03c63e5c7d2817306a605044ea802f022e158496485390a9e154412780eb04ee02442f383c9087e007c7b78153024e0a7c1858cbf00021c843ce912d2625007e2d18397074a054c0938215003e06660cc8b3508aa2d320ccc4a905da2c3a00fc01f03324d1c1fe87be849f089408b92c90aa200140f1817302823e942d1827f19120f2208bc225000a3e5c0f1817302822754017823d04ea09fca21808f01fa045c01e896501ae31fa017c225000a078c0b98141047a119407e827f1f2e27547d29443011e00bc1a4423d837e40b2112c5f31fce001210ac34f160104ee0f687b0822343844eb408f800a507410a808f000a3e9409d8110842b023c2d180051f4a09e428982c10277049c0f681c081233fb40a281e1179a093a017c02f1069023e00281e31f2e05cc0a0808f02222754160408f800a078c0b98141011e1c2404894871fb2317467c4091800a023c011870903c605cc0a08f970b3227542cb813b0082210c24481c929a62464347884b012209fc75d8465123d04ee00281e302e605047cb89d5011e1664011821502763aec13f413b83c605cc38485910b2e04ea10ac597000a078c0b981411f2e27542c885990e123e944b2813b04fe08542958238842b027417492de827705040e48239106a177c048c23d04e9023e04780051f2e0aba047c00503c605cc0a081c91f2e27540479387012203f42328485042a04ea048c9d503c64e1c0a98091044a119410a4091872e02445d04289851e14042f34091a70e03ac07e84650826007c30a80451b99023e00281e302e605047cb89d50392009413f808f0aa24b2413a8465044a0a22047c005004a078c7d28f9702e605044ea827f0046072441a83c9005f15941ca8c89088a029c13a402583c60cb2006c44701ca41e2002c091004a32740178025060a023c2a88091001a009431c94d310060244012802f011e001470181e9058200341df834908220ed2171c5010a6d001601782c1011e1544048800d005e00942f182bb0c72534c2428005088a0dec0d642c1970e4d8a127c9010791023e0178025060a00bc3ed8025005e00340488f6f170e0b04047824f0742023c15288be849f093c1fd8ca6849f2e1c1529162840b3704762824f1c6107c693f838d071e15b4171418f816a02cc4c6415780b220744434091805e1f6c0ab8205004a09dc017800d022207c41be80f901e20aec1a5809b047e48a404886e1103e148c0d6809b004600fc088836b05024c540c7838d0632103423e82be86fb0f441758b27142a2ca49b88b2b08aa069c9588b1e840b00bc0128205060b0a4415d4205801a09fc12f8025005e0444152820506fa0c142138c58860b00340178025054a0c1412b9356840b3c846a98dff0a161d74102430582220df41fd830486fb032ca5e8caa860b095c9cc41f182220a946908e8d1d1e142428581f10ea63784387855b0a75055e00681570aa24054a1d9443074a511c01783051c0640bc61d892f170e30f40f280fc860b00340ab8551202a50eca23802f1ede0df418282ba876b0dac0d6437d805e2e1c006834984fe438461e4157805e1f6c00685a3072e511c0178025054a055c07583050c460c2e1858d531bfe1d24778430b849a37449a78d0a860b09dc9144157804a00bc0068f6f0576168c1cb82a50f522e1c8a8808f811e3bc204ac5e50129038e58f806b88ae268a006c00d02ad00b622e89a4801b0034035802c801b00b43838023004a00342f8852b0c72534c28780e285d70bac6a883ad1a750bae1dd83af1ddd0a061408a1485b70bbc17d8bac85870bcc586402d805e009401682910586380a088cb8f044e0442161c2c3005a09f43858279197a46fc9b78788858700b42f9827d04f232f48df90788577257412b824d1c2d) (ReplayFast.packedGroup 6 0x9dc1a38f3b07d2144c33d90ff1aae4bfa194c1e1060209dc19482ba883305bc01180d9245e049408c8839024e11fc0b381e104fa152441a8419061a07042b7805d0f61106615d81c70f61105624484850a02040e282810287f3114c9cf43e9974a427a191c32915ca0c8a1f3c96f043e24b21cac9d91c7109762e3825c8653073c0868782821f09dc07981cf030e043a146c55119461e7a0c3c18b030d04b67ea94af025a134a0c6c7c1038104b632c923900a20f7c2ff406d89b62d1a001c41500da008c2c587d300060424385812d060217c43fd412d8e1616542c7830f059e17c406fc91507f9000e3e985950b1e162c03680230e1609e424c83450be2000c091816702de0c041ff83c9025a122c21b89ef01be001c081832915f9037e23586a701bd04b6001816f0792162c3e98279068a048c0b383ff0602046409285f10e1616542c7802308f604b427e84310e920634269838907ce20d20c6c39500320fe43e1852b0fe104b6091816707fe507c087c58512dd000e3e9806d0b1609e42f883450e160c3c44d8003051a1064821862100960614087400384f201b42c5830f11361f4c24c85f1068a1c2c2ca858f00460f24096848b2656000c23a941f031a0e5431681850bf504b613c806d0b160c3c44d83e909ee06a409688ab0c4d0fa61e4827900da162c187889b0fa617c438585950b1e008c38f822b28060e540c683d509f90636a0f86a7031a0fa447b46219922410a2c5c5992319126683f8620882b1c0c01186cb0823211c9dc43d5a1020ed69df896e86d3469c3ef881686532acc556833d171907d67c782cf283d06360fa8369088a18ba096c1130fb501b6095870b060e0bfc184827905ce008c3e985750b1e16547f48411056e04b40368f5f01964014866822501320274194842d09aa0aec0c682d9076a0f544108451149e28640fd8a2c87ab11441ea833d14050ed603184b5060b114459e42ed85da0c14577418d831a20841da84b512e625e40fd8974876b27442c589b8831b0ed419e87e480db04b408e80230fa616542c7870b00da10442f8818d0e924204174896e831b04b408e8023060e16542f88309031a1a7c42b84fd13de2fdc3ed418d825a1c2c2ca85f10b1e0e240af818d0fde000c23584990a6e001c27f85b90dd5063623d84fd0d4e0632036c12b060e0bfc1848279068a1cbc20a896f277e10c40364415860e0bfc1a2872f0fb50fbe961885a866b20ec20a418d831a0fbc19a458b83f626ba128d37d0b1609449b24369921e0b940e4814b281a0da220ac4151b31200e010846f0819195681886548aaf322c2ab47f1851e24a41e847ef857a122a3f2c3b50662274a074c09701d11f8e34d8c928fc30cf455e40df8a86037a3eec33706562a5a3d2c7a501d9182e296860b06691efe85587bf180d1f6625489e28bb7176c9b747d3a5421b4a3e7c4df09c22a8a090c16d007a059c090823c8f7f42ac2708aee8f4b12a44e241ff9d86392c7608eaf1d9607fc6f6479d985220d23cdcc8d1bd91e6622884a917e51a4e37d86f715dd100e56284028473212c349859104710e0e1c18c3a8143028461d479386fa0d623c6c2f90fa5177e9ce85de8ccb45043324783814631423c0c41718a51dde07290508bc319642f042738b6a09ca205c4d508151d7e0f588b28ebb4adc3ee475783ba2b7a13dc34304f5137626e88ac839b06ec0e64755813a21fa1a0c34117311d4e4ad8a648e9319d439ac3850d3d0c2e18593a48e5f46fc08e815107fd164e4cc845f0b262662390d1270d9a1c142ac471f802248322aacae725a50a6e08492510aaa0a6a170c37d05c11c6e64380948e1f2a541988af884e709cc95b46eb968a2b8a36cc07f00f200aa369c3c707a2014480843a7874e0f4235fc10d05350c2e0ec830a8bc30e1c24e456d97b20edc1dc8d3087271d8422185e1072511c6238856d16fd14d602785348d730384359c83d0ec116a68ef85a88027004c93d460b8c161272358c1df109d1a7e070844688e3116c22e89c8831b063423844b1896212cc53b46758056038447f45698ad244ea338c0e110ba110a332c02322de217232fc48b265611d21a4c1a30691193618685a2876b0ed44b8463389522e5a1dac99b076a2642316c22b18162232311c0631efd18564c7845f1561183e5a884e3154116a62d484551e59179e25484b5145d178e37e86748bbf2e2422a935c8baf236c4f2455b959212a456142eb8ab60baa18ec2cd059e0c7402481ce8ba72fc419d8ac88b8733444d145bd88ba116c4d645b798c62f4a2d7c6fd0df21bfc61140e181c221ea2d5c053088d16a68ef8f2f17a103660f080d901f908360118f351e6204a4325820d0c11164e22789968b0f14ec9b244d389a612822b6c45f137d156e1dc83ab076e34fa0d2c1a5033e073a201cee50806369a2abce45055a3a9a2aac60d21d50c760e7831d11e9151637485d6842721b4109453b85560acc68d82291cc914e67b491f08a5b1b8426944cd830a1332284c6a50b51040e28481028a27084447d8ae507510c8e191829d25ba16a2191c3270646071496e801e8a17128c44586e713c1142615982ab1cc5140628082b305563982280cec9055a3922269c6e70dda0cd2268d0e11e820252263c0951e821b4a24fc9c108aa5212241c21107521a94108820f11f6)) (q (ReplayFast.packedGroup 6 0x5402e827d019a009c2d18309023208ac09781490905046606680270046079408d8119180a06742fd85308233033408d8027004600540f28750819b0054175839700ba0224028839e802b004401e82770fb600540668119068e017413e935b105219441c9812903c205ec34593b1090e2d640478ecc82f709f40bd439380ba0464008803d007209dc0668015008209f41f58a0f02520e4c4fc43eb807a12cc3ed4393866e05ec9ab42e184fa4de20c5c1c3047e4c04a3d83f5056e0b3400f40cd83160332146c509051d062e008803d008200e414683d0823300e401e82770022003c08c9267031624b4146c27703ca09f4146838112de090c054c0a9288d062e13b818b0a1225ba0c5c34703ca3ee432d4015802a0044007815e823300f413b801104fa033408c817b989a090c4b74119807224b401e82770022003c8c2896e819b00e402083c88153090c2dc8118804f09f407b80fb004e0f0c61a8c4d04ee1d744b7402780ba14cc01383eb09860e4c8188303015223bc7b740a987260fac18183eb0726194c3d58533004603cc1f580a90b2e09f4312863918760fa2054c077004601f41c980fb01e60fac2ae802b0b22194c07b82a502f61a0c42f80cd11ba1e4c05482e120fe09bc0c5918882f70fac0bd839387260a941f580fb01e603dc02e850f285a01c40e186e508f606aa287c393054a017428785330986008c07d80f311de01f403b835325d61822287c393054a0fac013805d01f603cc07b892f0d0e14041a986e50caa1afc975846887270fac1c9830907ad0e4e82484c30a6603cc07b827d04ee0e4c624844307d10cd677d82b30669130e02e8c5f01ee130a1f5c05d18be03dc1f584c39b3e0ed613b83b487d703dc3ed80f712de14cc0798c4908860a2602e827d0e9e12d48dd40278a66017407980f7004e0a244b78c4908861f6ca3f805d04fa1d3c17d91ba865303dc3ed428985ce0f5a013c2e70a66017462f80f301ee27bc6cf83290a9e09dc83f83eb0cfa49641448447190615842ee802705bf4b4416f86050a6d009e07d80f30a9e09f497085dd0d060b9c02e88b9004e08e2144c6830cfa09f426188dd05110fae2a7827d074a510c61d8f5112dd0ca613e832901ee017462f8d9f13de168c3138efb0cda0b9c29980f30a1e111c31683eb056203b4972812b09f9143e194805d18be03dc3138efb0cda14cc13e841e865303dc02e8c5f1b3e27bc173853301f603cc48c940b06521c2417383531232534c447850f117114ce02e8c5f01ee10c42ff8533238619ee07b896e8a6713a402e8c5f0a65193621893bf126118ce1da84308c5b03cc03e80fb00ee09f4625944312a517fe90b80f321c203dc40f896e8b5700f402e80c1025d162e2cb88628ab7022c002454d89ea1b3210bd1470b56085a29dc3070115084616982108a270a445f544359fc610d21d9cef91e420ecc6ae407385a601ca15ac05d056910a621484908a17476c5eb44a78082129a284c5b90485134e79a8fe50b09132648782e4898b3fcca0f84fc894f15441ba44158e024b3428488ba87f325b4786432f8136207a191cde926a634a218cc44d181109d602c815084e30b3403a81ce848f512460385c11805050625c8141051d069660b81a4848b091413a4215a56e51e42c241e1865e2bea08cc591268a0e62052c3f918cd012605281190091028e05180490b72091a0e0c8d115322b242bf8ac6832b24c4113839483233264268418d8a9a3ed2092c7dd0e1d046626483f681b345fc0c8407581460c648c888f480bb048c06c80f700b901ce138828e80bb3e5c06c80f7000a008c06c807303c2054c13e80eb01e201741cb83d107923d042b28f9f024e059c092835f0a92242441a83fb008606541c4830d04ee0c8ca23922900ea01ec4a582d880f7092412b8e2480eb129c03a82151042086c16c40758aae01d44a582ad1a6901d62ab894b1a21017606c80f1004601cc0f0827d024e059c09281190a920d7c41a830d0c9a09dc1a382eb031a01ec33d8f3b09a6017403a87b080f7078413e81c1065e131403d85130a7507060768c7316d22dec57d8b5303821052262c32f17d60cdc2ad418d80e609f432682eb061a008c0b381e101b2152441a8043024a24241fd80f1024e0d7c08c815301d6129c0c6867b1e761314269cf41043e142a262d36500ba4de2253cd2d12963a7a241c2eb225614c220cc63110ed105637e8758865f0cdc54c410f8c6603b206cc10f065e03641f9c0230f3a25ba040c27d0101043e01180d902d20784087439395fa2d545b581fb0ee50ca626283f281b3008c06c428d8aca24020c3c6c1117504b637086e7238e42b2040cfb90bbd01ee1088483146901d619b8ac080e7105407b8127082a03cc194841500ea01ec040812d0ede148428e851b04fa0a34244847f0a0e061c3b18c0b00e63f542ff94ae80e70e4c039412d882a02041b8816508fe10647ea86e1004604b220cc41502ca0ca4244827d01020a34348837100ea07840798419039d01ce348818d0f62129c039441992a2029441a81e90eb6380a20ac0050653048c194432383c209f41808277068e0c8a1f4cb8508aa2e42194c16f00460494194836b01b2059c0f0890886531224242816f004603643688125023220e4093816703c209f420c841512120ca4180830d0c9a) (ReplayFast.packedGroup 6 0x308c5dc8331213a08bc149878b0eca1db412e826318060df4608410d84fa04346198b4d05de0faa086c2ed00ba0b9c07d80f300ee01f408681f1069a231458d87a3039e04c40a7815b1fe224ca0adc1d100ba017c94c815b0e621f2440d410d85ce03ec079807700fa088417788c516361e8c1a586df0dc611541928b35089e04343a48b3c84430b9c9b882ed04ee01dc01383db0746083c58985c1067a3b441108df0874701dc03e838b074611545e043a381e603ec173827726e20e2c14980f712560df42278bc286fb18bc1be429380420a4c0a38b93106e1b84109437d805619d41f0837d289d0bb607b827d05da0e8c1a682ef07520fae5e4838b17710ea617680f301f603dc17383a3069a0bbc011807700fa0fac55b8cbd0dbe1b8c1a983a887d70bb407b83a3069a0e2c0958aba87b72f2c1c58bba875300ac22a844f0752124433a917917810ea65da838b17850e8e13e8b4d16362a84852845509ee2cd2176c0f704ee0b9c03b827d05da2d3457a8aa1297a2d4437b839309aa1ac2176c2e7069a4dc413b812b05d90e4e2e685c1036d0bb6188805d04fa2bac55482ed14161a4c34d85c10713089c3bc43238d361bec19f87eb101617bc33586bc863b235c20442118dce1b841d48210859f1b8416787fa85531c2418182a885c714b424e42c789c61f8215ac565077e167a122c2b50aa9080673382571ca1021e043805d011105c60b88c2a83c308ac025800f039a068c1ed41a581e61bba0cfc4271ec1062e0b6816707fd05fe02b89d482bb200c2d8413b8dc2534208ec6c70d8a1454171407b80f63a6a032c065134901ee03d8e370492095c2028e2a8233017400a85a6820f49844f94105838a060c122401f863a007a001c27d0005036607b85e8819b0f4c840408181024174000801503ca017413e80430b4e037409d4081802a079402e80810086169a040c0f3019a079404040cd80ba00540bf812f04ee482c38f81070209010e00a8023023620e4021800103ca017406680190302162418188190fb5033613b81e5019a121403840cd84ee0794066848700e103360118015023620e4066834704ee079424581a5031625ba066c27703ca11ec038c4d312dd010e095804280b3095c9d14043819a03dc01181e5008601644274043819a09dc0f283db009a01440c180710085033600a80230236079406680b70ea1033600a8023023620e40f2881d17fe073a021c05d185e0c3a000c043019a036457d827d164e000400a81e500ba046413b8af1089e2c8406e85a7214a134c58b86eb065608bc1004119819a036402180f104fa07941a985ab273d03660118043000200540f2805d02320d4c2d3817f180a02dc2d581cd01ee22bc1a4814b079e0c3c2cb859101b20fbc118411981ba09f40d6800101e24172082d47b12dd036602e81e506a6169c13e817f0b5606b2021c12b00460c24000801500ba047441c804301b24d6c08c94610702418437685b325ca1b5487783e11f36041208cc015061204ac08e804300ba000406c935b004620e415e81e504fa046407b81ad210a035c2d8411980ba4d6c01181e501fa009c03b815f0da204141b5873f091610bc24d889c820b0174a40827d28fe02d465584e11b8d036602180150046047441c8277056e03340f280d905c21f6c07b82bb05221a7423281c307124c6206cc0150046047441c80a384ee1f6c19782ba80870c2402e929904ee0adc17f87db05760d1c34e92cf245223640514001820a04ac082830904fa000437f929a80131c1406c4001820a046400a8023023a0004242819f057a0a9406681e1038607940758909017200ac0c680431f05000626a810505fe0c241c98015023a067c08c800904ee0adc15280cd05ce0004550833d08aa2d4427a8b34800307940118839039e04c426a805d01d605745068a1113f200041a185cd03aa1c743ea82c72532207406b84c506450b1e32493a50f921f143be88010e9a0b1c3b885e30bfa14f435a861e82bb12d40ec94c302b90e4e02e827d143e2d3458884b503b21dfc9d2432393f20cc4509419f8232002408282bd056e0c2415280cd00ba121423d850d22a234ec6898d391a86520494c854b091a1dd489487b522e504660048105057a0c2415280cd004e03dc2429151023209546d5411980ba046494c819e823304640cfc2551b45046602e935b078e0e0408c866904aa369a08cc27d169a113c59e4009820a0af418482a5019a03ac0cf8119090a11ec2b78323004e45446f48e9d1d4e3a8c2fc800886470a948a88ea70a960c8a08cc0cd020a0a9408c419f80ba4a6408cc48522a23a7a082c023002a079402e8059020a0c0c08c81a901e2169a082c10502f706a415a410583ca017413b802300b200540bd812f0b4e482c0828107042a25ba0bdc01503ca017408d819f107222e40f0405980ba005423d81e51ece0c3c38494890ca2519ca16812f107201642438c0501fa009c345411980ba4a643ed40cd872e033423f848902f60ca40668489090a0e5c00a827d0232046c0f080c1016e008c36891f519560d244b341e183ca008c3a8417b80ba09f49ad88290e124f74654942c82330e5c00a805d04fa046409783090b464d6c5ec825726a104660f2801b06a604140838109023a037413b839703ca085419081250746464c2b640cd872e)))) (q (q (q (ReplayFast.packedGroup 6 0x6965bc87b108a20d8a0a6c409048502861fb80a107e1046622a844b15b5043602e827724ad03ee37b839281e709f400f85df01ee09dc0448632805f03cc0178089003e017401380f701f6495413e85df086e0534328869124b20e442918c2681f703dc017808901e609f400f85df034a1944013801f00ba495407d84a524d60e44291896a81f710dc23c8690805f03cc00f80fb005e40c207dc01f04fa2f7404480f300ba319401380f701f609dc086887d05e639cc46980510722148c3ae824b119904362ef937905f61932044c01f01e600ec02e808901e6043402e8a8b094504360798659003e48e401d805d24aa4e6c23f886a8113053404440f381e60b9c00f91a304fa0174632802701d604343d882f505f21c94a438bdc821b09dc00f827d0232017463282e1095a087456080f305ce468c01380eb26e20c8c1928bdd021a0bec1cf872500761bb49c88fea864b017413e8c65064a116c226887d05de2cea192c6390c6d0b8600f805d04fa319407982e705c20bec1eb8bdc85c3007c170421d81e6007c02e827d18ca0c9410e9378864b09f400f85df018203cc8d1805d18ca009c075827724aa0874392930106331fd41ca421d85ea0bec3d893df17b9046618c850a81e703dc13e801f01e61ec4013805d023224bc64e8a64823309f400f80f30f620174184832481e7007c079827d0bbe046402e801f01820f5c10e8a650c350466152811881e70a940f2805d01e61b92192ca650fb50c6622d83188647113422d8c12862f18d42cb869085db25f422f8a68851316f42e1413f813a008c01b8665051204fc0d042e3809e021a16bc03b010d0a4e1cc80048523009c3784289810a450c025804d03410a1e29280230cae192c27382a084bb1a6426c8abc8483117499842138e1609e410940e5804606fc0e4809701ca1d1c1ff42219ebe001210ec48703ba3f9400f925504ee08fc4b7420f89ae231a102c09f04e614241cc40b5888209cc221407d84d64e5a03bc21d03e1007e00f80b500ba03dc13b80fb00ee01f401383c724ce081417f83030c0e22ac3ed420580ba02d41028309004e007c1e380f704ee03ec079807700fa1f6c4b793bf048210c46cf83810511081602e80b504ee009c00f83c700460d1c07b80fb01e601dc03e830f12de4efc1208c5b070e1a14345401f803e081407b827707f1046607b80fb01e6010e0218118840b19ec02e80b504ee081454593bf263a0c2400f83fb04fa46ec25a841e840b017405a8a8b040a0c0c81888aa840b017403e807701e603ec05a827701ee009c1a38a8b061e0814120896e840b19445fe942c803f007c07b802700b3325c403401f80ba02d407b8a8b04ee03ec079807700fa009c13e80590442081433d801f04ba40c410781f1043a1cfc0d641f183e2096412b8d6884bb017407b87530fb509060118937063a1e8c1a7947a803f008c1a3830906064a7c623868b003e51f449b87a30649081602e8a8b040a4c72110c05900ba02d407b8a8b00460d1c13b807700fa009c13e852b0a3a2444102931d25ba150c171875304420904701422180461e8c1fa420581ee0ed202cc05d016a03dc545834704ee09f402c852b0c0a31ac3019213263a3f8c4b7405980ba02d401180f30aa62a2c61d832901ee009c1b5805d04fa25bc0d6821d03da0fa4148830903e201646dc41f19be209546b641a78bda14fa05ac0b501ee125a0adc5ed178d02d617383d705ce03ec7f880b500ba09dc17380fb00ee01f413e81a70046056c5478a33152607c452f87a306961b7c3718327277e12442278a7e83e31bdc2e083330d360e220adc05d034e02d407b8277004e09f417b82f102b62a4452b8a4707160974543857f095207c42278a8083e318bc102415b80ba03ec173834b0dc61b7c37a81a705e2008c05a827700ee01f413e81f1144e294c2e685c10afe056c2f78a490fd61e8c1938767045a4efc1318491149d07c60d38221067a0ccc12e805d01f60b9c1a586df05ee008c079807700fa009c0f887a3064e0e2c19282d70ffa4ea20f8c05d016a09dc0f8812b13fd08860d38023016a09dc17380fb01e601dc03e8027050e07c40958220850f0d2c36f87a3064e0c9416b895e84bb09dc173943e84430bc402e802301ee09dc17380fb01e601dc03e827d044228c45038a5d14a608bc84e888905261e2c53e876506fa097453a42218dea0bc402e82770b8215fc1108a2913fe17342f787f30fda1f343eb84e3103619b488242218b82017413b82e702b6289c4fd8287287e179a0f8c2f700ba09f45128a4302b628da0d3c0b500ba09dc07d807700fa2884511805d04fa287c506885305ce0d2c36f86e302b6284c3d18327277e12442cd415b8b821bec2e683330d36056a05ac0b5096a0ca20adc7790cce0c8a086c2f305f609f40d38b10816b017407d80f300fa0bb40c985a7021a0bb40c9827705ce09f49b880b5169a2bd45a885cd0b821bdc30781b6816b0b9c9b882ed021a0c4407b827701f603cc03b807d04fa008c177815b016a2eec1498455180e0df42278c14816b09f403e807701e603ec07b82e704ee0bb4086937100460bbc0ad82ef0046074417385c1016a07c45ad40b5816a0c441498220816b170437b81930f7e0e4c40a80b516c508862e0831106fa113c5b281f1845e0c5a0adc31116ce) (ReplayFast.packedGroup 6 0x1963d7806700ca285a1f8d3f527f10ed64db89b486cf1e04647431386ce175a107c4cb23e20c4a0fbc20f1662137c5a541d78bb24f120e0d2671aad01ae229806a81f304ac24281d706d64bcc8b4803f03ee03e4484802309de017413e83c50aa21b44002830905fe16740a885630382528a0fbc1f703ad0eb692182ba834f00fc1da414992c200fc2a89413034e1d8402a943b004605221a8c00106b905260a480e0867f2b9c046871683af0a440eb827d0b460c2400241d782560d4401f808d05761414a5141a7a82611020bec3ad034d05de33e88dd080105862f982e7197904ce00f8750820305dc117905a81df09e49df40ad8a3a28042878133159e12bc291827d132a2a6c031850b03ae41d439687b9092a118c39887c90e661ca40b08377026a191c44883f1274a3dd434a84d501a2071455280ef068602b439586fd264204043fb84bb0bf250cc2bc857b15a21edc3d98f5702fa145c56b85cf067d148e0998acf0a1e12a4569853315a6142c2878133159e198454d8c370df6017450081d90cf1142e287852314022a6c17b850a8a47148c287413382662afc294899504fa116c56945298a5204ce29b8531132a143c54d851d1402018c1f8838127a63dd455281c902662ad432e8f3882670bec3249491026607ec93c453795a614c4299c45f132914c613e811901ba41841c0801f03ca3ee491783c88a1f14c456a8a9b0612143a235c5190a36162a0e0c4d5000e070423585e10d4d14c656a83d7132a14c422f8ad28a632b542988acd02b209f429489948a6309f422889948a53117455f452385f62a6a28eca9b03da142a11bc1e3028a0c34a0c82371215143e0f68aac8a1b1c0c001836d0d91142e0938aac89a701740118fa31faa01444608860899f1b3c31d80ce898b009404544c38916150c32f40e980a603a203dc2bb00f6044a260ccf504ae33ba259c04b089112c692084050de641da256c023258210341f0826da58212840e4940c818f00f4063826c848314ac30541a584820692042d26b01091296301860109fd123624b829f08cb026c8674119823230e222cc9ed12ad1136002802704fd112e22c8752886b0a4400242b984d208fa150c4f90c0a077c382834b28b60ae408d82a0810302041a5441f8246299220bc16702ca0012204c62b0c7a20f2202c04d20ed10062a785150a6d0fe601182f482e7008c41a40c7818e059c0b68548806300c417d8172806300c453b43f7806e25921fac05711e5089e1fa8528843308641138e0487eb08641138d6a87e326542288acc84e700e48f2801f20250706861846b099d023e1448b29164e2cac2d7805d26b6285404781c1103606c43e487c515f61cc413b8af10b9a09cc1c58b0b0502056a139cb2b162e1874331833e811f0fc458b8b2b00ba28540ec935b164e023c19987e3292a097426a84df164a2c7c139906d018211fc26043f180ba079459388b10306525406e80a518022fa21f7d12f08690f360578ac684e31b9c47841f58bbe09f41f6415b83a24a32021c15b03ea056c2da826b2452010a0fac689056e0e641fe86a5056e042416788d507fa07d40a0415b856e0424167834502b608161a383ee82b70b341388409205e09a40ad85f3288d07a62f883cc80870adc0f4820506060d1402186bf159609fa1f7cf3b11aa17c41d243eb8c2645fa1edc4b11d4101ce01d8072877332143594361821200f415b8360816b43849df80b4801b1764870800c876b109ca0241a78826069a15ac55105690ea6137907887470e8c12a82591da90e8e6e582571b350e7e020803d086d0a360578a9e84e71f441ee918e82b709cc146403384fa00142cc808a805f03dc0138a850a520e7c1d68033004e03ac30b815b0f2e10e4017439f804e03dc02d4395a4ce2fd21c9c9d706d6175a033c7af00ce01a44bf439184fa017450f438989524e92164c36b000509867bc817181ee05c2041c01f010509261cb93c3119d05d61a28fb9002d03567f193bf283e2392039c0510782021a00bc0170002008c13b81e504fa01cc079892d189a05d406a83b905b101ce0f28277068e008c03980170002017413e896f01ee0b640348c6480e709f41c4821f0a1201ca0bac02304fa2fac15d8c4d01ab0e2412140178002005c17f81ed0349005e1c88001004609dc02e81750726070c00b92670422447c10f84a320e22abc15d839514c9005e01182e700ba09f40798c65155e2b040e880d5089e2d745d385cd03f6005c130822d0492208200bc133089e1dac3b4877d0fae0b2479386d717ba005c20c8bde81ab2f6c5af8bab068603540fd81330e72412a0bac175072709f413b80010722079447d802301e62abc02e839312de09442d18395861209121c9c02304fa0e241218c4d12590e4613e85de87130174008802124aa026c3a84387804613f43608631117506d63b3877b0369065e1c3819714890e1e12b825919dd010e0f2804284cb04cc0fd80d300c61fa439387230efa1d9c16486db04c90df606786ce86c7105c2428dc485c31004a398417090a3c42072c0dd01c901f62da807c803b007417041cd838a07321a7c50921150b3e37682ce8693014c8de40d7803e035a192c02701150836095820c85d307a41744323806e19c217ac03d06910b86007873480ab159402a424b8252038210ed08d097d)) (q (ReplayFast.packedGroup 6 0x14641b8842f01f61ba483684cb237e224a07dc3dd1e7e4f1c0e2942681af0f740c482dd0d720dcc21640bf836e2d440da8aa1017e2d3413e89af015e0cf4307827915ea034c06b8b1b2522040439d40d781ae02fc5a6827d135e114459e870b08ae2cd422e8b2904f2176408b93bf01f61d8497b81c528f5045e05f8b4d036e2d440da8aa104fa26bc0578451167a1c2c22b8b3508ba2ca413c8af50bb20cf437c860f118a1abc5a481791882416413d873b0f7a045c25e86a92152124c5a140d7817e2d3413e89af08a22cf43858457166a117459482790bb2231425c80d701f6045e2ec8f4905ae1ab449240fba77e02d408b8f4881af06d405f8b4d04fa26bc2288225167902fe0db8b51036a2a8419e86f90c1e07542e084551936116c2278b3503ca2ca459e80d704ee007c06e8fb9065e2bd405580bf01f649dc58d8b490fa20f743578777108106de0db8b4d0462326a126c63f22fd08c63828350842f4b343148a70836f09f44d781b704fa26bc182827d135e085c22e8b28842f1c0c2ec88c5082210f414741b5842e326c0da8b4c842f09f45a6845b089e11545948b3d166a007c66a41b584fa26bc0da81b788ae2cd20dac27d135e231427b811b036a0dac21b80c30176114401590c1167906d613e88751651033605580cd20dd061e1f893f715f5055e10b8c55036a02b40f2818714f2085c53a85c110d2116c8dd827714c20374515801f01fa0cbc0ab871314b5055e05b80bd01ba0794881846929ba08c44118156836b07940c38a79042e29d42e086f709c6075419e845b237609dc53080dd1456007c07e85cd036e02ac1978a5b24ee440c5394187942e085c53a81b50afe160453b818714c106d61e28345036a29dc18a836c836b0db410b8a750df60f14173870505fe2934324837904ee28ac2e681b503f61fac3ff85ef0ce6093430986dd0d2e1b2a1e2c21726e231521bcc21718a9061e3188869030d0dd6382917f217a1b2a11fc23f0b0a004400c80831d75085e10b836d947607b450b421784fa085c095832d81961f6a10bc70b042e23bc1ed83090f09085e1ba85f1042e00141b683c314de111c0df832d042f0dd42cc81130be2163c50b82ff149a0db4537838127a6085c05a8a2b03f611621bac70b04fa25fc7a4845114dd0db613e845112fd0d9e5bb873686471f644f342f78982096412a8d3285c7175c1c9842c85af163c60642d38be21002130c64f0b1a15ca0b6c16702da073a107c1650809075ea0580f282031d9c3c3810081230a3c7ec80910d1d067e329884882eb1e041b38dc6827f16a4a5083ec81131a6c3a28420802f01740448277002e4efc06e832f038e49540ba40898cf609f404485a3061205d415d850502f6528a044c277002e0374044813f04a2000209fd2670ad6111a044c67b04ee0c0c13e85a306020224128935b05750226180830305a20b4c933931b057501a64c5806913bd021601184111f8d004e244801301e6004c38a80850a6a07d41c9838d10ee46349d0938d1bd61f9c35b879b21b610ac044408586d60214009871504c20e4c8c687db0746088c044c669100d02160098715010a02245d48392810b004c38a84891196021400f836b0445021624284890da2004c38a88cb08fe00ec01182d700320144027886b12be2cf45a88b4316520de475a8eb30d6e3aba009c013078243841b5801f078a00ec011808500f204fc7ba8443088e17749c88763116e257c2db413f810a04360118710810b004c1e0801f078a00ec011808520ae021e22188df088d0216009803b010a4304041408580260214011803b07820db4043801f0895021ea08883f08de1a7a042c36b003e00ec1d69340802700ec011810d03ae004c37686e30dd202141b8847f010e006402588a918e203dc09f820e810b067c4548f610dda00ec23f8611010a04242b483228027043401d802305c601cc011844128161a7c332812300250b8e21382e283af04342a9819f115215da042cfd5081a02e4042410d85ee146c1b881d7021a16a20ebc03b04fa075a17bc03b06ea0bdc1ee842500460a4403980870e96013402785d91ff220f446f92d709060fdc20f934089073b0c3cd92fe87ef246c87f8c9485ef00ec454808685c722a424887610e2241da162c3df193d043607b810d12dd092602884b283ff078c1a586e3004a008c0ff8249058a0b8c2bb81fe85c7078c1a5802303fe0924371802500ba210c97b89d6849300441fb41ff83fe0924007803900823e94241424980ba00942d481e306961b8c01182c5049107fe09181fe858b017400c8843278a275a124c02500ba008c1248835058a275a124c1e306961b8c012805d004625bc4eb902f0ec20f844a94111822209fa0ffc127000a0bdc0f1834b0dc207fc01c824905c63cda17bc127283a209c25181e306961b840128827097601740a282f689772e0c19e8aaa8493507401285a303c60d2c370882700ba00e49e190190492128c23882f785ee0cec4c9845f158d0bde59582f711c63dba251c5d301d909264658494828b051426984a283ff048c012941d0b46017401c93c3010e013c4138495119612242408487049207fa24ac49513b9020e041808684930174043804f0b46257c1248b5885c73e5c1718142895f059c0b6814c892b117c5f6445381b20012033c3250009) (ReplayFast.packedGroup 6 0x33c0428a3522a60b4c12783d1078e27a48bb807f02e20572042c4f50109033e02e8123019503062c28b71029902f617c8f6e816f03dc2324089804e16a41e1831280db01b45a780c1017e039405e84b5143e0224093833b1609022606080bf017a12d450f84a9168201b45a780e509c602dc4d681db024e2c1422b808925b62ccc58c8719168d02f60368b4f01ca138c06080bf016e206c3e387d7017a2c1419d86c31fc21a645a38cab019e0a2205ec0bd024e287a05ec06d169e039440d87c70e7a1f2439880c1017e02dc4d681db03622c1408180bc826713641ab40e581ca04ac54f40e5953e030405f8b0501ca0be40918a1e81cb01b45a78b050672030405f8619016e26b40728a1f0f1a43ec22e84d916662c9c5a380cf816e033a072c123153d033e0a78c3c819b1d0c3c780cd1881030605b85b700da2d3c37c80b7135a076c0118289187a0dac0a48b470d32030454f828d067a05e462084dd0e76184c3de82a920de2c441e990810eee1114072803d15ce19d457990610b96034c1a08b40818302dc61e828906d6008c27b9083085a0f7c3848057020101b60368419026501b60608a1f208a030450f8123153e033c09990c516322c1419b882706023f1c3688b11226e1a8c141806d1c9504ce05b85b6819f02dc27a85b6818302dc2db84f52766008c05b81530182033c4d6828d153e2c1419b8023016e054c06080cf153e02fc92d8b47135a1694a4640cf86d613d413f8705276a52f418790c502363fe49dd8fc70ab218ec35080cf07de3f2a060cb27016e11744d640b7816e2a7c1188b4f072200041eb80bf04ee06c425a81b915e62c143e487c50e621e1c84e80bd96320e2c0998b10816f08c45a781e50722017400083d704ee2bcc05b80bd01822c6411f8333045e382c0958c32818313dc85240bd80020e441eb80bf096a076413b835d0dc61b7c1188b4f166632ac0c087e3163243ac9df8491035902de000827715e60e441eb80bf096a07641ae86df04622d3c06080b7017a03c45998cab0302081c3f187c516321d9c91f822d103e098c59d41d183a206e425a877e801f003c00c8209109109961778264801b499c00642c782e2433a15cc05721990a762dc831e8537117422d898684c31f6c89782ba849301e40b941f7a77e4c0412441eb87360a720d4c05d04fa24320cec3631b91062e02b90a482b70ee461d400b8ca218e4384800a82670bcc0ad4021804200440f28132830313541fd818b033a52f438281df215a06a402b81ab030231c4863840a83970be405f419d8316048c0ce41a980ae108a0cec4d503160fec0fb818503be066e21180d900ae00120c5c7cf09aa138454e86a32176115454f404f9ffa30ac01d804f0055053e1b5814989d241f20a0c4f510f1040e27180af033503a602e818a81c3166404b40df856e042416780de812f1c1c1ec918c80f7275c1c983c880af068c08d812b00460674091803d01b2015c03d809710a2038441c82f501d2040c1e7838d034a275c5f585870e160524167868a8207008c03d809705ea00f40d1811b107203840ce812301b204ac08181a509ca0f22081c02300f6025c17a803d0352046c41c80e110a204ac02b81030a020b3c390814f08fe0e4c29c870b0be2050415d414f8a0219541b4848a8207008c03d809705ea00f40d181a9023620e40958057033a048c06c8149010e040a0a4c30f262240c41e4836b0509021ea1281ca80f7015c0d1819d024604ac011803d039e01ec187814f10460b4416a814b059a1d5c05d803d010e1ff41d64087850a140203dc1a3033a073c02b812301b206a408d8023284a1c2403d8c470d164f743c883f504ea0f3c043801713d20ae203dc07b08fe509402b812b00461a042a8814906d6103c1df81cb188a06b40f683e88397010c14d41498292005c1c681ed034901eea1281a3033a073c02b812301b206a4245807b016e02ec04e88d709360f2409f407b8e12068c0ce81cf00ae048c06c81a90236008c01e82f5103a0f2400b807b002e122c38481eb0be2072c23a82611dc616a2130c5f113ad07ae245802309860e6422385430d5621144eb407b8346067409180d90792008c345808713d2275a02bc1a3033a048c06c81a9023604ac011803d091212040f581cf00f6509438486310c4a18d4343867f1e6e0f4400b83050e8e0bd402b86870046021c1e882c704c2275a182c0230032027404d88d7099a1ae4a6e849d105e3f3c32d407b80460c3c0a788230176027404d807a83d7120424481a3033a048c06c811b0256008c01e81c9012e2144070883905ea03a443583c9060a0c3c20f838d17d6168c9f8945d20aa17c40f59040860b068c0ce812301b21224011809705ea0f2401e81a9023620e442880e101d21c24163826104fd0b1e33f802310be2374216813e857323b435d8c3c850f12a487a9017071109c612b933a842f008c10b42398a4211aa112c6df04e1012646e8048843303dc7af40fb8a3203ea04fc09f057101f62f8807c80eb005c29d401d838a01d200dc01b0039073601e81cc842b005c93741eb8a320a1a06fc1eb01bd06de10a81ce836b115c3cc41218432185a08ec54f0239045e0ea82c682030c5c11c40fb8a4a0e0a071c05d024101d60dd807480d7005c045402d81c601ac01640d78046275c1ee890301ae))) (q (q (ReplayFast.packedGroup 6 0x3722052d0e721e5024e2be8581017d001e003836b0f4d020604d8080810f05c4919402184fe090c9148020810308cc2848347051d01f638581150be901a624b866f00b1019e02e812302d605941ff816f03fe01e41f9403580ae4b4a019c00f006a0c2415f93df283a01a4019806680d31c241a581bb02120f5c80282a929a62464193847280cf003c01a8309057e0424384834b0376019c034852b00fa022415482a30d5a42842da829280fb14ac2188c4f11ba428432981ea80d3003c01a8309023a25bc18483d7001e0afc033941d004610c43198fe304d60a6418d888501160a4a01ac035283a0d6c0349043000900d60348035060601a4033941d0e120d140ae8081064a061c17b406980fa0f5a01ac035283a1c24034835b069608ac0de808720c60ff41d48358810f1c241a581bb283a0d6c38f82a9021249443fd860d022a0c9a034c10900ce507418180871e7610548318f8904561c7c969852b09162754340810903d2010c13f80952206309c27e40359c86227c03e80670aae14041d5818d0d0250743848023068a057419a8081064a00d41b287950f5a01a413f8acb09fe02464a7896e80d3507413c89d705120bb417b896f087217940c88063043e118414986a500d2170419c8a44810316642c8859704fe020404883c90112188421b40918b3209fc2cb85911d023eb41a98275039e25bc135829d052502069e9896f0bae09ac174843080fb019c3848023004e005c0f280150b220f240ae80810ea2240423d948880cf1c2421a830900ce07940ae84850101019e03383bf0b3209fc87085990725019e21a830908fe01043408303283a129c033858d04f212b41a284ff02ba02944b74067886a005c15a811080c3006400880828097066404e93a6801f012c00780e50142153c964859d288e4054002843500ce15940138c2b011243846138221006e077c08285f68097003c2f985f10122024c13e80e5014201f40028c2b02c6058486783c30a2a153c01182d7058a012c2dd843708f2018470188990469058e01185f30be2145403e82d701ca024405080050126032602585bb053d012e13e8c2b085a10c40f3804d009606848674093812602440b18d9f0be617c428a80230a9e01f405080050786327c072800f019205a401882c282d33dbc13e8bf68193024c04881631b3e01f405080050786003c0729031019205a40898f6e82d309f4615837b04f207e2064c09304fa003c07280c882c7008c2f985f10a2a01f416b85bb012625ba064c2851c05024e050800501ca09f40644091814210d203ec27d01ca02842ad400f8142003c0728032801f003c033c0a10899003e07280a100ce01f4050867d001e024c048811d81120012049c0e50142079c002409186d61644218825f012619f434180a10a9e05dc46e826f05bd01f60b185910a9e047474090e100fa028412f80930d060d2c0df8805020101f633e8683014201f4048416381ca0284033411d81420012072d41d03c602847f8854f024e40ec25286428143039418381630d0e153c964868702c640ec050868702c6008ca23811c81431a1c0b185a30d0e058c07280a1060e40ea050c54f01ca01740b18687074a511c964859d0ac6159405080e50d0e153c0b1805d06d6048c1d382c7086d058e06780e581ca09dc072868704fa511c0b1814d857648a43ed40e582c6062c01181690d0e0b9c309857501ca06042c7814d040e082426a81b105761f6c2328217035a02fa10bd38b042e095c10d8d52842f095c6ff420d857644c43ed420986d610b41f183df23860aea103c16902c60cb20d6c677202e0c2a0c0c6870a9e16740728169068a058c0c582ff030206b41b7847d0bc21f6c8b7914102a208f20d6c18101121a1c2a7820683031a1c2a7816902c6062c1b582bb0fb611941d3414787de0aea072c6870a9e039481d83a50b3a4b24a2381470ac61594050c023014103960c580230b1e0534072818082c7062c0118687035a18fc104884702c622aa104c54f0d0e40540d6818b0c7e0c3ca238c31115506b634382bd035903be077896e840f0e9c0c541b9931612d44fb41b185fe0dfa0d6d03b03031a1c8a98a350301051e0c5836b004605a4343854f09ea1c14856945b06fa47742b3830f05ca051c969843682c71a1c85d8163061d062e15e86870b461a1c2a785a1146a15842b2856327e2139c187931104c105a60b482bd0d0e13e40118a3522a6053481d4169857a1a1c2a7818b0b3a008c343814d02d2454a0c5c1df057a1a1c187818b0236470402b820c8303008c0a64169a15a0ec2050c5d708822fec0504167819e022a0aec05701d20912052c31d0a1100b6016827d014905362f982d2825b13e431886d0819f048c0f1805d02ce0ffc4b7808504f21c2c18684af27e2033a081c2170e6d033e2ea85f4818348a496793f10be902160608003060e0c3408183d10182000c183830d025a454c042827903c605a4067412d81821c2c18683070006040c10b85f482071c2c011858f0be2100449080e5825a0ec2060c0e5077e0302072c08504f2078c07281690e1617d42ea80ce81cb021413c870b03c6093c07240c1810a09e43858301061a078c0b3847f295e03044b740e5879e4ee42fa85c90baa27c4067c14d12dd021602e808506d6015c06540858e160c1c18680230006) (ReplayFast.packedGroup 6 0x25ea05cc001136502a600089a6814700044c5408f8002277a039c00113cd017600089c880b700044b940358002260a017c0011311009e00089b0804300044b8401f800227ca00bc001138d005600089aa80132614000c00103ba007c0048ebb20e203f42818023123900260008057004d00060138001005e002400b8277002a10ac24c802103ca00bc078802700ba00d2010c027005e002400080a1002a10ac0c6801f04ee09f401994472452005c1cb80eb054a11649a982d8802b00bc13b827d000200cca23922900e6528a000c027005e002405c8073002e007c13b8001002a07043d0805a802b009c0178009002e007c21583d08013002404784fd004e008401780a3115e005423d8ee72291028e08f802e811f008403980dd005e09dc19794a28043008c0478073004e005c00f8277000200bc13e92f30212528c6ab809b01520082047c27d004e005c00f8277000200bc04780230066511c9798021021203ea047c05d04fa46ec0048027002e007c13b8001079e499c9be80a30612094412384b50a25002604781e5005e45a40398277025a028c08c863f0a920024457412da8b644c4a514119805e009c00b801f04ee4bcc084933722d21c1402e838701460bfc08c863f0c8205442a286ca8233009c13e802f002e007c13b92f302124cdc0009447004203ee16c80db84361162051c17b005d01ce282807301b6037405140db8a0a135413b802f04fa036c05c811901f6246a08cc02f01b602e426a8277089e04645538add0b82136456c8ba5069e1c4c55c4119889e141426a827709c6136c60780fb869e440c10640db84fa046427184e117f101ce38284d501f6036c26a80fb005e02e426a80270e0a005c36786a30f4201ca07dc02f003e09dc013945b2262005c00092f302121b44050825081b700bc06d92cd08521b4206dc4f5004e005c06e802301f6133a000c001004d00be00f802f04fa079401980fd288e036c4b7402f805e007c013892d0001016e00f83cb00b5047644d8a64820b44bc2da838e81ff04141578b4a80ef01dc02c40f78516106c9be403586a600d2045c01f01150246048800f0205024605e917f04f2024449340f3819e009205ec0bd04fa4932072c219000902f605e86d081a7033c18740bd801e0602039c42d04a610da029c1e30ca20512005c05300e602f456393ab0016005c07289db16fe0f3419b815d1b29002e039800b276602f4005937113b60f34413805327562b1c0398b7f066e09146ca400b80a602f49d58ac700e62fbc19e80f301a6002c0ff89db079a15546ca40f3817a2b1c5f7833d0df207540298be720b2096412e400b801607fc53440e5817a2b1c0398309060e0bfc9d98bed14d22eac0e88bee8017497c255800b17c102f6091807314d203945de90a500ae04ac1ad8b7f17da497c05e40e594d20394095832b16fd03960958b7f00a62f9c0798bd109ae01cc072925f1d8503ce03980f317de04b4a2d92ab0d42048c534925f04c103ce09180f302562dfa079ca6900a62f9c26c8073054a0ce43c68bed0e1203cc5de90a5197a046c01a40f394d2014c5f384d906721e345f680e586220a94039811b284a3f745d540d7a1ae0a84368407380b601ca069c01707ae06a2039c5a900a62f9c27b8ac702f2276c0ed807317de1be426a893b13ae0f3419e93e711061374293873b0e821d0c2e285bf0f7a1ca483784bd07a6118c2fc844516be034c13d87e9026203fc24980d702aa119c5f087b70f66503ca3384a1027a145c1bb8bed0c8a080c2e886690abd035e09c813717c23d345d5407380e6276c00b937080e713d48e8405380a601ca047c6a309d63f1a039c9db00b7007c00b800480a703ac8e884e901ad013612b82551b5100ee0728cf4805f009c00f82771716005a013c005003f007c00b803b005e007ca498027198900ee0178027290e075a017d371004e017407980dd01ee018413b881f005e065413e845b00d900be02e801f009a03cc13b839524fe03dc01d802704fa014c017808f00b5014e14082db03dd013600f805d14ca0ca201dc27700ba00ec041807300c2013407b802701e607dc18c404d80a600ec00f802700ba018428880730106013407981d70dda047443288250501014e07b807300a64384079405380ba00ec041806101e607dc49840478f420f42015c42d086e0274995848b073e00ac1c2839c803b01640a58ed102ca4d940298047003a09c413f81a718b10596023801d0f522822029cea326ae014a023ced1141205a402c401d82ca004c0d68ed10a8e05940098a09003a15b40b280131a6203ac7c19353008e37bc3fc8eb082cb059469880f700b1059675183af00be3b44029c413035a014c8b1414b807203dc07a870d0106048c0b2816b07fd014e504801d84e2026c152803d02ba39b415382b11c9a3b4c3af801d1e6e052c4579005077a0a848178053033e454a0d6cb5726ca3b4402c8a090103099c1088080834316645d4404b87f609f4025923d274d066621984770861062e7a481f482ef05dc00240f581ea12c20c3c02311c241cc8df418180460d9a0b3c16702ef09f4262416784fa059a07ac123041e03d48674169813601f20b1c66f1e1905860078003000904762f2944e822b0a6c1764111939a13644e34109a4ce082a082c4b7055e136c55140e58452)) (q (ReplayFast.packedGroup 6 0x17203ac003148501ce0018b9680e3000c54140658006281a00fc003003d01860018ba280ab000c544404180062a4201dc003183500960018c228037000c5ce400d800604541b5815708ae1154098400785560802001c0070006003413c83d4801b05dc04c8279004a000c4b793bf00ea033c00d803b001a001c9ad8a6507ce0dc49f8943b043e066424e401b8036001a01dc2ff004b0154012803b0006082c079808b26fa0a2c12d9364804b010401240558076093a020c03b049e00ec3c4800d0076040c8a980070006176c00c8489184d009601d8025049e0692012c03b08da093c012403b8076001c006943b003500fe10d81f08077001c0078877001e00ec01281a48077000c05a896e804b00340018271050218641d1401b800609e4319400d82ee00cc3838f49042a0c0c00183e70415001e0038003016225bc00d800d05ed006e04c803f003600ec058802500aa0c0c020820280ab055c25a947f00c601ca01fc0b10076000c0b3806505ed00ee003870b031602c40038003007e00ec00d800704f2035402a403b8036001c13c8091016202640128003060600ec818926700ab02041014041800e000c02f83e6807f25bc006c06100f9001e2f88025007e001c006858d0b321a0409f805508f609b2006c03f0006001c2428d9f004a033c13c800d27e20f6c0a6400d800e121404b4007801a15440208127007e129c1cb858f08fe06a401280a104a604ac00380a502ae02b400d82030b320a4400181b104f20bfc559820905060cf43ed82650371010600680250082000c1a280bd06a6033c13c8071025d02f6012800d094e16640698345007e163c2a885f10be6037c0e281c9069208fc13481b6801b00fc0018d9f012e059c0fa940d021a000c00640b1819e0092052c00302e9026600187da812f065c012c03f000605dc00d80251b3e24fc04b8207086a058c0ce402582ee006c1018025012e081c17d80f302ad00960bb81a102ee006c10380251ede06d4133402582ee006c13c820904061c2c001852f004a081c00285f514f649fc14182f103f6379c12c8d66812f06840bb4081800603da01fc0ef000700fc0b380e1007e000c05880f30431000e001812b010e00fa001c00301a6020406793b913d200fc0b881d703ce494c03e91c121d648ca040c03f02e20b247bc4003807e02841488002807f001404080a1012e16542c78599019e09e416480a5007e03e40c08099045e0aea04cc0d328fa30bc11284fe812f09e404b8005010241e400c827c812f09e4040803327e248a400280cf05b2025c9ad814c812f0204019827927e248a406d4081812e001404c83d103d6030405e82cb010209e408e82ba817b02641e8870b1e9202f410540c1a77202641e8870b04f23d240608b8104a2082a05ec0bd0136094205ec07d04a102660028057007e032c04693b9085648bc04c818703f24ee405e8327019a528c12880fe83d7033c00241d1a86e08ba0cec40305c23c540ce41c18382003c0b2824307a107060b2800f0912121c13b81ef086e02741e383f92465038e950823080a708dc02940c781c6031a0b0c631117600cc62341598dfa0a1a089c05706c1014e186805281d3048c07440c780ae031a06ad11f219503360488212814f111405381c0819307fc11e404b89a20592018c0cd1025009601285950a5e006c21a800500c20f0c05885f30be248cc818824104de012c01c81eb08f610dc4f780310405012e002804b1ede03240e840b3a2f20a5c01140a5832e0f42042d2f7246500ee0de81132532029405985c70075006e38585d90bea16542c7815900360214016800501be0584a1d94a101aa069c4b741618bb217d400d8085005a05820cbc00f000502160428024805b00e4041400d84f210dc03281f5005a00340cb402380461b62000c001249900ae011802a8507000421f41118002044208ac0010229061e0008186850300043f341078002041a13fc001092906e600081b88283008c0a0427d80020ae203dc00100f5013e0008023009d04fe000813e84ef000417142718002436a137c02305ad099e0008322834f00040d3426380020cfa12ac001091909060118240818f000406340f5800203d2129c0230a19069600081a48497008c2044225804608920c7c001031d056e011815a848f008c125424380020e4a11fc023099108f6000855a846b00043d2410180460402119c0230e9108c600086d2845f0004142422d80021852115c00108e108a601186b88447000424f42218002320210fc0230a59085e000828882bf008c0af421180022b9a107c00107fd08360118c84841700041c6420980020ed2103c0010445080e000922280cb000403241f9800246fa0fbc00111d907be00085d683d7008c43541e98002270a0f2c00118e90776000859283af00047fe41d180022fda0e7c0010b6d07060118952837b000411a41ad800230f20d4c023112902660008098833f00043d44195804622120c0c001248505ee011883e82d700048f441698046123a0b2c00113ad055601183e482a3000486a41458002438a09ec023083904e60009004811b000404640c580020312065c001019504de000827e826300044c3412d800226f208fc0011399046600089ba821300044e240fd800225da07dc001135103c6000898c81d700044d040dd8002) (q (ReplayFast.packedGroup 6 0x41416c4003832600740018047010e209a023c0e90009000e00e800b001e064c00182450496021497b8046803b003c00580af12de014c00e83c7016a051200ec6310fb6003c02c83c1216e0334071801c80b30f441e781d107020512029c00f0a82012c0f88059072e054c8228017066e36640fe85ed02fa07cc009829505ed008617e80208083024c1df82910162438403d4035a7a60302005c00b0161007e02593ca803b01a43ed400b803e002c02980c900ba198405e801d006a095c1d94035806a002c00f8661017a014c02c81a70082026c0e380d2806b00d4020405d82de01aa020c00b00960254069400b824e007c33080bd001615fc00e804b019e02542228fe30082325a029c6610105013619b8016803f013407a804d00a6007c17581a701621114069401f8066007a026c01f00a6013417b83bb00660162026c0530fb60edc1d5805900260a44026405b857e390c00b40138026363412c8ea4803f014c22d845d003d014e0a68161011e02c4067812721c2014c025809326f9014e025808b042a0144029912b0241012e06f804a80af01346c64055a1c202c2025c03d12dd012600b834d039500860108156807b00f40ae8049039a09140ef84528093048c0f18417041d00f609580cb00920af443b830905fe03a401e80c5010e027404681f90162131c02589d501c203dc097811d067a0aec16c8a4500c61704083404b828a02c4071804a8093052c00240418082060c0dd81c3041d010602080050092077c09180d88093010400280e5016e078c20383268083010402b81bf0392083a020c0570272044c190403584d202c2018c45f00d900ae22f8008804704bc0108157004602ec05883f921c1008e010815721060452006c02102ae008c02a800d00ca0454841805700460154010800d00ca04540ab812f0186046c11986e31979003609784db02f200240578157022a003401580410df20cf488590590e761ef483784bd07a6118c2229421012e01c4249827a8057002405784db09ea00aca2d94c5188202641e9821c804700840ab80310046084401a82dd02920f741b88373045100d600484510101008e05d81df004604ba018c02102ae13a4219843707ba0512015c3370662005c12680988043115c004401b83da005a004c0ad003604540158021006a002426d81d50062028c1b584f500de5314a2d80ab07a6037425f908d20a500c60158021006a0024056833d0062439201ac0ad08aa04bc08a814f02ad00ae015802f83be0614276819a805700bc08a812b015a11540978157001a13dc015842d0c6a189410683df032a1cfa015c12f001a045c27b908300564cac86f81cd034604f41e4402f815a006c08a802f0012053c097402f805e016c01a8647037a04ac00b804901461864056869909b2017440987cd071206bc19c85ea80b704ac00b84f70092028c02d800909b20ce40b18ecc80bb012405184d90d3204ac00b8867005d016e0c2812902a9012601780ad009215fc02d4049a776003c27c80d701ba04ac00b832b0039006e22a8156802f02c409880ff002e01b402e81db026e02e4870844527a6006c1bb83e107be01cc06880ed021e188c03a80a500c20124413813f05ce0c0426d815907d60642052c05d02661f243dd8167211e0292068c01700e604dc02e8161283a1c2403080fd01f2018c09a81330f921cc408082e721f102e68358130804741b437484f1030a41ec1ee81290312091c0b48448802f117c01180ed0e12008c09b80ed026203fc08b8109029e005c0a0811f06d6042c07e81e5026a04341738317020214ac1ef815b088a10b406880b909ee0d0c7b2813e821b03b409880ff022e04240a780fd0282047c0888ce4821703fc0988137004603b40858317021a0404295815a8217008c0854117a7b64f6411c817a8047117c098813701fe0dac08b8381272a485c39f8923079204642ba805f00461a3407e411788be04c409b80ff029e005c1b58117298a04b426d8049027d04b609b813106d6045ca6283d309ea117c08486470cc208d407f814f002e3c7c2f681510f921f1440087bd087612fc309854d0259054609b81310a3e054409f411788be198411a816b026204dc07f814f0222005c08b84f71e3d045e08f8699022e04fa0b5c45f0b82047a0b3c2491f2d054627d80492135024e01980bc8107160c04940398072096412b814b1b0100e60a880390256095201cc039010639bc0f0893c82a3048c12a4049a97a054402480570b5901268568ff909e61c140ef8755009206aa0b2c4310205058e05185c10159023e04785c1001503f607e845f00e9023e005845f011d024e049806c82a313d427584f90ae2032c4b7400380060702025c0030095002e001800a822b000c08a41078006041a0a6c00304fd0226001808880db000c036407b800601ea0a2c0030485043e001810e827f000c1164137800608aa098c003044504be0018220824f000c10b411d800607da081c00303dd03fe00181e881f3000c1aa40f780060772079c003074903be00181ce81c3000c0d640df8006067a06dc003288d03560018c1881a7000c0b540cf80060592066c00302a103060018144817b000c2d140b1800604da056c003026102960018b6e8133000c52e4097800628c2048c003176502060018a7c80fb000c604405d8006) (ReplayFast.packedGroup 5 0x1a0004025803d00350006000800500120284001800680130024071800a8013000400280030912001e00080c702460044003818f1afd001618380168007000c002803d068a02c40048013002a0c2417f800f01b6006c4ea817f1e820064870896a8037000c01f82f6802b006c00440138012010400740098022000418380170026028400380091afd004e00080132542002a009c36b00150026003801107460964004400780220acc003401180060044009801703da0004002803306020812009c2b7001900460588003000a0d1c0078001060e0c04652826b02ba25ba007c04b000624b2006c003000900261568e4e8007019c00081ed0096000c00b830703c600240a5834b0dc2050c03b830703c60d2c36f941d0112003c04980f30862016c059839a8013012c0a5804100ed000e0a580030082013c03b400384e6052c03b802d00a2052c044896f00aa0b02000c06d08be002400184d9000203c4017801480070024000800303b2002c1cb806d006203c40ef804b0b8202c412f800d002e4f7c05f84b5089e1f8c6ff80a9074203ac0738f03071611a41a9838104e9003603685c106723b3427b80ee80130024036845f004d0006004800d0002009a006c003001603bc00081d900da170419e80b101c24f4c83580fb002a12ac12e400981de0bf48628003001213ec95581610d4202fc25a800b06d6051a004c161017e000c00484b5024a05749a04009800602fc25a80491edd000e004802313f200060008005000200f4057804b000601041458030800700f44b780b100063f8c00f81648007002c00083d1007a25bc1e48033001e036c0588043031a02bc02b82f7009607c402287db0476507c00683810e360fec001806300220e140af8173061d00467cb802b01a90036613810280070e5c05f84b50051000600580af08be115c22880010066012c0c980b100da000ca438227006e098a001c19306120134006400188be000400581930162000c08e80250bca4f4c042803b09521f6a001c45f001601b4058845108ae017c057804b03a6064c19e800d0006206c29387cb03662e7a006c3970096021c00981f103fa310c1e18d8e800700e4001800d00f201fc0f1801101820bc42548091292e01f2008c0e7014e0252001c15305f600d406a400180061c148bf80010d9600f44b78375013e0a7400c850700590006001917f0e0a002c0c9813b0da2001400e8047002200044b74011868a1c14365917f06ea027c14e801106be05b401040478e0a1b2c350917f04c21b4409d816102a6018c01e896f06ea1c7c23d929905fa4b54081401d85ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31252 : (runProg 6 (evenMask 217) (s31252,get4 s31252 0) p31252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h40 h48 h74 h82 h84 h86 h88 h94 h96 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,Z4912,Z934,Z934⟩,⟨(R u40 Z1927 40),Z5810,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2940 113),(R Z7391 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z185,(R Z4124 u84 84),Z185,Z185⟩,⟨Z1235,Z5035,Z1235,Z1235⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z6408 u94 94),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨Z3106,Z7657,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z424 1),Z4410,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1426 96),(R Z5229 u84 84),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6776,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7788 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4743,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1796,Z5549,Z1796,Z1796⟩,⟨Z2666,(R Z6971 u94 94),Z2666,Z2666⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3907 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,(R Z4935 u84 84),Z979,Z979⟩,⟨Z1943,Z5868,Z1943,Z1943⟩,⟨(R Z2991 u42 42),(R Z7448 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z233 65),Z4186,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1286,(R Z5071 u84 84),Z1286,Z1286⟩,⟨(R Z2238 u108 108),Z6492,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7693 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u74 Z497 74),Z4478,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5269 u84 84),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2529 113),(R Z6824 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,(R (R Z7846 u108 108) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z706,(R Z4772 u84 84),Z706,Z706⟩,⟨(R u40 Z1824 40),Z5584,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2697 u84 84),Z6995,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3644⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4020,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1071 u86 86),Z4974,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2024 u104 104),Z6052,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3011 106),(R Z7576 u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z288,(R Z4236 u84 84),Z288,Z288⟩,⟨Z1341,Z5149,Z1341,Z1341⟩,⟨Z2327,Z6568,Z2327,Z2327⟩,⟨Z3201,(R Z7719 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z543 79),Z4584,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5300 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6846 u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3455⟩,⟨⟨(R u79 Z746 79),Z4817,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1848,Z5678,Z1848,Z1848⟩,⟨(R u22 Z2768 22),(R Z7028 u108 108),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3746⟩⟩,⟨⟨⟨Z155,Z4074,Z155,Z155⟩,⟨(R Z1151 u24 24),Z5012,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z2053 40),Z6272,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3071,(R Z7626 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),Z4362,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1390 u95 95),Z5181,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u48 Z2363 48),(R Z6696 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3249 127),(R Z7743 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z590,Z4686,Z590,Z590⟩,⟨(R Z1733 u42 42),Z5473,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2621 113),(R Z6883 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3506⟩,⟨⟨(R u79 Z789 79),Z4868,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1901,Z5776,Z1901,Z1901⟩,⟨(R u127 Z2849 127),(R Z7338 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,Z4919,Z960,Z960⟩,⟨Z1931,Z5825,Z1931,Z1931⟩,⟨(R u113 Z2953 113),(R Z7418 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4138,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1247,Z5048,Z1247,Z1247⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6428,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3115,(R Z7676 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4420,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u96 Z1433 96),(R Z5234 u84 84),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6783,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7806 u118 118),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4749,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1800,Z5556,Z1800,Z1800⟩,⟨Z2671,Z6979,Z2671,Z2671⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3978,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z986 18),Z4954,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1959,Z5968,Z1959,Z1959⟩,⟨(R u106 Z2997 106),(R Z7463 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z244,(R Z4200 u84 84),Z244,Z244⟩,⟨Z1292,Z5100,Z1292,Z1292⟩,⟨(R u48 Z2248 48),(R Z6512 u94 94),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3163 127),(R Z7697 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4502,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨(R Z1499 u95 95),(R Z5275 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2533 113),(R Z6829 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3395⟩,⟨⟨(R u74 Z715 74),(R Z4778 u84 84),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1828,Z5611,Z1828,Z1828⟩,⟨(R u49 Z2706 49),(R Z6999 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 (R u18 Z1081 18) 22),Z4979,(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2029,Z6072,Z2029,Z2029⟩,⟨(R u63 Z3025 63),(R (R Z7583 u94 94) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4250 u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1366,Z5155,Z1366,Z1366⟩,⟨Z2341,Z6588,Z2341,Z2341⟩,⟨(R Z3224 u118 118),(R (R Z7726 u94 94) u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z551 79),Z4600,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5305 u84 84),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u49 Z2549 49),(R Z6858 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3462⟩,⟨⟨(R u79 Z751 79),Z4823,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5705,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2774,(R Z7034 u118 118),Z2774,Z2774⟩,Z3760⟩⟩,⟨⟨⟨Z161,Z4086,Z161,Z161⟩,⟨(R u88 Z1158 88),Z5018,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2108 u42 42),(R Z6288 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3085,(R (R Z7638 u94 94) u108 108),Z3085,Z3085⟩⟩,⟨⟨Z349,Z4370,Z349,Z349⟩,⟨Z1396,Z5186,Z1396,Z1396⟩,⟨(R u106 Z2379 106),Z6715,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3254 127),(R Z7754 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z599,Z4708,Z599,Z599⟩,⟨(R Z1737 u42 42),Z5511,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2632 113),(R Z6921 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3538⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4878,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z5781,Z1911,Z1911⟩,⟨Z2859,(R Z7343 u94 94),Z2859,Z2859⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z965 u84 84),(R Z4924 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1935 40),Z5835,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2961,Z7431,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z201 1),Z4155,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1262,Z5055,Z1262,Z1262⟩,⟨Z2192,(R Z6452 u94 94),Z2192,Z2192⟩,⟨(R Z3121 u108 108),(R Z7681 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4448,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R Z5244 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R Z6807 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,Z7812,Z3324,Z3324⟩⟩,⟨⟨Z669,Z4755,Z669,Z669⟩,⟨Z1814,Z5563,Z1814,Z1814⟩,⟨Z2681,(R Z6986 u94 94),Z2681,Z2681⟩,Z3620⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3994,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u22 Z1026 22),Z4963,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5992,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u106 Z3003 106),(R Z7480 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z262,(R Z4214 u84 84),Z262,Z262⟩,⟨(R u18 Z1303 18),Z5112,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u48 Z2259 48),(R (R Z6528 u94 94) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3175,(R Z7702 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z512,Z4512,Z512,Z512⟩,⟨(R u22 Z1508 22),(R Z5280 u84 84),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2537 113),(R Z6836 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3434⟩,⟨⟨(R u15 Z731 15),(R Z4783 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1832,Z5623,Z1832,Z1832⟩,⟨(R u49 Z2719 49),Z7010,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1085 22),Z4985,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6100,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z3050 127),(R Z7587 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z300,Z4322,Z300,Z300⟩,⟨Z1375,Z5160,Z1375,Z1375⟩,⟨Z2345,(R Z6612 u108 108),Z2345,Z2345⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7730 u94 94) u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z562,Z4620,Z562,Z562⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5312 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6875 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3488⟩,⟨⟨(R u15 Z759 15),Z4836,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5758,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u63 Z2824 63),(R Z7302 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3764⟩⟩,⟨⟨⟨Z166,Z4100,Z166,Z166⟩,⟨Z1168,Z5023,Z1168,Z1168⟩,⟨(R u106 Z2115 106),Z6312,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3092,(R Z7642 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u88 Z382 88),Z4384,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1403,(R Z5212 u84 84),Z1403,Z1403⟩,⟨Z2383,(R Z6726 u108 108),Z2383,Z2383⟩,⟨(R u127 Z3260 127),(R (R Z7761 u108 108) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z608,Z4733,Z608,Z608⟩,⟨(R u106 Z1755 106),Z5519,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2636 113),(R Z6935 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3553⟩,⟨⟨(R u22 (R u18 Z877 18) 22),Z4892,(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1918,Z5788,Z1918,Z1918⟩,⟨(R u88 Z2892 88),(R (R Z7351 u94 94) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z972 18),(R Z4929 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u40 Z1939 40),Z5860,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2978,(R Z7440 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z225 65),Z4172,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1268,(R Z5063 u84 84),Z1268,Z1268⟩,⟨Z2229,Z6472,Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R Z7688 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z4464,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨Z1490,(R Z5255 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2525 113),(R Z6816 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,(R (R Z7835 u108 108) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R Z694 u10 10),Z4765,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u40 Z1819 40),Z5575,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2690,(R (R Z6990 u94 94) u118 118),Z2690,Z2690⟩,Z3637⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4010,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1049 u17 17),Z4969,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1977,(R Z6024 u118 118),Z1977,Z1977⟩,⟨(R u106 Z3007 106),(R Z7486 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z277,(R Z4224 u84 84),Z277,Z277⟩,⟨Z1318,Z5130,Z1318,Z1318⟩,⟨Z2300,Z6548,Z2300,Z2300⟩,⟨Z3196,(R (R Z7707 u94 94) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z530 15),Z4568,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u22 Z1518 22),(R Z5286 u84 84),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2541,Z6842,Z2541,Z2541⟩,Z3449⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4811,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1836 40),Z5650,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2744 113),(R Z7014 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4066,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),Z4992,(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R u40 Z2046 40),(R Z6252 u94 94),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3061 127),Z7611,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4346,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1382,Z5167,Z1382,Z1382⟩,⟨(R u48 Z2351 48),(R Z6668 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3238 63),(R Z7736 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z586 u10 10),Z4644,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5429,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6879 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3496⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4863,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1894,Z5763,Z1894,Z1894⟩,⟨(R u127 Z2840 127),Z7324,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3791⟩⟩,⟨⟨⟨Z176,Z4116,Z176,Z176⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5028,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u106 Z2168 106),(R Z6332 u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3096,Z7648,Z3096,Z3096⟩⟩,⟨⟨(R u88 Z393 88),Z4398,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1410,(R Z5223 u84 84),Z1410,Z1410⟩,⟨(R u106 Z2393 106),Z6767,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7766 u118 118),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4738,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1770,Z5543,Z1770,Z1770⟩,⟨Z2656,Z6942,Z2656,Z2656⟩,Z3566⟩,⟨⟨Z917,(R Z4904 u84 84),Z917,Z917⟩,⟨Z1923,Z5795,Z1923,Z1923⟩,⟨(R u49 Z2920 49),(R Z7383 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z4913,Z935,Z935⟩,⟨(R u40 Z1928 40),Z5814,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2943 113),Z7392,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4130,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1236,Z5044,Z1236,Z1236⟩,⟨(R u106 Z2179 106),Z6412,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3108,(R Z7662 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z426 1),Z4414,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1427 96),(R Z5230 u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6777 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z7789 u108 108) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4745,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1797,Z5550,Z1797,Z1797⟩,⟨Z2667,Z6972,Z2667,Z2667⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3915,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,(R Z4936 u84 84),Z980,Z980⟩,⟨Z1944,Z5872,Z1944,Z1944⟩,⟨Z2992,Z7450,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z237 65),Z4188,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1287,(R Z5072 u84 84),Z1287,Z1287⟩,⟨(R Z2240 u108 108),(R Z6496 u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),(R Z7694 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4480,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5271 u84 84),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2530 113),Z6825,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,(R Z7847 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u74 Z708 74),(R Z4774 u84 84),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u40 Z1825 40),Z5585,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2698 u84 84),(R Z6996 u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3647⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,⟨(R Z1072 u86 86),Z4976,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2025 u104 104),Z6056,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3013,Z7577,Z3013,Z3013⟩⟩,⟨⟨Z291,(R Z4242 u84 84),Z291,Z291⟩,⟨Z1343,Z5151,Z1343,Z1343⟩,⟨Z2329,Z6572,Z2329,Z2329⟩,⟨Z3203,(R (R Z7723 u94 94) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z544 79),Z4586,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5301 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),Z6847,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3456⟩,⟨⟨(R u79 Z747 79),Z4818,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1854,Z5685,Z1854,Z1854⟩,⟨(R u22 Z2769 22),(R (R Z7029 u108 108) u118 118),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3756⟩⟩,⟨⟨⟨Z158,Z4076,Z158,Z158⟩,⟨(R Z1153 u24 24),Z5013,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,(R Z6276 u108 108),Z2083,Z2083⟩,⟨Z3073,Z7629,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z343 79),Z4364,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1392 u95 95),Z5182,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u48 Z2364 48),Z6700,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3250 127),Z7744,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z591 u10 10),Z4688,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R Z1734 u42 42),Z5479,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2622 113),Z6917,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3517⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4870,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1905,Z5777,Z1905,Z1905⟩,⟨(R u127 Z2850 127),Z7339,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,Z4920,Z961,Z961⟩,⟨Z1932,Z5826,Z1932,Z1932⟩,⟨(R u113 Z2955 113),(R Z7423 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4140,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1248,Z5049,Z1248,Z1248⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6432 u108 108),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z3118 u108 108),(R Z7678 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4422,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1436,(R Z5237 u84 84),Z1436,Z1436⟩,⟨(R u49 Z2509 49),(R Z6788 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7808 u108 108),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4750,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1809,Z5557,Z1809,Z1809⟩,⟨Z2673,(R Z6980 u118 118),Z2673,Z2673⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3982 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z990,Z4957,Z990,Z990⟩,⟨Z1968,Z5980,Z1968,Z1968⟩,⟨Z2998,(R Z7466 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z247,(R Z4202 u84 84),Z247,Z247⟩,⟨(R u18 Z1293 18),Z5105,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u48 Z2249 48),(R (R Z6516 u94 94) u108 108),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3164 127),(R Z7699 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4506,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨(R u22 Z1505 22),(R Z5276 u84 84),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2534 113),(R Z6830 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3430⟩,⟨⟨(R Z721 u94 94),(R Z4779 u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u40 Z1829 40),Z5614,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2707 49),Z7000,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4046,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),Z4981,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6080,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u63 Z3037 63),(R Z7584 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4252 u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1369,Z5156,Z1369,Z1369⟩,⟨Z2342,(R Z6596 u118 118),Z2342,Z2342⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7727 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4604,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5306 u84 84),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6872 u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3463⟩,⟨⟨(R u79 Z753 79),Z4824,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1867 u104 104),Z5707,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2806,(R Z7036 u118 118),Z2806,Z2806⟩,Z3761⟩⟩,⟨⟨⟨Z163,Z4088,Z163,Z163⟩,⟨(R u88 Z1159 88),Z5019,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2110 106),Z6292,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3086,(R Z7639 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z353,Z4372,Z353,Z353⟩,⟨Z1397,Z5190,Z1397,Z1397⟩,⟨(R u106 Z2380 106),Z6716,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3255 127),(R Z7757 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u74 Z602 74),Z4724,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u106 Z1749 106),Z5512,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2633 113),Z6929,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3539⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4880,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,Z5782,Z1912,Z1912⟩,⟨(R u40 Z2865 40),(R (R Z7348 u94 94) u108 108),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z4925 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1936 40),Z5836,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2965,(R Z7432 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z207 1),Z4156,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1264,Z5056,Z1264,Z1264⟩,⟨Z2193,Z6456,Z2193,Z2193⟩,⟨(R Z3122 u108 108),(R Z7683 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4450,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,(R Z5245 u84 84),Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z6808,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,(R Z7813 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z671,Z4758,Z671,Z671⟩,⟨Z1815,Z5564,Z1815,Z1815⟩,⟨Z2684,(R (R Z6987 u94 94) u108 108),Z2684,Z2684⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3996,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1027 22),Z4964,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5996,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3004,(R (R Z7481 u108 108) u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u22 Z263 22),(R Z4216 u84 84),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u18 Z1306 18),Z5113,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u48 Z2260 48),(R Z6532 u94 94),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3177,(R (R Z7703 u94 94) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),Z4556,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u22 Z1509 22),(R Z5282 u84 84),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2538 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3436⟩,⟨⟨(R u15 Z732 15),Z4799,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1833,Z5629,Z1833,Z1833⟩,⟨(R u113 Z2738 113),(R Z7011 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4054 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1086 22),Z4988,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z6236,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u127 Z3051 127),(R Z7592 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4330,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1376,Z5162,Z1376,Z1376⟩,⟨Z2347,(R Z6624 u118 118),Z2347,Z2347⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7731 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z565,Z4628,Z565,Z565⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5421,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z6876 u108 108) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3489⟩,⟨⟨(R u15 Z760 15),Z4848,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z5759,Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z7304,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3765⟩⟩,⟨⟨⟨Z167,Z4104,Z167,Z167⟩,⟨Z1171,Z5024,Z1171,Z1171⟩,⟨(R u106 Z2116 106),Z6316,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3093,Z7643,Z3093,Z3093⟩⟩,⟨⟨(R u88 Z385 88),Z4386,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1404,(R Z5219 u84 84),Z1404,Z1404⟩,⟨Z2384,Z6728,Z2384,Z2384⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7762 u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4734 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u106 Z1756 106),Z5520,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2645,Z6937,Z2645,Z2645⟩,Z3555⟩,⟨⟨(R u22 (R u18 Z881 18) 22),Z4901,(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨Z1919,Z5790,Z1919,Z1919⟩,⟨(R u88 Z2903 88),(R Z7352 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z973 18),(R Z4931 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u40 Z1940 40),Z5861,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2986 u42 42),(R Z7441 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z226 65),Z4178,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1282,(R Z5064 u84 84),Z1282,Z1282⟩,⟨Z2230,(R Z6476 u108 108),Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R Z7689 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z4466,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1491,(R Z5256 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2526 113),Z6817,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z7836 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z695,Z4766,Z695,Z695⟩,⟨Z1820,Z5576,Z1820,Z1820⟩,⟨Z2694,(R Z6991 u94 94),Z2694,Z2694⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4012,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1063,Z4970,Z1063,Z1063⟩,⟨(R u40 Z1978 40),Z6028,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 Z3008 106),(R Z7567 u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z282,(R Z4230 u84 84),Z282,Z282⟩,⟨(R u74 Z1324 74),Z5136,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2302,(R Z6552 u108 108),Z2302,Z2302⟩,⟨Z3197,(R Z7708 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z531 15),Z4579,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1519,(R Z5289 u84 84),Z1519,Z1519⟩,⟨(R u49 Z2542 49),(R Z6843 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3451⟩,⟨⟨(R u79 Z742 79),Z4813,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1837 40),Z5652,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2745 113),(R Z7022 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1096 22),Z4993,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6256,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u127 Z3062 127),Z7622,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4348,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1387,Z5169,Z1387,Z1387⟩,⟨(R u48 Z2352 48),Z6672,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3241 63),Z7738,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z587 u10 10),Z4648,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5441,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),Z6880,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3498⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4865,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1896,Z5765,Z1896,Z1896⟩,⟨(R u127 Z2841 127),(R Z7327 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3793⟩⟩,⟨⟨⟨Z178,Z4118,Z178,Z178⟩,⟨(R u88 Z1218 88),Z5030,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z6344 u118 118),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z3097,Z7649,Z3097,Z3097⟩⟩,⟨⟨(R u88 Z396 88),Z4400,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1414,(R Z5225 u84 84),Z1414,Z1414⟩,⟨Z2394,(R Z6768 u94 94),Z2394,Z2394⟩,⟨(R u63 Z3269 63),(R Z7768 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4739,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1787,Z5545,Z1787,Z1787⟩,⟨Z2662,Z6943,Z2662,Z2662⟩,Z3572⟩,⟨⟨Z922,Z4906,Z922,Z922⟩,⟨Z1924,Z5802,Z1924,Z1924⟩,⟨(R u49 Z2921 49),(R Z7388 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z940 u17 17),Z4916,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1929,Z5815,Z1929,Z1929⟩,⟨(R u113 Z2947 113),(R Z7395 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z189,Z4134,Z189,Z189⟩,⟨Z1238,Z5045,Z1238,Z1238⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6416,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3110,(R Z7665 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4416,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1430,(R Z5232 u84 84),Z1430,Z1430⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6781,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7790 u108 108),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4746,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1798,Z5551,Z1798,Z1798⟩,⟨Z2668,Z6974,Z2668,Z2668⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3974,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u18 Z984 18),Z4952,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1955,Z5874,Z1955,Z1955⟩,⟨(R u106 Z2994 106),(R Z7451 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4194 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1288,Z5093,Z1288,Z1288⟩,⟨Z2241,(R Z6497 u94 94),Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R (R Z7695 u94 94) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4490,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5272 u84 84),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2531 113),Z6826,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,(R (R Z7848 u108 108) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u74 Z710 74),(R Z4775 u84 84),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1826,Z5586,Z1826,Z1826⟩,⟨(R Z2699 u84 84),Z6997,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4038,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),Z4977,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2027 u104 104),(R Z6060 u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3018,(R Z7578 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R Z294 u86 86),(R Z4246 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1356,Z5152,Z1356,Z1356⟩,⟨Z2330,Z6580,Z2330,Z2330⟩,⟨Z3209,(R (R Z7724 u94 94) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z545 79),Z4590,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5302 u84 84),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2547 49),(R Z6851 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3458⟩,⟨⟨(R u79 Z748 79),Z4820,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1860,Z5696,Z1860,Z1860⟩,⟨(R u22 Z2771 22),Z7031,(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3758⟩⟩,⟨⟨⟨Z159,Z4082,Z159,Z159⟩,⟨(R Z1154 u24 24),Z5015,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),Z6280,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3074,Z7631,Z3074,Z3074⟩⟩,⟨⟨(R u79 Z344 79),Z4366,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1393 u95 95),Z5184,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2368,(R Z6704 u118 118),Z2368,Z2368⟩,⟨(R u127 Z3251 127),Z7745,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u74 Z593 74),Z4692,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1735,Z5486,Z1735,Z1735⟩,⟨(R u113 Z2623 113),Z6919,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3531⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4873,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1906,Z5778,Z1906,Z1906⟩,⟨(R u127 Z2852 127),Z7340,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3874,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z963,(R Z4922 u84 84),Z963,Z963⟩,⟨Z1933,Z5827,Z1933,Z1933⟩,⟨(R u113 Z2956 113),Z7424,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4142,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1259 u17 17),Z5050,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2189,(R Z6444 u118 118),Z2189,Z2189⟩,⟨Z3119,(R Z7679 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z446 65),Z4432,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1439 96),(R Z5238 u84 84),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u49 Z2510 49),Z6790,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,(R (R Z7810 u108 108) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),(R Z4751 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1812,Z5558,Z1812,Z1812⟩,⟨Z2678,(R Z6982 u94 94),Z2678,Z2678⟩,Z3595⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z3984 u84 84),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1023,Z4958,Z1023,Z1023⟩,⟨(R (R Z1971 u104 104) u118 118),Z5984,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u106 Z3001 106),(R Z7474 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u22 Z250 22),(R Z4204 u84 84),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u18 Z1297 18),Z5106,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2251,(R Z6520 u94 94),Z2251,Z2251⟩,⟨(R u127 Z3165 127),(R (R Z7700 u94 94) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4508,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1506,(R Z5277 u84 84),Z1506,Z1506⟩,⟨(R u113 Z2535 113),(R (R Z6834 u94 94) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3432⟩,⟨⟨(R u15 Z727 15),(R Z4781 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z1830 40),Z5615,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2712 49),Z7001,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),Z4982,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z6084 u108 108),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u127 Z3045 127),(R Z7585 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4314,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1370,Z5157,Z1370,Z1370⟩,⟨Z2343,Z6600,Z2343,Z2343⟩,⟨(R Z3226 u94 94),(R (R Z7728 u94 94) u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4612,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1659,(R Z5310 u84 84),Z1659,Z1659⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6873,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3464⟩,⟨⟨(R u79 Z755 79),Z4825,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1868 u108 108),Z5753,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2815 63),Z7295,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3762⟩⟩,⟨⟨⟨Z164,Z4092,Z164,Z164⟩,⟨(R u88 Z1161 88),Z5020,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2112 106),Z6300,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3087,(R Z7640 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u40 Z366 40),Z4374,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1398,Z5191,Z1398,Z1398⟩,⟨(R u106 Z2381 106),Z6719,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3257 127),(R Z7759 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u74 Z603 74),Z4726,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u106 Z1752 106),Z5515,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2634 113),(R Z6930 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3540⟩,⟨⟨(R u22 (R u18 Z875 18) 22),Z4881,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1913,Z5786,Z1913,Z1913⟩,⟨(R u40 Z2871 40),(R Z7349 u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z4927 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1937 40),Z5837,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2966,(R Z7434 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z213 1),Z4160,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1265,(R Z5059 u84 84),Z1265,Z1265⟩,⟨(R Z2212 u47 47),Z6460,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3123 u108 108),(R Z7685 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4452,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,(R Z5246 u84 84),Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z6812,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R Z7815 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R Z692 u10 10),Z4759,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1817,Z5565,Z1817,Z1817⟩,⟨Z2685,(R Z6988 u94 94),Z2685,Z2685⟩,Z3633⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3998,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u22 Z1031 22),Z4966,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R Z1975 u118 118),Z6008,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u106 Z3005 106),(R Z7482 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4218 u84 84),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1311 u10 10),Z5118,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u48 Z2261 48),Z6536,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3184,(R Z7704 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z519 15),Z4560,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,(R Z5283 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2539 113),(R Z6838 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3437⟩,⟨⟨(R u15 Z735 15),Z4804,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1834,Z5630,Z1834,Z1834⟩,⟨(R u113 Z2739 113),Z7012,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),Z4989,(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6244,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u127 Z3056 127),Z7596,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4332,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1377,Z5163,Z1377,Z1377⟩,⟨Z2348,Z6628,Z2348,Z2348⟩,⟨(R u63 Z3233 63),(R (R Z7732 u94 94) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z574,Z4638,Z574,Z574⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5422,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6877 u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3493⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4859,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1873,Z5760,Z1873,Z1873⟩,⟨(R u127 Z2834 127),(R Z7305 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3771⟩⟩,⟨⟨⟨Z172,Z4112,Z172,Z172⟩,⟨(R Z1181 u95 95),Z5026,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2135,Z6320,Z2135,Z2135⟩,⟨Z3094,Z7644,Z3094,Z3094⟩⟩,⟨⟨Z390,Z4388,Z390,Z390⟩,⟨Z1408,(R Z5220 u84 84),Z1408,Z1408⟩,⟨(R u106 Z2391 106),(R Z6729 u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3265 63),(R Z7764 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z618,Z4736,Z618,Z618⟩,⟨Z1761,Z5522,Z1761,Z1761⟩,⟨Z2647,Z6940,Z2647,Z2647⟩,Z3560⟩,⟨⟨(R u22 (R u18 Z882 18) 22),Z4902,(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨Z1920,Z5793,Z1920,Z1920⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7357 u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z974 18),(R Z4932 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1941,Z5862,Z1941,Z1941⟩,⟨(R Z2989 u42 42),(R (R Z7442 u94 94) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),Z4182,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1283,(R Z5068 u84 84),Z1283,Z1283⟩,⟨(R Z2236 u108 108),Z6480,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),(R Z7691 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4468,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1492,(R Z5257 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2527 113),(R Z6818 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3355,(R Z7843 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u74 Z702 74),(R Z4770 u84 84),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1821,Z5578,Z1821,Z1821⟩,⟨(R Z2695 u84 84),Z6992,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3641⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4016,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1065,Z4971,Z1065,Z1065⟩,⟨(R u40 Z1983 40),Z6040,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z3009,(R Z7573 u108 108),Z3009,Z3009⟩⟩,⟨⟨Z284,(R Z4232 u84 84),Z284,Z284⟩,⟨(R u74 Z1330 74),Z5137,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R Z2318 u47 47),Z6556,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3199,(R Z7711 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z536,Z4580,Z536,Z536⟩,⟨(R u22 Z1520 22),(R Z5290 u84 84),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2543 49),Z6844,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3452⟩,⟨⟨(R u79 Z743 79),Z4814,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1838,Z5669,Z1838,Z1838⟩,⟨(R Z2750 u118 118),(R Z7025 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3733⟩⟩,⟨⟨⟨Z139,Z4070,Z139,Z139⟩,⟨(R (R u22 Z1100 22) u24 24),Z4999,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6260,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u127 Z3063 127),(R Z7623 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4350,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1388 u95 95),Z5171,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2358,(R (R Z6684 u108 108) u118 118),Z2358,Z2358⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7739 u118 118),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z588 u10 10),Z4676,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5465,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6881 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3500⟩,⟨⟨(R u79 Z786 79),Z4866,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1899,Z5766,Z1899,Z1899⟩,⟨(R u127 Z2846 127),(R Z7332 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3794⟩⟩,⟨⟨⟨Z180,Z4120,Z180,Z180⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5033,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u106 Z2170 106),Z6348,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3099,(R Z7650 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R Z401 u104 104),Z4402,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1416 u32 32),(R Z5226 u84 84),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R Z2398 u112 112),(R Z6774 u108 108),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7774 u118 118),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z643,Z4741,Z643,Z643⟩,⟨Z1788,Z5546,Z1788,Z1788⟩,⟨Z2664,(R Z6944 u118 118),Z2664,Z2664⟩,Z3575⟩,⟨⟨Z925,Z4907,Z925,Z925⟩,⟨(R u40 Z1925 40),Z5805,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u49 Z2930 49),(R Z7389 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z941 u17 17),Z4918,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1930,Z5816,Z1930,Z1930⟩,⟨(R u113 Z2952 113),(R Z7412 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4136,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1239,Z5046,Z1239,Z1239⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6420,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3112,(R Z7673 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4418,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u96 Z1432 96),(R Z5233 u84 84),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z6782 u94 94),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u127 Z3295 127),(R Z7794 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4748,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1799,Z5554,Z1799,Z1799⟩,⟨Z2670,(R Z6977 u108 108),Z2670,Z2670⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3976,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z985 18),Z4953,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1957,Z5956,Z1957,Z1957⟩,⟨Z2995,(R Z7459 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z239 65),(R Z4198 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1290 18),Z5094,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u48 Z2247 48),(R Z6500 u94 94),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3162 127),(R Z7696 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z4492,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5274 u84 84),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2532 113),(R Z6827 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3394,(R Z7852 u118 118),Z3394,Z3394⟩⟩,⟨⟨Z712,(R Z4776 u84 84),Z712,Z712⟩,⟨Z1827,Z5609,Z1827,Z1827⟩,⟨Z2700,Z6998,Z2700,Z2700⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4040,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1075,Z4978,Z1075,Z1075⟩,⟨(R Z2028 u104 104),Z6068,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3024 63),(R Z7580 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z295,(R Z4248 u84 84),Z295,Z295⟩,⟨Z1364,Z5154,Z1364,Z1364⟩,⟨Z2338,(R Z6584 u108 108),Z2338,Z2338⟩,⟨Z3215,(R (R (R Z7725 u94 94) u108 108) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z550 79),Z4592,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5304 u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6854 u118 118),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3460⟩,⟨⟨(R u79 Z750 79),Z4821,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5701,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u22 Z2773 22),(R Z7032 u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3759⟩⟩,⟨⟨⟨Z160,Z4084,Z160,Z160⟩,⟨(R u88 Z1156 88),Z5016,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2107 u42 42),Z6284,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3080,(R Z7632 u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z346 79),Z4368,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1394,Z5185,Z1394,Z1394⟩,⟨(R Z2373 u42 42),(R Z6712 u118 118),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3253 127),(R Z7746 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u74 Z594 74),Z4704,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R Z1736 u42 42),Z5506,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2624 113),Z6920,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3536⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4874,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1907,Z5780,Z1907,Z1907⟩,⟨Z2855,(R Z7341 u118 118),Z2855,Z2855⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z4923 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1934,Z5831,Z1934,Z1934⟩,⟨(R u113 Z2958 113),(R Z7429 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z194,Z4144,Z194,Z194⟩,⟨(R Z1260 u17 17),Z5054,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2191,Z6448,Z2191,Z2191⟩,⟨(R Z3120 u108 108),(R (R Z7680 u108 108) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4436,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1444 u84 84),(R Z5241 u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2511 49),(R Z6791 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R Z7811 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),Z4754,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1813,Z5560,Z1813,Z1813⟩,⟨Z2679,(R Z6983 u94 94),Z2679,Z2679⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1025 22),Z4960,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1972 u104 104),(R Z5988 u94 94),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3002,(R Z7479 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u22 Z261 22),(R Z4206 u84 84),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u18 Z1299 18),Z5109,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2252,(R Z6524 u94 94),Z2252,Z2252⟩,⟨(R u127 Z3166 127),(R Z7701 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u74 Z506 74),Z4510,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1507,(R Z5279 u84 84),Z1507,Z1507⟩,⟨(R u113 Z2536 113),(R Z6835 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3433⟩,⟨⟨(R u15 Z729 15),(R Z4782 u84 84),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u40 Z1831 40),Z5617,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2717 49),(R Z7007 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4050,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1084 22),Z4983,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z6096 u118 118),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u127 Z3049 127),(R (R Z7586 u94 94) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4318,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1371,Z5159,Z1371,Z1371⟩,⟨Z2344,Z6608,Z2344,Z2344⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7729 u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4616,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5311 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6874 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3465⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4829,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5755,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u63 Z2821 63),(R Z7296 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3763⟩⟩,⟨⟨⟨Z165,Z4098,Z165,Z165⟩,⟨(R u88 Z1162 88),Z5021,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2113 106),Z6304,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3091,(R (R Z7641 u94 94) u118 118),Z3091,Z3091⟩⟩,⟨⟨(R Z374 u24 24),Z4376,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1402,Z5192,Z1402,Z1402⟩,⟨Z2382,(R Z6720 u94 94),Z2382,Z2382⟩,⟨(R u127 Z3258 127),(R Z7760 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u74 Z605 74),Z4732,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u106 Z1753 106),Z5518,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2635 113),Z6934,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3543⟩,⟨⟨(R u22 (R u18 Z876 18) 22),Z4882,(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1917,Z5787,Z1917,Z1917⟩,⟨(R Z2881 u24 24),(R Z7350 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R Z4928 u84 84),Z969,Z969⟩,⟨(R u40 Z1938 40),Z5855,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2976,(R (R Z7439 u94 94) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z221 65),Z4168,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1267,(R Z5061 u84 84),Z1267,Z1267⟩,⟨(R Z2214 u47 47),Z6464,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3124,(R Z7687 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u74 Z486 74),Z4458,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1471,(R Z5248 u84 84),Z1471,Z1471⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6813 u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3328,(R Z7834 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z693 u10 10),Z4760,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1818,Z5574,Z1818,Z1818⟩,⟨Z2687,(R Z6989 u94 94),Z2687,Z2687⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4002,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1032 22),Z4967,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6012 u108 108),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3006,(R Z7484 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z275,(R Z4220 u84 84),Z275,Z275⟩,⟨(R u74 Z1317 74),Z5125,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2295,Z6540,Z2295,Z2295⟩,⟨Z3194,(R Z7706 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z529 15),Z4566,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u22 Z1517 22),(R Z5284 u84 84),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2540 113),Z6839,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3439⟩,⟨⟨(R u15 Z738 15),Z4805,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u40 Z1835 40),Z5641,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2743 113),Z7013,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),Z4990,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6248,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u127 Z3057 127),Z7604,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4336,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,Z5164,Z1381,Z1381⟩,⟨(R u48 Z2350 48),(R Z6656 u108 108),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3237 63),Z7733,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z585,Z4640,Z585,Z585⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5425,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,Z6878,Z2594,Z2594⟩,Z3495⟩,⟨⟨(R u15 Z763 15),Z4860,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1893,Z5762,Z1893,Z1893⟩,⟨(R u127 Z2837 127),Z7322,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3773⟩⟩,⟨⟨⟨Z174,Z4114,Z174,Z174⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5027,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u106 Z2167 106),Z6328,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3095,(R Z7647 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u88 Z391 88),Z4392,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1409,(R Z5222 u84 84),Z1409,Z1409⟩,⟨(R u106 Z2392 106),Z6764,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3266 63),Z7765,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4737,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,Z5530,Z1765,Z1765⟩,⟨Z2654,(R Z6941 u108 108),Z2654,Z2654⟩,Z3561⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4903,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1922,Z5794,Z1922,Z1922⟩,⟨Z2912,(R Z7365 u108 108),Z2912,Z2912⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,(R Z4934 u84 84),Z978,Z978⟩,⟨Z1942,Z5867,Z1942,Z1942⟩,⟨(R Z2990 u42 42),(R Z7443 u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z232 65),Z4184,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1285,(R Z5070 u84 84),Z1285,Z1285⟩,⟨(R Z2237 u108 108),(R Z6488 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z7692 u94 94) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u74 Z496 74),Z4474,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1493,(R Z5268 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2528 113),Z6819,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,(R (R Z7844 u108 108) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u74 Z704 74),(R Z4771 u84 84),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u40 Z1823 40),Z5579,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2696 u84 84),Z6993,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4018,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u86 86),Z4973,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2015,Z6044,Z2015,Z2015⟩,⟨(R u106 Z3010 106),Z7574,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z286,(R Z4234 u84 84),Z286,Z286⟩,⟨(R (R Z1336 u82 82) u94 94),Z5148,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2319 u47 47),(R Z6564 u118 118),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3200,(R (R Z7718 u94 94) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z539 79),Z4582,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5291 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6845,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3454⟩,⟨⟨(R u79 Z744 79),Z4816,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1847,Z5670,Z1847,Z1847⟩,⟨(R u22 Z2762 22),(R Z7027 u108 108),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3739⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,⟨Z1129,Z5000,Z1129,Z1129⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6264,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3068,(R (R Z7625 u108 108) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z340 79),Z4358,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1389 u95 95),Z5178,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u48 Z2362 48),(R Z6688 u108 108),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3248 127),Z7742,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z589 u10 10),Z4684,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1712,Z5470,Z1712,Z1712⟩,⟨Z2619,Z6882,Z2619,Z2619⟩,Z3505⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4867,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1900,Z5767,Z1900,Z1900⟩,⟨(R u127 Z2847 127),Z7333,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3797⟩⟩,⟨⟨⟨Z182,(R Z4122 u84 84),Z182,Z182⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5034,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6404,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3101,(R Z7655 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z421 1),Z4404,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1421 96),(R Z5227 u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6775,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7787 u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4742,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1789,Z5548,Z1789,Z1789⟩,⟨Z2665,(R Z6960 u94 94),Z2665,Z2665⟩,Z3577⟩,⟨⟨Z926,Z4909,Z926,Z926⟩,⟨(R u40 Z1926 40),Z5809,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u49 Z2932 49),(R (R Z7390 u108 108) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31252 ok31252)
