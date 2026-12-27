import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s26454 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620666974236) (lf 120953527664732) (lf 57349)) (node (lf 6778429477) (lf 9150512885654113337368) (lf 6778429477) (lf 6778429477)) (node (lf 99739700883462732043010058) (lf 105012487553032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781975) (lf 909801898767892488) (lf 16577781975) (lf 16577781975))) (node (node (lf 110511187370119) (lf 1008905283517022260) (lf 110511187370119) (lf 110511187370119)) (node (lf 32439284441139) (lf 9298167905236374257692) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007261) (lf 122607894986788) (lf 2007261) (lf 2007261)) (node (lf 8657838145) (lf 9002902897670079692812) (lf 8657838145) (lf 8657838145))) (node (node (lf 5570453523) (lf 1117005970372755534) (lf 5570453523) (lf 5570453523)) (node (lf 31339638497305) (lf 900815588086579246) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980386013) (lf 1004418177973239864) (lf 16980386013) (lf 16980386013)) (node (lf 3408193) (lf 108858899480612) (lf 3408193) (lf 3408193))) (node (node (lf 14698373275) (lf 8265123208911926280208) (lf 14698373275) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 9150485886046581620800) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66527500509225) (lf 122610311331932) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342709) (lf 9002902918560800620594) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1597575) (lf 107212853313564) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 981870486713860124) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458688525) (lf 909832137216704520) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056315) (lf 76973061996556) (lf 2056315) (lf 2056315))) (node (node (lf 13624254603) (lf 878307492936286266) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286643) (lf 1135006070465789992) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510272585) (lf 122610311200804) (lf 6510272585) (lf 6510272585)) (node (lf 3457297) (lf 891803990382395428) (lf 3457297) (lf 3457297))) (node (node (lf 1286297) (lf 6641512492847125954576) (lf 1286297) (lf 1286297)) (node (lf 136902151184537) (lf 864790089602433076) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510321697) (lf 122610311200828) (lf 6510321697) (lf 6510321697)) (node (lf 3293511) (lf 7231925408891845099558) (lf 3293511) (lf 3293511))) (node (node (lf 990879889489084556) (lf 83567984312344) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 981894675969966152) (lf 1613893) (lf 1613893)) (node (lf 137454725709994) (lf 8117197971152999383048) (lf 137454725709994) (lf 137454725709994)) (node (lf 734170311808974864) (lf 8117450199120411656248) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 1155205) (lf 10939367464) (lf 1155205) (lf 1155205)) (node (lf 3959775243) (lf 7084387479601361141788) (lf 3959775243) (lf 3959775243)) (node (lf 13893165199) (lf 122604942032908) (lf 13893165199) (lf 13893165199)) (node (lf 68727329366109) (lf 8117333081340843999244) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85771571798148) (lf 927848738507571264) (lf 85771571798148) (lf 85771571798148)) (node (lf 16443187381) (lf 1135012667535654952) (lf 16443187381) (lf 16443187381)) (node (lf 50033349713947) (lf 1004410480183771174) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522847) (lf 891810587452260388) (lf 3522847) (lf 3522847))) (node (node (lf 12282159251) (lf 900799095143464976) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 1116991671688069172) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 107759119622212) (lf 1876131) (lf 1876131)) (node (lf 3211609) (lf 7453367402570055188518) (lf 3211609) (lf 3211609))) (node (node (lf 1237135) (lf 8043591147639215128600) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 9298167929425630068808) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16309182643) (lf 6272640657369000624136) (lf 16309182643) (lf 16309182643)) (node (lf 927831143100301328) (lf 108858631045180) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 13355901063) (lf 927848737299611694) (lf 13355901063) (lf 13355901063)) (node (lf 4093943821) (lf 9298059818845317169180) (lf 4093943821) (lf 4093943821)) (node (lf 12470512451469747699730) (lf 1004418175020449804) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1007727) (lf 990868890009960460) (lf 1007727) (lf 1007727))) (node (node (lf 10035172900632860393480) (lf 1117002671837872200) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 1117005965339246632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 882803389875388466) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326259) (lf 111055640952868) (lf 3326259) (lf 3326259))) (node (node (lf 12416393353) (lf 900799095412162576) (lf 12416393353) (lf 12416393353)) (node (lf 4362575901) (lf 1116992771199696950) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 945866978798223434) (lf 7315693637) (lf 7315693637)) (node (lf 3539297) (lf 1098971775351881770) (lf 3539297) (lf 3539297))) (node (node (lf 10805780625) (lf 9150449835259330035736) (lf 10805780625) (lf 10805780625)) (node (lf 4899528713) (lf 9150548944137946316878) (lf 4899528713) (lf 4899528713)) (node (lf 16712114405) (lf 7305739390291907379208) (lf 16712114405) (lf 16712114405)) (node (lf 819744752580083736) (lf 7748542345840383574084) (lf 819744752580083736) (lf 819744752580083736))))) (node (node (node (node (lf 155655) (lf 810737553593761820) (lf 155655) (lf 155655)) (node (lf 30239321546759) (lf 9298122867041077215256) (lf 30239321546759) (lf 30239321546759)) (node (lf 129207314800843) (lf 1004393985495842824) (lf 129207314800843) (lf 129207314800843)) (node (lf 2039929) (lf 74774039298056) (lf 2039929) (lf 2039929))) (node (node (lf 7379382255801213173892) (lf 837769597188259894) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 63225878470707) (lf 1008901980485435432) (lf 63225878470707) (lf 63225878470707)) (node (lf 5839151175) (lf 122608700391460) (lf 5839151175) (lf 5839151175)) (node (lf 3227907) (lf 9002920912068589207564) (lf 3227907) (lf 3227907))) (node (node (lf 1466515) (lf 1008923977362178134) (lf 1466515) (lf 1466515)) (node (lf 66524816023593) (lf 9150512897748741242926) (lf 66524816023593) (lf 66524816023593)) (node (lf 1135030266232520860) (lf 122607895412792) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522881) (lf 111057654333476) (lf 3522881) (lf 3522881))) (node (node (lf 51131384569869) (lf 702645107438092312) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705568800) (lf 981890277923455040) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 108807751456828358694338600) (lf 14966161512) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3219847) (lf 9002956961756329164850) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 1008895937198424092) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 783712102170083356) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 945830694914506760) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255135803) (lf 6789149493632830849036) (lf 8255135803) (lf 8255135803))) (node (node (lf 13624369291) (lf 963877535123947578) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299827) (lf 963870381587218472) (lf 64325524299827) (lf 64325524299827)) (node (lf 5839069209) (lf 12818677796) (lf 5839069209) (lf 5839069209)) (node (lf 3424537) (lf 91266713174052) (lf 3424537) (lf 3424537))) (node (node (lf 1482909) (lf 7895891089861657165840) (lf 1482909) (lf 1482909)) (node (lf 1116994424628740248) (lf 8265006135112823734324) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 843877) (lf 134148203995196) (lf 843877) (lf 843877)) (node (lf 3457357) (lf 7305739406784581795878) (lf 3457357) (lf 3457357))) (node (node (lf 221199) (lf 1008889885857480728) (lf 221199) (lf 221199)) (node (lf 11953940559313576148996) (lf 7896134315027861192776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990771) (lf 747672307484622856) (lf 1990771) (lf 1990771)) (node (lf 783715955024183312) (lf 990893080339775544) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 2617319431) (lf 123156241842216) (lf 2617319431) (lf 2617319431)) (node (lf 129205167022219) (lf 7379562406379015110684) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893181585) (lf 801717705861644300) (lf 13893181585) (lf 13893181585)) (node (lf 114852675792889672658419772) (lf 7231925394598193938444) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5301723147) (lf 1008911880586788928) (lf 5301723147) (lf 5301723147)) (node (lf 31339772796951) (lf 981894675969933352) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733439179) (lf 1004423674323501094) (lf 121510733439179) (lf 121510733439179)) (node (lf 3309861) (lf 1098976173398310948) (lf 3309861) (lf 3309861))) (node (node (lf 14429905047) (lf 1008885487810969616) (lf 14429905047) (lf 14429905047)) (node (lf 4362575931) (lf 8043744285419708792884) (lf 4362575931) (lf 4362575931)) (node (lf 1990891) (lf 1099000917779185732) (lf 1990891) (lf 1990891)) (node (lf 3473755) (lf 9002893904764476096550) (lf 3473755) (lf 3473755))) (node (node (lf 2214830105) (lf 7084369463003828371480) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 1008919572671742028) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727597867061) (lf 8117315064743311228936) (lf 68727597867061) (lf 68727597867061)) (node (lf 1008895936393117712) (lf 990902974870536252) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 22541129293831) (lf 1008913530592428078) (lf 22541129293831) (lf 22541129293831)) (node (lf 1351139265865875468) (lf 1008892084881031196) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 14430134419) (lf 76973062479884) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 7305793435686459179020) (lf 2056439) (lf 2056439))) (node (node (lf 1224996691971784712) (lf 117660831105100) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772813353) (lf 1135024762163740712) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057741) (lf 1004423675128807474) (lf 68725987057741) (lf 68725987057741)) (node (lf 3359031) (lf 7248248868) (lf 3359031) (lf 3359031))) (node (node (lf 3959660571) (lf 8265042144118633463824) (lf 3959660571) (lf 3959660571)) (node (lf 8389107765) (lf 9298023806540972556346) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 111057654505546) (lf 6778560549) (lf 6778560549)) (node (lf 3309923) (lf 990885383758381098) (lf 3309923) (lf 3309923))) (node (node (lf 15101075617) (lf 8043681219631762702360) (lf 15101075617) (lf 15101075617)) (node (lf 57729259970569) (lf 9150566962934502342742) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980549813) (lf 882780298319200264) (lf 16980549813) (lf 16980549813)) (node (lf 878307490654584856) (lf 945863681135755332) (lf 878307490654584856) (lf 878307490654584856))))) (node (node (node (node (lf 1106053) (lf 837759151358033948) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 9150593950447406153752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 860288693024784392) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8658034793) (lf 828739301008506892) (lf 8658034793) (lf 8658034793))) (node (node (lf 900803498022609028) (lf 927841589735833654) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 92487031319405306755432466) (lf 864790088797028392) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5839052823) (lf 111063492804644) (lf 5839052823) (lf 5839052823)) (node (lf 3326211) (lf 990868891083964428) (lf 3326211) (lf 3326211))) (node (node (lf 14161240211) (lf 1117012567442522202) (lf 14161240211) (lf 14161240211)) (node (lf 101717107974297) (lf 819754093328646196) (lf 101717107974297) (lf 101717107974297)) (node (lf 778327) (lf 122608700391484) (lf 778327) (lf 778327)) (node (lf 3227973) (lf 120953527566372) (lf 3227973) (lf 3227973))) (node (node (lf 85837127663781805736280076) (lf 8264843990133075312664) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 7896134310629814681664) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 6124949611188743929864) (lf 7315742795) (lf 7315742795)) (node (lf 3506557) (lf 882806686598266936) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2483101701) (lf 1134996726765027356) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 810733699934355484) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556295) (lf 1004423672310235144) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980598971) (lf 7748380185467472363532) (lf 16980598971) (lf 16980598971))) (node (node (lf 42333143965709) (lf 1116994973108994106) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864357) (lf 1008908577555300392) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120967193) (lf 134148203995172) (lf 8120967193) (lf 8120967193)) (node (lf 3440925) (lf 882798990016725028) (lf 3440925) (lf 3440925))) (node (node (lf 3691192343) (lf 702640709391581200) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 7600959377255090946100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 1004411581708681284) (lf 942183) (lf 942183)) (node (lf 3490127) (lf 828753597881057318) (lf 3490127) (lf 3490127))) (node (node (lf 1319063) (lf 783709903146827800) (lf 1319063) (lf 1319063)) (node (lf 1026930679425286276) (lf 8043744296414825070664) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7718199347) (lf 74770817515528) (lf 7718199347) (lf 7718199347)) (node (lf 878301992559493136) (lf 909834881834975292) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 4765048839) (lf 138549404860456) (lf 4765048839) (lf 4765048839)) (node (lf 1053944578863022218) (lf 9150449837458353291292) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101141137) (lf 122604942229516) (lf 15101141137) (lf 15101141137)) (node (lf 139105067245789) (lf 7453313345080875483148) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 13892722831) (lf 1135014321366990912) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 113254932774952) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 860285396771553322) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375401) (lf 909828284765110308) (lf 3375401) (lf 3375401))) (node (node (lf 3825475609) (lf 810727102864588816) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504349) (lf 9150593965840568942644) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 1004418178912763974) (lf 1990819) (lf 1990819)) (node (lf 3244381) (lf 91266713714726) (lf 3244381) (lf 3244381))) (node (node (lf 2214797329) (lf 8264961083723387158552) (lf 2214797329) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 1135024762163740748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13724936101522781798452) (lf 765686707470549000) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 1135014318145765392) (lf 1098993765584617532) (lf 1135014318145765392) (lf 1135014318145765392)))) (node (node (node (lf 40133852274697) (lf 1135014320159031342) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452199) (lf 9150512887853136592924) (lf 11745452199) (lf 11745452199)) (node (lf 14832787653) (lf 122606686879780) (lf 14832787653) (lf 14832787653)) (node (lf 2023615) (lf 882782499758440460) (lf 2023615) (lf 2023615))) (node (node (lf 9731940489) (lf 136352529055820) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558553) (lf 1117015860944044072) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492374438441861196) (lf 1099000916571226162) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3506487) (lf 945863679390810148) (lf 3506487) (lf 3506487))) (node (node (lf 10537361555) (lf 981863889644388368) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 1008908577555447866) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 1004423677276291154) (lf 7047274567) (lf 7047274567)) (node (lf 3309929) (lf 882803388063383602) (lf 3309929) (lf 3309929))) (node (node (lf 417827) (lf 927825091357147160) (lf 417827) (lf 417827)) (node (lf 13490512009) (lf 9298276023513268551766) (lf 13490512009) (lf 13490512009)) (node (lf 8121147447) (lf 74774038937608) (lf 8121147447) (lf 8121147447)) (node (lf 927848735823216664) (lf 1098986069003436100) (lf 927848735823216664) (lf 927848735823216664))))) (node (node (node (node (lf 1597573) (lf 900827138327379996) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652258) (lf 864776894657396764) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458688581) (lf 882780300131205128) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905708437688) (lf 909804095509135372) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5033517067) (lf 1116999922186387510) (lf 5033517067) (lf 5033517067)) (node (lf 8929043885775664726162) (lf 963869282075574312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999917328870719638) (lf 115455096930340) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326217) (lf 801731996492808228) (lf 3326217) (lf 3326217))) (node (node (lf 1286291) (lf 1135030264486920288) (lf 1286291) (lf 1286291)) (node (lf 136901614297241) (lf 7379535397975390371892) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827031) (lf 122609103093820) (lf 1827031) (lf 1827031)) (node (lf 3162439) (lf 134148204101668) (lf 3162439) (lf 3162439))) (node (node (lf 14832345243) (lf 810731499300388888) (lf 14832345243) (lf 14832345243)) (node (lf 1614019) (lf 9298167925027583557696) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 630578718649188360) (lf 7181262891) (lf 7181262891)) (node (lf 3441023) (lf 101162049568824) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630814725) (lf 100066497314856) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 9150395794262824747036) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339945998) (lf 74774039224328) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846250171) (lf 765688906493804556) (lf 16846250171) (lf 16846250171))) (node (node (lf 702640716170477700) (lf 900827140743299136) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11363716799950966136868) (lf 963875879145439272) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1794139) (lf 1004403883113906214) (lf 1794139) (lf 1794139)) (node (lf 3359007) (lf 93465736462372) (lf 3359007) (lf 3359007))) (node (node (lf 10268893331) (lf 702640711807500304) (lf 10268893331) (lf 10268893331)) (node (lf 138001260109979) (lf 9150485879449511854132) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 1004418178778546244) (lf 1892581) (lf 1892581)) (node (lf 3227987) (lf 91266444918822) (lf 3227987) (lf 3227987))) (node (node (lf 1269911) (lf 7379508360984463310872) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768226848834) (lf 8265123239698251857992) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577880275) (lf 990866690986508296) (lf 16577880275) (lf 16577880275)) (node (lf 900809545336029200) (lf 107759387836476) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 13355786375) (lf 837765199141748782) (lf 13355786375) (lf 13355786375)) (node (lf 7315218469) (lf 7896107269240841109532) (lf 7315218469) (lf 7315218469)) (node (lf 1728595) (lf 1004411577950584844) (lf 1728595) (lf 1728595)) (node (lf 16980590812) (lf 882782497342455820) (lf 16980590812) (lf 16980590812))) (node (node (lf 13892706439) (lf 963880282359513160) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669463) (lf 136347495530536) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956382669815962) (lf 122606955888682) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457327) (lf 101162317971492) (lf 3457327) (lf 3457327))) (node (node (lf 12416393367) (lf 7379535378184181071888) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860061) (lf 864791189114060854) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 108864469827654) (lf 7852597349) (lf 7852597349)) (node (lf 3408225) (lf 882798990016872490) (lf 3408225) (lf 3408225))) (node (node (lf 6509830161) (lf 7379562404179991855128) (lf 6509830161) (lf 6509830161)) (node (lf 4899528773) (lf 1117015860944044108) (lf 4899528773) (lf 4899528773)) (node (lf 16980549875) (lf 801715507442368520) (lf 16980549875) (lf 16980549875)) (node (lf 783715955561054232) (lf 134148204068924) (lf 783715955561054232) (lf 783715955561054232)))) (node (node (node (lf 79791760605864921497911300) (lf 900827139937992756) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433745) (lf 8265123215508996046876) (lf 1433745) (lf 1433745)) (node (lf 1728709) (lf 97862910623780) (lf 1728709) (lf 1728709)) (node (lf 8658067553) (lf 7748524300655548481548) (lf 8658067553) (lf 8658067553))) (node (node (lf 1187977) (lf 981897981551394894) (lf 1187977) (lf 1187977)) (node (lf 66524279136281) (lf 7896017207143898185774) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890977949) (lf 891817741928415288) (lf 123709890977949) (lf 123709890977949)) (node (lf 3506491) (lf 1098986069003108388) (lf 3506491) (lf 3506491))) (node (node (lf 12550627475) (lf 7896134284241535614992) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 7600959383852160712768) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 1098993765584617535) (lf 16577781927) (lf 16577781927)) (node (lf 3178869) (lf 1098976173398392882) (lf 3178869) (lf 3178869))) (node (node (lf 3557105701) (lf 1116976278525280280) (lf 3557105701) (lf 3557105701)) (node (lf 50033081294923) (lf 9298276029010826690656) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712130775) (lf 9002893888271801679880) (lf 16712130775) (lf 16712130775)) (node (lf 1008913529116033048) (lf 990902975944425546) (lf 1008913529116033048) (lf 1008913529116033048)))))) (node (node (node (node (node (lf 155653) (lf 107212853018652) (lf 1098999263142936668) (lf 155653)) (node (lf 88255274414891845003001860) (lf 8043744270026546003992) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291179273090748661770) (lf 74773166325768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781943) (lf 9002920909869565952008) (lf 16577781943) (lf 16577781943))) (node (node (lf 110511187370117) (lf 1008913530995081268) (lf 110511187370117) (lf 110511187370117)) (node (lf 30240126951443) (lf 9298275991627431346204) (lf 30240126951443) (lf 30240126951443)) (node (lf 2007237) (lf 14965768228) (lf 2007237) (lf 2007237)) (node (lf 3162371) (lf 7748542315054057996300) (lf 3162371) (lf 3162371))) (node (node (lf 10109185075051814371347) (lf 1135020366734786638) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 66524279119913) (lf 7600959373956556062766) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101304989) (lf 1004423675531460664) (lf 15101304989) (lf 15101304989)) (node (lf 3440961) (lf 1098987168514752548) (lf 3440961) (lf 3440961))) (node (node (lf 8043618171440365453450) (lf 9298140877041540218896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601592) (lf 9298059838636526469184) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196222757368004680) (lf 1099000919389798492) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3252619) (lf 8117477217419641045042) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204363) (lf 927831143905607708) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 1008892084880736284) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 909801897895477256) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389615707) (lf 1098955282677268492) (lf 8389615707) (lf 8389615707))) (node (node (lf 11476787339) (lf 900822190994817082) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 864791188308672552) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120967255) (lf 12818645028) (lf 8120967255) (lf 8120967255)) (node (lf 3490065) (lf 909818389160312868) (lf 3490065) (lf 3490065))) (node (node (lf 1253509) (lf 7084234350616960499728) (lf 1253509) (lf 1253509)) (node (lf 864792845495992472) (lf 7600923348458071916596) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12987084341976450695200) (lf 6980100156) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162443) (lf 7453286337776762372134) (lf 3162443) (lf 3162443))) (node (node (lf 270363) (lf 927825091356852248) (lf 270363) (lf 270363)) (node (lf 11953940561512800755778) (lf 1008916274136842312) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 8389501005) (lf 630578721601978376) (lf 8389501005) (lf 8389501005)) (node (lf 878285499884830736) (lf 882806689014251576) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 13221601413) (lf 113260637044776) (lf 13221601413) (lf 13221601413)) (node (lf 7181131819) (lf 7379535384781250838556) (lf 7181131819) (lf 7181131819)) (node (lf 999912930287337614) (lf 747674510333100044) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329366077) (lf 765688909446594572) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1171471) (lf 963877535526600768) (lf 1171471) (lf 1171471)) (node (lf 134152768102578) (lf 109956263641128) (lf 134152768102578) (lf 134152768102578)) (node (lf 104575551798932480008470554) (lf 1004411579695415334) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3178789) (lf 909824986230177828) (lf 3178789) (lf 3178789))) (node (node (lf 14429642899) (lf 79169937801232) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998013082) (lf 1135006070465986612) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925351) (lf 107764958199876) (lf 1925351) (lf 1925351)) (node (lf 3277145) (lf 8117450189224807006246) (lf 3277145) (lf 3277145))) (node (node (lf 1564823) (lf 8264952076524132401176) (lf 1564823) (lf 1564823)) (node (lf 118211393167559) (lf 9298276015816687157320) (lf 118211393167559) (lf 118211393167559)) (node (lf 2007157) (lf 6567788562548890320904) (lf 2007157) (lf 2007157)) (node (lf 927848735286345744) (lf 108858899480636) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 13356032135) (lf 963877534318641198) (lf 13356032135) (lf 13356032135)) (node (lf 7315365925) (lf 927827290380402716) (lf 7315365925) (lf 7315365925)) (node (lf 12470512453668770955282) (lf 990868890211549196) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 974959) (lf 76972793757708) (lf 974959) (lf 974959))) (node (node (lf 10035172900632860393480) (lf 1135017068199903304) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653868811560468630) (lf 981902372551442472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605901) (lf 1004410480989077554) (lf 68725718605901) (lf 68725718605901)) (node (lf 3375413) (lf 115454224334884) (lf 3375413) (lf 3375413))) (node (node (lf 101715631349897) (lf 7600959357463881646096) (lf 101715631349897) (lf 101715631349897)) (node (lf 8389140541) (lf 9150566945342316298294) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 1004418179181199434) (lf 7315693605) (lf 7315693605)) (node (lf 3162467) (lf 882798992701292586) (lf 3162467) (lf 3162467))) (node (node (lf 12953329817) (lf 900803493458673688) (lf 12953329817) (lf 12953329817)) (node (lf 57729259986953) (lf 9150593980134220103758) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905641205941) (lf 828737105206640648) (lf 136905641205941) (lf 136905641205941)) (node (lf 878301993096364056) (lf 8117477227315245695044) (lf 878301993096364056) (lf 878301993096364056))))) (node (node (node (node (lf 286727) (lf 878300893853155356) (lf 286727) (lf 286727)) (node (lf 56628540153895) (lf 8265123213309972791320) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416439435) (lf 860280996443275272) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121131113) (lf 1098953083654602760) (lf 8121131113) (lf 8121131113))) (node (node (lf 900799099506311300) (lf 878307492667850806) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 63225610002451) (lf 1116988373152940072) (lf 63225610002451) (lf 63225610002451)) (node (lf 7986667603) (lf 108864469516324) (lf 7986667603) (lf 7986667603)) (node (lf 3260675) (lf 8117513225325939146764) (lf 3260675) (lf 3260675))) (node (node (lf 1728659) (lf 1117010368419266646) (lf 1728659) (lf 1728659)) (node (lf 66524816023577) (lf 9298167915131978907694) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 1099000916973879352) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 111057922768932) (lf 3547567) (lf 3547567))) (node (node (lf 10478020867438799962124) (lf 7084252369413516525592) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12953526433) (lf 1008911876090331200) (lf 12953526433) (lf 12953526433)) (node (lf 13282196222757367775272) (lf 134148204101727) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3375485) (lf 990889781536456754) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1597587) (lf 1008913529384468508) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 6862999529118679597084) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468941) (lf 1004418174752014344) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980599027) (lf 747674507984289804) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624500363) (lf 981891933633462330) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 1008906378532012072) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120885273) (lf 7248535588) (lf 8120885273) (lf 8120885273)) (node (lf 3244315) (lf 1098969576328445988) (lf 3244315) (lf 3244315))) (node (node (lf 1482885) (lf 8043465042451602014224) (lf 1482885) (lf 1482885)) (node (lf 1116998273120780440) (lf 9150449850652492824628) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 876645) (lf 134155384815676) (lf 876645) (lf 876645)) (node (lf 3359055) (lf 7453313359374526644262) (lf 3359055) (lf 3359055))) (node (node (lf 188431) (lf 1116976278524985368) (lf 188431) (lf 188431)) (node (lf 11953940561512599404548) (lf 8043708267617806041160) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852679251) (lf 765686706262540296) (lf 7852679251) (lf 7852679251)) (node (lf 878297594512916496) (lf 101162318364728) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 4764803079) (lf 123158389325864) (lf 4764803079) (lf 4764803079)) (node (lf 837765199679471754) (lf 864776895462899740) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1843407) (lf 1004400582834143244) (lf 1843407) (lf 1843407)) (node (lf 114852675792889672658288700) (lf 9002812825677532119052) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5301723143) (lf 1008913531800387648) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407855638) (lf 1008916274136809512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 105014501408806) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326245) (lf 101159096746020) (lf 3326245) (lf 3326245))) (node (node (lf 7896026202252887867526) (lf 1116971880478474256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738222026781) (lf 8265105214304626065460) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 909835989198389318) (lf 1925315) (lf 1925315)) (node (lf 3490139) (lf 891803992664358950) (lf 3490139) (lf 3490139))) (node (node (lf 2214830097) (lf 7379517368183718068248) (lf 2214830097) (lf 2214830097)) (node (lf 127008023044231) (lf 981902372551442508) (lf 127008023044231) (lf 127008023044231)) (node (lf 13724936103172250681444) (lf 747672311913824264) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 1008913528579162128) (lf 111057654333500) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 22541129293829) (lf 1116988376039227438) (lf 22541129293829) (lf 22541129293829)) (node (lf 1433647) (lf 1116978477548535836) (lf 1433647) (lf 1433647)) (node (lf 16309248211) (lf 122604942622732) (lf 16309248211) (lf 16309248211)) (node (lf 2056415) (lf 7453367388276404027404) (lf 2056415) (lf 2056415))) (node (node (lf 1224996691971768328) (lf 119859854393420) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772813337) (lf 1008926169741606952) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555702301) (lf 97863514972210) (lf 53332555702301) (lf 53332555702301)) (node (lf 3408183) (lf 134148203708452) (lf 3408183) (lf 3408183))) (node (node (lf 6107144219) (lf 9150485859658302554128) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 8265042167208377647162) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547845) (lf 111057922941002) (lf 16443547845) (lf 16443547845)) (node (lf 3178857) (lf 93465736970282) (lf 3178857) (lf 3178857))) (node (node (lf 1335331) (lf 8265042148516679974936) (lf 1335331) (lf 1335331)) (node (lf 7047028745) (lf 9298140915524447191126) (lf 7047028745) (lf 7047028745)) (node (lf 16443547829) (lf 891787497708158984) (lf 16443547829) (lf 16443547829)) (node (lf 900827138058944536) (lf 990899677141106756) (lf 900827138058944536) (lf 900827138058944536))))) (node (node (node (node (lf 1138821) (lf 878304192388087836) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 9298167903037351002136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 1004403881100640264) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121032761) (lf 76969840771084) (lf 8121032761) (lf 8121032761))) (node (node (lf 1812045835) (lf 963877534855512118) (lf 1812045835) (lf 1812045835)) (node (lf 102816619602099) (lf 900818886352863272) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116164807) (lf 111057050353700) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178761) (lf 76973062553612) (lf 3178761) (lf 3178761))) (node (node (lf 14161436819) (lf 1135026965952036954) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297269) (lf 7896026217641687826484) (lf 136901614297269) (lf 136901614297269)) (node (lf 778319) (lf 108856349286460) (lf 778319) (lf 778319)) (node (lf 3260741) (lf 1098999263142838308) (lf 3260741) (lf 3260741))) (node (node (lf 10478164998020038606860) (lf 9150287705672744402968) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 581699) (lf 8265105220901695832128) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 6272523563778688778248) (lf 7315742763) (lf 7315742763)) (node (lf 3539325) (lf 909828284765143096) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4630585349) (lf 1135014318951071772) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 7896017197248293535772) (lf 57728185999369) (lf 57728185999369)) (node (lf 43435743043599) (lf 105012488110088) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315739) (lf 747674510937079820) (lf 16846315739) (lf 16846315739))) (node (node (lf 5167521805) (lf 1116999922454822970) (lf 5167521805) (lf 5167521805)) (node (lf 64325524299813) (lf 1116994970222805032) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120770585) (lf 134155384815652) (lf 8120770585) (lf 8120770585)) (node (lf 3473693) (lf 891806189405683748) (lf 3473693) (lf 3473693))) (node (node (lf 5838675991) (lf 6641530507245635469328) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 7896107282434980642868) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 909834883244310596) (lf 942187) (lf 942187)) (node (lf 3539279) (lf 828753598149492774) (lf 3539279) (lf 3539279))) (node (node (lf 1319055) (lf 9150368770466037219352) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 8265105225299742343240) (lf 1630279) (lf 1630279)) (node (lf 16577896691) (lf 882780298319003656) (lf 16577896691) (lf 16577896691)) (node (lf 837759150552727568) (lf 945863679390810172) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 9597689991) (lf 138551552344104) (lf 9597689991) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 9298023790048298139676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1646737) (lf 882782499154460684) (lf 1646737) (lf 1646737)) (node (lf 139105000128732) (lf 8117396131735627300876) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 11745222795) (lf 109962102145096) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 117653516156968) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 882798991828877354) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3424553) (lf 945857082320945188) (lf 3424553) (lf 3424553))) (node (node (lf 3825410057) (lf 8264952072126085890064) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860085) (lf 9298276004821570879540) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 990900776048754758) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277149) (lf 1098969576329019430) (lf 3277149) (lf 3277149))) (node (node (lf 4362346521) (lf 9150404799263056248856) (lf 4362346521) (lf 4362346521)) (node (lf 8486466154191170060422) (lf 1008926169741606988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13724936103172250566708) (lf 765686710423339016) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 734172511369134104) (lf 120953259130940) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 40134926016521) (lf 819754099167117364) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745452175) (lf 8043744272225569259548) (lf 11745452175) (lf 11745452175)) (node (lf 16443482323) (lf 105014769303588) (lf 16443482323) (lf 16443482323)) (node (lf 1827007) (lf 882782500026875916) (lf 1827007) (lf 1827007))) (node (node (lf 9731940489) (lf 138551552344140) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023607) (lf 1135030259721961512) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492372788972978204) (lf 122607895019576) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3359035) (lf 990899676335603748) (lf 3359035) (lf 3359035))) (node (node (lf 10537361547) (lf 1008885487811264528) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 1135009369000869946) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 115455701016658) (lf 7047274535) (lf 7047274535)) (node (lf 3244397) (lf 909824986230259762) (lf 3244397) (lf 3244397))) (node (node (lf 1368227) (lf 963853888912982040) (lf 1368227) (lf 1368227)) (node (lf 13490495625) (lf 9150593986731289870426) (lf 13490495625) (lf 13490495625)) (node (lf 7986667575) (lf 1098953083654209544) (lf 7986667575) (lf 7986667575)) (node (lf 963859940656201752) (lf 909835983628353606) (lf 963859940656201752) (lf 963859940656201752))))) (node (node (node (node (lf 1138823) (lf 85767007526940) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 900805692213231644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710789) (lf 1004410478170505224) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905708437688) (lf 945832893064970252) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 9597722763) (lf 1135007172595253302) (lf 9597722763) (lf 9597722763)) (node (lf 8929061900174174208146) (lf 981883680853491752) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553951382) (lf 122609640030244) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3375377) (lf 828753594659684388) (lf 3375377) (lf 3375377))) (node (node (lf 1482899) (lf 1135043458626453624) (lf 1482899) (lf 1482899)) (node (lf 106115288703129) (lf 9150422829054728552500) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827023) (lf 115455096930364) (lf 1827023) (lf 1827023)) (node (lf 3211591) (lf 765703200144965670) (lf 3211591) (lf 3211591))) (node (node (lf 10805813389) (lf 819738698689347608) (lf 10805813389) (lf 10805813389)) (node (lf 1630403) (lf 9298276011418640646208) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 7231754255613330292744) (lf 16846250187) (lf 16846250187)) (node (lf 3506559) (lf 101162318004280) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9463472261) (lf 102265520603176) (lf 9463472261) (lf 9463472261)) (node (lf 3959808043) (lf 9297969746852769595420) (lf 3959808043) (lf 3959808043)) (node (lf 12322920488879339913230) (lf 122604674187272) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846119099) (lf 7231889365801174908940) (lf 16846119099) (lf 16846119099))) (node (node (lf 79174300680324) (lf 105564055633984) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416622771) (lf 981890277923356712) (lf 12416622771) (lf 12416622771)) (node (lf 51133398278219) (lf 105014501015590) (lf 51133398278219) (lf 51133398278219)) (node (lf 3408159) (lf 828760191729549348) (lf 3408159) (lf 3408159))) (node (node (lf 10268893319) (lf 8264843985735028801552) (lf 10268893319) (lf 10268893319)) (node (lf 138001260044443) (lf 9298059832039456702516) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 990899676537126980) (lf 1925349) (lf 1925349)) (node (lf 3277139) (lf 91266713354278) (lf 3277139) (lf 3277139))) (node (node (lf 1269903) (lf 810731500911099928) (lf 1269903) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 9150566955237920948296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577880243) (lf 74773770305544) (lf 16577880243) (lf 16577880243)) (node (lf 900827137522073616) (lf 1098986069003108412) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 11208351879) (lf 864786796906020910) (lf 11208351879) (lf 11208351879)) (node (lf 4093992973) (lf 8043681221830785957916) (lf 4093992973) (lf 4093992973)) (node (lf 50033618214931) (lf 909804096918732812) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980541660) (lf 891789696731414540) (lf 16980541660) (lf 16980541660))) (node (node (lf 13892968591) (lf 963880284506996808) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 138546787221544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 860288695843356722) (lf 1810525) (lf 1810525)) (node (lf 3506479) (lf 1098979471933243428) (lf 3506479) (lf 3506479))) (node (node (lf 101715094462601) (lf 7379562399781945344016) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575925) (lf 9150449851752004452406) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 108858899685446) (lf 7047258181) (lf 7047258181)) (node (lf 3473761) (lf 990885382684377130) (lf 3473761) (lf 3473761))) (node (node (lf 6510092321) (lf 864774696439644184) (lf 6510092321) (lf 6510092321)) (node (lf 57729259987013) (lf 1135030259721961548) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104933028069) (lf 9002812823478508863496) (lf 139104933028069) (lf 139104933028069)) (node (lf 878297595049787416) (lf 134148204101692) (lf 878297595049787416) (lf 878297595049787416)))) (node (node (node (lf 79791760605869319544422404) (lf 107214463926324) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1581201) (lf 9150566931048665137180) (lf 1581201) (lf 1581201)) (node (lf 2007251) (lf 122607492284452) (lf 2007251) (lf 2007251)) (node (lf 8658067521) (lf 8117459182130410602508) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319057) (lf 1008919577168183374) (lf 1319057) (lf 1319057)) (node (lf 35737953542185) (lf 9150395804158429397038) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353243) (lf 1004411580903374904) (lf 16980353243) (lf 16980353243)) (node (lf 3522875) (lf 909835981346619428) (lf 3522875) (lf 3522875))) (node (node (lf 14698111123) (lf 8043744265628499492880) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 7896107289032050409536) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 1099000918718709842) (lf 15503777959) (lf 15503777959)) (node (lf 3195253) (lf 882803390747803698) (lf 3195253) (lf 3195253))) (node (node (lf 2751766533) (lf 1134990677303197720) (lf 2751766533) (lf 2751766533)) (node (lf 58829174317131) (lf 122606687084582) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712130743) (lf 891787500258377736) (lf 16712130743) (lf 16712130743)) (node (lf 1116999920173121560) (lf 111057923014730) (lf 1116999920173121560) (lf 1116999920173121560)))))) (node (node (node (node (node (lf 286725) (lf 783715955829489692) (lf 134148204101736) (lf 286725)) (node (lf 1368103) (lf 8265105198911463276568) (lf 1368103) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 122604673597448) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577650871) (lf 990866691792273416) (lf 16577650871) (lf 16577650871))) (node (node (lf 110511187435657) (lf 1135006073083625524) (lf 110511187435657) (lf 110511187435657)) (node (lf 63225610018867) (lf 810743593928343592) (lf 63225610018867) (lf 63225610018867)) (node (lf 134155184259268) (lf 107764957872164) (lf 134155184259268) (lf 134155184259268)) (node (lf 3187075) (lf 8117477196528920117260) (lf 3187075) (lf 3187075))) (node (node (lf 1237139) (lf 1135020368882270286) (lf 1237139) (lf 1237139)) (node (lf 66524279119897) (lf 7896107279136445759534) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218653) (lf 105015709335608) (lf 139103322218653) (lf 139103322218653)) (node (lf 3473729) (lf 945866977925742628) (lf 3473729) (lf 3473729))) (node (node (lf 1286173) (lf 9150593946049359642640) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 927847081589702720) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196222757368004648) (lf 12818677864) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3449251) (lf 9002920932959310135346) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 963877533110681628) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 1116978477548240924) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625468997) (lf 1004413776705437704) (lf 59929625468997) (lf 59929625468997)) (node (lf 8389615675) (lf 6272640659568023879692) (lf 8389615675) (lf 8389615675))) (node (node (lf 13624270987) (lf 102265520750650) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864371) (lf 900819985864507432) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510272537) (lf 6980100132) (lf 6510272537) (lf 6510272537)) (node (lf 3391763) (lf 990883183660941348) (lf 3391763) (lf 3391763))) (node (node (lf 1482905) (lf 7379382255796850196496) (lf 1482905) (lf 1482905)) (node (lf 1116998273120780468) (lf 7896071253637961613364) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101304993) (lf 14966128700) (lf 15101304993) (lf 15101304993)) (node (lf 3244363) (lf 828753594928267302) (lf 3244363) (lf 3244363))) (node (node (lf 270351) (lf 963853888912687128) (lf 270351) (lf 270351)) (node (lf 11953832472922519257092) (lf 1117002666804346952) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13429788191944845590604) (lf 630578721870413832) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 734172510832263184) (lf 882806689282687032) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 1613957) (lf 117660831105064) (lf 1613957) (lf 1613957)) (node (lf 129205167055019) (lf 837755297698627612) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101190345) (lf 1004393985764278284) (lf 15101190345) (lf 15101190345)) (node (lf 68727329235005) (lf 765688909715030028) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3154255887) (lf 981890282822516800) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 927851479636181032) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1004413778718703654) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195173) (lf 945853783786012708) (lf 3195173) (lf 3195173))) (node (node (lf 12282159239) (lf 963849490866176016) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 7896134304032744914996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 107759388057668) (lf 1990887) (lf 1990887)) (node (lf 3359067) (lf 882796793409601574) (lf 3359067) (lf 3359067))) (node (node (lf 1826967) (lf 9150395792063801491480) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 963883575726948428) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727597867123) (lf 6789149491433807593480) (lf 68727597867123) (lf 68727597867123)) (node (lf 963877532305375248) (lf 1098987168514752572) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 7305658333200028598407) (lf 981880387217866798) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315169293) (lf 963856087936237596) (lf 7315169293) (lf 7315169293)) (node (lf 14698602707) (lf 105012756545548) (lf 14698602707) (lf 14698602707)) (node (lf 909375) (lf 76973062193164) (lf 909375) (lf 909375))) (node (node (lf 1224988445433233416) (lf 1135017070347386952) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1515577) (lf 1008923970718318632) (lf 1515577) (lf 1515577)) (node (lf 51133398229021) (lf 1004411580500721714) (lf 51133398229021) (lf 51133398229021)) (node (lf 3391797) (lf 120952453562404) (lf 3391797) (lf 3391797))) (node (node (lf 828750302635278472) (lf 7896107262643771342864) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311901) (lf 7379562422871689527354) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 990902975072010314) (lf 7852564549) (lf 7852564549)) (node (lf 3195235) (lf 891806191956049962) (lf 3195235) (lf 3195235))) (node (node (lf 15100813465) (lf 7600959361861928157208) (lf 15100813465) (lf 15100813465)) (node (lf 7047028805) (lf 9298167932724164952142) (lf 7047028805) (lf 7047028805)) (node (lf 16712114357) (lf 828737105475076104) (lf 16712114357) (lf 16712114357)) (node (lf 837759151089598488) (lf 909834884116725828) (lf 837759151089598488) (lf 837759151089598488))))) (node (node (node (node (lf 155659) (lf 819744752848519196) (lf 155659) (lf 155659)) (node (lf 30239724199943) (lf 9150566928849641881624) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314768011) (lf 801715506838388744) (lf 129207314768011) (lf 129207314768011)) (node (lf 66528306077753) (lf 747674506507878412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 900803497552822404) (lf 900827140072210486) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 63225878437907) (lf 819754091852234792) (lf 63225878437907) (lf 63225878437907)) (node (lf 5839151127) (lf 108858027065380) (lf 5839151127) (lf 5839151127)) (node (lf 3285391) (lf 945832894810177548) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 1135024766928781398) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 7084369478396991160372) (lf 66524279021593) (lf 66524279021593)) (node (lf 794719) (lf 107764957872188) (lf 794719) (lf 794719)) (node (lf 3178821) (lf 1098989367538040868) (lf 3178821) (lf 3178821))) (node (node (lf 10478164982626875817996) (lf 7379400274593406222360) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115624272032) (lf 1116998268757835840) (lf 106115624272032) (lf 106115624272032)) (node (lf 13282196222757233557544) (lf 134155384815724) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391869) (lf 9003001997752602951730) (lf 3391869) (lf 3391869)))) (node (node (node (lf 7158066364012550996100) (lf 1116982328255512604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 7084360458003596869660) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124504285601153036) (lf 990896930509520904) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16980599019) (lf 7231871351402665394188) (lf 16980599019) (lf 16980599019))) (node (node (lf 1155085) (lf 1008908582051905594) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 1116992771199516712) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120967241) (lf 14966161444) (lf 8120967241) (lf 8120967241)) (node (lf 3375389) (lf 828755793682972708) (lf 3375389) (lf 3375389))) (node (node (lf 810733705035399300) (lf 8264825971336519286800) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1116998273120764056) (lf 9298023803242437673012) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 942181) (lf 891820491177246788) (lf 942181) (lf 942181)) (node (lf 3408207) (lf 7748461264554416341030) (lf 3408207) (lf 3408207))) (node (node (lf 86441664369572614215221262) (lf 1134990677302902808) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369576645) (lf 9150512912042392404040) (lf 15369576645) (lf 15369576645)) (node (lf 7852679219) (lf 801715503818375176) (lf 7852679219) (lf 7852679219)) (node (lf 810737552788455440) (lf 1098979471933669432) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 4764852231) (lf 136350381572136) (lf 4764852231) (lf 4764852231)) (node (lf 1053944579064422562) (lf 8043645193033766928412) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695889) (lf 828739303625916428) (lf 1695889) (lf 1695889)) (node (lf 114852675792889672121417788) (lf 828739301277106188) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5301985295) (lf 1116999922857476160) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 1117002666804314152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 122606687453222) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162407) (lf 882806686598234148) (lf 3162407) (lf 3162407))) (node (node (lf 1253401) (lf 7084360451406527102992) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 9150548929844295155764) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 1004413780866187334) (lf 1925283) (lf 1925283)) (node (lf 3539291) (lf 990883184466690086) (lf 3539291) (lf 3539291))) (node (node (lf 4362346525) (lf 819738700165857304) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 1008923970718318668) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13724936103172250681396) (lf 747672312182259720) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 1116999919636250640) (lf 111057922768956) (lf 1116999919636250640) (lf 1116999919636250640)))) (node (node (node (lf 22541666164741) (lf 1116999921649516590) (lf 22541666164741) (lf 22541666164741)) (node (lf 11142328850567594852366) (lf 1134992876326453276) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698569875) (lf 1099000914021089292) (lf 14698569875) (lf 14698569875)) (node (lf 2056383) (lf 7748515293456293724172) (lf 2056383) (lf 2056383))) (node (node (lf 9731956877) (lf 123156241842252) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136309) (lf 1117012562409111592) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057693) (lf 105015306715186) (lf 68725987057693) (lf 68725987057693)) (node (lf 3424567) (lf 891820483057057828) (lf 3424567) (lf 3424567))) (node (node (lf 6107389979) (lf 9298059812248247402512) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 9150485882748046737466) (lf 8389107741) (lf 8389107741)) (node (lf 16376438980) (lf 122609103372362) (lf 16376438980) (lf 16376438980)) (node (lf 3211625) (lf 828760191998033970) (lf 3211625) (lf 3211625))) (node (node (lf 303139) (lf 9150485864056349065240) (lf 303139) (lf 303139)) (node (lf 13490512069) (lf 9150593984532266614870) (lf 13490512069) (lf 13490512069)) (node (lf 9298276040563618513076) (lf 990866690986704904) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 89620398833688) (lf 990899677409542212) (lf 89620398833688) (lf 89620398833688))))) (node (node (node (node (lf 1204357) (lf 864780749122306076) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 9298275989428408090648) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 122604673794056) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905775554745) (lf 882782497342259212) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5033271307) (lf 1008906383028650038) (lf 5033271307) (lf 5033271307)) (node (lf 6863008549520194945170) (lf 98961147199528) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 122609103093796) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211529) (lf 1098955282677858316) (lf 3211529) (lf 3211529))) (node (node (lf 10537345171) (lf 1117015865977405536) (lf 10537345171) (lf 10537345171)) (node (lf 106115288719513) (lf 9150404814656219037748) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843423) (lf 108864469516348) (lf 1843423) (lf 1843423)) (node (lf 3293509) (lf 7248609316) (lf 3293509) (lf 3293509))) (node (node (lf 10478164998020239958028) (lf 9297861658262689251352) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 614467) (lf 9298140903429819285568) (lf 614467) (lf 614467)) (node (lf 7449960523) (lf 6567671468958578475016) (lf 7449960523) (lf 7449960523)) (node (lf 3359103) (lf 945857082320977976) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483134469) (lf 95668450738216) (lf 2483134469) (lf 2483134469)) (node (lf 10920724715757726105608) (lf 8043591149838238384156) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12322920488879339946054) (lf 74773770788872) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846315707) (lf 747674511205515276) (lf 16846315707) (lf 16846315707))) (node (node (lf 5167620109) (lf 1135009371618508858) (lf 5167620109) (lf 5167620109)) (node (lf 11363716799950966136882) (lf 900825483422728232) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549304248956272712) (lf 1004396186532397094) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3490077) (lf 990885382684229668) (lf 3490077) (lf 3490077))) (node (node (lf 3691175955) (lf 7084252365015470014480) (lf 3691175955) (lf 3691175955)) (node (lf 102816351084699) (lf 8043681235024925491252) (lf 102816351084699) (lf 102816351084699)) (node (lf 876579) (lf 1004413780731969604) (lf 876579) (lf 876579)) (node (lf 3162451) (lf 882796790993616934) (lf 3162451) (lf 3162451))) (node (node (lf 1564833) (lf 6715425574329711493144) (lf 1564833) (lf 1564833)) (node (lf 47834058006599) (lf 9150548940839411433544) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846332147) (lf 891787497707962376) (lf 16846332147) (lf 16846332147)) (node (lf 864780748316999696) (lf 990899676335603772) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 10134560903) (lf 810743601377476654) (lf 10134560903) (lf 10134560903)) (node (lf 4093992997) (lf 900805692481929244) (lf 4093992997) (lf 4093992997)) (node (lf 1843345) (lf 1004410478438940684) (lf 1843345) (lf 1843345)) (node (lf 16980590836) (lf 828739304229896204) (lf 16980590836) (lf 16980590836))) (node (node (lf 13892706443) (lf 109964249628744) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 119852807847976) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 891817740988891178) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457325) (lf 990893079265738788) (lf 3457325) (lf 3457325))) (node (node (lf 10330428900450345598984) (lf 9150395787665754980368) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094124061) (lf 837769591349788726) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 1004423676470984774) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 801734196187250730) (lf 3318163) (lf 3318163))) (node (node (lf 6509830169) (lf 7379535382582227583000) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 1117012562409111628) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104933028083) (lf 765686710691774472) (lf 139104933028083) (lf 139104933028083)) (node (lf 878287699444989976) (lf 120953527566396) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 40134926082057) (lf 837768497676632116) (lf 40134926082057) (lf 40134926082057)) (node (lf 855780147877691534) (lf 8265105201110486532124) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810643) (lf 122606955348004) (lf 1810643) (lf 1810643)) (node (lf 137455464071358) (lf 9002893890470824935436) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 10805715085) (lf 963883583041880142) (lf 10805715085) (lf 10805715085)) (node (lf 31339772715033) (lf 1135043453861691432) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305051) (lf 882806688410271800) (lf 15101305051) (lf 15101305051)) (node (lf 3391803) (lf 107759119400996) (lf 3391803) (lf 3391803))) (node (node (lf 12550643867) (lf 1116971880478769168) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 9298167921729048674362) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 115455969452114) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 945853783786094642) (lf 3285391) (lf 3285391))) (node (node (lf 1400995) (lf 981868287690899480) (lf 1400995) (lf 1400995)) (node (lf 110514207752328) (lf 9298167939321234718810) (lf 110514207752328) (lf 110514207752328)) (node (lf 16712130803) (lf 7453367386077380771848) (lf 16712130803) (lf 16712130803)) (node (lf 963877532842246168) (lf 108858899759174) (lf 963877532842246168) (lf 963877532842246168))))) (node (node (node (node (lf 1204359) (lf 89620667269148) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 85767007567900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 891817738707189768) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712122552) (lf 990868890009763852) (lf 16712122552) (lf 16712122552))) (node (node (lf 10403029131) (lf 1135014320695902262) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 1008905279020367912) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553853078) (lf 120959097602084) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3408145) (lf 91263491948580) (lf 3408145) (lf 3408145))) (node (node (lf 10537345157) (lf 5756068777307456864272) (lf 10537345157) (lf 10537345157)) (node (lf 136902151184565) (lf 9297996781644673400884) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 122609640030268) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 765703203097755686) (lf 3227975) (lf 3227975))) (node (node (lf 14832378013) (lf 864774695634141208) (lf 14832378013) (lf 14832378013)) (node (lf 1663171) (lf 927851479636213832) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 7305541231908302716936) (lf 16846250155) (lf 16846250155)) (node (lf 10939293736) (lf 1098979471933276216) (lf 10939293736) (lf 10939293736)))) (node (node (node (lf 1122437) (lf 105564055535656) (lf 1122437) (lf 1122437)) (node (lf 3154468875) (lf 7379517370382741323804) (lf 3154468875) (lf 3154468875)) (node (lf 13893198023) (lf 1099000913752653832) (lf 13893198023) (lf 13893198023)) (node (lf 9298289549712696230074) (lf 7305676342096147333132) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85771571798154) (lf 107215269232704) (lf 85771571798154) (lf 85771571798154)) (node (lf 134702591025331) (lf 1008911876090232872) (lf 134702591025331) (lf 134702591025331)) (node (lf 67626206978123) (lf 122606687060006) (lf 67626206978123) (lf 67626206978123)) (node (lf 3473695) (lf 97860561813540) (lf 3473695) (lf 3473695))) (node (node (lf 12282175639) (lf 9150287701274697891856) (lf 12282175639) (lf 12282175639)) (node (lf 855786745484361882) (lf 963869282075770932) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990885) (lf 1004423676336767044) (lf 1990885) (lf 1990885)) (node (lf 3342675) (lf 1098969576328626214) (lf 3342675) (lf 3342675))) (node (node (lf 1564827) (lf 7600869289869380583448) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 9298140907827865796680) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846315731) (lf 74774038741000) (lf 16846315731) (lf 16846315731)) (node (lf 89619861962768) (lf 909835981346619452) (lf 89619861962768) (lf 89619861962768)))) (node (node (node (lf 13355835527) (lf 878307492130979886) (lf 13355835527) (lf 13355835527)) (node (lf 7315365931) (lf 8265042150715703230492) (lf 7315365931) (lf 7315365931)) (node (lf 12470512453668972421186) (lf 1004413776973873164) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1056891) (lf 909804095509331980) (lf 1056891) (lf 1056891))) (node (node (lf 7600842263877932630150) (lf 981894683016511560) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 981897974504865832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555817037) (lf 1004403883919212594) (lf 53332555817037) (lf 53332555817037)) (node (lf 3522863) (lf 107756703416356) (lf 3522863) (lf 3522863))) (node (node (lf 10805780617) (lf 864770298393133072) (lf 10805780617) (lf 10805780617)) (node (lf 35738221977629) (lf 900819986133090358) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047258149) (lf 122608834936902) (lf 7047258149) (lf 7047258149)) (node (lf 3490145) (lf 93465468174378) (lf 3490145) (lf 3490145))) (node (node (lf 12953329821) (lf 7896071238244798824472) (lf 12953329821) (lf 12953329821)) (node (lf 40136939708425) (lf 8043744299713359953998) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980582645) (lf 828737102253850632) (lf 16980582645) (lf 16980582645)) (node (lf 810737553325326360) (lf 7453376426261984362564) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 84122371432583) (lf 963869287243235380) (lf 84122371432583) (lf 84122371432583)) (node (lf 12886327440) (lf 9298140883638609985564) (lf 12886327440) (lf 12886327440)) (node (lf 16443482309) (lf 105015708942372) (lf 16443482309) (lf 16443482309)) (node (lf 8658034785) (lf 891789699013197836) (lf 8658034785) (lf 8658034785))) (node (node (lf 1204243) (lf 1008919579315667022) (lf 1204243) (lf 1204243)) (node (lf 35737953542169) (lf 7379562416274619760686) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832853149) (lf 1004413779926663224) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 945864778902454308) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 8265105194513416765456) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 8043681241621995257920) (lf 1564847) (lf 1564847)) (node (lf 135255433986214) (lf 120953259155548) (lf 135255433986214) (lf 135255433986214)) (node (lf 3277173) (lf 9002893911361545863218) (lf 3277173) (lf 3277173))) (node (node (lf 6778331173) (lf 7896134288639582126104) (lf 6778331173) (lf 6778331173)) (node (lf 58829979639883) (lf 122608700391487) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880279) (lf 8117477194329896861704) (lf 16577880279) (lf 16577880279)) (node (lf 1134996726496591896) (lf 1098989367538286666) (lf 1134996726496591896) (lf 1134996726496591896)))))) (node (node (node (node (node (lf 90119) (lf 878297595318222876) (lf 90119) (lf 90119)) (node (lf 30239724216359) (lf 9150548914451132366872) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 747672311309844488) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9150697582724241866934) (lf 990866692060708872) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 684626317392527492) (lf 1135014320561684532) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 32439284424723) (lf 900815587817930792) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 107758515421220) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 909804097791148044) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 981902379597906006) (lf 1269907) (lf 1269907)) (node (lf 35737953443865) (lf 9150485876150976970798) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353181) (lf 101162049855544) (lf 16980353181) (lf 16980353181)) (node (lf 3506497) (lf 990902974870536228) (lf 3506497) (lf 3506497))) (node (node (lf 33537051025421) (lf 9298167898639304491024) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705601568) (lf 963875879145537600) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282128667113555558440) (lf 7248609375) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3187075) (lf 8117513246216660074546) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 981891931620196380) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 1134992876326158364) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458639373) (lf 945860934235734024) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255332443) (lf 6567788564747913576460) (lf 8255332443) (lf 8255332443))) (node (node (lf 11476885643) (lf 927843788759089210) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834789) (lf 100060658843688) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120885321) (lf 14966128676) (lf 8120885321) (lf 8120885321)) (node (lf 3375385) (lf 91266444738596) (lf 3375385) (lf 3375385))) (node (node (lf 1286277) (lf 684626313297985552) (lf 1286277) (lf 1286277)) (node (lf 9150449853405433594008) (lf 8043645206227906461748) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123709958095008) (lf 7248535612) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260747) (lf 7231952430489609371686) (lf 3260747) (lf 3260747))) (node (node (lf 221207) (lf 981868287690604568) (lf 221207) (lf 221207)) (node (lf 97926681079912863791333380) (lf 1135017065582264392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449731119) (lf 9002641686692668473352) (lf 7449731119) (lf 7449731119)) (node (lf 89619861667856) (lf 909828287046959160) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 1105927) (lf 119857706909736) (lf 1105927) (lf 1105927)) (node (lf 129204361715851) (lf 9297996768450533867548) (lf 129204361715851) (lf 129204361715851)) (node (lf 1695945) (lf 1004396184787566604) (lf 1695945) (lf 1695945)) (node (lf 114852675792889672658419804) (lf 801717703512834060) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5301739535) (lf 981891934036115520) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 963880277192015912) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 1004418176765280294) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260709) (lf 97863514603556) (lf 3260709) (lf 3260709))) (node (node (lf 14429642887) (lf 981863889644093456) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 9150512901047276126260) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892547) (lf 122608700719172) (lf 1892547) (lf 1892547)) (node (lf 3391835) (lf 882796793678037030) (lf 3391835) (lf 3391835))) (node (node (lf 8191210140627507527822) (lf 9297969744653746339864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118210990497927) (lf 981897974504865868) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727597867109) (lf 747672308961034248) (lf 68727597867109) (lf 68727597867109)) (node (lf 981891930814890000) (lf 945866977925742652) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 1122313) (lf 981891932828155950) (lf 1122313) (lf 1122313)) (node (lf 7315365901) (lf 981870486714155036) (lf 7315365901) (lf 7315365901)) (node (lf 16309215443) (lf 76972794044428) (lf 16309215443) (lf 16309215443)) (node (lf 115457138689183988937637950) (lf 1098955282677465100) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1224996691971784716) (lf 113262784528460) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558581) (lf 1117010363385823272) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605853) (lf 1004418177570586674) (lf 68725718605853) (lf 68725718605853)) (node (lf 3424565) (lf 6979813412) (lf 3424565) (lf 3424565))) (node (node (lf 1269787) (lf 8043681215233716191248) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 864793388137316410) (lf 4094074909) (lf 4094074909)) (node (lf 7852564517) (lf 1004423676739420234) (lf 7852564517) (lf 7852564517)) (node (lf 3260771) (lf 909820590465564714) (lf 3260771) (lf 3260771))) (node (node (lf 15100813457) (lf 7896107267041817853976) (lf 15100813457) (lf 15100813457)) (node (lf 4899512329) (lf 8265123247394833252438) (lf 4899512329) (lf 4899512329)) (node (lf 16980549861) (lf 9002839845076273135624) (lf 16980549861) (lf 16980549861)) (node (lf 878304192119652376) (lf 9002920942854914785348) (lf 878304192119652376) (lf 878304192119652376))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878301993364799516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 9298140881439586730008) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398212802) (lf 1004400582565707784) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8121131065) (lf 765688905285795852) (lf 8121131065) (lf 8121131065))) (node (node (lf 900803498022609030) (lf 107214598144054) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 92487031301390908245950482) (lf 837768490630152232) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7986667591) (lf 122608834625572) (lf 7986667591) (lf 7986667591)) (node (lf 3293443) (lf 990868890815528972) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 1008926176385433690) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719541) (lf 7379517383576880857140) (lf 106115288719541) (lf 106115288719541)) (node (lf 778331) (lf 107758515421244) (lf 778331) (lf 778331)) (node (lf 3195205) (lf 120953259130916) (lf 3195205) (lf 3195205))) (node (node (lf 10478164998020239958042) (lf 702645109854011416) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1597507) (lf 1135012667535753280) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 630578717038575624) (lf 1925227) (lf 1925227)) (node (lf 3416479) (lf 1098976173398753330) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 1116999920441557020) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 7379508363183486566428) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 990866691188293640) (lf 1695823) (lf 1695823)) (node (lf 16980599003) (lf 7453232280287582666764) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946296333) (lf 1008913531397734458) (lf 1946296333) (lf 1946296333)) (node (lf 64325524332597) (lf 102259682132008) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510157849) (lf 134153237332004) (lf 6510157849) (lf 6510157849)) (node (lf 3391773) (lf 93462515236900) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 9150269686876188377104) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 900818886621462580) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 891820484734795844) (lf 876647) (lf 876647)) (node (lf 3457359) (lf 8117396146029278461990) (lf 3457359) (lf 3457359))) (node (node (lf 1319067) (lf 7379481339386699038744) (lf 1319067) (lf 1319067)) (node (lf 13490495621) (lf 9298086864632337252424) (lf 13490495621) (lf 13490495621)) (node (lf 7986896979) (lf 828737101985251336) (lf 7986896979) (lf 7986896979)) (node (lf 819744752043212816) (lf 891820483057057852) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 4764917767) (lf 136352529055784) (lf 4764917767) (lf 4764917767)) (node (lf 1053937981793255562) (lf 8265006121918684200988) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1843401) (lf 1004403881369075724) (lf 1843401) (lf 1843401)) (node (lf 114852675792886373586534460) (lf 7231952416195958210572) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11745239183) (lf 1135012670153392192) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 1135017065582231592) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 1099000915765919782) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 891813885987192868) (lf 3309863) (lf 3309863))) (node (node (lf 1677910025) (lf 7379508356586416799760) (lf 1677910025) (lf 1677910025)) (node (lf 4094124085) (lf 9150566944242804670516) (lf 4094124085) (lf 4094124085)) (node (lf 1990851) (lf 945864779774967878) (lf 1990851) (lf 1990851)) (node (lf 3178845) (lf 9003001991155533185062) (lf 3178845) (lf 3178845))) (node (node (lf 6509830173) (lf 7896026202248525037592) (lf 6509830173) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 1117010363385823308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13724918087124272316468) (lf 6789167505832317108232) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 1134996725959720976) (lf 1098989367538040892) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 22541666230281) (lf 1135002774548742190) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328850567594819598) (lf 7896134290838605381660) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 105014500835364) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023647) (lf 8117450174931155845132) (lf 2023647) (lf 2023647))) (node (node (lf 1187983) (lf 123158389325900) (lf 1187983) (lf 1187983)) (node (lf 35737953558569) (lf 1135026961187029032) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718491165) (lf 122607492759602) (lf 68725718491165) (lf 68725718491165)) (node (lf 3473719) (lf 909834881834975268) (lf 3473719) (lf 3473719))) (node (node (lf 85232590957988797898440714) (lf 963849490866470928) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 532543) (lf 9298059835337991585850) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 1099000918181838922) (lf 1892455) (lf 1892455)) (node (lf 3260777) (lf 9002839868166017318962) (lf 3260777) (lf 3260777))) (node (node (lf 319523) (lf 9298059816646293913624) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 9298167937122211463254) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023543) (lf 74773770502152) (lf 2023543) (lf 2023543)) (node (lf 107212584878104) (lf 107759388131396) (lf 107212584878104) (lf 107212584878104))))) (node (node (node (node (lf 1335429) (lf 878307490923020316) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 810733698323644444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 882810539452432392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712122612) (lf 891789696731217932) (lf 16712122612) (lf 16712122612))) (node (node (lf 5033287691) (lf 1008913531129298998) (lf 5033287691) (lf 5033287691)) (node (lf 8929061901273753084066) (lf 927840484519739432) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553951430) (lf 115461539381284) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293449) (lf 765703198936973348) (lf 3293449) (lf 3293449))) (node (node (lf 1253523) (lf 1135030262339436640) (lf 1253523) (lf 1253523)) (node (lf 136902151184567) (lf 7084387492795500675124) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827035) (lf 122608834625596) (lf 1827035) (lf 1827035)) (node (lf 3342661) (lf 134148204068900) (lf 3342661) (lf 3342661))) (node (node (lf 10537361549) (lf 783709901133512728) (lf 10537361549) (lf 10537361549)) (node (lf 680003) (lf 9150593972437638709312) (lf 680003) (lf 680003)) (node (lf 8255266891) (lf 6789032397843495747592) (lf 8255266891) (lf 8255266891)) (node (lf 3383707) (lf 990893079265771576) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 98966985670696) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786378440712) (lf 8264952078723155656732) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12322848423038629232654) (lf 105012488142856) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846250203) (lf 6789167508031340363788) (lf 16846250203) (lf 16846250203))) (node (node (lf 702640716170477700) (lf 1135014320964337722) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11363716799950764785700) (lf 105558217064488) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1549291054145536024) (lf 1004400584578973734) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3522845) (lf 93465468026916) (lf 3522845) (lf 3522845))) (node (node (lf 5838921751) (lf 7379400270195359711248) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 8265042163909842763828) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 945863680263340100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195219) (lf 990883183661121574) (lf 3195219) (lf 3195219))) (node (node (lf 1826977) (lf 7084360455804573614104) (lf 1826977) (lf 1826977)) (node (lf 47834057990151) (lf 9298122893429356281928) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443662515) (lf 909801896485879816) (lf 16443662515) (lf 16443662515)) (node (lf 878307490117713936) (lf 107759119401020) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 11208302727) (lf 819750800632234030) (lf 11208302727) (lf 11208302727)) (node (lf 2885984269) (lf 7600959364060951412764) (lf 2885984269) (lf 2885984269)) (node (lf 123159128375440) (lf 891789698409218060) (lf 123159128375440) (lf 123159128375440)) (node (lf 139105000128732) (lf 828739304498331660) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 11745222791) (lf 927851487487967304) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 123151745384488) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 1004411579963850794) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359023) (lf 101162049536036) (lf 3359023) (lf 3359023))) (node (node (lf 10268893321) (lf 7379517363785671557136) (lf 10268893321) (lf 10268893321)) (node (lf 8389107771) (lf 7379562420672666271798) (lf 8389107771) (lf 8389107771)) (node (lf 7315726437) (lf 108858631249990) (lf 7315726437) (lf 7315726437)) (node (lf 3375457) (lf 828755797172748330) (lf 3375457) (lf 3375457))) (node (node (lf 4362346513) (lf 837753098675372056) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 1135026961187029068) (lf 1646665) (lf 1646665)) (node (lf 16712114419) (lf 7231925392399170682888) (lf 16712114419) (lf 16712114419)) (node (lf 89620398538776) (lf 7248609340) (lf 89620398538776) (lf 89620398538776)))) (node (node (node (lf 79791760533807327459983364) (lf 878307492533633076) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1581231) (lf 9150548916650155622428) (lf 1581231) (lf 1581231)) (node (lf 16443400389) (lf 105015306240036) (lf 16443400389) (lf 16443400389)) (node (lf 8658067577) (lf 7453376395475658784780) (lf 8658067577) (lf 8658067577))) (node (node (lf 1187981) (lf 981897979403911246) (lf 1187981) (lf 1187981)) (node (lf 66524279136297) (lf 7379508373079091216430) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218715) (lf 1004410481391730744) (lf 139103322218715) (lf 139103322218715)) (node (lf 3440955) (lf 107759387836452) (lf 3440955) (lf 3440955))) (node (node (lf 14698127515) (lf 1134986279256686608) (lf 14698127515) (lf 14698127515)) (node (lf 1581247) (lf 900825483691229248) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 122609640243282) (lf 16577781959) (lf 16577781959)) (node (lf 3482023) (lf 97863514685490) (lf 3482023) (lf 3482023))) (node (node (lf 1466531) (lf 1008889885857775640) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 9298276025712291807322) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 882780301003620360) (lf 16712130791) (lf 16712130791)) (node (lf 981891931351760920) (lf 945866979670638666) (lf 981891931351760920) (lf 981891931351760920))))) (node (node (node (node (lf 1335431) (lf 85767007789084) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 963856087935942684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625469003) (lf 1004411577682149384) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712106168) (lf 76972793561100) (lf 16712106168) (lf 16712106168))) (node (node (lf 11476770955) (lf 864793393975787578) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1116991671687872552) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 120952655151140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3440913) (lf 882796790993436708) (lf 3440913) (lf 3440913))) (node (node (lf 12147990681) (lf 684626310882066448) (lf 12147990681) (lf 12147990681)) (node (lf 136901614280857) (lf 7379562419573154644020) (lf 136901614280857) (lf 136901614280857)) (node (lf 8657838173) (lf 120952655151164) (lf 8657838173) (lf 8657838173)) (node (lf 3260743) (lf 6789203551122010554406) (lf 3260743) (lf 3260743))) (node (node (lf 14832345229) (lf 900803493189976088) (lf 14832345229) (lf 14832345229)) (node (lf 1728707) (lf 963880277192048712) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 7453115184498247565320) (lf 15772246187) (lf 15772246187)) (node (lf 95668450910254) (lf 7453367412465659838520) (lf 95668450910254) (lf 95668450910254)))) (node (node (node (lf 13221568645) (lf 109962102112296) (lf 13221568645) (lf 13221568645)) (node (lf 7181033515) (lf 819740899189112860) (lf 7181033515) (lf 7181033515)) (node (lf 13893197967) (lf 76972189581324) (lf 13893197967) (lf 13893197967)) (node (lf 2072701) (lf 7748398199865981878284) (lf 2072701) (lf 2072701))) (node (node (lf 85771370446980) (lf 927847087293972544) (lf 85771370446980) (lf 85771370446980)) (node (lf 16443154611) (lf 1116998268757737512) (lf 16443154611) (lf 16443154611)) (node (lf 51133398212635) (lf 882796792805621798) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490079) (lf 882803388063301668) (lf 3490079) (lf 3490079))) (node (node (lf 14429659287) (lf 864770297587630096) (lf 14429659287) (lf 14429659287)) (node (lf 1126004372998078634) (lf 1008905279020564532) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876163) (lf 107764958167108) (lf 1876163) (lf 1876163)) (node (lf 3178841) (lf 7305793449980110340134) (lf 3178841) (lf 3178841))) (node (node (lf 1826971) (lf 7896017195049270280216) (lf 1826971) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 9150593976835685220424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846315699) (lf 1098953083654012936) (lf 16846315699) (lf 16846315699)) (node (lf 107212048007184) (lf 990900775847247932) (lf 107212048007184) (lf 107212048007184)))) (node (node (node (lf 11208417415) (lf 107214061273134) (lf 11208417415) (lf 11208417415)) (node (lf 7315218445) (lf 9150485866255372320796) (lf 7315218445) (lf 7315218445)) (node (lf 12470404365078690807826) (lf 945832893937762316) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1056879) (lf 945832893065166860) (lf 1056879) (lf 1056879))) (node (node (lf 1187857) (lf 1008916280780783688) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1008919572671741992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 122607492366386) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162419) (lf 108856349261860) (lf 3162419) (lf 3162419))) (node (node (lf 12416458905) (lf 8265006115321614434320) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311925) (lf 9150485880549023481910) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852630117) (lf 1099000917913403462) (lf 7852630117) (lf 7852630117)) (node (lf 3514795) (lf 93465736609834) (lf 3514795) (lf 3514795))) (node (node (lf 15100813469) (lf 8265006119719660945432) (lf 15100813469) (lf 15100813469)) (node (lf 7047028807) (lf 8265105228598277226574) (lf 7047028807) (lf 7047028807)) (node (lf 139104933028021) (lf 7231952413996934955016) (lf 139104933028021) (lf 139104933028021)) (node (lf 878300893584719896) (lf 891820485607211076) (lf 878300893584719896) (lf 878300893584719896)))) (node (node (node (lf 110510650499207) (lf 963877534721294388) (lf 110510650499207) (lf 110510650499207)) (node (lf 1466419) (lf 9150593952646429409308) (lf 1466419) (lf 1466419)) (node (lf 1810629) (lf 101161445556260) (lf 1810629) (lf 1810629)) (node (lf 8658034753) (lf 891789699281633292) (lf 8658034753) (lf 8658034753))) (node (node (lf 5570256915) (lf 1117005968225271886) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023605) (lf 864786791067549742) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103053766813) (lf 945860937456959544) (lf 139103053766813) (lf 139103053766813)) (node (lf 3375425) (lf 108858631045156) (lf 3375425) (lf 3375425))) (node (node (lf 14698111115) (lf 9150548910053085855760) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 8265042170506912530496) (lf 1581121) (lf 1581121)) (node (lf 66527500754985) (lf 120953527591004) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309941) (lf 8117459203021131530290) (lf 3309941) (lf 3309941))) (node (node (lf 3557072901) (lf 8265069170114444247064) (lf 3557072901) (lf 3557072901)) (node (lf 99740291233317385855918146) (lf 630578720997998600) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577880247) (lf 909801898499457032) (lf 16577880247) (lf 16577880247)) (node (lf 1135014318682636312) (lf 1098989367538319434) (lf 1135014318682636312) (lf 1135014318682636312)))))))
set_option maxRecDepth 524288 in
private def p26454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144c21b44358a2610d221dc513087510061ca8400880b0e5420243ff872a0ffa231c39708c509ce0fa8272a1830de4860502d8a2e40b2853c1f3214d421e28c9086a16707d485950a386f2428a86dc31b21314176340905ca0e70e7483950798b8241e2830c39d20c1415e0ef9056a06707dc8195069873a41a2824c3932091414e1cc9052a05f0e64817501589fe405213ac37d04e9092e0fa824a849f07d4127424d83ea09321d8c3990761134628b84d0882f0e7420b4411873a1042207c39d081d403e0fb900e85bb0dec16e42e186f60b82171c37b05c50d161bc8344867f0de419f433d86f20cf210ec1f3043908660f98218843f07cc10f425183ea094214ac1f705290a660fb829888df0e7c237421783e6085a1e9c39b07a5127e28c849e893b146424e449b8a32126a16dc37b05b50b7e1bd82de853b07dc14e429783ee0a5a14dc1f70535094e0fa825287ab0e6c1ea43d187360f421e6c39b07990f3e1cd83ce88270e742094415873a105224bc519092d126628c8498871b0ddc1c645278a2a149a26cc51709b1135628b84d489a7145c26944d78a2e135a06bc39b01ad432e18c90caa12307d484850318a3240c2827c1f7209d40e61bd9038a1b300f4854812c8d531e1435446bb8d7606b2369c7850da5435e0378dae8ddb1e1437650d58b9e434e1d487150efd09ce13980a3049d406e059901aa1a315e430c50cf80ae018c1fa40d780c615ec1ea40d381ae034c01643a987220ea2866c5470042086a865c37b0bf604f416f50c98a02149a850d0c92142267c1788aa4a1430c1c85050c993b22d5c17a8ab4a16f04fc85b50c7839a0d2c862c169031d430e0e78761031e1ade38586b6a18318c419f50bf848a0cfa85ec37b027a0b6a85dd0bb217a2674179899aa17b0c2c17c8aa2a1770c3417b8309139142e602b803d010d3a2620d84291d1142be334865296b72d6c85750b78a3218041e2849ca16b27b4037896aa1670e742cf8552a1631454858434186f20d02858c1e50a4d2d6e5ad830705e22ab25adcabf05ea2d6a857c9d313560bbc4f050ad8032008404350aba14a429a854c01d010d429e02b821ca14b15e433a428f83e20a3a851c631068142864e582ef13b1427e2b8804b0b12427603d909b8ee21a5e3aa869683c307840b2509986ee078c1c65097818a09ba1a1c379068542561bc86310685424e0ba81a0a123167c0558250a11f19dc2e4864aa117156c2c4500b92c202bc52a4bb389662eca748c4ab094a12a45df4e6fa016422c737841b1d21422e805908b083239ca846c3e90ab60ea2845c41f20173a1c74284251cd5271680589c521162c341858b14a1170bc417c8b2a938b402c4e289b505e626da844c6690c39421e09f849a9fdb108420e8fec875715841d547158eaa1c52842c1af0372059231ec5430a8a18f2808c57b2021420e1bb81e90719420633d8384a0ff0e6c28d851907a91b7e3c386dea0fb159c2b18ff0a0f73bdc2af8ef8a0f3044c23742cb86e60b2a83bc033074e01dc34ac6950e1d41761b7905ca0eb00cc1d3507381421042838c6ff0daf1e5c36b506f8a1a148c0c6906d8eb241ae3c786ae8c5704fc0b240c18c5a18ac2a940bd817a004c060421b83e6086a834c0a1082540460f99010a0cf06a407350658c5e13fc32c506382d6131a830c0a10829417e28681db20ba148c383875d8ebe1d7282ec1db0711416e09e81e3062a059282cc3790c7219d282bc5150a06149a82ac51706f218ec33a5053808a0ec2828c5dd0cad413e2e081130531413618382f516b1412e2ae8202a09315d402883bea08f1b1434ac7890d29411607b80baa08708ac2c350418c6219d21d1c391074540ee01d903aa07f0e441d5503d816e065c0cd81c6812303c404847738f061dca81dc0f1017540e6302814905bd40de07c808a8e471c8c3c3870ca06b05740ab81c6a06716fc31d829aa06318140a4849aa05f010c1d8502d8c5e1352048c09f016d023e0488011011d408e1ce9022a05740ac0af812ca05704140e381590259408e2cf80ab0825041e04f8271049d04160838105038d00162b980050b121b3681186cc8887146c221502984ba3ad2813cee704ba3ada804c1f7057e4022812cedd04ba3ac2390c7550e411c663c387228d0b1a1438c4005800a00042b98210a0471e1c3b547298eee1ca239dc13f038d1a36346873a8edb15c41de46878d0e1db2810c5890a62172a38dc6870e351ce639287830e71407e3c386cca03b15cc2c4501b83aa14340378523203303ac80bc75b0d431ddc35041478286051c0164141828a05040164139827604e401650158c5e05dc26a5013818a03a2216c5a3016610b2808c06304391e2e37987970f150e1e1b78386a01f0aec0848298a01b403417f82e705f62ab2806d00d16b60ba455f500d85da0c0c551500ba016403418282ed139140368058b5b05d62782805c2ff05ce0bf44e95009821216dc14c5007836206e40d04fa793f22f642528bce9f3f401c7d384291f3d401e211841d1f493dbe0d981bb03413b267648e65084e3f52764c429084a3982150c2a11d92401a723ce471c260aac7334ec9a0123bac1518f7885433dbc15782a1055a3b22804c2a505623af2803d0071edf3dbc15482b31d753dbe76d82a71edd401e7658f6d05563e721d2c3910749) (q (ReplayFast.packedGroup 6 0x456e1408330a2b3042414a5157829212728aac13f0939454e84b864a9613031c0628b08a13f19e484f5151873e0e7426951438be60b2a899c01d0259449e09785ef08b2126a890c6a50e65446e35a86f886e313b41b850f184fe0b7a840c465206141be343870ea02b00f4833802c96a7058401e8b51a0ce021a5a7c343019a08e489d4b4d9be23cec1118ee8968f41ac0c84b418906196a59cc7470eb12cae1c38b1b83222c5635a870695f7031c0734a39a2360ea24aac95508aa2d4413c827b1656076c4aa845516a22d0458a8a3916720d8c5a98349163605d484a82390d0211345a38afb0b4e033413686db169e41ba59cc95508a62ce45a0845516a2420480a9142953f05a454f417182e205cc0164b1589d644ca54fc359224d25564aa8b4d21e2113c2258b4116722d1c063912103ae2cac58a8a9f0d3601cc05980e4a243031c28180b301ce1a6c3958b15165645145a98659224218c432f8b1b0692047258ac72b0dae09dc57d85a722762c54137514f82ee0682355c6a10d5545363a3872ca1e32d344aa8b5103b22d040598b4f229a2bec13b8b2b153e1a0429190190eb601cc35090f1167145360ec80c501ce1a6c35086d70eb6148c32f867904da2d4c11c823b1636452e0ba9094969f13a426e8b5320ca2d3a8a4c3b30875451e3348658a28b19ec1b1811ca28713a45a951418bfa19d289fc3f9227b169c21c45bb8b7619d289dc5a704d944e62c491378d0e1b12898c59d04a5440e23284d50cd2126a5a6c9551472072c5a080b12262113c2258b39168e031c07386a10e0a2d3457d827716562a7c87f836122062d4a5a6c1cb0162031c073869b0e561b5c2d3877704da2c5621d8439076a0fe45a68b15169d44d631784f70cb12c5654f820704762c5458d860520a943fe1b290fea1c34384073513192aa28e45a080b103962d442759131165644ce1b09080a263072c1bb827715f62a7c06280e70d361a8436b875b225a148c5a9865f04da1ddc11c823b040e2c6c58a8631212a0cfc0d781bf071a0b4c33a512f818a039a896c4ed0cf2148a895c365222544a60b491278c4a0cca39dc5190e7544961c3864d22471d94380512188720fdc1fc8b4f0c5e43f208ec1d70166442a08ac11d022a00b288fc23b066544760ed9080a2371b2c38b51198dae1a6a88bc62907f2131a0a0c14105c14456066843aa22707342769080a22318ec26c510f827a0b7a886c0410171442e1c390f301cd1ade35b8792a2130644359c6b301cd441e09e82e0a20b015c10d509fa13e148a881c51508aa113c2258b4112aa2ce45a3807303ae031c074869b0d421cac3828381070e0bbc32f8b15087210ec1bd83f9076a2d3c5a6862f0c0a19d2880d0f3070d43fe33d8386a1fb05dc26b50fb80e603a287cc57b07a543de0b584e70c46131a87ac1e90f1143ce3518706a1e3039c0638447168d40560ed9081094213745a68b4f0dab146423290148a0b14140ef4269870e09a436a8704a1df1a041c350818d024202876c0c7087143ae0c890e9a0da148a873c62f09ad43961da843a83cf079c29350e383ce1e220efc1df0a4d4386395869aa1bf03e404750dd8b4e09ba864c72b0875431607586b38d421aca85fc68d0e2542ee31184c4a15707040b2509f8c9a425e3b28758a11b405c0745081a0ea0e1a83bc38520eb1c1c837c75d0a4540660ec80b32032148a833c05300aa071a347c68f0d5d418e8338190a0bf06b4333504b807602dc81ec01b010d40862b290d4a027188c3b34761818e03a237dc6fb0ec13fb608985c105352d6e020903c8f371564810479987c6427a3cbc1f321551e560e7906e8f1f0e4483b478d86de417a3c4c51521911e1e1be90be8f0b108c7f64783806642323bec62d0ce91dde1ba90968eeb42ec5ad476d86de42021d5c39107551da61c890748ecf143c831475f87261db23aac1ed20951d2e2fb8616820f07d4083438986de0e22136c37504d9101e1ca84068e17075c80945238a1a148a1dcc39307710efe1c983be859b0dcc166421383de084a108c1ef042109be1ba826e88070e54201420383da080a148c1f105210e161b7838487070dbc1c1438186de0e021d3c391074d11861cb846087770e4c1dd43bd87260ef21e0c393078111761cb845c88bf0e5c22f44c38a1e130a263c50f098d10e628984388d4b1c2c35247098e161c2237dc70b0df51b7638586dc835b1d7c0d646b58ebe1ad2398c75f0e611bf63af874a8d471d7c351400f8dfa003a365c6fd0d951a6637e86988dc31bf4370468f8eaa1a3a397c7770e5d1b663bb86d88dab1ddc36a46e78f0a1b9a081c78f02051d963c7878c8e8f1e3c3a346f58f1e1bd2372c78f0dc91afe3cb86be8d231e5c34847458f2e1d12395c7970e551bce3cb86f28dd31e5c37447638eea1df23a9c7750ea51d0e3ba874282df1e0c0b747518f061d42392c7830e491d063c487408d731e1c35c46838f0e1a0a39ac7870e69199e3cd86668d831e6433346bf8f2a199a29bc7670a6d1af63b285368d731d8c29b46af8ed214da0d6c6bf03591aae35e81ac8d4b1b040d646918d7206b20b7c6ab02dd040e3528102801f1a44007468f8d1e003a345c68b001d1a26344800e8d071a0c0074371839e143429187590f1e1abc862433186e20cc2199c3710665131628784c4886f) (ReplayFast.packedGroup 6 0x322e07b80bc98ef04042d8846298e719fc1c44c6f802a008c05d4c65803602ea616c03b2385309e00a8023017130861d48c1da17e118260bc51108c1183630685ce981700540118b5581ee02e23afc4bb08091b162b885868d5f1a541d4466d8d0a1c341d4459386f20dec1be8585849a4714125425399b6094c2c2855d0ab632122c2cd3f0ad2328a129ccdb04a631ba264c5e50c310a968cf8a8c853b012c03d428d8a9217b2129c28d04a60a7c60e85c306f60ddc14e8c77054a467463e429d853e30741bd837d05563082129d1c704a634b469f8c850ae2466c60b83e3046200c48bd8202851744dc2c24253851a471c14e85ad0d8a094c6458d5905160fa411891d52346352c364841b0e2a1da2145d1c71ab219b464b875f0b26474c66a42538d8a094c6548b5500720f6c11891cb0751094e36283db0ae216b40f8839106f20dec1be8c0b233630040258033042e086400d854304a631cc2c9828b0d5e324439084c90825302e2d6837906f60df46168231042e08648cd8c970036150c2c9825318150a7614e8c26986f00e451c429d86f20dec1be829d042d30b601c83db147328e4101428d86f20dec1be828d184e30b414ec01d053a151410c4c2d86f60df410b4c2786f60df463b8c2199da085c610854306f20df400d825304b23342610c37b06fa086260ec37906f60df414b82950a8a007410f428d851a1b166518d852362099463244c9885e0ef2146c28d0d8a13248cd8c16899313245aad19b186d1326336875f23a613242c98b54899319b43af8c970b6213223afd19b1841132601c91c706f60df410b821923361d7c00d8543183a309c342841507b61c3426483a7084a30b264bc66d0722325c0f886bd0e361d7e8e3837b06fa085c10c919b008e006c2a18c1d1842104c1ed842f0ebd19b61fb866c992f471c1bd837d0ade15c410f8057183919b6336837906f60df464b85430b42087c00d824a992f0de41be8259049a2d568cd8c0a8d8b0a348cd8c00851b07c48e3837906f60df43628231042e08646428c8b195e32a4023801b0a8615bc1c8803307d2094c639859305163244209842f0ebe1a1438d870d0d7a1da42d88c9d192d0a2e2c9839103e20de41bd841b01320e9c38686b90d060a341458b548d8b471c3628d2d1916356401c83e923aa352c20d83a70e2e1b2c3aa82a71a2947568e391d304b23352362c6c523aa321264ec42508e63272362c57107c6012c01891d523ba1b0c36486c50d0a1a5c34383bf00f612ac2c451dd8eaa0a9c68651cb8ae20f8c8e551d58ae20f8c1c987832397472c38751d386f20df42cf80ab04a5472e3438586a34700c4155875499b731bc66d837d06f614e410c517ba26e161a67fc487179a45ec4f94487890e3e9c25184ab13ed33e62a1841299b731bc8e3837906f619c41be837723960ec41eb919b23aa085c10c91cf008e00742a2856f0c3a0a743ba8cdb19f211e467f91d30b620efc38f868d08f2468c67f51db877e1184346871ea273157489c8754a3b3283426e8a10a3af12945f951d58ce2070c0da837b06ee059424181250c2e0c928e9ccf9091233fa4c2c68109ba1e324bec4ab096225f24bfc97f125e12944c251cf86f619c41bb91cea3a3144c06681aca39f0cac19191cd8bca185a8e5c37b06fa004410b51c98b621ae28e3c37b06fa15ec031821ea38b150c00d821ea38702248e0c01b017146fe58a818ea37b10f481151bb8ae20ee28dcc05907a546de2b591b5807e0fcc1d84cbb8c16173a637cc6f1975332e01f83b098df31bc1318ccaa3670de41be91aaa3630df41bb80f704f946be1f383a8945728b4515834d147546b63058954a357027c12551a987c615c402583bea1170f6c2b8908aa34f00e484b51a58b62468e0808460938f270c4e084df138d46768ce8324a34316b42e7519fa33e0bbc17a89b6a33f26641788a90a33b19c430b519b86f60df402b8216a3330d7c3b6510b83ae442a2ddc5bf0b75465e312864ca32b15ac817513d819a44f229bc68d0a6d454e3ae86fd0a46068c263512d89be188c33c81cf225a0dac8a9519387ca422a823c031045a159c158807b208e080a8c8c1810c7613528c7c5dd0c3543ce8798388a31b05a43128330a317180c17151898cf2137c291518783b22bea8c2c5f3026e0b32894c36d047644a284bc5690751193e84b864e97e312c42528bf0a3070be409885f1059945f623984d89d233a447d5860f20093a4630586131f5928165d98a1113d6129c5024bb39d222ecc5f64a07940e45f24c9c4af095a264a8c0d1812306128c5dd84df1785460e52c84ed176d460625684a117d2137c5f84a07895e281a8bfc4a11349127e0a4849ea2fb3fe45da84b113cd3fe625184a513d9281e25684a1140d3f8e73787851fc610a47fc517b89623e9a53ec4e909d6137453e517988ca125a4cac99509d213b44c7499593f613ac4ca517783a60d7c33d82fd070945d61bc8175038d450e0ba8342a1df04dc8a1433383b608ec1a4862902da43bc19986f50e0141c6838826ca2e7076c877517182ea428a831c1cb0d461ad4831516fa25a45b680b80e6a2d704dc2f981ad0de20b2a8b4c117024600b2355c6ab01cd459e01d80b6a2cb119424d50c5a18a062a8b1c049042545860e4818ea2bf073c896511ba236063a8aec03d0111))) (q (q (ReplayFast.packedGroup 6 0x333222dc2b112a906260c4847f08b600d45b1445b97e62ff423a8c9b194e11fc5f08c830902116c65987130b561d8c30585cf06d2172a618c161010d2ff6240826117e6329c23f8be108ea116c6958ca708fe2f8438786870a32146c5fe81f90c16422c68b80d7197a15cc8c94bfd88ea34742d587130ec632ea5f9c47f191209846884be18aba156c6444b63806e3222538c2b30556337a22dcca70a2a146c8fd83a908b60f5c07c8456941b15cc2b886bd98e2035c647452187ca435222dcd631a6a30941cb878283df297c2708bbe8313062422d81ef0a421af4210866f0c2e1d7e28a85190ebe3e9c5ec812109c229aa3afc51717a91af622d818903de14842108479194e182c28a85171af612ec5e985190a2e128c5e54521994e35bc35e860b0a411af633786168a43329c23c8d630a4215141f583df184a47f46a645458a2a146428b8bbb177e2ed47fc84e10242297a290c5150a32145c1f68d4d09122fa45f684dd179d147e28c851b0ae615c466280d71a9912f68908438891f14cc2978d3e87fb156c1f482310b110ef628c851b0ae615c41c8ccc101ae34c20f7c45b0312329c28c866f0a36185c1c88d351a92182c1de83fd1982123c25d81ef1a720f5c1ef8ce91a6215141e6448f9982071428a85190cde145c5f48bf3122212142529079141a338c171816116c60b1c67b41ef8ae607bc3058559072a12ec69c8ce914e216a435e86870b12089464443fd9a92182c2ac83950a32145c28d80d71a6215c41fe84bb1a720e7c83c8ce919c629c42d481f10d721de42e782ab19110ff60e285150a3219bc28b8be917e6244424284a520f233a4506854502c20b7c85343bd994e35243058095072a2ff433786170a2a146428585170a36306c01783eb077a330406b8d3107ea2eb45df8bbb176a10cc21885210a3e12fc25e8491091e417a1dec3eb1a92182c2ac85190a2e07bc2b9822b009216243b5876f203e1a0c3b18cd1090a0e7c83c8ce919c616a414185ce872319bc0c4861708b6329c1c8860b18622f821c8cca7072215cc2b88be28723329c1f280370ab6479438687191ade1d7c38786870e2e1a6434283910cde185c28c851717c2184c685848519d21514677839f20f20ecc67881f10d720ef46678cb307fa2ecc0468c3d141708c414e408d807a058402b808c87fb471c1fa43bd8766145428b9049077a128c25583fd14162ee40b083f499df329c28c851b17c6357c1e683f1208630f2618c55b0a6215cc2b88be3006e146428d91e50e261d8c2e58645197a035c68b4be38a32146c66780d71abd2f8621380370ab60e4428c8517186235bc8f2870d0e321d7c242839f20f233c40f886b917aa29c628a85190a360ff45f18be109c21294538812123d133a628c851723851d7e28c85170a6616a43af91c31af530c601b855b23ca1c4c3b184850d2f156c28c8517073e41e4085846f0b52172c2e78641195a0aac677445b8312329c28c85171ace360c04a855923b6116c69e86971ae20e7c83c8ce90b5a0f9430590d50556328234bcd67031202546538d8323b647e422dcca71b06156433784791ae2185c305845b07d60f7c61891fd1aa9116e90383950a2a146428b851b241212246aa80d723fa332461881ef009208ac2c4876b0ee21a0c34b845b23ae01ea904c5190a2e146c5f48be107f22f3a8edd2070002000c01b802f1a7a30c423c91fd1ae235542d5848907be476a903c5190a3615cc2b88cc901ae35526c2c4bb18ed28d6343858289e716dc08482bf0535062623d8483015a329c0db81bf0a2e36146448ca1193632542ad8037084e479425d870d0e261cd43a98c7718f60afc0d08c83031213cc1b48a349b0b329c241847b1b09481616790089b0b00d42ae85190a3609846888d211a3a346425d91e50e1a407c38c87350ebe31dc297853319be118c22e9009001212241628d1701ae361465e50a9802a42a2901c5170a3641ca900c0f3010d0ef60288575077936262588be09a4b03dc22b468b8d1a1a2a653cca71b12098c69251ff80b241fa8fec5190a3601641f783cea3f7107481f51f988b212128fbc5190a2e146c208840f0046152423751f5890219528f9c5170a3602ac2cf8416a3e316dc14d51ef8942270a8f4c5150a3647a28f6c43b0cbe148a8f5c7630b9547a64ff84a31401448e8918648938f145428b89c6a3cf146428b91a2a3cb109c81f513b819a44ea5e8c5190a2e2f2c26f8bd0a3c712dc8f0c7410e1d41c606685a720e1477e0cf80bca3bb076c340862309be0d7c8cc91d5a246192a8e9c4a7095a2b928e5c0110a720ec25d9c6090a2a14642588bb2a38f015c01e8161238b03e404351c3821611ba8d8c4ab1695468e1cf9078a33f03e485c517b98b2035c622516380b20f3a892c63b03020d0a87cc67b0c4644924bfc06321f125f64be897ea26f01441084d85844a084a6acc2611be11d7e04a84210ebd352e12b8dd49a7f118400483be9a5b18bc2684d158b3e1052201c0950b22100a676c57107c6012c1de4cdb859e087266ac6310ca933462b991628807108c2014caf859e0a6224fc605093d32a629d8539087a0f4400d8412993b00d40188d9a9867094c1bd8377044a088c19181611865325e85f903e94ff12cc53f4c918d02148a105c3590ba108260f7820904161a3a595c1cd1655) (ReplayFast.packedGroup 6 0x2346258c61188216c4080848900723082046c00708f602441ef804f0ab6002c1c983b3074e02341fa9203082e07b401c83a90e1a1c3c39a86871a7210c41178d0119fa33746848591239110c623d83a72326184c2408d0119fa33746c28d02882f0e4c63d8c9b195a32540f884890b6204042c88416811b0624218809107be002c1c984c1011a142c63d8c9b0a3e12242d881011839142e2ad803907521c3438b87350d32282c6158c0f09124692218c55b01220f7c00583930a162ecc260808d08621dc438a851f00720ea228fc783180910c62ad84308a170534048800b076633bc1fa400781220f7c0c4804f0016402416780070ab60e9c6208c4f007208bc309850a800f02441ef804f00164024167847b0ab60e9c901851f190234046848cfd007212242c8841b07521c343428719077e001c20284bb0902340a28fc091009e0f7c23d800b20120b3c901866f0c3a147c64d8c951a7a12ec2408ca08a3f184c2ad83a7007208bc285cbe123251306337861d07be13043098ce3189d130628c8bb50912338c630448f857a0a62218c3a70b050e4627584e11795013e6448d4704c63442005c09107be002c0278cc10a32145c28d8189188a11e49018cc7198a12245d48bb107f22e7a027c00b01220f7c1d3866f0ab6013c0c48c4518e207b42188cc708ea11ec664861707221512218c3930a32122446c88db07521c343428735091e0efc35c80470b5616c46678d5f196d0ef62398616801702441ef851f1982156c005804f07521c4c3b1847508f6332466783910d2d013e01c8c708017147c660855b01220f7c1d38cc70912002c39b868d0e361c4c1df804d80020ea2005ccc700160624622400b8a3e33041de8cc50016106c666400b81220ecc28f83f501e61224660855b077a33141ef8bfb07260e9c28a85190a160e8c386870f0d0a1c6434383bf0772123c0058007009e013421886b9080a16bc31384c112de2f340ec8583035a1844333451f877a3314048866f08f2120c66386170722122490444178a6e11821ded1f3196a480c622825b19790e5e2ee86168723182c66740918122146428d86bc8123024460482310aba146428b8397183e0e7c83c847b08f215fc5f18391055628e21cbc1891ff2024460480310aba07b41d383970d922f8c2d585a519860ef435c86c30a3d0ef62c78417077a35322d2c5190a36035c306451f8b4a147a364c3970d92120c1c846c981223024018855d0f061c5c365851f0c1a1b2482f460d999a098c82f43918a32146c1c840918a42345c29080910a86323c130860d1ff11b2615382ad0afe481465c460d9986041c12a8cd68a430fc46b343bd8b32041c66b4091a3fe323c290857f077a32e48ff875f23fe410c290857f077a32e4117855d23fe330c02b81f303123fe401e8109013e00b41cc8d310072080c3648715207e47cc6a684191aaa067c01d80908a4347fc6618057038a19bc13f852105be0872290d1ff0a4115be01d80f10115148666181891a723fe21d3c56f0ae615c42908c0923fe330c0c48ff9074e15fc3068d3919710e9e2b785730ae2148460491ff141a0e9c1de8cb90ebf0ab468b43bda3fe0ef2290c5730ae21d7c66185210afe0e9c50682a719f51d7e2b985710a4215fc1d385190a36035c50682a71a2d18361d382a3141914861f58067074e0a7c2b885730ade071428a8519036e19bc28b851b0c1a32e40b2861d02a6148430989ed17c616dc3af80d707ea27e423e91d9240d1d7e0e2866f19860b8483f801d053118362b88573141a2d8c3068be320120b3c661826319f5183650685730ae20e9c2d2c2b320bd15fe28c851b19c914861d382b11419147e1188202877b330c02b8cda874f15cc2b8857f183e19bc1d3861717c6182c845866b0a2e06247fc8a0d025214841de847f2406481c32b851f09761d7c53d84ef17ed148630585290a6214822bfc5710ae60e9c5f1860b0a5214c450684791aa10e9e2b88573074e11ec60f43a7890612041de83e50c1a15c42b985290a6214bc28a9207058206247fc8a0d16c600e451c83a7084a08c42bf870d0e2230244aa87350ee605842ee85a5138e2cfc26f84a508b918362b98571214e307c65c8a0d045e06247fc85290a6228e41de92030a3e120c5f1860d0ef21e0439a86cb0406000c23184bb08fe481a51cc03907ca28e2853ca0d0ae615c465c86130a5214c423d847917c635461de852180721482672cce501ae32da60fc5190a36331c06b8d508c1b14a4298860c9813146428d8c1f01ae30221d3c5290a2e146c1d3841b20e6147a845c5c30cde185c8d6505f9a2e33ee28c851b01ae32f265cc5190a3633ec06b8cb8a087335c12a8d169ff3146428d917a8d27407c3494fa7844a08c46044d838ba200e48694a0d8a32146c5064d71813e093a6b3c5190a36458a6afc0410cd606fc08484f3005a027c1a14d3f9a7e46c44e14d3f894612c44df4d3d8a32145c309848917d134e60b08cef81e242e220bc5170a36028420b4ce38a2a146c6924c47988e47cc62e4cbb9ada12ec6bb418999c632ec0c491f318eb097c63a4ce98c82172a671ccbb19592d8e28c851b0ae615c45b14cd9804604b265dc18923e62ff6132825719b12fce080829084170d441054be1a0de0ea23b4c3e90ed108462b98049045608425b1cd5d01ae)) (q (ReplayFast.packedGroup 6 0x97c1328daa9d4f3a9c7a88f1504463822753cea71b7a08946e64ea784623a9a712cd9d07b6368a702c26104aa38926c9c2551b25372676e841d1dc136e66e48db9044a3812914ce1f044638ca913d2271b1e096c6d552279b22095c90b4d919b2208946d152259c3e08ac7064ea59e1e08ac752522395a612944d0522193422b641858ab69d473c241158ea29d4f3aa41158f149d4301240258ea09b973a9c6e28dbb1b5208a46d74dc59b8a08bc1108dca9b8b37146f14ea7a44208cc113822d1d4d48867988e9b04563b5a798c23104463cc290fc5610ab63c5290ec55d0ac615a47f74dc5844a371290dc033204101e61158078a433012c3c752179ba608946e045d18b56174290ad2151bde36c41128dc6a42b4854773822b1d39485611182311e71474e5668acb09462b1a89fd1d3227d484e5bb830713c5484601481f72182060a8ecd1d91749483e5668acb0962267a906d20d095a12bc4d5520d935212cc578520b8bbe185a78ecf1d045608c474b4f1d9d6e088c78e52099b2609646c7520784b238927b5c2571ed5352e6d28d4b1b79481677b8f6304aa3ee209cc13902c9373e6e782591b5d47fe8ff8a4906aa2d928ffc3610692290a8fecfab04ca3b5a8fdce6304ca3b9a732ce651ebe095c77451f986aa2d9a836c017004a02fa445c88b20d9470e0b584e10861222e8e1830b111547a61ee8e7ca3cb12c42598b7e8c33177c30c51db8ae644e2861d0c12186428a8ecc4b113c5475e52e8dff8962263254fc39b07320fd2326cdff0c991bee8af86fb153d47068b28508a0db47043fd4fff9ffe41b2875c4e90a453f9638b81a7066139be27d86528427076410947859cde3f8c3c2842b084e3f92109c0b109d643aa028c051042547461a8835314a51ade1b586b6a1ff43fc5c751c983a6072449a4cc7998e148a668c05119a1022601d808892fb05344be51c7821612128e1c88b05e61f8a8e0c8cd05e222628d8c35116c946be0ba82bb06810e1633f8384a35b13845c4519b8b6e0a626f4d19b07ca0fac6f4519b9f6e0f9c6f74f9f8ebe2812503cf9f13ed28165038a0490ef21dc46685c911a1464e1a3835d06be291a8c6d18d22f745ec8c984a311b546368c68914a32712b48bd4a77894229da8c6c90b094223828bdc909094e237a8b5c4ad09462dea847c4ef09ce2f4a0c5c1cd06ba423c58a818aa2af027404d81c6a29b0a04877513f95e212845735137814e071a894c197017d44861cf8399090941060a4904105c5446e009824e8f1744a43c59196a22f006c1e846b78c46139c0b586b6a1ff139c5c450e989d61e52235c4fd08d5222e3f482f911151ec63d882f90f4543561039184a11f07341ae83848d6f063c35b908ea1a70bf44aa414585be0b740a2821a94e729cc1a050c382fa093a853c1b92059422e23b83f4a0f30104096507783e607dc16e50758f0e0d640b4911aa0db410c2a94bcb9f9a2f2c7dc446b88d61b2282fc12512a9410e1cf839b092d41060fb839f0b82154a80bceff07ba3bd27ffc467210d3fe623384969feb119c8184fc985f646627d8c13f22c93e7e5d184b317b13c2e3fa914d11b13946311816b0c9637fe35b818e9acf1bb41654d5f8d02074c274907522ed355627f90fc9aa30524171464f89da457c1b5864e9a7b430c2914d3983aa07444a44d17894a2b9a662c721198934260d784d49a0b06e41714d0382621c5a67dc68120ed33b627b84d699d31bb41664ce587d20f8c7764ce3895e12c45c04cdda046336e7cf8e571c9e106c7284cd79c1237fc2118da299a315d41e04ccf88360eaa666c14905c133267048fef07ba3fd2663d01701c533162ba913699873fec749841d1fdd33060e683650ed932f63a38700832b073c27090e9082d064e0c981a3032932e6276915f20da06521b8c67906e132de83783a2996b017c10e4c9d9fda0b8a638cef71c4210747854c4b83020d125fdcbfb1e163bdc20c8f10988b018c10d4c1f80be307a619c05700aa0b8a610c01123811c8636787212091307e16a821c983b04140964c0987c60fa47ef4bfb97f63bcc20f8eee97f7106c2128f068ed31c543b44bf79cba106c72c4be197c23bbc2118e1497c310a420d8e18979710747324bb5813e02ea349cff11ffe107474a407980660fa402482110d2601e25d9c03b01752d8e02c83d094f72b041b68a1894eb006c1274a73814e093a51cc51122d528362af8ce886e30d4c1b84797a3361e5a35cc10f0d71105e270841694170de482049c7858230ca48ec37523a12366066913e8feb05b488b47f3845633423c6c03919391e1e1ac918c8f07073487f478183ca18aa3b9c6390f0d1da62ad87688ee315948d7475f8c0a455a365c4fd0d951c5e2f882ca8d971194364c17709a91b0e03083ce80bb01740e346bd84a608941108d048d7306fc0de86998b760a6a34bc1f3073615ec06046278fe61fd42a9460d839a075c0e9891c8b5f18242438bcd096227ca2d2c5a5084a106c7e445a59f6a107c7d8458f85020ad22bfc6810f1915160f485268a6f02a426684148a3f027c128450b83ba0e32260c5e50c3d105e0b584168863073c0c74417839e06421fdc6850d720fec67643918a32145c1c843938a2a146428b8a6514e6137453a40078906001a046c4df13f5001e003847b0312013c2ad809107be) (ReplayFast.packedGroup 6 0x4ae620e8fcaa56f4adc25984ad13854ade59b84b1137148762258b62a3730b842bb86052371472618a90bca31f0c546664eef839e138469e4e19a31e386401b8eeea31f00d401c8e6a95470bf41758aa2a0830c145484ef7878a18148204d178bf6463a2f1c5e30ad90a3629d828c8bb748748e48ef70aae3bd22eac5d50bb6154a3a8cd170ea149ee56b89a109622b6292ec5f90c0a0ca292dc5770bf20f527fac39b078a3fd42a9523f9716128c5c34edb9dae182c76d4c378ad230da8f6cfed20713e3609f8f8b8bf2126a7c3c1cf09c2148a7c1c0c723d939ce17b8b0c9aa318146a84cf99ce6035a654c2231d7d02ae055859f049d132e265923e8d7710a435d82651d7d1aee21586bb08fe3e2a35dcca908560f7c2ab848308fe11e47c684611f0d040e08186ba88c312242b8860b08c200241df86850ed6160a654c423085632a41f68cf8995332a451a8cf988fe3dfa654c47f1f0528d6654843d076200440098cf907a111862d585710abe12243058461146a1cda8e8c5fb24b544060eb8361015e44028c9d25d0526432a0c8c16906b20642515ca2b2326474452051418a32450224ac0b51655069624a83d481d700f493d40e581ca069407552b586e604c435252b383720d02958c67b02d6139c5954b398a462ce426352af8c62196253ac219042e150c53a46e386a61b8a27fc1771aaa13fc94381a0a26f092c0519136a55b08ec75752ab862e4aa62fd861ca54f4a9c4aa830d15294a9e180830515b14a9615d832ca54722f445d802c8fdf1fbc3f6802c83c304040f052a19c420954722529f84ce38425b9c36306922dca94ec5610ab61594802524983ea4922739d0312021350e3af8c451999343671d8f631dee095c7394c859a1a32141318d42a3530de41bd82bb05293f960e981d712591ae609e837b0cea1ae48834d21827a0dec3028ccd0cea1ae6171831106721ae2650cd211941360624491a89a4334841318d808dc71724312828105da3f94371858e9fcb1ba43798fe4a537031435552998bf2125a2ebc5e10bae154a6cacd951b4e0aac6c7417b82fe05ea94bc3870c914a5618b850aa5270c3c8415111830218ec1a04793864242621c3c7930e120e1a0bdc17b0059103623285fd22f2126433486010372051c2a9840d09b135860c091108c6f11d46b046338c6618dc2a9529188ca2f4a85fc565217d4a3e1388c448b3311945e340998a26143c04c8599080d1d3e1ff874f24f94a362988582a51711d46ba528984c6343a943c0a1250b010405d5283814202ea940c47518bd42fe1d490bf24ff16ac287851108b949f6287850d24fd0eae28785110b5649f41d5527f8c8213c293ed0bf08b916463a1871e87ff144c287859107fd46ee289851123751d3e38c874ea4f7042c016527980960eea0f0c5b1051d01f603e81e0a4ef1644202521f819a487a67dc1db19f549d61bd85fb0ce934560558d14a4e7018c93a5017802e009405d4ce5a4e6339480b52758af60f42939cdbb1b660f6c6da527180ea01cc490526f8c021272936cacd159e172454945bd943601bc4c645b98b7a16e433a526b8392072c493526993c625840378ac28b6716d42d98674a4cf072c1b680af0321418631883448687418431c859f068549961b18386a1f7075c87d526383ae0d241c350dd819a4372930c5a7040e1dda92fc5f70bea154a879c1d721e549762fd90cb063213cc30d525b8632441a92cc5f90c2d495e0eb806f21e743cc074525585060b2a929c669072d102e2058442a4a317e419091550f0200f41f89240a49f17e424e524d879a492e2bb8674a49307cc13a524783ae0e1a90fc5a7227a487c1375245a1e6039a921d243163e0d8c59d524386b60da45c15101a20203aa920c059011548fe2cd840ea47b0c6c28552378bba141c32d4c9d82921d7c8188c45193948c62f4865aa45b04f41965221a27644f490fc7310db541c68389172800f001c65351c98ad2487a7fcc1d1239133b63178cec9a070be468145fd8bfa3fe28e9c1e50f1144562d391148ee300cc3b8446b8c6611aa6aac62f1aa933363028ccc988b15ec62244bd8a2612f25afd23123a62d7c5c651d385de0c245b04b5f85ee2d625abd23716be0bdc1848b56a27f44fc8e94b5f96be0bbc5c04eb1a44248b47588b8ca45b0c2418689da9d5b09947564eb1860e27e2732ce0f1cc938ee71d826504be3ac271dce3b04b23852707ce0f24593dae78a8f6b1d25383e133825d04c6383a916d22d1c26096471c522d84ca48b291dcf3b1dd208947eb5041a08240c23a8caf115ca12ac4d447118ea21c420c1c0a9099e060a907ce0d04b63a5a721c26104aa38141128e42a41b372470950039fb23cf41128eea9e9f3cd476e82251f6d3d0e7168e15044a39c2789d0031e2608947a74ef39e863bcc1128fea9e9b48349074ea5a40e3a9a6dccdb91d4a08c41118f4ca473276c2528b86a46f2ad456682f31549482655a8acd0616267a68bcd171356128c4d24d178962345a903cee1240e482478e5235956a15fc565523393422adc1788aa6a4632b6455b82f3154d48be9188ed9245e36f2918d231245e08846e652319bca088c799522f845a089c7544f579db2395c12b8f56a40f0994903522d84be099c757520984be4892770cee12411481e1119206a4572adc2bf8ad69dc3)))) (q (q (ReplayFast.packedGroup 6 0x1d1421a8489098503361fc837511b2169c066872d097a1d1c24684c28cbb073c0b5850f030a00ac00c814d094a242c474812d0cba10b43128863063a23640668d170e664ad4449465d839e05ac34083611a79068e26d839b073a0e7c24f904309324b1c96585ef0cd204bc0dc81b103821364221888b111a0b2c37886e90dfe1b643fd89111202068c41781c902d62474436842d1982246c28088f1122a0fe432e41a3a58e0e6c1cf849903820e748218443120206e433484d912224b2c3fd85ef025e223416586e90dfe1bc439886fd0eba136c43089150a02246c47888d90c460fe443684c7085a068c33d838890c30754283918912351b661cd839f093e4b1c9659043093206c444581c1073a110c0dc866909b2153c0158021004e006436c84b10fee1fc445587d502521fbc240829910c21f7a455d2cb09620e6c1cf849903820e7482184430fe206e433484d90fee17bc097888d05961ba437f86f1039e05ac48e88670fb51b6636c90430bde0e6c1cf849f258e4b2c24c81b1111604bc44682cb0dd21bfc37881c1073a110c0dc866909b21fe448788fd115620ac0e4816b10ce247443448ab8a9e00ac1ce812911de120414c888310c30fe47c28f7305663b0a36cd2cb0a021b6428187d509661bd622788188ddf140c41046d9a0860e6c1cf8499036217bc24f92c72596222c097888d05961ba437f86f103720e7433484d903821b641cd839d088600ac010802700321fbc47588e7039205ac433891d10bd1b66821839b073e12640d885ef093e4b1c965888b025e223416586e90dfe1bbc36c86eb0dea1bc439886fd03820e7422181b90cd2136426d88610fee1ffc77787f090c30e6c1ce8443073e136425981c910ce21847be87871f0223e45a788aa9f03236422788d69efb241446c891290cf31cc216486190e221844338eef87f2404a446c39b073e4b2c963849f0fc6226425984b1111a113c44b488b85ca222a32ec75d0dfa1972762c39d073e431c76088a91ac2241a760c1cd02d6063a745c503104d39ae311867b0c95392e1cd839f1f1212247c04d859f0a392c20e8f7c992f0e6c1cf8ec509123b02595c02b003204b4965887e91a31a0477748cd815e2caa465c4db104223ac47981cd02d646fc3c148c784f2022a461c1bf0ce9230601c85690832325c6c242dd8bf60b7245ec175067922e607c90ac91170e3444548a1885a093a42ec29305ba0b6c33492b28aeb19a430d40518aea014240bc027003241123f4c6690ca918963f488cb119a18923dbc4dd1e1518963db802b0042009c00c88b908924a8c31288d1102e231c27d8d2c902f1fa446088cb0c4a2344216885d09ba0fe446c8f0b0e5a1cac45087470eae197440b914b0472488232ec7670cba3e1a3f4c7b70c4a438c46847b780420064015802725461fa446587b71182111c46688b890ef02c407347b78fd2232c3db81d9085a21741ce839f016644bc868869b04761cac45088d925811fa696886250a022342323c1d901cd189631285a31179189631f8e8b119622f427486791cd6205c31292c30eb21d9409081290c8e1fa44618876a5873a2c46584e90cf2148c46681d91172114c3db519783b245b68b685229187129496388c29d1739ac40b85031cd6077c40b4625873a0e7c31292c29cd739ac745844d1196073c33c88bd09de10b442e839d073e230429187570eb21cac835876511b244f44638d611142064421191969d1739ac46581cf0cf222f427781850c7e009c1cc8019073a0e7c3db80b90f0a148c28487591ac241ac96788a09cd7112c46088bd030a009c1cc8019073a11543db80b901621e1473583f909ea231a394c7291d1620ca216c279085942368468522a5bf078c96ec31507194b6e0fc83691b614b6625884a512024b1c47a522987360e7c28885130fe24b2447a5225a44a08c491452d7835e0e3296ac7930f454b362a7853f07320e7c9668484885b09dc2164e8b9d162462969c02b073200641cf84850bca04b2745c4e112253a1618e90829b2736646c98d8e9a5b0e741cf8d2c842702c41cd839d073e13ac1098e851d1639ec33e867907f2122448d8913121a17e48bc51f186ce384a743c90f115e0d6472847298e52139c276890e8e5320ac26f8826885b4afc46087b7073a0e7c45e8e87119610b44508d61118e0fe439480b31cd70e641cd839d1cee39ac22783d911711ca60138019017510b69688e8711961edc45e850111a210b40e58503102d10b626d92bf1182031c216881701621acc967442d89b64afc46091f1118e0fe43fa87490e5210b2967c0b103213a1e74388c725a24b3c33c84fb11a14b3e3db92bf11824b4426d81d925a64b3c29152d38f6e02cc45e4e87a57e230445e83f90f6e009c1cc8019073a02ec0598be11d0e098c72e52d1917a009c00c80bb07320e743c252cf8eb61a848c348cd873e12b425784a1119a1fa47c688c2a59b04a42f651f189f247c2965c39b073e4b2609f8498a58f17e4821519786b2465a962c5dd22414b0e45086232583358446352bf87360e7481652bd82c2187a814cf691faa3d6c12c8ee49ed33da48148f109ed309541318f689fc70e641ce8fe311dd47c60bb9150a1a3461c88c913aa05b036c2214c71a3e23fb4087902c828b17ec16e90d102892f865f08c70a5772a744cc84af1525) (q (ReplayFast.packedGroup 6 0x87e281882e8347140c40c40d181a2242c0d1890d0a02087c33e89088347034448581a3104a03fc13f854f0a7e152c2a388e9080a049431384b30962236c2278908880b18fc485854f0a7e0e641ce887f0bda0dac2e48e471f76100620e8fce874b09946e4421f81a2242c0d188250a9e14fc2a585470a0224248c688e90962124431340d18346209407f84db07360e74304821f0c4a0e94486850109f6242448388e9086a1a0447a848b0f8a034422143a584fe153c29f854b0a8e0d941d2887f0802224c865862722ee2c54762440186ca0e741cf828105ce22a46608d610e0e241c35a8ec0874b0d942f282c305ca3b1458a8cc0843f18240d18825005600641bf8793043e24342008449035e0e941c64401904a19e44848747080a1002224c1a3104a18241bf821f121a10b443180ff04fe136c013854b049e0db419e8e0f0f1622a210fc4db0a0213ec4848907086a23e20d1c0ff04fe136c013854b0a0e140c4868909034604a443f821f085a189494a8893050222a40ba824f0679087e1af911c834724242a7853f0a96151c26340ff8a9e14fc2a58547034603fc22488250a06242410f84c7921612c40908626843f23a428189090a0e24342a7853f0a96151c094887f0242189c6af854f005600841cc8547073a10b43128863252a224c14c821f108a081c7908f23083a389a231c8b907e9112607f844908c6208428388f288c703fc0998449098e118c295882b0206128c417452b81fe04cc2248121098f00ac0108027003223bc25287ee88c7136c090882b094620bc3c9911d0c49112607f81330892118c263852b0a6a12942cb81210ff5165e26380ff0266112423181290b2e04843ef45978252153c015859705324a54312835f02421ffa2cbcc97056612047254535923204a41b488828a5712ac25181210ff1131e07f81330892141c231c82b0946129441787d50f261894092835b101511461cd839d073e1142099c5030a0204cc3ea84a90de911467fb84891fe504ce41988210892040c41784a70de9040e3c9862506be049440540ff81fe118c25584a7098e040c3f58501026623941b5836510f2189418d90828207040c099c0ff08c6112426384ab0a9e00ac01080270032140427a87ef11e61204092813310f618942e490831c960c548074103898e03fc23184ab08a2040c05a802b0042009c00c887b024a1fba228c35d06d610b422884450a0223cc26d850109ea21c43e889051226072c0b580cc898f03fc231852b089202d40814449898e28e420e84488a57128c477446381fe068c2a7853f0a96151c231917b121212c433e862711d224240e7818509b60e741cf8491121a14246b090751151124624587c5010a2a7a245c4fb120e05ac26d80b10f29118e23185011219118e231836d080323a405883990736396c72c844f07b2236a07fc1a3073a03fc200890b0a0213d4474890d120e101422588f507f23974058846388aa1f12202c36b06ca21fc74286248803101407f81850a02118c312908306da00ac00c84011235118e1b2872d11e612a4472810308a202c43e8440581fe131c51c8449083a23c427a8501030a00ac00c81330c4a420c200c793074b0c740964133830a232a07fc1a309b60e741cf813301fe242448381cf1ac213ec4549075121903fe099865d01fe28e4081c0270a960e7c08184891c360d8412a842d049e38fa081c0270a960e6c70b825506c2228471e40ff81fe040c13083a4876f3f842448fdc874b0e6c1ce839f1df6122478241038942040c240848907320e6c1d282611dd90e9604a839b006e10741d2870d0e261c643b184050a5614cc1db82611e050ede810836b0b95040e1cd839f0902040c1308efc8207061c25081cf09220db41cc839f020609847784103812a14441c7839f006e10741d2870d0e261c643b18405080214ac2998535076e10cc2e586831af2040a07fc4a1039e136c1cd839f098e02542248037083a0e9438687130e321cd43b1840524ee14ac29985950b2e03fc84f85cb1fa223c42ee88f281ff073c28884db0912122c2318d1301fe063c35684810d7e3f1433c85ca88930e641cd839f089119761cc839b073a0e7c4878d6109f622bc477891906b2131c51c841d08933ecc2448fae8267068c287816b0cba22ac48a890911fa04cc3c9862506c228e422687cb016223ba099d2bf10d20dd43fc81330952072446f84490f96031434888ef0d3621da455c65d02d6068c26d88ab16570d8488e4a3987360e7c72d84891cbd22ae0e7842d0c4a23e425284a1165646343fd886d120211240f18375115603141c682e5062a28e444c4b2b8f261fc422387ea91f318942a7853f0a96151c48588f50f26189c257844711b522ae96a87cc8e8f09ec3e2472d86ca0d743ff86d9824a221a32ec16b097206140d184db0a1210d448a890911de1974216862510d21e4c3fc81c9019919761fc8361098f0e6c1ce839f1f7a12247e3443582d6073c32e86d9086a23c43c98625024a1a0443d835d1a7910d60e7816b086a18942638793019a242a21ac3f9039e05ac34085230eae1d14396872b08691cb634081cf030a049469e835d1655131e21686250f2621b221ac4c70986198424484348db3153c01580210a7e009c2a585470032189c3f783f9019a1f6c21686810a462ce43ab86610e56) (ReplayFast.packedGroup 6 0xa6c865889705021e1c37b86e70b1e0ba442540cd843e0494064821f019a0edc44140cd81fe03241c7821f001e153c29f8399073e12141db85ed1056212c6968103085a21a42a7853f0bda03240078d2d121e4634064838f1056114c3e581cb02d6101422388ef11fa13940664103921e0c0c0e6835d070a1c1c35a8ec109ca23ba07fc0c9043e0edc48a40c9880a0e3c10f800f0a9e14fc1cc839f094603244178485024a25542f68d2d12220d9c0b591c311a21ac4376862503c610b4436884f01fe4b7444c40ff85d24352064c38f043e003c2a7802b07320e741cf80c9090a049406888030b86202c419810301fe10b43128807219a0c848e8880f05320ba41038f2f1e3e3cac7968f2711823a6a07fc39d073e076c7e482fb0e0647743738827056a358413f881321960a0440740c9843e032407f87930c4a0d7406886d9043d032620284a1001e0e641cf80c901a212142e1843111ca0324007839f073212142e1843102d603441c780270032114c3e88447017223cc1098904886313840e786791ca1034600792c48193087c21880c90d020342218c00f2241032621885dd019110c6092821e8193101410f800f073a0e7c0648d6122a2134421884f302ce188427690cb110e22dc44e8281026e17cc429833105d2359c37b40c9839e10144898cb9015a032447544318b860e741cf8d6122a2134427981670c42432c21886ad0d6a1bcc3c8864b110e22dc8ad889c880b0e3c10f800f07320e741cf8825090a170c092887f076e24240e784050bba2434276867906d639444838d61115213cc83a90cb0502224a202c38f104a087c1db8909039e0e7c0078399024a21fc242854f0a7e242c2f6867d1a5a241c0b584e106ce34f21dbc00f21610e3e090821f801e0e3c10f890903be003c1c7821f12121514312854b0a8e14fc2a7862700560e6400c839d073e209424292d3025a242c2f482c1057e0c2c48683651f223e4c7b68f971d9623047ca421f801e0edc969821f080a12ac254844f11c110163fd84a7089e1faa1dbc00f03be1fe4254840511bd0e3e1db838f080b0e641cd8462876f153c29f854b0a8e12842578626871f236c25287ea843f1fe4255891483e323f496c87f083470d94958400f902e003a099c4810c3d008633d90f2801f0084064800e81ff0d94068c7930c49032e1da91148043032c007802b0042009c00c88ef0946129425088f10fde235406885dd07320e6c95e83f481a323bc26d8399073623cc33c83f5088e114c03388e70f7e031c0ec908c8197113c06540c987320e6c1cf80d1019207c4211821f1cd903461cd839f0346114420e8e8d091239fa065c00f019603fc068850104fe235425384db0a0613d441088f111d623cc865888f026611543df41338266112c4734133839604dc1b9816b0a22031c1da86a50d221ccc356911510be10b41b28ec081a3003c0688132843f122473441f187320e6c1ce839f076d0326214841b0191068e1cc839b073e3fa42448fde82670e641cd839d089611543dd87c3076a13d43e383f9043e0322068c00f0266068c0078399073602c406481f1071e1224068438f87320e6c1cf8e7907b239b20f8c44b11ad068e27a800f03e23a2c1fc80c907320e6c1ce81a3076a087e7ee842908a107c61cc839b016203241fc88dd076a0346734841b1cfd032e1cd839d08961154227850309ea032c06884a90faa1fdc3f887a3076a0fe40588e7681a3113c06584f508aa112c46e81a311ae1eec1fc80b10191032e0158021004e006446a84a90fdd03261cd839d073e39dc2448e82801f034496392cb001e032c377802b0042009c00c80c90fdd032e1cd9043073a0e7c24c81b90cd213640c280cb0a124b2c0158021004e00643f792c711e212cc22788d481971404965802b0042009c00c87ef258e032647784b111e1003e1cd80d120860e741cf84990382110c0dc866909b222341b9812f25964b1c24f80ff09b6087c064845501961fdc3f887a30396003a065c0d107360e7c24c80c9089e115407f821f111a0dcc09792cb258e127c26d81c90196003c1cd839f093206e41ce90430cd21364963891109662372007c399073a0fe470c800e81970e6c1ce839f0932070422192c711ae12cc480400f82d6143c1c7800f0e921d3439787090d4a44f406387ab0f9a1ec443340c981fe034410f839b20860e741cf84990382110c0dc866909b222341b9812f25964b1c26d838f073210140e480c9122a244448083f91c32003c3a487450e5e1d5c89e852310da1a0421640c9825e0e641ce84b1121e23f41fc8e1902d6143c0e48373071e003c3a4874d0e5e1a9489e80c710d209e43e5400f82d607c43b384c30cc204048d284bd0e7a0324065800e880b07c41c78399073a1fe43fd87f70fe248a433e81cf02d60fe47c38e190eae1d1434884c30192032c080868b2349087e10f839b20860e741cf84990382110c0dc866909b222341b985ef25964b1c26d84050ff21f543fd87f70fe248a433e850707f21ffc31191530e0e199c2d387db085a076c1798388880b0e6c1cf84990372410c334888d04fe1014258882b0252220c1408341115d10161cd9043073a0e7c24c81c1088606e433484d9258e136c48a882f1222240443087570e8a1fd41a088b2843f4b2c963844f0346087c25985030fa9))) (q (q (ReplayFast.packedGroup 6 0x22b42d283491191033e014854f019e492232ec1f3242914ae0f981f50a55153e01482770a9d165e0fb831d0b2d192e3e984b1105914ae295922704b63c72314c629069e0d9c408462990ea0d5440446278c4e21d41ab88848c4f0da41a788b48a9f189c01485c70512084c12181f7003e07cc0fa801708ae09d42a7901703823dbc26d847f0afe0b9416d864b0c52047c043877507ea496c30e464b85f60d1c41d4629906e0bbc43946278b8e07cc0fa87b5107a22ec80b80b31c1e390c7104625827e493a2e3c1f5202e39922e2c5dd0c3d169613b80288b2f17941614595818e43ca2c7cf331f56089476c454f8512152c40a8355113d152e1a483611021151e0fa81f08a7f01cc03a87a085bb233c1ab889e851307dc0fa833d03764922109c029048607cc0fa828904f209dc13a80c30376084c16e87a68427153401284130426405c00f80170a7e20f4059844f011614aa29fc54d004a104c0fb81f503ae0b74059914501ce214434d86a119da41843958705108e20ec1fc92630a6b197c21c42dda02e007c00b844f01160b260f981f51d49084e0fb81f303ea1f0445f81d70166084c1b791450d361a8448186f30e0a33b483088f7114e143c0b6862924c60d2435583310cfe0e0416488ff05ca0b74448452b83e6130e9128d911b1d0dce7148e110446365a1acc0c722890a2601482790052113c80b88d30f7a007c0fa8017118e210403981f0850f0c1c92b424381b64922104c1f3041238ac120c2251cc508260f981f504ae07f678d81fb844a3d72014c02903ea399480b802903ea03dc73240298052216c1a4836310b2130c4374097889e022a036c4eb223900a641a83730fb20d6400f8017005209ec03687a880530dcc1ac801f03e607d400b80291e36088c6e8827b010d00a60fd81fd0f3e00a442c8359012e215c12182410a56089429a8289050e082229ac1f71eed14ae1b987d906b2007c0f9801704f61ea4043806f1b8d025e295830f10aa20d40fc852b061e21541ac827b012d14ae0fb81f305b613660d8838c86e707dc0f983732392215a1b9d09906b200a442c81f70636215441a828103f23af21acc02910b2136413d8359061e215c18d831d10d60b94014837310b1131e6e9832f1bb10d66014885903ee14ac42a82c30bd221bc1ac84c68a5700a442c83510a16201226cc34f10a9131e094880486e71f640988835003e07d400b87a9010e01bc0aa86a70dd2340c1978dab04c637520aac1d100de055204bc8350f5200a442c81f7003e005c75e828110ae0c543ec806d810e01bc6d840298f3e07dc0f981f5068a22f443288050a1e05ac01484c310de0cf419f84e70c4606bc0dc866905c60e3442b82e5063a0c6c1b9886b0fb220d433b85f1039204c426385c50b8e13640c786b10d5a1aa437687450d221afc0aa8d032306404c85d80970b2a01b4080820889b307dc0fa88bd100a130c1b6886e898f07dc0fa88bd100a00a419e81af071a0c6c3ec84c310de0c74435834510ca0db40e4867709ce3942014c1f703ea22f4860833d035e06ec0df838d10de00a4402885506d60ddc2a8854103e6005c60e81610f2617b441a8f3d1dd6088c6f9402990aa00a400b85c910d60c84096434583020d12261c1f703ea430225ec67f21e50ef61de90b0893f185c30f85fb06451256187850a892319a496b8340891719a430b446386820cf4228c59d1ae111260cf843581424432218cbc114ba139c5dc442d8ae615741128588880b17dc2be43b7807e022a1c1c67b23aa0e0a1cfc68121e50e761af8a6c873721443e7807311c50e660e781cd0396257a1a2c1f703ea18ec1a2438f8aca0ea215acdcf1bc9087e2fd83190c39084e05980e683e33b846a541d58e1644643bb412f8bf60b82081c16b09ca0d8424a40ff8d263a247f384231ce903462d28fcd1f7210647ea40cd9c0a483a064c7790ba100ae180830d12a9009e05b8e6480330c54285400f80560e6400c839b073a0e7c0078027093e410c24c92c7259619a40d8852709a21214066812d0bd20b0439480c911163e5c1c683630c490326064802725964b1c3ff84b1123503360078027258e04a4966802725964b1c1cd839f093e003c2a7802b07320a6424291710b860334172850b13890336064839b073e009c24c81b1001e410c29392cb073a070422181f10cd2134409785ef258e127c06687fb113224444aa88b303aa05b414082cb0de21bac48e86e510da163c1a3842c819b03241cd839f004e12640d8800f2086149c965839d0382110c0f885130cd2134409785ef093e12c433e87e30fee1f7c3f383730c520a0438b86eb0dda1b94360858f0b4e0d1c21687da81930e6c1cf8027093206c40078527025e4b2c963849f00560e6400c87f9122a225c17c84850b86402406489190bd204b44419171115e0a0438b86eb0dca0d3c2c740c9801e0e7c1cc802725960e6c24c81b12086149c3fc92c7122a121424f90090b860e7433484d1037218fc33b92cd0e5220ac0e483411d0d009e0078027073200641cf821f071e032406690b11056121409280d10b86220c48c836b01fe1ca448781030d6a1e44735862504f602dc7f1410382d63b040c78625039609ec3e540ff8192003c10f80cd2162034448c838f10560494441836b073e0e6424285c30a9e00ac1ce8d61115e) (ReplayFast.packedGroup 6 0x8ec00f81f303ea005c04381fd092a1f840378dc11b56089410941fd83ee07cc19489550fba3544255887c830f009c070801f002e1e4c2cb9295010e061c1a78872830f00a411d834f03fa1f72070c1f703ea025c86080e10fca08f404b81f703ea430401481f3019e20ec44480cd840e405c06640e183ee07d404b90c1003e005c0a690171076021c263406d8bf20e5a013c1f703ea025c8608027102200a403692ad00da009c8368209100101b60fb81f5012e4304314802700da038413d881481c307dc0fa80972182152a036c1f703ea025c860802700da152c40a406d804e1e940fb81f5012e4304408806d005207cc1bb908303d24a4c86d80e1101a1f4c1008800804f01b404b906d004e07dc0fa90c1005207cc7078187047e18a42a580cd113e081c9498888847f07d47324187805207d411d83551ebd009e01381f703ea025c8608029107a20ec2a5823b047d009e13d802703ee07d404b90c10052009400b81870f65038604b806d0a2a00a4135801f004a07d400b808b010e42c4222815b09ee037490881c6804f038406f81f5004a005c0134187816e08ec12140e186aa07dc0fa8097218203842a5889e81c3025c0fb81f5218218a4036908305ca072c01480c501be07dc0fa809721820dd400f81f3002e4a4c2cb90db010e0d54444883b11621f942f8820700de04c41668c070de21a8c0d6818701c10806103806f03fa0cbc6e141fd805207cc0fa820700de37020f5c5fb072d01b603681f703ea025c8608029004a005c11d88ad03d607f412c802703ee07d404b90c1040107f60f580290476009400b8b5503ee07d404b90c11022384c05a88a483d707dc0fa8097218200a411d881106c218a444f90db0b2e1f9425888b080db07dc0fa8097218207ac40888ad03fa227c2a5806d114907f60fb81f5012e4304012801704f602dc2d28e0f1c8907ae0f5835503ea07f411fd06d108202d471c41fd83ea3abc0f981fc83d708fc41481f703ea025c860802904f620542a591730dfe1b5c89d81ea847f07dc0fa80972182009400b80b7047e090c40a88290f4a0a0c31490db0b2e192a141c1f51c7202cc40e424383ea0d5471c80af016a1ef211fc017004a02dc0fb81f5012e43042a58e64812f025c0fa81fb9cca03dc80b41eb889a208a04bc1eb012e07dc0fa836306da0b7445e881483d7025c0fb81f5119e07ac1a483610a7e22d20f5c02903ea214411f8207113607ac45a823b03f63aba11fc1f303ea3a7478d82591e7508f6014826b04f9083e2278508840300a40f981f51cca3cec7748f5f01e208ec6f882231075025e13d809683d707dc0f981f5067e0cf43348d04823f07748a74097823e007c00b81eb012e197404381e302c20e32067c1f703e6472204bc097019e07dc00f81f3002e1e9c42881d90cf2083c41d854f0402021c8e48838840300a40fb801f03ea005c11d854f1eaa021c1408125106d07ae08f8029003e005c0f58627024a021c1008495041a08f4103835310a108f644d8357111108360f981f51b5209546e04201804a07d400b80b70a6a364c1ab85a483d700a40fb802503e607d400b88bd067e0cf405b86690372033417181eb10a2081c44d41eb80520d4c1b682071019047e0fb81f5023e1f3c0f5836d06ae090a0f5c39b0f4d047e04b80cf059221441a981eb0fae047c2cb820c823f0b24428835303d61f5c04b80cf0cf2076408f83d7005207dc0f981f5106e0834304823d107608ec78d8f551d5e3d7414082010fe61b342c6423d86a6083e0fb802503ea005c1a288bd067e0cf442380b7100218840b384e71c1e1932106c4b1109907ae428879d005215440fb854103d607cc0fa81e30f2604941c6884d106e17b418a85c910723bac7bc8f3d1ec20834107803104020a0c142823f047a1a3a164c1f703ea01bc1cd82c90ffa0494442862706ce14fe45e88308737019c32e42c986da0da41ab82c9101204943e942c983ee07d445e8627247a1f92144c1f303ea095478e411fa02e005c00f808b023e0b2441f411f8736047c14481f500e60d4c7324289802e007c04587a70f7214fc09282890cb9047e04b80cf0736005c00f808b004a047c05b85468b4b204405787b2823f07dc0fa88bd002e007c045854f1076228c96d8875095e047c3f2454f805207d41ab823b1ba10e6e00b801f01160e6a29ac7cf004a07d400b85a4812f14d404b844f07370e6c2a745a5816e20c40578d928a9f405c2a345358a6a171a04bc01f002e025a29ac029004a07cc0fa801706a614d405b836d06d2033440482072526203229ac35303ee007c0fa8017117a405c313923d010e0d5c263c7b30fca01bc2a3435383ee07d41b68357107622f4400428983ee07d43d6835306d6090e3d988bd0f49084e0fb81f5098d033e48b80cf03ee07d41b68357115a22f441440cf909200940fa8017004e00a40fb81f303ea22f4456823b1e363abc10381f9112a125444040298426033c01485a5119100a60148279202e153c10980cf03e600a413c87c903ae090c47d80c710920a2400f81f5002e481c033808b07e61d8471d869b11da106c39585350239153e10980cf03e600a413c87c903ae2124144824311f6007c012854d03ea005c753806701160fcc3b086a1082623b480b870517c23dac11783808513033c10980290512)) (q (ReplayFast.packedGroup 6 0x329a105c1250ad20aec2d68693055a07b4650851508fe04a41d386ab18f63224641810100661dc481085650e1a1c4c36f87350ec60a448d2820b0956128c4c843a78d260ab40188ca7074e182c11891388b5b16b42d581ed194211d415d8ce68d7719bc8e646b18b86185a355c1ed194211d464d46a78cde1a0c30b46958d2607b4650866f0d2a120430b46a596f612944ec4695855a145428c8a05024a2ccc59b84a312a91a4e1f58ca68caf187450246438462329a2b4c1c5036e05940f68ca108ea34046408c1300620ab428a85190a2e120423f86431a1633dc1eb85ab204215a469f863f02521422321c5150a3219bc30d8a0487fb0ab460d9021187901ee6a48c3d00f62f8a157c2af194d01ee018807b212d0abe1eb83e50cad01ee34a807a855b1a0c1568cb31a56098c6c642ad8c860ab203dc0310092088c03d42ad855e337c6418109055a0a7c0f68ca1194e06241d38c51033e41e423f81611a223054305877120de0ff2321c6930b560ab4157829f03da32841598c7b0212199c6448565194e0624620819f20f205843058c050ee232b4389864323d51a4e3498c9b1af60acc68e469383da11d465042ad855a1a0c6858cf305663202157c2af05520a9c3418cb28d1f24b449484a3125d0abe13f82ae8d170044899466783da11fc65042af8d06199c64142ad8d060ab43418cb3055e320a156c2b1055a34aa341c1ed09023282339d0cf043919ae335830105f62762335c99f05fa2ad2096c03d0259199e5388d2b054e33c232ecbc109ce27ba32bc3df0a32146c69883eb22c6306a218d1810861193e0b0808e8c9b12b42518bb68c9716ac2d68c9b23ce31ea273c4a5095e2eda25dc2051f4e08ac6024391840a47420f6c66b09b607b4329864b09cd07b623d85150a2e07b41c88bd30976193c32691f317fa31d4656464d9976099432644bb8a2a145c0f6839117a6146c8398cbb0c9a098c68c84bb1a39193e6358c4118c2096425d8c468c9b325425d8c9a8c9714540f683910c9604844fb464b829a146428a866f0c2e33fa319d1ad14950e461c881ed0a2a146428b8cff0c662f44252808c8c6719bc1cb45f192ee137c4b8439182420e422f6c0f10baf00ec632808a8b532b6c26f8ad48a6b006c0454393861228721c8c39109ce136c3358392872307b4337851707f613841c884a3072e2f52046c08d13e90e4e32b81ed0726139c2ee84a314d5139e0f685150a2e13645ed8bd309ce29a226cc3fb14da137c53343fb89c213b45eb41ed8a2a145c28d84d9081e07b465385d71ada03dc2f8855708ae0f5c1f683f31a9a30941fd823119290fee65383a70b0e1dac3428d8108f2358a1cac049009602420f6c1ed0a36145c26c840f0a2a34942eb41ed994e106420f8d4707e630ec0f68231195907b620f84d90832351c1f68d5d07e630ec00b84db0ce619ac33781ed0afa14d432985ed08f235da0f6cca7195a0e9c1eb81ed0b520eb414441ed872a07b42ae858707f61daa314caf30b922bc2313c01118c917b628a85190a2e12ec2448beb09d22f9a26cc66b09b216842eb85ed0be235b420c8d468be3109420f8d348bdb010c29d902f08a62ed22ebc5d718d610846b645d78856107c62e44d98a76150c28b851b23ee41cc20884d90026006c1d8907f07ae175c2f6842b18b231b4630855f08c2329a2f6c18918d5175e24184d989b2351c2158c5489b310942138c6a87270e441c9449189d215fa106c6bd04190b7e187849109b20b7a2eac03b16a1171e1bb85b88b4b31143af42cd859a280425189fc859b12946c440d981aa036416645698ad2360a2cbc7130e1e1d8c343879a8b1b060431d9125068202ac8278d608b1709b4330911e8ac302bc8b74553a45a0b8a2a8c4650931153e83592668a9b0f6473e405d80c201722a5c0b120c5151e057910a8a833f2c20f8fd28a7f0a6c1504535840a001c852452b81b200b2263c46522ca13ec853440d80b20eda0dfc1bf1a410e6e04e9128836313d429381b122c90146390805086a71634294858a801f003c2ea40eb801e03aa1a2c00f0bad0cfe0078632865f003c206417b801e05ea0b8c00f02e10b76007925e8283003c0a04139801e04e208ac00f02290b3600791688593003c80a40c1801e03020a3c00f028d00b6007802c8513003c2a9428583f20a0e69f89548487108c2148f40847f17e4264423d8ac21e3a109cf1d242e36aa106c253194608a463e42098bf21872100ce29044a39520fec1bd118507ee2718eee834b18bc7374135826a49520c3c0c721f5009e0138dc4827715dc0d2407d827601f20b6c1db1fc903861f68a3481a704248d440cf801e09ac01480d2819b076466340978cf2193a013c22d1e61005e0fa801703f500967bd86bb1c91005e00b80f7019a005c01381f703ea025c86080250a9a1154226827b0826355441d8029069222ec46488bf0f6e2312066c01701f214aa00fc1d70d361a8436b87050eee197c1c44017847a03840138029003e07cc0fa8017019a1e9c11d834f0f5a48f424a80870f5e081c74b82890419033604b802703ba13fc070802906ea0314066884704760d3c287816d106e48f424a85970fae20e442681d1026206b436d913b0966210c223883e819b009c28580e1005207cc0fa8187019a0d3c0fe923d019e21ca0fec34f0052) (ReplayFast.packedGroup 6 0x2e8c88e8b768fa70f8c3e947d19b9608343e847d396ae336c56143e399ca1d1c13283e28fa30a4410c47cf8f9228aa3e6c34906c6291a3e5cb7316ce0d5c5c747c986c20db41aa8b688f8f09341258543222d1f163e28b8306ae2d923e2c36306922dba3e1c35b06ce0da452946e393f6275c37189cc8f83277c8f28b968f7f12b44f046bd93521af44d247bd929601c4566419593d219f40ca47bba2360ec22d0c5a1051111a623484988f7326742528ab88f6b0284221439b80820e6a3d9c013076118d61bc81c503da18d23d8c11b00591ebe16e86168f5b18ec62547ab8ae615c479440bf8a3602fa011c01b00450b6616c81c48f53069420a47a7a4b60fd23d2c0d70f4747b481847a180be085a26ac4d50f090f8e1f18e2507d247a230cc5fb062618623cfcc0b20f11e7650e86fb155d1e6e148821c87c739a473883e31b3518d631a82888f2f450430082888a9b153473483df1ce115361f2854c8f2b1e5477683df1de91e561f283d91dfd1e461e2857c8f1f2494258896a8f17111c06b47878b660f423bec6030bfe0a22347c97d0d1d166e2cd81c48eef18540e2414b87d60f7c6ce40238046052a352c6a516fd1d3605180dc8e531ca4309860f1fb11d263a48fb707be3eba3a4c3d907ca3f023a3ccc9181237dc1ed8dfa8e5f02d405989368e5b02bc52447299f3a182c7cc4463813e118c12545df8bbe19520b1c72102c62922390c36306c2298238bcabf09462ae2384ca7b06c20d8c51346f780862ed2337c7710c1619bc38745978c16165c3b846f5808602ea0b1c36d1705056e0b1815b0a351bbe0b1815b03111bae28d80ba81eb042401640ed81ea03b40c446e98dd238842ab8e1e8dd315742b18e928dcb1b344e184a113711b6695b89548d9b2c944df82f11625051e0a384988b23164425a46c18e8612d20dbc1b712a91af625084a5133d1aee4a489410942251235cc3fd05311aae2d58f748d2b1a543558e7f04ae3d92355c25904ca38f2353c4a917dd007e00f8186836f06dc25684a716951a6607c83b68d2b385c780825f1d651a4e75a8e1d04be3c42341d1ff1cc919d627684df14b505e60be817900590cce58f8b3515ee2c641998b368cdf1a1c1a9464b8082055c0ae851b0c9602e40cb82cc803f0bbc103801e8ccf0dec09e81888caf0c6468b464f8302424216fc29305bd192e00b851b0082045405c464389ea149a27bc4f70a4d186e06782748b8309c4055405f80be016c0c441138226170465742af8ab2407203fc05500fe014c1574335866a06222eac1970311174609381468b5b029c0c444d5882610442cd84d482e306240b885ac893b0fc424e45c7a01a2a344aa82f31521001e00385c680bb001c02e45bb800e2d422dcc0070ba916ce003924a8b5b001c60e4569800e44da2b3c0070d71148600386988a37001c8ab4519800e16e228bc0070b651456003924c89b3001c93a44bb800e40d2219c00714150ff600385ba874f001c8ba42c9800e0b221cac00716a50b360039066855f001c5ad42ad800e1df2148c0072149082e003879683db001c82c41c7800e40aa082c0070209071600386748313001c0e340cd807a30c2048c007032e3072042c00700ba0f4203dca7d09b1002e07c864e800f002c00381ed1942013e07991de8017013c005848903da32840c4847518c1013e0038521194e013c1f28091191e013c1568225186d002e03d80850016145428c866f194e033490186830c2e2fb4305818918d903360f68ca10902329c28a85190cde185c6b7860b17d9002e03d8085000e145428c80cd038a329c1058751192a08948cf800a8417146c28b81c50822006c00991c5000d0716066807b010a001c653818902c2082c30981c4841733f49018c4e838b0ab482f40cd8cde187403d8085055a146435d80cd164a0c5c54c8b13038a09dc57c41c5840e487a066c2e503da15fa03dc2ad03da145428c866f0a362d145ef807b0bca186c172831d0afe2e4203dc5190a360ab45a2812500f5021602783d90a2a14642198085019a33fc09282ad0a322cf2066c04f07b210cc04282ad0a321aec59e4085809e146428b841d07f22ec40428be90a32145c15686bb1691021628c85170a2a2f9c003806703da19f425880cd140602144bd404f8cce013a03dc5150a32146c03d8bde836f2cdc2518b3280f7146428d82cc800f01ec00386671835001e03d800703da32841d08683187a183c23a807b187a06dc61585ab041506de1eb800705ca071428a8519036e19bc0b2865680f7001c341807b045a0ab40f68ca102a61a4c61b829108fe3522148c00700f6411c1ca8ca680f707b46508481180a1a4c00382ad03da3284659864b0c1e11fc90d8c88800f15a403d80068417301460d803907f9001e60282ad03da328400385c30ace082c3338c1b0072425c61b870d0e261b7c3b18475185616ac2e883fd05220aec60a8c0f06ae2fca148c609180a0ab428a8519050a048415784a3052228da157c2ad0a3228cc148c36d1829082e0f68ca1041611fc60d420b87420aba003c1ed194230f423e8c1b055e301461e82ad186e329c25d800680f71a4c34a85690d4e082c03d82ad03da3284160847f196635243218c3680f70ab40f68ca10a2a14644aa8d3f029a120423f8cb300f60ecc1fa420b855a1a9c10589550c16))))) (q (q (q (ReplayFast.packedGroup 6 0x2e3a3cec79d15b520264ed82ef1399201e03d87ba900b286c567836515691db633d91230ed9200e4ef84a9172520062548bcc8fff2c8459681fb164d1efe67187bf13b11ff63fe8d9f083636923fec429083a38023fdca2f163e0d9459d47f989d213ac52943338666128425789f286670ccc4f147f78c0a45523cbc79703891fce05484108acf199c3be85668fd30bec1848954846717743f48396845b1fcc1198ee7045a37ba119c22f046636c23f9cf991d9608c46ee47e58fca3b2c74e82291dcd1f963f2822f04423ce2129cdef07be37aa113c2530fe6089c1108c008fe7094c608822318f91fc662291b88fdf18142194607840a0864148c253052115262a185490c0e07b23f5c4fd082116962d28d50866b0cd44ec830913d91f9e5678acb09da286a3f2cf25044a3e623f1cee51bda08c47e947e184c2095472041e19c62078471347df8f8628b41b18a3a8fbb13742758a208fb70d241b08a448f6f16a456b475589d21eda12bcf5b1cc2095c772428b85161d523dcc7b915791f3657489ad094a2bca3e3c20721b91f1627284e117451eee57584e514451ede2778a228b8f2a545478a97153a2a143db8a9a8b272e7c2c98ba48763156c1d84469805611a417d830313c111a62e389548287050c23445fd8bfa1ece14487918c021e42357cf271d9a08947d14683845208bc74f45c7861a0c244db4201840238422c9c4a31745160e1bc81888a2b40342e34455a04e098c81382591eb90e966de83a51ba9114e2298dab04ba36c2229c25904c63742226cea31b6d096e73292a104b6098475c443184ca099c76f43b1996e160a1d2c2551be10cd6186830717010cce2528b9e84f709ec56142d98c6a0b0e2ce824c84f72ddc90982ef23a22d7213cc7c90f9a29041ab8a52828b16740e2410584ce3b2a07dc2611cad03be13182651c9901de4aa89bb09622cfa011c0f701de09e403b802308aa114c07c827b09b203ec11e8e65248618c43178333069e0d6c5b240fb862617942ba40ef81ee113411c8077004617ec1bd845508a609ec13c80f901de03ec26c859d049a093c19b833b0fbe006c0c483cf028a0b0c08287d305aa1872161c1f507c61eec1a28616828b0c4c2f28144804703dc01140df969a01961d28bf6804701dc22a8453089a037c011806504f203e413d823d03e20b0c2c28323029a0b641d88ea524e6086410b86af0a86006c19a841309021e121d8cac3156a2b2c24885dd159d0b6630b85f704323a945618ab5159615fc24884db215e2b3a161c1b705272a4c55a82e7154908f60f883eb041b383c7b5407d8c2e19c403e4065804601dc22a8453089a037c07c827904f603ec0328239020a0834191814d0526408c161877706f2164c3e387b31d4e271c6428c011d422f8411e42c38472041430b85f704321f4a082ca93156a2b2c5628a8706b641c2032c02301f203ec13d80ef04f201dc229844d05b20de41618323020a019216cc7c70f660f8a082c7770b3a093c126801302fa062439d86c307c615ac1d84065804603e413d844d08a601dc13c80fb05860c8c077861724b219c42fb83cd04320f8c0fa8159020a01140c48065014e00b2161c61d0c3e17dc2fc83cd09060f8a0dbc233045a3dac70f825f1d6d008e01180f904f206dc03b845508a6130418f85e50c2e49642fb81bf04323a92149c59d0fa6093c00d8216804709ec07c8279089a06dc03b845508a6130418f80230ce20de40e1859324161f1c3e2924f242a06fa011c45308aa01dc0db827901f203ec13d85e509820c7c172861724b219a42fb8219004646bc3e982c28047092c0118568837f2b2c4cf84a5158d06de03b8453089a06dc07c81f109820f8418f86950bca473c03e41b780ee114c226827901f213040db85e50c2e19a43d99053057614ec53941b787c61f1c1bc82c100fb185c92c851480ef03e407b80df089a114c22a827901de09ec07d807d05260b643ed8667062205340f881bf24e60b5c34a875f07c244fc0db81f9024201dc23f86930d064154219843080ef176c03b8d0c837f3a940df913e80ef0f9c0198695009601da3edcf9f1e9a49cc75242d98fb60b6228ac6690a290cd668685db03e21a541f1921885b3350c502429386f60cd417282d90fbe0a4c33380a7067605d412781c50a2a14ec16b87d30586414c1f1429385b20cb414987dc8fbf0dec0a4860503120cec0e247dd940a3e7c9398d5085b30dec12685690b3a0b6219ac3350fb7421433347d99332267417f89aa866b0dec3ec8a0502920cd481c47d98f8e3e7a03ec27b00fa1f64195812506491abe10c91cb042d01de35780768fb303dc2c2900d0fb2171e2e38955061239ca3ecc585024a1dd22c2cf570b0a097c75645859c22096471b407d81f609ec07c827908aa114c03e8325041a3d342c2913e80fb09ec03e812506551f4e90a8ea70fa3098c13392251b1d0b0e55a8ac31596286c275857e80fb1134229845501ee09e407c80ef04f603ec0fa820d00fa1f643dd87b306f23d342c286070c6a07142b583370585161607d80f90c5501f610690230fa61f1c1bc858500fa150c2d9824f0676006c39d83ce80fb01f41e845858eea336c93d420d9b9608343e8858506761e823d9c24d049614ec3d947bb8a72150c3dd47d98a9214f43dd47d797462e9c52a84ed0fab) (q (ReplayFast.packedGroup 6 0x1a84376872b0e0a0dcc1eb83b307ea1d7c1d683af15560cbc8c18aeb11b233121b9c0231292031c88a843b1512197c13b83891579041604b895506e607e40118097004e0c141138dcb1b5e053c037847907ea0f0c249810508ca160c5fd897486e7025c011894b15e234e43a88027088e49ec57080b3018e039c34d86a10e561c1482e8abf04ee2a2c86888d9227a08ec57683f7156611946b0402b88d200ac3a881f1057a09dc6a143058ea21a3c14290d685fb452c3d242ed8a16262215ec2bd13560bb44cd42bd860a204a0f8c955153a12c44cc409783e2025c54e8999094a082454c409783e2187c2ee85c3041218743e685fb05fa0bac15e89a9134a26842d1809685fb07c430f85dd04121f341b481f10c3e177410487cd107e168c7cd42eb908e212a15ec2eb1556129455440978a16025a14dc7d9053626dc17789b485370c1c17a8b0c83e30af414d41b7836e07c214dc0270046187433486711b960784138879b0036433c37a825a852f02f46cb4281a02232d4927427d8d0a412474d41059b9611d40a74027820a009c5028f4d1b9611ec0a7d0312022125c24c85791969009e013829b020a18742fc85ef2112136401181bf052e372c15e81f9040a1a946d7827d02da0d6c1c0806f029e1c0c674895684fb26e442890890c3a145c26c879b052217e44e58219202200744f382711d9e466c2448ebb1da60a0423787ad13a9009e14d81052112008c30e84d90bf216ec13e81f9004e49c48088de307be378213ec6bb0bc209f4038837c84fb378c1f28ddf205e09f2105c37704150af66e59089255609dc303429b85fa0a6c33592ab06e60af214dc2fd2112177c216829b0c3910b6955861d0bf210b22efc2e906020bec1b992a913910dce955861d0bf20dca17ec2fd041206fa17ed2bb05fa26a4250820913490bf625782eb05fa4aac55542fd85fa12bc55e45bb9b5e0fac76b442d885a47bc4df442d89520bd4589437da2fe26a21b9c30105d2272c4e784a113a10af658789b905ea2a4a14dc4d90bf20df2082c1050c3e0a6c1b980bd0a161b647a682bd03f20d6c765429b8c3e0414234837308590436086829a885b142c05e437d8d9a12a4372437381ee04121b5ce4d1d9609947cd42bd8f7e1f02082c61f020905060a08840854300ac1818820820b04141b58377140a1b646a182bd05410dae13b810583c2187c2348104857b042435c427d9b5e37741308d96820b096c7a686d904e248bc0fc810506e5090642f8b8306d62922002c00504170df40f0c02304f905061eb8800800b03e4416808f07ae0fcc1f88447089e40ec002814103c2408c12d41e1865a0af414f832b0ebe0b1413e825b0d1e1d4467f827101662f843c28f43234e11cc38686df03c2089442d8e62828303e404783f30ada0014196829f07e20cac3af82c50bb620b481d844f088e09f41eb8017041616ec138868f0ea233fc0598be10f0a3d0c01c83a90e1a1b7c0a082bb025211d4334877d0ee6078432a82790481082e81185ba800b03e404783f104fa20b481d80050bca0c8c20280171092096a002c0f9011e122c26c820b07e6005c24f85e3053e18242ed882d207609f4135844f07ae177c15d8773025221948488239000a10b43c280ff17c211d48d382790e261d8c355442d8bb61e741d187cb0e1e48ec21690030d0e47ec94685ce800b176c4338be104f23d3c79a8fb7000a476a433c79d0f963d3a432c0f90b75218e8fd8fd690c32e9c5bb836514a9217e1af835d14c1216e1318e9290b300ec677861a869b2e2c5b8834d17b516ee854803d2172186a0cec03d033a06642dd4857940243744d9425b9c1e096a42ac2251fa5214e4298b2114620d945a1477f924e25cc252896e8e2b3be41548ebe8d57173c8d086aa885b1dfc3bd87150d0e0e8c76e8fb7085a3cd2429c39d171e0dac525439d86ba0e72406c9550f5e255454682f913310436086880c82e307cc16a817090a319c430e484f8bf6185a426d2a71341212e4cd82e71339212641e83448f5f0c343d7484786022a8a04bc4a5012e2622202c2150809160e2cd840e852f2cdc4dc84a51665043e087810d0b060a5a422c59b0829208617489d2902700ac1758aac8fb30c0417d82e9139119ae409866b10422c7a234c4690fb2211418590d2908b410455f479b89b21e6a421c36d06c22cb2420c3331745042e085812c907f488c56b483d8b3a1dda41dc4d906451ebe17b89b484873d1c1218e2c8bc7178c3d7483989d62982400c333100227da404c80924651bee5128af115ea1bec5594335866a48222cbc67b0b290506416803d010e05049528c3287d30fa42cb466f87ca19ba03fc01b00fd151e1b085468b6f113c90e446187be11821fdc4eb07f5123e2db848e881b0fbc206413b80c204ea41bc01705110a46102829088c31564230483586c22332419cef70ebd20c60ec8f82905f181464e482d802640f2415c0dd0311168600b85a0905348fc5c64535802614d23cec79d15ad20268268808904f0bac553482583921ada411c16922c1208618389b890332e3c2768a4a902f205c40c82ff0fd22b6240ccab706062e3240bca950fd22c82407c80f16ed20562a1801b0435204e3358a9290232fd45f28b0b1e162dd20a0d07702811b8e37189f8901f12b45c6480d821e0622405cb8d0b92) (ReplayFast.packedGroup 6 0x2f642538bcc8183030432a408580ba062404280d50059028e05185ac8d7b146c88645218212148235dc7ad01563582355c72f2015092656c824913411a963528da307ca366a352c3e707d639c2176c5f705d910fe21f81888c232af41af8af28c1f1cb44ad46038cf64a5a2d0c5f70b410be617c8a1d015e250a1d2c4530749147e04d87b4848309043fd4145a366051428f45e38bc62a8215ec2bd15820d6c550445788ae180c21384291f51180e72b84251ca50c0e953884d13760c0c4fc45ff9d9239647dc842b1f6917f6334857c8bcf04640cb805d005911b623686c8857b0da41b18a9085430af4150880c8bc70db450b427d8e1a09f476745df89622eea2ecc6a5100612bc25089dc8ba7282450984a31429173684e85868b5f309c83c42898bb2179c1444579927e33ec4a445178a0248c228acad7156e287456a84e10afd116e28d80b888af3e947d0842b1c9d0dc605280dc85ff2b344cf84ab158d0bae54a8aaf143a2b6c1b88ad6857b0af440642a58b5e2ad454982ff15990a6e14d82eb05490f8e5788abd05fe2a72170c1e508fe149a0a8c4650926160a09cc60f08b5009e0a880270c3e0f8c09c847d216104e601382e102a2187c1f1842d232a4aa40f0813901de0bac2f282a4885b11f42a243e387c6009c0a8813321610f8e2168151004e18742fc85f725520b8422583cd07c6115c0f090a10272161466e8ac288af187c2408544885b009c1a0c023017a067c0ef432f9bd21d1c131879485fb09846d242e1889e009a0dac2f7139906ce8fe8e5482a3009c0a881e50a4e11fc0138151210a06d40f281b30312420c170844f0f02112c361866701de0f8c5ab42e1804e054407b81e523be149a0a8c02302a1087693982e082a3009c82b802702a202f410e85010cb50876013908301de17a42344151804e420c225821d02a21c243948abf12962b6457a835915c108760139083017a113c0a8848301de1c246f4833482a3009c841842c8273372c1388150804f009c09085d3043a009c28b908521320784138813923a2187c804861f211208e41a09091090608cc24085cc8273009c09c909903c209c428b82fd199a44fa17ec21d0a2904e62238023065e177c22b861d0bf217dc30f8017004e06cc2bc82fd04ea004400d81e103c604e22efc02702420cbc01184570472009c30f861d0bf217dc10e8517210a0bf400d861f08f6422426c90090682120c119848109aa1e7217ec48305f90cbe19785d3843a096a197c023065e115a2e6c7850f390cbe19781e104e2408c10e8017004e06d428a9107217a180c2ff810901de04942908817048a0a241d68785090215b228ac515004d16ee0118456843b009c0908c8a838704fc3af926f043906d60da81c302c9168633485f50b411456092851501dd06ce0d990aa8b5f1fa45c08303163d15e630f82090906053a28bc023004e0484197842d9b96078413880bd02a10cbe84c8026860b0fb43af42e1999a0f34361857705c10be605a80b3126101e610880790d9e02cc3b442ed8bf20f4a124c2f9154d036e06d8274848f25a40578a5c812f0bd45b0402785da009c04b87511b9610b40a881b784e207c40f082df049a2054125414f8f160fd204bc097029e0bb46e580270252025c241847f08f210b412d8f4d088e49ec1d783ad0046005c11c83ed0bfa0cbc0a38497048e092485783050df6201c2588e910b46204204bc02705da10b404b81b71a86080e138825a836f10b401382ed012e07c480883f51e9a05460db8584812f0a7c6e58ccd1e9a0fd41e185db0252096c93d80230472408c5f08cdb0f0a1e34101877509021b1c13b80ff0ec60c14307809702a22bc44a58a25161215820a7c479029d122613a81e0885b008c013812901790df68ec8ba286e70b7c125436b80de25ca182c91f132e26a44d180b321a10bf61fa844707a90bb62608026837f06fc35e84af09522b9215ac38d035e42520f8c27114e903ee7278f9104ce3e92077c0ef06d603ec76c41058e26182c36040ef86d603bc94f40bb97f212ac5f740978ba614b42e6402b82561ec2013c097017611a4013827700560c0c3d78d43050500ae3a881f11a860af2013c097017611a40158023004e26ac508892f088e27e450080b3230e1a6c36b8104844f09dc4d840bb812e00ac0138447056a0c1433e802305da372c1b981d9017607e414289bb137a053c059918708ca1a844e0875b09ba148a05dc097004600ac0138447056a0bb41828dcb06e6089c76d8ed905fa02cc708837d008611f405d8ed50142107c768437d87ea3b3467c901101ae124c20d87a520aa160c76842fd9db616bc0a7846508ee11cc4fa83f51daa1384808928f011a0bf44c743738d1e2484493814f03f2119476d892b08e6137476a4305812e008c0158027088e0ad417689c3125a27fc0638023125a27dc05981f91dae384430880bd0a16277c1ad910a85db247c4d4927b1346076433e80b3230e1a843ad87050a46417427582ed13390ad601189ab142224bc4fc8a010166461c34d86a10dae1c1482e89e1020b372c13b820510ad00ae04b802b06e604140118097004e0c146e5814f06fa01bc6f182b50c164a3c8458de686fb12c44a981f908f63b6a1b9c105095612c40118017012e009c3a88d391292111c93d8adf0166031c073869f0d36))) (q (q (ReplayFast.packedGroup 6 0x424090815902be048c08b80bf01a6116c06f80d30a420a5409582d30a1201ec2c181c50f0a0cdc429825681bf0c5414a40bf817e037c242810902c2048c0af81590242111c227802b05ca1e2c1fa845b022211940a8807b0f0a48ac42987e2822304240ac815f0242048c01580bf0f16116c06f84850a3205841fa8117088e113c237814f22221f3c093820f0222044a093c785242a0baa05fc0df090a04240b081170246057c0ac81210056005c18a80bf04ee16341fa8007030615b42378467092607b206fc10902460484015847501bd044e0e3805d06e1037e2278509222205640af8161017e1f3c26d844705ca1df43c583f5029e116c089861724b60174266812701be10042bc813b0d8602c488e8a22827739646cc866f1cc5044e3c584db05ca0c948c583d500ba13340898127a42a48aa089c0df0f6a1c5c57840bf86ee02fc085c2770ad2096a084c02b04f204248e384850056042c09d832905a63fb40f6811305b215b4419410ba38e121422392590c2e122c2fa846f0216049c08f928321f9042e085868b0f4d04ee1bb844f06520e2c13b80070b4a11bc09d86c707360b541ca828305521d4209dd111023e1fec0534109805604ec084827903320c5c14a41998332034c19482d30a42071419b825a827700ac13c802b027606660cf85ae827700ac1bb8411088e113c1c5827707ea04ec1df8616827711d467c8411065240c409d819909fa01741ea8543081e088c141413b8a121fec09d4411833a43621dfd25b0d16066402e437984ba171a16cd1a302563fb215dc02b04f3127c196412ba0aa0b4c888411b8fb22552066c61b03c101e612c8f5880570494094844f002e02f403c802b06261b3c1fa856d24621954060869708ea0f1438a402b80f200ac119832a80f302f40158447089e0f5c066837b06261b3c1fa82bb023604ac0f080791006083c3c2927b0fc233fc840807a841f0fd4223902302a2053c30d407984d602f414f85090a6e444403c40cd817a00ac14f83d7002e0aec2b6832b0c2e1d2c36f82dd03c219cc3b9826b00f309e490a82f900f100ae015923119aa195428380bd04ee011e161825a805704a4015882d20760fc4187827703060e2c18e8377088e113c14f83d706f20aec0668395008e0154107880305b21e1467f927b090e154403d8f131de61efc1d1870d0e261a143b183bf0c1640041338e8e85b3133c208420f88ea083c09dc6bb014f092c12d402b82520fd4187827703060e2c18e8377088e113c00b80bd0ada096c38a8791078e00ac3a680a7031204ec16c81c484bb3a9c109825d242917f632a85fd018120366fb8df50846366a403c55b07451f7e08482948dcb1b9471146b98f861f7a14ac2950d71200e16084848d8f02f402086c681bb026c06e480186ce0da4513460d8c1a262a3aac4ed15b5038e0e880e28c23184454e43fb8eaa200c513407b87f601ec5348a8109c629e238bccfb0e2d17c62f88981100e25ca2f8c8010be1201e2718986900713ac579480189d213744c147bf9e6e2154772460185ba18720deca4f09ba2932048c1bd01210a6614c8ffe87f70fec3df43c58c020f12236c4fd08d91ece33d926483ef136c3c240f583ee03d22e7c1cb221102460d78090877f173c8d08531077e3dfa233c4670f6501e603c8e588fc31a4c0db8db88d271f8434947df90861f7a3fdc01319b10d6e1ad834f06d22da23fcc127023200b238ac7510d1e33fc05984c287d302d4059893a80f330dc7098db11d3a01e477342a7817a0aa41538a1d05f20d9c723422384461d42153c715054e0fa23f4c0b312651f863f082568fb7137450747bfa11e1efa154c2a924290f161e284968faf43fc52547cb8fae1f2c52947d9967e128c59e405ba02240b402d47d789ca13bc5ca47cb89c629323c5c37b23390de63c5929d20f50a561bc82948567281c25684af13f10a9e15982a71b09159e196856706491f0652484e516f9179e0cd85e68f7f2f6c2728bf48f772bd457884ed14491ed6200860b1cc64ae47db440188023eea3d8cb19163e0d2c51747818ff22062396c4dd09d6296a02fc05f05aa20aa19cc4a9179d07f616882d3067207f40c4453788ea33e2154c5370f020aa43968e9904563b1a3d7cee70c163baa02dcc45042e016c22147978afe2a4206bd0111fea035a38ad20d1c8e1e5c20e840105563dca338c3c90ebd14ae06a852a8447088c67f4347868e290a1f4c7150ce20aa476383e91b591eb62518ad28f4b1f743dd474796ee0d7452a45538aa60c9229bd2150f021d1a21fc537087d088e90a84c30f02088c20e844c84471e5c11182a90f4910062008e668f4b375c6548f208ce319c471147979dba3dc41558fba8b7f456480785bf22850ce60c4833902191e2e94e907c8f030a9c1598ddb04623e3a364d0330d911df67c6903106491dd60bb84d284473be46fc82231e911da633487968307433c10b41118222060a3a3cdbf1e2e08ac755472d9b7e0aa46d646fb86ea4a6a375c0b101c91b963058e1e8dbf0c7418f80048ce3107478642998cd219c43cb410f821e0a62367c311061e0012366c8610fad1b1e0cd86ea8b9b1f6c8fc8a4a809301242b985cc8d872864058893e8d8325cc0578a688c1f183c5cc836d149d183e1b18361150115860ec8560848f183c88e82468b5b) (ReplayFast.packedGroup 6 0x95464341058a22143408242619a1e0984643410587ca04141c7425599a6095468743db87b646ea356cd8b0d5a32c21eec5130a22012c1ee83ba87ff106c1ff46ad84c634a2262c72b0e8a10ec33084c4861b0b9475881b5a552202204bc097061a06d204bc09713f1163e4f78307170515e60eb9244879f01741e742018402094a1a8c3511045133e2678e0c87fb05a419842538d5e0ff41294201840215e42c784291e2a08a4754458f9c3e08a470642018b1e10a41004579844208bc71984291ea1082e10585788d2f082c37742d184160b42051c20b0145124e1058492821b082c08644978416125a266c20b09990dc6105837085a7082c169410f8416043a345c20b1091104610584108a6f082c29b443f841610fa290c20b0a4102161058084833b082c0ce468384162112339c20b1079166e105859a8c97082c3c3464384161dda076c20b01d90176105805c8b73082c2dc4569841615a228dc20b0a3518fe105873a8977082c25d42c984160b22156c20b0559071e10581c6838b082c0e2463384ee3112316c3f3004d183691a8acf158613a4565438593b601bc55b430b86160e122f3c1cb039a178e011895c8bab0a2432d45cb8dc626ea2e3c78117150df62fc916485670acc1be43ef807e0fba1b5c36b15ad0516219814482b7082c0ad45bf80461aaa2dec5bd0b7e3bac1328fda8b7f09841338f188b7b388c74a82631ccd1456105851487370e6c4c98a7f1321135626a8ff90c190a46328829080f301e490245b39c0e0fac8004075a4d201cc03a8926855f08ac15745a9887a41a22d2c02b0b7516760e68c728b0716f449b43ef80b20fbc81b415b81e2056a03cd02504c601e22b7c7d124290bf6153856f05fa2d322b7c26304ca3662153cd8f054e36f215cce9304c23c5215bc2b9056e0b94878437b86f6181415645638ae20f7c2c4452b8ade387a064c56301910296052852b082515be1318e628a8315bc20d84230a82160c23f8e708b0715bc20d859d0b06098c7db459d8b06096413180f70dee3d72064c7350b4603222bac0f30aa615d22a0c56f083e108c74780f708363fac0218bb51ed215022c1c56f083e3c3c2b7841b08fe3bd22bcc13f0a36149a2b7c56f1e1115d61f9915d185a04a4008456f84c63f2a008c20b0021155e10586c68aa7082c325407f841601fa048c1bb0121102e0119250876f03e41db40d581aa102a05bc041016e066c10585d482e30dec0b8405f86f6017a29bc0410bcd149e011910c8a33082c35e40c1802e0302007c00f0ca510e60f28642831b031c0b583f9031a1ab43958745087219843b345158146093a26ac1c90396073449143d1893612642bb83d086b7178430f435786ae19f433f8b7e86af2efc3408b8084a7094c77a42db8a0a02f201dc03b250505d60ba84ef09d229720bac839178104be1e49298811b023427487da810f00f407c808f010e082c03f80f9105a42e40478481200e3dbc24185150a160784097824509e60b6c1ad412f9ede14542858447200e09440ba812f05b611ec26a8356825f142c80382bf201204bc23480ee8a2b142c244435ba1221e142858357901203ba1a4c35b06ae2cb41a48b1c86af0d5c1b18b16876f0fcc1db44f989f22bcc2718ad689f313742d443fd8d061aba087c3fd021d133e267826504c638aa267cf3b04c238d210cc66905220862168c51b013e0b442df44cda1121e6a24bc769092d127e172802682b7056c81d42cd80ae15ba14ec6c521360a720adc15b105900463458053002202440cd82cc8927017c3d0428385060342237c07112850a0e5fd82831ed2095413184191ecd119e388903e88c715d4329445b839602bc86241fd81f2009a087c1fd021d0e9e59b8b3b165e26e44a78a930cf213a480d402b804600aa086c3a70219103e82b85ba843b08743af440187661d7a1eac067004d0f4e2f481a4877f023c01341b189f2077a045c4f508ca06c429386691a11005600a801d01150cde3e587d684330b5c10c418d839602c40c6410982120cdc6dd439ba3ae297a1cac1f304622f821bcc0170ff10dde2ce824e86e3401c8498568868f118c0ba91aa825704ac5cd836d14a10cde1f08efe821b043417142d983c20c5410c427984f22a4a169c5b307a50aee1f383e51b750aa63d88295852a0d741a341f38ffa2032031c747165d00b60f9806300590a9e1338db0852b46c4524428384aa098c7b1427986ce286a12bc69507b2343209cccdb01fe04e45f0425384423d12111c4cd0fe5083e7e98ded04563cda0f7c7d514aa1f145d041bd9b660fac77a419995b21eb456b41898cd247d48a341839b7214520a8c0b5143101960328bca827720042f1412b86c60d8454141278416062206fc55901bd044e2ae85590aae3c62088c2671c3d042e12d81f10fa504261f583df1b69037e30585ca81af094c1f583e11f81034e06b84ad0946034a06bc0d703de138453b40d7977612845f440d394b213845d840bf8a3a18cc27581bc805700ac05f80d301be058406b80bf0056111c1fa86550cb608cc334847519f2154a06fc0d70575034e06985210fbe0b4c21940d7817e0ddc66a80d7024205640af86bd0215035e05f90f519aa0ddc0d2863f0056005c13b86550cb6104431682c30a0e15b4290844707ea035c20782a706f102fe015844f088e)) (q (ReplayFast.packedGroup 6 0x21a030c0111869013e008804f07ae0f9c0258c3501e6021a00ec061003a01040cb819b0109021e2eb804a809f0134288850d23c6469a026cca5002301340258001009e004416080f1010e412a027c04d012a012a008c04d009601040089201009501361f28001009e30a460191a70e1a1cd4005804d1819013e1f2855b0a22143401983a90e1a1c4c39a8743096e054c02780010a1e144464c8c7f08be002c07e8c7909e60f74247404f8ab600cc1d4870f0d0e1c3439a850f0a2208c4027845d0a62161a027cd1b04c635d2001c0030002013c23d8d72809f03241ed86850e1a0f64001804f234e3262064c3ab0002000c23d8d36801303dc02540038006002439b871b07de03d400487370e36012c000856b205e46d41eb80c881eb32fc07a91bb1a8103d602583d707c20b3460c40098006144c28785110016117c22e80090a620f0438e87250232012c02083e10002120c1c78ce1013203d460c41198002120c670804da0120f7427940038a26143c28883d9009a117c22e80030231013628985110e6e1a3438d871307720eec294804c81eb0afc2a9801101e90466004852d0cda0eea06ac0230d81012e130811900960004288850d090211ec06a84d109a619a40dc91651799098608c804b0002143c286848101aa2f4a096c73900150466225804b0002120406a85130a2204640458bc48233012c000848101aa144c2878bc681ab098408c841d084e3592025c04b07fe144428680d505922f3206ac04b07fe144c28780d50896022c5e340d5802e000423d804b07fe09841d085130a1e14345e48bd3087a035422384092592154424b81430ba22e8c2f5812d065d0b2601181190a26144422581df05910ffe13081190852109c6bf43dd8002144c28785110a1a120423d919120622f9c5ee844517610eae2418000871f0f8407c8c18859329bc5e280b112f1098600081190906098212fc4831a5d03268dd80c91869046600081190906314a08cc25f18ae012c08c804f18be0004289850f0a2230fc8d3870d0e321cd463b845d08be3124299800d09e6402420391912062316c21e8bdc84bf097c342870d0e3e1a341ec80010a1e144423d8c5f08ba117c29680030751097e12f83ef07ba310c8cf8bfe84bf0534288850d023212dc3a18713234e30fa08cc3e518cd013e23d800080971204000400b8b62040460b40018096013c63480010d5a002c62f85ab08fe49fc63187350c821de406f8c66809f013c6c38ca504c6348a082c0b902b2057c28d404f800215d402781050d5a49fc39b87410a22143420141058d5a16ac0008c351872182c93f87350ef211fc5068c2e8193144c2889278809f002c6ba8c9904c6346a005c479000304141d580010d5a013c019825f001603249438d6b08320462005c001009e0414019825f075601046bf800b2506359208cc6ad0aca40fc38987530a1e143406484f10c8a349a082c3ab0002012c356810518a6351469d8c19023200ec6994119883e1d3a082c3ff0756005c00081051afe30bc64f8039001635940508435032e066c08c82c8820b1ab41c78cab007204121c7c6ad084a03241c7803919490ffe000804b04be00e461f43ab875603dc02586ae8757000402583ab07fd03262b280c8875700cc1d543ff81ee314a1d5c0f704bf1ab42b2804b18d2318c064c42508ce49f204cc0a1013e0262000c001009f1b1c6a240018046013c00080c904be1124611425f8d5a00cc1f390bf089218da064c6ad019200cc1f3800b217e4a2a064cc39001600e4601409581e6154a027c04f0003012c0008c5280170ffc3918cce8003012c61f804b250200e40258c690d5a11641d5800124fe032434682b10e2631343b8800b17fd012e356804b012a00dc21483ab04be0e3c6b9425f8d5a012c04a80370abe10a481f87130ea6097c1328c9f009602542148599096a13d42aa44b58a1e14342258bd28807182c1f584b4812b100c025809504ca324a04ac26100960254356452f97ce112c5ee409581c2099464680951949100e356804b0846144c20187270a5e1a3493f8d370b32108c22585558a1e14442869291179914be28984030e4e1a3493f852f04ca1b12297c4230a26100c393875324fa099c68f43ef8a261444668404b8d5a012c6ad8d87012b144428683df0d75012e2ac8d4501c235ac02583ef1871012e2ac8d45009602541f58d86812b025435685130a1e144428690530aaa361c655860b046212d439f87430e321dbc203852f0b1115663568037020b04146c3425f885649f2025c6bd07ae1ab40258d4507da0fcc6ad8d87187246ec2ac860b0d0a1dac2b182311955012e35e83d70d5a144c288825f0b221b1c1f98d57186a012c1dd871f0d1a49fc6b984710d8610ac6be46c7a512321a2c8c3ed1a81097e2c883ed0d5a1af430583d70a26144428684b50e7e1c642018d33237a097c66945918d5a1af430583d70a2214342c88d2f096a1cfc39a927f1a9e11c4361842b1aa5164630583d70a2214342c846c588e2326235ec6ad006e041435e86c30852361a361c4470b33144c28785110b322f1235ec3d70d5a00dc85f81051ae500061eb85130a22317c85f927f000200cc39b8bff0e360fc41dd8c568d77182c2c8c5912375026666980991a651abe07c8bfe871f1444286860b07ca12d48f0880684ab) (ReplayFast.packedGroup 6 0x1a652a84b3003d013e00f844f14d2013c0618068809f113c534801f009e01a6258898e809f287485b810703c6082c13b905b0c5628a416c80da803f29ac027801f0f26263a00fc01f14c6111c0a6806b01e5007e03583d5004624e400f804f03b229ac3b0869b0dae28740348a3f0126087c4c74093809e01ac0118939003e07643b0869b0dae28740348a3f018e09dc51485a704de081466684a514c901a60118069127101ae0118939009e29ac50e8321131e01bc18b8a3f003e07642578a55088e298c3b0802312721a6c36b8069a4c209dc514404f809e298c0358069003e29ac250820914c901ae0278a631496007c53582e5088e295425784a1131e04645324069888e2952027c0231272031c00f842f14961a041b781d914d6206c40f8a1d050e263c0658a5501862994091806700d201ac082905d0afe15e438187070dda049451880a1045a0c6451f81370be64614877914d026a013c115827f148a059c049868902de0cf425f90231f95048e53580c7003e0e7c082c2e505f6130451840cb818e1a04143898f00e60e7c250812314c9007e5358a69004624e42278a550896298c00f898f00e207443b0869b0dae031c0828a6d0196292c13b92ab145228fc9308a1c8197007c4c7867b21e60b940654105803e113c52a898f095201b453240cb85e24aa451f401f943a008c49c844f089629545318073003e28a413b8a4b030e1a6c350872b0e0a032c17782fb147e464c51840cb804624e40eb80c70712041432f90e514c9007e2258a63089e295450e80231272007c525840b14ca087c0658a3f0e661b74930401f8b4e008c49c8073003e07541c88a3e82470b941bf80c314aa08245358115825a033e2568a688187292c06180cf14d63e3423d9258819f292c1c98609019e4b2423c83f4820f287404090b703c6082c08a8a6b04ee28a410d8107231e28fc17b82071d3607e4093411586420822083c2771452287418a80db863628fc518820703f2383474e82671d51030e50e80c305ca0c241048a6a8187008c49c808100ce041453183c30386008c49c81d7020a298c08383890e0e1a8c09f81150e16030c514844301b6154468a40cf94d619fc011893903ae0e2438387310eba04b4534837f07660f1c1e18a63020a44544188067145220740918117024a033c0a5815f004d052e26d813f02ca18fc0bd877d00f611ec32d412d804624e4225844f14c62954096810500e62872096c2e505e6087451f4127824a28c208cc5f9089629a40e2857f1f62494c03d4115820a298c87981078d02112c534410583ae031c2ca8761097a197c34d8a6b0e56452431240b994d2113c52a40a184660e7204ec023002e18ac84380590a6a03aa01dcea704b2084a004c4e915d5000e1a08009000600ec2dd40438b463a9a01dc0230a3e4a12001c3410012005c021803b013e000c81d802680771784011809d0c2a168401d8026813b18740ad848307e9010e22380230c3e185c2d280430dee0eb494185a0812b16ec29a905722cd01e62f485a4803b0fc4013844f07da002400e819f0336065c02e802b05820de404f80a10a360b4445e815908f6025413b8329105e01e204ac327206201e61418cfe803b008c04a800b858200aa004c02300820024223800b1842309c05c925b0136027430b861d0582071a005c009089e111c1f88023020e066c0cb8079020a185c30e819f00820b040cd8197001611ec3ba81c10bba01e401181c5176a043c45e863d003a3114814825d05061eda00ec1c1183e09d2005c0230aad0026011801d020a175c08380410c2e18742ee82c1090202540cd819703be07142dd8441176a043c09388bd02b2002c23d87750011007600b85f70039041e00b83ed205e120c29c8617003b0bb400e8c20820b166c2d44101820204141318de8820b04141f383e51c1104167f783eb1bed040615d81bc81fb052c73e83e11b4503d66d28d8f04c63662079c023077d03460298442819303242598338819327e425389f28133164c2d684a1095a2f3a04ac041020a16ba048c25705490226210842b1c01021e28392af09e502160908a0480f3017492d406182b2055c013400180021bea027c0010359013600086908097000435f402d8732091c5958b8312b6457c2b0875903522d1a008c175174605d400884ed174d00460ba8a54801b2f044b48a5d16fe19ec2a381a91069002e011800d0bba09dc319845100220e9c005828306d22e9a008c07907ce0e92005c0d1242a2b0a004c34901a237a45d38ba11746137c3ea40038c2a19cc34581070af9000600480010022012c0cd852680030024001804b0016005c000802d032e017408a402d8012002c011804b221a000602580010136028404e86670c7e402423d802d08fa026469b812d19c100b6289850f0a221434269852e8017002c008c04b013e00042418254801700040088483000211ec0268d37053e0afc1608ce119ea000c0258041020216c4005873d0dc20a3c1638c0b005a32fa026c79f00950046001804b002e14da001c00304be0002004c00108f60022006c3f100b20222004c04f0012054c1f3814d009a004402580410002144c28785111ae6341c1608481234e024438687190e6a117c22e800b001a03f42998ceb20f2101c27986c9068635a2004c011000600240308d5707e2)))) (q (q (ReplayFast.packedGroup 6 0x3694570841f21d90156011894b15b2075c3d98707015e0d8427790628003015428e80010f762bd45128023129600e62b0915f0352153c3ac400180aa28940008aed00720d9c1e9895480730004576802312962b6402a8a2509d62cac55f854b0db61be401c90db04ee2a2c062806915664b7c2c640398046252c56c8055144a13ac05781cf024e008c4a5851d018e2b842238f4c8003008c4a58ad900aa28942758b2b157e02bc0b580010b9e031401c400180aa28940b5802312962b642758b2b157e02bc0e7836706aa255455990db05be26ac5568131000200e202ac05f00aa2afc0438af506c644742748ad8810f142c0fe894b20ca2bb455f8681004e019c043901915b1021e26e8ad880bf14741728ad900aa2afc248857f15ea137457686d502421d4202ac02312962b640ec81dd04ee2a2c05980c5225e1a6c35086d70eb6015457a84ff15da1374291865f04da08e411d914b1565015633c90ea807309dc5454021810e00e44dd8021134207e413b89b100aa008c493808d00be275c11d8eaf049a0624156408d8182007a043c055007226ec1a7836713ae007c02fd171010e335202ac03913760084011892713f6023402a89a106d207e4064801f03ba142c13b80670046485402f86270142085a02fc067242a08640118447038a042c12d82c30676017c16a80a281930614060c0af017a384a02ac9fb007226ec0108023124e268402a882d04ee40ec1b481f91c2602bc00f81dd1cca06741b8408d804601d4047805480f318ec26c4055934227ec01c92db137500e60108023124e01544f1807500f227dc13b8545007226c422584db0a06140427a89f901920dd406289f1003e27ec4fa85a724d619dc311816b01d21a6c3a2804b009a449c85d40798a3a0ccc159831d047d015622789f71342008401189270a3a076422389f100aa0c7418789f919fe273433e8079011a148c3ab86d724c2089a03cc5e900560eb49188471078a030202ac023124e031c010850b003e09dc0578561136243444fd823904760ad44eb4021861a00844fb89db20ba1c1c3ae80550d02008c49381d7025633fc03c8523011b1fb426d808d210211941e2919101da172c1d685eb090901e601089f700aa04ac67f89db0d02008c493844713e216540338447004e0cb4195830500f104ae1198055004227dc4ed905d0e0e1d7409589f30e621c0c376812d09b62654046846b025e187c245884f0e9600ac23690fd139a0ebc1d683f721664614223820513e2186c89e89b0825f015401089f713b6417438087650e0e1a8c38186ed0dce1a0401189270bc2179422389f10006461c2e187ed025e19a430a82dd21fa167c2c2412f93f6276c4dd835f038a415431089d70c9245348038265056e2732096c7070eba276c01089f70d02008c49381d70a4504ae02a89db004227dc3408023124e075c92c806d0a461fb404685e108ca0f140764055804227dc4f18055095a27e202ac023004201d402a85bb011e276c0a389f713c61fb42bf8333065e49642fc85e1072e0f2407640558046249c01089f713c6276c34087ed00aa0b94256857f0b2a27e419989f124b217e42f08477072e04bc07640218046249c4ed81d7004227e44d08eb118e61c1c351812c8043008c49389db089e278c22589f1004217e42fd89f3139a0ed409589a08043008c22589f1089e051c4ed8927018e01d4010814b13f6482c4dd414b818e075c3b080210d4227ec382850507020d7400f414785ca06d2076c08d01da2652096c44f13c6061c22589f081b7008c06d405580aa008c01380db889e0b840474055804e04b401180db07e646d41db85bb0a6a14ec02a80d10132154420a413787e646d41db85bb0a6a14ec2b587a901a104b6011812c81b718b406d4135904e2a5206dc61f0ad6036a096c40d004d03d607a82a704ca3562095c0c700e60bbc0c390f30d36197c864405d887a16ec11184cb0a4a017432541278d66064a019ca95156e0b9c553402f80661e346d9802f1c2903b619f86ca816f19ec1c38e6a814302840dd838b05aa146c01180b6814331141c582d50a360c5418b80ed0926111c2258f9e807f408c2cf843e806f00fc0b08036807f00fc8db861e807f0fcc23f84830cb602843948479007e005c34c801b00b2015c0a387e515c22bd45738acd076a3f147e186411f7d02861f9803f002e332c29d853d0ad6437c08b80d9097604940b0861f0e522554050817d030205e420a80d0824704ac0b184ad0c1d044643182b904c60442068c05901a1020e040808302f104660ac815f0a2904563f4801e820f00741fa4075a4d201d423789a0820b04fc88140db9996009a067ca090942284a065c0f10b71002627c8ad500122bba061c541200102e641d832c81430a7c29f4039863a0efa01bc3f321bd00ce01b80330072363a035c2e500d617742838462812719440e2406b8a0e48c4172850b08d101a60b4823b0b15013e13b80aa803f013c532801f094e128c05c404f803e013c52a80cf003e01a4525804f14aa04b40354069809e295400f80cf009e295400f806900d712cc4c7406983d201a451f86050292013c18a91550c5609dc3f84069809e295400f8023127201a45258a1d04ee1604256807305ee28a45348207089608dc53186d10dae4982034c04f00d2263c52a8115003d) (q (ReplayFast.packedGroup 6 0x4441f283df0a9a10c47ef4095806e437c84c80150242120c23f861f0cb6048a048c5ed01dd00d63278d14806704cc01e861d0bea005400190df024203b430f85bb002e40dc06885dd0bc20d14859840900f61a4a00ac0db0029009610683df0d290056011844f013a00542258095032e420c0128033007a0332019d08300ae133412b8184804b113c0128057007a40da012c023089e023c2259023013a005404a81972106024409892a90bca466c012827b0f2a00cc1298221045e0f647a5402582a608045f08293006a0f9415180248263061409c881702a608040984139853e00d45af82bf217900d63ca854d006a054c10083e50c2605e40bb409d8046113c04781e5089616dc8b1857701390246011844f011e187c09280db0046113c22580952106064c2a18b63032e205c048859f0271065e227844b004602540774193a106036c011853520ae459c2098139102e03ba0c6c72f00be02cc05a84ad127506261489104830f02c457d4185854a049419a40cb8196444c52f417d88722df20bdc1cb03ae29220bcc5710ae63cfa062c0c5018e2c0a0bbc55d051505ce3cb8a9c80bb0f5c02e832e82e338841188e928177174c5f880ba82df108c6fe41698ea240c41504051a22a014486e415b872a054e2a08cc28297307c23c8f8a810707d4139824f04a209dc041800480373c1c78884231c39004e00d80132389025e04b8248828f008c416830d060609dc1b94135804204d418082f5162105160149234824f451c156411f89d2406208ec67909d245b2067c65d019e139c3534119810a027c3cf41158e922d8c6f4410795862ad44a08acf06b22b12041c0830d2d00b600e9082802315fc511400d82c60044006802d0afe292200ec12103c6008c0ac851904b604840f1802302b214640b0831b003a09dc18a832103e204642b481ed03120a343e9813b10c603d43e985bd07d649b200ec11500560c6c1908107051a09dc00e811904b5041e08a8321062a00ac13b801d03c6056423d81890936041a08ac3ed003a09dc18a832103c6056423c92c9020f045412d401d8046041c37a801d0179041e0ad8106822b15a42a4851481f3038c011844f011e112c2a282f9022a09e407c41158006112c22786a501fa10b403e40f989b625044cf8a1b158a2b0c0e480b1018e049a071d05703ba142c13b800301c60dc4240847f005649640df40e38006096a01cc4ed0071034e0e684e11921032e5c0836514bd021e011896c80f312c45e0406b80d617b42de406b9e3201ac7d6816100f101ae1729005045e01aa03cc3f30b7a33bc7a98ff1200a089407c83d7186e0a7c86c80850b7901ae748861f000101a6277854a8097045403480868053136c069804b0052142c0ee914701c602140d081730d062d040fb40298046034c02581e109b601e403580cb228e04a480384330a4200a419180ee805300a417140cb98de07848a3814510b2051a014c2ad04d600a410a85d480f30484069404b89b6012c2a280d30096136c004811f010a142a025c0d30252136c0698023019613a40a58009157a19ec308804b0c42198487e86cb07ee2af44a48121248e1c1c39881bf088e43b456f404b8296032c274861100462af433d836f1292075c03c811d248e1bfc02585ef0b461ac4301411d8196052c01184e90c222a7455e894903ae047203cc14b019613a43088a9d0046002455e894903ae01e408ec62907c6168c3b6407989d22a744a485a30cc62af433d81d7248e180c38186ff0dda1bcc0598269023a0ac415581a903560b2c1988aab00f22ac20a5d05701a5032e069905701a6048406540e3810a047a065c4db01a60024071817703ba047c0658147810a009a071c121025226b457987cd0962420400083230411034e06983fb01c6289c27181471441038e06983fb09b613bc2728aef2162038c4d641478872262425c8153089e12a450d40e38972052c254844f159d034e06984db02be1e92069c4db03ce136c2a284db02d205bc272844f01a6038c55a91d3011626742548ab881c7073406991d30116038c4cf891f134a02c427b81af0896439c4d183f7018e0ed4870843681c7034c8e9862f20a20004259814681a7251c058844b128e2b248e989a700e22b7406384a901c62b8c35090f50e0a2aec1b080d300da00020b7c169144605bc000844f1436474c259898882df05a45119253025905a626d87dd02bf18bc32c4153943e022c510414b95de022c574414795960bfc0458ac881ef1e0c65e90f6813f008c0af81590a31026e2778cc106ca2c6a042c0f7250a0076001819b032e04840658085003a0fd40a3809f0136006c020812908f20ca4818817104ba1d420a3c44f010b067c001819b0a360484094832d065215140a480848263184c000412f9e1a08c4701410582ee0412096c50120a104ae85b837b05320a241d6802a81db17dc30e40d383a60c2a064c0170bf9030628e80d2814313940c6408d86b61802043c0af12a101a605a811480bf02cc05a893c80ab14ac749400195b2000451280b500aa008c13b894b1516072c897869d20d6017c57a836d09de064a000c00120ae2bc202fc00115e243d402ac00115e2015482b8a2480ab2afc0118185017a2b6402a8af5129602bc0008af10a02474c4d5844f011e1ef488080e51b42197c34d844b0e56) (ReplayFast.packedGroup 6 0x26c18b80f28137026c0118069013a27ac565896900de297407d869f0d52023c05780b7061e0a5a05bc02312d227ac0378a5d166e05541b381a708b5026e034809b14be37fc04ec01d2131026e011809b0f1e026c0348023015e28147a683bf21020c3c36c8367013a039434e906b082e177c4f4409d804601bc0ca90b4813701a400e80918066009a034c00d16fe292403480910d421d6c04e835701350276006915f0cae2e0a04dcb811f0e45ac8408b7c81230034524802300d22dfc4ad8b770162191c0d4821f06ae43a2034c023001a29244ad8ab513b201bc03486eb16ed01a600689d914922dfc34e86a120d61d6c8af84b117062e042fd861901a6470c2ec84c716f90036011837f001a026c17280c100d213540488acb12d227ac52e806f01f61a84382838107120d741ab8313166d02461bf8023018201a426a809b05ca112c05b80cb013a033c3508705070231cc12083130121033e01180cf0b061d8452b40cf81e21baa065c0b708960dfc01180c100d2135404d82e5019617ec18980cf01a60e0438386a301da03c403a40ed8dd603da069c4330551033e1bf802309aa160c52b8a2f0ec21a84382838108660a52065c09b00d20dfc28b832c816f0dfc01180c100d2135404d893712c202dc065896b0cfe44d4081896681972494172837f0bf60c4c4a7835d07021c1c35a80b9086618bc4ac896709ca0d4205bc961124a24dc4b6878309de1c1c06586b512ce02dc2fd8313129e0d4482a8958816f259c492896b011612ac4b240698182026c17280230632034c2258069126e25844b1896b0b3a1c1c37e91d312da07ec21c896680d3034c8e980c101a60dfc04d831104820b940eb83810e0e008c22583190d46033c33f807901da17240eb90b10872136c05b8a5b00d22e82076ca2f00d22cba069c09b06220c6406082e5001a008c4b48a5d177e2cdc2ce835d0e0e034c5e080691745034e00680c114ba026c18c8311166e0d745df82e50b3a1c1c0698bb9004625a45d187c50a95034e27d815e8183048400690571746003482b8acb004625a44f5806f02da026c172837f01a60cb459b9237178203048cc40d3801a415c565802312d227ac037816d01360b941898bbf18e6030638386a30166039204ec02300ea2e742cb8ba68137026c09080f281370dfc04e8609030a19fc069800d004603cc88780ed04fe075c63986ff0de6030452e81d7174602c42bc81a901362f0421981c516d618841a583fc8183112c06040fb94ba1bac5d140f78ec22e72078c18713ca01bc562409d81a6008c04e861d12d50276069800d013a18745df409da0ae0272048c37f030a024204ec1d701a600341bf809d01e206145df8a5f0896033c04886a108661c145b6834b070103c6069861c813b187409e809c81a7003401185fb01e604f407680d3013b02745df40ed827a02744b440d38cfe03cc090837f0bf6061400680d308962e8c52e80b10af206a4092818b166d034e07980c1827a16ec04ec1e5002a0592048c023000225ac5e190b50b2e2eb2006c091001a048404e409181e6003600681eb012215fc26d800d06fe030407680d30622147421981c5055218bc39681ee81a7076c340809107121c1c3ae857f001a1474502839b098e034c2758ba081db0484918832c818302442bf84db228e003204ec0910afe136c00691472552443c219812509b61e8c0608c71034902461bf82e525520612006c00d0242008c34080790a3a0dfc048818509220aca048c37f0bf6024417284c90cd50246011868100f215fc24884df1742008c3408079092214748408840801b008c3408079225614741bf809d012200344c6830709221b32048c0230d0201e4895851d06fe0614048857f094619d48408a58801b003417280230d0201e4895851d02424aa41bf809d05de28f2006c0230a3a0dfc090800c80f301e44b640cf94be2e940c38bac80f301e456781d706fe2e9c07689ef0b1e01bc1c485950e0e2ebc351844b0dd603c40678a61177a17e4232917909fa10f43ba40ed959e03b417d8125167503b65d381d707121c1c35180ed178215fc090817481db112c82b8baf030e298203cc37f030a03b403c8bbd20ae03c65d38985178101e60768bc306fe061482b8bc100f215fc32684db020903b65d381d706fe06141c487070d4629840c38baf01da112c0ba40ed83ae2e9c1bf818507121c1c53087210a95039e06280e680f32f0c03c89ee81bf07640bd905716fd036e4b085a312d90336059811c819707340d180f706ca108c87c40ad82e2369201bcee9006e36c406584831dd611fc772864108f202b432d8ee30b5600dc6d880410f5e037c5e187790ef6187c34286871b020abc76f8e9d0af6052c4bf40cb87d60102056c3ed1dbe010424184791dd611847714041808202b443140419cc6032c01180411769032e22a8fd680ff127c088803d01e2175c03f8553238902765658ab50fce201488e40778242142c011882d1766027486f8129088e0fcc03b8cdb0fd6115a03bd0df07e6176c1f88023105a2ecc0f083d7002a025493d848700ee161407d81f904e209f41d14095a1be0fcc1f883d70c1218742fd80fb036602543d583b0813b04a4285846925520a6a04accef03e21612048cb8101962efa019c03d0066008c92085ed012a437c84c8091030a))) (q (q (ReplayFast.packedGroup 6 0x1c600f833702d6499a036c00301162e2482b91d3003e2e3c2f3806d171a049435b807080db3e342fc83bc802f113c001c0a3024a2e2c0018b8d0cfa028c05b8447170a178c0ec801700ce0fc43b086a110521d6c09f87f70a4615441928077017d005e01380030146048400f8b8d247e000c006807101462e2c05b8017210202f2001c0a3019a2adc040806d040a178c00180af0985020604080a280db028c05b8ab7043e2d642238b850bc62e2c0ec806d00ce0fc43b086250d3e2e1c376918505ca0ba430f85e500e101b605180b7043e2d642f18b8b088e2e1401382e500da2e1c8c286f10d46461c05780cd8242007a036c0a3016e2adc013831f00e2087c09f806d216e17e40908281238203343e1820e819b028c09085c6817b2e3c405912d171102de2f180b704662e3c5c580bd007300e400f40bd8242028a05bc80f1715028e05180f70bc62e2c0ec8447170a1d84350875b247200842f184b1171a17e40ec86170c3a01b42f28b8f064646248408b88814700845c584af16ed020601e815702ba019c2f18b8b03b202dc5c380cd0102111c5c28ab7093a0fc43b086050932050c0e1869b16b202f436b87c70146186c57f40cd82c200ca05bc1610066048400f8b8b0bc6019c0ec8447170a1d84350875b22be2e3c0b08b8b0b8a128c5c6407181f601c405b8b23088e040a05bc0b7020a0334596410584660412066c0c7164201c459480b701f626dc0e880cc820b01c459480fb136e12c44aa4103820a2c7a038c0b701f626dc0e8844f163e01c42258b23164212a43b08b250d361a743a2906b020608cc92c8209165a190c82b8a2d01621ffc27781910c762c5a081c0fb136e113c58f84b312a903ee08380fb08962c8a07dc0b7020e415c5168103164203ec34d874508721ffa083c103165a02dc5948121007228b2081d1d31652043458f8103020d04365948233095a2552083c121145a02dc2238b21164602c427580c7232d041659484af136d040e33e867912aa08cc596405982061d2402c8de882070f5c1698748806f00dc90640fb8396061a04fc121013d01ae0358e0a81ef0e142f140f3890211fc01540f187d607ca076c05f003e02bc04d40eb99ae0fcc0a940c98b6a18e441b40bb819233fc3a880bb0166168c056408793de2b3c0378086814b02940e340e9800e0032011c02307d10146011805080f3008c03c40e78046063206fc023020d005e00b812a80bf008c02f404b8046012a06ec02306d5029600b80a4801f005c007408d802e023206dc0230821036601185f081a7005c2b340cf80460be203ac02300e9032e011877e8193008c34740c5802e18d2060c01701b102f600b80ea816f008c4a640b58046250a053c023127d028601189608137008c4ba408f80462522020c069008208c401b4085a2fa135a034c02d01e900ee013803b024a437a01dc0230bd2145c09b83f1007604948cf405180be0be405980b5061224d2023c051004e011c2ee80470bd2008c0289099105a09dc01680690c6244c412d40698046014484c882d2152023c1c681af04ee011c841802d0cb2062405390952146466c1f9847301de051c100816880a3011c00e8277071617a4016825b0156014433982ad024e497423e85010ea233fc1428be080a309cc126810f2185011e13b8cd5005a011c32a403b8ada0322016c02d0046021405e402d8046009c03b80bc801b0ca400e8324800f008c0068007089600b401d908303d20c3c18b8051175a2cc44f284ab1752415c3c4908114ae2ebc4128baa80a300ec0039083062e09dc011800d005a01440108075174a258458081d10ec21a6c39584ab222a10045cf40518076001c841830f004600340168051137201a422582770046267c04d822b00820da41b389ef0a0a160a04dc023124a02cc4d790dd243e1b6c1fc86a313d2039c0e581b10b0501a64dc8023124a267c84182e5016607e4072869f0da608d4102806880a300ec0039083061e008c006802d011e014404d894f014225b428280bd0d5624dc1b38d988143168c1b48df08137420c187894f128207e404d850512da036c1b48ee881372504841830f129e07e405e86ab23e2160a028c03b000e420c18b827708960b140e8809b00022a1c02880b301cd014634d86d70e5612ac028409b83a2001c225803b04ee03148418317061e008c006802d00de03a434d86d700d2081493990dd160e12ac3af8b0480d307a484182770046023c7538023011e0bf4011808f0896189c05e80dd021e0d1c229403b80460034003802d011e112c5bc8ab512b6276403780c701be03a434d86d7013602dc3a28b77018201a45c1803b0b4636f2034c505149201a405c80a10c5e2df201dc2251d4e00ec811854081832ddc6e685a301ea0b6c5c140b7840a437457e82710749026e011800d000e00b41df40698bd20f4c66a8b7d0f821fd45b2402d889600b44ad8b7716f200b406f9057149202c457d869b0e8a474c016905714922e0c0fd817c800f01a400382e5043e06140f1813d00660592034c023000e0b941df40198046250450d80391595001e034800d0046001c55a895b16fe00644ec806f09622e0491b8b830cf2047c5bb4019824201a2003c0690032026c0348a0520621d7c0a48605092a07743198007021a11042dd409ba52a01a604d821f00d2) (ReplayFast.packedGroup 6 0x113c00a800f065a0c8c42785dd000a0b940168003001203d4010884f0bba0054172804b00de15fc065908101b1002641f922b02920df4004401b802a003c1918005013d004623e8023005a01b4022400f801e120c00a81610022005400e802d03c2006c1018ea68037004400a801d03c200b412d82710add004601680110036005c0908ac3019e1a9200dc0b5002a007400182e5088e113c5688ad7018e1a042bc8121019d004600a8161005a008c0078015003a00442ee82bd00c90046011802d03e6054c2ed814d009a00bc024800f002a0074172800d024203a409e844f0022010c01680230f0a00540a782d701264702007c023005a0184007801b003e056c0a9802701fd007e00a801d00c2006c090800d003e003c011802d006200ec66b8037007e013c033842300d5013e011802d19ae182c076403f9b22369c167860b1b2a255201bc02d0046335c00a82e5000200443058da68063005400d8121003e003c016803107da03a41f580e700a900c60078023005a00c423f805c806300c4030801b0242003c0118231006e03b4305806708463c6201bc02d015a388c70b8461010100c600a801d0036048400f800f029a0b9401680010022015437486e507d6182c01880e907da0a74740401b803e003c0308015003a0b94011802d007e11fc02e812100d20fac01b801b07da051200dc061001e007c01f8023005a11fc02e81130242182400a801d05ca00dc0148173009e07fc00d40378916194c011802d04621ae401b404f802a00740a682e5005a00a43cc80111cf500fe92c8015003a05341728023005a056c01785db02a603fc0f9804d0cde0514024814f0485007e227803e801f003c2278062801f048400785bb00c2005402c802b002a0074027801f05ca08cc0208ad70eaa48aa02cc01f001e16ec00a801d000601840068059060a046c1ae80410331016600a85a5001f00542238061003a003c02c805f01d1016600a84470242018400e80230632122c92c804f00b6485402c8ac2801f0054223812100c20074172802308fe11e482980c10efa14e429d8443013225fc245800f09a201ec0c14067825e3ff2030c01707e6005c015801480bf37a400a805f001a0c8c090804e80bf112c00a805f02420c6442985cd0fde026202fc44b002a008405c8141056612bc24592530ce21784064834c80af0fcc00b4053805a042a028c02d00ce042a027c23310a5012e0108075089e0372013c60b0001005600a8026807700b40448dbc802b012c0f0801707e601dc0338023005a00cc1388015009e01942e282010e11005601680ef0472012c03b801500761714260808d00c209143f282ea807701dc00f804b002a00b45af881710ba00ec3e4879d00fe01441148e2a809f00b466d80eb0c26000402f82290085012e00b83f1002a012c0278053013a025c3af8cfe80a700b4077404f809600b4027809d0129013e95584c1013a04d2025c277008e005c1f98077002a019c011802d19b603ac3c285090096187430f835b211202142d0817f0302092a025c02d0c2600041178be0808738bc71a841b1c590046014803502a202c4008403d8f721f3441f80290705008e016825b015609dc029804f2046111c00b90911a2a18ec22591bd0b82071404880230c8617e40258cd5007a210403c80430c1900f600b810904ca3a9c01e883e8097005c090831f0b7e033c02581f90211008e02b81210b7e03b4256802301a9015e7cf832a80a7014c8114051819e014407683090005013e811804f00a7111c00b849e809f013c8118447002e46f4016805301fa2b0a027c04f2046111c00b8053805a1704261404f815609dc0149023088e112c91a9023088e00f60148017005a08f481191bd0896013c01a80b301f900d6053857f011d005e01e8016806700b412d40178066005c2dd903700a6034402b90df0d2e007401a8488802f005c86f407997062f043408078813f0404003408b8626181a036c3eb00d902266c784231b6d020623c8e1a80e711cc01540718c860a32030c2330d71011623e919500b900fe00b806100c600fc022809f05c20132036c06d1b42367c20f8da480db02240b785b280bb150402a80c308423fea022c06120ae474c01f801700ba414c23f8125008a038408b853b0a8a0294054841503021f3c06b405d80ba42c201fc2e100c200740308063024a04640ac81e520ae00fc8e98240807f01942ff803f04b5018e0308159216201b403184751f15018e030806d063e42c426d9057003e00742f3800305ca01c4050806307021c1c2df906280e30184036831f216211fc26d9057003e00742f3800303ca112c172801723a6214c1c087070d6a063c0b383cf065d01b60928061216211fc225801d02b2005c82b80e9065e01b423a83d10796474c429811480db005c03090b108fe03a419781e5089600744bf83cd079e14e42a181bb01a501860f2801700c20592026c0f102a5005e0b080148007000c03880212162112c26d8b85002e10e45c44017802e2ddc0368b87076a178c0638ab700e6000c82b801f0bce1d8434d872b087619940b584c5091a0132038c01716ee01b42548b8680db000c045808100da1a748359057171e2e2403885e280db000c0369057003d01b603685e301ee02bc07285e2810301b40108003089e2ddc11984b31719)) (q (ReplayFast.packedGroup 4 0x60028001002a005c011802d00ae03cc3c24001800600540048001005a044430582c10b7900260028007000606dc0194007804600b475384c30846099422640058042000c0028075089e00342f29259107e01bc0654005802a000c01680f5002e015c0054003802a00b40078003008e09dc003825b000a03d4009808306ee01c402b802a800b000c003844f000a003c00a800d062e0022006c02101ba12c493d806f013500260018007089e003c002802101ba011c00a800d00a202d456d80e30071001e0078005005a005c03a80f4800b0054001800f005a0014227801701ea04441f5800701d2042c07c4005800a000c00b8015008e003c01680f502220fac00380e9010e042c0718018800b00141f98005001e008c01680db0f0900160018015008e003c011802d000a01940ad87850276038c00680bb00e640c2002c003002a011c007802d000a003400480e30052033c09d847f1cc1002602980058006011c0078015005a0c5c18280ba8007003c00a82e5000a0cb419185fb109e170c2ee81e101721884004856b08ee40c4001801b089e0fb420280c50692010401e401b8022001a001c015001e0014001807500d1002600d844f002a003c19680b90c420c8c42785dd0b8600141728023005a000c0ad8785057a11cc818803c8007) (ReplayFast.packedGroup 3 0x409280028003000c00a8001000e0024227844b0dbe0014011802d00160134008807d01fa415c067400b80060054000831d000e0024227844b0466037a003c003002a000418e8009089e112c36f8005004600b40ad85e5091601f4207800701fa04b40b18040800f005400080030012113c01680050dbe17942458007011609c4225840f00fa00942df40098006005400083130dbe001401180090b76016c003800900060054000831d0dbe00141728023005a06fc0a2925900220132004c003002a000418e81e104d60c4c36f8609000a0b9401683d701ea0444085825b06a600a40db876b006a407c0598211099d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26454 : (runProg 6 (evenMask 217) (s26454,get4 s26454 0) p26454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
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
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h74 h82 h84 h86 h88 h94 h102 h104 h106 h108 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2904 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26454 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4122 u84 84),(R (R Z7849 u116 116) u118 118),(R u1 Z3 1)⟩,⟨(R u22 Z882 22),Z5034,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1893,(R Z5962 u82 82),Z1893,Z1893⟩,⟨(R u127 Z3061 127),(R Z6861 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z176,Z4406,Z176,Z176⟩,⟨Z1236,Z5189,Z1236,Z1236⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z6188 u82 82),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u63 Z3274 63),Z7008,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4644,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1408,(R Z5464 u102 102),Z1408,Z1408⟩,⟨(R u106 Z2386 106),Z6472,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3615,(R (R Z7263 u82 82) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z660 79),Z4894,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),Z5715,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2667,(R Z6696 u118 118),Z2667,Z2667⟩,⟨Z3849,Z7604,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4156 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,(R Z5068 u84 84),Z972,Z972⟩,⟨Z1933,Z5998,Z1933,Z1933⟩,⟨Z3124,(R (R Z6915 u82 82) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z227 65),Z4472,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1289,(R Z5234 u84 84),Z1289,Z1289⟩,⟨(R u44 Z2247 44),(R Z6220 u82 82),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3395,(R Z7179 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4737,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨Z1439,(R Z5533 u102 102),Z1439,Z1439⟩,⟨(R u44 Z2467 44),(R Z6520 u94 94),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3649,Z7322,Z3649,Z3649⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4928 u84 84) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1712,(R Z5756 u102 102),Z1712,Z1712⟩,⟨(R (R Z2750 u118 118) u119 119),Z6727,(R (R Z2750 u118 118) u119 119),(R (R Z2750 u118 118) u119 119)⟩,⟨Z3974,Z7648,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4218 u84 84) u102 102),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u22 Z1031 22),Z5127,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u104 Z2010 104),(R Z6036 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3194,Z6942,Z3194,Z3194⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4524,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u74 Z1330 74),(R Z5267 u84 84),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2313,Z6256,Z2313,Z2313⟩,⟨Z3467,(R Z7218 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z550 79),(R Z4774 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1496 u94 94),(R Z5557 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2529 113),(R Z6559 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3726,Z7354,Z3726,Z3726⟩⟩,⟨⟨(R u79 Z751 79),Z4974,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1791,Z5785,Z1791,Z1791⟩,⟨(R u113 Z2958 113),Z6764,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z4018,(R (R Z7702 u94 94) u116 116),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4340,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1093 22),Z5156,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2107 u42 42),Z6080,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3238 63),(R Z6988 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4584,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1392,(R Z5290 u84 84),Z1392,Z1392⟩,⟨Z2352,Z6411,Z2352,Z2352⟩,⟨Z3561,(R (R Z7240 u82 82) u94 94),Z3561,Z3561⟩⟩,⟨⟨(R u74 Z605 74),(R Z4859 u102 102),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u22 Z1514 22),(R Z5623 u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2547 49),Z6607,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3764,(R Z7443 u94 94),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z789 79),Z5010,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u44 Z1827 44),Z5826,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u106 Z3005 106),Z6820,(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z4070,Z7742,Z4070,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4134,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z925,Z5046,Z925,Z925⟩,⟨Z1911,Z5968,Z1911,Z1911⟩,⟨Z3071,(R (R Z6881 u116 116) u118 118),Z3071,Z3071⟩⟩,⟨⟨Z189,Z4422,Z189,Z189⟩,⟨Z1248,(R Z5218 u84 84),Z1248,Z1248⟩,⟨(R u44 Z2191 44),(R Z6196 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3321,Z7015,Z3321,Z3321⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4680,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1412,Z5486,Z1412,Z1412⟩,⟨(R Z2398 u102 102),(R Z6488 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3619,(R (R Z7269 u82 82) u116 116),Z3619,Z3619⟩⟩,⟨⟨Z691,(R Z4904 u84 84),Z691,Z691⟩,⟨(R Z1631 u24 24),(R Z5720 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2671,(R (R Z6704 u116 116) u118 118),Z2671,Z2671⟩,⟨Z3868,Z7622,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4174,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,(R Z5093 u102 102),Z979,Z979⟩,⟨Z1943,Z6007,Z1943,Z1943⟩,⟨(R u63 Z3140 63),Z6920,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4492,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1295,(R Z5241 u84 84),Z1295,Z1295⟩,⟨(R u44 Z2251 44),(R (R Z6226 u82 82) u118 118),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3434,(R (R Z7186 u82 82) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4745,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨(R Z1444 u84 84),Z5538,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2509 49),(R Z6531 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3675,Z7334,Z3675,Z3675⟩⟩,⟨⟨(R u15 Z732 15),(R Z4933 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1736 u42 42),Z5762,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2912,(R Z6748 u82 82),Z2912,Z2912⟩,⟨Z3990,(R Z7683 u118 118),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4238 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1069,Z5138,Z1069,Z1069⟩,⟨(R u104 Z2063 104),Z6051,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3199,Z6961,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z315 15),Z4538,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1344,(R Z5272 u84 84),Z1344,Z1344⟩,⟨Z2326,Z6280,Z2326,Z2326⟩,⟨Z3495,(R Z7226 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z557 79),(R Z4780 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1502 22),Z5572,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2534 113),Z6568,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3738,Z7361,Z3738,Z3738⟩⟩,⟨⟨(R u15 Z759 15),Z4980,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,(R Z5792 u102 102),Z1808,Z1808⟩,⟨Z2978,Z6775,Z2978,Z2978⟩,⟨Z4034,(R Z7708 u94 94),Z4034,Z4034⟩⟩⟩,⟨⟨⟨Z147,Z4356,Z147,Z147⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z5161 u102 102),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u106 Z2113 106),(R Z6095 u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3253 127),Z6992,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4600 u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1396,(R Z5302 u84 84),Z1396,Z1396⟩,⟨Z2362,Z6436,Z2362,Z2362⟩,⟨Z3572,(R (R (R Z7246 u82 82) u94 94) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z621 15),Z4864,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1518 22),Z5662,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2551 49),(R Z6619 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3773,(R Z7484 u118 118),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z794 79),Z5016,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1834,Z5855,Z1834,Z1834⟩,⟨(R u106 Z3010 106),(R Z6829 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z4080,(R Z7757 u118 118),Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,Z5052,Z940,Z940⟩,⟨(R Z1919 u102 102),Z5982,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u44 Z3088 44),(R Z6905 u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R Z193 u84 84),Z4438,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1260,(R Z5224 u84 84),Z1260,Z1260⟩,⟨(R u44 Z2198 44),(R Z6202 u82 82),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3327,(R Z7032 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z450 65),Z4704,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1423,(R Z5512 u102 102),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6496 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3635,(R (R Z7288 u82 82) u118 118),Z3635,Z3635⟩⟩,⟨⟨Z695,Z4917,Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5726,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),Z6715,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3878,(R Z7633 u94 94),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4186,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,(R Z5106 u102 102),Z986,Z986⟩,⟨Z1989,Z6016,Z1989,Z1989⟩,⟨(R u127 Z3154 127),Z6926,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z262,Z4506,Z262,Z262⟩,⟨Z1303,(R Z5254 u84 84),Z1303,Z1303⟩,⟨(R u44 Z2261 44),(R Z6231 u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3454,(R Z7192 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z518 15),(R Z4751 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1470,Z5543,Z1470,Z1470⟩,⟨(R u49 Z2515 49),Z6536,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3686,(R Z7340 u116 116),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z743 79),(R Z4957 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1761 u102 102),Z5774,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2932 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z4000,(R Z7689 u94 94),Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4250 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1074 u86 86),Z5146,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2074 104),(R Z6060 u94 94),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3209,Z6974,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z335 79),Z4552,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,(R (R Z5277 u84 84) u102 102),Z1370,Z1370⟩,⟨Z2342,Z6298,Z2342,Z2342⟩,⟨Z3508,(R Z7230 u82 82),Z3508,Z3508⟩⟩,⟨⟨(R u44 Z584 44),(R Z4817 u102 102),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1506,Z5582,Z1506,Z1506⟩,⟨(R u113 Z2538 113),Z6580,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3745,(R (R Z7395 u116 116) u118 118),Z3745,Z3745⟩⟩,⟨⟨(R u15 Z763 15),Z4987,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1814,(R Z5806 u102 102),Z1814,Z1814⟩,⟨(R Z2990 u42 42),(R Z6782 u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z4048,(R Z7722 u94 94),Z4048,Z4048⟩⟩⟩,⟨⟨⟨Z159,Z4368,Z159,Z159⟩,⟨(R u88 Z1156 88),Z5170,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2167 106),(R Z6172 u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3259 127),(R Z6998 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4616 u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1400,(R Z5308 u84 84),Z1400,Z1400⟩,⟨(R Z2369 u42 42),Z6448,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3578,(R Z7251 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z645 79),(R Z4871 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5676 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z6660,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3799,(R Z7578 u94 94),Z3799,Z3799⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5021 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1851 104),Z5862,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z3025 63),(R (R Z6837 u94 94) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4092,(R Z7768 u118 118),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4152,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z965 u84 84),(R Z5062 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1929,Z5991,Z1929,Z1929⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6909 u82 82),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z213 1),Z4464,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1285,(R Z5229 u84 84),Z1285,Z1285⟩,⟨(R Z2237 u108 108),(R Z6211 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3359,(R Z7175 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z4720,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1430,Z5522,Z1430,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6504 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3642,(R (R Z7292 u82 82) u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u74 Z704 74),(R Z4923 u84 84),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5749,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6720 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3883,(R (R Z7640 u94 94) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4202 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,Z5113,Z1023,Z1023⟩,⟨(R Z2001 u40 40),(R Z6023 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3165 127),(R Z6935 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4516,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1314 u10 10),(R Z5262 u84 84),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2295,Z6248,Z2295,Z2295⟩,⟨Z3460,(R (R Z7200 u82 82) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z539 79),(R Z4759 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1492,Z5549,Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z6548,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3701,(R (R Z7350 u94 94) u116 116),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z747 79),Z4969,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1786,Z5779,Z1786,Z1786⟩,⟨(R u113 Z2952 113),(R Z6760 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4010,(R (R Z7695 u94 94) u118 118),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4322,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1083 22),Z5151,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R (R (R Z3227 u94 94) u118 118) u128 128),(R Z6982 u94 94),(R (R (R Z3227 u94 94) u118 118) u128 128),(R (R (R Z3227 u94 94) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z344 79),Z4566,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1377,(R (R Z5283 u84 84) u102 102),Z1377,Z1377⟩,⟨Z2347,(R Z6344 u118 118),Z2347,Z2347⟩,⟨Z3540,(R (R Z7236 u82 82) u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u74 Z594 74),Z4839,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1510,(R Z5599 u102 102),Z1510,Z1510⟩,⟨(R u49 Z2543 49),(R Z6594 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3759,(R Z7434 u94 94),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z767 15),Z5002,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 Z1820 44),(R Z5812 u102 102),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u106 Z2997 106),(R Z6815 u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z4062,(R (R Z7731 u94 94) u116 116),Z4062,Z4062⟩⟩⟩,⟨⟨⟨Z164,Z4384,Z164,Z164⟩,⟨(R u120 (R u88 Z1218 88) 120),Z5183,(R u120 (R u88 Z1218 88) 120),(R u120 (R u88 Z1218 88) 120)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6183 u82 82),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u63 Z3267 63),Z7003,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4632,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1404,Z5425,Z1404,Z1404⟩,⟨Z2378,Z6458,Z2378,Z2378⟩,⟨Z3595,(R Z7256 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z656 79),Z4877,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5709,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6669,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3842,(R Z7587 u94 94),Z3842,Z3842⟩⟩,⟨⟨(R u22 Z875 22),(R Z5027 u102 102),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1873,Z5871,Z1873,Z1873⟩,⟨(R u127 Z3050 127),Z6847,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z4108,(R Z7813 u118 118),Z4108,Z4108⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4124 u84 84),(R Z7850 u116 116),(R u1 Z5 1)⟩,⟨Z888,Z5042,Z888,Z888⟩,⟨Z1894,(R Z5963 u82 82),Z1894,Z1894⟩,⟨(R u127 Z3062 127),Z6862,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z182,Z4408,Z182,Z182⟩,⟨Z1238,Z5192,Z1238,Z1238⟩,⟨(R u106 (R u74 Z2182 74) 106),(R (R Z6192 u82 82) u94 94),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3317,Z7010,Z3317,Z3317⟩⟩,⟨⟨(R Z429 u10 10),Z4646,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1409,Z5465,Z1409,Z1409⟩,⟨(R u106 Z2387 106),Z6480,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3616,(R Z7264 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z669,Z4897,Z669,Z669⟩,⟨(R Z1628 u24 24),Z5716,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2668 u56 56),Z6700,(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3854,Z7608,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4158,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R Z5069 u84 84),Z973,Z973⟩,⟨Z1934,Z5999,Z1934,Z1934⟩,⟨(R u63 Z3127 63),(R Z6916 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4474,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1290,(R Z5236 u84 84),Z1290,Z1290⟩,⟨(R u44 Z2248 44),(R (R Z6222 u82 82) u116 116),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3397,(R Z7180 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4740,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨(R Z1441 u84 84),Z5534,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R Z2478 u40 40),(R (R Z6523 u94 94) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3661,Z7324,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z726 15),(R Z4929 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1733 u42 42),(R Z5757 u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u22 Z2773 22),(R Z6728 u116 116),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3976,(R Z7649 u116 116),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4222 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1032 22),Z5128,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z2029 u119 119),Z6039,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3195,(R Z6943 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z300,Z4532,Z300,Z300⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5268 u84 84) u102 102),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2317,Z6260,Z2317,Z2317⟩,⟨Z3488,(R Z7219 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4775 u84 84) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1497 u94 94),(R Z5558 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2530 113),(R Z6562 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3729,Z7358,Z3729,Z3729⟩⟩,⟨⟨(R u79 Z752 79),Z4975,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1796,Z5788,Z1796,Z1796⟩,⟨Z2965,Z6766,Z2965,Z2965⟩,⟨Z4020,(R (R Z7703 u94 94) u118 118),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4348,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1094 22),(R Z5157 u102 102),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2108 u42 42),Z6087,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3241 63),(R (R Z6989 u94 94) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4586,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1393,(R Z5298 u84 84),Z1393,Z1393⟩,⟨Z2356,Z6412,Z2356,Z2356⟩,⟨Z3563,(R (R Z7242 u82 82) u94 94),Z3563,Z3563⟩⟩,⟨⟨Z608,Z4860,Z608,Z608⟩,⟨(R u22 Z1515 22),Z5645,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2548 49),Z6608,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3765,(R Z7451 u118 118),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z790 79),(R Z5012 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1828,Z5833,Z1828,Z1828⟩,⟨Z3006,(R Z6826 u116 116),Z3006,Z3006⟩,⟨Z4072,Z7744,Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4136,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z926,Z5047,Z926,Z926⟩,⟨Z1912,Z5970,Z1912,Z1912⟩,⟨(R u44 Z3085 44),(R Z6883 u118 118),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z190 u84 84),Z4428,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1251,(R Z5220 u84 84),Z1251,Z1251⟩,⟨(R u44 Z2192 44),(R Z6198 u82 82),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3323,Z7023,Z3323,Z3323⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4688,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1413,Z5505,Z1413,Z1413⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,⟨Z3620,(R (R Z7270 u82 82) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R Z692 u10 10),Z4910,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u88 Z1649 88),(R Z5721 u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2672 u56 56),(R Z6711 u118 118),(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3873,(R Z7627 u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4176,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,Z5103,Z980,Z980⟩,⟨Z1944,Z6008,Z1944,Z1944⟩,⟨(R u127 Z3151 127),(R Z6921 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4496,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1297,(R Z5243 u84 84),Z1297,Z1297⟩,⟨(R u44 Z2252 44),(R (R Z6227 u82 82) u118 118),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3445,(R Z7187 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4746,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨(R Z1445 u84 84),Z5540,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2510 49),(R Z6532 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3680,Z7335,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z735 15),(R Z4935 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1737 u42 42),Z5763,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2920 49),(R Z6749 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3992,(R (R Z7685 u116 116) u118 118),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4240 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1070 u86 86),(R Z5139 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6052,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3200,Z6970,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z318 15),Z4540,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1364,(R Z5273 u84 84),Z1364,Z1364⟩,⟨Z2329,(R Z6286 u118 118),Z2329,Z2329⟩,⟨Z3496,(R (R Z7227 u82 82) u94 94),Z3496,Z3496⟩⟩,⟨⟨Z562,(R Z4782 u84 84),Z562,Z562⟩,⟨Z1503,Z5573,Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z6570,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3739,(R Z7367 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z760 15),Z4981,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1811,(R Z5802 u102 102),Z1811,Z1811⟩,⟨(R Z2986 u42 42),(R Z6776 u116 116),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z4036,(R (R Z7709 u94 94) u116 116),Z4036,Z4036⟩⟩⟩,⟨⟨⟨Z153,Z4362,Z153,Z153⟩,⟨Z1129,(R Z5163 u102 102),Z1129,Z1129⟩,⟨(R u106 Z2115 106),(R Z6096 u118 118),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3255 127),Z6993,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4604 u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1397,(R Z5303 u84 84),Z1397,Z1397⟩,⟨Z2363,(R Z6439 u116 116),Z2363,Z2363⟩,⟨Z3574,(R (R Z7247 u82 82) u94 94),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z622 15),Z4866,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,Z5668,Z1519,Z1519⟩,⟨(R u113 Z2575 113),(R Z6623 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3793,(R (R Z7486 u116 116) u118 118),Z3793,Z3793⟩⟩,⟨⟨Z811,Z5017,Z811,Z811⟩,⟨(R u44 Z1838 44),Z5856,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u106 Z3011 106),(R Z6830 u94 94),(R u106 Z3011 106),(R u106 Z3011 106)⟩,⟨Z4084,(R Z7763 u116 116),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4144,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,Z5053,Z941,Z941⟩,⟨(R Z1920 u102 102),Z5984,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u44 Z3091 44),(R (R Z6906 u82 82) u94 94),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z199 1),Z4448,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1262,(R Z5225 u84 84),Z1262,Z1262⟩,⟨Z2229,(R Z6203 u82 82),Z2229,Z2229⟩,⟨Z3351,(R (R Z7034 u116 116) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z452 65),Z4708,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1424,Z5515,Z1424,Z1424⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6497 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3637,(R Z7289 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R Z696 u10 10),Z4919,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5739,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),Z6716,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3879,(R Z7635 u94 94),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4188,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,Z5109,Z990,Z990⟩,⟨Z1990,(R Z6018 u116 116),Z1990,Z1990⟩,⟨(R u127 Z3162 127),(R Z6929 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4508,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1306,(R Z5256 u84 84),Z1306,Z1306⟩,⟨(R u44 Z2262 44),(R Z6232 u82 82),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3455,(R Z7193 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z519 15),Z4754,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1471,Z5545,Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6539,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3688,(R Z7341 u118 118),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z744 79),Z4964,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z5775,Z1765,Z1765⟩,⟨(R u113 Z2940 113),(R Z6754 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z4002,(R Z7691 u94 94),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4252 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1075,Z5147,Z1075,Z1075⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6063,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R (R Z3224 u118 118) u128 128),Z6978,(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4554 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,(R (R Z5279 u84 84) u102 102),Z1371,Z1371⟩,⟨Z2343,Z6311,Z2343,Z2343⟩,⟨Z3510,(R Z7232 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u44 Z585 44),Z4822,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1507,Z5586,Z1507,Z1507⟩,⟨(R u113 Z2540 113),Z6587,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3746,(R Z7397 u118 118),Z3746,Z3746⟩⟩,⟨⟨(R u15 Z764 15),Z4989,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1815,(R Z5807 u102 102),Z1815,Z1815⟩,⟨(R Z2991 u42 42),(R Z6790 u116 116),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z4050,(R (R Z7727 u94 94) u116 116),Z4050,Z4050⟩⟩⟩,⟨⟨⟨Z160,Z4370,Z160,Z160⟩,⟨(R u88 Z1158 88),Z5178,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2168 106),(R Z6174 u82 82),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3262 127),(R Z6999 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4620 u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1401,(R Z5309 u84 84),Z1401,Z1401⟩,⟨(R Z2373 u42 42),(R Z6452 u94 94),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3589,(R Z7253 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z646 79),(R Z4872 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5679 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6663 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3813,(R Z7580 u94 94),Z3813,Z3813⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5023 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1857 104),Z5864,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z3037 63),(R Z6838 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4098,(R Z7774 u118 118),Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4153 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R Z5063 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1930,Z5992,Z1930,Z1930⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6911 u82 82),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z4466,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1286,(R Z5230 u84 84),Z1286,Z1286⟩,⟨(R Z2238 u108 108),(R Z6212 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3392,(R Z7176 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4732,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1432,Z5530,Z1432,Z1432⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6511 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3644,(R Z7296 u94 94),Z3644,Z3644⟩⟩,⟨⟨(R u74 Z708 74),(R Z4924 u84 84),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5752,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),Z6721,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3885,(R (R Z7641 u94 94) u118 118),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4206 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1025 22),Z5114,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2002 u40 40),(R Z6024 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3166 127),Z6936,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4518 u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u74 Z1317 74),(R Z5263 u84 84),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2300,(R Z6250 u94 94),Z2300,Z2300⟩,⟨Z3462,(R Z7215 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z543 79),Z4764,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1493,Z5550,Z1493,Z1493⟩,⟨(R u113 Z2526 113),Z6555,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3703,(R (R Z7351 u94 94) u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z748 79),(R Z4970 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1787,Z5781,Z1787,Z1787⟩,⟨(R u113 Z2953 113),(R (R Z6761 u82 82) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4012,(R Z7696 u94 94),Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1084 22),Z5152,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2096,Z6071,Z2096,Z2096⟩,⟨(R (R (R Z3229 u94 94) u118 118) u128 128),(R Z6983 u94 94),(R (R (R Z3229 u94 94) u118 118) u128 128),(R (R (R Z3229 u94 94) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z346 79),Z4568,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,(R (R Z5284 u84 84) u102 102),Z1388,Z1388⟩,⟨Z2348,Z6402,Z2348,Z2348⟩,⟨Z3542,(R Z7237 u82 82),Z3542,Z3542⟩⟩,⟨⟨Z599,Z4849,Z599,Z599⟩,⟨(R u22 Z1511 22),Z5606,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2544 49),(R Z6595 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3761,(R Z7440 u94 94),Z3761,Z3761⟩⟩,⟨⟨(R u15 Z768 15),(R Z5003 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1821,(R Z5813 u102 102),Z1821,Z1821⟩,⟨Z3002,Z6817,Z3002,Z3002⟩,⟨Z4064,(R (R Z7732 u94 94) u118 118),Z4064,Z4064⟩⟩⟩,⟨⟨⟨Z165,(R Z4388 u102 102),Z165,Z165⟩,⟨(R u120 (R u88 Z1228 88) 120),Z5185,(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z6184 u82 82),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u63 Z3268 63),Z7005,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4634,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1405,Z5429,Z1405,Z1405⟩,⟨(R u106 Z2380 106),Z6460,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3596,(R Z7257 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z657 79),Z4889,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5711,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6672,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3843,(R Z7595 u118 118),Z3843,Z3843⟩⟩,⟨⟨(R u22 Z876 22),(R Z5028 u102 102),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1874,Z5890,Z1874,Z1874⟩,⟨(R u127 Z3051 127),(R Z6854 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z4116,(R (R Z7815 u116 116) u118 118),Z4116,Z4116⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4130,(R (R Z7852 u116 116) u118 118),(R u1 Z6 1)⟩,⟨Z917,Z5043,Z917,Z917⟩,⟨Z1896,(R Z5964 u82 82),Z1896,Z1896⟩,⟨(R u127 Z3063 127),(R Z6878 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z185,Z4418,Z185,Z185⟩,⟨Z1239,(R Z5208 u84 84),Z1239,Z1239⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6194 u82 82),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3318,Z7012,Z3318,Z3318⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4648,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1410,Z5467,Z1410,Z1410⟩,⟨Z2390,(R Z6482 u116 116),Z2390,Z2390⟩,⟨Z3617,(R Z7266 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z671,Z4899,Z671,Z671⟩,⟨Z1629,(R Z5717 u102 102),Z1629,Z1629⟩,⟨(R Z2669 u56 56),(R (R Z6702 u116 116) u118 118),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3861,Z7611,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4168,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z974,(R Z5071 u84 84),Z974,Z974⟩,⟨Z1941,Z6000,Z1941,Z1941⟩,⟨(R u63 Z3128 63),Z6917,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4478 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1292,(R Z5237 u84 84),Z1292,Z1292⟩,⟨(R u44 Z2249 44),(R (R Z6223 u82 82) u116 116),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3403,(R Z7184 u82 82),Z3403,Z3403⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z4741,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨(R Z1442 u84 84),Z5536,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u104 Z2495 104),(R (R Z6524 u94 94) u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3665,(R Z7332 u94 94),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z728 15),(R Z4931 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1734 u42 42),(R Z5759 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2774 u56 56),(R Z6729 u118 118),(R Z2774 u56 56),(R Z2774 u56 56)⟩,⟨Z3978,(R Z7650 u118 118),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4232 u84 84),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1064,(R Z5129 u102 102),Z1064,Z1064⟩,⟨(R u104 Z2061 104),Z6040,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3196,(R Z6944 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z308 15),Z4534,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R Z5269 u84 84),Z1341,Z1341⟩,⟨Z2318,Z6264,Z2318,Z2318⟩,⟨Z3489,(R Z7221 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z555 79),(R Z4778 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,Z5560,Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R Z6563 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3733,(R Z7359 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z753 79),Z4977,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,(R Z5790 u102 102),Z1799,Z1799⟩,⟨Z2966,Z6767,Z2966,Z2966⟩,⟨Z4028,(R Z7704 u94 94),Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z139,Z4350,Z139,Z139⟩,⟨(R u22 Z1095 22),(R Z5159 u102 102),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u106 Z2110 106),(R Z6090 u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3245 63),(R (R Z6990 u94 94) u118 118),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4588,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1394,(R Z5299 u84 84),Z1394,Z1394⟩,⟨Z2357,Z6416,Z2357,Z2357⟩,⟨Z3564,(R (R Z7244 u82 82) u94 94),Z3564,Z3564⟩⟩,⟨⟨(R Z616 u108 108),Z4862,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1516,Z5653,Z1516,Z1516⟩,⟨(R u49 Z2549 49),Z6615,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3767,(R Z7459 u118 118),Z3767,Z3767⟩⟩,⟨⟨(R u79 Z791 79),Z5013,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u44 Z1832 44),Z5834,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u106 Z3007 106),(R Z6827 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z4074,(R Z7746 u118 118),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4138,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z934,Z5049,Z934,Z934⟩,⟨Z1917,Z5979,Z1917,Z1917⟩,⟨Z3086,(R Z6901 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R Z191 u84 84),Z4432,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1254,(R Z5222 u84 84),Z1254,Z1254⟩,⟨(R u44 Z2193 44),(R Z6199 u82 82),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3324,(R Z7025 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z446 65),Z4692,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,Z5510,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6494 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3632,(R Z7271 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R Z693 u10 10),Z4911,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5723 u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2673 u56 56),(R Z6712 u118 118),(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3874,Z7629,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4182,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z984,Z5104,Z984,Z984⟩,⟨(R Z1948 u40 40),Z6014,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z3152 127),Z6922,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z247,Z4498,Z247,Z247⟩,⟨Z1299,(R Z5245 u84 84),Z1299,Z1299⟩,⟨(R u44 Z2259 44),(R (R Z6228 u82 82) u118 118),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3451,(R Z7190 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u74 Z506 74),Z4747,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1446 u84 84),Z5541,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2511 49),Z6534,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3682,Z7337,Z3682,Z3682⟩⟩,⟨⟨(R u15 Z741 15),(R Z4936 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1752 106),Z5766,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2921 49),(R Z6751 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3994,(R Z7687 u118 118),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4246 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1071 u86 86),Z5143,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u120 (R u104 Z2066 104) 120),Z6055,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨Z3201,(R Z6971 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z320 15),Z4548,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R Z5275 u84 84),Z1366,Z1366⟩,⟨Z2330,(R Z6288 u118 118),Z2330,Z2330⟩,⟨Z3498,(R Z7228 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z565,Z4815,Z565,Z565⟩,⟨Z1504,Z5575,Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z6572,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3741,(R Z7392 u116 116),Z3741,Z3741⟩⟩,⟨⟨(R u15 Z761 15),(R Z4982 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1812,(R Z5803 u102 102),Z1812,Z1812⟩,⟨(R Z2988 u42 42),(R Z6777 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z4044,(R (R Z7710 u94 94) u118 118),Z4044,Z4044⟩⟩⟩,⟨⟨⟨Z155,Z4364,Z155,Z155⟩,⟨(R Z1153 u24 24),(R Z5164 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2116 106),Z6100,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3256 127),Z6995,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4606 u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1398,(R Z5305 u84 84),Z1398,Z1398⟩,⟨Z2364,(R Z6442 u118 118),Z2364,Z2364⟩,⟨Z3575,(R Z7248 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z634 15),Z4867,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1520 22),Z5670,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6624 u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3794,(R Z7567 u94 94),Z3794,Z3794⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5019,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1845 104),Z5858,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3013,(R Z6835 u94 94),Z3013,Z3013⟩,⟨(R Z4086 u102 102),(R Z7764 u118 118),(R Z4086 u102 102),(R Z4086 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,Z5056,Z961,Z961⟩,⟨(R Z1922 u102 102),(R Z5988 u94 94),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3101,(R Z6907 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z201 1),Z4454,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1282,(R (R Z5226 u84 84) u102 102),Z1282,Z1282⟩,⟨Z2235,(R Z6204 u82 82),Z2235,Z2235⟩,⟨Z3352,(R Z7036 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u74 Z486 74),Z4716,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1426,Z5519,Z1426,Z1426⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6498 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3639,(R (R (R Z7290 u82 82) u116 116) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R Z697 u10 10),Z4920,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5746,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2712 49),Z6718,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3880,(R Z7637 u94 94),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4194 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z991 u24 24),Z5110,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z1998 u40 40),(R Z6019 u116 116),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3163 127),(R Z6930 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u22 Z267 22),Z4510,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1311 u10 10),(R Z5258 u84 84),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6236,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3456,(R Z7198 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z524 15),Z4757,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1490,Z5546,Z1490,Z1490⟩,⟨(R u49 Z2520 49),Z6540,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3697,(R Z7343 u94 94),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z745 79),Z4966,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1770,Z5777,Z1770,Z1770⟩,⟨(R u113 Z2943 113),(R Z6755 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z4006,(R Z7693 u94 94),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4314,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1081 22),(R Z5148 u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6064,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R (R (R Z3225 u94 94) u118 118) u128 128),(R Z6979 u116 116),(R (R (R Z3225 u94 94) u118 118) u128 128),(R (R (R Z3225 u94 94) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4556 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,(R (R Z5280 u84 84) u102 102),Z1375,Z1375⟩,⟨Z2344,Z6314,Z2344,Z2344⟩,⟨Z3531,(R Z7234 u82 82),Z3531,Z3531⟩⟩,⟨⟨(R Z586 u10 10),Z4824,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u22 Z1508 22),(R Z5589 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2541,Z6588,Z2541,Z2541⟩,⟨Z3756,(R Z7412 u94 94),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z765 15),Z4992,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,(R Z5809 u102 102),Z1817,Z1817⟩,⟨Z2992,(R Z6791 u118 118),Z2992,Z2992⟩,⟨Z4052,(R (R Z7728 u94 94) u118 118),Z4052,Z4052⟩⟩⟩,⟨⟨⟨Z161,Z4374,Z161,Z161⟩,⟨(R Z1181 u119 119),Z5179,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z6176 u82 82),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R (R u127 (R Z3263 u119 119) 127) u128 128),Z7000,(R (R u127 (R Z3263 u119 119) 127) u128 128),(R (R u127 (R Z3263 u119 119) 127) u128 128)⟩⟩,⟨⟨(R u88 Z393 88),Z4628,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1402,(R Z5312 u84 84),Z1402,Z1402⟩,⟨(R u106 Z2375 106),Z6455,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3591,(R (R Z7254 u82 82) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z647 79),(R Z4874 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5704,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6667 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3823,(R Z7582 u94 94),Z3823,Z3823⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5024 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5865,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u127 Z3045 127),Z6840,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z4100,(R (R Z7794 u116 116) u118 118),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4154 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R (R Z5064 u84 84) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,Z5994,Z1931,Z1931⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),(R Z6913 u82 82),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z225 65),Z4468,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1287,(R Z5231 u84 84),Z1287,Z1287⟩,⟨(R Z2240 u108 108),(R Z6218 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3393,(R (R Z7177 u82 82) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u74 Z496 74),Z4733,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1433,Z5531,Z1433,Z1433⟩,⟨Z2454,(R Z6512 u94 94),Z2454,Z2454⟩,⟨Z3645,(R Z7304 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u74 Z710 74),(R Z4926 u84 84),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5753 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),Z6722,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨(R Z3907 u84 84),(R Z7642 u94 94),(R Z3907 u84 84),(R Z3907 u84 84)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4210 u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u22 Z1026 22),Z5117,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u104 Z2004 104),Z6028,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3175,Z6937,Z3175,Z3175⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4520 u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1318,(R Z5264 u84 84),Z1318,Z1318⟩,⟨Z2303,(R Z6252 u94 94),Z2303,Z2303⟩,⟨Z3464,(R (R Z7216 u82 82) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z544 79),Z4766,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1494 u94 94),(R Z5553 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2527 113),Z6556,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3706,(R Z7352 u94 94),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z749 79),Z4971,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1788,Z5782,Z1788,Z1788⟩,⟨(R u113 Z2955 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4014 u102 102),(R Z7697 u94 94),(R Z4014 u102 102),(R Z4014 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4328,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1085 22),Z5153,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2104 u42 42),Z6072,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3232 63),(R Z6984 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z349,Z4572,Z349,Z349⟩,⟨Z1389,(R Z5287 u84 84),Z1389,Z1389⟩,⟨Z2350,Z6404,Z2350,Z2350⟩,⟨Z3543,(R (R Z7238 u82 82) u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u74 Z602 74),(R Z4850 u102 102),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1512,(R Z5608 u102 102),Z1512,Z1512⟩,⟨(R u49 Z2545 49),(R Z6596 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3762,(R (R Z7441 u94 94) u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z787 79),Z5006,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1822,Z5823,Z1822,Z1822⟩,⟨(R u106 Z3003 106),(R Z6818 u94 94),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z4066,Z7733,Z4066,Z4066⟩⟩⟩,⟨⟨⟨Z172,Z4398,Z172,Z172⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5186,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u106 Z2179 106),(R Z6186 u82 82),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3270 63),(R Z7006 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z406,Z4636,Z406,Z406⟩,⟨Z1406,Z5454,Z1406,Z1406⟩,⟨(R u106 Z2381 106),Z6464,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3613,(R Z7259 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z658 79),Z4890,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5712,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2645 u116 116) u119 119),(R Z6691 u116 116),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,⟨Z3847,Z7596,Z3847,Z3847⟩⟩,⟨⟨(R u22 Z877 22),Z5030,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1885,Z5914,Z1885,Z1885⟩,⟨(R u127 Z3056 127),Z6859,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4118,(R Z7816 u116 116),Z4118,Z4118⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4132,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,Z5045,Z922,Z922⟩,⟨Z1897,Z5967,Z1897,Z1897⟩,⟨Z3068,(R Z6879 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R Z188 u84 84),Z4420,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1247,(R Z5212 u84 84),Z1247,Z1247⟩,⟨Z2189,(R Z6195 u82 82),Z2189,Z2189⟩,⟨Z3320,(R Z7014 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4676,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1411,Z5471,Z1411,Z1411⟩,⟨(R u106 Z2393 106),(R Z6483 u116 116),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3618,(R Z7268 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z679,Z4900,Z679,Z679⟩,⟨(R Z1630 u24 24),(R Z5719 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2670 u56 56),(R (R Z6703 u116 116) u118 118),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3866,Z7619,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4172,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z978,(R Z5072 u84 84),Z978,Z978⟩,⟨Z1942,Z6006,Z1942,Z1942⟩,⟨(R u63 Z3136 63),Z6919,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4482,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1293,(R (R Z5238 u84 84) u102 102),Z1293,Z1293⟩,⟨(R u44 Z2250 44),(R (R Z6224 u82 82) u116 116),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3432,(R (R Z7185 u82 82) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),(R Z4742 u102 102),(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1443,Z5537,Z1443,Z1443⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z6527 u94 94) u118 118),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3666,Z7333,Z3666,Z3666⟩⟩,⟨⟨(R u15 Z731 15),(R Z4932 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1735,(R Z5760 u102 102),Z1735,Z1735⟩,⟨(R u63 Z2826 63),Z6730,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨(R Z3982 u84 84),(R Z7665 u118 118),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨Z88,(R Z4234 u84 84),Z88,Z88⟩,⟨Z1065,Z5137,Z1065,Z1065⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6044,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3198,(R Z6960 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z309 15),Z4536,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,(R Z5271 u84 84),Z1343,Z1343⟩,⟨Z2319,Z6272,Z2319,Z2319⟩,⟨Z3493,(R (R Z7224 u82 82) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z556 79),(R Z4779 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1501,Z5564,Z1501,Z1501⟩,⟨(R u113 Z2532 113),(R Z6564 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3735,(R Z7360 u118 118),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z757 79),Z4978,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1800,(R Z5791 u102 102),Z1800,Z1800⟩,⟨Z2976,(R Z6768 u94 94),Z2976,Z2976⟩,⟨Z4032,(R Z7706 u94 94),Z4032,Z4032⟩⟩⟩,⟨⟨⟨Z141,Z4352,Z141,Z141⟩,⟨(R u22 Z1096 22),(R Z5160 u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u106 Z2112 106),(R Z6091 u116 116),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3247 63),(R Z6991 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4592 u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1395,(R Z5301 u84 84),Z1395,Z1395⟩,⟨Z2358,Z6428,Z2358,Z2358⟩,⟨Z3566,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z618,Z4863,Z618,Z618⟩,⟨(R u22 Z1517 22),(R Z5654 u102 102),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2550 49),Z6616,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3771,(R Z7466 u118 118),Z3771,Z3771⟩⟩,⟨⟨(R u79 Z793 79),Z5015,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 Z1833 44),Z5853,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u106 Z3008 106),Z6828,(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z4076,Z7747,Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4140,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z5050,Z935,Z935⟩,⟨(R Z1918 u102 102),Z5980,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u44 Z3087 44),(R Z6902 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4436 u102 102),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1259,(R Z5223 u84 84),Z1259,Z1259⟩,⟨(R u44 Z2197 44),(R Z6200 u82 82),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3325,(R Z7031 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z449 65),Z4696,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1421,Z5511,Z1421,Z1421⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6495 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3633,(R (R Z7287 u82 82) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R Z694 u10 10),(R Z4912 u102 102),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1659,(R Z5724 u102 102),Z1659,Z1659⟩,⟨Z2700,(R Z6714 u82 82),Z2700,Z2700⟩,⟨Z3875,(R Z7631 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4184,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,Z5105,Z985,Z985⟩,⟨Z1977,Z6015,Z1977,Z1977⟩,⟨(R u127 Z3153 127),Z6924,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4500,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1301,(R (R Z5249 u84 84) u102 102),Z1301,Z1301⟩,⟨(R u44 Z2260 44),(R Z6230 u82 82),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3452,(R (R Z7191 u82 82) u94 94),Z3452,Z3452⟩⟩,⟨⟨Z512,Z4749,Z512,Z512⟩,⟨Z1452,(R Z5542 u102 102),Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z6535,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3684,Z7339,Z3684,Z3684⟩⟩,⟨⟨(R u79 Z742 79),Z4956,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1753 106),Z5767,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2926 49),(R Z6752 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3998,(R Z7688 u94 94),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4248 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1072 u86 86),Z5144,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6056,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3203,Z6972,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z334 79),Z4550,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,(R Z5276 u84 84),Z1369,Z1369⟩,⟨Z2339,Z6292,Z2339,Z2339⟩,⟨Z3505,(R Z7229 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u44 Z574 44),Z4816,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u22 Z1505 22),Z5579,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2537 113),Z6579,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3742,Z7394,Z3742,Z3742⟩⟩,⟨⟨(R u15 Z762 15),Z4985,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1813,(R Z5805 u102 102),Z1813,Z1813⟩,⟨(R Z2989 u42 42),Z6781,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z4046,(R Z7711 u94 94),Z4046,Z4046⟩⟩⟩,⟨⟨⟨Z158,Z4366,Z158,Z158⟩,⟨(R Z1154 u24 24),Z5166,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,(R Z6170 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3258 127),Z6997,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4608 u102 102),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1399,(R Z5306 u84 84),Z1399,Z1399⟩,⟨Z2368,(R Z6444 u118 118),Z2368,Z2368⟩,⟨Z3577,(R Z7249 u82 82),Z3577,Z3577⟩⟩,⟨⟨Z643,(R Z4870 u102 102),Z643,Z643⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5671,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,Z6628,Z2594,Z2594⟩,⟨Z3797,Z7577,Z3797,Z3797⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5020,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1848,Z5859,Z1848,Z1848⟩,⟨Z3018,(R (R Z6836 u94 94) u116 116),Z3018,Z3018⟩,⟨(R Z4088 u102 102),(R (R Z7766 u116 116) u118 118),(R Z4088 u102 102),(R Z4088 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R Z5059 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,Z5990,Z1923,Z1923⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z6908 u82 82),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z207 1),Z4456,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1283,(R Z5227 u84 84),Z1283,Z1283⟩,⟨(R Z2236 u108 108),(R Z6210 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3357,(R Z7173 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z4718,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨Z1427,Z5521,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6500 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3641,(R (R Z7291 u82 82) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u74 Z702 74),(R Z4922 u84 84),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5748,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2717 49),Z6719,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3881,(R Z7639 u94 94),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4198 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z995 u24 24),Z5111,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1999 u40 40),(R Z6022 u118 118),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3164 127),Z6934,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4512,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1313 u10 10),(R (R Z5259 u84 84) u102 102),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u44 (R Z2264 u42 42) 44),Z6244,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3458,(R (R Z7199 u82 82) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z531 15),Z4758,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,Z5547,Z1491,Z1491⟩,⟨(R u49 Z2524 49),Z6547,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3699,(R Z7349 u94 94),Z3699,Z3699⟩⟩,⟨⟨(R u79 Z746 79),Z4968,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1783,Z5778,Z1783,Z1783⟩,⟨(R u113 Z2947 113),(R Z6756 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z4008,(R (R Z7694 u94 94) u116 116),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4318,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1082 22),Z5149,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6067,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z3226 u94 94) u128 128),(R Z6980 u118 118),(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨(R u79 Z343 79),Z4560,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1376,(R (R Z5281 u84 84) u102 102),Z1376,Z1376⟩,⟨Z2345,Z6316,Z2345,Z2345⟩,⟨Z3536,(R (R Z7235 u82 82) u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u74 Z593 74),Z4828,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u22 Z1509 22),Z5598,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2542 49),(R Z6591 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3758,(R Z7432 u118 118),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z766 15),(R Z4993 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1818,(R Z5810 u102 102),Z1818,Z1818⟩,⟨(R u106 Z2994 106),Z6808,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨(R Z4054 u84 84),(R (R (R Z7730 u94 94) u116 116) u118 118),(R Z4054 u84 84),(R Z4054 u84 84)⟩⟩⟩,⟨⟨⟨Z163,Z4380,Z163,Z163⟩,⟨(R u120 (R u88 Z1217 88) 120),Z5181,(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R u106 Z2170 106),(R Z6182 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3265 63),Z7001,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4630,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1403,Z5421,Z1403,Z1403⟩,⟨Z2377,Z6456,Z2377,Z2377⟩,⟨Z3593,(R (R Z7255 u82 82) u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z648 79),(R Z4875 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5708 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6668 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3830,(R (R Z7585 u94 94) u116 116),Z3830,Z3830⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5025 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z5868,Z1871,Z1871⟩,⟨(R u127 Z3049 127),(R Z6846 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z4104,(R Z7806 u118 118),Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4155 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z5067 u84 84),Z969,Z969⟩,⟨Z1932,Z5996,Z1932,Z1932⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R Z6914 u82 82) u116 116),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z4470,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1288,(R Z5233 u84 84),Z1288,Z1288⟩,⟨Z2241,(R Z6219 u82 82),Z2241,Z2241⟩,⟨Z3394,(R Z7178 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u74 Z497 74),(R Z4734 u84 84),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1436,Z5532,Z1436,Z1436⟩,⟨(R u44 Z2466 44),(R Z6519 u94 94),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3647,Z7320,Z3647,Z3647⟩⟩,⟨⟨(R u74 Z715 74),(R Z4927 u84 84),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5755 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),Z6723,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3915,Z7644,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4214 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1027 22),(R Z5118 u102 102),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u104 Z2007 104),(R Z6035 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3177,Z6940,Z3177,Z3177⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4522,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u74 Z1324 74),(R Z5266 u84 84),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2304,Z6255,Z2304,Z2304⟩,⟨Z3465,(R Z7217 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z545 79),(R Z4773 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1495 u94 94),(R Z5555 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2528 113),(R Z6558 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3725,Z7353,Z3725,Z3725⟩⟩,⟨⟨(R u79 Z750 79),Z4973,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1789,Z5784,Z1789,Z1789⟩,⟨(R u113 Z2956 113),(R Z6763 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4016 u102 102),(R Z7701 u94 94),(R Z4016 u102 102),(R Z4016 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4336 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1086 22),Z5155,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2105 u42 42),Z6079,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3234 63),(R Z6986 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z353,Z4576,Z353,Z353⟩,⟨Z1390,(R Z5288 u84 84),Z1390,Z1390⟩,⟨Z2351,(R Z6408 u94 94),Z2351,Z2351⟩,⟨Z3553,(R (R Z7239 u82 82) u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u74 Z603 74),Z4855,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1513,Z5615,Z1513,Z1513⟩,⟨(R u49 Z2546 49),Z6600,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3763,(R (R Z7442 u94 94) u118 118),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z788 79),Z5008,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u44 Z1826 44),Z5824,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z3004,Z6819,Z3004,Z3004⟩,⟨Z4068,(R Z7739 u118 118),Z4068,Z4068⟩⟩⟩,⟨⟨⟨Z174,Z4400,Z174,Z174⟩,⟨Z1235,Z5188,Z1235,Z1235⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6187 u82 82),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u63 Z3271 63),(R Z7007 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4642,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1407,(R Z5455 u102 102),Z1407,Z1407⟩,⟨Z2384,Z6470,Z2384,Z2384⟩,⟨Z3614,(R (R Z7262 u82 82) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z659 79),Z4892,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,Z5713,Z1606,Z1606⟩,⟨Z2656,(R Z6695 u118 118),Z2656,Z2656⟩,⟨Z3848,Z7601,Z3848,Z3848⟩⟩,⟨⟨(R u22 Z881 22),Z5032,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1892,Z5955,Z1892,Z1892⟩,⟨(R u127 Z3057 127),(R Z6860 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4120,(R Z7817 u118 118),Z4120,Z4120⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26454 ok26454)
