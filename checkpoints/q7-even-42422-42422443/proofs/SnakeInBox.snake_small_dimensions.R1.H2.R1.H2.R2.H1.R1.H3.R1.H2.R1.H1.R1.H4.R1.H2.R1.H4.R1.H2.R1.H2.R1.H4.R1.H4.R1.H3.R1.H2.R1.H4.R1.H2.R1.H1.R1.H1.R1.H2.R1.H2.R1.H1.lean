import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s37072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 97867675353126) (lf 57349)) (node (lf 270359) (lf 981902379597906006) (lf 270359) (lf 270359)) (node (lf 47834058006599) (lf 963875879145439272) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 1004410478975811604) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187370119) (lf 3318163) (lf 134153975529546) (lf 110511187370119)) (node (lf 31338833174537) (lf 9150593946049359642640) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458688525) (lf 7600923348458071916596) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880275) (lf 1044928579018416170) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 878287699444989976) (lf 7453376426261984362564) (lf 9731940489)) (node (lf 64325255864341) (lf 8043645190834743672856) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151174) (lf 1116994970222952506) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315186360) (lf 7453115184498247565320) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 48932092846101) (lf 1008901984982138926) (lf 48932092846101) (lf 48932092846101)) (node (lf 9150449853405433594008) (lf 9150422815860589019164) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1826911) (lf 9150566962934502342742) (lf 1826911) (lf 1826911)) (node (lf 17249018049) (lf 765688906493804556) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335435) (lf 3547567) (lf 127554758180906) (lf 1335435)) (node (lf 1269903) (lf 6862873421732043227152) (lf 1269903) (lf 1269903)) (node (lf 8486466157489772093634) (lf 963883575726948392) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108541542600) (lf 11409285162) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13624270987) (lf 3441009) (lf 828753596807315494) (lf 13624270987)) (node (lf 1053944578863022218) (lf 810731499300388888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16040714443) (lf 1116991671688069172) (lf 16040714443) (lf 16040714443)) (node (lf 16712114405) (lf 909834883244310596) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 963877532842246168) (lf 8707773038774536716358) (lf 14161191059)) (node (lf 101717107957927) (lf 1116976278525280280) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 9150512907644345892928) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846332141) (lf 115457848393736) (lf 16846332141) (lf 16846332141))) (node (node (lf 6789122479188201341064) (lf 107214598144054) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126004372998013082) (lf 963856087936237596) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101304993) (lf 14966390792) (lf 15101304993) (lf 15101304993)) (node (lf 3375377) (lf 1098955282677465100) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3260747) (lf 12348751928) (lf 13221601413)) (node (lf 6509830161) (lf 1008885487810969616) (lf 6509830161) (lf 6509830161)) (node (lf 13490512069) (lf 8264952088618760306734) (lf 13490512069) (lf 13490512069)) (node (lf 15772246187) (lf 14093639762) (lf 15772246187) (lf 15772246187))) (node (node (lf 85771571798154) (lf 3506553) (lf 8707773031077955321912) (lf 85771571798154)) (node (lf 11745452175) (lf 7895990173451506008088) (lf 11745452175) (lf 11745452175)) (node (lf 63228026216531) (lf 864791189114060854) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130775) (lf 1062972120894373958) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626131) (lf 85767007526940) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813353) (lf 783712100156768284) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357895706) (lf 8043708267617806041160) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 1062924286098374664) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 107215269232704) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 9150593952646429409308) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 666609717040283660) (lf 1892547) (lf 1892547)) (node (lf 3522841) (lf 8707809035685718540300) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 115461874925636) (lf 7305658333200028598407)) (node (lf 1400995) (lf 900799095412162576) (lf 1400995) (lf 1400995)) (node (lf 99739700883462732043010058) (lf 1008901981559586862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1076488969238724782) (lf 122606687060006) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 13892706443) (lf 878307490117713936) (lf 1098987168514752572) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 819738700165857304) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443400341) (lf 927841586313281590) (lf 16443400341) (lf 16443400341)) (node (lf 113643749955258445950943288) (lf 1062972121699680338) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838921751) (lf 109964249595944) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023593) (lf 7084360458003596869660) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398229021) (lf 1117010363385823308) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023663) (lf 666609716570521612) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663780156267462668) (lf 113260637044812) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 981883680853491752) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 945832893937762316) (lf 16443580645) (lf 16443580645)) (node (lf 3424553) (lf 9932832788) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 548869) (lf 3506487) (lf 111061815083046) (lf 548869)) (node (lf 221207) (lf 1008926176385433690) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 109956263641128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 1004413777510744084) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 684626317392527492) (lf 3473761) (lf 14764703832) (lf 684626317392527492)) (node (lf 1333122668064743462) (lf 6641530511643681980440) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 59928551661581) (lf 864790092018352180) (lf 59928551661581) (lf 59928551661581)) (node (lf 16309182643) (lf 1099000916571226162) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187977) (lf 878301993096364056) (lf 909834882774548548) (lf 1187977)) (node (lf 134702591025331) (lf 900803493458673688) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038389123694614) (lf 900825483691229248) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8255332411) (lf 81372987424776) (lf 8255332411) (lf 8255332411))) (node (node (lf 84628054144109948558278664) (lf 1116999921649516590) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1531963) (lf 8043645193033766928412) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 1008926170815397978) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 828739303156154380) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 107764085456946) (lf 7158066364012550996100)) (node (lf 1564823) (lf 8264825971336519286800) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 981902372551442472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 12819300408) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 1062942977796046890) (lf 7453250302387237781643)) (node (lf 7315218445) (lf 900803493189976088) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092016033906830) (lf 9150512901047276126260) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641205941) (lf 122608700555332) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161240211) (lf 107212585173016) (lf 1044946171204403274) (lf 14161240211)) (node (lf 135802102669479) (lf 927825093638864920) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287234073) (lf 981890279399964736) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248985309) (lf 134149546344456) (lf 17248985309) (lf 17248985309))) (node (node (lf 828750302635278472) (lf 1116999922186387510) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124085) (lf 1116978477548535836) (lf 4094124085) (lf 4094124085)) (node (lf 942181) (lf 1004410478170505224) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 882782498684698636) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3490125) (lf 134152767569976) (lf 2617319431)) (node (lf 12953329821) (lf 7379508356586416799760) (lf 12953329821) (lf 12953329821)) (node (lf 13490512009) (lf 819750797209681966) (lf 13490512009) (lf 13490512009)) (node (lf 15906717924) (lf 1826904) (lf 15906717924) (lf 15906717924))) (node (node (lf 1140973579) (lf 3309947) (lf 9003074058645175894072) (lf 1140973579)) (node (lf 16040452239) (lf 6715425574329711493144) (lf 16040452239) (lf 16040452239)) (node (lf 12470512451469747699730) (lf 9150449851752004452406) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781975) (lf 111057050468426) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537345173) (lf 963877533110681628) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558553) (lf 864776894657396764) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139083) (lf 8265123239698251857992) (lf 138003542139083) (lf 138003542139083)) (node (lf 909407) (lf 891787498916200456) (lf 909407) (lf 909407))) (node (node (lf 8043618171440365453450) (lf 1008911880586788928) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806208975238779568160) (lf 95662612267048) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925283) (lf 1004393985764278284) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 1098955282677694476) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541129293829) (lf 3490135) (lf 129755526299716) (lf 22541129293829)) (node (lf 56628003282983) (lf 963849490866470928) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314800843) (lf 7379517383576880857140) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723052) (lf 1004418176765280294) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7600842263877932630150) (lf 963849490866135056) (lf 1044946171204288572) (lf 7600842263877932630150)) (node (lf 8929061901273753084066) (lf 8264961083723387158552) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443285653) (lf 1008906379606097974) (lf 16443285653) (lf 16443285653)) (node (lf 113643749955257345633878072) (lf 122610311200856) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429659287) (lf 123158389325864) (lf 14429659287) (lf 14429659287)) (node (lf 106115288719541) (lf 8043591149838238384156) (lf 106115288719541) (lf 106115288719541)) (node (lf 1567305453124927516) (lf 123152819290188) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1958079) (lf 101164465455116) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230797) (lf 123156241842252) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 864791188308672552) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 990868890211549196) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 6789203541226405904404) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 127554489745446) (lf 1138821)) (node (lf 778255) (lf 123158389456992) (lf 778255) (lf 778255)) (node (lf 127007486189767) (lf 109958679560232) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129453998121) (lf 122605479329812) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900803498022609028) (lf 3162467) (lf 127558113624156) (lf 900803498022609028)) (node (lf 3959808043) (lf 702645109854011416) (lf 3959808043) (lf 3959808043)) (node (lf 12249124504285601103884) (lf 8043681235024925491252) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1675405039932162148) (lf 122607895248952) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 5570207763) (lf 900803493189935128) (lf 8707809066472044118084) (lf 5570207763)) (node (lf 134152768102578) (lf 8265042148516679974936) (lf 134152768102578) (lf 134152768102578)) (node (lf 1108007568553951430) (lf 9150485886046581620800) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 91268592222216) (lf 2056427) (lf 2056427))) (node (node (lf 84628054252200188107194376) (lf 107214463926324) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 94905178124558541550600218) (lf 900805692481929244) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 1826879) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 9002839847275296391180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 127555295051826) (lf 4630585349)) (node (lf 2214830105) (lf 6641530507245635469328) (lf 2214830105) (lf 2214830105)) (node (lf 40136939708425) (lf 1008926169741606952) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 1826876) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143965709) (lf 3277173) (lf 990893079265771576) (lf 42333143965709)) (node (lf 164933992267788) (lf 981868287690604568) (lf 164933992267788) (lf 164933992267788)) (node (lf 15101141137) (lf 9150548929844295155764) (lf 15101141137) (lf 15101141137)) (node (lf 2007221) (lf 1062972120760156228) (lf 2007221) (lf 2007221))) (node (node (lf 29139004497941) (lf 783715955829489692) (lf 8707908148962381332554) (lf 29139004497941)) (node (lf 135801968320663) (lf 963853890657894424) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438467608) (lf 1116998268758130752) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140754267570412) (lf 828737104132898824) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 6107144219) (lf 102265520750650) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977629) (lf 8043744272225569259548) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 945830694914506760) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195157) (lf 7453376395475658784780) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 14093533244) (lf 10134560903)) (node (lf 15100813465) (lf 8043591143241168617488) (lf 15100813465) (lf 15100813465)) (node (lf 15638012041) (lf 8265042160611307880494) (lf 15638012041) (lf 15638012041)) (node (lf 7584211023) (lf 15570108511) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723147) (lf 3408255) (lf 107758045659196) (lf 5301723147)) (node (lf 1573038) (lf 7600869289869380583448) (lf 1573038) (lf 1573038)) (node (lf 14430134419) (lf 900819988549009462) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 1062960569982378058) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 1116982328255512604) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136281) (lf 963856087935942684) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675210) (lf 1117002666804641864) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 1044909887320686600) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 1116999922857476160) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705568800) (lf 1116988373152940072) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 76972189777932) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 91269397528596) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133852274697) (lf 3277145) (lf 13288276038) (lf 40133852274697)) (node (lf 88859811084653856798556166) (lf 7896134284241535614992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 819754095744565300) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 1004423674323501094) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971784716) (lf 1008885487810928656) (lf 1098993765584617532) (lf 1224996691971784716)) (node (lf 1482805) (lf 7896044216647034552344) (lf 1482805) (lf 1482805)) (node (lf 134154513055892) (lf 864793388137316410) (lf 134154513055892) (lf 134154513055892)) (node (lf 141303956283625) (lf 129757338239064) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 810743601377476654) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184567) (lf 819740899189112860) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890977949) (lf 8265105228598277226574) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034753) (lf 111060070252556) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506572181645) (lf 136347495530531) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 1008906378532012072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1062972117002059788) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 1062930883168141332) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 11408998442) (lf 1138823)) (node (lf 1319055) (lf 5756068777307456864272) (lf 1319055) (lf 1319055)) (node (lf 127007083520135) (lf 119852807847976) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835915977) (lf 1062930883168428052) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403029131) (lf 3211625) (lf 134155988795496) (lf 10403029131)) (node (lf 129204361715851) (lf 8264843990133075312664) (lf 129204361715851) (lf 129204361715851)) (node (lf 12322848423038629232654) (lf 963869282075770932) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1675405039932047412) (lf 14965997628) (lf 1675405039932047412) (lf 1675405039932047412))) (node (node (lf 82814444134824463330082835) (lf 107212584878104) (lf 8560280149878373056580) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 963853888912982040) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1008911876090331200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 9127297032) (lf 16846315707) (lf 16846315707))) (node (node (lf 88520954912905) (lf 1116991671687995444) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001260044443) (lf 8265042150715703230492) (lf 138001260044443) (lf 138001260044443)) (node (lf 106390194929471084095537184) (lf 1004379691844468744) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3211529) (lf 945832893065166860) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 107764488110136) (lf 9463472261)) (node (lf 2214797329) (lf 810727101253877776) (lf 2214797329) (lf 2214797329)) (node (lf 57730333745221) (lf 1117015860944044072) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943819) (lf 13288333382) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 3375481) (lf 7453367412465659838520) (lf 86321394720901)) (node (lf 11142328850567594852390) (lf 6641611576436974796824) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15034073232) (lf 9150593965840568942644) (lf 15034073232) (lf 15034073232)) (node (lf 8121147447) (lf 108858027212870) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836931262867980292) (lf 837759151358033948) (lf 1062977062656868440) (lf 10182836931262867980292)) (node (lf 9076653869361651826838) (lf 9150566928849641881624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626206978131) (lf 1008916274136842312) (lf 67626206978131) (lf 67626206978131)) (node (lf 140753864851676) (lf 882780298319200264) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 10537361547) (lf 1116994973108994106) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 8265123215508996046876) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 990866691188293640) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 909804096448970764) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3195219) (lf 15838576700) (lf 13355835527)) (node (lf 319523) (lf 7896026197850478526480) (lf 319523) (lf 319523)) (node (lf 50032947060747) (lf 9150512897748741242926) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040943791) (lf 15839518828) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 734172510832263184) (lf 1098986069003108412) (lf 9731956871)) (node (lf 1466419) (lf 810731503327019032) (lf 1466419) (lf 1466419)) (node (lf 16443482323) (lf 1008906378532192310) (lf 16443482323) (lf 16443482323)) (node (lf 66528306077753) (lf 990907373118521426) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237015) (lf 102265520603176) (lf 1237015) (lf 1237015)) (node (lf 31339638497305) (lf 1116978477548240924) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956382669815962) (lf 1117005965339246668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 81373255860236) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 1008916278633300040) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1597507) (lf 900818886352863272) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 891789698409218060) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 9932603412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605864921497911300) (lf 3490139) (lf 13556711498) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 9150548910053085855760) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688581) (lf 837768494254080052) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577896691) (lf 909820589593149482) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956877) (lf 107212048302096) (lf 1062970465587003452) (lf 9731956877)) (node (lf 64325524299827) (lf 7379562404179991855128) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106587207) (lf 9150449853951027707962) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284712) (lf 1062977062656868447) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 48929945346069) (lf 878307492130979886) (lf 48929945346069) (lf 48929945346069)) (node (lf 136901614280857) (lf 837755297698627612) (lf 136901614280857) (lf 136901614280857)) (node (lf 1843421) (lf 9150593980134220103758) (lf 1843421) (lf 1843421)) (node (lf 2105593) (lf 127552744914956) (lf 2105593) (lf 2105593))) (node (node (lf 990879889489084556) (lf 1008919577168183374) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13490495621) (lf 1008908577555300392) (lf 13490495621) (lf 13490495621)) (node (lf 15638257831) (lf 747678908379611156) (lf 15638257831) (lf 15638257831)) (node (lf 3506479) (lf 1098959680724205588) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 101166210285606) (lf 90117)) (node (lf 270351) (lf 1008923977362178134) (lf 270351) (lf 270351)) (node (lf 47834057990151) (lf 1008911876090232872) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 891794096455729172) (lf 15503777959) (lf 15503777959))) (node (node (lf 84122371432581) (lf 3375457) (lf 14093582418) (lf 84122371432581)) (node (lf 57728185999399) (lf 1116971880479064080) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710733) (lf 7896071253637961613364) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 882803389875388466) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715085) (lf 783715955561054232) (lf 891820484265033796) (lf 10805715085)) (node (lf 64325524299797) (lf 8265006119719660945432) (lf 64325524299797) (lf 64325524299797)) (node (lf 103366625961301253300994070) (lf 8265105217603160948794) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410180968632) (lf 630578720528236552) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 48930482233353) (lf 1008913530592428078) (lf 48930482233353) (lf 48930482233353)) (node (lf 1116994424628740248) (lf 7379562406379015110684) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 794719) (lf 1008923971792142422) (lf 794719) (lf 794719)) (node (lf 17248821441) (lf 828739301277106188) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3178821) (lf 129753781469226) (lf 1597579)) (node (lf 1564827) (lf 684626313297985552) (lf 1564827) (lf 1564827)) (node (lf 7896134315035445444742) (lf 1008919572671741992) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425608) (lf 14966669354) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476885643) (lf 3457393) (lf 8707691956389057855526) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 819738698689347608) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893197967) (lf 7896134304032744914996) (lf 13893197967) (lf 13893197967)) (node (lf 2040053) (lf 1004413780731969604) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 981891931351760920) (lf 1044943972181147718) (lf 12013723795)) (node (lf 101717107957911) (lf 7896134288639582126104) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106505241) (lf 8265105220901695832128) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846332125) (lf 9127526408) (lf 16846332125) (lf 16846332125))) (node (node (lf 720660063086346376) (lf 963877534855512118) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738222026805) (lf 981870486714155036) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564941984) (lf 1004393985495842824) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440913) (lf 7305793435686459179020) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 120958627840056) (lf 13221666949)) (node (lf 6510092321) (lf 79172353720336) (lf 6510092321) (lf 6510092321)) (node (lf 128106595147973) (lf 9150395804158429397038) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 14966997074) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 85771370446980) (lf 3539321) (lf 1044936275599753272) (lf 85771370446980)) (node (lf 16040452267) (lf 8264925054926368129048) (lf 16040452267) (lf 16040452267)) (node (lf 63228026183699) (lf 7896071254737473241142) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130743) (lf 1099000917913403462) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 89620667269148) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813337) (lf 810733698323644444) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733439179) (lf 8043744296414825070664) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 7453367386077380771848) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 927848738507571264) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 1116978477548830748) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 1004384090159480844) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 990868890010189836) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3408215) (lf 13154058308) (lf 1122313)) (node (lf 1466531) (lf 7896107262643771342864) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 9150593962542034059310) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577380161132323242088) (lf 882796792805621798) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 89619861962768) (lf 945866977925742652) (lf 11745222791)) (node (lf 102816619602099) (lf 7600878297068635340824) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443482309) (lf 963870383332311094) (lf 16443482309) (lf 16443482309)) (node (lf 113643749955258445950812216) (lf 1098993765584617535) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10268893331) (lf 10939367464) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023577) (lf 810733699934355484) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555702301) (lf 1008926169741606988) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023647) (lf 8707529812508821061644) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736230924) (lf 113262784528460) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 1008905279020367912) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1004418175020449804) (lf 15638241477) (lf 15638241477)) (node (lf 3457321) (lf 127553281785876) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 115459861659686) (lf 155655)) (node (lf 221199) (lf 119857707090010) (lf 221199) (lf 221199)) (node (lf 98531217821732469624815622) (lf 963880277192015912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 945837291984273428) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379382255801213173892) (lf 3490145) (lf 15570108504) (lf 7379382255801213173892)) (node (lf 10920940896786378440712) (lf 6715317487938654404632) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59929625468941) (lf 9150449850652492824628) (lf 59929625468941) (lf 59929625468941)) (node (lf 2007157) (lf 882806688410271800) (lf 2007157) (lf 2007157))) (node (node (lf 1319057) (lf 837759151089598488) (lf 8117477227315245695044) (lf 1319057)) (node (lf 134702322573461) (lf 7600959361861928157208) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 7896107289032050409536) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 8559955857719852957704) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252200188107210772) (lf 837768497676632116) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064487979) (lf 8265006121918684200988) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 9150593986731289870426) (lf 1843423) (lf 1843423)) (node (lf 3260675) (lf 8117396131735627300876) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3293509) (lf 111062620389426) (lf 1089541)) (node (lf 1826967) (lf 684626315713904656) (lf 1826967) (lf 1826967)) (node (lf 1646665) (lf 1008923970718318632) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 12348809272) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 3424627) (lf 882806686598266936) (lf 1155085)) (node (lf 7315365901) (lf 83567984312344) (lf 7315365901) (lf 7315365901)) (node (lf 15101190345) (lf 8043744285419708792884) (lf 15101190345) (lf 15101190345)) (node (lf 16712114357) (lf 990899676537126980) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161436819) (lf 1116982327987077144) (lf 1062960569982320714) (lf 14161436819)) (node (lf 135802102669463) (lf 9150512885654113337368) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769369) (lf 9150566950839874437184) (lf 66526963769369) (lf 66526963769369)) (node (lf 17248919773) (lf 8560054936911655288840) (lf 17248919773) (lf 17248919773))) (node (node (lf 828750302635262088) (lf 864793393975787578) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33539064504349) (lf 8043708243428550230044) (lf 33539064504349) (lf 33539064504349)) (node (lf 942183) (lf 891787499385962504) (lf 942183) (lf 942183)) (node (lf 3391763) (lf 8117450174931155845132) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 13153894460) (lf 4764803079)) (node (lf 15100813469) (lf 810727102864588816) (lf 15100813469) (lf 15100813469)) (node (lf 128106595147913) (lf 8264979110216524578862) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 14764728412) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 3416479) (lf 891820483057057852) (lf 1140973575)) (node (lf 131403384971431) (lf 7084360455804573614104) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470512453668770955282) (lf 900819986133090358) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781943) (lf 122609103208522) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876933) (lf 1008895937198424092) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023607) (lf 900805692213231644) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 9150566955237920948296) (lf 121510733373595) (lf 121510733373595)) (node (lf 909375) (lf 8117477194329896861704) (lf 909375) (lf 909375))) (node (node (lf 1286173) (lf 1008913531800387648) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601592) (lf 927837185984806952) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990851) (lf 765688908842614796) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 8560280119092047478796) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133315338245) (lf 3539287) (lf 134153572876356) (lf 40133315338245)) (node (lf 30239321546759) (lf 981863889644388368) (lf 30239321546759) (lf 30239321546759)) (node (lf 120410416439435) (lf 819754093328646196) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723048) (lf 91265841168422) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1187857) (lf 963849490866397200) (lf 1062960569982206012) (lf 1187857)) (node (lf 8929043885775664726162) (lf 819738702581776408) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134155184259268) (lf 9150593966940080570422) (lf 134155184259268) (lf 134155184259268)) (node (lf 136905775554793) (lf 127550328864831) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 10939662376) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974297) (lf 8264952078723155656732) (lf 101717107974297) (lf 101717107974297)) (node (lf 1567303803656044572) (lf 1117015860944044108) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 9445859000902036996286) (lf 9395732492) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88521223348365) (lf 123158389325900) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 900819985864507432) (lf 1613893) (lf 1613893)) (node (lf 1099008067021611204) (lf 1004423672578670604) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3391789) (lf 828743699323617300) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 129753513033766) (lf 1204357)) (node (lf 86441664369572614215221262) (lf 1117015863829921888) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113812943986823) (lf 1117002666804314152) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500509225) (lf 990873288258060308) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5033271307) (lf 3195235) (lf 129757136912476) (lf 5033271307)) (node (lf 90068884532267569981440010) (lf 7600761203478323494936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 8265042163909842763828) (lf 1695823) (lf 1695823)) (node (lf 1675405039932162100) (lf 1099000916973879352) (lf 1675405039932162100) (lf 1675405039932162100))) (node (node (lf 5570224147) (lf 900809545872900120) (lf 990899676335767620) (lf 5570224147)) (node (lf 1098979476296319124) (lf 900803495874592792) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 999917328870719638) (lf 927847081589702720) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056411) (lf 93467615510536) (lf 2056411) (lf 2056411))) (node (node (lf 84122774184073) (lf 963877534721294388) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816351084699) (lf 7600959364060951412764) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 122609640030271) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 882782497342455820) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 129754318340146) (lf 1409392645)) (node (lf 2214830097) (lf 7379400270195359711248) (lf 2214830097) (lf 2214830097)) (node (lf 57730333745223) (lf 119854284357672) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846266603) (lf 13154902084) (lf 16846266603) (lf 16846266603))) (node (node (lf 5167521805) (lf 3309941) (lf 1044936275599523896) (lf 5167521805)) (node (lf 1351139265865924620) (lf 1008889885857480728) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 15034073288) (lf 8265123228703135580212) (lf 15034073288) (lf 15034073288)) (node (lf 16443547829) (lf 909835982755938374) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182728842672787832836) (lf 810737553593761820) (lf 1044950569250914386) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 9150548914451132366872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449987498008) (lf 927851479636213832) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 140754267570396) (lf 8560117987306438590472) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 3959644179) (lf 1008908582051905594) (lf 3959644179) (lf 3959644179)) (node (lf 4362575901) (lf 8265105201110486532124) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 1004418174752014344) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 8560181039900245147660) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 720956) (lf 11208302727)) (node (lf 12953329809) (lf 8264952072126085890064) (lf 12953329809) (lf 12953329809)) (node (lf 1044945627757707400) (lf 1008901980485681198) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 15571083368) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723143) (lf 3441023) (lf 990899676335603772) (lf 5301723143)) (node (lf 1425552) (lf 7896017195049270280216) (lf 1425552) (lf 1425552)) (node (lf 14698569875) (lf 927841584031563830) (lf 14698569875) (lf 14698569875)) (node (lf 70926621122665) (lf 1099000918181838922) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12147990677) (lf 1116999920441557020) (lf 12147990677) (lf 12147990677)) (node (lf 35737953542185) (lf 981870486713860124) (lf 35737953542185) (lf 35737953542185)) (node (lf 8191345281055680184474) (lf 963883575726948428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 8707908112678497615880) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 109964249628744) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526433) (lf 819754091852234792) (lf 12953526433) (lf 12953526433)) (node (lf 7315726437) (lf 122604942229516) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 93468420816916) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926016521) (lf 3342681) (lf 127556637229126) (lf 40134926016521)) (node (lf 88859811120682653817520134) (lf 8043708236831480463376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 9150404814656219037748) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 1062940778773078054) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784712) (lf 1008885487811190800) (lf 127550328864828) (lf 1224996691971784712)) (node (lf 33538930286643) (lf 8264979098121896673304) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269451923604) (lf 7600923351756606799930) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141303956283577) (lf 134155384815704) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429905047) (lf 819750800632234030) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297241) (lf 8264961085922410414108) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810651) (lf 9150548944137946316878) (lf 1810651) (lf 1810651)) (node (lf 8657969249) (lf 115458116829196) (lf 8657969249) (lf 8657969249))) (node (node (lf 720662262378037388) (lf 136350381572172) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940559313576148996) (lf 100063074762792) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 1099000914021089292) (lf 16040927463) (lf 16040927463)) (node (lf 3408175) (lf 7453367392674450538516) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 107763548586026) (lf 1204359)) (node (lf 1564833) (lf 684626310882066448) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 123151745384488) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899593) (lf 1062972117538930708) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476770955) (lf 3309929) (lf 134156257230956) (lf 11476770955)) (node (lf 837765199679471754) (lf 702645112269930520) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920488879339945998) (lf 981883680853688372) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114419) (lf 120952655151164) (lf 16712114419) (lf 16712114419))) (node (node (lf 10134659219) (lf 927848735823216664) (lf 8707854102468317904964) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 981868287690899480) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 105560633081920) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846250203) (lf 107761266884616) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715631349909) (lf 837769597188259894) (lf 101715631349909) (lf 101715631349909)) (node (lf 855786745484361882) (lf 900805694897848348) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12987084341976450695200) (lf 666607518017028104) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260681) (lf 76971720015884) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 108863999754296) (lf 10000343173)) (node (lf 4362346521) (lf 819734300642836496) (lf 4362346521) (lf 4362346521)) (node (lf 48933166948361) (lf 136347495825448) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943787) (lf 14966898758) (lf 16040943787) (lf 16040943787))) (node (node (lf 702640716170477700) (lf 3424633) (lf 882806687940509752) (lf 702640716170477700)) (node (lf 11142328850567594852366) (lf 6715398552731947221016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123159128375440) (lf 1116991671688364084) (lf 123159128375440) (lf 123159128375440)) (node (lf 7986667575) (lf 990900776048754758) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931263069331460) (lf 864780749122306076) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076653868811560468630) (lf 1008889886931681304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978123) (lf 109958679593032) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056891) (lf 891787497708158984) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 1116999922454822970) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 981870488190664732) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 1004423672310235144) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 8117477196528920117260) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3227987) (lf 16375513148) (lf 11208417415)) (node (lf 352291) (lf 8264961079325340647440) (lf 352291) (lf 352291)) (node (lf 58829979639883) (lf 8265105211006091182126) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 16375513183) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 107212047712272) (lf 909835981346619452) (lf 11745239183)) (node (lf 32439284441139) (lf 9150395792063801491480) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832787605) (lf 100063074943030) (lf 14832787605) (lf 14832787605)) (node (lf 66528305946681) (lf 1004423677276291154) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691192343) (lf 105564055535656) (lf 3691192343) (lf 3691192343)) (node (lf 66524279119913) (lf 783712102170083356) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810525) (lf 981902372551442508) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 666609714691473420) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 1008916280780783688) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 98961147199528) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1004411577950584844) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 107762072190996) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605869319544422404) (lf 3178845) (lf 120959835799626) (lf 79791760605869319544422404)) (node (lf 1035927981531652258) (lf 8265123208911926280208) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928551710789) (lf 9150422829054728552500) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 945849386612178986) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956873) (lf 1116999919636250640) (lf 1062977062656868412) (lf 9731956873)) (node (lf 64324987412501) (lf 864774696439644184) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587159) (lf 900822185156345914) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812360888) (lf 76974940848136) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 48929945346057) (lf 107214061273134) (lf 48929945346057) (lf 48929945346057)) (node (lf 136902151184537) (lf 7600896313666168111132) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101304989) (lf 1117005965339525198) (lf 15101304989) (lf 15101304989)) (node (lf 2105569) (lf 129751768203276) (lf 2105569) (lf 2105569))) (node (node (lf 990878240020267148) (lf 1008919579315667022) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369543813) (lf 1116994970222805032) (lf 15369543813) (lf 15369543813)) (node (lf 16040911047) (lf 801722103908155412) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 8707908119275567382548) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 11140562982) (lf 155653)) (node (lf 516129) (lf 117660831318102) (lf 516129) (lf 516129)) (node (lf 98531217821735768226848834) (lf 105560632983592) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 1004411578487455764) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110511187370117) (lf 3408225) (lf 127557442535506) (lf 110511187370117)) (node (lf 57727112241161) (lf 702645107438092312) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468997) (lf 8043645206227906461748) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315731) (lf 1004418177570586674) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715085) (lf 878297595049787416) (lf 8707755023276515573828) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 864774698855563288) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 1008908578629353530) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 8559919828922833928200) (lf 2056315) (lf 2056315))) (node (node (lf 48932092846089) (lf 95668451278894) (lf 48932092846089) (lf 48932092846089)) (node (lf 1116998273120780440) (lf 864776895462899740) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 778331) (lf 9150593984532266614870) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 7231952416195958210572) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3195205) (lf 101167015591986) (lf 1335443)) (node (lf 1826971) (lf 7895891089861657165840) (lf 1826971) (lf 1826971)) (node (lf 8486430125394151096454) (lf 113257214492712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355080093896) (lf 11946156082) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 13624369291) (lf 3482023) (lf 891803990382575654) (lf 13624369291)) (node (lf 4093992973) (lf 837753097467265048) (lf 4093992973) (lf 4093992973)) (node (lf 16040714439) (lf 8043708256622689763380) (lf 16040714439) (lf 16040714439)) (node (lf 16712114357) (lf 945863680263340100) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161207443) (lf 1008895936929988632) (lf 8707809069770579001418) (lf 14161207443)) (node (lf 135802102669491) (lf 8043708241229526974488) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426882073) (lf 963875880890449984) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846266589) (lf 127552476479496) (lf 16846266589) (lf 16846266589))) (node (node (lf 828750302635278484) (lf 1008906383028650038) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362575931) (lf 1008892084881031196) (lf 4362575931) (lf 4362575931)) (node (lf 843877) (lf 828737104602660872) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 7453367388276404027404) (lf 3457297) (lf 3457297)))) (node (node (node (lf 882786900221427845) (lf 3342667) (lf 127555697705016) (lf 882786900221427845)) (node (lf 10805813401) (lf 1116971880478474256) (lf 10805813401) (lf 10805813401)) (node (lf 110514274869385) (lf 7896026214343152943150) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 1564760) (lf 1941613) (lf 1941613))) (node (node (lf 85771571798148) (lf 3187075) (lf 8560280143281303289912) (lf 85771571798148)) (node (lf 11745419407) (lf 783709905562746904) (lf 11745419407) (lf 11745419407)) (node (lf 12470512453668972421186) (lf 8265006136212335362102) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880279) (lf 945866978798223434) (lf 16577880279) (lf 16577880279))) (node (node (lf 12147925139) (lf 85767007789084) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136309) (lf 819740897712603164) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003542139091) (lf 8265105225299742343240) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 882780299661443080) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 963877535526600768) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 810743593928343592) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 9396019212) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 1044912086343942156) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541129293831) (lf 3424599) (lf 120959433146436) (lf 22541129293831)) (node (lf 1368103) (lf 8043681215233716191248) (lf 1368103) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 1116988373153480750) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13577380161132323242088) (lf 1004413778718703654) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706439) (lf 107212048007184) (lf 111056580591676) (lf 13892706439)) (node (lf 100617462112403) (lf 7896026202248525037592) (lf 100617462112403) (lf 100617462112403)) (node (lf 14832672917) (lf 8265123229802647207990) (lf 14832672917) (lf 14832672917)) (node (lf 113643491687329514818043960) (lf 1099000918718709842) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10268893319) (lf 13086851112) (lf 10268893319) (lf 10268893319)) (node (lf 66524279021593) (lf 7600869292068403839004) (lf 66524279021593) (lf 66524279021593)) (node (lf 1567305453124927564) (lf 119854284357708) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 2023615) (lf 91268860657676) (lf 2023615) (lf 2023615))) (node (node (lf 86322065875085) (lf 117660831105100) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 98963563118632) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 76972190007308) (lf 16443613413) (lf 16443613413)) (node (lf 3522857) (lf 129752305074196) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 11140792358) (lf 77978150488493595035746308)) (node (lf 188431) (lf 1117012567442522202) (lf 188431) (lf 188431)) (node (lf 98531217821735768159698950) (lf 981894675969933352) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 1004418175557320724) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900799099506311300) (lf 3514795) (lf 15838576728) (lf 900799099506311300)) (node (lf 1333122668064743432) (lf 7084252369413516525592) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 12249124496039062568972) (lf 900818886621462580) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 66528306159669) (lf 909828286174543928) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1204243) (lf 878304192119652376) (lf 8560199085085080240196) (lf 1204243)) (node (lf 134702591025301) (lf 7896107267041817853976) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 8265042170506912530496) (lf 118211661586583) (lf 118211661586583)) (node (lf 13946292525157864652858) (lf 8707529810309797806088) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 84628054252196339615170568) (lf 864790095440904244) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94902964506261946789871642) (lf 864776897878818844) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827035) (lf 1117012562409291866) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 8560117989505461846028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3342661) (lf 11946098738) (lf 872488965)) (node (lf 8191210140627507527822) (lf 9150269686876188377104) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48933166964805) (lf 117655261069352) (lf 48933166964805) (lf 48933166964805)) (node (lf 8255266891) (lf 14966784056) (lf 8255266891) (lf 8255266891))) (node (node (lf 15944059559947) (lf 3178869) (lf 909828284765143096) (lf 15944059559947)) (node (lf 164930771042316) (lf 927825091356852248) (lf 164930771042316) (lf 164930771042316)) (node (lf 13893181585) (lf 8265105214304626065460) (lf 13893181585) (lf 13893181585)) (node (lf 2007269) (lf 1044942872669577284) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 1116999920173121560) (lf 8560280153176907939914) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 8043744270026546003992) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426767385) (lf 1008911877164236864) (lf 66526426767385) (lf 66526426767385)) (node (lf 16443613405) (lf 828737102253850632) (lf 16443613405) (lf 16443613405))) (node (node (lf 1269787) (lf 878307492936286266) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 8265069172313467502620) (lf 4094124061) (lf 4094124061)) (node (lf 942187) (lf 909801897895477256) (lf 942187) (lf 942187)) (node (lf 3522835) (lf 8560172032700990390284) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 13288128572) (lf 4765048839)) (node (lf 10805780625) (lf 7600869285471334072336) (lf 10805780625) (lf 10805780625)) (node (lf 15638012101) (lf 900815588086579246) (lf 15638012101) (lf 15638012101)) (node (lf 7584211051) (lf 14967079004) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154255887) (lf 3359103) (lf 909834881834975292) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 7379508360984463310872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698602707) (lf 7896107283534492270646) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 990902975072010314) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147957909) (lf 1008913529384468508) (lf 12147957909) (lf 12147957909)) (node (lf 31339772715033) (lf 85767007567900) (lf 31339772715033) (lf 31339772715033)) (node (lf 120410684874907) (lf 1008916275210747976) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 8707773004689676255240) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537051025421) (lf 105564055928896) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788228421268288241696) (lf 1008901980485435432) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1597603) (lf 828739303625916428) (lf 1597603) (lf 1597603)) (node (lf 3522845) (lf 8707854071681992327180) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666164741) (lf 3178841) (lf 111063962566726) (lf 22541666164741)) (node (lf 56628540153895) (lf 1008885487811264528) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314768011) (lf 7896026217641687826484) (lf 129207314768011) (lf 129207314768011)) (node (lf 1657395039200706664) (lf 122606687289382) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10035172900632860393480) (lf 963877532305375248) (lf 1098989367538040892) (lf 10035172900632860393480)) (node (lf 8929061900174174208146) (lf 9150404799263056248856) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 120960373522580) (lf 1116992771199991862) (lf 120960373522580) (lf 120960373522580)) (node (lf 136905775554745) (lf 127550328922200) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642899) (lf 136347495235619) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297269) (lf 810733702350274588) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305051) (lf 136347495825484) (lf 15101305051) (lf 15101305051)) (node (lf 8658034801) (lf 107761535320076) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682645) (lf 10939662412) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940561512800755778) (lf 100060658843688) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047274567) (lf 1044912086343999500) (lf 7047274567) (lf 7047274567)) (node (lf 3457325) (lf 8707691946493453205524) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 134151559610406) (lf 1335429)) (node (lf 1319067) (lf 1117015865977405536) (lf 1319067) (lf 1319067)) (node (lf 127008023060679) (lf 113254932774952) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 1004423673115541524) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5033517067) (lf 3309923) (lf 134155183489116) (lf 5033517067)) (node (lf 102816082649227) (lf 7895909108658213191704) (lf 102816082649227) (lf 102816082649227)) (node (lf 43435743043599) (lf 900818889037381684) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724918087124272316468) (lf 107758515421244) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5570256915) (lf 900827138058944536) (lf 1044942872669519940) (lf 5570256915)) (node (lf 134152566751380) (lf 9150485864056349065240) (lf 134152566751380) (lf 134152566751380)) (node (lf 1108007568553951382) (lf 963875879145537600) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056379) (lf 97865662087176) (lf 2056379) (lf 2056379))) (node (node (lf 101715094462613) (lf 1008913530995081268) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001260109995) (lf 7896107269240841109532) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695256) (lf 14965997631) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3350935) (lf 891789696731414540) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 134152364916786) (lf 4630618117)) (node (lf 4362346525) (lf 702640711807500304) (lf 4362346525) (lf 4362346525)) (node (lf 48933166964745) (lf 1117012562409111592) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 13154115652) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167620109) (lf 3342709) (lf 1062950674377441336) (lf 5167620109)) (node (lf 164933992415244) (lf 83570400231448) (lf 164933992415244) (lf 164933992415244)) (node (lf 123159128375440) (lf 9150566944242804670516) (lf 123159128375440) (lf 123159128375440)) (node (lf 2023543) (lf 1004413780866187334) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331474) (lf 878300893853155356) (lf 1044956066809086040) (lf 10182836931263069331474)) (node (lf 9076653869361651925158) (lf 8265123213309972791320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900403601495359512) (lf 963880277192048712) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 140754267504860) (lf 8707691939896383438856) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 6107389979) (lf 1008913531397734458) (lf 6107389979) (lf 6107389979)) (node (lf 4094074909) (lf 963856089681149980) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 74773166751752) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 8707754992490189996044) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 14764703804) (lf 13355786375)) (node (lf 15100813457) (lf 810727105280507920) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 1116988373153185838) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 15839256684) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 3539327) (lf 1044942872669356092) (lf 5301985295)) (node (lf 12886327440) (lf 8043591147639215128600) (lf 12886327440) (lf 12886327440)) (node (lf 8929206034056095482002) (lf 963870381587398710) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621122649) (lf 115455096979538) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12147925125) (lf 95668450738216) (lf 12147925125) (lf 12147925125)) (node (lf 35737953542169) (lf 1008892084880736284) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029675162) (lf 981897974504865868) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 9003056017858387312648) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569877) (lf 963880284506996808) (lf 51131384569877) (lf 51131384569877)) (node (lf 17248559289) (lf 837768490630152232) (lf 17248559289) (lf 17248559289)) (node (lf 7852597349) (lf 882782499154460684) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 97866467393556) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926082057) (lf 3359067) (lf 134153707094086) (lf 40134926082057)) (node (lf 100617059360903) (lf 8043744265628499492880) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173196812426) (lf 7084387492795500675124) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7718199347) (lf 1099000915765919782) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971768328) (lf 1008913528579162128) (lf 129749620555836) (lf 1224996691971768328)) (node (lf 64325255864371) (lf 837753101091291160) (lf 64325255864371) (lf 64325255864371)) (node (lf 134155184144532) (lf 8265006138411358617658) (lf 134155184144532) (lf 134155184144532)) (node (lf 136905641238713) (lf 1044956066809110620) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7896026202252887867526) (lf 837765199141748782) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288703129) (lf 7084387479601361141788) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832853149) (lf 8265123242996786741326) (lf 14832853149) (lf 14832853149)) (node (lf 8657969217) (lf 9395961868) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117288054694580748428) (lf 136352529055820) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940561512599404548) (lf 1116992771199516712) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 9932890132) (lf 16577798375) (lf 16577798375)) (node (lf 3440943) (lf 8707745989688981749780) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 11409227818) (lf 1597575)) (node (lf 1826977) (lf 6641512492847125954576) (lf 1826977) (lf 1826977)) (node (lf 118211393151111) (lf 7516815400) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117020816129425608) (lf 1099000914557960212) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624254603) (lf 3285391) (lf 6789167522324991524902) (lf 13624254603)) (node (lf 1053944579064422562) (lf 9150287705672744402968) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322920488879339913230) (lf 1008905279020564532) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905641320629) (lf 134155384815676) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10403094675) (lf 963853888912646168) (lf 8707908145663846449220) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1008889885857775640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 1116998268757835840) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250171) (lf 108860778528776) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715094446217) (lf 878307492667850806) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004372998078634) (lf 9150485866255372320796) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12987084341976450662432) (lf 1004384089891045384) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3293449) (lf 990868890009960460) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 111063023042616) (lf 13221568645)) (node (lf 6509830169) (lf 79169937801232) (lf 6509830169) (lf 6509830169)) (node (lf 57729259970569) (lf 810743595539005486) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 13556768842) (lf 16846250187) (lf 16846250187))) (node (node (lf 702640716170477700) (lf 3449251) (lf 8117450199120411656248) (lf 702640716170477700)) (node (lf 11142328850567594819598) (lf 783709903146827800) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15034024080) (lf 8264979114614571089974) (lf 15034024080) (lf 15034024080)) (node (lf 16712130803) (lf 1044943972181205062) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321931657363) (lf 878307490923020316) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 9150593950447406153752) (lf 1515577) (lf 1515577)) (node (lf 104575551798932480008470554) (lf 1117002666804346952) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056887) (lf 74772696760328) (lf 1056887) (lf 1056887))) (node (node (lf 14698127515) (lf 900827140743299136) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 9150566931048665137180) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 1044909887320743944) (lf 1925351) (lf 1925351)) (node (lf 3473689) (lf 8560199054298754662412) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 108864805060676) (lf 13355901063)) (node (lf 417827) (lf 9150404794865009737744) (lf 417827) (lf 417827)) (node (lf 50033081278475) (lf 9150548926545760272430) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911023) (lf 16376389748) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 878301992559493136) (lf 1044943972181000252) (lf 13892722831)) (node (lf 30240126951443) (lf 7084369463003828371480) (lf 30240126951443) (lf 30240126951443)) (node (lf 16443400389) (lf 1116992771199696950) (lf 16443400389) (lf 16443400389)) (node (lf 66527500640313) (lf 1044950569250971730) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838675991) (lf 107215269134376) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119897) (lf 8264925057125391384604) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555817037) (lf 1008923970718318668) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056415) (lf 7231790286609372577804) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280084) (lf 1117002669690388552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 927840484519739432) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 909804096918732812) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 108861583835156) (lf 3326247) (lf 3326247)))) (node (node (node (lf 84122371432583) (lf 3244381) (lf 127556905664586) (lf 84122371432583)) (node (lf 1035923583015338118) (lf 9150566924451595370512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 7379562419573154644020) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 93464864423978) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187983) (lf 702645107102547992) (lf 1099005860212703292) (lf 1187983)) (node (lf 33538930286613) (lf 7600923333064909127704) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 9150485882748046737466) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315284664) (lf 7231754255613330292744) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 31337759285257) (lf 963877534318641198) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992472) (lf 8264979100320919928860) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101304989) (lf 8265123247394833252438) (lf 15101304989) (lf 15101304989)) (node (lf 2105537) (lf 134149814779916) (lf 2105537) (lf 2105537))) (node (node (lf 990879889489035404) (lf 113260637323342) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1026930679425286276) (lf 900825483422728232) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 828743701672427540) (lf 16040911015) (lf 16040911015)) (node (lf 3391797) (lf 9003056024455457079316) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3473719) (lf 107763280150566) (lf 286725)) (node (lf 778273) (lf 1117010368419266646) (lf 778273) (lf 778273)) (node (lf 98530627489893313900199942) (lf 1116998268757737512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 909808494965243924) (lf 1908841) (lf 1908841))) (node (node (lf 110511187435657) (lf 3440993) (lf 134154512400466) (lf 110511187435657)) (node (lf 57728185999369) (lf 6420169582758764707864) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132458639373) (lf 8265006135112823734324) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315699) (lf 97862910935090) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187981) (lf 878300893584719896) (lf 7748542345840383574084) (lf 1187981)) (node (lf 101716973740181) (lf 9150449835259330035736) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215052822) (lf 9150593969139103825978) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255332443) (lf 8707493781512778776584) (lf 8255332443) (lf 8255332443))) (node (node (lf 84626873552489231146975240) (lf 1116988376039227438) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1116998273120764056) (lf 7600923335263932383260) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 778327) (lf 1117010363386036310) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 7453313345080875483148) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3227973) (lf 11945869362) (lf 1597587)) (node (lf 1237135) (lf 8043465042451602014224) (lf 1237135) (lf 1237135)) (node (lf 8486466154191170060422) (lf 1117005965339246632) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136355080077512) (lf 14966734898) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 13624500363) (lf 3506545) (lf 91265371176998) (lf 13624500363)) (node (lf 7315365931) (lf 864774695634141208) (lf 7315365931) (lf 7315365931)) (node (lf 13893165199) (lf 8265069185507607035956) (lf 13893165199) (lf 13893165199)) (node (lf 16712114405) (lf 107758515585092) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013756563) (lf 1008913529116033048) (lf 990902974870650954) (lf 12013756563)) (node (lf 101717107859607) (lf 8265069170114444247064) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 9150548936441364922432) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248985325) (lf 129751499767816) (lf 17248985325) (lf 17248985325))) (node (node (lf 828746454143238280) (lf 1008913531129298998) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738222026781) (lf 85769423781916) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 882780300131205128) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 7748515293456293724172) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1105927) (lf 3391821) (lf 129754720993336) (lf 1105927)) (node (lf 10805813393) (lf 6641611572038928285712) (lf 10805813393) (lf 10805813393)) (node (lf 15638012103) (lf 8264961095818015064110) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 778328) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 3219847) (lf 8707854095871248138296) (lf 1171471)) (node (lf 16040452263) (lf 9150368770466037219352) (lf 16040452263) (lf 16040452263)) (node (lf 12470404365078690807826) (lf 864791191529979958) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880247) (lf 1004418179181199434) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657349) (lf 107212853313564) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558569) (lf 837755296490520604) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439131) (lf 9150548940839411433544) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 8707745983091911983112) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 981891934036115520) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 900815587817930792) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 14966423564) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 1062926485121859596) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13745036271621) (lf 3473751) (lf 127556503011396) (lf 13745036271621)) (node (lf 30239724216359) (lf 8265042144118633463824) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 7084369478396991160372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792662171752) (lf 945847187588923430) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892968591) (lf 927848735286345744) (lf 990902974870536252) (lf 13892968591)) (node (lf 6863008549520194945170) (lf 8043600154838469885976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443482261) (lf 981884781841825846) (lf 16443482261) (lf 16443482261)) (node (lf 113643749955258445145505848) (lf 120952655151192) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282175639) (lf 123156241842216) (lf 12282175639) (lf 12282175639)) (node (lf 94300641436780481642561560) (lf 7896017197248293535772) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 12839366271999406604316) (lf 1117012562409111628) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1958111) (lf 93467883945996) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230805) (lf 119859854393420) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 1116991671687872552) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 122604942458892) (lf 15906676933) (lf 15906676933)) (node (lf 3162411) (lf 134150351650836) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 120957419880486) (lf 1106053)) (node (lf 778263) (lf 123156241973344) (lf 778263) (lf 778263)) (node (lf 118211393167559) (lf 1008916274136809512) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 81370236518420) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900803498022609030) (lf 3539297) (lf 16375513176) (lf 900803498022609030)) (node (lf 1400875) (lf 7379400274593406222360) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153036) (lf 7896107282434980642868) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 66528306044981) (lf 1004413779926663224) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3422724115) (lf 878307490654584856) (lf 8707773037675025088580) (lf 3422724115)) (node (lf 101167217918100) (lf 8043681219631762702360) (lf 101167217918100) (lf 101167217918100)) (node (lf 135804116066455) (lf 900825486107148352) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 9002677715489687502856) (lf 2056435) (lf 2056435))) (node (node (lf 84628054252200188107210760) (lf 900827139937992756) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665754) (lf 9150449837458353291292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 1117015860944175200) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 8707691942095406694412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 120958225186866) (lf 1409359877)) (node (lf 1318945) (lf 702640709391581200) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 1117010363385823272) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 778300) (lf 7181262891) (lf 7181262891))) (node (node (lf 1946296333) (lf 3195253) (lf 101160975827000) (lf 1946296333)) (node (lf 164933992415274) (lf 963853888912687128) (lf 164933992415274) (lf 164933992415274)) (node (lf 15101190289) (lf 963869283820683316) (lf 15101190289) (lf 15101190289)) (node (lf 16443547829) (lf 1062957271447494724) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 89620666974236) (lf 8707854105766852788298) (lf 1220629)) (node (lf 135801968418983) (lf 8265105198911463276568) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449987498056) (lf 9150593972437638709312) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153058959936815324) (lf 7231952413996934955016) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 3959660571) (lf 900827140340645946) (lf 3959660571) (lf 3959660571)) (node (lf 4362575925) (lf 9150512887853136592924) (lf 4362575925) (lf 4362575925)) (node (lf 876579) (lf 1004413776705437704) (lf 876579) (lf 876579)) (node (lf 3178773) (lf 8707745985290935238668) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 13556596796) (lf 9597689991)) (node (lf 12953329817) (lf 7896017190651223769104) (lf 12953329817) (lf 12953329817)) (node (lf 13490495625) (lf 7896107279136445759534) (lf 13490495625) (lf 13490495625)) (node (lf 7584211047) (lf 15570821224) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 3383707) (lf 945863679390810172) (lf 5301739535)) (node (lf 12953444497) (lf 810731500911099928) (lf 12953444497) (lf 12953444497)) (node (lf 16309215443) (lf 8265042165009354391606) (lf 16309215443) (lf 16309215443)) (node (lf 9150697582724241866934) (lf 1044946171204460618) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99516339626117) (lf 89620667564060) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136297) (lf 927827290380107804) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407790235) (lf 9150593976835685220424) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105595) (lf 945830694444744712) (lf 2105595) (lf 2105595))) (node (node (lf 51129505521677) (lf 107215269527616) (lf 51129505521677) (lf 51129505521677)) (node (lf 11806492703664705601568) (lf 95665028186152) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8929278100447367282850) (lf 1004403881369075724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 8707908114877520871436) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541666230281) (lf 3211609) (lf 115462009143366) (lf 22541666230281)) (node (lf 88858040197222780681601030) (lf 1116971880478769168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053962173398212802) (lf 8264961099116549947444) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 990883183862710310) (lf 1990771) (lf 1990771))) (node (node (lf 1224988445433233416) (lf 981891930814890000) (lf 1062964968028782652) (lf 1224988445433233416)) (node (lf 8929061901273685835922) (lf 837753098675372056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134155184259220) (lf 7379562422871689527354) (lf 134155184259220) (lf 134155184259220)) (node (lf 136905775456441) (lf 129749620613208) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159239) (lf 136352529055784) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719513) (lf 9150395794262824747036) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305051) (lf 8043744299713359953998) (lf 15101305051) (lf 15101305051)) (node (lf 8658034785) (lf 108861046964236) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506840682637) (lf 13087146060) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953832472922519257092) (lf 963870381587218472) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047274535) (lf 1062926485121916940) (lf 7047274535) (lf 7047274535)) (node (lf 3522861) (lf 891794094777925652) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 101166478721066) (lf 1597573)) (node (lf 1319063) (lf 136352529055856) (lf 1319063) (lf 1319063)) (node (lf 118210990497927) (lf 117653516156968) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751456828358694338600) (lf 1044916484390510612) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9597722763) (lf 3178857) (lf 129757942218856) (lf 9597722763)) (node (lf 129205167055019) (lf 8043483061248158040088) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339946054) (lf 9150485879449511854132) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1675403390463279156) (lf 111057050353724) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 5570453523) (lf 89620398833688) (lf 1062957271447437380) (lf 5570453523)) (node (lf 134152768102548) (lf 927825091357147160) (lf 134152768102548) (lf 134152768102548)) (node (lf 1108007568553853078) (lf 981890277923455040) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315739) (lf 101164197019656) (lf 16846315739) (lf 16846315739))) (node (node (lf 101715094462601) (lf 1116991671687872547) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109979) (lf 8043681221830785957916) (lf 138001260109979) (lf 138001260109979)) (node (lf 12986944728738600517664) (lf 630578720997998600) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178761) (lf 909804095509331980) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 12348522552) (lf 4630683653)) (node (lf 6509830173) (lf 9150287701274697891856) (lf 6509830173) (lf 6509830173)) (node (lf 57729259986953) (lf 123152819290152) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 14966882372) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720907) (lf 3252619) (lf 1098979471933276216) (lf 86321394720907)) (node (lf 1433647) (lf 1116976278524985368) (lf 1433647) (lf 1433647)) (node (lf 13826064528) (lf 1008905280094470196) (lf 13826064528) (lf 13826064528)) (node (lf 8121147479) (lf 945864779774967878) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836929063844724740) (lf 819744752848519196) (lf 1062970465587003480) (lf 10182836929063844724740)) (node (lf 9076653869361651925142) (lf 981868289167409176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 981894675969966152) (lf 51133398278219) (lf 51133398278219)) (node (lf 137455329968348) (lf 9002839845076273135624) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10537361555) (lf 102265521045562) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 9150548916650155622428) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 122604674023432) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 7748542315054057996300) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3162451) (lf 15570108476) (lf 11208351879)) (node (lf 15101075617) (lf 9150395787665754980368) (lf 15101075617) (lf 15101075617)) (node (lf 50033081294923) (lf 8265069182209072152622) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 15838576735) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 878285499884830736) (lf 1062957271447273532) (lf 9731956875)) (node (lf 1573008) (lf 8264952076524132401176) (lf 1573008) (lf 1573008)) (node (lf 14832787653) (lf 981884780365316150) (lf 14832787653) (lf 14832787653)) (node (lf 66528306077785) (lf 122609640079442) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6641530511650192507012) (lf 98966985670696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524816023605) (lf 85769423487004) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029609626) (lf 1008919572671742028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 9003074032256896827400) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569869) (lf 981894683016511560) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231119008) (lf 864790088797028392) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258181) (lf 1004410478438940684) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 101165002326036) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760533807327459983364) (lf 3391835) (lf 115462277578826) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 8265105194513416765456) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 8264979113515059462196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111830139851395719213236274) (lf 882798991828877354) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9731956877) (lf 89619862257680) (lf 134148203937852) (lf 9731956877)) (node (lf 33538661834773) (lf 9150422813661565763608) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 864793390553235514) (lf 1761367) (lf 1761367)) (node (lf 141303956185273) (lf 1062970465587028060) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1253401) (lf 864786796906020910) (lf 1253401) (lf 1253401)) (node (lf 136902151184565) (lf 7379535384781250838556) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832853149) (lf 1008919573745631310) (lf 14832853149) (lf 14832853149)) (node (lf 8657838145) (lf 120955675049996) (lf 8657838145) (lf 8657838145))) (node (node (lf 990879889489084564) (lf 963883583041880142) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15369576645) (lf 102259682132008) (lf 15369576645) (lf 15369576645)) (node (lf 15638257863) (lf 14966489108) (lf 15638257863) (lf 15638257863)) (node (lf 3457327) (lf 8707773011286746021908) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 120957688315946) (lf 1204363)) (node (lf 1269911) (lf 6715299469142098378768) (lf 1269911) (lf 1269911)) (node (lf 127007486173319) (lf 136347495530536) (lf 127007486173319) (lf 127007486173319)) (node (lf 136355080093924) (lf 14966636582) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11476787339) (lf 3375473) (lf 7231952430489609371686) (lf 11476787339)) (node (lf 1053937981793255562) (lf 783709901133512728) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893198023) (lf 98963563315252) (lf 13893198023) (lf 13893198023)) (node (lf 2007283) (lf 891820484734795844) (lf 2007283) (lf 2007283))) (node (node (lf 12013707411) (lf 963859940656201752) (lf 8117477228414757322822) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 83570400526360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348761) (lf 7896134310629814681664) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846119099) (lf 111059801817096) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715631349897) (lf 900827140072210486) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004372998078618) (lf 927827290380402716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248821469) (lf 9127583752) (lf 17248821469) (lf 17248821469)) (node (lf 3326217) (lf 1044912086343712780) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 115461069619256) (lf 10000375941)) (node (lf 4362346513) (lf 963849490866176016) (lf 4362346513) (lf 4362346513)) (node (lf 57730333745161) (lf 7896017207143898185774) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846250155) (lf 14966931530) (lf 16846250155) (lf 16846250155))) (node (node (lf 79174300680324) (lf 3473785) (lf 8707746009480191049784) (lf 79174300680324)) (node (lf 11745452199) (lf 7600842268271616311320) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 837769593765707830) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 1062958370959122502) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876947) (lf 900827138327379996) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558581) (lf 1116976278525575192) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357961242) (lf 7896134315027861192776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056879) (lf 1044909887320457224) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 105564055633984) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 1008892085954936860) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 1062924286098661384) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 8707773006888699510796) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3342675) (lf 111063828348996) (lf 13356032135)) (node (lf 1368227) (lf 864770298393133072) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385855918146) (lf 8265123225404600696878) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040714415) (lf 1004396186532397094) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 837759150552727568) (lf 1062958370958917692) (lf 11745222795)) (node (lf 63225878437907) (lf 7379517368183718068248) (lf 63225878437907) (lf 63225878437907)) (node (lf 14161584277) (lf 8265069186607118663734) (lf 14161584277) (lf 14161584277)) (node (lf 113643749955258445950943320) (lf 1062964968028889170) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3691175955) (lf 109962102112296) (lf 3691175955) (lf 3691175955)) (node (lf 35737953443865) (lf 6862999529118679597084) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555816989) (lf 117655261069388) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 7453151215494289850380) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280076) (lf 1117002671837872200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 963869282075574312) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1004413776973873164) (lf 15906709733) (lf 15906709733)) (node (lf 3375401) (lf 115458653700116) (lf 3375401) (lf 3375401)))) (node (node (node (lf 110510650499207) (lf 3277149) (lf 129755928952906) (lf 110510650499207)) (node (lf 1035927981061849222) (lf 1008885488885170192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59929625469003) (lf 864790089602433076) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662515) (lf 122606955724842) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940489) (lf 734172511369134104) (lf 1099008059235991612) (lf 9731940489)) (node (lf 64325524332597) (lf 7896071238244798824472) (lf 64325524332597) (lf 64325524332597)) (node (lf 47834326425623) (lf 1008908577555447866) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121531563521933496) (lf 7305541231908302716936) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 48929945329673) (lf 981880387217866798) (lf 48929945329673) (lf 48929945329673)) (node (lf 1116998273120780468) (lf 837755300114546716) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810589) (lf 981902374027870294) (lf 1810589) (lf 1810589)) (node (lf 17249018081) (lf 6789149493632830849036) (lf 17249018081) (lf 17249018081))) (node (node (lf 270363) (lf 1117005970372755534) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 105558217064488) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 882786897200971796) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 93469628776486) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p37072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc2cd51ed818a1de43b551eb87ca16442c78428a3d31bbc37b876aa3cf05fc09b47fb918a1fea8f2d0390502401a8f1d0690bb241aa0d5c69b0b9d069e0d382170355478609584d4863b0eec18e51df80620fc403b91dd8f3220928d5c3b72355476e01883f084fb097c02f82c704f947661909154a3af027423851d5837a06e423851d38b1e457401481b70459474646787f0a39f160c2cd81db239b22143e2c8cb0f89472e12791c982d206a28d4c6b92351471e3b985830ca2127433591c5a30a212a062c7110e1e173a060c0c1002203128e1c25f04f9455612f9154a3831784351861ea37f178437a861ea37b082c07851bb836215028dcc6530cd546de3298267057946d604e8474a367177c8d8c6350c9146be2c182432356166c8d6c81d1117223444551ab84860f428d4c3bb04ce194c15e820d063d469e01f8009005146960b3824f06de06a28d1c70b036a0e3a8d0c58b0af6168a8cfc04307f9467630c86f8a3371a8c39941fd8d1204ac17541fb83f608540fe519986be0d3466051978be201342054799918e1e628cac039020202f2381c107017d1bfe38187510dfd464e417882287db0f6c1f651918b7216cc2248424a31300e48c4518f87b60fd28c6c2450349462e05d81e503d608b28c4c0ff017d46063668173066d45fe084808ca2fb02648be483b90762314411517d8032004404b8101011645ee0cc8193045945d6343871f05d904e60888138a2db1b340b98514a2d30f84338811109951ece44e87b29fb7084c43b88cb0fa1395637586f10ed538ce02083fc964b057435b818f0dce20363df888d11811f761dd815b0d720c7c37387d99002233c45c47898e261552048c09b0175023e048800f011d0cc61f383308f0f17e4193805b04fd0d9e004822d032a055a198c641014e11ca08dc71d073901ae04d82bf053d01a60ab801f0012040c05d4009823a046c1164007818e03ac067806700d201ac06680090fba0cc41f1802f0056031405f80190042026404d809d0f0e001c1fe83670f1237dc22086490afe18c425484b90ef6092c2d1478987c60ff405f809d018a13a40f884410c9218cc31887330eaa1dec25484b886cf3f9427481f10e6d001e01785b30ba2179c2f48e591fca3954811907f213607ac116862f211a416436b80070fb2411c1b390128f0f1e1c3c4880d22da3f8a406c1f109be05241f183fd22da1104729907d2122421432485530a6e18c42548b248f131e1c8b690968f0f178c2f3909686631f74018802f005638dc7198fdb20d2031405f81e503d607c400c802101360274116904b2036417c317916920ce1e1c32485bd0c6618c43c487270ed62034198827e901b00c471982cd05a51f9e28786ce8f13192431987330efa0b5a3c3c0310b6617442f2906b22ea401c003903906cf0c9c13f40078db20bfc00380030d32217445787870f121f9c4068293074a0d9a8bac0310fb21b5c8315169806238cc71b85df0c9216f4319863122d21c9c3b586eb0c3d45a62ef86490c6616f439987790c3d3d663fd88c511591f662f791810c2e45fc3ec47dd806200b4017802b22d23d647b68f7b07c6179c1fe84e908823df47ba8f6f0baa1b5c2f6917d22e9002607580090fba00bc01580bf01363f4c1538fd88fbb1f7401580c503e213a48bbc6450e6d45be2c8865f09511ce6153901e8e6f1cdc3a78738a297098c185914a8fbb00c401580bf0136412c153901a8f2b1e543ee4837910220da3c8c2bf05a50026066806b00d2033c018802d005e3d647b687911eca45dc8b480090b66174c016917b0f0e3dd436b885c8f2345a42f791810fb21f6c3c38791112e20dc8ba916ea30f1d3433588cd230b233c44f5183918a20ea417c787105d460600380010bde09c28bfc8c5112d45f641b86170f22226a8bbc4e91ef900262e9802d00623db41f1802b001200041fe84411ede3dd42f684090dae45da8bdc02d00623db41f1802f1eb20024001882f107645d47b7805f0882109424f84e51ee245ec7bb5177a2ee20ba8bdc62b08fe118a8bcc169045945de3c3885d912e22b48b9478d8f1a21728bac009000217b420448998f1222628b9c6170b561a428b8c5e322d920c63c48830a2df00c4016802b1eda3dbc1f1844107fa17442f486171efa1b5c7ba5169806200b401591691eda3de48b6c3e3089a0ff2421c791108545ae3b686e2a2d33db42f18f78a2cf23143ec51658bde185a8b1c23d0b0601bc2cd916181ea457e44487a5914a1e928aec16d02e200a28adc16f02d600a28acc16502c600a28abc713037a15528aac05f04fd0f3e1db83cea2a70c1c08f82eaa2a345441ab833f06a62fd28a8d15119920d046035151868a0d6c5f4514fa29a453c1ae834515b9453e8a68cc906862c1a8a6c357067e0d54576514b823e19fc1755149842e087c0fc5147964235ac28f8d60a18306e40de8474a173451c86084892171451e241847d217d450e0dd81b9228545163ab875503ce07b41165141843208840fc4f49885e10f421c8f4885e70bcc8a2914720b50bce8a082ff05e640d28a3c2f5204d45168a09036a287047c01485cb05d9450682482f9204944fe3ab875500ae016c11643ef87b60fba89ed13d227e00b47ac513f9e1244f601780331df544de89e8fc7090e44da89ec489090a3f0a89dc2430799) (ReplayFast.packedGroup 6 0xae61de82b885c309741704879876e44ea1e6c3b707990f2e1db83ca87930edc1e443f187b60fc2410c03707dd13261f084c8880f0f74203440987ba1022206c3dd081913161f084c4898f0f84263453d8b0a14f22a0c5850a81126e2c4849a8f5720843d541199042046240fc821103d202e410880a8fdf20843f747e590421f923e0c8210f811ea641087a88427223410947cb911a1f2a424c88d1091214e44688529027223443c47a7911a1e9a3dfc88d0f7d0036409800c8f3f204c3cf478b91021e2a44ac8a51145214645288508fef22943fb47ed914a1fb23f1c8a50fc519de45e86768fff22f43ff4865917a21923c7c8cb0f1d21de4658876908f232c4234811919620423fec8cb0ff91fae46587ea8fab233c3ea4793919e1e4a43ac8cf10e9218646788609097233c425480f919e203a400c8cf1001224e44e88b090ff227443f4871913a21c243ec8b710f920fe45b883e90df231c43747d3918a1f4a1dcc8c50771215e46288568e9b23543a6489191a21d323ebc8d30e991f56466874c8e1b23243864677915619da2d8c8930b611f4e44885b08f9f22542d842138faa084a3d6c7d304251eae3eb82128f271f3c10941198f5a04623c7c7ab023100363c9800c8f171e3c00647858f1600321dcc78500190e361dc838c871f0ee41c7439187720e4229fc5850a7d14062c385008a0b161c28245098b0e1422281c5870a05141e2c385068933162424c44978b12125a24ec589093911861ef846088cb0f7c232445f87be117a265c3e1099516662c185988b2b160c2ca45978b06165a933c58d24cd4976121925ca4a30f0492847898b1a1e2244dc3bf113548c62c59230a44f097c91352038b1e480a91dc2612475488e1e09222a5130dd490d51d98c064762943c24123dd46ae3bb91aaa3ab0f9c8ea51d787ce475a8f0c68923c146d61f391b4a343092c8d0519180aa46428bac26322e9468e1dc91a2a32f0f748cb519f87c6467a719c3e31c65046e1e0811aa2af15dc8ab42cd878a0b32254c59109510a6e130829a853f098414f429d84c20a721fec3e307f915462c6855088ef0f9c23b447187ce11c2237c3e708dd454e1319152866b0f0c19a433987860ce219dc3c306750e761e0839c87370f041cd427f84be09fa13dc25f04f50a8613082a085cf098c17342eb84c60baa26ac3e909a909e612f8278884f0f9421345198b1e146228bc58f0a2d14562c7851486670f0c199433787860cda177c26305dd0ba613182e885db098c17642a384c20a8a214c3e5085110961f2842488430f94210442387ca108a239c3e708e511d61f384748a23163c28845138b1e144a1ebc3bf07ad168e2c585a28ab316342ac45558b1a15522a9c58d0aa5155e2c68556a1830f9c860526387ca498a909c261242548d62e69234a2db163c8b641fd84c607f28c0c3c323014a1602091708f0f097c3c35283807648ac0ab5281831649fe44387bb917a1eea93ed15504fe17e4229527b8292068a13ec60304f91f463e88212a4f300dc1f95277a3f60fca93ac111245d1f8645e87e090d322344344805917a2012939c1bb03e549c634a83f324df20ac459526d821e48ba935c7b5116549a602b92612385499e0e28788a4cb014c02f8452a4c7017c30184288e1f098c38a870f05dd498607180df00510fce1ed83f2a4bf170400e91c2a4bb160c3bb8598a4b715e42d152598e2615dc399525782d248fa92ac1c501ae08b2929c5df0c451f3611b888f03ba20843e652518e2a0e72927c297073916762c1859ca49b0f0c0b38332a497221c45dc8bd11754926924924b154e0d2c551524b86c60d445f4524986ca0d3c1b08adca48f17e430f524580a600ec0444af7953a0eb457b5243858e0b42920c7510eb21cba917c3db006e04dc8fd83f2999333249174cf987d20f8c2784b8199f22e3c1d28b80a47f163c36484150a2d48f6229849f085148ee1f386410b9d48e601f8090a46f2cf461c806f150148d62e0801d04fd48ce2c582510ef6168a1cfc3c1073d48c612885a28fd3204c3f44cc999920d7c1a48bf49993301c1a68cc8a45f2bb455b8347160d48b600b801d011148ae00d8088a4530bbc014829503860e82913c05304fd489630085fd0ed533e61d683b319f1488e38a839e91371df41eb46178bda012c30b807b0f3b226c440879ca44309340d4521f92320d7c4e0521d84be17e413d521b877e093c1eb5185819a0eec3298773236e19ac3f8d1850fe1486606682bc87430f041d0521787821c541d05215837607e2909c641014e0a82908c57d0979483e2eb8616a41b197432c85cea41713e429a520988a61294214512394c202bc5c85103a246445421b9102a24710f42189122a40f2a040578bc09f7714b46a24fab8a4a147c2918d4e9f4b3e947dd8fab08f63f327ddcfa51f7611e47d74fbf887a175c1f94fbb88fe3e967df8fbb090a3e928a7d14f240e4824633836318e548261a483511915481e8a78adb15920d2c56552058eb21d3c380520382d2145288dc48108fa446a900c03507e947fe10a821f03450fd62ed83f49057220441551fd842a087c0d447b591021ed28fdc82d0f6f204c3db51558c0645528fcc5df0bf203128fbc75f0eb61d6413b833b044e0b328fac3bf0f06095c1eb51f38efa1cd28f8c653077a033415d51ef8b06)) (q (ReplayFast.packedGroup 6 0x32ec65c877309821cfc5b78247020e295c2cd8889112a191c33486670ca232a42569356a37b06dc0dc80288e7f1cfc645856324e11cfe3b984c104a61cfc5b78107059e310c32986470cd2229c445859b14af156c2ae92548e7f1dcc2b1859b111222541678c430ca64af22bec1bd03f113068de84c10496295c2be823f19161e0c9a885a28afb328465d84c114ae15f40678ca90956325c5f380b30c8e48022bec4c1237a32ec998857d0e7e328452b80b30c8e03c43d087a71096229c3339321195212ac9abcc970c222f9a998cca11976130452b80b30c8e4cc40678ca90956325c5f392018c2201cc333920101e94cc652b8cbb194202cc32384c126622f9a9aac22d065a0b323d6c7a50f594d4e43b884ca6a313042bd91bc933318440399296932f06ec90b44c194ae32e412091bd19761dcc1698ca1097212f432385910cbe039c9a884c10ab6157465a81bd22ae1c4c25f84cd0aae32c404e80bf007e07dc1228adb0a3e05742ce88871112219444a85050e8e19a2260c42b0926191c0598773048226644cb928722c2221c442888910ca211c3d28895091e124407886690cce115401885d7041a03243a3864d0c9e12a41ff840f196214241f9882323061f4c2608466a6a30b4c073865f194232ec8de93510ab6157465a81bd03f2092416b53518c8e295c0598773048246f49439161110e2214444806310ca211c3d28895091e03c43348455041a1d1c25483ff081e32c4283851f15b64d3e122814923fe07ca9a6c1b7028607da9a5c59d24fe06429a4c83b07e54ce632980cd110622248e887a5112a47c499c80f0a68f1d443ac8734a4b3496427081f6a68b31ec2be9214a6871b143b5534188ae4cfe32a849a8d071a0c3b5533d8caa0aea99dc24924294ce61548668a66f207499ac88b0b394cce42187cea55313342aa87590a29495692a81f8a37b46f452b8b6f194202c41198cbb0ef64aa496ec77b25b94aa6645877507664aa2998c0f124321e9c32888a71952199c2558611192d4cbe3bd88caa65b03343299218a65706bc1d381dea37b295c5b78ca1197246f465d5271876649c28dec563016208cc943888511121f143d291bd26560ecc645532b846602c42b1928711121e94078820d112a221c40292290ee62f9c8b1864715b619a4333824f0e8e0a14143889b063e0dbc6395329819a03c2993c76105994c9644488950f4a220c8e880cd0ca646e4458828501e54c8e31b829ca2f3163c8bc53218936115422b8cb50e264baa98fc147027a00a298ec2910721100625884af192e1004654531b80e203ca98cc149034d4c5e1219270a62b4ac433453138b3a49fc0c753118ca64bf2954d2ff04164aa297ec77525f91e8e3dd87a2a61f47443d0530d8e16115c2a0530ba2b60ce2984c0d509394aa696f881d0f961e9c3ba82352552328405892ff03be033c2ad8ca90956325c038923115b54c1e90080f0a60b1c7c2ac52d3846e02bc94392d32607222410587a501e14b3632892cca60300fc05e52ff879e4b6407852fda5be4bee95c8668a5f306d43858390a5274a4c07852f7836a150297ac219044e068a979c16706714bc62fc91c2a5df4b641e752ed8032109a975c1bd0aad4ba6328849aa5cf180c21352e5899a1e22969c23725a521ce3db8872a5c709140a481f48cdb071c38f85568ccf19b439f8666a5c308dc2cd52df846a4b6a96ec25711954b6e3ba83cea5b31e9c40e42ad84861ddc1e788170fd60ab4157848b24e14b5e2c784cd22ad4b563bb83cea5a74a1c968d1cd03bd4b3e44587f8a4e31ddc93852cd819e126a965c7a501e54b2632892b10cd54b1e44a866aa58b06bc0ef52c3a4de1a62960c09d01854afe0ef91cd0b354af63238668a5771c4c2ab44018ca2100424e52b9903e22a295bc2550b454ad605a864705691ee63e287b8a567095446552b1a5421672957c24b0b454ab63df881ca557493c04652a981ea02c465052a78c224a96328866aa547166c950c88b114d4a7e90080f2a53b212c3d0529b8212023a94cc65505794a5e0799295a40219aa949c7a50f914a463c68828a51f2194282528d815e03047b4528b844e06a293ed28722be03ca938d271079d49ee1e69271903a222c2cd526990561f3a92dc15d031549560de8cb4a2c3090405991610b35493e0278051045949263c587cea47b177c30f51bda37a077a914d161250d4866078866924031ea445451f9807202ec8f3c0190111477e2ee9270a3b7099c80151cf848a49ea8ddc40f0a2d46be06780f2a35305cc366916d099e0cec09582eca33b04ac34482eca337098c9144069807e01a28c5c03f231545ce1f3923ca28717940d5513b8baa45ca88dc25f24f9185e21b86169f7f08dc8e74cc987b6477a592c34f235123562928b2490bb175442e48d384be49a2468c02f23cd1f761a887dc919f0edc8d748cd84c6450a465c58b24b523262c69254918f0f1492748c58906446a45ec489240122de0188fbe91630ef490c48aba4923322452c25f23f10fd61ed83f491470f6c8ed489d8b0a46ea446c6bf233922063bc919a80d7098403543d1876e0f4215dc3bd05750a4e12d829288cf0f7c233459b8b06166a202c3dd0809102e1ee840a863f0eec18f427384b209ca138c25904e109be12c826e857b0ef415e446387be118a18dc3bb0635) (q (ReplayFast.packedGroup 6 0x71c1d054058b4a0fca973c05f25cd00ae01e80431e1251ac01583031e3129e6a028a78805751c4459803d00863c24088867100563c8c78c81390f5e215c264946d09f23c742fb8f250d2b175434a5471807a010c784802b0f6a51c2a3bc04d04e151d62fc9452a8e70afc8e1547182723c62a12c09309025092a36c3f9007a003c2648f2309ee13e4a36546f9e2a0bec784546d884e3c72a35c03d1e5151a62fb8424a8cf171415054658016102aa31d40b0989518636b852e82730c0c0e88138a8bf1c4c2a8545d8c6e1922a2dc63508e5516614f85bd2385515e320847488c7024c3158462a8ab17b421b804b0811514e190827ea8a31c5439842738bde09ca231c48308c5513e19082eaa89b12241f8544b8eb21d44a24c6af0e614e463669390a88f16d42d9849f084a511600c8472a49314b45e0426b84b209ac1369248879f08d41e75443820e0302a20c17f00f550fe1e183bf06f950f63b886e32877230c40f83d0a8731dc41e85437890a0fd2a1ac49f013a150c23854338026007c05f5431803202fa9fec03927f950be009801f017950b62c384c8a85719c434b54298026007ca13c1070179509629b8464a8470f141df82d4a843044409b541f8b8a0a8aa0ec03107e6477403c541b905e506641183f2a82f0f141df82d0a82b16cca09c5bd0c9120360ae9389101a062a9e8d3d117a55046025807aa7ab0f0c1df93d4a70750446ae93831631504627b91470a3a149458e54018b7a11ca99ad335101149ae08782fb280249ac46854018baa0beca00540f881616ac264540d8992502e3c68834a8132ce42ae8b3ca80f224c34854058a4a14ac53b4a7994f228b428f8a80a807175436b86168427162406a8212a80319cc34a51b58c6a46d29ffc5e3089a467a9fec08b27f7006405e53f9830a01ea9fbc49f06614fd62f68404a7e7150c8da53f180aa109a9f7c5e927db00f422783fc8d2b1b5c34a53eb82561a2417753e9807a0ff2663cd3106a2331a9f0c3c1078a4f829f3c3c1078a4c8a9f2c13724d61a529f1c43b07e54f8604d829aa7bf10dc2f693dd8096102a9edc5f7084d4f6633a811709914f5e0c08136a7ab4f3c1bf5171807a45c29e9c4e70b454f469e88347069a2b2a9e8caa106922f5a9e7c7570eca1be29e6c379279705340d245058a4a14129e4c77525ff08fc97f474d903e1d32341c6870d054f1e35c82db068a0c6a9e2c5e91c654f0e34f86ad24194f0612881690b461d4428b53bf8d6e148436f533f81aa4cfa9dec16903454eee024803100f647741f753b982ba1dbc9dbc23d276b062c3dd88870b394ece0e3871f0aa94ec63bc86a30df94ebe06b80d900514eb62bd93ab8efe4aba9d4d2d907a14e9e365833a8e7f090439f53a5848216729d1c6bb02c20c7a282c15d0d6e14129d0c2d90d160c529cfc80b111d4e763288668a73722543e451a7813609848d353999e6a05fc7f652d1846e06c42af92d10b314e1e1a89386a72f0d440ad86b9063d4e3e3068c369f77183c3ee4fab9f562cf45888521165d3eae7d58fbb1b094e2e9c5938ea72b14a42938a9c90d31adc9c488c1111621a42ce82010a094e4e90982610ab2028c0e082a10b8e00a2952c60f25494e2e294938aa72305cc28c5313847a4c4a9c7d38d1a8e14ac586538d8a3a147c58a538b8a4e146c59953898d6e1b8a9c3c15b26e94e160db81f2a25f3e94462910b091244ba9c1c52b228d4e06094812504594dfe28e8a94a6fb44ac7e3847d222d4dee2668510a6f3054c0f95137a26e444a9bbc4510c4933560ad815d19a94dd63b7823d0a564c4a9b9c3c1037608b29b8c1bb07414d160b0934490230bc49ae82f287230e444088816a6df18dc14f52d584864b5297bc70b25ed189e0dd92228c4b18942d98626a6db457c078536b884e12a2260c773048213029b4c1610d76084c404831ca6cf04fc0a580288f5b1eb407841798482160c07987a10f4a1e4c44481790b394d9601c80baa6c7133428a4273809209ca0c7c071031d1efe0c787bf101145d617691750d1215529b0c03b011521464288888a6bf06dc0a181f4a3470b6c8d1535d823e0b9a9adc1730a2d4d660b48516a6af08e426053518a3e36029a2c6bb06394cc6441859aa643006c0ab47b98f72076295ec0af243149c63d58854a4ab05a48dd4cbb899a45b20d9c1b3071d32d60ce803b1963493c0444ca987660f3a650c5ff084d325e3dc81da991713a439b4c7b8ef64aca639c865110d310e38882a097cf22543334b6fa2be4ca256dc87711090f3e1e781df0f96207239fc0cf01e1130632880cf2431100643088830b3909562608cbb0e7e12bc6548ca10ca22f9c645877504aa1004425889f25790956260810719762f9c64587750e7e12bc65486511942095432386691152207c96d83b3074a4d145b7440197ce322c11d8adb046a2dbc1018cbb09821cfc2578ca90ca23284200849d093632c41ff845508ae05a465a8517037a15c43ac855697cf130439f8ca1095e32a42588c9704aa162c65d83bf059e03f46218be7077a035430886470cce229c44f885323a210049a091b7267a32c465a8c73052205cc63d81c7045932e605c91d28e7f328465d8cb90ee6130439f8203040a090c11e8c8b15b604241678c4317ce191c90091a518e5480632991b714af1fc4334473f9942) (ReplayFast.packedGroup 6 0x36ea6dbc04b02fe102ca1280769b6705fc5974d959a8e3aa4056858b0b1e0874112858d0ab6365427c84e903ea368c33e8d5d0ac235f233ec58f0b1a19f26d1c58b0b1e16345d08bb10aba2eca6cac55b1d5202b426e85e9043a08943038de3039e04bc0fa812f03a608ac2c5821d0b1a4fb40d194a11b6502b630380ad24b5364e42b84c8961b13e49ec4b0b89ce3932488c30905d51eb6088810f1d0919f62b184ff8abe356a22ec36f03490f7633e84d4815b37240568e4902fe3682056c12f043a08ac0d18d4707fe181c2298e371d32175c01b83f3105a1e7c3db88231b461d542c5858f0ec616342c88b0d161e2c2c588891125a24cc4056810d0222043c76b8e85271a19fc38086ab289d02b620183dd0b0204cca5583b9046e06c422e8d931b2a36dc76b807709fe02b43d64d938b0213f427c8d931fb614f2998c12f043a08ac0d1858b1622163c58684d929ae3ba2968c12f0b1e16342ad855f09da04cc33e810d09a9451e43088b89ce300e47384e898ede4b4273ace2705ee38c2738c053011139b604d82bf0535368e6d18e6c9cd3137437c4e658f264cc26d1cda31cc3162c2c884b29cbf00041f94da39a8e368c30383ff08a637262c585911d11368e6e48e651a8e1d543b186071b46397c7384da39b9239946a387550ec6181c2278da309be13a473486f91cea13e4a654da39b46351c115858f043a16343038ef3034605fc73084dd1cd213e429b8b2c9cc31d542c5858f0ec6163430386f91cea50248a34e5f89c61be473a84d729b6532a6e4c4771cbe53146e482a51cc152860bf94a0a9b713e47344e759cea1b5c73654d9857e0e82a6bc6a32719351e2c785911a8d48e60839238a9ab0c841bf547f889251fa9ebc11127ad534e01c80ff0119534626a84f0a8a70c84175801b28a5533600c80c2a96b16dc2e28648a953459c3cb4d4b8b1e16446a554a58dae1a42a32c82f28c951fe2c7859128e150963cf8838a4e34974a3f8ad6a4bb14742958ad2a4b7073c922cea91b8d48a60ce80ff24893bce0e78dc31d53162c2c88ea89d8f179c7194eb581361c0a754c10709713a66219842f1d51388e1209228879b0d540c592ad0799073e0e7947b1cb2073c23b82a91c453a4e00f81569d23047c0ab469787561a5a744c1090971385621e88a284e317bc024828504e11b4e01d9482839f37dc0e784e51c2a3a4c26d8e431ca6139474884e70da63974414867111263a243484e9389ca38da748c5d71c6d385601a8e369c1318dc15046d39ca6162c2c894b307e61b4c21584b5821212d26a5c5ef0bda351e70f92631c751b4e7638ea31b5e0f8445b456b84861ddc1e891ad24b9130e1dc84c30fa5073e055821d044a15ac0e78e151c1207d42408e1d1ca61d542c587631c221be436b8d4b08b72ea42af8d6a839f15ac726845b1a8e073c24084df0eaa1d8c37c86d30b16163c6a591471ad605242af8ba89a9716346b346d38902163476b85371acd073e726856b08b6351c24084df1ca6163c2c68d4b1d221b5c3698ed70a6e3a4c0e78d5b0b3a16340e7833d110e1eec74c925b16353a662c681491746075c74c41cf839e08f45d1814916353a4e2c5858d1ac53a462c5858d1de63b9429b8d630b1e163428e8d5a9a97352c36c86d71d21352e77986dd1d25351e7298ed31a96351c36b8eca9a971d543b186f89a8f394c76584df1d8e49c46a3843f086636bca5a8eb49a8f162c2c7858d1a96353c6a3938d0abe05245ce52718b16163c2c684411d6a13e46c08d850aba35828f0d2710935116e71b87630ad61d5437c8e4d1ca6397422d8e898dae392222dc45b0bae16ac2f785ed1d1200d4a528ec3a80e20a2744c58f0b2239d49318ec288b7121c01a85d707b6163c2c694cd1da63bcca5288232306509427583e923c23a2412e87d31ace162c2c7859108b635e46b9855f0a3e2ebc0a494a8a84b163c2c685ad0cde5094a408ee4a99b00d42eb94a51052224ca6684eaa99f047c17654cd8bae163c2c6812109aa19bc34854cb8b1e16342c88d811ae6115c6b054c9a54219a22b5c56b1bed531e33f811f06160bb22b5c4e109d2394c71b8e4d1c8638fc2eb8035090e529429b882910fe38c40eb856aa457004c91554c58b1a16448eb54c38dbe530645d87d6a97f20bc42b84c9098e16ac22b8404811304040444409809a17c420454bd8a5635ca3c2c78d0f0952ee09784f0a973492c37354b78afe2e9246ac36511a952d62c785912969326e64e8b630abe326aa5ac055088a108aa59c47d231d52c62c7858d0b2211c4237801f0b8a1352a57c4e70e6111de2c68591014e190423b54ad8cfe0bb2a54c58b0b2252a2a55c0d101a60ee2a54cb270a3a2caaa53c58f0b1a51f2a52c487231d528654c94a1152d528e3588732a9431574548549f885648ba99ec0d526795276a3e84f2a93708dca46859aa93314c4a4bc86f104952560f880c0a9271dd4328823f29234b1c1e8548f8ee64a1ca46d2a10cd5522e0248cc8a9131dd41e552c7a58e206aa08c5210a4e30aa30ac82d0f3e1854a08548780a6521601d819d29070424044548182421352681c3ad1a0551fe2928caca8fb0fa48f053578212491230ac825113220b43cf8823105e17b4a2a804b0c2a4d5c03c547b8b1a1644a3cc63508dd51c602a8422a8db1dec8d0546b8e3e)))) (q (q (ReplayFast.packedGroup 6 0x574631d829eab9f0b6c9a255cd9872146c61755cb814608b2ae4c1e50185571e10f8336ab8b0fa41f184eaa99b003ca66559bab3613c2a9ac3e92a69570e21e8f02ab83004414f52c5a58a1662adfc63b053956f62b18fbeaa4f056c35c9526933b243c1a8899cab77099c9d1551b8bf6546aadcc5f30c414c362df85c50cc122462c4930d0e162242adbc35504a955b6358956ca9df0e74a77839eab6b070c14f55b3899e1452ad8c21f0f1156be28884dd08a556b62078510ab5700fc0ab55a984be098c19a55a78eb61d4cad18730912321dc44855a58be6187aad1c6310c915686097868b09e149fe93f8188a76b056c11e83432769567e0a68254ab3b0fa41f28510ab37098c1f486890b9d56660f480c2ab2f059c1b99220ab2b0c0c8475593a0e610c483346e9a2ba145a372c6e90e7a1b92ac8c4cf0a2149ee12183b124f5563e0b49362aa2f1ae43b79516ab1b122c7d4558b813e0a7aac4cd390a5a35aa9a9d30d26a64d02ac3c23d02b64a02962c885016a1f149625557816a555a0f0c0b5076a04c42b181e083c71d4c3b081e2a5d715dc97555858ede1672940d2810b2d560e0b9833aab034734962557f8ea61d8437c47cd8f9a166aabec23d04722902abdc76f187555e67f19573213155de28f8c2eaaeb04c40c5557385f640c2ab8c2150aa954aea958d4d0a5a363aab7c363069233b2ab6c57f0e6555ae2bc84f4aad3056c9895567816a158c962556585c6488c10f833aaac7056ca7052c5846e0eb4962527b8ac649ea881c76f2205558635b8506a20708f4881555f8ee616722cac7730b291ee611887b9031555463069550aabb15bc2ab5335900a0c7a881d3970a564cd27a2d1031e89556e1da8b8caab310f421b905caaaf04c40f055518a4e5542aaac00902e9554e294852b1a2155463b986630b391ace1fb86b30bd542e6093822c9f0f42e47c78f8508f63e1aaa7c5f10819553623d83f4aa9705cc19c547791761b7a076d15f01d93f3e2f894768fbb14b43ee41ffa2623f3c23e911c83c71a9c37c41e183c207fc0f154498eb61d4ca24419189b245b20c6c19104020632aa4c00107e1551e6c78b3f0a3e361aaa2cb0506ba34c2aa1c3651609550602d827eaa7f425c793843d20d154f61bd808eaa77467419d5539a0d23dec23e907eaa6f2aa40988b4aaa0f1dbca83553589a200a2a99cd6d0a3a357a3f7c7ef1151540ea81907f20d211e4849553180be470aa90c05b2a4154be5898d510a563532a96c52b145554360248078a8df51bc7944f498eb61d4ca864f459ea23d247a2552b8a5214ac6a85529847a14ac35c815b0ede54a243ccc3710f23012a94c59d110e549e3dd8805117653840c582fb0dc53a262958e88aa4b1dbc11e852b0b394fee00793faaa473f4417d9000914711ec4515521864e09faa8cd5192a423c6c2168f1caa4310d421d905caa3f120c24d551d848621e2a8dc4a500be1092a8ccf2320c610c48385517846e541a9dac131276954560c5820903b11c1e3838464aa27047c17555118012055aa87c57f018121e63bb933710f154362bc872eaa1715ec25c5509a7021352a83c527297352e42ce55058d721b9aa81d50320ca11fc82f550388f6121483d4079806201e2a34c44b00aa51a28eec451011d01e603c91dd11455406925859ca9ff01748cd4f9791762282331c889112a198a70ac82b1c293e4e7cb847b1f2553f6a7e905f09063db2a7ec48908f63dc2a7dc09b017d53e609182eaa9ef0e849b881c3018553d6018843d009209c4a548078a9e70154212410f8ce6043c17054f180320a7aa77c0a3053d2036292880ca6d3161c9b4534b847a4d2a434c51d10d153b62ec8690a9d70c0ca1551358bb644d2a6dc5f329b5248611b8920a657090499544018a3a1002a59c035296511de2eb8476827300cc09c4213877a084a9a0c0d526814c360da930ca36f0ef48db54e987664b7a139c28504e5539e12891c8918f1c7446348bd87b622f245bc3db116d21e63bb8878a5131df494451578b1a455a70ac5d71c294f8e2ee93e2a9cb150c23a535b8d9a4d6aa71c5f30bea1daaa39c5f928e5538635c831c90a3166c428849ca26b11ec1f65133a25244d429b9132a9bf06f42aa54dd80ba108aa6dc6310bbe173aa6bc5fb0849532e02c822c8933033c24c54ab9fc20bdc81654a18d060bb2a12c23b031524862af8598923f247c49085cea1cf08d411f823b143136de28e8db6a1a7090c11d8b3ca19b4334242847b21cd4336869847f21994e3616d8304a6631904053857708e94cae066936d250d32a611b87771951233e3bb88cea5a3033c328849ca527095c3c185a2a4b702942a584749fb7026c1504ee98ea61d6c3974edb8ef21be276bc55d250d3a6612483d69cff1aac37f4deb8ca2523a6e4c23703b9077e11b81de9b7708d405780cf25264caa6dbc76f271110063b7823d080214126cac2fb1c4d11de2179278815b0874112858d0c0e02b426e8ea91b2a379c76b81cf025e138c0fa8ee903a636dc765847728f639fc1548ef09b6f14dc2408ba29b2b02b426e8d951b6e138c76d4db79a8e13e43038d4b1a8e02b475484331b2a17a4115858f043a089427184e91de607d46e48db727da068c6dd817f15293726779822b0b1e08749f681a31b7605fc58c4db79bd600cc0588db727da) (q (ReplayFast.packedGroup 6 0x192c3228a1310f24a2419e82cf06d22e0c3ad87532caa568c35787330ab62e6c16c8315025e53fc11e92812c5e056c66854ff962a2c4c307962ca50308f49404b83981e3044554962b2c7d21e6509965d10f253fcaf08b8116ee184c845852716fb2df45c155e18eb61d84b289565070a0b44161925107420c1c8ff55519e725782a7fc87914265974b28966290f359ec19e8a132cba191432588792b4e583ca7f96592aa22d64b2fc3b3180d5966602965787662d5a43cc64b2cbe3ce43258878ac1f300c1d98b54ab4f2ff41d98b4aaa3b5a2496d54ff848653fa43cc8792a3a300c11a8b54aa3b5474a7fc23716914c56b3484b2a5fb5624ad152c5846e08f45424b9ba62a59545cd962f2c5a08dc3078b9ca13b1ac4ad34879a5fa21e2509c10701d61d6c25695a30b6e16e435795890bce177c15b80db059e042cb2882c314260c44962960f074247f43b086af1db622acb3c909d1e2e40e4a7a9044a58b114c3b083392a965a2a509d5a30d5e12b4ac496510ec2177c76d82cf0bce16e45098307029a114c3b083852cb201740b9920894271d6cad186af095a562416196510216179c2ef8453059e036c15b85b90b6e12c408380eb008a0c5450994ff2ada4b12a7fc1a306d653fa962d5a30d5e0cf43ad87530e66156c3b085df1db6179c32595dd070a55949629679170259fcb2b852b119e2a9ab3ccf1920ae4014a7a904aa58b3c8cb3c92c520a559e6b3c9662ad1701749045689a572587ab43d01b054a3db2b42d04b08fa413ab3fd6792cfd5a0e933945aa5fb4bf4b178b54a5fb58bc97e8c02a13b3dfc152909cad03094c44d567f9df659f61528f12acf7179cad15679ac960a94b3bcf79050a3d92b28c5fd2ca20b1c12982d0acdb59b41c25675982e147c5555673a0fa0a148045671a0260a1484b566f862e59b619083149e2359b47928f1105063c5ab36d66d050e0a04808566da0060a14822566b8bb6175c84b56698cbe0b42b33c03123bd59963389268a9eb0a14a7a52c59702595c3b7856b258a58ec5ff5007a0ce401c1428f1aacc73c6482b8285200959860a681a2acbf2ff460892fd169559762f9965b8bbe1882b2cc31106760e12b20c3a72c81595e6018b55074e2fe2ae6cc13181e14746055411a8225732b0dd61b1a7958ae6098c0f0a562aa27ddcfbb0a4e14a455b4fbb956614b461c4d5184ce3eea5cdcb9b1626354466882370ede58aab2acb1118a2333c6a78d4d04ce1db47dd5315982630446078aa90ede4c52b29c6a51db5594616382d104f6593e1b4889aac9b184c3088d6cac9740841428ffeac931d4c3b09622ac8f3f840be9040a3c745640d44cf5806e477a03cc5dd00f133be2ed91e2970733d45c54b7796ee2e0c1d68ceeac2b18ec33055ddac2a5772b22c75b0ea61cd2b21c77329194b1e3ba92c725bd33d61d68cf496ef0ecc1d28b76ac8306bc1e7563b8ee658eab1fc773262b08f498a55e384760d8cb1955ddabc65772678c3ad19e12dfe1d983a516fd58f600a8021018558ee3239314ac730a4499e56378c8e3f1ab1ad55f0c1a523285cc60d0cd526764ce90b89b9306c42af8dc89123269c4fd894d13d626d450486b90ac22242b19c77507a157be691852516052676af7836313390c6e35c831aac63211c401556d8eb61d4cab6562d8b2a4a869508666a66f4cdc8d542b9863e1fdc15c52c59a362e34b1692c519ed58be3b99314ac5b346c2b18b8cac57558c9cf8598ac5314ac2968d0cac4f090c3bb859d235a4b525bec3b3074a2df27f5c17f1fd5589635286faac471a9437e56218eea199495c92daab6b4944ada9222ac3f1dd4334561d8ac6356ab0dc52b161158665cc852b151d585e1f283e308a55856af1823b046a2a62b09c2ef060e584609584f0ac1f284c17750b9a17224b2b06c76f0a3a54046db52bf843e089c0549158a25f18e4250846ea21f15cc3974fa584824afa462cfa5225e23142458487221d4afe0588563257d582e0a981faac1315b49495607a18e139c7f65605842e168ab01c5790e651fde3fb8806ac031ba47d555ff8eb61d4c2bc94a2a4f71ddc93d40ed81da166aa5cc76f0d6e1474a5c55c78ade1cbaaa7c2e32b8e0e7a026c04d2a9d57f601c808aabf70904a8355f9883a0182a8ac2310262545262ec51f18b9316e295852518b529e60bb8a78abef048427555f5a33a531c27655f3802a008405e55f188260182af7c99d0696242285cc9d1069226a27dec479090e3ef2509c7690ece048c85c49dd8ae62c024ecc52b0a5a2762495c9dd142614a449555ed8abe345aaa3c72d09b60c52872cf9b21ca11f48684b31aa8e57b45988b3aabdb14ac2928d82966314745984ff588fa3fd2af5c67f05d557a63b787711a59579e06c8060aadf2bac1a58b04998f55bc66355e589a214525ddc5630aba2eea671c6b70d72338aaf1c243046e08f45464f39abc610e421f8f38abc7435421d8f3eabc343cc868843d1e79577e9ad8faaaa8b551464455d58bf61082ac4c5b32ba94e2eac48b1c9f574e2c7d546e9ab3a1ba2aeecb0304622e2aacdc67f2b355766aec95d7abae577428e89d4abb3576450a55dd8a4e575aaedc7751aa1482690485fb08a55766503851b13bd575e501852113b557562da8660927f26f449f83b1131d574e04c8097045903a6007801101d1) (ReplayFast.packedGroup 6 0x5af613096bcaec34d6ca98954aaebf1b0c9795069a37a07ca80dd01b20d15d7624f946888870f041e1830705cd07162c7859108860712badc58b0b22040422884baaeb313e49ef526fa96649bca155757956a2d5c0988be4a35b4e948d69632aeab1b0428846a786ee0f5a0d5c6a703555d4e1e2865d0ed507162fb8420838307140e0571d80725c72ba8c24503455d3e4138566ae9b14b43068eecae970dc474c574986d247d2ba3c58717411c7e0e3871f073d486e1bd921aae8b1b048dd573787ce1794b9b41c1838200a2ac8c3790df911b6266959126f6144c3ac86c9043e45742e7846d0ab15b26b6485ceae8708842ac5305838e4c12ba0c4db1d891c5e38b871b0b9d5cfe2668d62a817502c20357218bba5c82362c5f50d8a173ab9ec2bf2a61000e2c4858500055ceeb8581d3108221fc2b357398c6618d42a85715ae2a5c7ab9bc6350b9d5cd62668d548c5f00d4b85883b07e102562c48585012a18bc23357338b1216142c385831afa103c6ba570188be5c042b257318efe5b52b97c09d23115cb676f84db1c3151862c3858328c15cae04e9729807e02fab93c09d017d000e419882f107e208c230800307e15c2e2c485852e155c9626d8ed4ae470adc1695291a5220fcab90c3f325225c7e33885850b0e13122b2c5850b061592b8ec09d00515c6e2c285870ce20fd494884c4ae331e34b8257178b0e160c0bf85312e0a5c5642b886cae27502cb82571190e220d222fc5890b0a18ac22f570f82fe14c29fac5890b0e4fd2b86c8710a615c2e0498460ae1300dc1f792912e095c1e0e98566ae0b16142c38111098d5c0e2309701a30621eab7fc82f27bd5416025840698e701f49104507aabe31cc28352fb81aa4bea3f2c2672a0a0a243f288c2adfb0f0c361876a91ab08e403788d4a8af029ca2b56f780be5bdaac9c015004202faaacc0af16c53c6e78d95592b255bee51c807115415be6566806f14915bde30184249e373c9478d842f1e395bd603a807314395bce3648516ade316f42da8622addf1a0c17456ed8d0a1a043b556eb8bce0ff2b74c5f904fd5b9e118823314455b965848a6100de302233dc67b0cf21daa95ec23325795b8e0a0814f24c14a6606a9298a66f1ddc99b56e18eea4cde1219336adbf1afc35e85ce831f0f4410688190f76063ab6ec78106ee3a629d4c23f27515b6e35b85250dcd5b661bc8624adaf0dcc97956d58d821be29d4d3a901e50b7616e831caac305742929560a3734ac48dc418f8472063a956d2ad2c6550ee30c96d4a74b1dcc9d24db78ede0d5ca1d8db6adab186c06256d38ef21cbaa73c6c104ae0dec0b4935929ce069401d96d188925acab67c76d274a221c44488bb112a1b7cb66c7470cd55b2e1b191aaad93008423a469b8d363b6ab63c6c10a2d5b162ff876aad87035415e56c1a9c618720a3c77f0b4504f60a3813d078a498411681b9263d5afe3068be4ad7b097c16653bfa4260b32993d32706750f7627a83dd09d91fc630686531f2e4efa15ec6530cd21fc415e50b98eda42e299fc2912d494bee32a933f25f60af2b5dd3a901e106860b381a0ad7317148a952efa5de03d2b5bc65102755ad68fa82d69f2f3e5c33556b380aa0232b58c63d08dd1bee35186faad5f15fc39b56358eda58d2a9dc17326b645b4a98953aad5b15fcb55c6b10e6d5aa63518edaad4f059c1c356a5a67a4cfc97dc8530ff102b60568e5282771dd497d83ca826b04ec0028134ad4717dc2258620ad43177c2de863323d2187aa4dc77329355a7e1af834715d153ae2ec94ea99df191467755b38d8a56caaf4c76d2bd15576389955caac70d44ab155918d8a5642465c25111954c2632a9308a7c700c49f152eb8e264baaaa5c6cd2a9554c630195308c2b10dc30a44c387c2130a8f0c58923c14ee628e93b8a4030ef49005355878a4d52904d6172411590eb21955eab9b5044ae654d7894a535a893d69f1ad9444e3b785989f87444c7e1847d224d49fe11e927ead3f35a42958b1ead3b16dcad1500f8506403ab4dc45b1acd5a66a979058ad2f00e496056958a8e072280dcf6d0552406aa97d52f1ecf0aac1538f66aa5f54bc7b556938c1e415ab48cc3918561494559568f875a2f02330c5f30cc15a36207935a90fb087c2aa46af82121aba413c87d104d5a2e052854d03915a267b282a51ffd2fde5a683ad17ed59e6b428f6aac5727ac2b589c09f773eecb154cd199a24232b38c36116795976a7f8878a9931dcca6485948bfb17f413d56598a3e3492b2acafb0a3e3452b28ccc5069a2c0aaf7d5ef1a5d4a8e3b992a30cd1584e5fe8c1306c62aa2affd577156e147455755778a5655daaf0d6892c6555b61719250aa8f055402246638ee6198c2cd54ff942653fcb25544997fa233c607509da08e3c9c14090128d5f1abca24909caa5f0aa41559018a9ff0aa4b3b4a1394263bea668d01d05523dd25cdcbff119e306a509c2a91e2521e6b388f268d5f57fc357968114264c52357c75325661d84509965d2ca655b43188879059e59ec3579519170717ec25286608d5f0cf443c82cf25120da4b3d8a130c8a1d6c3a9864b0ec22e0c3578fab2a5e1ac484e87330b6e56242ad84a50a2e14440ac821f2a8e584c1d0828f1736333c6288d4f0d72099c15c4b9b8ee619a4453888b0b3608dc11e8a8e8d5f))) (q (ReplayFast.packedGroup 6 0x4d049a9884d109626b443b8883223e24f44cb828f2d49447e44e873b2f61442e63d907f81e60b52775c0b101e1275e12080f093a309049b6859a81e703cc167980313ae24f4bfe89c301e63bac4e0907f138e115c2b0857907c60f941f389d12216447c08084b11e9610c44de507f8ade601a775c9d7127a5ff44e189cb046e27042b189cf0ca2191c95149d781e60b3cbfe89c3139e600c1f392eb138e2704323845720fd27461f183e7118a27024d7c76d019e1944307929691f3194495148ef865209fa473c241254523861b7889a91bb14ac28f89ff2ff227da46dc3e507d2161c2c4891b12ba27da2e6c3e707d226bc98289d681e703cc2bc88e0897708541eb40f381e61734bfe88e711f212ec46d88dd11af486c46b48dda52623d43b9865102ee08f491696170c0e19ac453888b0b3a147cbfc88ec91b75d9c47d88f911ba183c46d48dd91f623e43b684bb2ffa239c328858907c60f941f4929311ea13acb0b868b00c623bc47693912ffe23749c388d691df0f9c1f4851d0d6e44cc77594c3301223ba25dd7fd252612ea2e6c0f307c60fa44e885cd0d4613aa2e6c3e307d21734466c14909d917360118017017e48b4bb3980f0efa09241e2801d0046171c00b914103f645240fc960b242a0894466838305424c9c16383290ed61734ae24a17ac0228543b98a16ac031db43b78a108b9b1734011801707ca4a4cb0b9600ab8b57143908cd0b01f092444d49d18046005c05d89d0b01b009c1f1801707d213b427586ab02ad602e3a78550b0131c142a848d58eda183c46a42f5a12a40bc17a9042b00f0f9c1f4945eb00b1944b1749d193a2600e2dc85c70c9127461f183e7118a251c05796ab132227161da8f6a921f0fa429385290a36274448797b5138958d62939634afff0f941f4895d82d2144a079c0f312b95fe6360959ca53b229c3d380ee91c35ff425c40f3affa0f9c1f480f3138e1c4c2a8856f097103ce94e89cf11c25ff44e183e307ca03ccbfc8073137a232c4e584530c0e5d9c6f5855b3001232e3bd88ca81e7273cbfe89c30ca2033c079529d939e2384bfe89c30ca2033c03197ff138e03cec0189cb28da24f44e0823308ae03cc94e92e8b00709043b980f30f4a1e9c44488a7250e19ac2ad860f13a2600635195c4afff0f9c1f492eb0e2624f42a8855b0ade27044e580b11c455ff632f83e507ce039c25457fb843e085c0fb57f991c2243c037895cafef086416657f5833a1bfa39cd0550e72424abf9c2ef062145be073916ea4df177493757f1836e05040fb57ef849207dabf6c24526e554e6a7e9538a06b17943244fd5a06a3f9c17c8fd4a06b0bdc1819034afd72f8c550852917b143a623e90e8afd31cac392876aafcf5f9c296852715ad5f9e649852b15995f9624f945aafc70dbc92657e186de552abefc2370abe1f32beec55d17c15f6e7b8803520bd2fa61aa834317d15f6631886330ed55f5e1ae8bd6ae6f18d4a72869f2e6d5f56390872509e95f4e393872b09e95f4636193b0af9f1de438057cdaf8a2ad2b2ccb052cb234b2be5c12b22d9579636095e4af931d843a98700af8f422c36c908eaef71e04bbd57c598760d745f2413d848a04f40d240df878a037c052822cad232d545ac852b150957feaff9690af87306c555852b183d5f0636086cd07055efe3be9450af7b0a7c14d863f073d54b67f182f7206129fea968a7eaf7714ac55a57b9a08a1b5c82451fba3f604d2bdbd19d23015ed60b497b38d821452bd0c1b12f415ec611b855f0b355ebe2fc97a6af5b191c2b192a2af570d3c63357a983565b528dcc6110ee614a48dc558584825612bd3c1672a8149de93b8134ab071b34ac141a1849e0682bd2c77b0b454fe602493f8a8c7518c9ef53f985024fe22a4c63d0a9211d2b7bc49f2ded5c360538641053d5ac6b868834a80f028425184708fa31524b58478f8f1e1f42205c4f90bda1b5c33897a50016102ca038834a803511c24f83fd001e0044a008424af4b19c42ec84f90dae132442b88ad0d215e8e24f8424a817012c21a84f92816131ab6bc6c32dad4bbe11f83b3015e4bba96cd2d901dd486e3c0921aaf4308dc2af91ef15b614fabcfc6a30e5d5e7627181f6af37139418a53438b1e4d0abccc68305dd0f3e05a83cea9cb13d4a7284f0af2f0e1c8c053e58ce204449f25795858a470abc9c50f08515e4612381f681eb331c59f40ef81de080c07a578f8eda206440d88bb112a5b3437347ab8776056c3d5578d843608a40d1578b843e0e7abc4c0cf27915e1e2ae84572f0b166c56d854087230e9c96f81af07210e3e3a1838ea38f033c8e3578385020a1437347ef8e2a47ca157c2af0fde1992bc0c27b04f216f4a78480b901622a2bbfd2a1250d5d2e3c0974aab9706f4975857703ee5cac0fc530f8536027cae548b186c246aa403c267019a194c458930f01e51f8e3f18806aefb0da4aa547678eb61d9c3a994e3237d5dee1b897798d861c02bbbc5290b3952363b9948d27495dd6bba825506ca2f6abbac35906ba307abb9c307070d5dc64e089bf0051246648c891700510a2e307828aaedf5dbcadb8b20aedf0d5c1b18aceaedb18d423a4cc195f633041a18c7eaaab5554116554386c2550abb5cb3f06be34c2bb4c5bd0b6a187abb3c5c10b72187abb2c5c30b76187abb1c5b3084d) (q (ReplayFast.packedGroup 6 0xf8c1f4894d0a3a147c4a989012436243c35184f1029a0ebc49a446587ca0f9c1f4912509f244821dcc37523e907362bc81cd08ca132c05a83b889f71eac43b847d09f5132e28e89ea88cb073440985cb0b72171c2e085792bae280c295876f123e27945018461846e156c2b98a0103620ef447684ad010e27dcb0b97870c0e1d14a4d8a04877b15cc50081b10ab60f8c1f380b11f7e04bc67c872d2a7107362bc8813077a07342b98a00839b0ef442681cd07730fa41dc84f91ee50ee61f28f6e839b132c0e683b88807441c27c910087730f941f383e920da13e483b41cd83a2146c1f281cd09f20ee42738fdc877313e41f183e520ba024c1f2803508fa0fbc41188292306224c23285a70b5a1a4483a41cd87ca0fa447a84e720de07440e6851b046e13f41f183e920c2024c2c383d907d200d423e83ef104620a48c1889308ca11842d385ad0b5e100c24a869107723b8c3c748f583a20fa47ef44cb8a360f941f487ab012613ec01a847d07de208c414918310ae224c23285a70b5a132c34890f10d4627d2265c4f9099604447f784e70d22438227dc3e307ca0fa427d484d8ae6282227dd0cf09f2432a1dec8130b0a06c427d884d142a280c4fd83bd2436243c1d98a1110ee1eacbfe89832622120c4f543bdaffa260c1de892702ba148c11889db095a23d4066879313d61e84775484d89f606c4409855b109a23ee1d9931690ef0f941f48f9509f23e62426c2370ab603cc48788d70a3e146c43b95d9125a26244ff84ad049e0ef442680cd11360cf41b79369135121de013801d0046005c90d890512362454256884d123221dc49448d7921e03cc2e585b90b8e1704503897d13ee486c48f852913aa12b447689e5140a21de058932a909b235c47d44fb8362204c2ad8541142a280c4f5884d01e6243c4c1921b124e08c427d484d88ae0ecc3d5c3e507ce0fa486d84f921c515060d883e307d208dc3d5884d0a8227d4351921b09e2243c097814d0eee26441d887cc8a8308dc0d88541121e21dc90d84fb140d150622b823703621ddc2cd888310ea26744258540933b1ddc11b81cb07c60fa450386a309e204bc0a687cd0762420a43bc0f3121e486c4c445418a8214f43a284f9092d21362e58027003a16e401185c70b82005c48f891908ae13ec48280f30eee166cbc288830e8a212c43a849709f214f227dc457077a4d0432a80d5109a478443b84fb0a791eae11b81b10b0a072c01383e3002e0fa40bb851f140e279435184f1025e055c4ce80f3121e25f41bb934101aa5f4442a87ab1345267611b81b10eee0ecc3e648138ab60f941f383e92722567428997f92ffe1ad43a887590ec2056410f8217044e1564254899d223e0c74404902b141a27fc2bf89530af227d450a8457102540ae1f283e927225fe4bff959d0ea2144c10b899d044e0f9c3b084a9043e1d642ac85cb004e00740118017243e14ac491891b226624049bc902b123144cebff852b07ca0fa4289822707ce56743b084a91236087c3ac855912461ad40ac911f063a200440a8809046e06c410991331209487e2bc959d0d6a0f941f493912ff25ffc3a88513042e26740ac911f063a200440a8809044e0f9c3b084a9043e1d642ac8927141227ec90f894d046206c489982131305487e2e5802707ce4de44f5902b85d6115c8155133a87203ca88fc3e507d25ffcbfc9391121226a42958579134d267619e899c9027222c409911ea21708d40d881dca107009c00b81572ffe264a83fc7772fbd3f0e7ba82a520393ee6112876a93bf042416b49cf8d860cd24e5d183104652ca4cfc00d108a119a4cec3d713391c0e9be87032212120c7d4493f9f8624fc88484811f51263e013801702ae139c919470388f61c0a4b0c47d1f8924fe23c84871f711c0e2448fb88ad71c0c2dc83e30b820f942b586211e89188e171833506661d64bc5456b8e0616e42e0856b246a3c8c310908b12c21736142900c8ad73c8c38183e507d24e444ea856b07c61734311836906d60db4487891513be08ec0ae87710d6e0f4440c87bb11765094ad086e28c471c0c82085cd92c216e42e082870c42422a2b5c703131e172c01383e707d241e4841856b133e0bac81682db0b9a14dc8449053205a0be4a5584e7211d15ae3818f23131e15ac311835312c1188e381890f234a24541ac89608ad741041f4908307ce41e44c7905312c2188c1d1856b0a6e1732311c5b90b8203cc487925f06e240343118285211515ae1e3856b127e51b44ed48a38bb6228a4e1c5dd283925ee329865112f65ff44f149c18eb21d3c37e49658ef2588a381c3e507c6114c2dc80230b8e005c4b2864913820a7c3818cd0938303cc1e397fd0b72171c324860707c60f9c16b84b1020e23144f189eb13de090c3bb92c893430b5c16983c701e525964bc83e507c6114cc018cd10046171c14f80f3057e156c1f389c109625d9c84694fd078e58ac4b2833d068e487cbaf89a09383008c2e389793006334414f80f3135b0f1c16b49798046005c381493d8eb21cc2487d10b1396270c49e8237135a243c0798979139e27044e3c6532c75270e88589cb135a243c079897907ce4bac4e389cf1382194c2ae8647299126f62ae9352935b41fc013801d0046005c4de84ad2ee226b44e38573300d26b688589c3139603cc4bc855d08ae) (ReplayFast.packedGroup 6 0xe2c810490d84c624344b886b10621243648289750756603c4984909875225c2012c0250d1624144ba8263121225c418a83ad02a624c2484c025120a0ea44ba490785b62554131834120490e3e482897504c60dc44834025871e25c40128931120a25d413183132e96241e4b987c785b6409a1c7c02512621a2c131815306290096012831392aa261c4c297652d2500963458263120e25c401282fb02620c04812837b1205009696e8981004a156c2af897f03bb1c4c4404025a5ba260411b868b120e25c44828975035e098c12f81dd0f86203c012837b2dae25cc8d1897f0ae60bd2012c7c3101e1f1c4028971120a25d40d781cb004a0054481815706260cf41b8897302b60b6c1c7831c920f098c1bb83108627098c12f89cf062625cc4b8834305b604c47f4490584c6098492849018cb20b3247ac771275123b630788d691cb0da474c44bb8eb21d4425d839e91c31a8c2bf815306da2204387831491bb1ae40ad87bb100a22ec0c595630dc604bc9d048db802e1a8c3ac943b1db5235e12188cd8ca21fc244ed6db228e5582448c2bf05a121de0f8809d2601213635f86049027324c404c8cf18f9201e01e808c90071ddc9d447fd850a402a3f8c77529211f5e03893a88f9b08ec95694248f5717741f94017802e26823c9c24126591e3e3b993b68f0b0dec16b46918ef24aca331c7810b97094c1eb45c78ef258922e0c7811d3116e65098f268b5f1d6c39945a78d860ce22b5c29f07411506127889a8a7b1d6439944fda2323eb4240910c879f06c42b083b3079d119686690eb21ae11e487c4461847658ca201c2412b0a02cc5b743e9826237221f3c85727b10f96309834f2bf50f8e21584bc87b315fc27943bd8afe041c0fd43a3848636da109c76f1241005e0848016836b1db43f840f3876a555a013c35906ca095200bc0170ad5008e11b94b8803b06ecbf74017804e0f8c00b83e9003a008cbff84eb09da04bc23283e9003a0f8c276815300465ffcbfc83e507d24e4400e85cb004e0f8c17584eb0c4e1a2c079833d301e453a079c3d907ca0fa40118513042e0074ace87510b465ffc3b083e7044e12a41de87590aa2056435a97f92722100c49689a9141a09544dd823d036a0b6c18e88091006084c3fe8989271a0e8c079440387b20f941f480230a26085c00e959d0ea2168cbff876107ce089c25483bd0b121d642a881590d6a4e44295876f1212248c483890d07761c2c16d94e1100620143fe87d7271a19541d180f312090f661f283e90046144c10b801d2b3a1d442d181592ffe5fe49c8802707c6005c4938a15134e0d4427584ed0d1604bc8a586b102ae265431389b505b6538440187fd07524e32011c46107b2008c00e83e307d20534276402388060f6401184fd1329008e29e85410d6e100c1ec801d07c60fa427584fd0d1625a41ad8a11142e008c3078f970dc1150620183d909fa2852201c53d08060f6400e83e307d21474230895309da04bc0a68255300e28341da81b11b9241fc3e38805121e093c079898912de150447089a88a830d04add453d803a0f8c1f484eb0d46100c4a483d909fa280c11b83e9003a0f8c276814d132604bc503876f300e28040d8855f076a1f3227ec01d2465100e1ec801d07c60fa446643d987b2100c501946d003a009c1f1801707d213ac27684658d62055a201c01d08ca6034232801d07c60fa420184eb09da1ac44c7446588c251b42014461803a60021ecc01d07c60fa427584610d460f62230c01d07d20f8c27585cb0b72171c2e0891f0a561a8c5034403924e149450a43d98a3a147c49643bd93f6237448d401d92f2007212ec21f0349034e25984bd01a30374254401d803a0344c0180d28047194432989fb2ffa260a00ec57901a213dc2ad8027003a008c1f1801707d227ac28e851f0a3627d448c89d30d4615cc27e84f113ce097430389ef12f6523c47284ad0a82278a12ec3e307ca5fd422940d387c60f941f4825d01a60ef424183d91f4d09761f283e904ba119423e8fc109f23ed21ecc4f91f450ef61f183e507ce0fa420140d3891211ec069425d87c60f941f4911109f24412069c3e507ce0fa47d884f91f6d03461de80d101a50736328866281a715e4bff8027003a008c00b89192ff227ac29589f481a30f941de959d0ec20f9c1f48513044e12a410f87590ab2447c1dd81592ffe5fe49c881cd0ab60f641f18579142e11842d3823101a6285450689ff2f62115c44197db10ea0342069c1cb07ce0fa42ac82d90a5627ec5088651073e2242068c1b104ba227429e8745022e4f648f0885f01a2034c00645a784ba0f641f183e7124e24b4491891b11b61dbc11b81b108ae5ec4bed888310ea1e4c29e80d101a6045c3c293d888c35ffc230857f120111861f283e90a26087cace8759223e0b64230852b129a169c4ca82db073e26d22d3c217043e4de2230d7f90afe254a1dec3bd140e15e4230876f1405132e23e90ec88c30ef4503857f1292172c2dc85c70b8215e450195d913ca14ac230891e877b15fc4a4855b07ca0f9c36884cb121e15e42b98a03140227942a0877713ee0ef498b88ed076203744c986af0951132e368857f12920f1c2ad85790ae6280c500854111ad073640981cd099615fc4a444cb839a132c27ec57f128d13ee0378806899707342bc84fb0afe))))) (q (q (q (ReplayFast.packedGroup 6 0x5e00b813c9313005cbd441ab802e06aa4c3c0172e39261600b96c88e2f005c38b446d802e11b2362c0170d89070600b81c09307005c8344981802e32e24bfc017237925f600b943a92f7005cb6f4979802e5b8a4bbc017261525d600b91e292e7005c95f4971802e536a4b7c017278525ae00b93ae92d3005c98f4963802e4d9a4afc017234d256e00b920c91a7005c4694959802e466a452c0171149255600b91ec92a7005c8a14951802e474a062c0170189253e00b915a929b005c8ac494b802e4572014c0170051173e00b85ce8d0b49c412a45458d0a151426a493b8abe32a249cd64b1e2524de1118fb8920b16dc48248ed86c223b21f2c6b907c924d611e97768ecf1da43b34933847a46e2317c47d0c5d249e389910e85bb090c8d6415f82be0b72491c5ff2f2506861b781a09243059463946a78f021a9a34dc6bd0d35245622094008887047c221490b802e0adc012926081db090407649058b7e566a47fc3452a4d21a63b7886891c70394af8457d86ba54a2010c8e300420094148857c91c7098c1309251136e26c401085bb0b92192409dc64720b1008609d80250b76172401082910c92041c130952f124d0086010813b04c6098492885bb0b9219244d88647020e249c1528f7a804304ec08389ed004204ec12385c90f8e15fc46fc1fb03f2430464588c491bb157495148d988ae5a923f2c0b30c8e48623c9c7730f25170e295952508070d4446e88868043098c1309251004224e401285bb0b9258f4324952f0522249a010c0212c7a100c131826124a2009412f952f0b861f9449989152d1226ac133974913351f962dd85c904c21924b4c45c3804a16ec2e4826105220eb432490a88807098c13092510b761724324963d12b20eb4b4c40218b86098c1309251004a0a444d98403004a0a440108015284e098c130925112723dac05a89b08807098c1309251004a0a4449c83b3126626ac9448921121626e43b7852b0fca237c20189b08fcb098c1309251124226e4012968112b20cf41b489b70c1e1f944cd45c384c6098492885c3127226cc46c89ab122a0cd44d848d984c6098492880250042005446c80bb11be54bc48289b691b3098c1309251004a094c4db889b0ee625642be8933251224841b4890b1372266c2958d508b87170c1d6857c8b87170c131826124a200944a786530afa0e94499893b25122484b40836911fe254419e892f126e099c0ad86b90571170e131826124a2009401080150176170c471893b129623644918933251224844a889350806250a493c2612045248e1308f810166250a482c6530ee6295c8f848e384c20eb47c080af016a238a2e1c025056e0f1c16a457d84c240621cdc52b2501095e124857c82775c8c012c2570b8604ec4e48025120a0b3c25c413b8736095c01289050b8627e4131825f141e19444d68109020e259c491823b124a249c09d833d068e49344d249278b86095c507864713d1248e3ba8257004a24142e189f90ca20e6c12f826125b6547440d94ff121f2254491439b8b86095c012839b1366243c1d289c8921f009416789268b87009449380db2d7a0b3c2e1839b121e26ac1d486af1319243e1d283af0d5e262a2e1c94d124e009412f82cf020e042448285bb0042172448789cd0b8611cc4df86490c8e21e422695388b8716ec12f85c30c42598a487c025124e036cb5e8107021216ec4a995a3121d254e012892725aa206c44a93170eee253406d96bd0c96041c084890512a619ac01085c908e627b42ae856314164bac4a749538b76097c1308607050a53fcad19012929b009449380db2d7a192c167896b12b60e6c1218959074a5474323896292930a0480649478c1e19aa490c26306ee248249ac8ff0a562542499c93307520ed449c493393160eb4499493182d25b1a496c6a30dfd24a63b98651252a1cfa493c025120a095c25c49238c0e19aa490c6ab0621247e06793a892371944af049198c1a4b1a48ac3a5076624e2487c2610b7123d606788f4921b08fcb19490797ce22fa1cdc26304c20e6c1ce82210eb65af212bc02504ae241a484d6771df5095e48485c9120a16ecac9864904ae51b448688f7816623da486c8d9016a23de3238f7a84af1dec2e4802108e6098c13088f713fa4684997894f042a095caae839b139a282c4db85611b7524262e48905004211cc08385c90b7619242e18261002a12c408483fd0c421c0c484895f12d6406c323843b1e4d242612f82612cb9241e2dd85c904be170c13089070c92258c08384b102121884b2e490791c651b4af989ed12121dd448349099286009448289e10ca2033c13080af257a3d9c9e48907a5ba26fa482c0e70cbe5af2481c6512c3d009601287c78b761724324438f8ca2090ca8e4025804a0984b4c9593004a09840839698804b00944bb83a5120a25d219ac563262d0c4e3c191a0804b25543e38903066a25cc012834d206e0c4c0128377071e25c219ac33506e20c4e0128312866b098c12f833506661d4445cc21707ad1f1e131825f0f8e5f8c4b947c78f8e4a244b847c78f8e0dec482890712e91f1e3e38955130e00941a789852eca183c85947c7804a24144ba826306ea1f1c4b84025920a25d4484890d06d225cc1bb89870d7225541ba8903067a0094482897504c22614bb2876d0c1e1b8445c88012ac6) (q (ReplayFast.packedGroup 6 0x393427384e31de6262c3cf882d116e38da6a3c11516160814726822b0b16163c10e858d0b221bd439684e709c6396472481a31c6e4e0c23d84891c7e475c6e341159cba0454718458180a651d208acdaf0ce22c2c6d182f1040a39341818e271bee047c6d98e370bba045472981cf1b8e07c4ad58e49033a1b5c6d08ec327c504566d98e37060637dc6d18e27161639246a38823105e160470f85f90642489c08a4d478bba368c7138b0b05e20814726859127c6368401d9469033a3a4471d81f1085a371c01a83f28b0339246d78db31c6e164408a94691c7610b450341159b4236bc6d98e37060637dc6d18e2716160bc43ae82251c924f8c411882f022a387c190921d29b24d7208acda108762822089cd910ce208142c08d471972012c90584c9080e14c403b86d50226045406782411cc936ce1818cf91bed36be7218a03840a393425f84d909b6280a585cb0b1c5936a600f82a09b4738c417c82f71cba2dbe1028b6f1c9936761028e4d1b33139c7794d95a8fe38ea512ca29144a14745164d51801e4c8267cc20509ca393265cce4309f2351a5b7c4e71bed2c2e19e8b6f1616397417f8e30961708145854ca9a4ca09fa639c2fb24d92f9e5f38037006236725f3ce01005e36a25b7ce2d1bee0bf47184b239c8650846fb4a578212477250bca1706b20d4c57c4a1795520d545fe4a158076055a509c5f90c41284637a8624941b00dc93b4a09940e27ec71d4a0789f2465a502c19d011d280e2c6858f140a51f472149fb8b1e16442fb89fa93b719c433989db1c8527ee223842093b7529c713490f8c1a18445ac4903820e0b4a434d5ed17091ef6bb78d1d15f60d7463f47b98456087437a81a48cfb03fc01c9431011914e600c808c879b0d845a64205840a14e40e583cd029a281c1da8e30879b14e40e58a03040a04bc4fd855b0eba1d542c5858d0cfa358c6b48b1d0362194411887b91a3253a41e683b3103a32743e586b103b21cbc48181ce8f7327ec2c5867d0a72072c5018d690ca20814097855b0eba26ec50387b90eda22046b547b98b162c7443483b50b1e1d743dc888127051ee6118858f0b1635740ae858d1ac606c46b4818b0f721ef448781ce90d3162c1ac8c1a8cfb14e40e58a03040a04bc4fd855b0eba1d542c6867d0abe08dc6b28b1b0ca21dcc28f86fb2abe223c40f94e91a2e26ec503835d2c5e359c322979e8a7321a429c43cd8b162c7411d858f1aba05743ba85911aae19443ae87550ec60ebc1e693830d465aa439789038c0e1914b1048698ab608741128ea903f11bee0ae93b68a73081409789fb0ab61d8c5018da3174e194437d8a91029a281c4348b850a722ea42c58ba50a3a3922434c58b174a1d743aa8243075e5474b1386450a3a1cbc3518ba88df727ec2c58ba50ee6368c501855b0eba1d5428f815d047a16749db8889112a1bec5c289030c8a1cd237dc9fb0b162e943b9823d1b46147c2ce8889112a0cf450186510ab61d743aa87631376281c1ae89db1752181c37d420593f6156c10e82251d5207d45068a09174e1d743aa855b140619443b982050e6514e61bd93b0840b16344fd8ba30cfa160434586b10d46281c5d4851d0d6e283c434960d271214e410294c0941f0d6c5a64a0b847a0d74b064a099d52282c5044a0d8ab6089410e8ea903ea28244fd858b174a282e0ea81d31ba52826779855b043a27ec115858b0b1e16442598451089a38440d184f50d464e0a503c9fb0b16163464d4a059bee365472e4a0393f6162c2c685911aaa355c2af8b9e93f7281c4fd8a05140611347304a0393f6280c503c481248927ee2c6859128f627ec2374a039406281675184871d52377a501c58b0b2212cc2ad822b0b160874112858d089e36bc7658ea91bbe073c0e9812f02fe068c0fa8a990aba2a5a500c0490096351a4fec00f286127be02589ee93f716d42de858d0b2252c48eb847113f6004400c83fd23d610ac4fe8a010916376c6f98de30bb21134729840b1bcd28064fd855b1be211340e789ff825e13ba4fec9fb0ab6087411284e903ea27f47788e1b1dc237c476084f903a6368a4fec55b044a08740fa822b0b16163c2458ddb1bce370c6f193ed09f2068c6cc867d1b6527ee4fd8eb10916375a4fdc485090e37c233ec67d1b450dae19c833b06d60bb245cc55d23dd1a763b087530cb6195c34e86fc89775a24802433786d212ecaa783370e9e22e24fcc3772d011aa601c8cb08d3b1aa434e85ce93ef54c49ad49f593ea2cac28e8b2293eb147ca5e49ef89f205fc088853110da20bc42b940e87df00dc23c83ee93db0384072896293d751ac17748998dae10e41f688259052209444988992275279e15d874526392796b53833a93c71b0437e49e1924e1d444d1425d848a4b8c0a4825c93b71dcc33549d5929a068a4e9c05d2995273630d86190b9d27263b992e0937f02bc97f49bb8efa528a4dcd1b508ea18f439a49b785da0bca4dac6510c8e54724d9c88f103e5b2a4d8d05b05f6409a4d5c2490efa06f48ab857724b126a62619418934f039401449a591b622024d1c4cd26c615ccad849a1a7625aa435191e912e23ba24cec1b1046e5e124cdc24124f926562f391b093270264ae44991846e5eb24c7c56d0b46085c9b1498d847201c494f90b8931700bca2045fb8bf65b1209ec153062d) (ReplayFast.packedGroup 6 0x136410e86fd067a1b442288115039a1a5c1bd8808843b4ddc08941cf839e044c22884b51bc600d410e8e0d096a044c08a82051c9a1d543b184e71dca089436886fd23be06743398da30eb9089608a858b0b1e3eac0a68b0a843b044c228812f043a4ddc35587b90eb9087625a83eb2975073ebad8112838b3aa407680ad09f2081472681c51de6073c26d8de2838b12d4076842d015a13e40e28e53022a397436b83e6838b081472684d91c8503b66ca8112815b12d4089858b0b1e10b424a80ed038a3514228858b096a10b42c783eb0eaa1d8c729821d298a52c405686f909e2361409786d7039e37ca056ce53096a08140568e4c843b394c25a842d040a393410e80ad815a465c417882308ee366210ece530eaa162c2c787630df23b4c36b8d84838b12d4216849501da38fc2c8858d038a11c400c80112906044a0e2c225096a10b424a80ed0226160422884b5085a125407682250b02087411581c5034a0cf408a82050b1e323c1ba88cf1a15071625a842d022a163c0e2814d191d16060bb81131ca6160477981cf033a1ed436e87b08f6b3a3ca628dce8f630454acf4581896a175c6a5842d022a11dc91794651045089625a842d092a044c08a858f0b02073464780870449160625a842d022604543aa858f0ec6160437e870108a21aac6474581896a10b424a80ed022a163c3d8858119060dc45ef8c6d0f6630fc1678225995e089452747b384ce4bea2c0c33d040a233a24ac115040a1d542c5858f0ec616446518d711a7e125435586fd067a0ddc4678d1e892b163c2c8858b1ae204546518113040a08ac10e8d730b021dbc0438a711842053412081a50b360dd44478d1f103e22c2076c4b5085a162c2c7849501da1ecc3da93828ff72edc2958a948f6b12d421687b5022608ac2c5858f043a1fec6c28d45010e29dc9e5811300c6162c2c7833d06ea23d469147fb896a10b43da811300c608ac2c7821d1a6a021c534814d034a0cf41ba88031a291ed608a858f19311ece25a842d092a03b408a858f0f66073464c47b3822a163c64c87b182261d543b186ab14ae1be20e6c22b043a4f32076c4b5022a08ac2c7821d0b1a11f423d84571a8632ac0768d81039a4f3459641cd8b1e16342c58d7d022a32ac10287550ec608f435586f90c0e07346bf40ed8b1e16342c58d7d0226018c102876f0a5603b4596808714e912d625a8e368b03162c2c785910b0235c225ac1130b16164422784b48f5b10ac31247998b7e16dc310475d822a2dba36acc930a3a323a34bc1150eaa162c3b18d4f2b22324a146c7e1051916062c7859113e908960898063040a033c4cd41c588a2044e1028e4d022637dc27381131bee36847248a09038a04541028e4d1cba276c36d84e51a8d044e6d08e4914120814726812f0226089426c94a71b663972112cda1038a39240c28113044a394c71b802f025e282408a8e431646044493a87b30f5e16a465c8d92822736840178e49141207140c28115040a39345018e4327ae1ebc3d8882f10ae1e6443793f902261ed21f3c9db19e9089608a82051c9a38dc2eb843d24ea390c26c94a71cba27ec71341c59c9236847308e2d19f2071434b822507ce33e434b86d50b1e16043d68b328b03282467c8697022a0814726875d17ce39746fb8e3709b20c240bf85808f5b05fc3fd475d840a1ed47264225838a081472687b51c5a28240e28e6119f21a5c112852507ce04541028e4d17ce39746fb8e3709b20c242c0c7ad1c8632e4591922f0f5e175c417858087cf0c3472e422599f21a5c36a875d0b16163c11283e7165e05fc3fd8307061a054c74e839f1a062eca3fdc6b11c390f9e1028e4d0a560f9c3dac4e31cb90f9e67c86970daa04541028e4d0f6a2f9c72e84d90612390c5918e2707ce1eba3dac75d0b1e0894183830d02a63a741cf8a95075a2bc236ac22b043a598234bc115040a3934115858b0b1e087412a92710346139c72e469583625f7a0e2c1151c5a398467c81c504aa1b5c729868b0eba1d5439882e1a47a177ca0941c5838a053471681c5060e04bc4ed8a09022a0814726858b09ca054c6ce8e271c6e38c408b803127c6477c2ee882310521b5c36a87fb10ae224c1708b0d27b21a5c44e851d153107164ed8db70d1613c408a8df71c8600bc0bf811116461ebc3da88571166132434a84f91c7607147294db78d16081472684db294e0c526d9ce271bee38dc0bf89fa9b5f16dc30f4da3840a393426d83071d0936761028e4d1c86136c6fb4d47acce38da67cc6d11a8e1bd467c4d9182fe4f9267cca09022a39744ed8d911bee599c67c8e369b23276c504811519ea113471b4d4794121d543b186f91b3a05fc1028e4d09b2394c08a84e31c6e390c6ce85d724e92dbe5b78acc98e7342c28f8af896df04542c5858f191e147c6494b0b9926147412a4a098b16164421584b29407081426b8e4c93f7177463947b3822a4fe43cb879b105e1ecc50393d713f63812500d7690c9116065048e52822b04545008e490b0202b45018e431ca6081472684e31c6e10e42eb8d9d006e0fcc411882f140e36522c0ce490b0204541028e4d16de1cb42718591140251a45018e431c76396471b842d140e176c01b941a8b032c2c5008b6f1cea160470f4b6f96de0452500cda11c92351c729843f022a02b41428a01040a))) (q (ReplayFast.packedGroup 6 0x1a8cb69510780121d542784f139e260a9c78c5105ace63c7a811d6991ef60a94811502ba05625d2880c417005143fe1b2835f1a213ffe7ff82a72009332e1338ccaa1fb147c69a50fb929a00a400481a4a1ef18fc14e50a58096012485245f18be249a287ac63f045943ceb388b02a1e30aac81b50ef84aa2b3c2958c9ca1db2ff4b138c0ea1d72ff499b8c0e9f275a147c950e3850e425c7bc82a9204143866078aa90a3e302a86fc21d09e1436e1e181730d9a08ac1cc822ca1af2a845538357156d274e4e9825506c25eaa867d0471ed20aa480b50cdacc621e4865c2ab12113fc614e829b0b6a3fc285ccd39262e3422859caab1836307c4d98bfea16305cc36682e3067515162a284f0a15f17d436750ad8cf61a0c18a50ab9b1635e4683935318c542a658196291a5d420e68493371a7141fe2938b06a0ef2acc6d98aaea0df29140388c12a0db3e9c65b4c0181460a8238ecaa70a3e300238cc71d0e322732834c5df0c9141863b591bea0bb2b0c62d8c62a05700fc0d3500b8eda1b9a7fbc09d09513fd633d880909e1264e01f89929fe300441fe4fef8ac62a6a7f5c47922553fa63b087530df93f7ebe591809fbb17dcb794fb9828a00a27dbc97b0df13ec631a8972930302dc4c04fa9aa562cfc589852716753e9e59d8131177d3e8e9f584f29f33048c6d147018f021c027cbc5b308513aa600c8ea89f2b02b42144f8da4c65edc8b64f818f021ed2751c40f1d453dce05684269edf016c13c4f678d8e08b27afcaab169a04c45ed45c78d860db42e34f5d8ef21ed27a5d4292b553d0628f95869e5b162c13f4eff846e08cc5204ef3865208b2778d3430d92173a03dd4a900f53bae7c486d71f193b967fa8ff68d973d747b1847b1ebd10962fd84248d8f1b2c36385ce944b29e451245578382155a32ec2b7004a197432c81ab2afd3b8e31e822c9dc349fc49a4ed38dda1bcc1164ecb9e46422c21e90629d8310fc2198efe9d6318dc2e74ea9803e05d2165c2b7004a0f1431b82cb1c213a8e94984b89d3b1a0c8a94c7398e63432747c021018a38ea287c05d0a1d3a1679690ab087642ba67bcb8d075a33da730ce611d0a43f436d90f29d0b1b6436e90f69ceb09140f947978f2e42d2519c0b5016628ca732cfc52b863ea2730d0b721661b5c8574e5d8e661d6430280c49cb31b3c5014e55814a516a729c099017522de3678a088c2b185445b48ef8c0223ba726cf2d1fd642ba724d4170d060cbc50485ce9c870264acc47978f2e43ea71fd0ab215a11e48584e3b8d4a38de3bc87309c6309fc4bf894f045538b6110821903ed389e603851d1801387e0f781e904553876b3683869c37179c9f44e1192f612d2706c4a9097138162f38648904b1b5c41293e2817f010405f4e01833e065c44e4df7833e065c1154df38602416a6f8c89d017d1d0e4bf822a8b4f047c0144503820603dc1154501910e220c43288750a02140c3a182090a7d05aea5682e902d6169a397c0c50e5d379e44e80289bc725348c64ddfafce09526edc01b09a9375e05480289ba71c5c2a84cc78602423a07accc72ade03d22d3c5a7067217d430e4dcf9296144a6e4d7110a5d371e438852e9b871d943ab86fc9b771b5412a4db78356073a050c0a501421ec26d9c51b0a3e2aa26d1c68305d536861cc82a09b3b1c5c2ab42a387320a8a6ccc71303911b5636a85270a4232b26cac7810df9364e7b4904303a63f5a6c2d01f1b033ddc15490929ae7070c0df80289943146c641450f8a1e328265cc03f0326066444e8cb9017a07942c74d4b814a11d26a3c51f2c7535161e18167045526ce4d995249a17093406d822a936326c47ec4d0388d21c6cba184a8866f0b8c19b4cf98a3a14ac5964cf58bbe5a8a65cc021113a00fc4b480bc996b15b49b187510b4532ae2b785a29217242c166482d857e5c3202dc05b00ae08aa3cfc12b0d12513a3cbcff121be3d04655879f105a1e5c23b90d68f2f32ac3cb882f050e00bc0be90f52eb2500c87784dd21fd32ae0258287086e32aa658c5d522c932ae0be802f00f5328e028807f009e163261fc5dd24f130860f2822a8fb31db41a7860f268a1f643704be78e2a1cca5dbc0a304552dbe1249272966708ac4bf8a708e031b043804b2f8892145a586cb0d16472c8c0c2817f1fad2c8e78b81811e112c36b238f2293a745445e9825506962f5a056c0ad13a52c2e0568cb08d5302b435445fb815a17ea4d0c0ad13412bc605696ee94e302b4a8840df815a037a504c0ad2fb1281605697ec940702b4bf44017815a005a4edc0ad2aa9257e056930e92ab02b4bcc48f5815a5d4a459c0ad294122c605696c0913b02b4ae94809815a5bb233dc0ad0cf5200e05692aa8f7302b4b5047b5815a5bf23d8c0ad22f51dae05694e28d0702b43414763815a4dca3aec0ad12bd1d5605693808d2f02b465a4591815a4d522c7c0ad249d1636056918a8b1702b49124581815a47a225ac0ad12a912560568e5487cf02b48be4367815a0d9a004c0ad001101a60568068845b02b43b5422b815a08b2112cf4b1e86121c780421d815a5bb4a8442058d6204f20e7c97b0df9073605681e52a21071605689d3084904562eb83f2815b02b4724411382025252076c109140902b608981c514ae071408987630eaa081472684b501da10b405684f9039e) (q (ReplayFast.packedGroup 6 0xd641a08adf15ca146c574494992923c8a9f2c127074131a66348acd069a2f629ebd05305fe423a9e6c3af206d4f2e09182eca793198c2e080c0a15342a437f927920d21cda854d3c921ae18948208fbb1bbe466c1d7907fa0fe42a29e4d681097947ae24f8f44a1fb47ac87e53c39b4607f408f84eea1e343c47b453b989620b5a9d7c4f10a8613d29d0d63307a257a46c7538f8a9a13ba9c6c719073947ae21591eaa71300849599022a6d3515c9b44d0f9a22183c6875381a71e30e29bec70f0e654dce84693731ee92c2e01d81ed03ce2c2a9bcc6c10d5e1de446d822ca6e70aac829536d8df220244e65023aa5e408a9b4c5bd244e2402835c5df0c3238424c2cee3130a10449955029860e24127ead06b05f240a24d8cfd513614d9e81893d921094d763078b7d20ad0ace05a82b2a6ab2bfc28e8b06a4bf087c92f454789ea151c278522f8c6a496a661c34d198515660e08558a43f0954917825517a60d445504cf785da4c3445941238246487a5bfcb7f19ed2cce12f832716650bd67b49039090e0bd29a1c77f2ef14b561c3837d0efe4b2636186f8a5674b540d5522f86ca4b227f9d22f25653b965ec835d15512fa61ac8be88d971b2c772848309123fca996ca53143a147c5275321996e2b6428f8caea37f46fc990532b9dc611ba993cbd7266e2f8a647cc93159a147c6474c3d8ef21daa499cc9d193e2b3c4998c3ca6432b3c1af8c7ea63f57ac33f9111824e048c88882e8992b095498f8bd90c1e325298fc6132d7d49a6934964d183a183460f45478a8e1352988cee308e92fd6013834317e918f61ac835306822b7231cc6390c7a1604bb451bf86b20d4c57d51a78efa469a771c6391dc544868df877d0e421daa879c715142f1df4116418d826206324ecc9d9142e43cc63e50d7a242435c988931d86c656da988d7d7180d4c3e7ae837ca617147c5ef53058f6a3cb24adc69b12b63eda68fcafd0a3e347a97fc021096943f687e8d38a5c3047cb0852dbacea306a96ac63f0c763b4a964c34f159149863799260a57f1de488a86f8a57b183c6bc522f8c2648bc69852b3a45e3012956c97b12c94aae93c9068a54f1de439952a5843212a294fc4491c193d9e1e18f669baf25fc6eb52958d5e280a940d47d09e149fe2bb81fa8c6318c4834527d8726507c17746e9a3ce1ba292ed27d156a4974602527daa865daa93cc5bd0b6a18828f5d0fd23d62c7293bc7590e9e1be26d7c5bf1b5d15162a28580a4eb45bc25c4fb78ef23eda936c6532c7d243e4878bc30c262d5a934cc091a7a183c69d525d86c630ea1b0c3612c2548be308860d180d44a65d3860f175144562f2872720f72824324506589ea13c42b684d4a0bf497412a4f778e060e1c7c388ab224248ba4b0d12912c244527b8d4bf0f5d3db67b88f7720ca12047b64f7788f211f47bb4f719ee2417c243907aa4c31bb450481aaa4bf085c0f94825887a2092651c01919451f6635d87d88df7147c37d49bf876626fa4cec55f13390dae0b3836a881710cc20549838042260a3f3c5ff0fcd2d7e1d78b5e9f3308a47cc52598eea4a9a482c5c51209340e32b8d02922319fc4884d0b878a342a5f3c77d17cd456634391589c37113c70d416d82da5792491c05d1245267e1ef899ea49f18d4a72524d82121732205c5d5081549163b692a4a41b009cbe247b98d9a54ea318c6310f71479e00891e68a73004429c5199a332483291ac2f9205d43ce1af8acc9b3b43cc6ce52338b7a00648e1522fa6b657fa879d0f306be0d946974d9d980630e41b18ab293b3285c5ec49778ab2136c6ce492bab5225da489c92b13b224942938912a45b38440d58dc28a2b57fc3748515082e54d2912cd4b0455487e093822aa41b2bec1a38ae0a41706fc2814225890208928f8d4ab20a547b65ae80d51759348e58185231a452ece54c8523176547ae2918d5c9f473e8c18a51e9929614528f2c2470aea07e283fd55320fe2be28f1c23d15f53d3649381c89e033d34780847b1e0d3d36244847d1e994786276875507b915162a284f4a1fb43f428d8529163143f687e8b08a3bf24c40b4946903513bc6778822ca3bb25ecb5451d3af4e093402d8d0b238546f6af389629f6f25ec7db8721045911c60528470a373016c8e140b9816e02e401451ad82e22602362d44b0d89469e389822c8fef099c3fb93968b9b3c8c2e6908aa3473c641409004a33740dc82b82871e31465e81b90050506415a8c6c77107953cee79f84331e753cbe8f28f2e8fef1fdc94c458ba82e162a8c5d5832a624e4287fc5fb1ee527de4fb958286c343fc57c8361162945f6b6a84dd2f6545ee01081f903f600ec4bf501f9eee0a9480f5165843e02a44a74b538aba158c5a9515d875a2d825bcc3a507662de28add67f2cc545661cb812705dd2d7e1d283b316bd45461d081bf1b460e727e1cfc320a5352e0e08d4aa28f15fc0fd51439566300c1a48bf0a2771c7460151339586099c574512b84ce4a62892cc0318722fe45aa87712c81332e2b0855f1a712f86618856116a92f765558c1f18364ee460b49bd97b62f545ee8be3178a26f45f04c4d9812332c626511f9a6a447c69e5121804e44841a9835b160d448689082548c0b1b24302512186ca0d84565511f8a3a34e2888c3c10455274e8a889d2a21f00840d58730a21b) (ReplayFast.packedGroup 6 0x18a436089c11fd21ed478b8dc3164601bc99682cf243a0964801417b832205ac37f90491e2e0b5c0bd8ad7159609b4467417b8dfe3c5c0c1817b02d60b5c16880db0c3600840c88fe91b861de437e897b0c521b0499086b513821ed430384950a3e1dcc6368c8307a217c440e82f51116156c8f744958d6a31bc2f88265059a18dc823864719390646351819084d3041c867419182d627047f486ff1b863c5c824819105ae1e043da82691fae0bec8128da3089a4b82134d0490da209a427284db207240fc2ee849527c509a64e08fe90f021ed46e1826883231bfc8248f1702d60644368842b04da410c78b859907b63f5a2ccc303206d0f6e2728599006240e2136c0eb085611342238107207240ec7b485dd0096121c664419182d61a8c4e08fe90dfe370c303861b1e2e2c8c824817b00de00840c882d70f021ed411686b50d8225ec31483db0a3e23a452c88eb0be209b417a84e509b640e4406903e85eb0bd482445f185121f8c18f43db8c5201bc82488f314ee23c452d826909ca136c81c903f0bba4f8c33884f9104640ec3e9915504da400a134d3c305e5064635186ff00422c8c0b5861b1b863fa44e081910f020b3c3da822d243a1b044bd90030c5209661ed851f04b209b41348c4487b70b3c339825984b2412478b85f109ca136c81c903f07b620362ee966527c519ce1368269188d17c68248f1705eb4f0c812867304b21134223903920760f6c2ee85f127c506460b586a31e2e01b40c8818320922c8c368842b0b321de437f8dc31fd227043da82f48b33139426d9039207e17743d584958ce23b0a17ad3c30c0e1134256810705ea35a468c88cd1aad0646591851f0ef241246e186ff1fd2270421587b5045a1b040c884e509b640e481f87ab0ce2208c42b93d9099240940868da28323181c9e1844d095a041c17a8d532caa235c6af416b901a156c0b584951f76064412a8be315421dbc11e8599111e207cb658bd715422f8c11e8bd904aa3eec3128be5192a3d44b1a80710ca628e41678bc4832323fc0b584951f7606449eb48ff82d612547dd9040892b06440b584951bbe410412a8ddf0c4a5f1a24ac16b092a50748204495832205ac4068fab092a503c013835b06822bb48b684d709b60d6c3128b3f1e72184417f82fd1ff912560b58191092a2c5456686252f7112560b58fab101a18941d1cb231e2206d626d947e832305ac0c88fbb074606d45ec43a382d606447dd880d074606d60da904087473eec2ad8acd18262aa4607876f047a0e8c8898c0b110e23fc57c419182d6203424a81911bbe51020c8c02706b60d04576941d03223eaa24ac16b101a41047d584d928fe1894788416b901a1a8c37f8607092a05acbf58be317ca156cb16864717b505ae24a86a302d624d49eb8fe91382299c559851b14c62aba533c5290686509c7c08bf0892b1a8c37f816b126a203424a8a6715be2b5c303855b15b258b4572c647159d2b7e03a8f2294cf3fa44e08a6715ae298ca324a678a520d7c1a68c871f0231ba24ac6a31b863fa44e0816b126a20345338cc71e463f8414084db09ca403424a951894cf2b7c3c08a6695bf08b43da947494cf0d641a08353139d27660609372892b51fc973416b926a27643c084952ef61b0c0b586fc892b31a49fc834106b22b7a0b5c93513b205ac5ec8aa906862fac1df849482d705aca20893482d724d44ec878102d627047f486fd0f6a1b046348ae521c105ae49a880d14ce05ac8708aa906862be60c88bea82d705ac49a4a6798d206446474935a082503c49a90e114c71b049d849358d4624d45878c8e926b1a8c406893500421bfc93c8b1314c61e0437e897b0bbe411c3238b0894c72c442ad88cf15f124d63518f17101a01bc37f8fe9138224d45338a630f020b3c3da921d18a2476c6674a63a79a343249ac6ff1fd2270428f89350f021bf43da86c1199a298c167921d23b6313a49ac935161f1b043bc86fc926b156c4678c72901b50e4854947b101a2c3c7729441036b1a2c0da825517c62a8464a8be50ede08f449a9635110e1d1ca3b41b5a1ae1a2c0da8c2f156e2acc55a83450c1a5b3c551943b143530be86b83bf06ba2fd4366954b26b63f7c8c0951b21e652b20dad0d7185e2adc5598ab5155e1834b6781b514360b3c54f4c2fa1ae0d749068c39185e1dcc0ae877d301e2d640988ee10b96507a772cfab1f76377c788802706b6466ca3f8b3f05fa13843088fe2961f2034a3d942520812036a1c880d159b3b940138b1506b62b32406d0a9287251ec587904087472aa411e8c130ede2f6434583a3101a2ff4c079536961f3eac7dd8ddf1e2251fc27084cd161a2c545888b0f06b6410c2ae8b08a8ff45b48aa85110a261804aa0547ba87218920b5c34106b22b7c2f0941702d551d63608ae4a8cb146c2948ad2a8833c8c1438281211640342f08a12a8770b3cbb04adda82e178437886eb2b72188411685f90e4242724e7cf5d15b912562f0816bab721e6431084950bf2273c38a816a8b832a142e08aa6a8731a8c85454318d824afaa13c3550a52300aa07cf17281e509678b843f20893ccea9580750c223ccaa10c6532c5d507e1ae906ea83b009c312835b162a2cfc308908a9dcb3b9460954138f020b5aa07c43b086a40e481d94038bc650062fb8620a7f32aa41a18bea95cb)))) (q (q (ReplayFast.packedGroup 6 0x476a1d1c77d1e2e01bc1e496811e223c5c0378a79146e0e8ca3f9043099a157c53e43c98ce60f5c1298a7886875a0491b430582c205ac1828e450686435cbe683c904aa2f8c4ab8aa1243e08f43be980f16861b6434586eb17be1adc0ae9053075a0f5c5ea821504a61c5490b8a3905a60b0c28396cf052e0ffc3038f670bd2114a36cd0d7301e2d0c3be8aa117c60954be69053075a0f5c5ea825317ce5efc51c855b0c8a02bcbbf8e230db205f47e48f4b1ff10f260b0834321ae0c141e4980f150a0ed482946eb8efa5d84366954b23023f7ca568715058e08b21e4c34302c223a41ae90d7301e2d641da877d0b96291496985632ee90d0e820830582c205acaff86eb060a435c40588e92d1a5d849ad8cbb0fc60ffc16783c9156e2ab450d86dd238d0c160b086eb2bfe05ac1a1968d2ec24d6c65d83ff060a1ea43f188eb154e2ab41d78243136a5f0a3d4cab3186e300c61183af047626d460d4305abfe460416c82cf060a1f8c3b983c9155a2ac450d86510482033c428855f301e2a121e4c773047a14ac6138c35148a194406788510abe603c5ac430598722acc61b8c230ca21db4520957d25a2033c427885510961ffc3d4889f235e03c49ce866b02fe0aac36b83048687058437595ff06860f243f188eb156e2a9c1d7918d0486207444597c324f622e454292d7156123aeaff823d0a56301c8d5881d11165f0c93d88b916b24b5c61a43c98dd657fc61c8ab3186e300c5f8876d075e463440c881d100a1f2cab182d905b62fe438a862716aa5f0c1e780f31862156c26681c70aa90d0e1e481610dd605ac47587e3301e1ab41a18a85076a5f0c4c885630ca24b4c55684ad14350d0e0b087e30dd614ac5ac83b502625f0c32385630686581a475c3c902c21bac5598c37301e1ab45aa83b502625f0c32380b506863fb47a58f8e86871924726863506850f260b086eb02d60f2447587e311e214ac55382d7075e090cbe189b5095a2ab2478c161079223ac3f186eb2bfe2adc60388f3047a46ac96b881d186a222c45c97c291d70584375816b156630dc60183af04760b5cbe189b5095a308a1e4c3c902c21bac47887e3301e23cc29588eb150923ce55b8b59047a5f0c2b191ef239a03ca478cc39301e2d54475c3b51cc10f260b086eb2bfe05ac1e4817b101523a661c835d1565202e4058ab7068a2a8a405c35d17e91bae12a8be30a562a821e4c1612ed257fc0b586eb079247042fa85f7247e268c288822909ba0b5c2568107222a5f0c2378f76879305ac0b095ff02f605ac0b086eb2bfe0f243f1880b119b411c406c6472f85202e91e85f50bee14440fe82f2879330e45598c0317e20ebc8c686b902b60f2440c46ebabfe1df433986eb2f861f8c32390468fc75eec61d46eb8dd630da3e9c75b0e611baec078b55076a42d43238c1a8ce748f41eb8217247d05860b0892c8ccb0a445fc434389ce13a471f416182c205ac303861b0c320d0c72286650ce62f8c4ab8aa117ca08f43e986eb096a192cb2147d393823fa43e98f5d27a11f4e4e08be50f02603c5a187310c8a2f6c2b1962c8ce719941a186a327ad19961a190408c7b026c1a3c2c32ba10d0e0b58161068e0d0c31e8be315424f4428f817b17bd18f635189c11fd218f4553833f1eba2a8a31ecbe906aa05ec89d434382c20d0c5f18aa10a3e298c5ef43438f020d1c3038161301e1a8c4e08fe90dfa1ed436083431566199455a434386862fc428f8bee868f1a8c3038161068e18f45598ab5301e19965428aab0ac6272432392a08c7b0d1c3c086fd0d82058431e930b17c518f61a387810dfa058436089c11fd21ed4303980f25b618f428f8c2d16a2191c2b18667273603ca31ed80f0c0e30dc5f88c2b16aa191c33388a1114e20143e595cf01e62fe42ad8be68793201418e82d905e50d1e303816107922acc55a8aa72356206c44a834715550f266e18fe902d6186430d816107922f8c4ab851f17be1b0425a43c98c0e05843bc86fd1e2e1b040c1913b075e0f2496d881b112a18f428f8347185918f61e4881b112a30dc1a3c6470ccd058649681611c8a05ac30d86192082252412f8665243a0b1c1a386eb09690d1e0b0816b2082252433296e9243a0b1c1a38781059e0afc02b915504be186c37e897b301e4fec66886351c190d1e31e867315960d1c564467386be0d34633466582c241044a48e450d8619943c086fd0cc60b4c13a82c7057e4c1439085f08ccb1b0c0b0816b2082252412f86190c36391492184b48be3423480e82a720a516e606d890082c305844964495a1c616e20b0c6a302c10d4e33182d284db089c48041618c0e09b43c0816113823fa437e87b50d820d4c990849515ae603c5448237159e191c2b18599a54247ba24ac34d18de147c63643538f021ed41a0835915d22bacc078a8b076a0d4c50f92d30ac62b821a9d80f15160b3c55d865313222b8217ac4e122d909b6351816113823fa413682f515960d1c7ae8ac885eb0d7c1a68f5d18cd09b67f4816106a60d641a089c1139d0586351816084b3194c133866510160c7a0c8d1552a825b1a0bdc44726b505860b586ff0c36181c6e18fe91382064478b80210ef21bf43da86b50d8225ec990862902f6096456b8ac915a605842f882f504ce156c55c82cf143a2b94bbf42598dfe186c01086fd12f6) (q (ReplayFast.packedGroup 6 0xd0c22d813d1b3a5a04c0797bf14522a6457980af075a03047b5413d860a0d0c1ed845b16761894215869309ee14c44388829027a33bc32383ed20711a4e1fa90468ce7550428b45c1820e0b5a22dc06d060a0d0cbb28daf2ed218940348737062e15fc26d8155028a1704823845b07ea1b1428845c19b3a0d940c296811b1e481c6b580c10c8e3c1a22dc0690622411c1fa841722da0bbc38789592f7e0b421facb310c8e4e0a1edc44d0c490d0e170830580d239fc03489650d7e0c1431085df28950c161a1892500d2259436186bf0d7a1d6435287792c9201b4a0b861b139a0c14b4f8b0313f21a9c169821504323a3c31b82cd07424c1400d97f2868701a41a186ab1382259435f86210bbe38ea1a1c06900da5f44182835f030a0d346628cd913f24f2452d80b31df50c16034844d04090bd634c85a90d25081635586d105e240e48248f170bba4b0c9f1413d9e6a43249f190be80db01a41028fbb2bfe01b43f183050d625f0c17a813d15090bd63238563132202d44e486510ca6221455682f5153d0c1603682050fc601a429595ff1f761ac4be18305027a2d62182c6470ac6264405a89c90ca2194c4428c2717a20bd6423840f22de1154247406d840a57fc61c8ab300da0c1436d86dd06a206140c08f0b17e20bd47aa430580da30dc559820518723eec03486b12f86191c1829681180612b411d891b18450c1652082d70166603c060816a84d34e748e292d080db2acc1028c392bfe3eec03486b104d21b6c6ce8351030a0604787877d17e219cc036916c84d3081461b82e1119908160348e7f00d209a41028ab50a3e1baa102c60704d201a44b286c125b6191c33388a71152222c40f83050b820f6cb40871d29d20812182c23d0a3e47bc2b1845a84d301a473f8ab300d209a41828c0e84d3181c1348ab3030a259c0348c1b07ea5924b40897d06850fd661b8647148202cc94e866686873d748a1426980d239fc034826907ea36cc34e8343155d1a76294834321c10fd61348069181e2acc182c523068630aa134c60700d2111c18280eb004212e434e83f504d22ad455586470b835dfc2b18205840a2a12134c0eb0a3e09a428f85c10c8e1b64bbf45c186864b6a1fac0eb0c0e2acc61b8c1b2afa02cc3238667114e22a43d3881f01e224340638c0309521e0474c91b301823e3a182c069060a0f6c25683f5156a2aac556865111ae26442e043f580d2147c1fa86eb868630b21fac51f047a01a41fa86470cce229c44591ef0db3158c1a1845b840a2d421fad2db182a1b0446b86ab1b2a2ffa1edca1b0a3e28fc1a1c6c112c90c165598c371482306c32386671152207c23089f9180509a661686c10d56504c37e417b82aa3ee20b5ceeb1f21058684e844d020e3cbc2448f6880d305840348255060a09a456c860f15ae05ac1a190d7243e05ec1ed905f21150f6ebb0968d26b60b3c56883ff238e28720bdcad902f6252492385df15ca42320bdd21f02f61a121a1c16100d20954182826915b2183c822904102c25da4034826915b20c140b5868506860b845678647213a51fc22684ad020e13342378f8686870d0c50e8ad9159e191c0598f8f07930b5cc0780c0868748f491f82ad842e226c16b426982c201a412a8305004e09a465b852b208109a60b0806904aa0c143078027208a0c140b0802720820584182802700d20954342852b05c209a464e8647273109a60b082e1060a01a464e8647213a51fc0c1c4e100db136c39b4069860a05840368069004e0d6c59f406980da05841829041166205ac0348b3f1676060c78897b928fe136426684dd20862cdc229855f081e4554b9e8a9b132e3e320c1c16100da01a459d818307b62c7cb408b05075e0ab4147826883072cfc8208a7f05ae603c9468a9a80d30c14036904100d214ac78b806f14fe5a049e68d2c80d30c1478b806f161a505c036816120822cc46c78a83224e01a42bf92d7208615746c6406980d22f0c05a8f6880db0584182806d06b6009c59e90d7301e2a740c1835b153a0ed451692d30ac62c82179d80f05ad01b6182904100da05840b582f30c1e41141a183db208e191cb4083c887b7058417043c9963a2bec47684ad162d0d0e82082d70efa603c1ed851d0686411c3238a2301820f221edc2d7301e28a49468a9887932a440578f68868719cc81b83b50ff50bce820806d02c205ac17982d7160e434c1d78b21136a12b459542f3b01e2a741da903683070b3c563865313222c82036c06d060a183c2958161208a060c17090470c8e4f3468c418382c20c14036860f208a3c5c037816b0efa0f2482386472d02060a034c0f700d1060e2958a6c80db2c8c182816102d63c5c036818305e60d0c16b845b0a3e13a481c83db208e191c1fa9383104613848b68857207e452c9ec902487b713a4a0b82e1222a3c44229860109c251fc93283a3895a10a21a1c3051e2e01b40b0816b301e0d0c28f83a309ce13a42709047207240fc32383f51046215c9ec90250fde531a179c30502c20f6cb57980f296a0b847888891132e533c179445b9a5e0ebc2568d6b136a35e21edd0491e2e505c0b0816b08561b6416b82d107b6036c82180691ed2042c53883f9207213ac243938308b613346b346d99aa20c1478b806f02c205ac1a183a3208e191c9c18a6f059e5d8462a8cdd04f2) (ReplayFast.packedGroup 6 0x3dca38ecfe90bc256e2352c5e7233d06d603491fd282e1f8c0da8161282a474a0dac069034e1a941e482d10fc6052415f81b507920b443f182bf0d4a1c723f1cf110d4b1894071c6a501c60f24a0b806923fa0b4415f8161124248848e981670b7a446c70281b5820e06d238ec0c103691a960718f108cb317e48e982d68c473fa432c81aa86a71c7486740e381c601a42fc91fd282e474c0b0c3c905ad038e03483c905a205840b280e3088e01820b0c44d00d20f2435282d10c360b5c06d86190d6648840bb816106a608143a9862286a7069c16882d701b60934a0b875d06a5188e0d380210c451a9622686a48f531d74102471d829a274a352c3c900d20b5c170817702c2041c29a4161a13a03ac2158f2f02c2176c801948b1e2d16462c889628d3b486c03446998c32186c311c165044e36dc4b186590b230a6416643c98a8201a21b0c65f22de039c9df433788824d6a187d305040901ae3b585ce80d30cdc0348e7f0b2201a41b0833700d60c3c1e48fc286c301a4035833706c216421e4c6a51fd227041b087e30b810d8672286a51fd2177c010879b0e3a18dc835433780d60cdc2c883c91f860ce631b8e04866f01a419b830f079201ac7e143378792164419b806b00d21a7434c836108563d1407e968105a222acaa58623067259a410286b31c1216cc9764339aa961084a6e85ff06711e469b78fc286c31a64034806b066e16441e4869d1f865a0445583612a96188c2298e09095a517400c8f968e1f60145a7469985a60adc035833707921a62359d45d2b460b32355c0b5016628ba34cd08b1eea3c8c831869920191a7679890c31f12428485d8699056e0b4cb4082d08d3309c4a7a87db016638522dcd80f2885164603593730793041c1e444958d165b3a19bc625089a0b840359373020e01ac820908d066e17c2204c65f06210cde8318f2305a60adc312842b2ed21e4404d8949201a111c8388fcf0fb620dc41584091146124c2399078865f3c8c21b90708623039c166430f857e0cb41688337053a48cc14d41b5892a433a09ed61b1a7101b687090770a52148c615406b80d21ac4034831700d601b4788813d00d61bfc036919b061e01a418882e3036a0e8c0a98af70a5216441978021282e5a043be869d05a609dc163822d018a1c4c1fb86b308a61c942758ea328f916460a98b8087471b6c36e9098861f01ac0368f1100d20c5c8aa81b500d61bfc45580690622047c1d184531f5651fc26d830e874706d4035806906221bfc455811f09ca0c3a196c2bf2f010c3e38789ba850308b42fd86ce8207006400d9695015902460b783a308a501de00c81c900b501ae034806d282e06d403b85b900d6178430f85f52b4a491cbb4909d0a6a0a047ed8623115602441878395142d01ae03b81b500da01a40358103213a0c5c04882819ffe0a04789410380d601dc0da853500d901ae03481b500ee16e435585f92eca5da4a0b806b0d320c5c188803f023e234c081810705a60cb474c824903ca44fc2c8827e865b01a42dc81b500ee1aaca0b976506220c5c01f811f0f52040e45582d705a209d419681031bcd1aaebb4902328e60afca7845b980d21aac03485b91fd21fec3cd87ff2dba17023ffd239062d1fee03485b91fd227043f185c10b711f8e3c096dd0f6a5ba490e82cf27f51ea606094cd059e4bc23cdc2050f02198c1eb97f705a516e603681b500ee0d4e81183530a6b42748d182ab1df60a047b2435391220afc1a940778bbe01dc50085df282e01a435289c11fd2008418b83110e3a41ac01f811f0b8a18dca7b8f5d05dd01de17087a900d2177c010871d0d4a1864010806d282e3fa47088637138210ac0da813d00d20c5c18887fb0042384431b811f0c6a171436882f125fe3d7495386c105de136c1d0821503861a9c0aa91990b720b5c014915501d6011c3f185350f3601dc77d847d1e3d01de01880768a6b224c43882f50a6a421c27c90748ff75a1c82547e38a3e0d7c66147a980d20b843528317138213949534343854e405a0dac343036a0c5c034471d8c4a49e495646c5843224022dcc2d10b720b5a34cc2c7120506d60da806d1e2201a436286990dd7054ca214091807e041c0a98090836b01a40a981b505c2510c36cd0f1208d1b1644882bf2d020b4a34ecfab173a51fc1d983ad09b641fc5f38cfc8d33466c7b4845b854a405a1fac12305dd0c1607b8103001109f61c981c8840b0b5c22d82d0836b01a44b286a50eb24a9c2728204827b01b40348305027a1a6409e830500da06d459d8b3d0c1e41120dacb0d00d21ac4036813d04fa411c78883050e6e06d41fa427d827a0c14036806904fa1a666ce8699161a2cf41a78ae9066e2bccc07919b075a2a6234cc699167a0d3c574833715e6466c1d6815315311a661b2834d19d60cdc683980f2d1e466a13ec06d04fa2cec1828b3d0c1e04f4822469380de08e44d7445b81fa0b3213ec34300d209f418b43db90521b5c6e3427d80d201b4182813d1e220f6c0a9827d1f563ccc6a7952b173251fc266860f09b6352466590c484fb3c44a0b845322aa5cf413e956d0622466c1978b7d14065a0427589bb1d461c4ca3e43db89ca179c322815309be51fc7d58b310c921c444dd95ef05ae577423084ad10362254af086670ca24af209ec13d06871ac4034413d860a))) (q (ReplayFast.packedGroup 6 0x14745a845fda2aa45bc2fe4cc98ef60314b0149a7804211044d384b8998f110470646c78d8e0dfa661c1290051323e1e082e69907015422494d698e74e2c29385291641261e010942f130d31b61e0920a98cf01dc8e14c5d89d6319c26a4c5b86f61892560d05d18b62b045634c5ba0ba316c62e43a185ce1a1c1d0439f8e320e7a634c51d195d22c639087271161319eafb84f492f325e45f74c51aa6635a2030c0610051313e1248982988b13ac8ce8a328b8708f42e14c3d8eda19a2560c51d0a562b02371c76f0dc530be1df91a70ae614f2609cb59016229125fed0e509961b5c7cf90e921a9132e26590d8860b56ac182884e97eb15742b18b968d8f1b1c4f24bef844208640f94beb894e114a5f4ca5b08a529fe1918325072f0e5c49b822a920f1db430789070dc10be654182f914fe4004142903097c3415c5d9d0530dae416a5c1cbb30a52146c54a45fdaa6209e42fe80570951269e07084a88827104c01440e181c2269a587cb0f2705296e5048b83045920967ea8a5b05f240c44128f148b5f1d4c2d74bcba1664e0c2e64bb7824625525bccb5317c12c8ea4e83148a7b1d4429e497392e6068a4f2c9e506fd1aee6718ced0d76361a58ad68328f1181620d86049627194c3288bca89f708e427d4b0f92122c1c586c47d22092c1e7ea904a8997132c7d04affa06240041428f1483db177ca0041e783da079c115490baa42242a57cc0a91295296e52d8f7c95ef1dac91e4ae9818a1cca1cbc22b072e4f2a572c94f067529e653c963295bf5ed48b6837e95931d445644add8c1e199a569d1191f9611f48964ad1895a2e7a566c40909712b263ac87611de12ae69328278955f454c175816303452a9e0fd9215299d28fe51f9054954704a4b454a839e524264142901494ff3ca417c8f1494fb02c40774a79a572199a53bcfe306064262536ca6d05d24c345784a6d87424544110930d0435299e1bb89de94b711f48404a5989e207f44d84a3fa46a4252519d053143f423c17c902c8ecb1d643b087651de1285e88882ea94033dd4831847d20f1274e1b489de939f10248aa916e878b0f1425c916f0c6a128c9124975a0aa3f640e98f6a92cf55fc6d189b092cb09ec2c58715282e09ec13c8f6f0b16006400d8d9892b3028c6d043958c7e0e546d4895492af2de46788b848a4335ac2908d5c8dbf1dbca80876f0dbd25260628730926b02b4115809f005101864a68060924b027c5db4921913a4c02481ca33224523fe2138f7300320722211c421084616f4a2248f39cca23cc78284391df923ce21d843f1f591aae3558b4d015e28f2478cf131e4d03960b880e491d7025c7fb40e581ca57e2474d3e121ea3f6a469c22722c9233646988e9119a2c0a474c35d06aa34ba3aac75511d2121c24490c691d33e3c2428f8a91b3485ca35847091a70954643836315ad23361ab8b3c916f08cc51448ab848208dc50c4343a08e0d0c81b48a398e6215669185290a362bfa428cd1d1a3214ac57d484fa85e56aa415c69f0d5a173a405c5792d551f8e6078bfd16961f8c60647ff98362ffc5a68c190fc7157c467479b913a02f23aad0bf217a122c7c24673a6b619ca2e0cbb3173101de00d80768b1b138c94943c989e21d54832406980d247d49dc430fa8da0302114d1f50b81038e0718c7b00d1086e09182ea82c315e439b40e3ad6a01a603481611242163411480e30dfe179490297c90792086c0108fb70ef218dc18740e380d2069c0a68149079208a407191fd00420584490922112c6059c3cd87e310220b4414a92168f3701a40d3814d07920584910816713a605a4490858d0452086c07187270e421e6cae690408fc709545a18bd7076639823cdd4b50f36179c32485bd116d1e6e904879a8b1b01a498c858c8f534f5c820458d845224b42c6479b8502114a2c6c58d0e3b510c8114699820e408a32cc04312e9163603480210b1a069c1e482d72442059c3d4458d8cb2069c2c6809b049a40aa287c50f0951188ead390ec8b2305a49ad96f304fd0d4e90d82d6845308a41a980690b22188cacb89212dd212b43cd46238cb20b5c169824f0cbe06a4bd782cc8b2312cc2c8806906a6565c49096e904521864010869905a2188c102469980d2486c1a9459184520d4c034865900420b5c169824f234a06a40b296e912020b347f485f3035508a603491fd04361a6412682290b221f8c1a9871d0cb224840d3826110161ffc254480b8b2212ca3ffc0a712c516461a980690436186430d81a70cb21a64490921b05a20b0cacb832d04c2384413085908ff72f3460d8c2311b230c234cc4bd00d20b5c12781a906a60b4c15f878104c21a640d3422980d205a48e5922105ad086e10d822903511d7613a82d08b1b098401f809b27c225342c6435380d2069c32c8daf2eca0f2416882d7124248840b396e90eba0b344b8810706a51d7603483c905ae48840b3824d1242505c0d386590eba0b843d4c14d13a61b6234ec65f0971196610c928a8a6b105c03041b597be095428e8be281c71a740718069036a3c4490297c9282e0b5c49087792609038e0da80e3282e14d432285df15ba18844e08c3c8a6b01a434e941723fa196429a479b8e3a1e6a29ac069282e038c0d381b50d3a14d416882d71242093406d871d0f5114d629a86d88d3b1a740da47e38bee) (q (ReplayFast.packedGroup 6 0x952778d38326e5368e87b9022991f13c49f58314927321e449c82a72cc527ee84d903313f63f924bbcf471e86120c77e44d1803e13448f4495b818207bc6f847858bae0fb2379ca3322a633f235fd2e108251a6ea0a86cf2229088e0108029044602ea209cc8f1b450cae16b832b077e18c2195c32b12ee0b5c37686f30bca00841df8a0912b60b4a195c9770f0a25dc3bc92770e6625dc76d86c10d363bc42bf8573065648ac50a94d0865715fc06089771de21de4964837d25ba12e42b9855b1db61afc65486c12afe1a6ca1f833d08a62fac24f832b07a60874278812f08262a845ef8bd31e822f8a209c5cd12124cb405995588657104c8a9832a9de325dc1bb82d68ffb42143fe8f209dcb099c881497792ee0b5a566c4f10ae640a497084d492ef01a4772872d25262b341b785e505a6505434f89769dd70ed44ba4acd80d21cb494982d3077e2b341c185e50972517488a832908112b36358806892ef32a44bb8acc9dcb0efc8904b47876a0ea45a34e939d260952770c5830b0e16246b8497b8102275247ac1ab12f623d2761cb6916d53ac654c937f15393a4e529851d149d3a3e7b58481209d399679e90d1214e43949dd4d2f9a5e095272ed69f2ca1375e5dd8bbe97132e2c2ae8b88828307ec8a081411bad088e4bf812c839b088c0e6481190220bf24c3d3fb130d25e6010897891b30cc446c4e4d814649f2724c1bd23c933c63648cf08c0b196c3024e45877e469a2d3c55b1189098e13185a692ef098475845158a2a3eea38bc71712ed351e11e8d46839b08540e649b9813a26e2455c779221d1676455859c9c7f1df472e4e31a03e415257cc21f044e2be2713d67d1e3138461df85af17ce1df44594b7592fe07e25afc3b516be0ea45ba4bdd80223a4a597c151028600a2587c2eb27ca0ba21cac3b5075e2e2a199d78d066501a60348395127f4a2416b445b88b640da1cac2d725ba2c3c0608021282a0e5416b877d1c2204bc03484b9127e479c22482d30cbe45bc617976c927f0b8425c877d077e52d40718453067a0da424f840f22aa2cbc392893f2bfe28949c180b3121124fe2e6893f17b90c46a2b83109133175444c4e158c6e56d49914b0f872a054c0344395872a242e96e82d6872b01a44858b0f05ae0da43be945d0bce4f9c18a82e1282a52d401082d307a60b0c1608395176e2cbc14a9737253d370e25c916f05a52c3e25c8069062a242c16b8369077e5054a5a82d307a6273c073812313d60c424e2c3950459242e18b8068855b1decb01406980d2232c156432b818228cc17c8825169a1aac4e242ad80d20b5c2a0836f055a06741708021282a1df47088195077e52d470a40698042505415682d70efa3844170812f12164a0c96e80690706114c25c968d094a2fac24f8c2f07061df41df82e101820f4c10e84eb0ab6280c1948325065608ac0d68b0f04aa1a142e68dc316862f6c3558be30eda56f2587ca33161e57fa034c90b055a4a0c0344e15965e1d643928713097246ec62e4825904a59e2708c5e709ca2ba2706d2510c6e56d21e2cb43075a2f52199d1ff08a64ef47ca42ad8666242c0609415296a008415683c50bce0fe4324945d018a18d416b83bf0efa0dbc1278733141225cc26b86cf088a25721e2c33305c20ab446594b52fa65f54708837f077e093c59782d3032e0214040802108920f12156c2ad1c19384619981671c1a0dbc16b4e0d834a093c16b4b2f88a612e4252840f0501104e4d884f109ea296497085732d1a1352199c2d725ba0b4c199838300d2479c22484b91c36493c8b743339c1a0b5c3be83bf1216030419985e70c92517450486cd072f1a147e1433385ae0ccc706890b072e1a14b4684b8872f0f4c169877d077e0304a5a83971f860afc16182c12b0630bc86f439786460c941cb84b886670b4c70682d70efa242ca0a80211136085c10c8b2f0666104c2f395a31c921aca199c89b042e0b4c0608333057e3f0a6e1ca55196e2f9464f8ad90166370a597c68500d21b34597441385ae226c1698413057e0b0caa58c2f2501104e10c8215296a485c8ce82ed09e6004c00f85732eda12e432f84129c1b0b5c3be94b513620bf41c18325064612e41df82d307a60e5e32f80e7072d37ce31b93232b16086cada48ab847a22aa6f3c2eb05d2049c90b4dc796be457463a4db78eea0f3a6d4c0b31461242e6d48db7007e53ec0f885af03d6505416b9433077e603c6f8890b05a536de6d48db705ad370e3b791629b6f09246db80bf037215fc0fb4db78afe13d26d4d147029236a26d9c5bd0d9d36a616b980f07060924a0b82d3228e52d4010857f2282452429e8aa703f20cec0dc827704ea05447184d9d881e45ba188d4792eda197c6ce83108827008425c84a925c2104a6cec01904fd0bfe6c793371a610bf66ce82fd1be63f6217ec2ff05fa3f9a6ced03720920c0c7eb4d99810a365604080288ecb1d443b24d8d978215846c54d87888e12a2177d21705dd2ef62b1855d1779359e3a896049a5f2d841b18a889a47048c1734d0780de4c4a67ed0532b2a3f82015c03d00563c8217cc2f92cc533c620a851099df467c2bd81fa99c73d3c0158f0296d32da464d4cd1919e389a5c1cc9d0a3a32625b4c55d0ac62da22e0cb830b822e5428f8a8e999f014c4034cc7998e12f2666cb5516b2) (ReplayFast.packedGroup 6 0x47fcbc693bd2412114c7fa8281244643da07dc1a302ce24145574023814e0dec12681a30c4a1d9c1678167277a0cf403e932f0046241407d40239c2a008a3b3c24d0346029c1ea837b00fa011401089d502ce05940b191ff2f1a4ef4177897317aa2dcc25689851b5e5da4857846f275e1d9c7224985a41245cc2298ff50b6617fc140871313092dce19e862516e52f5612681a302ce5e349de807d2c1212bc897932b08de3fd46d94b738966008c23594b50d365342053c24d00fa011401089d50346059c8ff92f52f1a4ef41bf82d117aa0b0c0538b728a8b1bd42a24b7396e61a8c3bc857321bd2f560d1816706fe0084bc6804512e62f5437a87870dde1bdc9d7840926552f560b3837f25ea197416697a7178b50548114b73a5764782011c023052a5732011d1f100452d7e07e822a94db1cd438a8efc8d3752d434d4023992a095414a8be31686008c5ef48c996be371a27fc275274e13fa364c3c31a8a048c13e407d821201f2043d47129e61b24901407d80fa038a041d16f28ae102203ec8c901fe2324041807d010e05241268982947f505c11548c9820e4d3c04344ff8842579a109c5d52949021e109814b027e053427f84e516e60fdc04384ad032a00844b58443049a0d9c34f802112d60b4439b94b5289e1aca34fc24d06de0b3c1ea869e89ff084c2728b7307ee053426f808709620654126844d095a110427f93d5147e2da44648a6d28b6517a536c10714d928fe083873728ba38c227fc95d020e008412693d50e6e16bc27f836f059e0f544b28e3e89ff0cf43228a3f1466192429e8b152e724afc5e284ff0a3a21a25e2c3951d1e2f120dac1b5264d2f4e6b592451aad2f1668c8d692d6e355a5decb790ffd2da65b48bbd19350bfe46782fe96e7021c10984e502965bac39b427d814609f2574c5810c4929b6811871ba766484c150871b0aa1284eb75937285ff328463e413b82764cdc17f49678c1a5e3a4aac5e70c92568ca0a96eb0c6a003c9b5484d973234341e78d488d3f1b8c8ac8a6c8c27179c1d0d41515d10bfe7f98d0e82770e8409d82fe8743184c3078d4c87234cdc9c04213820e084a177c3a1155d0a661558f788427093408481a325ea00848ff8d4504260a641fb83f9089a0a54324945d1f610a66109824d0212068c97a91ff1a8a5e3414c85e318b649e4adc8a130c4a160410283fd00221c541504299852a179ca2e94152f4e456a14ad023065a4332109c24d02124bd48ff8d452f1a021c109844d0bc6316cadc879914265b643128581040a086c382828f13622f5c5f28b4307221c545ea421382124bd412681a3004205948ff8d452f1a021c14a821307ee0fe425684410962275414c82cf07aa2dcc4d88bc485330b441bf82ef20460b4432e832d0532213434f4213852a042497a824d23fe35149de833d010e084c1bd83792b9a33f412a8bd3168632545ec951717c50de6126932e84274bd412681a302ca47fc6a2978d05a20dfc10985e705df4afc47786b284274bd48ff8d4506fe49dc0d18163277a5e349b982130ef2259a109cbd717be2d0c5ec83b30a36084c5f1877f21fd0a56126810903464bd4010816502c647fc6a293bd2f1a0cf4043837906ea0c5462883f707f24ee44ea8295296a5174177429585a24dcc8118ccd05860a544aa93eb0e9e13bc9c9855b0ffe02d4668912498a3093408481a306ea0b441bc92f5277a3144bd388910b7a38148114c51849a31442f386b298a34dcc99795cc865f0cbc21f84331e3930a6804901309063d925e2cbc517b62f945a18be31713194c4c84b73955e4c347cc47d98ebe1cc2371c22b0246393234fd2771155158610d958b161d021e27480870212069a109cf3b087e10d486e413b8c22353a043c69f0d621a8c04384e9027503ee1b7824d155e0efc12680fb043504ee2f4824d1c664fa41fe978d25ea4ef48ff80131a8a24441bf9223059e1a6c7f89022810f084c2748087049a47fc0d1816302ca138c26e86a30d621a7c3c4932f1712021c97a824d23fe35140d18163122205649de978d0d161b8c34d92230ac204ec3ec8cb716d631dc32383ad21f11f66849864719d2341416d902e8ac332746b48c1b1ad633646ae8cff05b61f6209dcd8d16f22ef409d8dd704b315846c4413b867a1db4307813b16e61ae43238259059e2d7209dc3b502751b8e04386e2977b3b0c2b08cb2842713a404391ff09c65e4410986b10d46095427184e9010e47fc26e87890d3e093497a8d45277a5e3434d8869177a3c2c7878ba8977b3c3c5e14bb5876a4ad2434c59310d12e269718021017121a65de969a8dc74bd412691ff1a8a0dfa109c4e909c61374358869f042513fe37184ff17411b8e2b1855d17611aee2c988690ac62e22109c08723fe1e2436892f5049a35140d1816312224ef4bc6833d0d161a6cbc88c290d762ed437188c11116084c5dd908884272e9c1098d64976b1b442c98c510a3a2eec6578bb51e1f0ed482a4c29810e47fcbc887890b2630a48f88b69211130a6043824d277a1474614851d010e47fcbc8876f049a4ef419e8f0f1e223c4a787c51d17423c3c5d84f1393925ec4b0e4f11910e222445d88952d9a1b82614c60f182e30a4787c55d1e17191c849412d844e04b407048b7846222da77ec95f20452c2e58592828207040c2144b839706)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ae62f183fc955f11fc8844aa3816a04c47ad4a6d993a32dc6438b6b1b6e32ca52dd76307f9287e68683b31731231e20b88c693cb418c806950d1e452756792817f1fc5096682b89d504b224143068bf510992756011969b030618348934985847a090c56549778642285a4b9d25f12be497c3b1493786460e4c1154935886a41ca498c6c11db524164348d8c84b3375c5dd825891ff05fc7f243a591fe2dec1d28b8691ff0eb41d98cf2918f252caf348ab8046596244cc4f509e2441c2ba8e1f1296135242ed3cb06751b2e2788453036a2172364c7030d9205fc365485d9bb610a2340c4ad08a6505421445ff8a1617fc34086ce8723191cb5b413b82760e4487547d38ea61f4a343d4b5282a39622b5cd232a261a1c2e2856a904b51bcabc82852a462a0a3ffc29526de59fa1bcc37917b11ff63bd92b6884f17ec21347e3a43a111caf347678c3258542c046c99e0225da34fd24b201513f65698fbd09f9153e25080a4854712a4052c0a50a9e24da051c0a3126e18fc15143919fe604ec1c8405f84be017c014469bab1256e232ec2ab1e3111ce05284728a9f153c23a46218d5e08122f5d7bf1e9914661638ef28727028c1c99467279513fe3b2851881f7048c07d40238212041c9a7802288e357a4aed441f86de4bcc3a883d6878b3d5c1818f0c86f30ed45a5426f98d20952126c2372841086e2428fea8047041c01140fb84364c3420940238212008c07140e5978e2d2c6088b89181d01f6a96905680470424126932f01f60b3c1bd836f077e008c09f814b032a0534126802112d60d9c03e8c5b243a5da422390692bce107a03ec0fb077e008c0a5814d049a04fc03e802112d60d9c1ea82cf06f60dbc0ca817704de039421584ad15721a7ca5a8e1524a20de4273922f0ae60f14b3189bd1cca59e4238437980fa0b3c70a92511572114c2568021049a0de420b81c109fe456c5a389bc89ff598c27f854b96f238c227fcc1b169a30642af8e3088e32c1c82d889920ad0de61df869b06f1039613780fb077e008c0a5814d049a04fc03e802112d60d9c167836f032a05dc23895b322a6039427384db245e480ca3f87591c2a0e7427f83c58bd6456c1e288250de513feaa896631cca2f644128c0881cb03ec1b78023032a11c4ad9915304de0efc0a5814d049a04fc03e802112d60d9c16784b3282a09ec70a80e524a2070427f854a8bd7456c5fb454baaa2598c7188b79181113fe8ad84cb968e0f12238c26f01f60efc011814b029a093409f802112d60d9c167837b06de11c491784b3296a17f46f9915b2b9a3f0a238c26f01f601f41bd836f077e52d434d8c5d083316bc6174379877e13ac2d78c2f043909be011826f0832136c1bc441f92c6028c81144198e6e13841bcc281240509be07d83bf00460934167819504de0de427397bf1df90dfe2a5847086f301f44628373ae1a408a137c0fb00460f541bd836f032a09bc1b984e7052a5efc5fb4373859e0efc1268a6c84df0b3c03e955104de2ae4b318c171836307c28e937284df0a5460440fb86f203ea0c1d0b91722332c69b40fb804603ec0ca818304de3f742ef923d0c42111c498426f8046053407d82d101b62b7c27084cd09b609342d7853d2d520dfc13794d50d920812137c023029a01f407d8adf09b613840ca82d11a1614f4b5484cd13ca22449288aa3119238c482b8bb31eda5a6a0dac50b14b5060e011814d01f6060c56f40fb836a03ec0118195282e111c137836b8c62408a137c2d1056e00941b98d0a84c3236c71b41b581f612b4011807d036a0cc4130845324c604fc0a58195029a0cf4126826f282a52d431b93e7085220ac49a80191c12071c1c984d518ba156c1b5890905f24414541900724de1ff21b5c7ff2cf2583c4678bd7104a28ca137c1b504c203ec256807d0046114c931819505a2342c05189630832107c0a6837f014604fc14084ff054217141b541b581f612b403e802308a6498c215814d067a408c3e394150852011c00c945b05a2081415b896f0cba0dfc18c85af0ab6456c25d8fc3173633340da826f076a459c82b84cb17fa217220fd6a905031d443ac94af268d03ee07d8023032a00841688d0b05020dce44880a323790a0603e8023029a065407d824d00420b446859417027e12ccb34916f0812037c4b1827506fe0bfc23a96b905010bfe2a5854d0a9e3b4c275428188ea231c0e440fb8046065407e82d1282e342c0b282c3014603ec93c8da115d103ee011814d032a09341688d0b01fa059405182b7004a505c973813f067a01f41408373083e108424f80fb257e4984a5a8e090a7a454c38f855b0ece17ac92682f905fe1b1e64383b316d517aea248b9b2c1e23cc46780b5169103ee97380fb0bd60e4c46383991155107e2d985bd23b90a06011814d032a09341688d0b01fa059415b80250146258ca0b92e7027e0cf403e837f0502127c20f86c70d6638242f283930e3e1d9c3f1924d05f236ea3f1d5cd143e06d23b3d5512cc61f8a363d2e701f613fc2f5c8ff12ae15cc46244ff856e00941c988c70d8e20ac2f54281884213fc2df8393299d059697382cd0812575207dd6632aa23024053cf9320b1008e12693bd00fa008c3588315159a13d2011c24d23fe01f4053837b059e0f543b380fb00460594bb49223053905960d1816702ca) (ReplayFast.packedGroup 6 0x3e612980f9016e06e42bf81f882e3008c4998c8c81f3010c010814312d60b3c129894b0ec603e40a98023028b1ee41c140f984a60efc0218021028625ac4a5895107aa4684b638079882e1074259400986d605ec03c8043025e094c1df833d004600840048aa918221dcc37d8c0b028a09e407c8171130229c20a2c2cf001205141b5859309650516004836b02f6051403c804304a60efc01180dd14e2302412b81f9267630340dc855d053638c2004c17b0046010c12983bf01fa29c4010836b0b260514256810704ae07e45ba933b059e04240dc91d5137a002426f84e1188a3db4be192db06e224d446340098046010c1df817b04a603f45388021059e051408391492676257c0848b7500120e0c3f19023257e1a8c29e40098046010c1df817b04a603f45388009028a041c256836b0b260b3c99d83d519ee07e40dc8371231657fc3c8436b81fa01e40a29293181e12b40118043077e05ec1298a71028a4a4c1678bcd020e095c99d86650ff505ee1bb8153028a4a4c0bd830d060e008c16781072f861cdc29e86af1c8a38542a5417b859e0c1c0839373020e38547e1414582f6054c2bc817b06ee0514126c24d0ee655ea126cc370eda30e20a2c17b028a0dac167830d060e0e641268b55075a2fe40e1877d1c1a17aa126c17b06ee0b3c2ad8369080615ac097833d004609345428b4502b60e6a126c17b06ee0b3c1b5855b073206b40978fbf016a0aac126456b97a22d6434d8c388733156c0bd836906ee100c021814506d60b3c183812f067a15ac1cc8bd116b21a6e3298991183d15ae5aa83ad24462fe21ccc253077e00844b5822b02b2156c011839b24460e62201c023156a30ec61b8bf30a5608f4201911287332a141d68aa486d705ec186837700f203ac1b584e509b651fc08483799e32416c802904b0092270a1b5c0232bfe414a0bdc57f0086094c1df802302f50a7e01181f1060909e601180f9039a140a051c95f0732028c31d94ee80f310ac03c84df09d21394949829f020e09e214fc0231f7601b43c096d528065d5213cc42b0086284c03c41ed820e4dca0bdc0fd14e101e6083842b00f218941b8879922a60b3c64d842b24f256d414e40798086042408388f301fa55442158253077e008c03c837714e24eb476582ab00da50c4a9f40e591e6554476582a51c4e10fc81040798856008c765932f1f75010e96e8011007e00ec167879102f61a6c2b58043001e008c7dd806d06e21b0413c836b17b2054407283792d5203ac93c87990dea0a7c8a9902316f6416c58381ed214a01e21b5c0230ad6004401f803b059e1a6c0bd8043077e1d9c5508151150a0ed4aa89279053e0daa3b3c011007e1e4401d80430a522f8c0a88b55076a554493c829f204607b4a8c469b895a31a4008803f008600ec22382cf001e12c407e84ad0d3610a434085bd18ed1a6e2b583d5007e0b3c12983bf00461a6c7e1902325fa1d9c95f8a031c8a5f0c718815116f11d9e36086cd17891a6e008829b2ba22b7c86d822d0d822f122b5c03b007e0b3c008800f0ad654c434d8447195d1a6e16795310d362b7c8ad81ed20451a6e167953107aa0efc2138425094a2ba411696630d9a1ffa0bdc0150022003c0bd456b807600fc1678011001e094c1df869b043e089c3b38c6b06ee0dc413c856b2f7a456c64dd2ab204531ae34d8767007e00ec10f82cf002a004400780230c4a31ac19383232f7a456a3b3c03f00760b3c0218011077e114c318876719352f160aa83828ecf00fc01d83bf0086114c31882cf095a00443b3469b8d3600fc01d84ad095e0b3c00a8011001e008c5e28c6b2bbe1e463c89372978b0b3c1b88279194249e49558c768d3700fc167804300220efc6348bc50c4a49e434d86f50dde5b1c14f85810f32408c3928e4518b92f1601d803f059e00445e28caf9212598c8ad82ab26de21e25e2c03f059e00440079459178a470a650c7ff2cc531a601d804308a600fc1678011077e18c4634837119375da463bc29f204531ae0bd838298d30efc318803f059e0044011815507061d9e811829f0c7e1d9a5ffd1bf17fe2aac1aa8bda98b725f471b4c5198a2346411d8b1c98a3090c8f14bf597ea44da60cc34906aa31aa4c4c61b13112fd65fa958d222d2fde8af80ee8cb3069c128865897eb121c2428fc6931f17dc22397a285f715b4266898f0b461d64ab8410f85f6043a5ebd4230a162f5c226832a97af4aac285408d86d22f1a00dc013003602325eac375011d2f1e9be83148a171ac42854bbba8da12f25d9ce052dd6282400788ee8a17142c16b837700d12e1e194827a8a1712f45c384b717661decb3d8e050c6a28242bc932f09de08644aa850b09512eceab58b87970e0cac03484e5171349dc4404b87921612f22e1c76f0b8513f627e955096f7389c77d49c580b623ba49ad1551ede087cb63432f865e24d479247e7ac322e7213ec3bd04f901161fc804484fb1f9c1b4827d05a10b96328899084fb1f9c06d87370d5e0c54b3782e506460b34085822b0ae609f23f3c6af00460e14129877d2f7e03f45db8314849b008c60d97c3169a2f241268c1c8dc71b8c3f389c496e70a3c8114b4797f2308c5e69353186126164c28ad70476321a597c021165d2b7e31f829e89fb255c5bf8b810c1a13f2569d149242a257a566c7472a0d)) (q (ReplayFast.packedGroup 6 0x36406e80db08524bf4be0822c92a3008ca1f86310e4a1cac2bf8573296a17ec3af8767059e1104365c109095a1b2a4a5d2b30df124f633289372b46408a49ac6c11cd25d52499c02113491a0e1b8935b27051996341866492470c5c482c2fd04a923e66b992168f07008c8d0878305ad23963ac87510b162e1a209c751064a104a3a6c457259a471492243b78afe1df412481530d622394bf88bc686971dd41db834b0d721d3448648f395921442463c32b01c5217619e80e2904f0154222808a8897042422596b28fff510c0208ec7132a50ccb3d946d134d1f6635d91888ed3014ca6946e3813a5f92111c05304be00e473880ff2452065c0cf86bb0446330c115430585e20c144d846bb9c02479a2ffc10917a9163e6a8804f001e07340f5858e80b7016cb7445eba5b224322ddc49f08a515de63a92f7190915662ae8cf926a250220f3c73703ce45143ec450f8ea224f227ec02118b501ae39487230cf601aa238c071147911be38a873482cb05948b744178b0e16146ad43c9904e463a1d2c1f903722cba1d1c021235a45221ccc7610ed216bc88a9644872f19441cc43798aee1062188c2270a1d017e1bc85e700be0c4419592dd09790c4602f83112d6a12f21bcc05f05ad0c4602f85e50bbe1bfc03442ff8bd6038a09dd043201e4242090c6510ca63162081c3a32f71017e08480e3020612c40da805e820706d408581090206008c09085e70bbe04ecb2986c105fe4cbc0368ecb0c450bfe08185df0276594c360836d036a0b44a0b810b020e1abc08481210bce16cc63d84b306f227142fe82ff06210de60118909249a096687e80b50b8104eea0b810b01fa041c08186af067a06d408480230242179c2ef85b5070a0de41cb8891065255b450197a5004604ec9738fab20a63d145bb413b8b6619cca2384fd16ee415412c90830276258212cc02320fe11c465d8258872f505c3578023040a49349978fab216205cc600822a86f3008c99784b31f7642cc311813b23d625820dac1090206008c2ef85b70b660efc12980e306ee0da4167827b036a0de425786af0efa041c1cb915b1f763f0a1cbc0dd2e1a385437180d086f306d4129932f096506d608182cf0bbe0424071836906ee094c1df85e70b6e12b422995890efa03f40da86e31c2906d62f381030212177c07181072a8e03f416784ad2b12114c2d9836904f60ddc12983bf0bca16ec0da8725252a1a1c49185ff082e08ac1bc922f0ab10de62ef85e50206042407185b306d20b3c13d84ad2b12041c07e81b50e4a1df41df85e70b6e024436541b58efa0da412983bf17ce2edc18a8091a2b6002202fc1090bce177c22984ad02161794a0b80fd220e041c19e8103004604842dd85b50ba216cc16881b50a7a13d476d830702aa0e1404895211122498c02f956d1976037c7e18e3103762ef41bc8b7f074a2df447686ba86f32ff4b4991268123560c048833a836b008caee842b067a03ac322855b252a15cc23781b506da4de465483970b9a0f24b3183788793156c1e489090ff60ecca5b80b517722eb422b91048ff7346405a8b8a8b9b008c4678d1f11f222aa1e4d13b119e583a1cbc5cd140227920dac023070a0ca43668bcb1402008caff8909161a401a081c1090205053e3ff8df28207053c39587250bbe17943dc875f077e0b3c0118103070606d407e810b0ffe04843b381070bce16dc1cb83c8836b4d6c0da916c87931fec67e83c91f551ffe49b8e148ff73f0c1e48dba872f177c2f2814f0e561ee43af802302060e0c09080fd02161d9c1678107077e1c942f384b117d21b341928e1513620e5a081c1210f72177c2f2814f0e561d7c07e810b0ece0b3c08383bf0bce16dc2da85b32afe5dec95f866504f637cc36095b513621fec2568453020613c23fdc0e50f23456c5ec4767877e008c0218a708ebf008c1c392c906f9053e3dc814f0bca179c083814309e9053e084814f01c50e565b48395075e1aea0ddc9052d35053e01187910bbe0e1c1be86c3257d04862bf85e70bca13d43af857f02421d9c2f285df0b7616d43fd81bb18020424860853d0b5e3b6c0a0c0e300460b441c38385040a053c13a81408ff71d7c2bf8767048e07e23f1c02306f91ee608480e28f2317942ef83c3279e453c1c08e288ebf041c3b347578eae1d7c39941218ece041c2bf87670bce179408480e303f60484275476785ae179c179832b24221a6e94984bc8ccb29fc50b46138b6e16cca2945eb889212f22b5c76310b903e610f8249077e03e40f980ff0d5103e60288227043e09241df89db01f21a5a043c08712b9152e01182d6883b222410692ca88070d7c1e8439b8476149435b83632879063e11c80710a5a1dc41b1818f27510e66067823906c6578caf0881d0f4e214ca8f80f086d71dcc958924484f3018c071417b8c6a40d20a1d2930086094c1df802301fa29c403fc0430042094c03f80190afe2dd203fc2cf0f220f541678253077e01fc27284e915a60084309902280ff05ec0108043028600a407c83d5059e002412983bf04f2139c569807f045a1c84811407f80461d64376906107063eac194807f195d09e6090827882f70b3cae8817b0ec204841ea83bf04f2408c2f2907a84f315fc275417b89ca13a42d7412181f20f54010804304a60efc09084e112d6136c72485af0439) (q (ReplayFast.packedGroup 6 0x53e4636942e80b311040208a5b00ba016470f94cc826f138c4a4813709ae421209bd08b086a42640888671026e0bc4abc8301208a0ffc031908b065e13e426488591062281c30990109293120c7bc84e31c66135c21584412116421484c9073026e0c0c82b4137822200bc0bf84f91ee204da490c44f26c24ff40a9858e8887110c74e40c38c76030a014c72d00510a7ea0b829e8b1f505c2c744038476100a0b2c0e702c9107e127841e9213505c65c48ffa82e328a0e6c221039923e621a89ee91a7008ca7343e7a82e0f9a343c77b0d0d104e3b084128237042408d45178892145a3ffc1070ffd015e02b979486231d8418848b7846e22da458c1eb282e3082413c3c31665201e1788a588f5346ac9d042258ab608923cdc02116e90e7e010839e8ebf38cc6774757a82e2482384c02127191b2e1dc92508d7f0ea497c46b5846e158c05a958123dd1a1e38995c68d03014c8bd461784a232aa20ec41d26e90ee602f945c829f255cb31401ba96a035c955814f011e006c2a0921b06ea0dbc0ce9269191a0bac03e414fa556302406b850d029e0ee4a36890312110ee606b84bc829f035c28682d3057e2dec25e86172dca0ee464640d784a60efca5a94152d020b3c3188681191a185c9b780d7029d185e30b83b507522e444cb8cfa8d030b3cb4089f906d249a4626827b2021185e1df94150c2e14341299681059e03fc3188c092cc646e45c3827b132644541b483211362323230bc3bf0c2e12f48fa863120ae49a490d808f2dca2dea30bc3bf282a5a04167863120ae49a430b83710c4309ec25d4617989a0dc493445cd9ef2408415290568b7f16fc3b787711a1916fe6a787771a21145e24f94f28a1b2eeca2144d38202008401e805514b6209c253816904a245e44bf879a89a30a1c36e81850c2d10a604e80210072261c18e894d1c3d0f0602f8648872b00e4b934393820e510c3ff946d097a0e0619582f286732eec481431dabfa4ff402780511c3d0b2e8fa84bc8393042417941b38e120b7c0d941618bca22c20a2cfdb180207ca0a0c245004239d49c28d9923fd0476122802103ee07ec8ff8099036e00e46ca411b889e201a061c2c30cc1010e01180210086030c01481bf020e08ac29e8b8900be087ca0a945d1992046c4d884f51f86110428b86848237042406181bf00be51740218649023618d4010802907421df4083822b17121d5c2d7853d0282047411082150212008c5ee8d5114e207241fc89a30d01030e02180210212008c39b96af04c205842b980c30596136c7a5831d22da05141c080e2863b0b8c2148a328597042401182cb020e0c72165c157028b008c16797bf028a5a020abc1090729030e0b0802104c25abc28787370086042401183f909ca135c4d88393063a1a14061809b0be1010e05487370086139419c404381521cdc2b9816100420984b57802325c20f04a3e84f11e96055c17184290f52010c1654429a70654e4a2b90228783008405482610e6e1f4c08483c109b645b435f877d078b1f8c07143c189e24674bdf8395824e038a19cc0a902c2008413096af0a1e1cdc08483f907ee135c19c83938882144219cc02100460c740619429299a026c47c82ed0b7e25243be812705fa1a142f8431d85c633f49c18b310c8e41641e283b511fe3ac2171c68526e5049e0118386815302a418e8126815300a401087b9060e02a41ea8be706d20e842f38fa281531ee41838029037e2e242d78023070a387417182050c6e51749098c010bce02a495d8b22824f00a40df8b890eae52d408381090456085411081272796285c55383931c2219b419c947d066e13d416580e2867313bc16584b10046435c81b83951c610c760148635095a11cca3c8b1511b2134c8ba42cb80465dca115c0a9005206fc5c4810700be52d43248635257631741fc810900be192431a945d00420e843be87570046042c07e822b11a60e1407140a980521d5c0df853d0042041c25689a300be51e4a2e82cb07f22be4268896b0a2e02a488042cb821213ac229850d02162d7a014c029037f1ee406cd4170c6100a63dc8029282e1c94395858b0afe15cc2bc855b0c8a0424011833d01b21b44b6a957f1eba1be4654930522aa09ec35a83eb0bce139426b8995299a0b3c8b782cb227a57743af82f1062a0b647e185cd16f606fc18e905720b641442ea8d911fb106fe3fd81be863b0ecc5d6891b177d06fe68c8cc5160612440ad963106390366a0b87250e56162c011809114124a5432483870c26094c16794ef18cd0246011832911ca0b3c1c240298212024401483390c6e41a422940298122008408480d9242e087c0df81c32bce00a41fc845301b20f04a5a802112e210a483440d9a96a008406c906912e2505c214d769040a18c433140d98212024408380fd021612b439585730e4a15e4a0b80d90dfe55fc2298f5d059a08142728bb706ee10a206cc10901c6008c06c82050d5e0e1a06cd4170212024408380fd021612b4395857f0ae615e416792fd1406036434383690cca1d9c214c9b122b626f206cc10900465f04bbe8453176e5e6a048c7b908820364357872b08521c942fd8573021252d4318805f28ba1884167810701221b2a310c05f28ba1882214c3bf27ce081206cc72b004650fc31880d904a61d7a06cc7250e56008ca1f85fb12a2) (ReplayFast.packedGroup 6 0x2efc3b38fa7076a02d47ad400980da12b425882cf004604840048201186e35dc6308b3b0f720da43fb8ce8840304242e781210eda002403684ad09620424167802304060804071420395662c745938ac32266191cb614201867a0024090806d095a12c416782011626308c5e68c1b17e20354323815b187a2284453889f100a214c8e894e126820aec16c8c3105221c7c5fc420180120484368806d095a12c416782010406191c629860517a5080e09082cf00da12c4256800904021ae40ad83bb067a1db43688add120e228444f868b100a172ca708c5705b2162432887d50e0a080c625839d29de0ee4bb484a484071c2c62f86af185d080666c8cdf188e194492280d5114e227c42991d126820aec672828f052251ac65e4009824201b425682cf2d020da41008009047a54942958889112a080c3098add06d6191c669420382420024295823d059e01b4256968106d20804589963b0b862fb2004c2cf00da12b4090968106d208043b781070046158418d8203046e195432883a1114e227c429849b08aa1bb432e8aab153e0024962934124fe2ac2376cae115762a2c9a092eb15cd19762e583b7150d195655f8b1715c62ab432392008ac3220c444889507422afc57185cb15590e863289245187a191c555431b80421df48f7855b2d561ac402f83a08573194436887f923a2222c44f955f248a203461e4201867a1dbc011865d0ac22ad45628b1f15d60c6c32a86b904ce1ecc57a929908aa115c14887f9166e0ae444592eb04023fbc2cd45618cba549444191d10ac119760118b29184a184c67045618046158455a8ac522562baa2b0c65d267a0a442e18bf30ac232fa32ecbcf0c2631222b0c6131892158466d4613aa4a221c45d852b0ede440c35c9783270d1586a9288831096474444388050ac23b94670934119cd1586a35871f051e0b6499e956319c10c6e0118ac5163e2ca4575834f04ce1ecc94c84570fea2cdc402871f05b20c6a090c06d095a12c41678253004604844fc8b21158e2cac59e8b3f156e191c06a87732402593c576412182121584309806d095a12c41678023183e30ec61c8bd1024208f44e38991076e5a42309c1090b9e184c03684ad09620b3c12986a72d0235ac6c78c6319d635e419e864702b6099c06a929924021fd439e93348c27184c4fc86af076e1ac461788688c2701b42568109059e158411e865d0c2631946768d7b02b60d3413392990fea1fe4402888b063e1cf42cd465d9ada31546ac8cdd23de035496791b68c27191c09092a28c0b172c44f45cf86d2038a2e5d1d110022c922b0c37701c5134e77d865d1e4d01fe129876700fe09ea252c10702120a5206bc0d726e50c4637a8107021205641dc915a84f7050c2e540d19e0a03447a983b91e560a9479f41ed82122172036d2dd00d90396b1c8aa481a30aac79f406d896612bc011806d01a203940dacfab03d90396036825311361df407e82cf00460efc07286b107064d6c4fb84a50cc9039607280d180da1894129889b0efa00840838109059e0efca0a94b5036a173c50488e5077212bc01180d722b63eea036c25311360344257810702120b3c01183bf06ee0dc418883b9282a596ca5a8de704f64afc3c886c10dda0be403686f286231a8c072c2530efa041c16783bf2f7e0c4481140d181a203940f64311ae1a257c87b95bf062208b20b8ce9900122dba0acc3710529034608480e5095e03f408382cf04a6008c06886251f763eac07183bf2046056414a893713ed034608480e301ca034408382cf06e2408cb8681712a72134c14a4171859e5c3408480e306e20cb41bb802107aa0344257810700460efc03697c12a7205c4269d2792b822ae20b8c6051295039625780fd020e04241678023077e0ee4a0a965b296a1f1c3be817101c606d42e78a090c6a239418880e522b625548be8fba82e3041c06bc3b91f85034616784af04a6008c06b817118362f245558c09183a194c294823d2c86226c934837701a105c606b82cf095e041c08487b902b20346068817082b30ddc1b486250529035e16784af020e042412983bf0c8a0ee4a0a965b01ae1df444d815922b654c45d98f1a82b3008c60d8bc915563074294926c81a30cf416784af01fa041c084825300460efc81180d10eb656fcae886570ac253bc492800918362aac6048c1d05ce05642948f5f0f1d0346167970d01fa041c12980d10c26134c3b34561a0461d6cadf865729de24dc2b087990529184e1ea84af01fa041c167825300460efca9884a50cca26c430986f50dda47c487e8605257e4e22309c62524d201f20b8c17117b50b9e1ea8253270a49cc17382ed0b6e2fbc1df893c89a7050c03fc57b00fd132605b81e5129e140a197c76d128d0bae3238d7685d3490476d41378b9e03145048734810f0404060405d820224244904059a0fa11fc848907d08f6419c83e84831ef2016426b84e509c63f8c79290991c9e422c84293ed089e044433885b300ba4fc483984f90992215c45694eb20ad0176080844f063a135c4ae80871906134c2538cc680b3139483e8fe300c6120c7bc84e3129216dc84c8e4f2116275409b907309ae4214088805d2ae623443d7805910ae13dc9b3405d89c6426426b90850ce204448458e4f005e016427b916d0992217c3db88d102660bc40e582eb05d2)))) (q (q (ReplayFast.packedGroup 6 0x22ec429815f0dc24b34347868d012614ec316826b0f164f1c386453584ea14d23a1c22d0e261d0a3facc07266e30e23f9c7f31ed10a0e84b828320251fce7bc82831ec91326a0b84c881f7505c07d4137a82e04da0b8d41702e11f9ea0b8df687eb505c1fa4429a82e10a20b0d41702c10c76a0b831c8143505c05040a3a82e028a3f0d417124901aea0b806a8ad7505c2b547d9a82e23ca182d4170609088ea0b822280b7505c02d43a3a82e0e8a285d4170a15109ea0b84268fab505c49b4665a82e199228cd4170a311f1ea0b8b0a8a8b505c2a247b3a82e2bda3d8d41720c11ebea0b8e1e8f3b505c6f84799a82e4f2a03bd41700ed1e46a0b93108247505c0914639a82e18e23c7d417257d1daea0b8ee28ecf505c94a4743a82e4caa39fd41726d91cf6a0b91148e3f505c8f0470ba82e42b2379d41721f51096a0b84248ddb505c79646c9a82e3b4a281d4170a050876a0b821c838b505c0e240ada82e02b2354d4170d5117eea0b85fa8d77505c4d04697a82e2bc2341d417141119eea0b8a028cd3505c4594661a82e227232ed41710111956a0b867a8c63505c8bc4621a82e1ec2309d4170ed51816a0b86968b03505c2c044b5a82e12d21b3d41706cd08b6a0b822c8b9f04249414561836224ea29cd363099a21f227ec05529a508e611c931a8977486c2a544a5a82e1aec9b2449b847a08c45d24445ac6a18345664415815e1cfa11ac233046a2bec0118a5e867f2b3c19f8ae08787306466043c1a34212e21dfd417048a1d0a00bc167002d0e862d084f486e71a2cbdf413d98e604f21a9d417007a113c9f68539100616d42f4847524b64e3a19bc03d01a90cb64bf979c863709144c1407fa82e01fa188c10914ae0d4c9bb42eb8c6a0f02173c2d100120b4a171cf7d20b60aac84d410382065f1c82042e180b2447215ec7e7272a492454c42bb8ce2044415cc4f9281a4f72153cfe5054e3f4a101c04905721b5c10142b9887e262a101c79d040509f6b72807300ea288a129c0231569080e1428cb08403147488941ef8a86515a0b8c1ef013a150c9f994070b8a22620acc02304fa0efc1e18384824309240f940fb9c86140c4ad40e5a8ae1c7c90940d580aa11148bf407f81fe1f62021c6a304c1002608480e300da0efc1678109020e12c4004807f0efa035431883b90046017c22980d70c9254c4504915b2f82010a06ac06d00fe1df41678009077212c4083810900460efc2268e0501c6282447297c10402456c021d5ff0d46010a03fc00900da12c4083810900460484226844101c601fc9b9868307060a5410192da80ff039408380fd00120424036812101c60f5403f844d01f612b425882cf04a6008c1df902326e6056414a8337126e0b8c5608b3113ea01f426980d50ee6191c14282bc81cb041c07e8009021201b409080e307aa01fc07d84ad059e094c01183bf01ca080428f902312e605c410183370705080e03684410212038c1ea844d126905c65a8817117bd080608380d68243008c12982cf020e01b425680fb0f7203f400483d500fe048410080e50212080a072cab5153e2ab43b98b130c8e26443348a85113e49cc8e880e484070dcc36442018242041c07e80090f720f5403f802101f601b4258810900460efc5558bdb04020dc45f6820325b6201c81186f525660abe20a8452840730743b993b5228e2d32100c0fb0242008c0368aab047a30741678bc9095a30542588107183e0ae45b9933c824300243dc806d00460484100800900da111c08380fd07aa01fc25684b1059e094c01183bf06e24d6cbb482e30cc219944d890612b6a368a100c3830dea13f2090c10700da042416784532a62433207dc10901c6002403684b101fa041c01183d500fe03ec5f18ab3183604845aa8171876a2a8a090c06d096203ec60d810701fa00241ea807f095a0b3c129817103f607cc2ad81bd168d03ee08380fd00120f5403f806d095a12c4167825300460efc07d8ac318a631040908aa316ba07ec4b982012046239497e8a028403041c07e800907aa01fc08482cf04a60efc4b990230c62456a090c3b507522d749398c4a81f7041c07e800907aa01fc19e806d095a12c408482cf004603ec6bb8b271aae329c175865302420dc46bc832f0eda183c450889f0fc222ec8e882892db609941708d71055e0aecac183b505ce47b2090c06d096212b407d8d57020e0b3c66f82670742408cb86832d185103ee08380fd00120f5403f806d095a12c408482cf04a60efc18d826504ce04841018371062203ec4d88c6e8243094c6b4820102424cfc9398d0484070b8499e96a50ff21fcc8e8845510a61fac44f924517a6080c9a092eb1b150b86132828f22b60b84811431ba5324bec3f991d10fd6227c08380fd00da12c40048201248a12b4167831b0936080c1b884a509760e861dc83a089770b3c12983d506e225941888736894b008446d86a3005238da24dc10701fa00241ea807f00da12b425882cf04a649cc0fd855b093642ac5e9449b81fa0efc167810700120f5403f825312e60dc481183a1a82a188218dc10701fa00241ea807f04a60c6c0de81f286370f54004806d095a12c408382cf04a6080c1b8831b0772259425d431b859e0dc412983d512ca0c44493420384aa2f4c5da8bc0840335a422b8d891c92048665b82530046) (q (ReplayFast.packedGroup 6 0x191c6bf4351a8ae24541a88899055239ea44cc5130a22085c3a885a309ca37d443ec5890b0a04447238e39281618a46cf91711ca11f7641a878d10fe5c7c2ea862e86a34e442c285831a923394baa8d8b12ba2cd42968eb906a220d43c687bfae3e39021a8c3510a5a081c10787410b0e01343ee939727be1efa439c4810d0e515a09cce5b10be120c2c48463108221fc2b281391d561e34b8f8ea5090615e4240c5850b0e160cb9f8d5c8273162423188410f1a5c7c09c84830b12118c420887f0aca0aac74d404d8b12161c0264301812616242c284812e060c02314c5870b0610cc314485f8002395a42dc43b2e411f960bb929a884316242c2975d0bee127c6df842108761e162668d408bab122c2b240958b12161c04a88350baa216c75e45d58b0e160c36b93f50a5e5c5475b40958b0e160c3c688712e3e14bc36b8edc8097000472b80950856396c2c485870baa1e1471a844d089e3af46de804b080e20d43c6844d2e3e3b7426b837909163bd23ccceed0b0e160cb878e168f0b11042238eac8bab17542208e5b012a391c36b842b0b12161c2c1852f10da460c2318ea127ee0aa473b45d59cb6025472386d70856161c2c185d51d3e14bc43688572e3e3adc26b837909163aea2eace470dae10ac2c385830ba918be725813989ae390204ac42b0002396c01a8139012a0f6c7778eb90b5b20243cc40958272025401a842b0002396c3d58823105e0de42448ef91d7e11443c58dbe86f3161c2c182eb095a12ac3f284cd1ab90bae2c485850b0e5cd46a94139812a10ac72d85dd0c5e00d400085890b0a111c3d582eb10523be4767887f0912159424f81391de90bae72d85dd0c5e00d400085890b0a1eac1ed88291dde3b2443f84890aca127c77381398a86355204ac42b1cb600d4b9080011dbe1e64411882f00663adc2238edd07b63b52019c42b27ea1e2c76e84511b61000672d8379006610ac2d681390bba025400080350c5e5c841758ec4800310ac2c485871bc25c84b8f8001006221646cb88310892101c6ec40959cb60de401985ad0f0a10ac42e832b1b9a161c2c1805f077237943248dcb0db618d42978ddd10da460c04a485d8b1216142c1885c8f0b0bac3c2485d896212b46ba883d899a3b823c2ce5b0b5a04e42ee8033085618bc71e45ad8bce00cc21583791cb6110422685ad23621e122d6c44d088210ac2c485850b0e160c41e8eb91bb23af404986d70a5e21b44379183115e119c2d68212907b179c9f685890b0e20f49fa885b880e012c6de483d906a20cc438883f012a20f4a3083b91d0120f61dc8e7c8f0b161c2c18ecf1d663b24314c6d70bab37249fa4139806610ac2c4858700be04e422884471b4e3a7c0258407106620fca2e91b3030339dc04a8ea082733a9c1bc8dd50066396c2c48ead0dae04e425884ab28da0cac37f8baf016a356209cc0330b0604e419586ff150202cc6b54139806616242c184ad1dc224c46bc41358212365a019c13502720de472d8033030217744068dc48a67161c2c186d7087214bca4b8784830316142c18dd51d561204b85884110fe159c0eb8e948067396c1bc8139026a00cc71a818100be177442f8de5085a21742c48587107a460c4188823054b397c20341819d3e217c6ec403380be04d4019813906f2396c15284db03023a94b8f885b107e0254a2e8e768303396c1bc8139006604d415284db10be37940c08de0854b37fc42f8dc08303396c1bc86712e3e1e3442b8829115a4f8c1098d9719ea37b209ac2eb06f237741dc8e97054a39e2019c13905d60de472d8135030200cc2998ea11d920f6e2c3858307b514ce72d837905d604e40c081350baa203471a43018b0a160c2409706830304d46ea80370baa060441483f3087237920c0c8931ba20c0c17a86d71bc904d62c38583026a37746f685df20d25174ad186332de2372c2c086d1012a37946e68841030221c429941358c523b3c2ef90692b4618ccb7885810da23b247468301026a3a5a314c85f01263ab42ef85890b0a41a4ad186290c665bc423386d10b022104745889306020bd242fc5dd101904e63528df506f20bac2c285830272371471e885f1c9521a62c285831b5a36e442fc4812e75217604a945d1b9504e61bc84d71b8a396c720858522d2217c3db81391c5d203623e89cb2e151d963b2937a9013464c9fa43db88720f6c3d541358b0e160c0e881810a6621cc09a48038efe278a1bcc10706f202ac3228801a8861d242c2820704221d042c1946d25d6362490c8a7a86f346d4060837905ad1fe621793f48fef12cc3e8859f08491f963a48585040e08443a085831ac629ec3f28d888f4711448bf47998bb651323c5c5890b0e012c21884068e1b11ec22f421b84362abc88b42398e921c3468d418980e208e43d181888e1b162468985831a32161c68a84ab1a12161468b82110f32297c3868afb131a1e2c68e47998b12344c2c184af1a311e2e3bf82fa8e1b161468b85871a2a160c68c825102d232d2347c45109791a36042808112d2378a316c7630f3114ee083850c8667003c00c897a8637052408e423f847e5aea135c24500465d4404080850f3a0c6a0a0ce75037205020afc4ab088e112419940658ef2236c116402d8d720eec30782410b061db43288929248a26bc6f59187005a22844538065100a) (ReplayFast.packedGroup 6 0xd421785ac8603392c1808e3c83af117c0008e350bd2075c2158dc527d2138c21b8e51000213a421f84331b3636ac48a8868886f00042f4842b09c64fa42748e0f1b6a3b9c7768301086e3b2448a8eb888ff16142c18d631b162ee40588a7b00463624ba68b3488ef02c453d445f80021a8c3d681d688971a8c0b044298c6a058437889530e42184a20dc5f92cb50fee3a7853887b7127c02a87f686a310d40848da6849716142c38bb1082e02c453a41f58ae206f412581f4842716242c2856d172e350469b84af016229920ebce350302000427181fb000217a46e293ed0426110422681d709c613741a88d9b1b5636c4b89813886a30d440e28eb9072b5c5c75b41c5838a0c7441a97191da90d462c285831c06384c0e2883510fe15a20ebc00109c600042f493ed1b8a000426e81d6842700042f493ed09c60ff426e80150426075e1a88e1303ae3f621a8c1d31dce36e4b8b8ed88427000427185e90b1216142c3858317262e645ca8b97113a106c48a8dd2830300042748e34808f16242c381c5080e369c023803b0f4504e69fa81c51b7904d62708000822f139c00041158cea045ca16410582f6000206ac4390229025621c85d725225c12025c42f101211da000c04b012a03546e080011bde041472d81351bc2135c6f28de907b6377448a8dd90c520c746f691711b2d04d6025809501aa370472d80011bde16148b48857115a53ac6e840d5809602540828e5b02723784338971f1bca215c456821327fe37b204ace47020a060426b809501aa396c1a8886d230604140008395122a38f472b81351c950e5672d86291c71035672d81050302135c04a86291c7204140c084d70002245406a8db91b5a0f6c6df40d5820a010406a4095812a041494280011df2385c7768ef507b63b3c48a8ebd063a5cbc6de431d8b0e160c0bf84352d6207120c0c105250a06047288e471cb60d4443688570f7d06060828d9f089e19f204ac105250a025472840bd817a06540cd8660812b0414942805d03020c7472d86710b0a161c1ca809528c63ae204ac4bf087e02521cac1050002396c48a84e52e3e216443783511d923b9c1ed8eee86a3161c2c18350863b396c33880011b7a36d46df86d72e3e215c45694ec838b16242c395048303390409cc4df020904d623f845e820b0c7409a81050002396c71a8031038a0e541fd81812e563b4423c813887f7041471a831d0062071409a8395007e000477b825f2e4e3b3209cce5b0bba04e21cac10509e90c7609a81050096000418e8dd51d5e3aac6d383db072a3a821edc47f2e010f26028804f11610c760828e4b1c8e000472b8e5b0bba12141ed853310f621fc8c188290e1a0fb42168e511b3e38f4bae8e38826b0c74083804b02690c76082804b063a0f220c0c5dd03010c76018831c87b712142b243c9820e375218ec107038b396c2ee804b000237bc6f48181890a04e61e485648227027404d8180820b38d409c8e5b02260c746da8031020a383c21481c52e4230fc76a88230a8620bc8eb878b093e3ae20e2c42b086210f475c85d51dd904166da803100023bbc1ed842b086210f475c8eed0bee097c7648877093e04140e243db9cb65c84b92431d822604e472d831d08960f6c01f81f109b64b046d68ec50062216a1edc44b1cb611ac1ed8dad07f6381a235c031006e366a1edc1051cb6161c2c183db0c5e5c843d5882910e214bc36d846b07f61e647058dfd0c724fca235c46b1b3518be215843b085a36f46d5849f0bee07161bf81c4863b396c089813908960c746d688771b3600dc1ed8dbd08d610ac2168dab0bab127c4c7837f09661684056446b9cb600dc1ed8dbd0b0e160c61f9721105236c443893f30a5e1b6c31c8da4863b396c01893e308760fec4119721105e1e2c18e846b1c0e50d4705446b90ee5d02225ce5b0002367c018843b07f6097cb90972c863b3acc43b8e02854b16242c38583085a14c44368871105e20a41524113827200e4080811308560c744848171085210e4216846b1d9e112c759446b820224246fa8039000200dc12f8ef908963afa214c0011dde383c764803704bd05c6080831d130e10a43c184a30965044e00081711dde04e408080210072396c0898e0f006e5c8412f8ed508d63b220b8c139020252542ea80011c3205c4703870d107644d20b8c1390202008401c898702e213c22eace5b0272040401080390002161c2c1812f006e30fcb9083db105221c42988177063a114477c8edd04be3b3c235c171130d0fee2c3858327c605fc21d949884bf1c3441d954c82733714025ce5b0096217c2ec8139006a1224b8d918f101a20a443f85d504be3b1476c85831daa0fec2b68d39097a10ec0848db087f716242c28d371aaa10b424f8eb684bf396c42f8139006a1764244918f105221fc2ea85850b06097c72585430af2358a12fc5d9101a38f209cc1391c6a097c71e84bf0c5e217c000848b055221cc71043518dae10fc297425f827238f471a885f0096396c2c38583122a1f741a88687096611ac12f8d5d091615cc75d8e5b09de3b9c9ff889884bf12cc681975512ba097c289851110fa087c3ac855509ca383c48987d907f6373a12fceb7009a399c12f889f1dba178c3b2489f8c523b5244ed37b0ea20bea343c0010d0d22663148ef486a316142c38351082e))) (q (ReplayFast.packedGroup 6 0x42f492851c664fb42158138808f21644188005000213a40268e63012a4fd40238eac812b00d421584350ed2369a005c0050b1216142c39705022a131c262800b021a16ac337840d107220d4419879510e220fc04a8433022e00d401f8435000213a41a88e830226057c6d34117806a37fc9428e16812b00d400085870b0614bc04a8dff1bf617a49428e1727da1b746cd8dfd12220c24a27831904e637e204ac00109d23a0c8a58533298d00162c485850b0e02542168117098e131400281d0822f16242c388590f1a20c44148405080e169472f4095822e208c4178094822f16142c381172e0a045426384c5000a16a41f9842b086200d40008e0f1b6a3a1c080803f07ce057e18589090b1e098a08bc859106202563c5804d0ff200d46da8e6b1dda11443b440359b8a075c08b815f012a058401a8e0f2e0a012c42c878d1dda20c4414878b009a22f46da8e6b1dde114420d403582c2057c04a8dc503ae00d42c485850b0e10b40c484c7098a074600585a92836101a0c4c1d702be02542168dc5006a16242c388590f1a20c44149405080905860af80950002074426c811703ae382c76a831d009610b46d88edd08a207d20afc001031207440b085a109b2167c08b81d707d637142c4849f06fe1f4405685fb084a145c0af872d03a6382c76a8db11dbe05fc2448b1683a700040b08189093e07443e8859f0b420dfc05684250e5a10ac08b81d71b8a074c7078eef09125c220e9c00102c20744396811703ae37140e98e19091215b410741d3800205840c4849f03a21f442cf85a106fe02b421285fb0e5a10ac28b81d71b8a5c24b8b84891b7d025600081d109b2045c6e281d7006a380c75c81d31d6e025475e41d383ae045c70181d3031205846e2800103ea12ac228817b1b563afcb8b848905d63ada0fac16103a2167c6e291a10425074e0e881610ada075c0c4842b03a205842d084390c5e0f6c6e28001041e12243968ebe83a3062408b81d703a2383c0e98439085a10ec70b8e032eba366a0e9c1d31b8a075c08b81d11c26121c12585851a6d074e08b81d11c1e092c0c481d71b8a00040e98e17060238642ed88bd104620bc0fa8e03054a1e2c0bb8a571b3507d608b81d11b8a075c70984870312127c0fa41d39b8a075c08b81d11c26121c707824b031205842c485870872097c70183fb093e34fa0e8cdc503ae092c0e9848902c207d425781d083eb045c0eb83eb05d613b20e8cdc503ae092c0e9848902c2062425b849f05f637140eb824b03a612240b092930472045c2c384171abe07d40e88ba085f74a4c11c858504221d049e0935b07f634dc58d8cd714d60d243eb424b8312058400085890b0e12ac0bd853905d615946a941d3831205840eb800107e2092c39381d31dea012c75d849f08460beca3c41d382c2000439392af03ae37142c28587090e074c5d183fb1741092e6e281d7006a16142c185391dee3bbc77c824b2e9e03521f8c18903ae00042c28583060214e477b8eef0496159c43d887f10ae20a4b8288211dbe10b42108ebe86030084214425f83ae175c6e28035085e20241f841899b8a062408b83011be906260b0856d1b8a075c0c4820f08fa1224768872d0001083e0b081d71b8a1d242c48585040e08443a08d550af612ac25782131aca29ac21c843b252d06266e281d7006a0004764825f0e5a3bba0b0c5850b0610dc0c48d4903ae37146b1848702c2144427f41898b0a160c1078437177216246ba8dc5095a11dc6b141618b0a160c2c484371aea127c2c38d7d041e075c6e280010856150c26c975508fe05840c445439d7610b47734511886e00042c285831ac61cb428844ff8b0a160c2c48437031235d221bc5730b12160c21b8d57086e13fc240945e89ff10dc234849f0b0e160c6ae89e9000212043568789043e13fa21bc0010a2205ec29c41d19b8a1d240e981d11d7610dc963424b822e371470c81d31ded083e08b91468313075c6e285850b06358c6a4847d09123b4424f8ebf085a3bba08bc20f0312045c00085870b06139c27085110aa2154c3ac821f26c63572107c189022e00042c2858309ce14446b141899b8a16242c2820f00461e0c0c4824b14e62eac0588d548497083c08b800109ce1384c0586168313083c0118117025e075c00084ab0496139c27085110311092e107878304a2008c6e2800109c2092c901875127a5083e08b812f03ae00042c284e709c24a4c2888543095612bc11c81891636105c6b28d3722da083c1a48cd68313161c336855107f61d3c69a8d5f031229a22a1c1170002139c28885890b0e150c1fd8d528a87045c00084e70a2216242c28d548a23075c6e2847d090e3b3208bc117020a14e409780010b0a160c27085430aca15a424f85110a261d6410f85551ac515a608b81050a720004270812f0a8615942c485831aad083e3a48207041e1f3421c87f08acb16242c28565093e35541fdc2fb0ea20fea2b2c5111ace144a2a1c1d70e9216242c385432526354c6af84171a2a12ac25793b31a6a29a40c4874f0efe537c6b0974712ae24620c4d2930b0e345420b8749040e083c10892af0c2e5d1c4ab8b19258e10e40c445438b0e160c6ae453983ae371424484871ded14ce00085890b0a161c2c184e709c24ecc8b68d7d1ade12ac6a1445f80aa4d8221bcdc503ae) (q (ReplayFast.packedGroup 6 0x14ac2558ba484230cf41bd837115222dc45a6806f2ad1083e96e8ba509361112103c20303ea2a42101c365169907d60fa8b91174e183436882031722008c51a836f16e22d341f292dd1749080e312904483eb4a245078b62818f075c5c240838102020c224859081072e9c1018ba9169a018cbf08b7101060d3c5ad85cb04ce1f7c1454083849e020c5d3820317522d340118a3500c60d3c06381f513362e92101c24f02d20decba291df0e01031e5d38b4d00c612ac4698b9f175244a4922828d1141020e0118a350102021401080c7019e18c45cf81c1081e020a0facba9049e2d340118a350102021403180210ab64a4c5d28241174e44a44d78b9f081e5a342c88b71230a2d6c073916f081218c40e0945683af008c4d64167849e059c22e41d38bda0ae2068c2850405022636880eb01a21894044806881a303ac068805f05a60b5c8d881d301c647d4224927483a7017c8d8832b07a611048b7932f09710346075808f0c1e1434068807306723de2068c60f01a1030e1ff916e80db030c0369668818717ccb2d80c30d310746567864715b107265fb9584838b13ac32e8c5c8333112407141938eb21b0421341899d823ecc21a8f048303013c2544179a23e148428d85271ac102f601f80bd109d048e38b948081db03b4334801f022a048a0b8c715073a0b0c11641618d0641a43c7415f84821dbc037852b06ca590c9ba934b0e9608341048178827309545b5851d16cd04d61b082d2823f1bd41c34117953a2a341ab8a88822b0b0414d41138afe0b5c33f82490efa0f5c3f78309269a0bb2086d15f2749040639380bf0bca1a0c32440f780460b4a05fc5e528ba02fc0808fc2817f19e4010872d0d4602fc0f581e5007e043407b850309920e8ca0a86ce821b02fc27483810a1902fe08380be800b081400282d0817f1cb4bfd872705ae09241eb8661017e0cac29d41018d620402082c023127d04060bd85e50d4651743b0872d020a0b5c1028023048e0e1c07181010d01041635187270cf25054396946d04920f5c08286cd06de4e0c1c981fb09d23db2082c6cf070605249de807f03f5040607f80e281db0b0cadf40d586fa09dc10240958d8212d2045c1950326038a044c7210e4e1eca026c46f11d1012eaf79355006f147c2958d26800300041a540358002461a019c11f0825001628c8384800719944d840019c8e00047288003006a111c29d400180660014000817f1b3d00060028001006e161c2c1843929320352019c0350066000e0018e388003001400180350002012c74f85e91c664fb42158dab09ba0e52019c1010065012e71a8035009a0002002c003006a0004002804b1bfe380c026c5e9088238ca025c181000b000400284e1006a041c01a830f0096000c70180352e66013470c86e325d60302026c0031c065ccc002883d0006380c2c38583093e103c703847b1ab9012e0258d9b0876000c7018005097e16242c3804d1a7e127c70380891a6901360258d9b087600142c485850f0a012c6cd843b0006380c00284bf0b0a127c703804d1a6e022623c8138809b1334002404b8006380c01a803380725b42002c0051be9002e1f3890926ca0f249b040058016000c00085870b06394471c8e41088e17dc0198d9f006210ec02585310a5e0614368800524a61e342738e57105250dc725404b8b0a161c436887110ae20a426285a907e500ce0018e39088e00d401f803301da0154a3483e70042066425386f28067000c01a81011c72112422f400b801600d4000804b00660c3407f81c923f1012e0058035008f008c4844033801600d401f858f011200d2005cd9f0872175c2c3858300620fcc411882910ae21c42988185000b00042c285871c8238ac2638115021a3894a6385331221000e0028e41000600042708df48007002c001804b1ca1002e0058ea700020014752808b00163a9c0018ead08664fd4089803480070004023844b008e000c777800b1d5e10b401a85870b0600cc6df87691ce6013441a88710fca14c2019c0031dde025401940478066000c22880471dde36fc04ac135063a3862023c033000600d4055810510ba2002019c003000a3b7c08280468007181c0058005006a00cc08b8ea51daa10b42288003012a3b1424281711db1045e019803508a21da4002800109b2045c2ed815f090a04e47738e6f006e10b4a0d804c82bf000426c84510212181c1ff8749040e08443a08587012a120417d8a691abe266460b4117806a002c731804d022720cc41f8113231100ce303800b000a00040198ea51d4e022e6d384e1063a37fa019c08b000a176c08b8485012a0fb4411882f06f200ca08bc08b000a000408b846b07e6208c417878b1b6213646dc4139822e000470584d91c25045e00084e709c23b6204ac03501561d242c4820704221d042c18d391a6612bc69d8a61260e19aa045c00b01163a9c21a8da6811710c42168db4800716242c385db08f61c340019183080e208caa44047806a041c05588008017002c00085e91c6600d2005c44f0002001427484dd1c163b5418e8db0800b00d400084bf001600142f484e91c66383c9f6842b038a36d2002c00b000a3a9a005c005006a161c2c1800b10b220c4437804d008e045c6ff8e63063a02546d3853127ea00e4080805302ee3ab4228808a822f002c42c8831006a) (ReplayFast.packedGroup 6 0x17943248635033245ba13cc92d0433226c10c85df051609e413e428b8596226c10c85df05a6197c8d88d8684ff002425c427d8d660b4a13cc00905a61df413e85b50c6609e428c915525ba081a13ec6490bce09e419584b684f347d425c416b857e0b9a050c0a112c501b603682790e5a1bfc2bf827d04fe240c060816b1f062e741d982cb1a2109fe13e857f0e5a01b437f904104f2008cb4085790ae616fc09e907f057a21341d9833484fb1cb403686ff005201a212ccca7123632da0adcda9000101b6036802900da056c39587250c26177c010872d1fd248b43da863701c6489c08482d705a61b1444d406d8e561c9430985df04f2156c30e8579097a01b401196810cf61b0482091b31146034c2bf88cf0326096450f94cd1f0509e62bc842b097a4104b40802304f210ac09e907f0afe0af41d980b528863e0a13cc279012a15fc2bc872b08561cb482089e3097a008cb4081090b8221541d98e8480db01b425e42798e5a1bfa08dc053023509de52b80e284e70cac811426385e20e0a12fcafb163e288cbc48b1684bb4a4c9dc424badca09f42388aaa848b09140a493bc847f05a495442138ef2249a04ac5e3089a02549f480e284235bd4b7d4095889a178c1fe8015001e08442fb94d727b6025430e4211889a2844108844d0bc60ff4008823f0c4a1de42c08213124e1c4423a423f842211340368f490979084e0698691265e4a9425b4211889a4aaa107c0ff0d51000e178800305f9081e32484b90c6a45ba048c441132a06bc6e1809103ea3814319967b00460024101d30f070d02460fa8bd7020e0ee47e181f517ae00240118e050c661724a0a83b9088259ec4ca844d025a06bc3ff8e31040a0b4444083f90d6202a4b058091070a1b2c33982752bfe2cc49c185570ab24d740dd41f59c36038a0b0c2f1136d04b601481af0e5a056c02f83b90e560584361812d0dfe1a3c071412d8c9218d4ad18725296a12e4010832b17ae331c27284d7161e08841fc812c835f12c4485415b8e5a01a203bc07704fd040e0ad8f6922e2113c9e286ff0206248a0adc15b09ae056c0d7844f09ba02ac8b88d930002410437f825d28da04f20d7ce1b208e135c245904282b702ac8b88e1b03ea4fb42f4815b207e411c82281af122a40ec205904083eb4fbc22781d702b604246679171207e1bfc9f69041089e17641f08671208a040c8018d3d13e217bc219903b122a464481e84930c564ccc23141d79c36411a0d7d047207a120c7b4415ba16e09e479b8e1b2192056c1558f9082b709e479b81091c3600f40ad4167820e394a0add4fb0685037e03497be819f39748a140c7867a603c3dc82d6817f4d1c05f853c8173003c00c875d1255024e123934d004202e41d281fa810704040344065835e0a444f3402d84620d74aba400180022e84032802d0a4a147454888cb174900b603286d1169a44a45d3802d00022e8435b900b1182230c45f888b103e22540418b85012628d446a823915222e940fa84ab248a2e7a049cba7005a01940008ba10d6e1b445a691292016230c40f808300122e12041c02d121a11841458a34805b020c0168b70810701941a78b4c805b00b45c2806501062a445a6835b16c605340b3408384060192016c3cd00c900060168b8500ca075c54883630ee208ec1e88001172214b44b38ba6805b0004032820700022e44032802d1522083c5d3402d800207d4032400180ca00045d2802d170a031c4d98a90805b00045d2815b146a01943688941128a2e9c0498a9102d2020c1278b4d234a47240d1912916e20cf41ba918516c62d6c0168b9f081e039c8b7895d0c62037c26f854d08a65da423a4093974e00045d2815b146a01943688b4d2252057a000d2dd170a056c06390e700ca1dc4548836307a2206c44a881d10a628d42558b9f019e13dc4a08945174e097c328939d25d2524c968823f0c56182430583ff27be024c9ad883310622dc441f85b10e0e00020adc065174e008c54886d102b612c45d29525110e22ec5a68213065d056e0118a9100ca229c445952509622e92032c9431752092c2c98ba70ee609cc0ad82631522126c28f852917422e445a68065114e22a4445881f23de100c13b8b8480cb01945d4824b02b6098c548851f17421b045d3877304210196032824b02b6098c548852917222e9c3288ad080cb2d341258ba7146a2ea40ad82631522147c5d086c10b26126c3b9806f00ca2e7c32891af0f4e229c108c66b0c0e5aa2032c2631522092c5d38ba902b6147c5d086c10a522e444a1968d16e213ec5ad865f00c9056e1088a3502b60a2e0118a9082b709cc19e824b02b64cdc5c2415b974e092c1398ba906e22dc40ad833d0ee64edc097827317520ddc5b186a319f909de3c082770d82156c3518edb111a036439742778b6616d44c4421184e60cf41258ba70ee62ea416e8211170909ce13982631522092c5d4851f14c62e82139c2771752198c5d4878104c62a441258a3504e6147c5d086a313c509ce1258ba704c62a441398b7102b61dcc5a6834d1a0d09de1318a9104962e1499b835f169909cebe88ba884c712ec5d4424b974a2e9c96e8b4d04960b5a12fca35174e1dd448f8b9e84974b745c2877511962a44201881b112a12c45c89259095e2e7a11cc51d2749084e5d4836522521d1c328900b173e))))) (q (q (q (ReplayFast.packedGroup 6 0x3762ae8c1e8067603c2c982f30046031c55b87f525ae55da015c0eb0ac615745ac8c3513560b5a00fc887110a1eec3e2818b0412076a00ac2112df22f62009c0dd00262bec58f802b28da0004a74881d0f960ecc11a8579003e2c240198775265e1ff451180c1015e26fc10581d9025e0e8400a809524823b6c7e2860d164103760098afb163e00aca36800129d2206c44a8579003e2c2401987750ffa288c977843f22ee199a015c01f00262bec58e802b00020ecc47d96270abe04f487e8b1b01b31b044d1402b8026314458e801f161200cc57d8b1f018e1114b708b2121fa1de44f1816d11c2037200fc01f0962004c57d801f28da00041d98a23015e12ac12f401f803e00cc58f801315f61dd458e8c510056288c06c8001076653a44df80af25a6589c40e820b0ac2156c9c187cb1636076426689fe80572c7400f8033163e004c57d8775005600041d994e9103a222c0769383095a0a94bd8864513c22c6a076c02b00022c740098afb0766589a044d34709b2143a009caab163e004c30786111642007c584401381f60f4c0448b210d4e004a044c013163e03ec19e836915c202241678abd0b96099c3ef828881132c7c511808901da202c58e40ed944603ec1b48ae107ca2c2435880ec81f700cc8fa968101f62c8400f84bc81f75a04511877d301e000458e8237163e1dcc3078089124e1cc439b8b1b0e0a156cbd8899d1bd64c9422a8b17157a0bfc8b740ed963e007c5908a230112183c3be80d900025b9c3b6833d124e1cc439b8b1b0e0a156c2bc8b1d291e26746f594b90ca6115458b8b191b3a2af206cc01f0107020cb5740338d62004a015c02b15f60edc009402ba8da007c59084ad163a2c7c58b88ed1555007e00f803300562bba00fc6a301b2007c4fc8012803f2bec06c84b100020ecc00f8645095a0a9206cc6a3035e288c0158aef0e2a2c7458f891704c24a9c32280150656156cbbf8607125900ce38a86a326e20ee471b402b922e00ac2bf89a480571a8c0d78b1d0002245c46d801f075a220458f855b00524b4c511401f922e0982009cacf01ba1df4015801f002600cc0c980d900020ed47b580af04f6288a06cc249301e1df4a3681fb242a02fc0fc8143045a06e438882a104e612f2019c013005603743be8acf0ab603ec1e980d9076a0ea40008aef0e2a189c93980330459036606e8acf0ab603ec1e9801300561df409b80d90e2a1c94811818901da26c42bf8bdc81b31df409b8aab163e1cc406c90570c2204b4584413795562c7c39687230d921ec4590860f04f903ee3be8b1f23ea3a64b408b1d0002288c1da92d2802700ac06e877d159e2aac58f85b9002603ec2738723045a1b243d88b210706183c192807c81f7004c01580dd0efa2b3c1c9850f2f7e2bbc47483a920320a4455e82cf2866525433489b08027004c1c98736802700ac06e877d159e245c1c993470fde1cd407d8aef11d21c4400983a90cd24064813829105b62af457091f7105503ee06e85b907a600ac3be8acf268e1fbc7228aef11d22c6c4dc83a920321ce482782910a6e2af482882cf09c20304bfd879c803f00ac06e877d159e245c00a801f0b720f4c07d93470fde1cdc39a85a311d219542f493c50be204dc46d84dd19e24e0a07dc04109c603ec1138665000607c4182401f802a00ac06e877d159e408c0fa87372f7e062400f866909ca26c20fac4e909c6064e0fd8eeb000106263be97bf18861cc2015c0dd0312064c7b581f5005600020fac57f0731064e1cc8acf076a15fc00041898eb62b3c0c483b507520004577863d26e1062606e85b90efa0e4c3e9875b155601fc3d89663058e0b9a06ecacf15f60ebc58f877517fe0f2c40d8895102a203c16882d71556042406e8b1d119e156c071839906fa080c38a871315de2c6c2af92f900020a3c04982750409037658f84b1095e2c2492c8b1680cb1de4964402b815e0024511401b80ca1e8200ac5e71c36025406e81af1c66467c1fe8011002a07d49d6800100361bfc32c93431cfe138c2c682991b25006e06e81f50efe179c0d783fd001e38cc04a8e1b057a002400d837b0b1a4a4c125819309ae338c0158188857b03740fa869105ad07d606e809503ea0ae62bc87fd11964a4c285838681bb024406e8095097a1a8c01182bc81bb025425e802301ba0ae4b6a82bd827a49a484542b9897a008c04a875105721e3c09e42b98772179c7198fc281bb12cc25e80dd12a9064e0c986f8854b2c7c58b8afb071e2c72056c49f09660dfc3e885a10b3e02b42124099812e02643f3429baa8a4c7456c8357167d0a6666083c3067d0a3654e8355171d078e31d863f0b01070e1938a3e83571a8447a419f832a066c51f4199aafe195c32d81aa80cb474440780648303116c7b4406d80da433a0a6c48b000100f60a6803c82c3299c4e986ce807b113c01e84b6829b00244ef403d889e00f401081e322e24fa42da85b70bd24a6c0cc813f13da18840a6819d0dfe398412a81610386071c6b984750301066694d93e90bd245c414581e3007a06640cf802306a5078e9f684a10ea6386c01e85e322fe042404784bd246215ec0f193fb20ae49a482c8f6b0906413a145c3171cc21bfc482427f80460b2a13ed05704f30a6484b4199a2fe060602a818081a310fc0684069a3ea09fc169827900d2) (q (ReplayFast.packedGroup 6 0x91c1dc8023020e00a4049935f2c1602fc06080b882031c8439683990d92002401186b1070d03660118b05171a04c464440cd80463ea200ec01d007e4cea050c57f0239025e35882ac811f4d149cf8200811b166c9818fa4809b0a1c142831e8037156c00d808f301e1df412480bf005a013401f81f903721e447b6877d09d21ccc39b87111c0901362ad801b011e603c01680bf004209243be946d2ff607ec33089b9011a1cdcb2295030d46013402085f1012e1452046c01b011e09242ad81f7036e38b4c07802d0efa04042d78003011a0282060c2d102de09d4102856b2d3a3ba2047c01b05a20b5c06d824700460adc012855b017e024c1cc934d001e006404780b904ea081457283b92d561f5205cc37d11c20e12047c2d7020e156c16b801b012602fc05c8247018e023cb0592150142204408086d88143006ca3697dd17c5023e16b81071c9101c61ae802a805b09240de802d04ad019e10780e2805b00fc0fb401b811e019c00d80710ab62de401682d6811f019c00d807116f200cc5f183b50ab6006c033807116f2023c016877d0e26030439984e112e9023e016803317c6499ca2f93b317f20eac060871b083205ecb4c402d8e26008c55980a100662f8c09883b5019a220455984cd18560574015808f2bfe21ac3e0802c819b30dc32380b500462acc1188713276615545fc81ad03b21f243f682b305220b3c5e640a180462acc1188c371806583c96f80b50c8e26d440c881d102e308c43288050f9621243f582b3051e02840d681c703b22fe4097813105222f8c5e686b10d5e102413280cd0056023ca2f84f3019f11541f5848c819b1c4c3bc80d90f6a30ac06793a317e1028661b92df103221940118ab30e261e2404788810055023e25f84cd0a0a30aa038c55b0ffa156c94982d680cf006c5aa806718f64b740158071169628bc4658a85031e2d22038c8cb150a4b7425884ab16ae2d245178397169d019e00d8b5500ce06bc5a5406780362d542ad8147042e4b745a48691145e1a8c4658a85125e10ac038808f00ce2d4440197310d825b1cad9833d1fba025435d80c5288e2d5c0a185ea80cf148c06086ab1e05006e2ad85930ac62d4c389801b150a019c8869691047a2d5caaf88871176443401587370d161ac45a1835d22d61d1cb1d40678c8a2a1411e871316ae019c05085292abe22044448895034902863898b4b01422d44266855528be12b472a40a196962d5c322823d0a3e12b4387406796ae1dcc3228a85047a164c51780a116961aac2608793169e2d0432f80e7019a2d4428f815d1a8e16743a388851112141c42387a5112a0ffc07786670952019ca2a820708aa20bc2e8941909190336266947f081e4ecc1b040a18b260f8a00dcb530ac6156c0118a2f0482077401580a10c8a2d5c0668b4b0036557c4448895047d03362c981dd0056008c51780cd099a1aac66681c900c6024446340a18ab6164c5a98563004628bc0ee802b0482092c5a580a1099a33345a887370d6e1a2c26e86df17ea086c303809d26ca16ec25c424b8ac62d5c2ad8b53004628bc0ee802b0036243c24a8736847f2d2c0d2c90f0cce2d5a050c0cd0e6e24bca2f87130aaa085410f80a1067a03340ee802b004628bc120868b2c1a2d449a39202814306a40d2808101410336a2f817b132a13aa00dc8cb0046156c3688527282229040f88b7916aa1334ac7823f1dfe02c493393b328fe1d841108bf90e360eb41668bcd019a006c99441f18ab6025a0ccc3d513bd02de011819b032a1d5a04bc149004607ecbfd811d13fa534cba8403f820e5ca401f81eb0cc2025c3c380b7013607c49d5825f0971025e05b81eb0cc2026c01081f1049600fc9d584b9033223ac208952104bd00fe12e80b703d6026c04b8019029200fc25c81530706209c12fc40905cd097612581f104b9092e0f8824b016e05240a9869b070d092e05b93ab097908de0108332846b05240cb826a844b138c0fd41ab8ef206aa0b8c77d02e1057e307815e842703fc25240438042010a052c76b0149084607f91f8822b1a8c109409f813e0452089c1010225082608496d0839b00fc0e641f5801254f2051c2150145064e11082a283170f1c3d4416d8506411a035c5e100d503e60cb80f882b71dac2a741438156089209bc3f5062903ee011838481db02d40ad40df816602d451b402b805630e496e8c1f005630e4a368b592cbe301c0158c3928da037c61d80ed148a304cbc484ab184d037e07d802b187251b45ac877b180e0ec41d3825517f61c5406f94a281f7307c6038c3b005630e4a368b5925be20743d388cb156e03b4522906f14f903b60158c7b1871037e0158579187100ae0158b5901be158c60f40df81da30ec0158b5901f6291496980af11f60ed47118c0704aa4a2455b906f0d62037a07dcc3b00562d6407d888f139103ee40f94e90012301a076cbfb187600ac5ac86b5183d03760d88fa480671c4c2b989ba805700ac16b80230056301c2c98033018e0b444ef83850fea233c06d8fbb2bfe156c04981730a6900ae0048c1f1876191c124896d148a572c12080b3005630d495191ef1c465dfc3a2864f0c9a220c442888910ea211c3d28491091e275c21e920f0bae00c422c820b0196225c261853e8067603c3dc8a45006630d4603877701c6018c06e9161183d) (ReplayFast.packedGroup 6 0x4c09b80c10ab64c5c5828a8d05ca2bf2060c125020e00149b980230026041c00484e9024a1104002809518f604249a381410f2e1b64be780c126b604720a0c125000a4d1c63d84ad0012008caee8013026e110404a833d095a001463d81090046010cad78b3100960e444fa413780462c0c59d89b5164d04a608384e90449049609286a3024a1ee404a927700ca38da092c7b90012019463d8023024a04a4093815909be45b40da4129824a1ee40328c7b00464f1426e916d1f564dca092c7b901f7002407d405980b207fa091c065204502f603280e280af180c02b40bb89ca1cda04dc09b0c7a0b4456f83d50459028e5c58131190d00567bf90a30912427a007c12300120054377837706e202f403580950f02008427881fd0146003c0f1829d05861cfa007c129012a02f4035801509ea13c41b88065243600841e982d300b6102409b8141001e28fc16485452a1650bc811400f804213c40a0840909ea04947548175001e542c05d90228283133cb63826d139904de223801482530dc41bb80bd00d6025400a84f103fa028c30c822102520b4c09b81410b8a24040c885468283025403580bd06e20ddc00a806509e207f40518781026e0b4c37780210e7e197c25c91a10e3904de0f18c0081470054377878100421c241cf8719043e028c1618580821f01942f881e3005100561b880bd00d602544038065012a01ac004921b25360ddc1b880bd0da2005427881fd11e2134c0f18fdb07123c547948f09021e3d6417a40bd817a048e90d8276817b048c1bb8137007e0a7c05e413780d60194b57921b06ee2f7403580650312408a091c12300d6019439b4123a3ea198c091861b0979048e3c083d7042a198c8fa806b012a00844f189c11fd21bf40e784eb038a184c35e812308d212e2096cf191e120c0c794411f8c82240208bcd2f022e0d74146411d8c8e2cc2008c0190022520a07ac1071f0d036e0738d8680d701ac06d8a5680d701ac07140db8a96093c44d806b8dea1784ad280db0dea0084bb4806a81b71bd431280db0046019407a91f305ad03d62f080db00461bd4ad2861f0bea232c18892570e9e113425c80f50336036c04186b106221bd42f0861f24ae17dc2fa95a52ed200840c9844d01ea052c4f6836681eb008c97a82d7049e03d2080c76f0dc2492c2cd40f59c8a1c7a06dc0db0efa284496e86f50bc2491c22380090f6212e438a813481b71ac408f40d58042010419640d3854e3f6205fc651017d0306011864701e902fe3b6866a81730da409b40b18292050204cc7ef00ca226a04bd3fb2bfa02649b24079807e02dc7a5406580f2019404b92ab057101e603c8bd700ca4aac05880970d464b7496a40b19196025e03c84bd00cb024403240798012008c05c8079017e02c43928097040502fe03c83b9001202e410282d100460354300876681630ee400480b9040a548403c83b9000a002405c820505a2036c0858a3f096648bc33d8329139d01e61dc8005001202e41028023018218941c2832900f2041cb7b873d1c3a1a9405885cc80f30014004802301820e1405f807901a631ec19e95dd2bbe414c5bf8b7d16ee11145c040d3877255b2060c0b901824a9c05c80c10772002410288a524ed030639086c8817f00141dc800905a202e401180d52cb608141be83290f1e0e1a049c715119101e612383b9000a002405c820505a2036ca0a946d2a4228fc0dc81bd2eda12cc06985fd02ca01e4194867b012502e605c800500124c5205cc75b0ec21cf415640b19eda49a2054c0a904320b5a054c77905a602a431b86830c6a1b040b284b68153008416986ff0e4206aa050c6a30e6d023e2bf91cf02925fea046c0ff00724d64374403387a6199200fc0b9015200cc00f8933097900ce05c801f017e04b4021401f803e2ad4082801f156a00cc0418b57017209345f283b50152290c61b8241183a006c058808c810705240504033817202fa00fc0b9015212f405c80a9005630dc00f8be50afa2fcc521852b2b0a220c4258c1d006630b465d935b2d1a30cc1ff8c2508ae1262019c01f241a02a452180b9186e00ac0bb824d04821becb0697570d16020a00fc0a9148602e461b802b0a56561460e801b04821ac4019833d017e12e45eb90890afe15cc5ab8c3301623a2400f812f011e143c2e18315185a46ec1918bf2817f02a425e4033817230dc015852b208202a452180b9186e00ac2959585110a1f1460e801b02ee0904063925d16ae00cc0588c33039206c40be81da81734b7416b80a98152002460240a998f630dc05480b92cae589a05cd46d018e30dc99b80a984a614ac01580a90f71023e0bb975716ae08c4097802b067a0754b2b8c0506d22fcc358831505b2023c96e8c36815302a419e84b1186e307400d88ce81531a446088253186e14a419e9337186d01de0bc920302790196002832a80bf18fc4ac4029a6e63f6c2f840058f7200241dc81bf020202e4014806501520c540aa8107000a14f425885c700420cf411584ad043e395419d809124ca070403b8e30800b00a40df83b90202017c03285c70d5e008c395800480cb008c032838680bf0084a0a805f018901de0dd8bbd0b9a3db430780011aca157c6b44029a82a02e41dc87e301f61abc01487150e26042c03b82048053040401492a68173040400482d101b6))) (q (ReplayFast.packedGroup 6 0x963518015001231ec0118025006e12b403a8c510316206c44a805b01264cdc051409380ea016c63d8015004a008c0048c510316206c44a8815101e20744298037095a01dc025800502124e0c87783af0126028e5e98c1a81271ab400988cf1366156c6ac89f311ae19443038453055e0ffc41580c52612125c24e8c5508aa082c4b78643051e0a5cafa8d012f2e0e3416d8cdc80b700940048c7b0046449c02d4075804a1a2c00a802300ea028c46780930ac62f0c4d98a9a8147009400a800900ee012c0028c7b00462cec65b8d8f075e0e6c8c68d83103a1f2c0518107024e1d540c0933101e9028e63d80092bd200540258cb7075e008c59d823b20da2efc05a83cf01e607646c4855b035a4b9203ac025006e12b400a8c7b00ea028ca44881b112a191cb5b86671af2183c61140a380ea009401b84ad002a00240258c7b0046191c1d7898501f502861d786c680eb009401b84ad002a002403b804b0046233c09b8563012601d446c88c8812701dc0128015119e04dc2ad8037095a091c8ea810703f101d612189b5152626cc5d74025802a00240258c7b0046031c466976f022e009419a4037806e02f48204037817a31ec259801500ee012c0028023027a03346ef8647075e00dc8a690b4806f3eacaef916d093e136423240258766045a00ac00918f6008c00a8b03009600dc0518d2d00ee34643fd8647004a31ec00480151a5a346432380370ff6008c02580771e963dea01bc00918f600546968077000a031c2bf81071a32191c3aa88c5006e515c6c2901b090e3dea012c1071ec500560118015002600940118009002a2c14323877300ee012c0028075018e15fc0838755118a00dc58094570aba361203ac12f15962a347a583b50ac602d47e6869513b900960118009002a2c14323804b15960ef454683b50ac602d44e488850fd60ad200ac10700120054025807516c2322411e8077000a31ec084802518fe191c4c88563016a19440928faf1e0e32041438185087a12b4311402580120054025807516c208f463f80090096322403b800518f6042432389910ac602d43288faf1e0e3204012843b018101d6004804b002a322411e8077000a031c083857f18fe1d5401b88c5190a515c22a855d1172265c56d8576806f002403b804b022a049a012c0090096322463d8647024a60146409327095a184463e4015815a005403b80250ab60282012c025047a00dc0a080150d461b0c3bc92c90dfa181cb21864b1eba1c540874025847a00dc8f78889112a1dcc0a080150ef200240258c7b0a521a8c9648607024a19ac32586531eba0094389809312fa060a01bc141047a002463d80751a5202b4aad8b8d006e0fa42af81b10e761f0c3e28875110a14fc2cb84bf22da22aa056c57f00ee005407e824700ea050400280ad0d46001427540ad8d463ba43bc821d02e6079c27a407580ee045400ac1410012012c0118015053634c42959525110e22143dd88650f8a01d469480ad2ab62e34a8a80b51a3502b6004824722ae06f407e84bf147e14140b98d2480eb002400a8d3118f657a4011804b05360504002803700ea349450586fb08021a2c09784bf07b101d663d80091a6257a401b80fd048e008c025829b00ee05cc3b18d1b070e02b201bc0090096556c5c680d90d2900560a0823d001231ec01180152aa614ac01b84ad197634844288d2b0ca2191c46e4015847a002402580232abe22143e28143002a01d411e955f110e1eec3b98009088a4d2c0c6812f077a2e3a00ac23d2abe22143e28009009631ec011814301d612b400a8d1d1a260dac85940158012012c011801481d7002402580231a1200561c3801480eb08f4aaf88850f8a0024025802300ea03ac0a1c0c70f7a078408b40eb888a00aa00ad55f1112225403b8005021203ac32389c71e6a42fc33394f5020e03d400a882d03010506004804b02120f12094c0090096055a07dc259190d03062568812817b04a4025c6b1009502b6002810701ea484c0c04077821202f202dcd69266e346a025c05b0f72019402580770c4a38ec38a86f7124e002408387370ab60cf40608c7b0212008c2698b9b0026255c03a818280b71ee4032804b00ee189471d87150c0e03040118c7b00125774002810700b61cdc2ad80a716fe04945be40778f72041c02d8065000a54e43dc80650096143c76d81590e6e136c63d80ad00ee422a056d2690097041c02d87b900ca1cdc2ad850f067a00840608c7b0212008c13080fb06d2577402580ad1736408c4489565029d02b600295388097001463d80230c0e111c9ad80ad0e062cc4025864714f102b60118ef080b7041c3dc80650e6e0504056805b004631ec3dc806501f6577c9b9405b8f72019439b8141015a0b9c0858c7b0966143c3bc8e3b1db60db40ad871500b60d820a0c7b900ca1cdc28780210d5e12b4130833106fe1d0c07d877d0d5e03f408581c3040904de00281070b4d049632385988183042407186b100ca5aba05dc453096500160608125000a025409b810901c6030409280050012049c05d8158826f49dc71b41298012049a08ec01302620002060c129020e00240928441000a025463d81090046030427180430d624d1c9b995af00960ebc34240c18212049400284e9020e03047ec937302fe134a060c009004631ecaee8125095a) (q (ReplayFast.packedGroup 6 0x183c1dd86b9009e329c3289245006a228438288bb0dc21a2c398404f996e040c56b837b04aa183c1e983d5009e04240c080e70cbe327433280b30c8e02fc13e902301ca036a05fc10315ae0dec12a8cb706de31bc56e88a710921ae4483868b193a013c215818100f2510c18d855b13f61242040c04102060f4c1ea82e7196e04245f18081009e060403780bf11e2329c0b582c30582199464e80e50c8e036c43c408181022b5c0818be3009e32dc08480bf194e010c12a838311aa5a346564117889203ce072916e817f042465b8693012f010c12a40818206277c5f1804f00c632dc084818106f60b9c12a860f0102329c05f89af114e08cc3d38b6b01de02ac0584081810202140cb80e70fce05940b3845104f9013e08180f3192632dc5f18611008201a4792804100d2324c65b8be30c22415c084818103ea4a6c0cb827904aa02aca6984fd012e1da4077804f140a1e9c09a88a7017e329a079cc9301e60422081c025007903ce0398be280f7452cabf8442809309c4024807a80d3003c3124015844e0052012c069004a3da2034c06901561b6205cc041033602e4070c191268e59144d5877d049226e405281f881bf164c01e40b98af2037c050849f017215cca2b92170269037e05084a30172496c08f82e681731ca4391858b0172195439686a30d5a15e4271857f247600f405092470b765a5c81140b9894244bc2b780a0810f5efc3be836f0d2d01de35182e880bb1b5c06f40518e1602e201cc17505990096071808701c601741f58039041208a4050803d004a05bc07988ea804b00e4008813d02f639c475a919501c2014420480250f5e045c1248e99041e1d440de80210e3d017681c81b701c645c422780770dfe046c820810309ca017419b929b09be06a44ae81792b9a1fcc245813a836f075c07141a984a206dc04581a8836f01040ce91f4830f325c0c341b5a91a557c3a3869e811349540b4840f0112144a0d7c51d0d6e141c106810c81531d14bd0404380861a8c0548e3700da49da054c065015100263b5800883571774a1540db8cbe036a05bc149016d06960c8945083370644b57404380d2010a0c9c19123e5011e0238191a8da06020c7c14904d506363ea83210599043608689d6831706040c2d2dd0081060e306962c81e7057417340df81be000405780f2830300f4034c06500d20102017c02f209505ee01c948282eb14643764005800a543a023c005008d023600289d8804300840464097800a025a054c005015105ce0028bba80c3008403040df800a037a076c00501d901a60028068826b001409a4113800a044a0b7c0210d19059601083be802f008400b415d800a1a720adc0050781056600287c682af001445b4155800a3a4a0a7c005198d038601080e0829b00143554147800a1d5a0a1c00513f905060108dce827b001491541378042352a099c005144904c60028ea282570084236412980420702074c00501d1049e0028604822f001416a4115800a28aa087c0051491042e0028a4e821300145294107800a287207fc005147103f60028a3a81f7001451040f5800a291a079c00514dd03ae0028a4c81b3001452a40d1800a2902066c005143503160028a4a8183001451840bd800a28a2056c0051459029e0028a188147001452e40a1800a12e204dc00514a1024e0028a26805b15d401640919fb618ec474407789d2040a03ac62500db003c020404b80de012a02dc21101c5012e20e9524808f189c08987368083001416b403d800a12f2017c03d1e32414c017905900ca40dc0c285e7000a02540489057233e38cc25e843f0516069c271875f12ea2a3a017d053007a3c64017843f012a415a017c04109c600bc02084e90bd238cc0238f6a808345dc020905109ca025482b860720b619c4829803d1e323f64025811103a64132020c4dd09ae45da017c03d1e32113482b802f1ed6001402087db05a60adc154827120320afc8024041808200f42268441209a415c8298f19106e5d6426b9050808300bc7b586451916011a017c44d08561104826805b000a1914645905520ae414c01e8f191fb200bc0bf804120b61374828811109f25d6447c8839106a1edc3c681330abe131a020d05720a6174c01e8f191fb200bc268903700821a2c36b80d124d613bc802902702561a24190879f29f627ac17884d505ea13dcb7f88ac80b7415c2f69053007a3c64271905b09ca135c7ec82bb20a1012e82d905720a600f478c8fd905160344935900523b2409a023c0ab20aa07ec4ba814c801700ec07f800b11fe2424a414037857e239404d4025808e07ac0f2820e80470c3403c401586464c7a002c12903da009400a807700b6009403b803703da00540118005002631ec6b48461102a203c0258c9d0ef2009403b806d28a2041c67f857f2da61c4c6b18d810d7d01b60f68015004600140098c7b1ad2118440e87cb009632741d78077000204c488581151ac500260ad8472800b01d4012800900ee012c0028c7b0126028427a84f10ae629b403681270ef203f408587d3000501b603b8005020e3e1c0f7806c814331ec0258009002a01d404980a1004a01dc00280231e962f7439b80a70ae61524a2b83430046012c0498f4b001201dc00281270406045489795388127009403b96ae80eb009400a807700b7233c01bc55b0e6d) (ReplayFast.packedGroup 6 0x1048fa80392886050c0388e7105ce005c0394071a3ea060402380d3068623c40be81a7000d019e020807100ce39c4071406780e2019c0d3844f04fd01c602c84e300720104949807106de01ce2fe80a080e31ffc01b85f100ce034c73888f102fe001a033c4e900b301041738047001a0b1c162805180260f541e9804f8006014400d403985ce0b141638041031620b4811809d2e5e510c0a1804701c6092447783d5007202942a481f6804f006c0138070809b45bc17340478dd601e402381cd1e96092403340478292093c0458146807b0b04173401385fa0c5c00d400d830a060438a800523e5001e0098007030a2cec00685630aba2a6c0408b36801b001c0c28b3b03020034063857f119e011c5828af504920edcc07819301c2006c0cd87110752237c2328143007e0352006c007006a061459d818101662a6ca2188fb160a00340218f9d167e15cc3b780dd166d00361da83ad00362bd435897be800f191c01a80070166510c0c281811ef5001e02083130efa001c31381130349001e0038af305ce001c4d58b35301e06040068647006a02cc0e58ab30c1e2b743a688a7164e1e9c32f80e701de01cc58880b901b6053c02c905705c200fc1d4966b141a3f8a006c0070086061459e4007806a02cc17385930142003400380df081e02e48b74007801a00f40b9891d0c8e00d4260800d04821dcc2158081165a157476b812522c227444738883110a082c06480cb000e1d14327864d10ea211cbc2853f0922175c081403d8c8e003401a80df007a218c4338861108e1e9444a888301de199c9438ed700c6181c2ad804d019e16ea01ec035001a10ac01e855b0aba02e4026c593030200d4120916f01b60ffc0d792eb00ee2ce201ec647098209043b99287024a45844e888e7110a083406480cb000e1d1c327864d0fd6211c05f8491091e175c081845501861422006c647009a00d4a2180b3006a00f42b192d3076a003201ec593007a02840c08a97009e156c389910d153a020c25f8789043e0224a2f8faf093e0fdc1fc812b1d623f1a044c593006a028401e804f03020fac2d3849f1f6a022444482390a262a52044c2410ee61e9444a80f101de199c56e80070c161852041ca9d0b26060401a8fc1099a2a5475882390d6e0434443820d251d013e01a8793150e23f4215849304821dcc943812522c2239c4e88887110a1d1c327864d041a0324065800710ca211c248848f0bae1154081916f07fe103c2848a94809b191c01a80b31dae22142ae88472886164c0c08491091e0fac22a9538806b045401a80a7009a024c0d8804f0026061405e81570ee647bc44287c5108e02d432380a9024a3efc0ef84910bae04441da949f0079013e0268093006a029c2af8185017901360c28573017a060401a80a7022a004ca2180b50c8e158c7e64035808602b408a80350c1e033201ac19b00d615fc02380fb006a006c1d490568097061401e4035830a0604b56401b830a010404b801b01b2327c059801f006a09040c086d10ede012c56c804f16da158c2cd89d122c215044438885041a0cf41b788050f8a31c4ab386b9009a31e41b98100809f1dbc36880d90482052402788871112201445d87a501de03c4031820d034231c412286b9069e013413786e6809f1dbc12081f10b35012e00f8241241a012a00dc01b0c8e0314027804304aa006c323803503a2057c5ed404f8106013c021801b0c8e060464680a1011a02245c140838036191c02780831919013e00d8647018a00d402182550a4e183412081b5067a1504020401b8136156c01a818100864d1c12a801b0cce229c44595250156013c93889a315aa157487740ab8036060404d855b0e6e01ac89c404f8036199c45387a71116026c2ad8181008609549a380ab006a147418d804f0272158c64c404f8ee64d6492a89a301620ffc02782690181006e02182550c1e006a058c77324aa268c0278b648037026c00d8bda8157026c2ad80350302010c39b93470d1601ac0558c95021e1a2c12a803503025b3c25986d51bbe14ac901935909ba1334270849f223a32447fd913107de157c8fd40ab8086095430685270cce228445388bb11161b94aaf833d045e226c020409b812e00d405592871112225404d8add17b502ae062809b806a0034021825501d6043c04d80ab01da03d429580b1020d026e01a800d00860954075810f013612fc07f852b02aa041c4ae840f014103fe01a800d0086095407ad62d0c1e03fa075c5270305026e01a800d00860954084809b0152030405c80eb299214ac0aa810702d2063a075c0350c96194432980eb01ea039c25483ff081e042c0aa85010b2902a605489908213060404094430ae63f32040c0b925d500363b98241250e239cbbf80b322c2221c4418885111e4ce43a387450ca2193c32689d1101e21d43f588470416083406480cb000e123c24883df087a175c05f81030a7e119c4cf8845108602043e782df0366003433b410393524d2423340bf84b60ac2006c5d7087a0f7c05f80810562096c1c5800d0206119c42091831126208c0d58c3f0231040e29f84c3115a06aa05fc845116a119c0d5853e81031fa414982b0809f5ec404d8415194900d60208be3006a0cf42a08043004e2b5a01accb717c6040c0c0804105ce0f540408ad706f60dbc12a8c6f0eda)))) (q (q (ReplayFast.packedGroup 5 0xadc00392230995000e0d1816323fe4bd400082f11362000c17782c305cd00be0218041002e00bc018801f2cc621e402390ca806300bc020801708560b9c1b7817707a6000417882b7000e02dc14a8030805f010400b8001005e007c00582e7003e0004178838307a600de0288938805f010400b842b000200bc173400b8016598a017c17707a60bc415b8007005e00c604c84ca805f4bd4178841f07a600bc98f800b80fa2bfc17b800a805f0f4c0d1816323fe4bd4178841f07aa209400182c305dd001eb31802f1e3200c4003400dacc62f84015400b9e120a147e840018036000402c4007a0ae3c6402490048003006c020837506ee0da403385ff001a0c1c1868153290a015401d800b00820f4c09394870022018c19e844f00020b9c05080f304bd00060d6812f252612ac2ad84db000e0dfc0a0953919aa000401b827d26e60b8c02e8186801b019c03f804100e20034033801b06d203e42ff83d507a60b9c4bc81fb0242408c161814500be1c2c02785bd045a13640b084490a2501c600d806705ce01041ba85ff00224654811818503120284184811680df11248b74067803601041b483b728860a5202cc01f06ea0102028c2c10fa9009ebbd807a8047039c8b787e702524da409b401d93be066409e9357142a1b4c0ac8055003a04d40ad401f8082008c00d81850302007c0289443029a016401396370239009e021802300b2001c0139041070606140289443029a02840c08f6107a60b9c140815d01ce06347cd8171099501660c28051008600acb4880070a56004c0684051b01e008c0218383030a060402895ff002e46a42bf87ee80a306041738249003617c49b982c10faa00fc8f8402380820edc00381850046510c021802b0a56035a011c0d100262d5200cc3690035004e02080230302072c3be97bf00b21f4c3988013008e408c0c4809f00be006431086d28027004c028803d0426408a02cc02303025efc3be804b0a1e1cdc071805900ce00e4002902280731df439887d32f7e027c02f8039033e001a033c1810efa1cc438897bf00521cdc3e9850f008605dc037817f00ce408c04f803909b657fcad680a080cf011c04880d280b3134c04888f08047072ca218022809b041400d4023815e3dac358802280735efc028403387aa00ca01bc233046200d2011c3b5003500360068b6e802f061400b818120465cf401c804d0141005e00b82e7058a016402083d307aa0b1c32a80710446019c0358039004645542fe81850175008e02c8017004601041e982e7058a0f54163865500e200dc032822311e2034c1b7800702fe17c2038c30912ed005e020800d1cda) (q (ReplayFast.packedGroup 4 0x7a422783dd2f820082004c3d523420f4c5b781f317de0b9c004921300de0282004c2e70142097c32f844900a623bc00484a88017000c00082f1001606742e7400b8006002c008919505ce000c0058011000e0004178902305820d1c01980e500de0614050400b81ee001c001836f010a0f4c11b818501421124011400793be000e00082f1000601040038313001a00fc1e98027006e002c33f80150c59002e00080030082003401f8007005e023c005801e805f00b401f83d3004e114c932911b00ae0c9c3d781310e3d009e0a180d4801b000c02083d523420f4c003800d005e0544273879b2292009a017d25f008a313c013c8e301410036006815109d2139c932879a801b07ec0228c4f09c64992003c19b000701041ea802f002e0004001800706f6009c00f84e705f1001e001804107aa0f4c017801700020bc4003801f09ca35441c184db09ce45b417c92091d2219945f5803101d1001e001802f09ce010400b800d00020bc43e997bf010e0be4265400380820f4c017801700020bc4001837b030a0dc400f800b000e4c7c271803797d60282001c041002e00041788003003e0e0c00582e700630f4c00082f1006d001eb318a77025a2a0c14283031fa1000e02083d507a6005c215800105e205dc97a836f23fe000c98f800b05ce) (ReplayFast.packedGroup 3 0x1040068017000e0d741a2835b006a107c07e401180960094020800d002e001c00884bb00560d0420f80a280230034003803506b2007a006c04123ea01040258007001a00941ad8541003d003602085410082004c0258007003e00941ac800d301e2a72006c06d1259002e03a8000800f0034032800100d6061402080652f7e010403280690032010404a800b008e408c90980070141003602091f5009a038c1888041003e005c0c0816d301e016c8cb82ab0fe5002e647801a80130bc48d4400781b60b9a001c2f10fa6021c4d840018096000c00082f1000e002c11a801d046a04f401683d305e200240bd820f00aa))) (q (ReplayFast.packedGroup 2 0x4007976900d6001c00b82632f7e00a40048b30800b0614020818b001a002c000806b000e00141b7809507a6005c40380b7033a0654091813f02961f8401e844700c100160208007001a062c000800f2ed201ac00b82632f7e1cdc01480092706001447b400382ee000c01c80b7204500360258011004a) (q (ReplayFast.packedGroup 1 0x1040c5800d000201acbdf8041001a001c0c58001001e098c0029769002e00a40048132800b0614020818b001a0004035800700060104002818b001a) (ReplayFast.packedGroup 0 0x614020818b001a000403580070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37072 : (runProg 6 (evenMask 217) (s37072,get4 s37072 0) p37072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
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
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h18 h22 h82 h84 h86 h88 h94 h102 h104 h106 h108 h120 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R (R Z7175 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z727 15),Z4676,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1770,(R Z5262 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2635 113),Z6132,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z176,Z3756,(R (R Z7271 u18 18) u82 82),Z176⟩,⟨Z978,Z4899,Z978,Z978⟩,⟨Z1933,Z5534,Z1933,Z1933⟩,⟨(R u113 Z2952 113),Z6339,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4052,Z7733,(R u104 Z392 104)⟩,⟨Z1304,Z5007,Z1304,Z1304⟩,⟨Z2210,(R Z5678 u102 102),Z2210,Z2210⟩,⟨(R Z3122 u108 108),Z6723,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z581,Z4354,Z581,Z581⟩,⟨Z1443,Z5136,Z1443,Z1443⟩,⟨Z2401,Z5855,Z2401,Z2401⟩,⟨(R u127 Z3297 127),(R Z6935 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R (R Z7199 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z748 79),Z4739,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1812,(R Z5286 u84 84),Z1812,Z1812⟩,⟨(R (R Z2696 u84 84) u120 120),(R (R Z6175 u18 18) u82 82),(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3828,(R Z7338 u108 108),(R u65 Z233 65)⟩,⟨(R Z1074 u86 86),(R Z4923 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2006 104),(R Z5557 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u126 Z3002 126),Z6539,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4100,Z7774,(R u65 Z441 65)⟩,⟨Z1369,(R Z5027 u102 102),Z1369,Z1369⟩,⟨Z2250,Z5730,Z2250,Z2250⟩,⟨(R u126 Z3208 126),(R (R Z6758 u18 18) u82 82),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z612,(R Z4436 u102 102),Z612,Z612⟩,⟨(R Z1497 u94 94),(R Z5159 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u104 Z2495 104),(R (R Z5964 u18 18) u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3392,(R Z6991 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R (R (R Z7233 u18 18) u82 82) u108 108),(R u65 Z68 65)⟩,⟨(R u15 Z767 15),(R Z4780 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1845 104),Z5427,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2745 113),(R (R Z6211 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3863,Z7665,(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 Z1158 88),Z4960,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2095,(R Z5599 u102 102),Z2095,Z2095⟩,⟨(R u127 Z3050 127),Z6596,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z491,(R Z4153 u102 102),Z491,Z491⟩,⟨Z1396,(R Z5058 u84 84),Z1396,Z1396⟩,⟨Z2319,Z5763,Z2319,Z2319⟩,⟨(R u63 Z3235 63),(R Z6837 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4520 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5188,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z6031,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3439,Z7025,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R (R Z7251 u18 18) u82 82),Z139⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4859 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1893,(R Z5503 u120 120),Z1893,Z1893⟩,⟨(R Z2855 u120 120),(R Z6252 u94 94),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u79 Z341 79),Z4008,(R Z7704 u94 94),(R u79 Z341 79)⟩,⟨Z1260,(R Z4982 u102 102),Z1260,Z1260⟩,⟨(R u106 Z2172 106),(R Z5629 u120 120),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3093,Z6668,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z531 15),(R Z4216 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1412,Z5104,Z1412,Z1412⟩,⟨Z2357,(R Z5805 u102 102),Z2357,Z2357⟩,⟨(R u127 Z3257 127),(R Z6896 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z696,(R Z4590 u102 102),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5230 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),Z6079,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3510,(R (R (R Z7048 u18 18) u82 82) u108 108),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3578,(R (R Z7180 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R u15 Z731 15),Z4696,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1788,(R (R Z5268 u84 84) u102 102),Z1788,Z1788⟩,⟨Z2652,Z6140,Z2652,Z2652⟩⟩,⟨⟨(R Z188 u84 84),Z3761,(R (R (R Z7283 u18 18) u82 82) u108 108),(R Z188 u84 84)⟩,⟨(R (R Z992 u18 18) u24 24),Z4907,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1943,(R Z5539 u120 120),Z1943,Z1943⟩,⟨(R u113 Z2958 113),Z6448,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4072,(R Z7743 u108 108),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1318,(R Z5012 u102 102),Z1318,Z1318⟩,⟨Z2215,(R Z5708 u102 102),Z2215,Z2215⟩,⟨(R u63 Z3137 63),(R (R Z6731 u18 18) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z587,Z4364,Z587,Z587⟩,⟨Z1447,Z5143,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5863 u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R Z6977 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R (R Z7217 u18 18) u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z752 79),Z4747,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,(R Z5298 u84 84),Z1817,Z1817⟩,⟨Z2700,(R (R Z6186 u18 18) u82 82),Z2700,Z2700⟩⟩,⟨⟨Z244,Z3832,(R Z7442 u94 94),Z244⟩,⟨(R u22 Z1086 22),(R Z4927 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2029,Z5564,Z2029,Z2029⟩,⟨Z3006,(R Z6552 u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z450 65),(R Z4112 u120 120),(R Z7809 u108 108),(R u65 Z450 65)⟩,⟨Z1376,(R Z5033 u120 120),Z1376,Z1376⟩,⟨Z2260,(R Z5744 u120 120),Z2260,Z2260⟩,⟨(R u126 Z3215 126),(R (R Z6763 u18 18) u82 82),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R Z616 u108 108),Z4464,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u22 Z1505 22),(R Z5163 u102 102),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2511 49),Z5992,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,(R Z6996 u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,(R (R Z7237 u18 18) u82 82),(R u1 Z91 1)⟩,⟨(R u79 Z787 79),Z4816,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z1851 104),(R Z5440 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z6216 u18 18) u82 82) u108 108),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z302 15),Z3871,Z7687,(R u15 Z302 15)⟩,⟨(R u88 Z1165 88),Z4966,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2107 u42 42),Z5606,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3061 127),(R Z6611 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4168,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1400,(R Z5062 u84 84),Z1400,Z1400⟩,⟨Z2329,Z5779,Z2329,Z2329⟩,⟨(R u63 Z3244 63),(R Z6851 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z669,Z4538,Z669,Z669⟩,⟨(R Z1627 u24 24),(R (R Z5213 u84 84) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2536 113),Z6040,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3455,(R Z7030 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z153,Z3722,(R (R Z7255 u18 18) u82 82),Z153⟩,⟨Z924,(R Z4870 u102 102),Z924,Z924⟩,⟨Z1911,Z5511,Z1911,Z1911⟩,⟨(R (R Z2883 u24 24) u40 40),Z6272,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z4025,(R Z7709 u94 94),Z349⟩,⟨Z1283,Z4987,Z1283,Z1283⟩,⟨(R u106 Z2182 106),(R Z5647 u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3097,(R Z6676 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z545 79),(R Z4240 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1421,Z5110,Z1421,Z1421⟩,⟨(R (R Z2371 u42 42) u62 62),(R (R Z5811 u102 102) u120 120),(R (R Z2371 u42 42) u62 62),(R (R Z2371 u42 42) u62 62)⟩,⟨(R u127 Z3261 127),(R (R Z6905 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z706,(R Z4606 u102 102),Z706,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5236 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z6087,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3525,Z7095,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R (R Z7185 u18 18) u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z739 15),(R Z4712 u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1797,(R (R Z5274 u84 84) u120 120),Z1797,Z1797⟩,⟨Z2666,(R Z6152 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R Z193 u84 84),Z3765,(R (R Z7287 u18 18) u82 82),(R Z193 u84 84)⟩,⟨(R u22 Z1025 22),(R Z4912 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1950 u40 40),Z5546,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2986 u42 42) u62 62),(R Z6476 u108 108),(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩⟩,⟨⟨(R u1 Z415 1),Z4081,Z7757,(R u1 Z415 1)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5017,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2236 u108 108),Z5715,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z6748 u18 18) u82 82),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z591,(R Z4388 u102 102),Z591,Z591⟩,⟨Z1471,(R Z5148 u102 102),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5886 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,Z6981,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R (R Z7224 u18 18) u82 82),(R u1 Z39 1)⟩,⟨(R u15 Z759 15),Z4754,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1822,(R Z5303 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2727 113),(R (R (R Z6192 u18 18) u82 82) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z262,Z3847,(R Z7639 u94 94),Z262⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),(R Z4932 u84 84),(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨(R u104 Z2074 104),Z5575,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 (R u106 Z3010 106) 126),Z6564,(R u126 (R u106 Z3010 106) 126),(R u126 (R u106 Z3010 106) 126)⟩⟩,⟨⟨Z471,Z4130,Z7815,Z471⟩,⟨Z1387,(R Z5044 u120 120),Z1387,Z1387⟩,⟨(R Z2264 u42 42),(R Z5750 u120 120),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u126 (R Z3225 u94 94) 126),(R Z6824 u108 108),(R u126 (R Z3225 u94 94) 126),(R u126 (R Z3225 u94 94) 126)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4478 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1512,Z5178,Z1512,Z1512⟩,⟨(R u49 Z2524 49),Z6007,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3413,Z7001,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R (R (R Z7242 u18 18) u82 82) u94 94),(R u65 Z116 65)⟩,⟨(R u79 Z791 79),Z4821,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z1863 104),Z5469,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2814 63),(R (R Z6223 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3882,(R (R Z7692 u94 94) u108 108),(R u15 Z315 15)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),Z4971,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,⟨(R u106 Z2113 106),(R Z5614 u120 120),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3071,Z6623,Z3071,Z3071⟩⟩,⟨⟨(R u106 Z503 106),Z4182,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1404,(R Z5067 u84 84),Z1404,Z1404⟩,⟨Z2342,(R Z5786 u120 120),Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R Z6875 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,Z4548,Z688,Z688⟩,⟨(R Z1631 u24 24),(R Z5220 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2541,(R Z6059 u94 94),Z2541,Z2541⟩,⟨Z3462,(R (R Z7037 u18 18) u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z159,Z3729,(R (R (R Z7260 u18 18) u82 82) u108 108),Z159⟩,⟨Z940,Z4877,Z940,Z940⟩,⟨(R Z1919 u102 102),(R Z5518 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),Z6280,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4033,(R Z7722 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1288,Z4996,Z1288,Z1288⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5654 u102 102),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3108,(R Z6684 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z556 79),Z4314,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1427,(R Z5118 u102 102),Z1427,Z1427⟩,⟨Z2378,Z5824,Z2378,Z2378⟩,⟨(R u63 Z3271 63),(R (R Z6909 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z715,(R Z4613 u102 102),Z715,Z715⟩,⟨Z1735,(R Z5243 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2610 49),Z6096,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,(R Z7126 u94 94),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R (R (R Z7191 u18 18) u82 82) u94 94),(R u65 Z24 65)⟩,⟨(R u79 Z744 79),Z4733,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1801,(R (R Z5280 u84 84) u102 102),Z1801,Z1801⟩,⟨Z2681,Z6163,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R (R Z7291 u18 18) u82 82),(R u65 Z225 65)⟩,⟨Z1065,Z4917,Z1065,Z1065⟩,⟨(R Z1999 u40 40),(R Z5553 u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2991 u42 42) u62 62),(R (R Z6516 u94 94) u108 108),(R (R Z2991 u42 42) u62 62),(R (R Z2991 u42 42) u62 62)⟩⟩,⟨⟨Z429,(R Z4088 u102 102),Z7763,Z429⟩,⟨Z1341,(R Z5023 u102 102),Z1341,Z1341⟩,⟨Z2241,(R Z5721 u102 102),Z2241,Z2241⟩,⟨(R u127 Z3163 127),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z602,Z4415,Z602,Z602⟩,⟨Z1493,Z5153,Z1493,Z1493⟩,⟨Z2477,Z5956,Z2477,Z2477⟩,⟨Z3352,(R Z6986 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R (R Z7228 u18 18) u82 82),(R u65 Z62 65)⟩,⟨(R u15 Z763 15),(R Z4770 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1832,(R Z5308 u84 84),Z1832,Z1832⟩,⟨(R u113 Z2738 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z284,Z3858,Z7644,Z284⟩,⟨(R Z1151 u24 24),Z4952,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z5582,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u63 Z3025 63),(R Z6583 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4142,(R Z7846 u108 108),(R Z484 u42 42)⟩,⟨Z1392,Z5049,Z1392,Z1392⟩,⟨Z2301,(R Z5757 u102 102),Z2301,Z2301⟩,⟨(R u126 (R Z3229 u94 94) 126),(R Z6829 u94 94),(R u126 (R Z3229 u94 94) 126),(R u126 (R Z3229 u94 94) 126)⟩⟩,⟨⟨(R u79 Z646 79),Z4506,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5183,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),Z6015,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3433,(R Z7011 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3699,(R (R (R Z7246 u18 18) u82 82) u94 94),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4832,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1880,Z5486,Z1880,Z1880⟩,⟨(R u127 Z2847 127),(R (R Z6228 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3978,(R Z7696 u94 94),(R u79 Z331 79)⟩,⟨Z1235,(R Z4976 u120 120),Z1235,Z1235⟩,⟨(R u106 Z2168 106),(R Z5621 u102 102),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3086,Z6659,Z3086,Z3086⟩⟩,⟨⟨Z512,(R Z4206 u84 84),Z512,Z512⟩,⟨Z1408,(R Z5071 u84 84),Z1408,Z1408⟩,⟨Z2347,(R Z5794 u102 102),Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R (R Z6884 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,Z4574,Z692,Z692⟩,⟨Z1659,(R Z5225 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2546 49),Z6067,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,(R (R (R Z7042 u18 18) u82 82) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z164,Z3739,(R (R (R Z7267 u18 18) u82 82) u108 108),Z164⟩,⟨(R Z964 u84 84),Z4892,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1929,(R Z5529 u120 120),Z1929,Z1929⟩,⟨(R u113 Z2940 113),Z6319,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4040 u120 120),(R Z7728 u94 94),(R u104 Z383 104)⟩,⟨Z1295,Z5002,Z1295,Z1295⟩,⟨Z2191,Z5661,Z2191,Z2191⟩,⟨(R Z3118 u108 108),Z6703,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z569,Z4328,Z569,Z569⟩,⟨Z1436,(R Z5129 u102 102),Z1436,Z1436⟩,⟨(R u126 (R u106 Z2386 106) 126),Z5833,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z6914 u18 18) u82 82),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4634,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u106 Z1753 106),(R Z5254 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2624 113),Z6107,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3542,(R Z7166 u108 108),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R (R Z7176 u18 18) u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z728 15),Z4680,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1783,(R Z5264 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2636 113),Z6135,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z178,Z3758,(R (R (R Z7278 u18 18) u82 82) u108 108),Z178⟩,⟨Z979,(R Z4901 u120 120),Z979,Z979⟩,⟨Z1934,Z5536,Z1934,Z1934⟩,⟨(R u113 Z2953 113),Z6411,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z393 88),Z4062,(R Z7736 u108 108),(R u88 Z393 88)⟩,⟨Z1307,Z5008,Z1307,Z1307⟩,⟨Z2211,Z5694,Z2211,Z2211⟩,⟨(R Z3123 u108 108),(R Z6726 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z583,Z4356,Z583,Z583⟩,⟨(R Z1444 u84 84),Z5138,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5857 u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3300 127),(R Z6971 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R (R Z7200 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z749 79),(R Z4742 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1813,(R Z5288 u84 84),Z1813,Z1813⟩,⟨(R Z2697 u84 84),(R (R Z6176 u18 18) u82 82),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,Z7341,(R u65 Z237 65)⟩,⟨Z1075,(R Z4924 u84 84),Z1075,Z1075⟩,⟨(R u104 Z2007 104),Z5560,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u126 (R u106 Z3003 106) 126),Z6540,(R u126 (R u106 Z3003 106) 126),(R u126 (R u106 Z3003 106) 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4104,(R Z7788 u108 108),(R u65 Z446 65)⟩,⟨Z1370,Z5030,Z1370,Z1370⟩,⟨Z2251,Z5739,Z2251,Z2251⟩,⟨(R u126 Z3209 126),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z613 u108 108),Z4448,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1501,(R Z5160 u102 102),Z1501,Z1501⟩,⟨(R Z2503 u108 108),Z5968,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3394,Z6992,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R (R Z7234 u18 18) u82 82),(R u65 Z70 65)⟩,⟨(R u15 Z768 15),(R (R Z4781 u84 84) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1847,Z5429,Z1847,Z1847⟩,⟨Z2750,(R (R Z6212 u18 18) u82 82),Z2750,Z2750⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3864,(R Z7679 u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1159 88),Z4962,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2102,Z5602,Z2102,Z2102⟩,⟨(R u127 Z3051 127),Z6600,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4154 u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1397,(R Z5059 u84 84),Z1397,Z1397⟩,⟨Z2326,Z5774,Z2326,Z2326⟩,⟨(R u63 Z3237 63),Z6840,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4524,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5190 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z6032,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,(R Z7027 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3718,(R (R (R Z7252 u18 18) u82 82) u108 108),Z141⟩,⟨(R u113 (R u65 Z857 65) 113),Z4862,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1894,Z5504,Z1894,Z1894⟩,⟨(R Z2880 u40 40),Z6255,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4014 u102 102),(R Z7706 u94 94),(R u79 Z343 79)⟩,⟨Z1262,Z4983,Z1262,Z1262⟩,⟨(R u106 Z2179 106),(R Z5640 u120 120),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3094,Z6669,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4218 u84 84) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1413,(R Z5106 u102 102),Z1413,Z1413⟩,⟨Z2363,(R Z5807 u102 102),Z2363,Z2363⟩,⟨(R u127 Z3258 127),Z6899,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z697,(R Z4592 u102 102),Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5231 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z6080,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3512,(R (R Z7050 u18 18) u82 82),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R (R Z7182 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z732 15),(R Z4698 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1789,(R Z5271 u84 84),Z1789,Z1789⟩,⟨Z2658,Z6147,Z2658,Z2658⟩⟩,⟨⟨Z189,Z3762,(R (R (R Z7284 u18 18) u82 82) u108 108),Z189⟩,⟨(R Z995 u24 24),Z4908,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1944,Z5540,Z1944,Z1944⟩,⟨Z2965,Z6455,Z2965,Z2965⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4074,Z7744,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1324,Z5013,Z1324,Z1324⟩,⟨Z2229,Z5711,Z2229,Z2229⟩,⟨(R u63 Z3140 63),Z6745,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z588,Z4374,Z588,Z588⟩,⟨Z1452,Z5144,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5864,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3323,Z6978,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3639,(R (R Z7219 u18 18) u82 82),Z35⟩,⟨(R u79 Z753 79),(R Z4748 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1818,(R Z5299 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2706 49),(R (R Z6187 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z247,Z3837,(R Z7633 u94 94),Z247⟩,⟨(R u22 Z1096 22),(R (R Z4928 u84 84) u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 Z2061 104),Z5572,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u106 Z3007 106),Z6555,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4114,(R Z7810 u108 108),(R u65 Z452 65)⟩,⟨Z1377,Z5034,Z1377,Z1377⟩,⟨Z2261,Z5745,Z2261,Z2261⟩,⟨(R u126 Z3217 126),Z6790,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R Z617 u108 108),Z4470,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1506,Z5167,Z1506,Z1506⟩,⟨(R u49 Z2515 49),Z5995,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3403,Z6997,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R (R (R Z7238 u18 18) u82 82) u94 94),(R u1 Z92 1)⟩,⟨(R u79 Z788 79),(R Z4817 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1854,Z5450,Z1854,Z1854⟩,⟨Z2806,(R (R Z6219 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z305 15),Z3875,(R Z7688 u94 94),(R u15 Z305 15)⟩,⟨Z1168,Z4968,Z1168,Z1168⟩,⟨(R Z2108 u42 42),(R Z5608 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3062 127),(R Z6612 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4174,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1401,(R Z5063 u84 84),Z1401,Z1401⟩,⟨Z2330,Z5781,Z2330,Z2330⟩,⟨(R u63 Z3245 63),Z6859,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z671,Z4540,Z671,Z671⟩,⟨(R Z1628 u24 24),(R Z5214 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2537 113),Z6043,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,Z7031,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z154,Z3724,(R (R Z7256 u18 18) u82 82),Z154⟩,⟨Z925,(R Z4871 u102 102),Z925,Z925⟩,⟨Z1912,(R Z5512 u102 102),Z1912,Z1912⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6275 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z4027,(R Z7710 u94 94),Z353⟩,⟨Z1285,(R Z4988 u120 120),Z1285,Z1285⟩,⟨(R (R u106 Z2183 106) u108 108),Z5648,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3099,(R Z6677 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4242 u84 84) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1423,Z5111,Z1423,Z1423⟩,⟨(R (R Z2373 u42 42) u62 62),(R Z5812 u102 102),(R (R Z2373 u42 42) u62 62),(R (R Z2373 u42 42) u62 62)⟩,⟨(R u127 Z3263 127),(R (R (R Z6906 u18 18) u82 82) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z708,(R Z4608 u102 102),Z708,Z708⟩,⟨Z1712,(R Z5237 u84 84),Z1712,Z1712⟩,⟨(R Z2593 u82 82),Z6088,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3528,(R Z7107 u94 94),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R (R Z7186 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z741 15),Z4714,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1798,(R Z5275 u84 84),Z1798,Z1798⟩,⟨Z2667,Z6155,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z201 1),Z3767,(R (R Z7288 u18 18) u82 82),(R u1 Z201 1)⟩,⟨Z1049,Z4913,Z1049,Z1049⟩,⟨Z1977,Z5547,Z1977,Z1977⟩,⟨(R (R Z2988 u42 42) u62 62),Z6492,(R (R Z2988 u42 42) u62 62),(R (R Z2988 u42 42) u62 62)⟩⟩,⟨⟨(R u1 Z421 1),Z4082,(R Z7759 u108 108),(R u1 Z421 1)⟩,⟨(R Z1338 u82 82),(R Z5018 u120 120),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2237 u108 108),(R Z5717 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R Z6749 u18 18) u82 82),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z593,Z4400,Z593,Z593⟩,⟨Z1490,Z5149,Z1490,Z1490⟩,⟨Z2454,Z5930,Z2454,Z2454⟩,⟨Z3327,(R Z6982 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R (R Z7225 u18 18) u82 82),(R u1 Z40 1)⟩,⟨(R u15 Z760 15),Z4758,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1826,(R (R Z5304 u84 84) u120 120),Z1826,Z1826⟩,⟨(R u113 Z2731 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3848,(R Z7640 u94 94),(R u22 Z263 22)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4933 u84 84),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),Z5577,(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u106 Z3011 106),Z6571,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z481 u42 42),Z4134,(R Z7834 u108 108),(R Z481 u42 42)⟩,⟨Z1388,Z5045,Z1388,Z1388⟩,⟨(R Z2265 u42 42),(R Z5753 u102 102),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u126 (R Z3226 u94 94) 126),Z6826,(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨(R u15 Z630 15),Z4498,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u22 Z1514 22),Z5179,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2525 113),Z6008,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,Z7006,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R (R (R (R Z7243 u18 18) u82 82) u94 94) u108 108),(R u65 Z117 65)⟩,⟨(R u79 Z792 79),Z4822,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1868 u108 108),(R Z5477 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2815 63),(R (R Z6224 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3883,(R Z7693 u94 94),(R u15 Z318 15)⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),Z4973,(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨(R u106 Z2116 106),(R Z5617 u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3082,Z6628,Z3082,Z3082⟩⟩,⟨⟨(R u106 Z504 106),Z4184,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1405,(R Z5068 u84 84),Z1405,Z1405⟩,⟨Z2343,(R Z5790 u102 102),Z2343,Z2343⟩,⟨(R u127 Z3250 127),Z6881,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,(R Z4556 u102 102),Z689,Z689⟩,⟨(R u88 Z1649 88),(R Z5222 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2542 49),(R Z6060 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3464,(R (R Z7038 u18 18) u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z160,Z3732,(R (R Z7262 u18 18) u82 82),Z160⟩,⟨Z941,Z4878,Z941,Z941⟩,⟨(R Z1920 u102 102),Z5519,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),Z6287,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4035,(R (R Z7724 u94 94) u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1289,Z4998,Z1289,Z1289⟩,⟨(R u106 Z2187 106),Z5655,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3110,(R Z6688 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z557 79),Z4318,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1430,Z5123,Z1430,Z1430⟩,⟨(R u126 (R u106 Z2380 106) 126),Z5826,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨(R u63 Z3272 63),(R (R Z6911 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4614 u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1736 u42 42),(R (R Z5244 u84 84) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2621 113),Z6100,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3538,Z7129,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R (R Z7192 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z745 79),(R Z4734 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R (R Z5281 u84 84) u102 102),Z1808,Z1808⟩,⟨Z2687,Z6164,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R (R Z7292 u18 18) u82 82),(R u65 Z226 65)⟩,⟨(R Z1070 u86 86),(R Z4918 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2001 u40 40),(R Z5554 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u126 Z2992 126),(R Z6519 u94 94),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4092,Z7764,(R u65 Z434 65)⟩,⟨Z1363,(R Z5024 u102 102),Z1363,Z1363⟩,⟨Z2247,(R (R Z5722 u102 102) u120 120),Z2247,Z2247⟩,⟨(R u127 Z3164 127),(R (R Z6754 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z603,Z4422,Z603,Z603⟩,⟨(R Z1494 u94 94),(R Z5154 u120 120),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2478 u40 40),Z5959,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3355,(R (R Z6987 u94 94) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R (R Z7229 u18 18) u82 82),(R u65 Z63 65)⟩,⟨(R u15 Z764 15),(R Z4771 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1833,(R (R Z5310 u84 84) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2739 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3860,(R Z7647 u108 108),(R Z294 u86 86)⟩,⟨(R Z1153 u24 24),Z4953,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5584 u120 120),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u63 Z3037 63),Z6587,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4146,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1393,(R Z5051 u120 120),Z1393,Z1393⟩,⟨Z2303,(R (R Z5758 u102 102) u120 120),Z2303,Z2303⟩,⟨(R u63 Z3232 63),(R Z6830 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4508,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5184 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),Z6016,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,Z7012,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,(R (R (R Z7247 u18 18) u82 82) u94 94),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4834,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1885,Z5495,Z1885,Z1885⟩,⟨(R u127 Z2849 127),(R (R Z6231 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3984 u84 84),(R Z7697 u94 94),(R u79 Z334 79)⟩,⟨Z1236,Z4977,Z1236,Z1236⟩,⟨(R u106 Z2169 106),(R (R Z5622 u102 102) u120 120),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3087,Z6660,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z518 15),(R Z4210 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1409,(R Z5093 u102 102),Z1409,Z1409⟩,⟨Z2348,(R Z5802 u102 102),Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R Z6890 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,Z4576,Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5226 u84 84) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),Z6068,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,(R (R Z7043 u18 18) u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z165,Z3742,(R (R Z7268 u18 18) u82 82),Z165⟩,⟨(R Z965 u84 84),Z4894,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1930,Z5530,Z1930,Z1930⟩,⟨(R u113 Z2943 113),Z6327,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4044,(R Z7730 u94 94),(R u88 Z385 88)⟩,⟨Z1298,(R Z5003 u102 102),Z1298,Z1298⟩,⟨Z2193,(R Z5663 u102 102),Z2193,Z2193⟩,⟨Z3119,(R (R Z6714 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨Z574,(R Z4336 u102 102),Z574,Z574⟩,⟨Z1439,Z5130,Z1439,Z1439⟩,⟨(R u106 Z2387 106),(R Z5835 u120 120),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z6915 u18 18) u82 82),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4636,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u106 Z1758 106),(R Z5256 u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2632 113),Z6119,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3553,Z7170,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R (R (R Z7177 u18 18) u82 82) u94 94),(R u1 Z5 1)⟩,⟨(R u15 Z729 15),(R Z4684 u120 120),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1786,(R (R Z5265 u84 84) u120 120),Z1786,Z1786⟩,⟨Z2645,Z6136,Z2645,Z2645⟩⟩,⟨⟨Z182,Z3759,(R (R Z7280 u18 18) u82 82),Z182⟩,⟨Z980,(R Z4904 u84 84),Z980,Z980⟩,⟨Z1941,Z5537,Z1941,Z1941⟩,⟨(R u113 Z2955 113),Z6428,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z394 104),Z4064,Z7739,(R u104 Z394 104)⟩,⟨Z1311,(R Z5009 u120 120),Z1311,Z1311⟩,⟨Z2212,(R Z5702 u120 120),Z2212,Z2212⟩,⟨Z3124,Z6728,Z3124,Z3124⟩⟩,⟨⟨Z585,(R Z4358 u120 120),Z585,Z585⟩,⟨(R Z1445 u84 84),(R Z5139 u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5858,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z6972,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R (R Z7215 u18 18) u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z750 79),Z4745,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1814,(R (R Z5289 u84 84) u120 120),Z1814,Z1814⟩,⟨(R (R Z2698 u84 84) u120 120),(R (R Z6183 u18 18) u82 82),(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,(R Z7344 u94 94),(R u65 Z238 65)⟩,⟨(R u22 Z1084 22),(R Z4925 u84 84),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 Z2009 104),Z5561,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u126 Z3004 126),Z6547,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4106,Z7806,(R u65 Z447 65)⟩,⟨Z1371,Z5031,Z1371,Z1371⟩,⟨Z2252,(R Z5740 u120 120),Z2252,Z2252⟩,⟨(R u126 Z3211 126),(R (R Z6761 u18 18) u82 82),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R Z614 u108 108),Z4454,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u22 Z1502 22),(R Z5161 u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2509 49),Z5983,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,Z6993,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3670,(R (R Z7235 u18 18) u82 82),(R Z87 u82 82)⟩,⟨(R u79 Z785 79),(R Z4782 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1848,Z5437,Z1848,Z1848⟩,⟨Z2753,(R (R (R Z6214 u18 18) u82 82) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3866,Z7682,(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1161 88),(R Z4963 u120 120),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2104 u42 42),Z5604,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3056 127),Z6607,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4155 u102 102),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1398,(R Z5060 u84 84),Z1398,Z1398⟩,⟨Z2327,Z5775,Z2327,Z2327⟩,⟨(R u63 Z3238 63),(R Z6843 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4532,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5208 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),(R (R Z6035 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R Z7028 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z147,Z3719,(R (R Z7253 u18 18) u82 82),Z147⟩,⟨Z917,Z4863,Z917,Z917⟩,⟨Z1896,(R Z5506 u120 120),Z1896,Z1896⟩,⟨(R Z2881 u24 24),Z6264,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4016 u102 102),(R (R Z7707 u94 94) u108 108),(R u79 Z344 79)⟩,⟨Z1264,Z4985,Z1264,Z1264⟩,⟨(R u106 Z2180 106),Z5643,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3095,Z6672,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4220 u84 84) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1414,Z5107,Z1414,Z1414⟩,⟨(R (R Z2369 u42 42) u62 62),(R (R Z5808 u102 102) u120 120),(R (R Z2369 u42 42) u62 62),(R (R Z2369 u42 42) u62 62)⟩,⟨(R u127 Z3259 127),(R (R Z6901 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z702,(R Z4600 u102 102),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5232 u84 84) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),(R Z6083 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3515,(R (R Z7051 u18 18) u82 82),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R (R (R Z7183 u18 18) u82 82) u108 108),(R u1 Z18 1)⟩,⟨(R u15 Z735 15),Z4704,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1791,(R Z5272 u84 84),Z1791,Z1791⟩,⟨Z2664,Z6148,Z2664,Z2664⟩⟩,⟨⟨(R Z190 u84 84),Z3763,(R (R (R Z7285 u18 18) u82 82) u108 108),(R Z190 u84 84)⟩,⟨(R (R Z996 u18 18) u24 24),Z4910,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z1947 u40 40),(R Z5542 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2969,Z6463,Z2969,Z2969⟩⟩,⟨⟨Z406,Z4076,Z7745,Z406⟩,⟨Z1330,Z5015,Z1330,Z1330⟩,⟨Z2230,Z5713,Z2230,Z2230⟩,⟨(R Z3149 u62 62),Z6746,(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨Z589,Z4378,Z589,Z589⟩,⟨Z1468,(R Z5145 u120 120),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5866 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,Z6979,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R (R (R Z7222 u18 18) u82 82) u108 108),(R u1 Z36 1)⟩,⟨(R u79 Z757 79),Z4749,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1820,(R (R Z5300 u84 84) u120 120),Z1820,Z1820⟩,⟨(R u49 Z2717 49),(R (R Z6188 u18 18) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z249,Z3842,(R Z7635 u94 94),Z249⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),(R Z4929 u84 84),(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨(R u104 Z2063 104),Z5573,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u126 (R u106 Z3008 106) 126),Z6559,(R u126 (R u106 Z3008 106) 126),(R u126 (R u106 Z3008 106) 126)⟩⟩,⟨⟨Z455,Z4116,Z7812,Z455⟩,⟨Z1381,Z5042,Z1381,Z1381⟩,⟨Z2262,(R Z5747 u120 120),Z2262,Z2262⟩,⟨(R u126 Z3220 126),(R Z6818 u94 94),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z618,Z4472,Z618,Z618⟩,⟨(R u22 Z1508 22),Z5168,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2518 49),Z5999,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3410,Z6998,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,(R (R (R Z7239 u18 18) u82 82) u94 94),(R u1 Z104 1)⟩,⟨(R u79 Z789 79),Z4818,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z1856 104),(R Z5464 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2808 63),(R (R Z6220 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3880,(R Z7689 u94 94),(R u15 Z308 15)⟩,⟨Z1181,Z4969,Z1181,Z1181⟩,⟨(R u106 Z2110 106),Z5611,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3063 127),Z6615,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4176,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1402,(R (R Z5064 u84 84) u102 102),Z1402,Z1402⟩,⟨Z2339,(R Z5783 u120 120),Z2339,Z2339⟩,⟨(R u63 Z3247 63),Z6861,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z679,(R Z4542 u120 120),Z679,Z679⟩,⟨Z1629,(R Z5218 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2539 113),Z6055,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3458,Z7032,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z155,Z3725,(R (R Z7257 u18 18) u82 82),Z155⟩,⟨Z926,(R Z4872 u102 102),Z926,Z926⟩,⟨Z1917,Z5515,Z1917,Z1917⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6276 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z4028,(R Z7711 u94 94),(R Z375 u40 40)⟩,⟨Z1286,Z4989,Z1286,Z1286⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5650 u120 120),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3101,(R Z6679 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z551 79),(R Z4245 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1424,(R Z5112 u120 120),Z1424,Z1424⟩,⟨(R u106 Z2375 106),(R (R Z5814 u102 102) u120 120),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3269 63),(R (R Z6907 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z710,(R (R Z4610 u102 102) u120 120),Z710,Z710⟩,⟨(R Z1733 u42 42),(R (R Z5238 u84 84) u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2597 49),Z6091,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3531,Z7116,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R (R Z7187 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z742 79),Z4716,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1799,(R (R Z5277 u84 84) u102 102),Z1799,Z1799⟩,⟨Z2670,Z6156,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z213 1),Z3773,(R (R Z7289 u18 18) u82 82),(R u1 Z213 1)⟩,⟨Z1063,Z4915,Z1063,Z1063⟩,⟨Z1990,(R Z5548 u120 120),Z1990,Z1990⟩,⟨(R Z2989 u42 42),(R Z6495 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z424 1),Z4084,(R Z7760 u108 108),(R u1 Z424 1)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5019,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2238 u108 108),(R Z5719 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z6751 u18 18) u82 82),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z594,Z4408,Z594,Z594⟩,⟨Z1491,Z5151,Z1491,Z1491⟩,⟨(R Z2475 u40 40),(R Z5934 u108 108),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3328,(R Z6983 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R (R Z7226 u18 18) u82 82),(R u1 Z42 1)⟩,⟨(R u15 Z761 15),(R Z4759 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1827,(R Z5305 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2732 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3849,(R Z7641 u94 94),(R u22 Z267 22)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R Z4934 u84 84) u120 120),(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5579,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3018,Z6572,Z3018,Z3018⟩⟩,⟨⟨(R Z482 u42 42),Z4136,(R Z7843 u108 108),(R Z482 u42 42)⟩,⟨Z1389,Z5047,Z1389,Z1389⟩,⟨(R Z2266 u42 42),(R Z5755 u102 102),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u126 (R Z3227 u94 94) 126),Z6827,(R u126 (R Z3227 u94 94) 126),(R u126 (R Z3227 u94 94) 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4500,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1517 22),(R Z5180 u120 120),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2526 113),(R Z6011 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,Z7007,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R (R (R Z7244 u18 18) u82 82) u94 94),(R u65 Z118 65)⟩,⟨(R u79 Z793 79),(R Z4823 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,(R Z5479 u102 102),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R (R Z6226 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3886,(R Z7694 u94 94),(R u15 Z320 15)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),Z4974,(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨Z2135,(R Z5619 u102 102),Z2135,Z2135⟩,⟨Z3083,(R Z6655 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u106 Z505 106),(R Z4194 u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1406,(R Z5069 u84 84),Z1406,Z1406⟩,⟨Z2344,(R Z5791 u102 102),Z2344,Z2344⟩,⟨(R u127 Z3251 127),Z6882,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z690,Z4568,Z690,Z690⟩,⟨(R u88 Z1650 88),(R Z5223 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2543 49),Z6063,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,(R (R Z7040 u18 18) u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z161,Z3733,(R (R Z7264 u18 18) u82 82),Z161⟩,⟨Z960,Z4889,Z960,Z960⟩,⟨(R Z1922 u102 102),Z5521,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2932 49),Z6292,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4036,(R (R Z7725 u94 94) u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1292,(R Z4999 u120 120),Z1292,Z1292⟩,⟨(R (R u106 Z2188 106) u108 108),Z5659,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3112,Z6691,Z3112,Z3112⟩⟩,⟨⟨Z562,Z4322,Z562,Z562⟩,⟨Z1432,Z5127,Z1432,Z1432⟩,⟨(R u106 Z2381 106),Z5828,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3273 63),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z719,(R Z4616 u102 102),Z719,Z719⟩,⟨(R Z1737 u42 42),(R Z5245 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2622 113),(R (R Z6103 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3539,Z7135,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R (R (R Z7197 u18 18) u82 82) u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z746 79),Z4737,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1809,(R (R (R Z5282 u84 84) u102 102) u120 120),Z1809,Z1809⟩,⟨(R Z2694 u120 120),Z6168,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,Z7295,(R u65 Z227 65)⟩,⟨(R Z1071 u86 86),Z4919,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2002 u40 40),(R Z5555 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2995,(R Z6532 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z437 65),Z4097,Z7766,(R u65 Z437 65)⟩,⟨Z1364,(R Z5025 u102 102),Z1364,Z1364⟩,⟨Z2248,(R Z5723 u102 102),Z2248,Z2248⟩,⟨(R u127 Z3165 127),(R (R Z6755 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z605,Z4428,Z605,Z605⟩,⟨(R Z1495 u94 94),Z5155,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2479 u40 40),Z5960,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3357,(R Z6988 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R (R Z7230 u18 18) u82 82),(R u65 Z65 65)⟩,⟨(R u15 Z765 15),(R (R Z4775 u84 84) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1834,(R Z5422 u102 102),Z1834,Z1834⟩,⟨(R u113 Z2743 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3861,Z7648,(R Z295 u102 102)⟩,⟨(R Z1154 u24 24),(R Z4957 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),Z5594,(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨(R u127 Z3045 127),Z6591,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z486,Z4148,Z486,Z486⟩,⟨Z1394,Z5052,Z1394,Z1394⟩,⟨Z2317,(R Z5759 u102 102),Z2317,Z2317⟩,⟨(R u63 Z3233 63),(R (R Z6834 u94 94) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4516,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5185,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z6019,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3436,Z7013,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,(R (R Z7248 u18 18) u82 82),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4836,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1886,Z5497,Z1886,Z1886⟩,⟨(R u127 Z2850 127),(R (R Z6232 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4000,(R Z7702 u94 94),(R u79 Z335 79)⟩,⟨Z1238,Z4980,Z1238,Z1238⟩,⟨(R u106 Z2170 106),(R Z5623 u102 102),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3091,Z6663,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z519 15),(R Z4212 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1410,Z5098,Z1410,Z1410⟩,⟨Z2350,(R Z5803 u102 102),Z2350,Z2350⟩,⟨(R u127 Z3255 127),Z6891,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z694,Z4582,Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5227 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6071,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,(R (R Z7044 u18 18) u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z172,Z3745,(R (R Z7269 u18 18) u82 82),Z172⟩,⟨(R Z966 u84 84),Z4896,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,Z5532,Z1931,Z1931⟩,⟨(R u113 Z2946 113),(R Z6331 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4049,(R Z7731 u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1300,Z5004,Z1300,Z1300⟩,⟨Z2198,Z5670,Z2198,Z2198⟩,⟨(R Z3120 u108 108),Z6721,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z579,Z4348,Z579,Z579⟩,⟨(R Z1441 u84 84),Z5134,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u126 Z2390 126),Z5853,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z6916 u18 18) u82 82),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4638 u120 120),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1761 u102 102),(R Z5258 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2633 113),Z6123,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3564,Z7171,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3577,(R (R Z7178 u18 18) u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z730 15),Z4688,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1787,(R Z5266 u84 84),Z1787,Z1787⟩,⟨Z2647,Z6139,Z2647,Z2647⟩⟩,⟨⟨Z185,Z3760,(R (R Z7282 u18 18) u82 82),Z185⟩,⟨Z990,Z4906,Z990,Z990⟩,⟨Z1942,Z5538,Z1942,Z1942⟩,⟨(R u113 Z2956 113),(R Z6431 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4068,Z7742,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1317,Z5010,Z1317,Z1317⟩,⟨Z2214,Z5703,Z2214,Z2214⟩,⟨(R u63 Z3136 63),Z6729,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z586,Z4362,Z586,Z586⟩,⟨(R Z1446 u84 84),Z5140,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5860 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,Z6974,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R (R (R Z7216 u18 18) u82 82) u94 94),(R u65 Z32 65)⟩,⟨(R u79 Z751 79),Z4746,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1815,(R Z5290 u84 84),Z1815,Z1815⟩,⟨(R (R Z2699 u84 84) u120 120),(R (R Z6184 u18 18) u82 82),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R (R Z7348 u94 94) u108 108),(R u65 Z239 65)⟩,⟨(R u22 Z1085 22),(R Z4926 u84 84),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 Z2010 104),Z5562,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u106 Z3005 106),(R Z6551 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z449 65),Z4108,(R Z7808 u108 108),(R u65 Z449 65)⟩,⟨Z1375,Z5032,Z1375,Z1375⟩,⟨Z2259,Z5741,Z2259,Z2259⟩,⟨(R u126 Z3214 126),(R (R Z6762 u18 18) u82 82),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R Z615 u108 108),Z4456,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1503,(R (R Z5162 u102 102) u120 120),Z1503,Z1503⟩,⟨(R u49 Z2510 49),Z5991,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3397,Z6995,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z88,Z3672,(R (R Z7236 u18 18) u82 82),Z88⟩,⟨(R u79 Z786 79),Z4799,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1850 104),Z5439,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u22 Z2769 22),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z300,Z3868,Z7683,Z300⟩,⟨(R u88 Z1162 88),Z4964,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2105 u42 42),(R Z5605 u120 120),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3057 127),Z6608,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z496,(R Z4156 u102 102),Z496,Z496⟩,⟨Z1399,(R Z5061 u84 84),Z1399,Z1399⟩,⟨Z2328,Z5777,Z2328,Z2328⟩,⟨(R u63 Z3241 63),Z6846,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4536,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,(R Z5212 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2535 113),(R (R Z6036 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3454,(R Z7029 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z152,Z3721,(R (R Z7254 u18 18) u82 82),Z152⟩,⟨Z922,Z4864,Z922,Z922⟩,⟨Z1897,Z5510,Z1897,Z1897⟩,⟨(R (R Z2882 u24 24) u40 40),Z6271,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z4020,(R Z7708 u94 94),(R u79 Z346 79)⟩,⟨Z1282,Z4986,Z1282,Z1282⟩,⟨(R u106 Z2181 106),(R Z5644 u120 120),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3096,(R Z6675 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z544 79),(R Z4238 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1420,Z5109,Z1420,Z1420⟩,⟨(R Z2370 u42 42),(R Z5809 u102 102),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3260 127),(R (R Z6902 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z704,(R Z4604 u102 102),Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5233 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6084 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3517,(R (R Z7052 u18 18) u82 82),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R (R Z7184 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z737 15),(R Z4710 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1796,(R Z5273 u84 84),Z1796,Z1796⟩,⟨Z2665,(R Z6151 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R Z192 u84 84),Z3764,(R (R (R Z7286 u18 18) u82 82) u108 108),(R Z192 u84 84)⟩,⟨Z1023,Z4911,Z1023,Z1023⟩,⟨(R Z1948 u40 40),Z5545,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2980,Z6464,Z2980,Z2980⟩⟩,⟨⟨(R u1 Z414 1),Z4080,Z7746,(R u1 Z414 1)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5016,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2235,(R Z5714 u120 120),Z2235,Z2235⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6747,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z590,Z4384,Z590,Z590⟩,⟨Z1470,Z5146,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5869 u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,Z6980,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R (R Z7223 u18 18) u82 82),(R u1 Z37 1)⟩,⟨Z758,(R Z4751 u84 84),Z758,Z758⟩,⟨Z1821,(R Z5301 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2719 49),(R (R (R Z6191 u18 18) u82 82) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3843,(R (R Z7638 u94 94) u108 108),(R u22 Z261 22)⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),(R Z4931 u84 84),(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨(R u104 Z2065 104),(R Z5574 u120 120),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u126 Z3009 126),Z6563,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨Z459,(R Z4122 u84 84),Z7813,Z459⟩,⟨Z1382,Z5043,Z1382,Z1382⟩,⟨(R Z2263 u42 42),Z5748,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u126 Z3224 126),Z6819,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u15 Z621 15),Z4476,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1511 22),Z5170,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2520 49),Z6000,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3412,Z6999,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R (R (R Z7240 u18 18) u82 82) u94 94),(R u65 Z115 65)⟩,⟨(R u79 Z790 79),Z4820,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z1857 104),Z5467,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2811 63),(R (R Z6222 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3881,(R Z7691 u94 94),(R u15 Z309 15)⟩,⟨(R u88 Z1216 88),(R Z4970 u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2112 106),Z5613,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3068,Z6619,Z3068,Z3068⟩⟩,⟨⟨Z502,(R Z4178 u120 120),Z502,Z502⟩,⟨Z1403,(R Z5065 u84 84),Z1403,Z1403⟩,⟨Z2341,Z5784,Z2341,Z2341⟩,⟨(R u127 Z3248 127),(R Z6869 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z686,(R Z4544 u120 120),Z686,Z686⟩,⟨(R Z1630 u24 24),(R (R Z5219 u84 84) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2540 113),Z6056,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,Z7034,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z158,Z3726,(R (R Z7259 u18 18) u82 82),Z158⟩,⟨Z938,(R Z4874 u102 102),Z938,Z938⟩,⟨(R Z1918 u102 102),Z5517,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,Z6279,Z2912,Z2912⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4032,(R Z7721 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1287,(R Z4993 u102 102),Z1287,Z1287⟩,⟨(R (R u106 Z2185 106) u108 108),Z5653,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3106,(R Z6683 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z555 79),(R Z4248 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1426,Z5113,Z1426,Z1426⟩,⟨(R u126 Z2377 126),Z5823,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u63 Z3270 63),(R (R Z6908 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z712,(R (R Z4612 u102 102) u120 120),Z712,Z712⟩,⟨(R Z1734 u42 42),(R Z5241 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2598 49),Z6095,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3534,(R Z7119 u94 94),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R (R Z7190 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z743 79),(R Z4724 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1800,(R (R Z5279 u84 84) u102 102),Z1800,Z1800⟩,⟨Z2671,Z6159,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R (R Z7290 u18 18) u82 82),(R u65 Z221 65)⟩,⟨Z1064,Z4916,Z1064,Z1064⟩,⟨(R Z1998 u40 40),Z5549,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2990 u42 42) u62 62),(R Z6503 u94 94),(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4086 u102 102),(R Z7761 u108 108),(R u1 Z426 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5021 u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2240 u108 108),(R Z5720 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3162 127),(R (R Z6752 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z599,Z4413,Z599,Z599⟩,⟨Z1492,Z5152,Z1492,Z1492⟩,⟨(R Z2476 u40 40),Z5955,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3351,(R Z6984 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R (R (R Z7227 u18 18) u82 82) u94 94),(R u1 Z44 1)⟩,⟨(R u15 Z762 15),Z4766,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1828,(R (R Z5307 u84 84) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2733 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z275,Z3854,(R Z7642 u94 94),Z275⟩,⟨Z1129,(R Z4935 u84 84),Z1129,Z1129⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R Z5581 u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨(R u63 Z3024 63),Z6579,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4138,(R Z7844 u108 108),(R Z483 u42 42)⟩,⟨Z1390,(R Z5048 u120 120),Z1390,Z1390⟩,⟨Z2300,(R Z5756 u102 102),Z2300,Z2300⟩,⟨(R u126 (R Z3228 u94 94) 126),Z6828,(R u126 (R Z3228 u94 94) 126),(R u126 (R Z3228 u94 94) 126)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4502 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5181,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6012 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,Z7010,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,(R (R (R Z7245 u18 18) u82 82) u94 94),(R u65 Z126 65)⟩,⟨(R u79 Z794 79),Z4824,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1873,Z5484,Z1873,Z1873⟩,⟨(R u127 Z2846 127),(R (R Z6227 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3976,(R Z7695 u94 94),(R u79 Z328 79)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),Z4975,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,⟨(R u106 Z2167 106),(R Z5620 u102 102),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3085,(R Z6656 u108 108),Z3085,Z3085⟩⟩,⟨⟨Z506,(R Z4198 u84 84),Z506,Z506⟩,⟨Z1407,(R (R Z5070 u84 84) u120 120),Z1407,Z1407⟩,⟨Z2345,(R Z5792 u102 102),Z2345,Z2345⟩,⟨(R u127 Z3252 127),Z6883,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z691,Z4572,Z691,Z691⟩,⟨(R Z1655 u94 94),(R Z5224 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2544 49),Z6064,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,(R (R Z7041 u18 18) u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z163,Z3735,(R (R Z7266 u18 18) u82 82),Z163⟩,⟨Z961,Z4890,Z961,Z961⟩,⟨Z1923,Z5528,Z1923,Z1923⟩,⟨Z2935,Z6311,Z2935,Z2935⟩⟩,⟨⟨(R u88 Z382 88),(R Z4038 u120 120),(R (R Z7726 u94 94) u108 108),(R u88 Z382 88)⟩,⟨Z1294,Z5000,Z1294,Z1294⟩,⟨Z2189,(R Z5660 u120 120),Z2189,Z2189⟩,⟨Z3115,Z6695,Z3115,Z3115⟩⟩,⟨⟨Z565,Z4326,Z565,Z565⟩,⟨Z1433,Z5128,Z1433,Z1433⟩,⟨(R u126 Z2384 126),(R Z5832 u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u63 Z3274 63),(R (R Z6913 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4628,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u106 Z1752 106),(R (R Z5249 u84 84) u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2623 113),(R (R Z6104 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3540,Z7150,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R (R Z7198 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z747 79),Z4738,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1810,(R (R Z5283 u84 84) u102 102),Z1810,Z1810⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R Z6172 u18 18) u82 82),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,Z7333,(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),(R Z4922 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2004 104),(R (R Z5556 u102 102) u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u126 (R u106 Z2997 106) 126),Z6535,(R u126 (R u106 Z2997 106) 126),(R u126 (R u106 Z2997 106) 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4098,Z7772,(R u65 Z440 65)⟩,⟨Z1366,(R (R Z5026 u102 102) u120 120),Z1366,Z1366⟩,⟨Z2249,Z5726,Z2249,Z2249⟩,⟨(R u127 Z3166 127),(R (R Z6756 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z608,Z4432,Z608,Z608⟩,⟨(R Z1496 u94 94),(R Z5157 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u104 Z2494 104),(R (R Z5963 u18 18) u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3359,(R Z6989 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R (R Z7232 u18 18) u82 82),(R u65 Z66 65)⟩,⟨(R u15 Z766 15),(R Z4778 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1838,Z5425,Z1838,Z1838⟩,⟨(R u113 Z2744 113),(R (R Z6204 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3862,Z7650,(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1156 88),Z4958,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,(R Z5595 u120 120),Z2083,Z2083⟩,⟨(R u127 Z3049 127),Z6595,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4152,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1395,(R Z5054 u120 120),Z1395,Z1395⟩,⟨Z2318,Z5762,Z2318,Z2318⟩,⟨(R u63 Z3234 63),(R Z6836 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4518 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5187 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z6023,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3437,Z7014,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,(R (R Z7249 u18 18) u82 82),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4850 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1892,Z5499,Z1892,Z1892⟩,⟨(R u127 Z2852 127),Z6236,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4002,(R Z7703 u94 94),(R u79 Z340 79)⟩,⟨Z1254,Z4981,Z1254,Z1254⟩,⟨(R u106 Z2171 106),Z5628,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3092,Z6667,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z524 15),(R Z4214 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1411,Z5103,Z1411,Z1411⟩,⟨Z2352,(R (R Z5804 u102 102) u120 120),Z2352,Z2352⟩,⟨(R u127 Z3256 127),Z6893,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z695,Z4584,Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5229 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),Z6072,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3508,(R (R Z7047 u18 18) u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z174,Z3746,(R (R Z7270 u18 18) u82 82),Z174⟩,⟨(R Z967 u84 84),(R Z4898 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1932,(R Z5533 u102 102),Z1932,Z1932⟩,⟨(R u113 Z2947 113),(R Z6332 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4050,(R Z7732 u94 94),(R u88 Z391 88)⟩,⟨Z1301,Z5006,Z1301,Z1301⟩,⟨Z2204,(R Z5676 u102 102),Z2204,Z2204⟩,⟨(R Z3121 u108 108),Z6722,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z580,Z4350,Z580,Z580⟩,⟨(R Z1442 u84 84),(R Z5135 u120 120),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u126 (R u106 Z2393 106) 126),(R Z5854 u120 120),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨(R u127 Z3296 127),Z6920,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4644,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R (R Z5259 u84 84) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6131,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3566,(R (R Z7173 u18 18) u82 82),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37072 ok37072)
