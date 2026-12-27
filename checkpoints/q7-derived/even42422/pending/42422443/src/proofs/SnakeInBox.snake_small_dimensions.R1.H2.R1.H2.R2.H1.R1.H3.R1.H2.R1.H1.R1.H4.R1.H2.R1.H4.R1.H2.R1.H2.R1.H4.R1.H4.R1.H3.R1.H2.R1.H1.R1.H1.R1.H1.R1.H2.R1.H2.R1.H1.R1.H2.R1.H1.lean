import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s21653 : Store4 := (node (node (node (node (node (node (lf 9518673074317735018500) (lf 927848737299611694) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8486285992611741450374) (lf 1135009369000722476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033618231379) (lf 134152364916786) (lf 50033618231379) (lf 50033618231379)) (lf 139105067180221)) (node (node (lf 10403029131) (lf 981902379597906006) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376418857106) (lf 8043735289215570313288) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8389369947) (lf 115462009143366) (lf 8389369947) (lf 8389369947)) (lf 3195173)) (node (node (lf 954848892909928580) (lf 900812289282998296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513960) (lf 8117369110137863028748) (lf 16644513960) (lf 16644513960)) (lf 16040911015) (lf 3162467)) (node (node (lf 121508719730829) (lf 9150485866255372320796) (lf 121508719730829) (lf 121508719730829)) (node (lf 598087) (lf 134150351650836) (lf 598087) (lf 598087)) (lf 13724936101522781667380) (lf 109964249595928))) (node (node (node (lf 872488965) (lf 123156241842228) (lf 872488965) (lf 872488965)) (node (lf 101166412513444) (lf 1116988373152989230) (lf 101166412513444) (lf 101166412513444)) (node (lf 7852499029) (lf 1622086) (lf 7852499029) (lf 7852499029)) (lf 1720445434587955310)) (node (node (lf 9463480452) (lf 109955994812432) (lf 9463480452) (lf 9463480452)) (node (lf 64325255864357) (lf 7748299118475156291592) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103053766869) (lf 120960372670546) (lf 139103053766869) (lf 139103053766869)) (lf 3391797)) (node (node (lf 31337759301653) (lf 1116988373152940056) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094124077) (lf 8707800028486463782924) (lf 4094124077) (lf 4094124077)) (lf 15906726059) (lf 3539321)) (node (node (lf 1319055) (lf 1134999473396023336) (lf 1319055) (lf 1319055)) (node (lf 663627) (lf 6789203550022498926628) (lf 663627) (lf 663627)) (lf 8121147495) (lf 107212853116956))) (node (node (node (lf 2617319431) (lf 900827140340645946) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723179) (lf 954865381221548084) (lf 59927477723179) (lf 59927477723179)) (node (lf 135804116164807) (lf 1998964) (lf 135804116164807) (lf 135804116164807)) (lf 3326211)) (node (node (lf 44531361898509) (lf 981877083783626768) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107859607) (lf 7674737322161552801800) (lf 101717107859607) (lf 101717107859607)) (lf 12987084341976316379168) (lf 3178821)) (node (node (lf 14698127515) (lf 6715371533333206204444) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 93468420816916) (lf 139100906021021) (lf 139100906021021)) (lf 1958095) (lf 89620666875920)) (node (node (lf 15100813469) (lf 9150539916047970631720) (lf 15100813469) (lf 15100813469)) (node (lf 12249124504285802479628) (lf 108862657576996) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 13872528070710259515448) (lf 92369915838504))) (node (node (node (lf 40134926016521) (lf 1008916274136809507) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384938639) (lf 1008923970718318644) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139091) (lf 115461069619256) (lf 138003542139091) (lf 138003542139091)) (lf 3424537)) (node (node (lf 14161191059) (lf 927851479636181008) (lf 14161191059) (lf 14161191059)) (node (lf 8120639543) (lf 6936723446222775697420) (lf 8120639543) (lf 8120639543)) (lf 1892515) (lf 3490135)) (node (node (lf 85837127663781805736230924) (lf 963856087935975452) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 101165002326036) (lf 1630279) (lf 1630279)) (lf 16577896691) (lf 119857706909712)) (node (node (lf 10773132750418740527108) (lf 102258474123308) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1712209) (lf 134151559610406) (lf 1712209) (lf 1712209)) (lf 16846315739) (lf 102265520603180)))) (node (node (node (node (lf 1335429) (lf 1116999921649516590) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 981894675969933356) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361361107) (lf 1507384) (lf 133605361361107) (lf 133605361361107)) (lf 139104664395965)) (node (node (lf 13624270987) (lf 1008926174237950042) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 9150593976835685220424) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057749) (lf 8117504252211544850506) (lf 68725987057749) (lf 68725987057749)) (lf 3309863)) (node (node (lf 116558702747780) (lf 981877083783626776) (lf 116558702747780) (lf 116558702747780)) (node (lf 11585104750433446215706) (lf 8707709956493916209164) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 1108016365720617126) (lf 3211625)) (node (node (lf 8117414157133615939724) (lf 9298167905236374257692) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 598025) (lf 6936741473815424745508) (lf 598025) (lf 598025)) (lf 139104933028069) (lf 117658683621400))) (node (node (node (lf 2483134469) (lf 138549404860468) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 8265042160611307880494) (lf 1400875) (lf 1400875)) (node (lf 134705007206611) (lf 1654858) (lf 134705007206611) (lf 134705007206611)) (lf 16779231470)) (node (node (lf 1171471) (lf 85764859985936) (lf 1171471) (lf 1171471)) (node (lf 64325524299797) (lf 90169080578056) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709890928797) (lf 134156257230956) (lf 123709890928797) (lf 123709890928797)) (lf 3522871)) (node (node (lf 10330428900450345598996) (lf 123151745187864) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064438813) (lf 129751768203276) (lf 33539064438813) (lf 33539064438813)) (lf 16846250155) (lf 3391869)) (node (node (lf 87971266216078) (lf 7822320299542938452008) (lf 87971266216078) (lf 87971266216078)) (node (lf 614413) (lf 97867541135396) (lf 614413) (lf 614413)) (lf 16712130803) (lf 900809546141335580))) (node (node (node (lf 10134560903) (lf 981886984287633466) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 954873077803057204) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211594469526) (lf 9002857882564526833714) (lf 118211594469526) (lf 118211594469526)) (lf 3326217)) (node (node (lf 10035389073414974177288) (lf 3490021392) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135801968418983) (lf 120955406614536) (lf 135801968418983) (lf 135801968418983)) (lf 15101296800) (lf 3162439)) (node (node (lf 14698111115) (lf 7895963154052764991516) (lf 14698111115) (lf 14698111115)) (node (lf 138551150198940) (lf 111060607123476) (lf 138551150198940) (lf 138551150198940)) (lf 16040911055) (lf 10939105296)) (node (node (lf 319523) (lf 9150548923247225389096) (lf 319523) (lf 319523)) (node (lf 12322920481182758551566) (lf 8707800041680603316260) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 136905708437688) (lf 900827139132686376))) (node (node (node (lf 110512261111943) (lf 954876383787122766) (lf 110512261111943) (lf 110512261111943)) (node (lf 130853629116558) (lf 1135026961187029044) (lf 130853629116558) (lf 130853629116558)) (node (lf 990912328639266970) (lf 111063291478076) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375389)) (node (node (lf 14161240211) (lf 1117002666804314128) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 8707628891700623392780) (lf 8120639541) (lf 8120639541)) (lf 1990851) (lf 3440987)) (node (node (lf 103914386186381) (lf 1134992876326191132) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393167559) (lf 7748479269057321205780) (lf 118211393167559) (lf 118211393167559)) (lf 16577880275) (lf 136352529055760)) (node (node (lf 125355399856260) (lf 117653515960364) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535523123217) (lf 1392682) (lf 44535523123217) (lf 44535523123217)) (lf 16846119099) (lf 116561319460908)))) (node (node (node (node (lf 1335431) (lf 107214866432052) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 1008919572671741996) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929206032956583854226) (lf 108864268189756) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1139548161054572732)) (node (node (lf 7453250302387237781643) (lf 1117015863829921888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299827) (lf 9150593980134220103758) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725987057693) (lf 120959835799626) (lf 68725987057693) (lf 68725987057693)) (lf 3391789)) (node (node (lf 5838675991) (lf 3490021400) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109979) (lf 7748542315054057996300) (lf 138001260109979) (lf 138001260109979)) (lf 1621361843396739112) (lf 3178869)) (node (node (lf 270359) (lf 927833887449907240) (lf 270359) (lf 270359)) (node (lf 13490503816) (lf 97867541135396) (lf 13490503816) (lf 13490503816)) (lf 9298276040563618513108) (lf 136352529055768))) (node (node (node (lf 303109) (lf 927848737836482614) (lf 303109) (lf 303109)) (node (lf 837765199679471754) (lf 7896161322331974303790) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 134155184283858) (lf 120960238452816) (lf 134155184283858) (lf 134155184283858)) (lf 8658034785)) (node (node (lf 5301739535) (lf 92361929850896) (lf 5301739535) (lf 5301739535)) (node (lf 93091568025198314593222676) (lf 93467615510536) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1008927827197329564) (lf 3350935)) (node (node (lf 1269787) (lf 1008906378532012056) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 90169885884436) (lf 8389107765) (lf 8389107765)) (lf 8389500973) (lf 3539325)) (node (node (lf 270365) (lf 9298059825442386935848) (lf 270365) (lf 270365)) (node (lf 893009) (lf 7674674287159932289060) (lf 893009) (lf 893009)) (lf 16577880279) (lf 954870333855924252))) (node (node (node (lf 13355835527) (lf 1116994973108994106) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 1117002666804314164) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 9003001997752602951730) (lf 1794139) (lf 1794139)) (lf 3457297)) (node (node (lf 1204243) (lf 123151745122320) (lf 1204243) (lf 1204243)) (node (lf 1107986675685277846) (lf 6272631652368769122316) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1892581) (lf 3408207)) (node (node (lf 51129237020685) (lf 9297915703657241051164) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441222253529727008) (lf 129752305074196) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 15973843152) (lf 102265520603152)) (node (node (lf 1368227) (lf 9298140890235679752232) (lf 1368227) (lf 1368227)) (node (lf 114912858300559) (lf 129753378816036) (lf 114912858300559) (lf 114912858300559)) (lf 8389615731) (lf 1008898686447255592))) (node (node (node (lf 900812293645844612) (lf 1008919579315667022) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 92487031301390908245950482) (lf 8265042165009354391606) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810525) (lf 9002947960054632546364) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 46731190542357) (lf 1117009263874179088) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 108861046964236) (lf 8120639513) (lf 8120639513)) (lf 15906676901) (lf 3318163)) (node (node (lf 103914654638229) (lf 927827290380206108) (lf 103914654638229) (lf 103914654638229)) (node (lf 127008023109831) (lf 108861583835156) (lf 127008023109831) (lf 127008023109831)) (lf 16309182643) (lf 107213658325016)) (node (node (lf 88859811120682653817520134) (lf 138546787024940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6510223377) (lf 8707709972986590625834) (lf 6510223377) (lf 6510223377)) (lf 114852675792889672658419772) (lf 119859854393388)))) (node (node (node (node (lf 1597579) (lf 116561319460916) (lf 1597579) (lf 1597579)) (node (lf 101716168335525) (lf 1135030259721961516) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327672045651) (lf 120958896275516) (lf 64327672045651) (lf 64327672045651)) (lf 1056887)) (node (node (lf 3020038157) (lf 1135043458626453624) (lf 3020038157) (lf 3020038157)) (node (lf 33538930286629) (lf 76974940848136) (lf 33538930286629) (lf 33538930286629)) (node (lf 8389369885) (lf 9003002010946742485066) (lf 8389369885) (lf 8389369885)) (lf 3506479)) (node (node (lf 12282159239) (lf 136347495268376) (lf 12282159239) (lf 12282159239)) (node (lf 1126003273486385306) (lf 9002920912068589207564) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 7181262891) (lf 3375481)) (node (node (lf 188431) (lf 819747494782468136) (lf 188431) (lf 188431)) (node (lf 1053962173398212802) (lf 1343524) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1135041812513980628) (lf 89620667007004))) (node (node (node (lf 10000375941) (lf 1008913531129298998) (lf 10000375941) (lf 10000375941)) (node (lf 33538124898341) (lf 954863182198259764) (lf 33538124898341) (lf 33538124898341)) (node (lf 1098999269653364884) (lf 120960372670546) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195139)) (node (node (lf 11745222791) (lf 900812289282998288) (lf 11745222791) (lf 11745222791)) (node (lf 11437512781245968597014) (lf 120955406614536) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 1843297) (lf 3473729)) (node (node (lf 85232590957988797898440714) (lf 1008922871206674456) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33538661785629) (lf 7305649324896429572116) (lf 33538661785629) (lf 33538661785629)) (lf 1957999) (lf 3506559)) (node (node (lf 6509830169) (lf 9150512894450206359592) (lf 6509830169) (lf 6509830169)) (node (lf 893021) (lf 103365099356196) (lf 893021) (lf 893021)) (lf 16577650871) (lf 1008913529384468508))) (node (node (node (lf 1122313) (lf 954873085252239432) (lf 1122313) (lf 1122313)) (node (lf 1360147563759878158) (lf 981901273039798324) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 12765696388745191374922) (lf 108863999754296) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3293461)) (node (node (lf 5570453523) (lf 116553870114832) (lf 5570453523) (lf 5570453523)) (node (lf 3825655861) (lf 7674584201973245181964) (lf 3825655861) (lf 3825655861)) (lf 1876131) (lf 3424597)) (node (node (lf 85837127537679366701088780) (lf 837755296490553372) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 7674647256766074994708) (lf 1663171) (lf 1663171)) (lf 1933520) (lf 113262784528400)) (node (node (lf 29140078370853) (lf 95661001654316) (lf 29140078370853) (lf 29140078370853)) (node (lf 936862535504150670) (lf 103365233573926) (lf 936862535504150670) (lf 936862535504150670)) (lf 16980599027) (lf 10939170860))) (node (node (node (lf 2885787659) (lf 981901280086278228) (lf 2885787659) (lf 2885787659)) (node (lf 133603213631667) (lf 7822320309438543102010) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555816989) (lf 134153036005436) (lf 53332555816989) (lf 53332555816989)) (lf 3473695)) (node (node (lf 83418980840616371454885892) (lf 900805692213133336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136351858475176) (lf 120955675049996) (lf 136351858475176) (lf 136351858475176)) (lf 843847) (lf 3473761)) (node (node (lf 121508719763613) (lf 7379517370382741323804) (lf 121508719763613) (lf 121508719763613)) (node (lf 8486430125394151096454) (lf 9002920916466635718676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 68727597867061) (lf 13086654488)) (node (node (lf 100616656707719) (lf 900822184887795756) (lf 100616656707719) (lf 100616656707719)) (node (lf 15101206735) (lf 101167015591986) (lf 15101206735) (lf 15101206735)) (lf 114852675792886373586534460) (lf 136352529055788))))) (node (node (node (node (node (lf 1106053) (lf 954870335063883822) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 927851479636181036) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410953392339) (lf 103366441533496) (lf 120410953392339) (lf 120410953392339)) (lf 139105067049149)) (node (node (lf 11476770955) (lf 1008923975214694486) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 8265096218100487585864) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241869853) (lf 120959567364166) (lf 6241869853) (lf 6241869853)) (lf 3260709)) (node (node (lf 116558702747794) (lf 927833887449874456) (lf 116558702747794) (lf 116558702747794)) (node (lf 1531963) (lf 101164465455116) (lf 1531963) (lf 1531963)) (lf 16577781959) (lf 3260771)) (node (node (lf 6936696433977169445004) (lf 9298059818845317169180) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4899528713) (lf 6936723459416915230756) (lf 4899528713) (lf 4899528713)) (lf 139104933028083) (lf 113260637044760))) (node (node (node (lf 1409359877) (lf 123158389325876) (lf 1409359877) (lf 1409359877)) (node (lf 92919873962120) (lf 7822257252446690033710) (lf 92919873962120) (lf 92919873962120)) (node (lf 6241820693) (lf 134153707094086) (lf 6241820693) (lf 6241820693)) (lf 2056439)) (node (node (lf 10470137994) (lf 123151744958480) (lf 10470137994) (lf 10470137994)) (node (lf 64325255864341) (lf 81372987424776) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733455517) (lf 134154512400466) (lf 121510733455517) (lf 121510733455517)) (lf 3424565)) (node (node (lf 31337759285257) (lf 100059182432280) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094124061) (lf 9002947933666353479692) (lf 4094124061) (lf 4094124061)) (lf 16040943819) (lf 3187075)) (node (node (lf 1269911) (lf 8264961092519480180776) (lf 1269911) (lf 1269911)) (node (lf 7315529803) (lf 6936777502612443775012) (lf 7315529803) (lf 7315529803)) (lf 8121147479) (lf 878301993364799516))) (node (node (node (lf 4764803079) (lf 927843788759089210) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 1008908577555300404) (lf 59926403964941) (lf 59926403964941)) (node (lf 118211661586583) (lf 134155183489116) (lf 118211661586583) (lf 118211661586583)) (lf 3350935)) (node (node (lf 44531361882121) (lf 1008898681950502928) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669479) (lf 108860778528776) (lf 135802102669479) (lf 135802102669479)) (lf 1585337444088807456) (lf 3195205)) (node (node (lf 12550627475) (lf 7379454319987958022172) (lf 12550627475) (lf 12550627475)) (node (lf 12685099164) (lf 6936741465019331723284) (lf 12685099164) (lf 12685099164)) (lf 1958063) (lf 107212852920336)) (node (node (lf 15033704604) (lf 9298113868637915480104) (lf 15033704604) (lf 15033704604)) (node (lf 1695823) (lf 9002902910864219226148) (lf 1695823) (lf 1695823)) (lf 136905775554745) (lf 107213658357800))) (node (node (node (lf 40134926082057) (lf 1008916280780783688) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218677297294) (lf 1135024762163740724) (lf 96218677297294) (lf 96218677297294)) (node (lf 138003542139083) (lf 120958627840056) (lf 138003542139083) (lf 138003542139083)) (lf 3490073)) (node (node (lf 12013723795) (lf 954873077803057168) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 93467883945996) (lf 66524279136281) (lf 66524279136281)) (lf 1990891) (lf 3539287)) (node (node (lf 86322065875085) (lf 981870486713892892) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 9002839851673342902292) (lf 47834058006599) (lf 47834058006599)) (lf 16846332147) (lf 119859854393360)) (node (node (lf 92370051022980) (lf 109955995041836) (lf 92370051022980) (lf 92370051022980)) (node (lf 5436465225) (lf 101166478721066) (lf 5436465225) (lf 5436465225)) (lf 16846315707) (lf 109962102112300)))) (node (node (node (node (lf 1597573) (lf 1135002774548742190) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 1008916274136809516) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410819158163) (lf 120958627840056) (lf 120410819158163) (lf 120410819158163)) (lf 139104127525053)) (node (node (lf 11476885643) (lf 1008926176385433690) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864371) (lf 9298167929425630068808) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555767837) (lf 8707800062571324244042) (lf 53332555767837) (lf 53332555767837)) (lf 3326247)) (node (node (lf 1237015) (lf 1008898681950502936) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 108861046964236) (lf 103916399648923) (lf 103916399648923)) (lf 8120770601) (lf 3309929)) (node (node (lf 8117414155484147122316) (lf 783718697226567720) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912455614601) (lf 7674611236765148987428) (lf 114912455614601) (lf 114912455614601)) (lf 139104933028053) (lf 117660831105048))) (node (node (node (lf 106501) (lf 138551552344116) (lf 106501) (lf 106501)) (node (lf 32438747504683) (lf 9150485876150976970798) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510330785941) (lf 120959835799626) (lf 121510330785941) (lf 121510330785941)) (lf 8658067577)) (node (node (lf 1140973579) (lf 85765396856848) (lf 1140973579) (lf 1140973579)) (node (lf 64324987297813) (lf 6567779555349635563528) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103322218653) (lf 9003074078436385194076) (lf 139103322218653) (lf 139103322218653)) (lf 3359035)) (node (node (lf 10330428896601853558792) (lf 136347495333912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 134149814779916) (lf 68723570860061) (lf 68723570860061)) (lf 15772246187) (lf 3416479)) (node (node (lf 1318945) (lf 8043681228427855724584) (lf 1318945) (lf 1318945)) (node (lf 6241738765) (lf 8117369123332002562084) (lf 6241738765) (lf 6241738765)) (lf 16712130791) (lf 900827138327379996))) (node (node (node (lf 11208302727) (lf 981891933633462330) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723149) (lf 963880277192015924) (lf 59927477723149) (lf 59927477723149)) (node (lf 135254360342678) (lf 9002902918560800620594) (lf 135254360342678) (lf 135254360342678)) (lf 3375377)) (node (node (lf 10035389081661512728588) (lf 109955994976272) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 135801968418967) (lf 81373255860236) (lf 135801968418967) (lf 135801968418967)) (lf 123709823778976) (lf 3342663)) (node (node (lf 14698373275) (lf 8043537106642709839900) (lf 14698373275) (lf 14698373275)) (node (lf 16912982172) (lf 114359142055956) (lf 16912982172) (lf 16912982172)) (lf 16040911023) (lf 95668450738192)) (node (node (lf 352291) (lf 9298122875837170237480) (lf 352291) (lf 352291)) (node (lf 12322920481182758518798) (lf 9002947946860493013028) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 16712122552) (lf 927833893154439208))) (node (node (node (lf 110512261111941) (lf 963883583041880142) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071952929991475342) (lf 1117015860944044084) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1126020867820241050) (lf 8117477222917199183932) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3391773)) (node (node (lf 14161436819) (lf 1135017065582231568) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119897) (lf 97865930522636) (lf 66524279119897) (lf 66524279119897)) (lf 1990819) (lf 3473755)) (node (node (lf 121506572230797) (lf 7822203199355556839452) (lf 121506572230797) (lf 121506572230797)) (node (lf 113812943986823) (lf 103364025614356) (lf 113812943986823) (lf 113812943986823)) (lf 16577880243) (lf 138549404860432)) (node (node (lf 1368103) (lf 119852807651372) (lf 1368103) (lf 1368103)) (node (lf 53331750412305) (lf 129753781469226) (lf 53331750412305) (lf 53331750412305)) (lf 9298289549712696230074) (lf 117658683621420)))) (node (node (node (node (lf 1597575) (lf 109962102112308) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 1008922871206674476) (lf 3825541157) (lf 3825541157)) (node (lf 8929206034056095482002) (lf 111063291478076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1139548160517701820)) (node (node (lf 1155085) (lf 1117015865977405536) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 9150593983432754987092) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389369941) (lf 129755928952906) (lf 8389369941) (lf 8389369941)) (lf 3457325)) (node (node (lf 5838921751) (lf 100059182366744) (lf 5838921751) (lf 5838921751)) (node (lf 846779546229620890) (lf 111060070252556) (lf 846779546229620890) (lf 846779546229620890)) (lf 197920146653224) (lf 3309941)) (node (node (lf 270351) (lf 981877083783659560) (lf 270351) (lf 270351)) (node (lf 13960290440) (lf 101166076067876) (lf 13960290440) (lf 13960290440)) (lf 1135043461982863588) (lf 138551552344088))) (node (node (node (lf 9463472261) (lf 954870335600754742) (lf 9463472261) (lf 9463472261)) (node (lf 1053944579064422562) (lf 8043735274921919152174) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120960574963860) (lf 129756331606096) (lf 120960574963860) (lf 120960574963860)) (lf 1056889)) (node (node (lf 5301985295) (lf 783718697226534928) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 101164197019656) (lf 1499191) (lf 1499191)) (lf 1135030266232520860) (lf 3375425)) (node (node (lf 3959660571) (lf 1116992771199516696) (lf 3959660571) (lf 3959660571)) (node (lf 4094009373) (lf 6567779561946705330196) (lf 4094009373) (lf 4094009373)) (lf 16980484331) (lf 3359103)) (node (node (lf 6509830173) (lf 7822347321140702724136) (lf 6509830173) (lf 6509830173)) (node (lf 663565) (lf 101166076067876) (lf 663565) (lf 663565)) (lf 16577880247) (lf 963877533110681628))) (node (node (node (lf 11208417415) (lf 1135014320964337722) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 1135017065582231604) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398278219) (lf 7674692312553558081592) (lf 51133398278219) (lf 51133398278219)) (lf 3490065)) (node (node (lf 1812111379) (lf 900815587817930768) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675685179542) (lf 90169349013516) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1925349) (lf 3457359)) (node (node (lf 51131384569877) (lf 783712100156801052) (lf 51131384569877) (lf 51131384569877)) (node (lf 175930450870304) (lf 134150351650836) (lf 175930450870304) (lf 175930450870304)) (lf 1949932) (lf 109962102112272)) (node (node (lf 1400995) (lf 9150593959243499175976) (lf 1400995) (lf 1400995)) (node (lf 131405666967751) (lf 134151425392676) (lf 131405666967751) (lf 131405666967751)) (lf 8389615707) (lf 1134999476013858856))) (node (node (node (lf 900812293645844612) (lf 1117005970372755534) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 92487031319405306755432466) (lf 9150485880549023481910) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332555817045) (lf 115461338054716) (lf 53332555817045) (lf 53332555817045)) (lf 3522845)) (node (node (lf 29138736029701) (lf 1117015860944044048) (lf 29138736029701) (lf 29138736029701)) (node (lf 66524279021593) (lf 111060070252556) (lf 66524279021593) (lf 66524279021593)) (lf 16443547813) (lf 3375457)) (node (node (lf 121506840682645) (lf 1008892084880834588) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393151111) (lf 9002902902068126203924) (lf 118211393151111) (lf 118211393151111)) (lf 9224480056519836713138) (lf 10939105304)) (node (node (lf 100617059377319) (lf 900819985864507436) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750363153) (lf 8707800044979138199594) (lf 53331750363153) (lf 53331750363153)) (lf 114852675792889672658288700) (lf 123156241842220)))) (node (node (node (node (lf 1335443) (lf 117660831105076) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 927837185984856110) (lf 92919941079177) (lf 92919941079177)) (node (lf 7852433491) (lf 129754989428796) (lf 7852433491) (lf 7852433491)) (lf 1056879)) (node (node (lf 3020136461) (lf 92361661284368) (lf 3020136461) (lf 3020136461)) (node (lf 33538930286613) (lf 76974940848136) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709890978005) (lf 9002956978249003581520) (lf 123709890978005) (lf 123709890978005)) (lf 3162419)) (node (node (lf 14429642887) (lf 95661001654296) (lf 14429642887) (lf 14429642887)) (node (lf 1126002723126591642) (lf 7748569336651822268428) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16040960235) (lf 3424633)) (node (node (lf 1288047087359016974) (lf 900812289283096616) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 981897982089117834) (lf 120957285662756) (lf 981897982089117834) (lf 981897982089117834)) (lf 1135043461982748884) (lf 107212853051420))) (node (node (node (lf 11074117765) (lf 1116999922186387510) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 1008906378532012084) (lf 24741897609229) (lf 24741897609229)) (node (lf 134155184283796) (lf 134154512400466) (lf 134155184283796) (lf 134155184283796)) (lf 3219847)) (node (node (lf 13892706439) (lf 927833887449874448) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 134149546344456) (lf 101717107957927) (lf 101717107957927)) (lf 1585337444088905808) (lf 3506497)) (node (node (lf 10537361555) (lf 1117009263874179096) (lf 10537361555) (lf 10537361555)) (node (lf 68723570810925) (lf 7674584206371291693076) (lf 68723570810925) (lf 68723570810925)) (lf 7449731119) (lf 3539327)) (node (node (lf 270353) (lf 9298086847040151207976) (lf 270353) (lf 270353)) (node (lf 761869) (lf 8117414159328276348964) (lf 761869) (lf 761869)) (lf 9150697582724241866934) (lf 1116999920441557020))) (node (node (node (lf 13745036271623) (lf 963880284506996808) (lf 13745036271623) (lf 13745036271623)) (node (lf 1360147563759845390) (lf 1008922871206674484) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 12765696388745191374874) (lf 111063023042616) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3326229)) (node (node (lf 10134659219) (lf 123151745187856) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 90169349013516) (lf 31339772813337) (lf 31339772813337)) (lf 1925351) (lf 3359063)) (node (node (lf 85837127663781805736280084) (lf 900805692213264412) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 97866467393556) (lf 1728707) (lf 1728707)) (lf 7852679251) (lf 116559171977232)) (node (node (lf 29140078338053) (lf 900815587817930796) (lf 29140078338053) (lf 29140078338053)) (node (lf 1071971074416656526) (lf 1359910) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16980599019) (lf 13086654508))) (node (node (node (lf 5033385995) (lf 1008922877850550356) (lf 5033385995) (lf 5033385995)) (node (lf 837769598262853778) (lf 7822347338732888768584) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869909) (lf 8707854098070271393852) (lf 6241869909) (lf 6241869909)) (lf 3490079)) (node (node (lf 117108525670547) (lf 92361929850904) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644513974) (lf 129751768203276) (lf 16644513974) (lf 16644513974)) (lf 843815) (lf 3490145)) (node (node (lf 103914386137229) (lf 9297996768450533867548) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466154191170060422) (lf 9002947938064399990804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66528305913909) (lf 107214597963800)) (node (node (lf 127005875314855) (lf 954865381221548076) (lf 127005875314855) (lf 127005875314855)) (node (lf 15101206729) (lf 103366038880306) (lf 15101206729) (lf 15101206729)) (lf 139105067245805) (lf 138549404860460))))) (node (node (node (node (node (lf 1138821) (lf 1008901984982138926) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 954873077803057196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605092925651) (lf 111063023042616) (lf 133605092925651) (lf 133605092925651)) (lf 139104664527069)) (node (node (lf 13624254603) (lf 1008923977362178134) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286643) (lf 9150539933640156676168) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725718605853) (lf 134153707094086) (lf 68725718605853) (lf 68725718605853)) (lf 3326245)) (node (node (lf 116558232961156) (lf 954855485616750616) (lf 116558232961156) (lf 116558232961156)) (node (lf 32439015923739) (lf 103363488743436) (lf 32439015923739) (lf 32439015923739)) (lf 16577781927) (lf 3342691)) (node (node (lf 8117288054694580748428) (lf 8265096193911231774748) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4899528713) (lf 91270471270436) (lf 4899528713) (lf 4899528713)) (lf 136905641320661) (lf 113262784528408))) (node (node (node (lf 2483101701) (lf 136350381572148) (lf 2483101701) (lf 2483101701)) (node (lf 101166412513416) (lf 7600959373956556062766) (lf 101166412513416) (lf 101166412513416)) (node (lf 7852433429) (lf 114362765934666) (lf 7852433429) (lf 7852433429)) (lf 2056431)) (node (node (lf 85771370446980) (lf 136347495104528) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538661720085) (lf 8117233999950018412552) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103053766813) (lf 129757136912476) (lf 139103053766813) (lf 139103053766813)) (lf 3359031)) (node (node (lf 84626873552489231146975240) (lf 109955995041816) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107771) (lf 115458116829196) (lf 8389107771) (lf 8389107771)) (lf 16040943787) (lf 3219847)) (node (node (lf 1269903) (lf 9150422822457658785832) (lf 1269903) (lf 1269903)) (node (lf 761931) (lf 7305712384087305895972) (lf 761931) (lf 761931)) (lf 8121147447) (lf 837759151358033948))) (node (node (node (lf 4765048839) (lf 927848738104918074) (lf 4765048839) (lf 4765048839)) (node (lf 33538124849165) (lf 1116994970222805044) (lf 33538124849165) (lf 33538124849165)) (node (lf 135804116066455) (lf 6936804531906789441586) (lf 135804116066455) (lf 135804116066455)) (lf 3211529)) (node (node (lf 10035172900632860393480) (lf 1116985074618007568) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669463) (lf 114358336749576) (lf 135802102669463) (lf 135802102669463)) (lf 123709890896033) (lf 3293509)) (node (node (lf 14698111123) (lf 7600815248872875294748) (lf 14698111123) (lf 14698111123)) (node (lf 16912982202) (lf 101165002326036) (lf 16912982202) (lf 16912982202)) (lf 16040943823) (lf 92369915805712)) (node (node (lf 1335331) (lf 8043744278822639026216) (lf 1335331) (lf 1335331)) (node (lf 44535523139655) (lf 111061680865316) (lf 44535523139655) (lf 44535523139655)) (lf 16712122612) (lf 92369915904040))) (node (node (node (lf 79791760605864921497911300) (lf 1117002671837872200) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130853629149350) (lf 1008926169741606964) (lf 130853629149350) (lf 130853629149350)) (node (lf 121510733373595) (lf 134152767569976) (lf 121510733373595) (lf 121510733373595)) (lf 3522841)) (node (node (lf 14161207443) (lf 981894675969933328) (lf 14161207443) (lf 14161207443)) (node (lf 3825639465) (lf 6936741460621285212172) (lf 3825639465) (lf 3825639465)) (lf 1925315) (lf 3359067)) (node (node (lf 103914386186389) (lf 1008892084880769052) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027736546106405347334) (lf 7453331363877431509012) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 16443662547) (lf 123156241842192)) (node (node (lf 125355601207458) (lf 113254932578348) (lf 125355601207458) (lf 125355601207458)) (node (lf 6510223439) (lf 103365502009386) (lf 6510223439) (lf 6510223439)) (lf 16846250203) (lf 113260637044780)))) (node (node (node (node (lf 1138823) (lf 1135014320159031342) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 1117002666804314156) (lf 2751782949) (lf 2751782949)) (node (lf 8929206034056162730178) (lf 129754720993336) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1139548161054703836)) (node (node (lf 13624369291) (lf 1117012567442522202) (lf 13624369291) (lf 13624369291)) (node (lf 33538661834789) (lf 9298276015816687157320) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389402717) (lf 8117513259410799607882) (lf 8389402717) (lf 8389402717)) (lf 3162411)) (node (node (lf 1677910035) (lf 1116985074618007576) (lf 1677910035) (lf 1677910035)) (node (lf 138001394393267) (lf 9002902897670079692812) (lf 138001394393267) (lf 138001394393267)) (lf 197920146899016) (lf 3285391)) (node (node (lf 8117414157133615890572) (lf 92362466754600) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13960290502) (lf 93469494558756) (lf 13960290502) (lf 13960290502)) (lf 136905641205973) (lf 119859854393368))) (node (node (node (lf 2483200005) (lf 900819991971561526) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532266470469812234) (lf 9298059828740921819182) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134704470319253) (lf 134153975529546) (lf 134704470319253) (lf 134704470319253)) (lf 8658067553)) (node (node (lf 1140973575) (lf 900805692213133328) (lf 1140973575) (lf 1140973575)) (node (lf 93091568025198314593337380) (lf 9002749773083725561864) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 139103053717661) (lf 3391803)) (node (node (lf 10330428900450345598984) (lf 138546787024920) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094074925) (lf 8707854071681992327180) (lf 4094074925) (lf 4094074925)) (lf 1941613) (lf 3441021)) (node (node (lf 2214830105) (lf 8265042157312772997160) (lf 2214830105) (lf 2214830105)) (node (lf 7315480589) (lf 9002812838871671652388) (lf 7315480589) (lf 7315480589)) (lf 16712130775) (lf 927831143905607708))) (node (node (node (lf 13355786375) (lf 1008908582051905594) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856059404) (lf 981894675969933364) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 135254360244374) (lf 9002947954557074407474) (lf 135254360244374) (lf 135254360244374)) (lf 3408145)) (node (node (lf 10035389081661512728584) (lf 113254932512784) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 828762948696850582) (lf 81373255860236) (lf 828762948696850582) (lf 828762948696850582)) (lf 15101198496) (lf 3391821)) (node (node (lf 1286173) (lf 8264898035527627112476) (lf 1286173) (lf 1286173)) (node (lf 175925887434784) (lf 1212436) (lf 175925887434784) (lf 175925887434784)) (lf 16040714415) (lf 10939170832)) (node (node (lf 417827) (lf 8265123222106065813544) (lf 417827) (lf 417827)) (node (lf 114912858300615) (lf 115459727441956) (lf 114912858300615) (lf 114912858300615)) (lf 16712106168) (lf 954870334661230632))) (node (node (node (lf 92368171745412) (lf 981897981551394894) (lf 92368171745412) (lf 92368171745412)) (node (lf 1466419) (lf 1135030259721961524) (lf 1466419) (lf 1466419)) (node (lf 1126020867820175514) (lf 8707773033276978577468) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3440925)) (node (node (lf 1220629) (lf 1008919572671741968) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 101164465455116) (lf 3825541145) (lf 3825541145)) (lf 8929278100447367282850) (lf 3490139)) (node (node (lf 121508719730843) (lf 837755296490618908) (lf 121508719730843) (lf 121508719730843)) (node (lf 127008023060679) (lf 8117414150532183326740) (lf 127008023060679) (lf 127008023060679)) (lf 16846315731) (lf 138551552344080)) (node (node (lf 30239724216359) (lf 123151745187884) (lf 30239724216359) (lf 30239724216359)) (node (lf 6510223433) (lf 134151828045866) (lf 6510223433) (lf 6510223433)) (lf 2072701) (lf 117660831105068)))) (node (node (node (node (lf 1204363) (lf 109964249595956) (lf 1204363) (lf 1204363)) (node (lf 2751766537) (lf 1135023662652096556) (lf 2751766537) (lf 2751766537)) (node (lf 1744981) (lf 114361826410556) (lf 1744981) (lf 1744981)) (lf 1139544861982818492)) (node (node (lf 24740957921293) (lf 1135030262339436640) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 9298167936022699835476) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820701) (lf 134153975529546) (lf 6241820701) (lf 6241820701)) (lf 3359023)) (node (node (lf 12282159251) (lf 109955994976280) (lf 12282159251) (lf 12282159251)) (node (lf 1126003273486450858) (lf 8117477196528920117260) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1925227) (lf 3342709)) (node (node (lf 221207) (lf 1116985074618040360) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 103365099356196) (lf 1663051) (lf 1663051)) (lf 1135043461982863572) (lf 756694358065217564))) (node (node (node (lf 10000343173) (lf 981891933365026870) (lf 10000343173) (lf 10000343173)) (node (lf 1053937981793255562) (lf 8265096203806836424750) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1098999269653364884) (lf 134154378182736) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1056865)) (node (node (lf 11745222795) (lf 92362466721808) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 114358336749576) (lf 31339772796967) (lf 31339772796967)) (lf 1135028616763703452) (lf 3408193)) (node (node (lf 6107144219) (lf 954873077803057176) (lf 6107144219) (lf 6107144219)) (node (lf 8389107757) (lf 6789140490831622602772) (lf 8389107757) (lf 8389107757)) (lf 16980484325) (lf 3383707)) (node (node (lf 2214797329) (lf 8043708250025619996712) (lf 2214797329) (lf 2214797329)) (node (lf 6241787917) (lf 9002839860469435924516) (lf 6241787917) (lf 6241787917)) (lf 16577781975) (lf 981891931620196380))) (node (node (node (lf 13355901063) (lf 927851487487967304) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 1008919572671742004) (lf 61026049810471) (lf 61026049810471)) (node (lf 67626206978123) (lf 103366441533496) (lf 67626206978123) (lf 67626206978123)) (lf 3522833)) (node (node (lf 3422724115) (lf 954858784151683088) (lf 3422724115) (lf 3422724115)) (node (lf 1107986125593821334) (lf 6936714439023520940044) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1990885) (lf 3490127)) (node (node (lf 51131384569869) (lf 85765396987932) (lf 51131384569869) (lf 51131384569869)) (node (lf 175930450837536) (lf 6936777493816350752788) (lf 175930450837536) (lf 175930450837536)) (lf 15973843152) (lf 109964249595920)) (node (node (lf 1466531) (lf 9298167911833444024360) (lf 1466531) (lf 1466531)) (node (lf 114912858267791) (lf 9003001990056021557284) (lf 114912858267791) (lf 114912858267791)) (lf 8389615675) (lf 95668450738220))) (node (node (node (lf 109962438189190) (lf 1135020368882270286) (lf 109962438189190) (lf 109962438189190)) (node (lf 92487031319406406267060242) (lf 8265096208204882935862) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6510321755) (lf 9002956967253887303740) (lf 6510321755) (lf 6510321755)) (lf 3359007)) (node (node (lf 46732801155093) (lf 756690501989793816) (lf 46732801155093) (lf 46732801155093)) (node (lf 136901614297257) (lf 114358605185036) (lf 136901614297257) (lf 136901614297257)) (lf 134156258156708) (lf 3408225)) (node (node (lf 103914654638221) (lf 1116978477548339228) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466157489772093634) (lf 111060607123476) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2007157) (lf 13086588952)) (node (node (lf 96218610196615) (lf 963870381587218476) (lf 96218610196615) (lf 96218610196615)) (node (lf 123709085573321) (lf 129753781469226) (lf 123709085573321) (lf 123709085573321)) (lf 114852675792889672121417788) (lf 123158389325868)))) (node (node (node (node (lf 1597587) (lf 119857706909748) (lf 1597587) (lf 1597587)) (node (lf 101716168335497) (lf 954858784151732270) (lf 101716168335497) (lf 101716168335497)) (node (lf 5704933397) (lf 134153036005436) (lf 5704933397) (lf 5704933397)) (lf 1007735)) (node (node (lf 85771370446980) (lf 2952986640) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325524332597) (lf 6051198663690790535176) (lf 64325524332597) (lf 64325524332597)) (node (lf 139103322218715) (lf 120960238452816) (lf 139103322218715) (lf 139103322218715)) (lf 3277107)) (node (node (lf 14429905047) (lf 900815587817930776) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 114358605185036) (lf 1548349) (lf 1548349)) (lf 16846266603) (lf 3449251)) (node (node (lf 1319067) (lf 954855485616848936) (lf 1319067) (lf 1319067)) (node (lf 1053955576127045770) (lf 129753378816036) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2023543) (lf 878297595318222876))) (node (node (node (lf 11074183301) (lf 1135007172595253302) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 1116992771199516724) (lf 59926403964965) (lf 59926403964965)) (node (lf 1540295949585891350) (lf 1802332) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3227907)) (node (node (lf 13892968591) (lf 954855485616750608) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 9002812823478508863496) (lf 101717107957911) (lf 101717107957911)) (lf 1585320401323032608) (lf 3522881)) (node (node (lf 10537361547) (lf 1117015860944044056) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810909) (lf 90169885884436) (lf 68723570810909) (lf 68723570810909)) (lf 1958123) (lf 10938941456)) (node (node (lf 6509830161) (lf 8043735271623384268840) (lf 6509830161) (lf 6509830161)) (node (lf 892941) (lf 8707709969688055742500) (lf 892941) (lf 892941)) (lf 2039929) (lf 1134996726765027356))) (node (node (node (lf 22541666230281) (lf 981894680869027912) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218744414351) (lf 1117009263874179124) (lf 96218744414351) (lf 96218744414351)) (node (lf 12765696388745191309338) (lf 114361557975096) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3375385)) (node (node (lf 10403094675) (lf 136347495333904) (lf 10403094675) (lf 10403094675)) (node (lf 3825655849) (lf 8117306059743079727116) (lf 3825655849) (lf 3825655849)) (lf 1990887) (lf 3408215)) (node (node (lf 85837127663781805736280076) (lf 927827290380140572) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 696393) (lf 9002812830075578630164) (lf 696393) (lf 696393)) (lf 7852679219) (lf 116561319460880)) (node (node (lf 10773096719422698307588) (lf 954858784151683116) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1071971074416623758) (lf 134151559610406) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16980599003) (lf 100066497314860))) (node (node (node (lf 5033517067) (lf 1117009268907638868) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376620322978) (lf 8265069196502723313736) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605909) (lf 9003002003250161090620) (lf 68725718605909) (lf 68725718605909)) (lf 3522847)) (node (node (lf 117108525670533) (lf 92362466721816) (lf 117108525670533) (lf 117108525670533)) (node (lf 136351858475176) (lf 134149814779916) (lf 136351858475176) (lf 136351858475176)) (lf 6912794663) (lf 3514795)) (node (node (lf 121506572181645) (lf 7822320292945868685340) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 115458653700116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68727329169461) (lf 107214866432024)) (node (node (lf 6715398561535624495238) (lf 981886979388424236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 123159329751240) (lf 1458226) (lf 123159329751240) (lf 123159329751240)) (lf 139105067245757) (lf 95668450787374))))) (node (node (node (node (node (lf 1204357) (lf 1008913530592428078) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 963880277192015916) (lf 1384489) (lf 1384489)) (node (lf 118211795902611) (lf 114361557975096) (lf 118211795902611) (lf 118211795902611)) (lf 139104664527037)) (node (node (lf 11476787339) (lf 1135024766928781398) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 9298113886230101524552) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510321749) (lf 114362765934666) (lf 6510321749) (lf 6510321749)) (lf 3162407)) (node (node (lf 954848892909928580) (lf 963862685005709336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104750433446281242) (lf 8117414146134136815628) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 15503777959) (lf 3178857)) (node (node (lf 8117414157133615939732) (lf 9298113862040845713436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 663625) (lf 93469494558756) (lf 663625) (lf 663625)) (lf 139104664576213) (lf 116561319460888))) (node (node (node (lf 73733) (lf 136352529055796) (lf 73733) (lf 73733)) (node (lf 101166412497032) (lf 7822320302841473335342) (lf 101166412497032) (lf 101166412497032)) (node (lf 12544308438262509879316) (lf 115462277578826) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2023663)) (node (node (lf 10470137988) (lf 756690501989793808) (lf 10470137988) (lf 10470137988)) (node (lf 64325524299813) (lf 9002677715489687502856) (lf 64325524299813) (lf 64325524299813)) (node (lf 139103322218709) (lf 134155183489116) (lf 139103322218709) (lf 139103322218709)) (lf 3424567)) (node (node (lf 10330320810210796666888) (lf 116553870114840) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064504349) (lf 120955675049996) (lf 33539064504349) (lf 33539064504349)) (lf 16846250187) (lf 3375485)) (node (node (lf 1237135) (lf 7600959370658021179432) (lf 1237135) (lf 1237135)) (node (lf 893003) (lf 7674647265562168016932) (lf 893003) (lf 893003)) (lf 7986667575) (lf 878304192388087836))) (node (node (node (lf 9597689991) (lf 954870335869190202) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723173) (lf 1135009369000722484) (lf 59927477723173) (lf 59927477723173)) (node (lf 135254360342726) (lf 9002839868166017318962) (lf 135254360342726) (lf 135254360342726)) (lf 3293449)) (node (node (lf 82209907356971112272592904) (lf 1134999473395925008) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 100617327796375) (lf 8117513223126915891208) (lf 100617327796375) (lf 100617327796375)) (lf 15101296848) (lf 3342661)) (node (node (lf 12550627467) (lf 7822176177757792567324) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198940) (lf 103364025614356) (lf 138551150198940) (lf 138551150198940)) (lf 16040943791) (lf 107213658325008)) (node (node (lf 303139) (lf 8265105207707556298792) (lf 303139) (lf 303139)) (node (lf 12322785372643846045710) (lf 8707773020082839044132) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 136905708437688) (lf 837761900606865448))) (node (node (node (lf 79791760605869319544422404) (lf 1135017068199903304) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130853629149326) (lf 1117012562409111604) (lf 130853629149326) (lf 130853629149326)) (node (lf 1126020867820241098) (lf 108864268189756) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3244315)) (node (node (lf 12013756563) (lf 1008916274136809488) (lf 12013756563) (lf 12013756563)) (node (lf 3825639449) (lf 7674611223571009454092) (lf 3825639449) (lf 3825639449)) (lf 1925283) (lf 3391835)) (node (node (lf 121506572230805) (lf 1116978477548273692) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504451858438) (lf 7674692292762348781588) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16443662515) (lf 123158389325840)) (node (node (lf 1026913085091496068) (lf 116553870114860) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436465169) (lf 114360618450986) (lf 5436465169) (lf 5436465169)) (lf 16846250171) (lf 113262784528428)))) (node (node (node (node (lf 1204359) (lf 102265520603188) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 1135017065582231596) (lf 2751782921) (lf 2751782921)) (node (lf 8929188018558074372242) (lf 134152767569976) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1139548161054703804)) (node (node (lf 13624500363) (lf 1135026965952036954) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834773) (lf 9150539936938691559502) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510321693) (lf 9002956974950468698186) (lf 6510321693) (lf 6510321693)) (lf 3375405)) (node (node (lf 3691192343) (lf 1134999473395925016) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 7674755338759085572108) (lf 138001260109995) (lf 138001260109995)) (lf 197918938693672) (lf 3482023)) (node (node (lf 270363) (lf 900812289283031080) (lf 270363) (lf 270363)) (node (lf 114362699792520) (lf 8707628904894762926116) (lf 114362699792520) (lf 114362699792520)) (lf 139104664461525) (lf 123158389325848))) (node (node (node (lf 172037) (lf 900827140072210486) (lf 172037) (lf 172037)) (node (lf 102816082649227) (lf 7822347324439237607470) (lf 102816082649227) (lf 102816082649227)) (node (lf 134705007206549) (lf 1704016) (lf 134705007206549) (lf 134705007206549)) (lf 1056893)) (node (node (lf 3154255887) (lf 954848888546885648) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 91268592222216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1135030266232520916) (lf 3522875)) (node (node (lf 10330428900450345582600) (lf 900819985864507416) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4094074909) (lf 9003001976861882023948) (lf 4094074909) (lf 4094074909)) (lf 68726792478765) (lf 3506557)) (node (node (lf 2214830097) (lf 9150485872852442087464) (lf 2214830097) (lf 2214830097)) (node (lf 761937) (lf 6936804524210208047140) (lf 761937) (lf 761937)) (lf 16712130743) (lf 927848736091652124))) (node (node (node (lf 11208351879) (lf 1008913531397734458) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856010252) (lf 1008916274136809524) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1108003719927611542) (lf 134152364916786) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3440913)) (node (node (lf 10035389081661512712200) (lf 116553870049296) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1107986675685277862) (lf 9002677717688710758412) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1594336947366314018) (lf 3359055)) (node (node (lf 33537050976269) (lf 9150341751067296202780) (lf 33537050976269) (lf 33537050976269)) (node (lf 175930450870328) (lf 120956211920916) (lf 175930450870328) (lf 175930450870328)) (lf 16040960209) (lf 13086654480)) (node (node (lf 1351843) (lf 9150566937645734903848) (lf 1351843) (lf 1351843)) (node (lf 131405666967755) (lf 120957285662756) (lf 131405666967755) (lf 131405666967755)) (lf 2056315) (lf 981877088682983464))) (node (node (node (lf 109960357789828) (lf 1008919577168183374) (lf 109960357789828) (lf 109960357789828)) (node (lf 32439284441139) (lf 1135043453861691444) (lf 32439284441139) (lf 32439284441139)) (node (lf 1126020317460381850) (lf 9002920938456868274236) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3473693)) (node (node (lf 29139004497941) (lf 1117005965339246608) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639529) (lf 103363488743436) (lf 8120639529) (lf 8120639529)) (lf 16443613413) (lf 3539291)) (node (node (lf 88521223348365) (lf 900805692213329948) (lf 88521223348365) (lf 88521223348365)) (node (lf 118210990497927) (lf 9002857866071852417044) (lf 118210990497927) (lf 118210990497927)) (lf 16846315699) (lf 107212852920344)) (node (node (lf 88859811084653856798556166) (lf 136347495333932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416017) (lf 6936777505910978658346) (lf 5436416017) (lf 5436416017)) (lf 114852675792889672658419804) (lf 119857706909740)))) (node (node (node (node (lf 1335435) (lf 113260637044788) (lf 1335435) (lf 1335435)) (node (lf 3825541129) (lf 1008926169741606956) (lf 3825541129) (lf 3825541129)) (node (lf 6241820755) (lf 1540156) (lf 6241820755) (lf 6241820755)) (lf 1056891)) (node (node (lf 1946296333) (lf 1135030264486920288) (lf 1946296333) (lf 1946296333)) (node (lf 64324987412501) (lf 9298276022413756923988) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718556701) (lf 8707854105766852788298) (lf 68725718556701) (lf 68725718556701)) (lf 3408175)) (node (node (lf 14429642899) (lf 116553870049304) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486450842) (lf 8707773006888699510796) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 7315742763) (lf 3252619)) (node (node (lf 221199) (lf 8264925063722461151272) (lf 221199) (lf 221199)) (node (lf 6107553867) (lf 114360215797796) (lf 6107553867) (lf 6107553867)) (lf 1117027414004498644) (lf 85764860043292))) (node (node (node (lf 11074084997) (lf 1008906383028650038) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578863022218) (lf 837769590141796404) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 134154714497172) (lf 1720402) (lf 134154714497172) (lf 134154714497172)) (lf 3187075)) (node (node (lf 13892706443) (lf 819747494782369808) (lf 13892706443) (lf 13892706443)) (node (lf 11437512781245968695318) (lf 1114120) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 1135030266232471708) (lf 3440961)) (node (node (lf 6107389979) (lf 1117002666804314136) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 6936714443421567451156) (lf 8389107741) (lf 8389107741)) (lf 138554371817700) (lf 3408255)) (node (node (lf 270361) (lf 8265069178910537269288) (lf 270361) (lf 270361)) (node (lf 7315529741) (lf 7674692301558441803812) (lf 7315529741) (lf 7315529741)) (lf 16577781943) (lf 1008895937198424092))) (node (node (node (lf 13356032135) (lf 954873083104755784) (lf 13356032135) (lf 13356032135)) (node (lf 1360112928808026126) (lf 1117005965339246644) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 51133398212635) (lf 9002857885863061717048) (lf 51133398212635) (lf 51133398212635)) (lf 3277077)) (node (node (lf 5570207763) (lf 109955995041808) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 7453223273088327909388) (lf 1515577) (lf 1515577)) (lf 1876163) (lf 3539279)) (node (node (lf 85835946946058649289785356) (lf 819740897712635932) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 7305712375291212873748) (lf 1630403) (lf 1630403)) (lf 1949904) (lf 113260637044752)) (node (node (lf 1351717) (lf 9298275998224501112872) (lf 1351717) (lf 1351717)) (node (lf 1071971074416656582) (lf 6936741474914936373286) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 8255135803) (lf 107214061027372))) (node (node (node (lf 109962438189188) (lf 963886881576763476) (lf 109962438189188) (lf 109962438189188)) (node (lf 102816619585683) (lf 9150593966940080570422) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057755) (lf 120958896275516) (lf 68725987057755) (lf 68725987057755)) (lf 3408159)) (node (node (lf 46732801187861) (lf 85764859985944) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416630952) (lf 1146892) (lf 12416630952) (lf 12416630952)) (lf 909415) (lf 3440993)) (node (node (lf 121506840682637) (lf 1134992876326256668) (lf 121506840682637) (lf 121506840682637)) (node (lf 7896134315035445444742) (lf 8117477200926966628372) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 68727597867093) (lf 10939170840)) (node (node (lf 127005338443943) (lf 1116992771199516716) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027448521) (lf 134151828045866) (lf 14027448521) (lf 14027448521)) (lf 114852565098911132447113276) (lf 136350381572140)))) (node (node (node (node (lf 7158066364012550996100) (lf 119859854393396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168319113) (lf 1008901980485484590) (lf 101716168319113) (lf 101716168319113)) (node (lf 64327135158293) (lf 114362497499206) (lf 64327135158293) (lf 64327135158293)) (lf 974959)) (node (node (lf 85771370446980) (lf 3489857552) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339638464533) (lf 6567707497755597504520) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709890977949) (lf 134154378182736) (lf 123709890977949) (lf 123709890977949)) (lf 3326259)) (node (node (lf 963870385950048390) (lf 954858784151683096) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124085) (lf 8117504218126684389388) (lf 4094124085) (lf 4094124085)) (lf 15906726091) (lf 3506553)) (node (node (lf 1319063) (lf 1008898681950601256) (lf 1319063) (lf 1319063)) (node (lf 1053962173196812426) (lf 134151425392676) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 8121147507) (lf 89620667072540))) (node (node (node (lf 1105927) (lf 1135014320695902262) (lf 1105927) (lf 1105927)) (node (lf 33538124898317) (lf 1135007169977434164) (lf 33538124898317) (lf 33538124898317)) (node (lf 1540295949585793046) (lf 1933420) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3285391)) (node (node (lf 927837190347636870) (lf 963862685005709328) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 135802102669491) (lf 101164197019656) (lf 135802102669491) (lf 135802102669491)) (lf 1585337444088905760) (lf 3547567)) (node (node (lf 12550643867) (lf 756690502795198492) (lf 12550643867) (lf 12550643867)) (node (lf 68723570745373) (lf 9002749779680795328532) (lf 68723570745373) (lf 68723570745373)) (lf 1958119) (lf 13086425104)) (node (node (lf 794657) (lf 8265096200508301541416) (lf 794657) (lf 794657)) (node (lf 7315628045) (lf 9002857874867945439268) (lf 7315628045) (lf 7315628045)) (lf 8121131065) (lf 1135014318951071772))) (node (node (node (lf 40133852274697) (lf 981894683016511560) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403384971431) (lf 1135023662652096564) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 9002947957855609290808) (lf 121510733439179) (lf 121510733439179)) (lf 3408153)) (node (node (lf 12013707411) (lf 900819985864507408) (lf 12013707411) (lf 12013707411)) (node (lf 3825655833) (lf 8707601870102859120652) (lf 3825655833) (lf 3825655833)) (lf 1892547) (lf 3424599)) (node (node (lf 85837127663780156267462668) (lf 954848888547016732) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 178126521434116) (lf 6936804515414115024916) (lf 178126521434116) (lf 178126521434116)) (lf 7718199347) (lf 117660831105040)) (node (node (lf 10773132748219717271556) (lf 100059182432300) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1071970524325265550) (lf 6936777503711955402790) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16980598971) (lf 107214597963820))) (node (node (node (lf 9597722763) (lf 1135023667417153620) (lf 9597722763) (lf 9597722763)) (node (lf 1089971177395601554) (lf 9298086864632337252424) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398294557) (lf 114362497499206) (lf 51133398294557) (lf 51133398294557)) (lf 3178789)) (node (node (lf 85771907383428) (lf 819747494782369816) (lf 85771907383428) (lf 85771907383428)) (node (lf 136351858475176) (lf 6936777489418304241676) (lf 136351858475176) (lf 136351858475176)) (lf 16040911047) (lf 3539297)) (node (node (lf 121508719730837) (lf 8265042150715703230492) (lf 121508719730837) (lf 121508719730837)) (node (lf 1646665) (lf 120956211920916) (lf 1646665) (lf 1646665)) (lf 13724918087124272185396) (lf 109962102112280)) (node (node (lf 8486322024707362447522) (lf 1008908577555300396) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728595) (lf 129754318340146) (lf 1728595) (lf 1728595)) (lf 139105067180253) (lf 927837191689322542))))))
set_option maxRecDepth 524288 in
private def p21653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c425f45db8bb633ba376c2471a4d03e601780f88d7f06ec66141f1839207c20f7c1c903dd077e0e381de83c3071c0f04275839a09d2139c1cd04e5199e35f86668d7b1afc35e46af8d7e1aba354c6bf0d51199635f86648cab1afc32a419b8dfa066a338c6fd0ce11b5637e86d48d631bf437646538dfa194a331c6fd0cc5000635880008d0b1ac434246498d62192234fc6b10d3d1b4e38786d28d271c3c34946d98e3a1b62351c71d0d451b7e38e86de8e0b1cac39446e78e561b9a366c72b0d991ab639586ac8d431cac35046918e561a4233ec7350cf9190639a86408dcb1cd437246db8e6a1b6a367c7350d9d1aae39a86aa8d4b1cd435241398e2e04e233dc7230cf5188639d86208e071cdc31047018e72188233ec7330c41133e38184ce8cf71c0426746798e0a133a0cdc67b033519d633c819a8ccf19f40cd46418cea066a09cc6670271000632080008c7b18f400046398c7200026a9c1bf1aa534ae0e88d2a9a67074c6994d3186b634c2688c1cf1a2133ce31a8cf29a1b15c46864cfd86b233f2676c1c119d9337e0268cde99170d646454cc7894a331a0f1c1cf03c507960e781e48463074c118423583a608d2119c1d304650e6e1ac839a87330d641cc459b83aa166a206c35b0819080e0e8820283ff07440ff420583a2081211bc1d3046d09ee0ea827a84ff075413f441386b6104a0fec1d103f90dee1ab837a85070754141427d83aa09f2140c1d505010df61ab837c86f30d5c1bc437586ae0dd21bbc35706ed0e761ac839c873f0d641cf441186b6104265dc3591975356e1ab8d5a9a1313c46844d1d83a63472674c1d519d135ae2a185569ad304a46b3c6f70cc31c7433046778cee066a6b2c02f06bd358e26e85928dc31bf437046a78e3a1a9a6b0c5430aa51c4e2bf835f0d8a1c4a32cc6590e25357e28285c69abb14cc29a84ec84c318a413081a89ab7015c283837c9ab302e405a801e9aaf002c26b81e69aab137c00982009aa718d425f4d51883610945be4d4f8bba1294308440f86b6103a6a6c1b1064604cc0ad4d4b8c62352420086e50dce1cd439586f30dba12fc0c8843c8ce71afc3394d35837e34d26a4c1370bae351e200845a9a8b177c18a4d438a7e14f42764d418dee1c6e38e871a9a7f0e9c1de8b189a7b188c306440f8ae2103a69dc35b086d34e62da836d089931d65b7841d18e930ee5a9841d1875103e075840e9a6f0e441c983cd06f934d631a84bf19ea0d4a699c3590a5613b2698c0e1082134be005801300d934b620b8bcc9a57012c1014d298a0a14043144271839a09c2693c24b15a534961ad80e1081d348e2ef83168de30d6c20746478de2191a586cb0d16320f145914d21815e096a68fc5df0631062609f81889a3b14ac04782369a3718ac2bc85f283d3073c27981e8845b09940e5c54b0a8e13b203cc1cb00f208b268cc3fb09992cb61c9839107a60df2499c9331a320e9c5964d19874a24ca51ec1cf04320b441024933962e0ee458a492b9566030c57649239266248c16f82f11479248e499892b05c2248a68bc03d01fd345631185ca9a1f073c68746c58de21b12689c4f30b25196637886589a2300ec0f14d0f807607a232dc6c70d62196a346c62f06a119fe346867e8d371c8c34d4d0d81d6104a685c35700a202f41be4d098076079a683c6b30d2b1cd434a415989820564682c6f50cd71cac33540a78bb6176427640a381460014053420183a20802645c08507392c3e58783a9074e2c82587cc8b077a2c3a681c197019534062ee84a50c2533fe09a845c997f02f465f4cfd810a0e7a67dc5e1081211aa67cc1bf19e633de2608cf58d761bee37e86fa99e706fc1aa4cf18072036c00f43078bae04dc1834cef8a7a18a2676c4a9099133ae2f4862899d315c4075827e831b158427685ab0b2d062e0c5819d031903e614b842501aa03e2392c6810c8b1c943224ce7807203fa672c03902f603fa671c5df0c51338610a81dc99bf135c268838b06f1316e58183a918b5337627c850e99b700d40374cd98b720474168470d801a001403740d7883e035c07c46838b720474225465781f21a0c386865699af198c37e871e99ab15042aa41098a8609a2081c5dd08d501de0848007020501d603b800300e91c261ac870899a7036c07f47098a56023c1ce40db81ba036c0d446878e121a1a65fc54d07b51b262a683de8d17075465f46438c861a2a31bc6370d91079e0e781e699a31b24384c7230e0d1a36391868c8d3b13e41b2463b8c761c2231fc63f0d39333e0e781e8999b1be4328c70f0ca1332e08b811b003d332608c8115003d331e2ee8cc5828211aa661c0af0199330629880990781166e06f827e8b2b166c26a859492670ba416c82e7126527fe571824917d527f6196831f13fa27fc23989fa997f037c2b3827e997b067c0d18188997704f40a0839e997306840d2818895870e041c48ac2988b0aec17d41dd838e07725d0cba1188a32e45df828718912e865d0829d050a0a645d64cb7996e0a7414c8b9e99730a2c1508ba2988f2e5414a8bfa988b31145d0cc4705220a9c5d04c47976a0a346234cb797260a9c6074c45975e311414a8c5691db0fb41f783e311d932d617382e90f2132ce0278053035132c61208247170d32be6578b2907763292657c3bd07722c9a656c1bf06a1) (ReplayFast.packedGroup 6 0x154a727c5a3022210fa726c0670e4b1c940ef4e4b829617a423545c98b1617226c3cd8706a939262db82d49c8f18d47234975837a0fac4ba4e47837a0fcc2614d058222168c21e4ab3956608545c946a98986055435486fe99e3020c0e98cf0992f00ec1134acd836604d423c8d05097d0ae61718c9682ab0b8c08785a50571054e0a98155159939165cc8c3f04922bda721c11d089d39060dc812c9c73168c2e049f5821e04444fa4c97821e38e2074c93307520ef464b40e581d203940d44e3f99260ea45944e3d8806111a71dc48d091e121c4c34e398c6237060dc8dc09c6f000c71ac00d014923ce0db88f29523070425484ca91e70cc431782e706a123be54888f307ca23ba548c3f107ce2a42719c62f0ba612046e44e31827e06a21b5c0bb0a820daa717c13f0631330602f8cc0951f2a3c1f588f09bef08d42a28df69c5b2e54577823b17c93696190822b1b4938ae0b880da9c53383c5d04d8184560c842eb81371b020c24713c6ad0d6938960418e238a4208d2683cd0704b1299e1a08a668d2706fc6c0468f84560c84126868f0d261a5435c82590c360d4a710c3e507e20fb44704e1f827e348a70ec5670b2d340e0d786530ce2340a666c097035e0fc46e68ccd019519d633a80ca9c37100c2254e1989de164a70bc04103e1385602f812c9c2703bc0d6815a9c2309bc1834e0f81be09ea706c11d0899382e6ac82689c130d6c1ac84689c0f003c07f4e0588da06941ed4e03826a116a6ffc1f304ca098c3138dfe9c0307cc1348dff834e0b4a6fec4030d0535be05e8d6e9b3b18ec36148dd8382132a2b5c8dd1b3a15aa6fdc0350e76007a6fccc79084a2daa6fbc52b07b537d6281837a9afb06fc6be4df381be04126f8c4d309c6165a6f6c4f303c930ce01b8a6f89e2333a1b5c36b07b9294637386f4948b0d4c0ae89ef8ce21aea4bac0b1019515ae46e856b14a227bc60a8333066a0c844ba8a6f148a04fc68f8ded010630cc6b582349bdf36f41af4c3389a614846878c33048e2e5a6f6c56b13de026457a4ddd834213326d4c09715e9340636d86f3098504ee09d813d003d3306087812c95f30c846e146758ca219d2535c6e70da1299e09f8d1e94af04ec07d8186944302f4084456b91ba06ec6d4856b038227bc1fc8a57013202c4065864d0d9a28842644a5d8c5e0cd46e14a2188e2127c2558a6714de0e5c660482795f20e9457948258d9e0f222b5c8dd037636a45288827104a29ac31a8ddd13de2bdc2b58ded14de28846f7848708ea29745338cc702821774680846d081214cc6458d5d017a34a40844def94a218d40dd8827104a306426083210df22914328813f0bbe348c06586130c2202a42b381091a523572510c9ef14a228846d88321148a04fc2ef8d1f0c26020c29982349bdb123419a8c188ad723744f78af714a218d40dd847102d613046be86f906420cd43288a4514de032c6e785df1a46347c0548a21010604242a180a10c52001c164856b04fd37766ee88dc9bd715042a94de98b6218a26f3c3971bcb14ec1e44de38bc60c5c6f0c56b0c51377e29d82589bbb02644f74ddb807a333a6ecc63b0d01374e1dd83a9185536a66e983f914ae23745288975012e36a452283231ba3028c5774da9835e02c404b80cb0ca21ae46ea8a6f0c961b3c6d4861b1ba236ba6ebc133064605726eac3370c5e0d4a6e9c97514d6123c46e81af1afa374619989ee9b9f02bc0654dcd892218b42604dcb8a4208ca6c4c1bf0c6a130a528c8dd1b3a294267fc62f1b9129466c48cff038229442664dc986a617d46e3c7050d6929466c481c114a213226e1c1bb1b8529461fd8a511b1212a41ae8a5c99ff237467f8a6a9b8b07cc16981a7021133fe31a81bd063a27bc67f8a570162370e04c8dae99ff33fc3954d8584560c2267fc31d037a18d46c289ef14a202641fb8cff1b5d37062618d67025936a62ef8da89b1323746c48d9d87c236726c4c34b1b1229ac4ba89ef11ba02540d7831d01462bd41fc8a570162032c32586510d9e1ae41a183530bbe186c6d4c3c9072a0e5c533849d1b51362646e83f11b1136fe0ae866b0dea12f26c4cd8912e936f634286c69b771a543254db9893a132222ec5d7072e11726dbc0b3079536d61f084c69b6717a42374db1815e36be1a98d87019536b66a185569b5702c40634da9829611b233bc66b0ced1cc633987309b3b0f9c6ce4da784922b9a6d2c1370bae0c226b6cd6d0195368e02582009a07340c0ae4da1838212ac2654d9f838213326cec72b14ad366e27881e49b3305042364d978a0e0dea6cac5d308b9364e303843a9b23052c2f4846c9b1f189c2264d8d9b02362e35d86fb0985362618e81b3091e35f26c3c6530d7536160df863506a61aec37d83ed0985360e2558d749b0318d41a94d7f806e079a682cd0502b935f631a8cf706a535ee0ae8d05098135e62ee846c9aef198c35d4d75838213226b9c6cf0c9535c62a182669adf15341334d518a76096a61dcd51187535b6328866e9a971b7c21e4d378bea1c1437a4d2795da0ef46064cff8162295a677c6bb19871bec6a94a3d8382346239dc047009206a239cc19b0e011cde006806c8e6b174c67f473381620332395c5410aad1ca62a182648e4703ac2b882808e3b0d6469b4717947a0802387c5a31a9505660d981588dfb)) (q (ReplayFast.packedGroup 6 0x279a324c05d05710d9e0dc81b51185063e5ac8bcb16760a5c5d3406580860d9c32480648273063c09c45f18be218742e04f5781de04a27aac19d08d53d4e24883371e453d4617d82209e9f03b421c4f4d822e10427a5c3611c192d5e0888b568c8b068c16a46398c8a18e27a4c32d1e4933de31a8cf719592d5e1b185a3087d1aa60dc86a896732d5c59c4f47893a11b27a2c22303e60bec1134f4383320f2a7a0c0db023d3cfe17382df13bd3cf61978f229e770acc17d4f398296050c2084cd78c6204b466b85c09e6f047416941df8062077a55ec00f00dd2a9e31283410c252a760c08ee8832306c419b868c831f075c54e8aa705262af20afc6e508b904be0af818f02c104ae097819102553cb60ca815a97870de405c8262974b06041a54b3997862ce414b8ba49e3f02140504ca98e460b525e3cadf07522f1a556c4011a011c7e0a5831a8e33015c100468780a63cb231ecf1b1aea028a020c4fb00820556343850e82732a7455640f38c6606dc0aa40d38c4a3c7a03dc3a71951016e2bc862b016206d42e0871f0e32198c36a819b1cbe19f4094812d0792034c03d85d301de03cc02d81390c791a9e0dc85a5021e18c426186f70cc21a9c38d82b702520a5c2e04f358c4e172a799c62b0af21702798c6311e5f06e42614e9980723a62796c2c104053976676834a82ab055472e835092270b844894f21836e3c82795c17f00ed3ca66b484c29e4f0d8c21f4f25837e3c82791cd5319ea32b2790c6351b1632b278fc4a70c193a660bd8e9901fd3c7668089e89e3706040514f1981ca104a78bc6270b893c5607a895e9e2735042614f0b9e162806198831f14013c462b582e712312b5e1de83a715ad3c3e04180a09e1b0c64717814701493c2e4f8832513c13c2601980a09e0f0f3c645425f84be08ca06bc41f01ad3c1631285569b5f06ec6d74a5188e62942108c29f042133060da8cc09b6306ec6d844bf836612fa6f3c0b31bcd117609b845c96f706ec6e7411982322dea670c02519c119e61078678955715045554dd5836237526e6c1b31b9932b631a8cac9ccf10b4733436b87ee0daa781c3451e030d2c77fc13f06353bf622f839e9c1b16e47064ef989463be215bc5a5056d3bee24f88dc9df3100c6624ef780aa0dda77ac1a3033e0612626c4ff06f1312e02881a896f707e41694b7396e62d6c1468b3c96e70a941478ba895830e245604b5996b20a4c1558c4c96b32dec14a8b5896af2d5c14a829316e52d5e5ab82ab18952b061c3838115813bce6f082809de306dc094478b83a20d5c28380a6897f11e425f47898f121e2c2764c6b87720e9c6354eef8a56023c252839e9ddb14fc10245458a8a13b267cc63519f13bae04182369dd318943064a519a92294425e4dd78362375a773c2e105be24f26b6c1b1012a02c46b68dd69dcb18c471c4d018c6206e46808d049acb0e046b246578ace164a016c02d0cae077a771c3410c21393606f8106953f0a8c72645158d36073433d82730a2a2a7a770c21503bd34ae10e8d2a9dbf138c26a85369d0700c474146cb810608d2324c6490d953b7613f831a9db70b9c76cc1291aee0d4276bc01501fd36760bf86c381be03fa286cd9d06bd07be28686c2808313ec020820f03dd33be29082368e7306fc31a8cef06a9115e304859888ab115c22a87388a1b18ec2864ed58ace3b4e06f82808b0313cc2adc037199d035e2ad858101ad3b4608881b90c5a35a425f47258e4a3a3274ac4d11d293b3e2b382809b8f371c2f8465989e6343a2c0c6590b01377e0598dde9d9b00f40f44d07816614ec6834ecb9b8e17ca764c0df1a2d34361ad8d0c9d8f13c46ed4ec58a3e0e626e9c5e902960c626e4c62f0ba63722413cdd3104d2d2656583a916913b0e0e881cf0441365e02b8d9695570fdc1ee4a9f860608da54eca9f052a0a5c54e4a9f953e0aac5554ec18b8a189c2a84ebf8bba119a75ec5210a6d3aee28f839c9d7314ac1cf4e17895e12dc28bc14108dd0d9627c838506c901e628b824300f119e627d8e168c87190c33c4eb7857609fa721c5b91c853ad61ba837d009a0e4a759c03103c13ac675285c09d5f00540504ead8c821aca522c1b114893aae3028ea989de1662753c51f0a6d3a9635e87209d4718cc1aa4ea1801a028271ac0331c693a7e30585369d3b106c2bf4e9b800e3a6600a809e86cb010c1b243c58cce1b8c6824365878a0d9274bc003199d3a5626d85369d2705fc0804e91822238e466b81289d1f147c6454e6589de18142c849999cca2662743c0311d0e077a746c04300cd39362df856a842300b409182111c993a2e27185929d13000c00781049d0f1a04742c63b1cd93a0e6f781de94fb13e453e81de9d0309f413d84dd001e0812710c4f9070a29f6340863b0a1d23b671088ed14fa0f9c4734e7f8a0e015c1024e7d8a3e33f271ace3500dd39ee026837a93ef0b7c4fb4e7989e2343a73bc323148d39d62178e7382fa01da738c015020939be4b6832512ed0d9e1c284f900860d9a736c38109f21442735c035085a39a607081049ccf15946984e6585ba0b7c47e4e6387f21332730c3310d19397e2ea867c9cbb1a943594dbd9b7a077272dc1d303a2099272cc401072e11ec6464de18ade378272bc5d50be939562c3858f0395394e29685549bcb02cc6f24e518c4e) (q (ReplayFast.packedGroup 6 0xd5435b86610dbe1c6c7788d05083e170270ac1b51c2940462c585c4a01f0bc4679500d8b061712805c5ad089940261c48ab6a00f15ec2bb8a52a00b140c314500398820a445fe4fab9b2e09a42a68faaa003396c00f8d59009609a2038c009002201c27b0c1bb06a529066c380ca93f729044f3831f13f52906196832114812d3e5a789e30662283a5a7c32d066a294a028c4dd00a127fe4ff8c43084a2d3a61ccc39083a2d3a7a3c3310c5e3b2c4794f378a4e0e62796c6250aa53c1e7968cd89953047470686830e3232a2770c6230b893ace3198e1f837e362a6dbc6250aa9369e6ef8de50daa1a626c0c4251bdd2fd61c08c10979306fc6c0470f88e61c3a594c5dd1e8d149629d8db684bf149412f4025804a3b82590c5dd1ec12c5e2dc8f368e33141c38c4b0f8a463c1a56cc3411c3d218e7f888628427084c5cc43d387a63132568cb0f07470e8c5684a77848229da56ac0b301361a3a121c24315b22c8411d8bc88483090456a4ae58a460e62568c3b307422c5a120c24b0482091c5684ad596522b5411e8ae4965309245944bf387762c725e8c04d189908365cc820d17b52e2e0968d77069927fe211842116a50ede4ff83b695b32fcc121c243047a369a121cad904862e2a381c0f10e052ca6121824b171127fe4ff8b8d04862b6a1dbcbf5165208ec5e843a3876e0e8c5894def9d6600c46f74fff8a0208027ebcbe9047a30fa773cc41084a2d326dfc21315512abe10a820d155d32c655b820b97b6082c5cc420f956e083c5ed4c7f836636fa562c38715892fc655b8beb842a2e624ffc23d13fd2ef601784250e2522962b888a493ef0e04610491993ee2462584c38718fd27de6588beb04722e7248ccbe5183608f45ca491393ee244c48c4a7796122fc411d8bbc92633b9c53b82f1126120ee7eb883a9ffb2bdc1d48c289ff716fc57e4fd785e23f5a7fccc3d074a30a27fbc3330699362e6c58cf29feb30242df8c409f3b06fc6c6c6351b19348e6a28f9d1a453fce2df8c789fe30d5c1c8473181d610da2fac5d502661cc42fa4fef86b6002c00e8fed81fe10ca789ce1b096529de7738a7688170514205483b90761e4232bc4ef0cad3b963188f131dc90f3e29183cf073135ee250860c926706f46bd40e992660eec0744feb893e35d26bdc0971af53a967528f329fd301bc111405b85d6168c088805a9fcf01140f8416181de05827f2c3fb098d3f8e11382c10445034e25380d31f2e350a71cc5790c5606ec1748e611d4a38e27bdcf7b1e65317662e85bf193d3d760de8f5c884f121c2134e9b8e0a17ba673ce9b19cd22960758410913f227c17382e91149227e2b582f1113d3f86019806e9fbf06742654fdd9c1a0bea7edc0e108613f660048017013d3e5e3128f9687c70f8c1f283ed10a93f5e170877a9fab0e0462c483b85be20ea6e0c3e11b813f4e168821d05a93f4631983509f9f2c141d48c689f9b13fc1be4fcb8576088a205c46f08da102c25b4a4d94a6293c23b8a4c958b0e245624fab89fe0dd2748c633036e3a42564cc83070a2b2265accb50ad60bc43bc497b863e0cbc198897a965b0bc4174892490c72cb427f839082c30cbc7d589ef02c10f8e43883e310c53f262c78ee89f8f148c1ce4fc58f560cbc40a4d138ace344a040c08100fe06a27e1c3f107ca22ea028c05106f13d0e2d183631e8610fa7e0c52504693efe04581a89f7b10cc21d85650b253eee196856a9f73042c16a4d7b891e35ea7dbc52504653ed6024811e933b03c44ce4fb388e210e275aceb507193ec66f38faf8daa1aea7d6cddb044d3eae0d8832f06a13ea630285369f4f06f41f584c29ecf12247b34f3d85d23cf27d2c0ef0ad53e8e1fd85589a3706dc3198e6109260cc475886b50c3a1c1468d4fa181de0cbc381454988ba175c2a44703835a0d4435b86bb0cc219c43814f9f833e112a67dc4a119f50ed60ad8157076a0eac6f2495992b2255419189e092b30cbc18f89589f3b051c11a4f9b87ca2792758c2f111e615e4758412580b204927ccc20504493e5e2c3860c9f2b14943654f2d8e461a0a381cf2d0251152637387028a8b15242a24f938c5615dc2e04ed98016006405247ed85ce1fb2567c0f7012e2b3a3f6c1b71db11f7e1ad83570fda390c3ef4ed981de0cbc76c4f918896111c08d83789f1f0b7c4f94f8d86b60d5c22349f785e227da7c5c11d05aa1a0c0ea835b0ae213b26c7c19f1b1d3e263b9877509d91fe63fb87f909d91fd63f987f509d93e1e01980729f0b0aa45e94f8386fa015416a4d018222340471c841f1e51245e59d8911122e03dc47b4f7d8c5a3df26ebc09b1bad3e0619285d50aee17ca7bfc0bf03513df624684ba9ef7187468d4acd81362b327bcc2e70ad53dde1a0860e9e9b11347a684469eeb021c11a4f73951a2a1c2bd8a5298ff0e0463f4f7188ba29ae5358de69edf03d44a34d698372043c6b447318e62056a7b6c57d0ad53dae19a82f10d193da627785c48be31c6c38285f09e430bc479045f18af217c27b3c3311e453d9617882e91221034e2c780d2898318d40db84c09ec703c409744c1891a130437f86bd11e53d862528d989ebf23341f288d09ebb18c42614f5b812e256a7acc015001e02fa6b4cd6909793c5608e82d4974f025c54d4b59822610f259dcb3b1e2a255259dc0ef01e2) (ReplayFast.packedGroup 6 0x5fc21b43c19bce0e5c36886cd07812eee1ab835920910f5e1ab83590a820fe41eb4ba981fe34ea5aec49d092d2d565aa8b5c965f0b0c1014677821e19dc709477d8f1a36cc3be484186b20d6c4208db310bd1ece3d18e430f652b7656e8b2e892f0d641ad8ebe89230fc41f388708913122424b849110f512263d884890f71127e24f88768a9b15341ab8359017a0f7a5b6c5af0b952da60d1819f030d2d961ad8aa4958f16b47c64aa59942106c6534aa186b630e2528c1bd14a11eae243847b111506260c4801d0026002c6ba87431fca1eac037876f0202017c5508417083a2a92550c35b1542108c563487782823822419c49308f6223a0c4c7b10312050443c813f108e069400c84e51aea21ec3f48237179235c440147cd92ea36ec6ef46c9817a1b220c4c18910310b6e4198e4310ed062600e800b16d2062443f833105b635d443d42db89d2135c0c4859910fe382443c835908ee31f416d8c6b18f50b6e23b801d00160d641ad8e7917760aac0828b64831313a426b81890b2e0b6c2ef861085b713a400e828105b50c1e1538ba885b7135c27481890b2e185443e801d00160d5c1ad8787020a0bac0c581871cf206ac0e0828f17421d7443d82fb1fa2390c72388768313382443c84e9003a002c0c4883304fe2b64423826f0f0e041416d8187038221ec18f8cad1c4e0c1a0c4c4e9003a1f3414085df003a002c082818896d304140c547cd86ae0d6c7218877003a002c3c38105030e067c5b4905905ea1f320c4c5af03160074308861303121f3417a8b6d030e067c169905903e63b3c7128e2e96db068c09f8ecf20b1062630986110f0e0d5c1ad8e4310ee16bc0c5801d040e2da40c481871d9e22740d181a505aa35c46aa4b69822207043ae8cf310f52d965b28b6d08a62da25e5c4d109ba415a5e3c3fb1df52b5e56b8bc6975b0cdc737497b9cde25ec73b4b3398be2f2c14c8c70851f0a3c1538b5c851f0a3c59f829116650a3e14782a91759426e2ff86289e273c4c25b509989de422a84bc3cd1d7542568188410a127180474a4e57864a395a848c4610bd5423e24684871385146e28d851d0c51390608782e31c8142360408f7e9f170db42dc8f8a96b72e0459e829516b5422e0e584ed0a42099a844c51f019e13bc82285870a6d421e2fd85ff08753a2e2698e8aa10b2f3420e8b3ca10702146cc50818aca104283fc5830b1213b26dec0311b7a0d7a592cb2508362caa83ec5030b5a0df283dcf170aad41e625b84b320ef117c21b440b881612ca7e6c5211f9941d61f389b683cf086c0f34b1d963a41d25f9c3af17e52c761d083a9163941d664383b3162541ce31385569f9b33bc119808704d13bae2a08fcc95f716b42e548fb80de00dc110489d8a423baa376c54b2029018e3768b9d048a2bea030d07300c222c4031889c80c3018402f88faa0e7263c465805d12293c562dc8f14980330041498b5296032c044654c4981120f441cd446388c63cda5aac295054e0aac5aa4b5d96ba0a4c1528c4896bb2dbc1468b5ca0e307cc134505189a64142737c97b1cdd0a0e6f08282a0df2e842b5506d813629120c9c4f1044d033e21d8efd086d03260648193019d41ae3178135090a2912499c3f1126541a614b8b9e849f026c298824ea0cf134426e8598a0cb08c47dfc0871f7d418e57e83b3186909c606c8270a0c3147c1cf5013836e404a7a0cf4103512ba627384d90a6d2b7e56f823915d1417e7068719162d41762a18628a0b70bd42e550598b5e0b4282bcd430aa5415627d850ea03b036c727c0350209228e0db81bb1145391e35d86fb1c8e1adc36f866105e218c4727811119e63904021901ca0a718143038b068be318bc174868d0d6e17c435a4e038282070424f818688fb11f46a4418995b204fc0c48187007237ca22dc47f1c0510f630c8617080210f422d86dd8dce1b722a5c58d0b0a13b20a4c54b0c5105160a48144a08300cc820505189c61662827c6070a6d3e4e396871b1f25158e2b18565198941360a585e9062d05861738160a08b0d642779044a0970f8439550498a820f5a0a2c145003d3b5e0028ed69f3f13342d68f9ea08f0f5c1ec8627034e113a7efc5dd08dd36ce0a58db28bcb12747ef8b288bc317842f284ec87b715041ed50458a3e13b2821c42b1a614106042801e9b4701fc04283da84e3157c1384d7f9afe13446d14cf7837e33da81fc5af0c513ae60478eb88cff015c33f503d8a82132c0d083dc9d5f001c757503b8012005c050503999660812585c38116153d6e7ad88c9013622aa7adc09701322552580c0991eb52b7656e8295160119fe283837883c319fc0f05037941e278c2bc8a0ca06b16d4226502d8a8604247b9d02d04c92a167b98f6d149215e45425033a06621fc44c857b105540ce7b6887d0af220627b6c5771ed940be384902f073940c62b685690c5140be05a8266a05b02d411b502b8ac6158431450298bbe0c6a813c1bb204b0cd41a9502381f603f46ac502183760c841a94d518166354280fc53b03da348280ec6b70d761b7c37d8e4f1f4e3374668869ca03716ac2d484ec9c2b0d540cc86b70cc23852679c2ed19e540666ae85a90b06171a6c3c1bb1b0d32a62dc8ca8a02f129c26350158b5a17126c3cd87019935de1fc872a99e701747208d7719e5404e08885a30c66)))) (q (q (ReplayFast.packedGroup 6 0x12a46a98896821b13a426b8593003a002c65a850d021a15ac3bc81b71ed61aec37d819510462fac5d441959aa611dc7a9881f0cea1e82086c50d0c5e32d433d84d709d2164c086879111e61aec37d81c70f76065433a8893111a11dc6a941c7803a002c1ad814d1f4203fc7d9419597d61eea086c62f021a065479987210d7a409c39f419589d2135c27284df06ae0d6c2d185a50f12390c3bd410d8af218bc1ad88f3036e3ac435b86b30be218742cf85a10b4a198435186ab0a5e3d1c238843901da3bc415882af032a04340e3823d099e0c2431f82748a1b18bc27484d709ca137c3ed87750ff21434758468597c62e4c11d8aec8cf70cc419a87da8ceb128c43b45f38a6220522bfc64b018d09ce05880af04e5157e1ac835b0ef914561ab835b1062390c435450d8b4616943ef44fd80b2010a244c35706b604440878c7088a71694638442f86ae0d6c2d185a50f65108e74d86f4851318bc6c3428786c61492139c8710a9a201a138c3571c7d09be1cb87348427174c31785f2841b025c33a41ef812a29120ecc1d91731076e1ac8724839b3f5c5cc407d800216f413684e909ae01f40e685930f92205400c84e50c0a182456c8237123107665f4823b15ed073603e80010b7a036627484d706b2164c3028ed90e4901f661e83a5185101ce59e8c688003084c0ec800100e601f41ad856b10322b1c219858b103603b44158fef0ef221dc676881f04de208a03ec01d00161054082845308462a82039c00103b20074005835b086234b2000c1d9039a1f24021801909be0d5c1ac835b03b607bc03e8001178a2f345e08bd301b21a7c20d857f05661c446958b8509fa19ec28a8519171900060ed881506b601cc1228029000210546508f2b18e6106c63c400186ae27dc1ad807d000101ce0ed827103de07641ab835b006201cc10381df041a1a047428c8084e30074005835b082a3284080817d164901ce1ad807d00e600061af86c10d8e1a6c000407d8abe1574651400183de07640e680430032139426f835706b20d6c3898c951946321406c827104e60acc1818d2b046e2f845fb804500fa00020f7c1d904261f241ad8bb318c23194018855f083615fc38987150d0a077c103807283b7076c1098c0883b70074005885b169a0d6c0ed8609162607bc1438c36841b00640058357041a0d7c0508b0a841b1f2402184df0d821b1c34d868504e2077c1598d2b04190a1e0ec87c90086137c1ab8c211d0e359410686c11a561a6c159827083b71f245cc881509ae139460b82471f5230fa0ecc81506ae0a1c0ed828d03b20a4c14a842f09120a2442c860916e22c4c1c0850d1cd90a2600e800b05122e02244c28705262f3c229c35906b610cc5ba8b7d16fe114c20b8488979f0d64143828d05260a54217800b003a03fc0bd8826885f0074005835918f231a45b58105085e2cf61d28c76850f09b43e4801d00160d645e2828717720a445b983a517a62f3c42dc42f02090a1e3e4801d00160a1c0f78bd3052e2cf4144c17f01fd07be3e4885b06ae2f0442c8b3d1aaa13e40f78d64850f1f241ac8e771789084e3e483591cde084c1428289050e2ee459e8bc517a6216473bc3a5179d21662178858842739dc3e482129cef1f241ab8b991d0e308234fc55d04e21a7c38a8e9c859f16bc1674e6f851615d416b85cd0ad5382609f8312902b1f2440a40738086002c1bf801300e5355e2cb8ca0902b010c005881506fe004c0374d5587022f02614c3591851122643c84971c1221dc43f819d0992122240ac04300323c2440a4bad9b06208a589c4e909ae10542cc8ca0902b135c2728359104e1c9440a8e9f175920561ac87251626205426b84e50a6e0d6439288270c0a2cac1538d5496570d645954d558c0a12b400e800b1a5b34b440c4b13803a002c1ad8d571aaa2c4a723c35916392c4e6ab8b129c270a9c1528b809aaf13a41ac8d571db2209c75587249aaf0064005835b1aae10cc709809f06b21c943028bad06ae0d641ad8fc512f636cc1c683fb09652eb61ac8fce92f72eb44bd4e1386b6355c21983571c26389c71fc3fb07191c963928e3e9c4f010c009800b00dd384e304835906b636762598db3068d355e00e800b01fd355607f8436820f041c6504d2d820a32825f5c35b095210c2589c00b003a041c65087e890b70074005835b082a34b4842810702fe2f3a42cc01d00163a4a40ac359178a010c00c83a91e122b6a3e4c4d70016333a392c3a7077a2c4a22bc5af20b509be23b8ed084232b64083404389ae002c0218ccf1731010e7f88ab706ae2b0c3e48207004e3084021835b186e09bc6048211169a115c721885b0e4a3104150841b1d051c961ac8c2906b630dc274801d102a0a1c5fe8281060621042298401187a10bc42c4457905e0b7c16c872484df075c7f88ab706ae2b0c3e4835918520d6c61b84e909ae20545f585751aaa2ff41468293182e2d346ab882f04de21042298c3d085e115a6abc2d706ae0d6c72182f510b6219474887809aab13a400e8fcb04fd2fae40a835b186e002c620841b052a0a9c155885917fa305c5a68d9d08611f263e48d5717d52cae59583a9192933ce1d38c28994f13f47f34ca186b630ea63ec6230c1d31c641f8e43110d113e27484d709ca137c1ab835b02160484227878898bf0d641ad8fde8d9b) (q (ReplayFast.packedGroup 6 0x4c0208591064f12dc184c3091655057e09b849309d2135c00980410b222d941ab835b1c8604dc06c84e909ae004c0208591095e0f5c0af88810ec638e440f415f892615dc315815f10d6117437287271f01057e24985d506b20d6c200847d191e1b941d387270bdd04de020835706b604dc721888704e61efc06c801310fe06540af888f1a92100437486df1a0a1e4a184c17d1941057e020801310fe09cc3df819506ae0d6c09b8e43110e036424f815f112e21d431883e509761bdc38d8793037306fc31882f11a0106562388877106504de09b8321102904de020883f04e61efc06c8137093e21dc44b84710c62057c43a83e509761bfc35e832882bf010413987bf01b2127c44b854d101a1db415b8814826f010441f82730f7e004c43f80d9111e06e444b847b111e18cc0af880d026e14ec1eb8874826f04dc19381950c421abc184822b1029057e2a6887505c2057c359835103761db20dcc041111e20fc06c801310fe11cc0dc86f30d563844415432985c232b20dcc6fd03721e4a193c35906b6173c2eb8517111d0b6e24c849510fd09ce0a684e909ae004c020859101b20064005809f04e61d743b68577165509ce04b8af684e331ac63683a518f5041e26b84e50a6d0106020835b198e09c408340678c72019a083c0130f62002c274801d09ae165c0834271803a004c1ad8041198e002c080827109d2135c6ab42718082317c0988b5d01b2004c43d875d0c6224cc1938818808309c402083fb1c4d056e1ac835b191a10745bb404184e609c4009801900160d5c1ac8da102b6132c0d0809f07b201043d887af0e8611ec1cb83e719110106009848300821d74434809707ce2c7a020c3230906036427484d709ca137c1f182db0f1201043c242db8c660bc4381415b81b2056c319854d065211c41388da104e6004c274801900160d642a1809f15a2182c732909b05b61ebc3a1879b07ce02c457c42db86060064272823701b218cc2a684e909be06c419183e305b616ec35d8fd105ae0bbc6ff87c320421d1a0adc47104e23684139815b0f3a0f5c400845d0dde19cc6eb87d682b711c41388da104e603640ad842f07ae1ebc29d86330a91056e194847104e209cc09b80d90c6606c419183d707c6107c435845d0a7602cc37785490cce19cc35e859d02b6113c7e8441f8c66352437786bd06a50f8e19181b101b218cc09b835706b6390c41d83510d7619c4358815b08ba03c43c2432988e209c46d0827300261ec41eb886908ba1bbc3398dd70fd1043606c801306ae0d6c086407d80fa2c6a16dc3230bae0d6c33886b11a9a116c076841f18e909ce009887904e2036413983fb06ba217a139c7f107ae21b41ab83591b421ed41948ed9092a026c5689053161a15ec40f427181b209c444588150c621d8c1f881bd09861bfc35e902084e309cc13842b787e206f47ae80990df219446e74273802611d46a986f30dca1174139854d056e200c5e487e8856f036438787391a6a0b8419087de84e7036400988690e1e14541708f2306421f9a138c27107c2036431984e909ae139426f876704e62be43fa427181b218cc009887b08f613a426b84e509be2eec438845d0dde1af43fa90210ecd04ae2008b58821b168c2d282da81b31da440a80d911260fc4009887d090e06f425e86f90ca202646e788090a9a25d443940d9802621f41ae827110c901f620d8b2280830d641ad8e588027004c02088148027004c086807d056e224a03ec01301b221cc03e83e11775036600987690872224c1f5807d996a3c92020cfbb0027036402083e1087204ac244873f0df206f4328801307ee010c40a878500b2114a009c7810a161dc421c835706b601f472180410026002c03784df07fa153410284d70016049e667822280830d5c1c6804081b301f4021835706b611240858f8d0b3a016421c812b0372049c2ba8cb519ad010621c835700fa0d641ad9047021a0f8c721812b0c620364009800b00de122456086f30f021d5442f882f10aa1b3c32486a90572379c02044899e623d7439f407d887204ac03e810d01b222041ac804309122eec43583e5055d122627284df09ae13a43c481b907c23cc437c86511c4e0f8402c83f7102a1d7c4358453813236aa21cc10d056f129c00e800b06b6360c7f6412b80fa0434442878f06ae0d6c721883905c6043c06c888b0ece06d4095865d09fa04b2095c76704e61a94320812b056e04dc1368ad9109d0abe1cb8c8684eb12b421c423d8c6212fa095c7b90ece04d41398640824f06e41ad80431a7610c402c80ed08e2049c6b386fc81b3128424b407d80fa002c00e80ff06b634ec06c843280fb01f40868779196a04ac1f08da110460fc43a7412b821a12b45d6811106b618c40dc8ee51e5215d47a7407d996a01f4095878f047a3d2440a423d87e21cfa095c12b1b060432095cfef00fa043425684a709421dbc3c7878d0c6204ac40a41c787ee2eea095c339159901f6086801d00160bac088881500fa12b425380ff1db234ec095860901de0ce45b5412b808601643dc8e470c62370203ec04300b22054175835b086210cc2ba807d01da04ac32f86a1065a0aba086c10d102906561ab835b0b46114a086c10d105622643c982eb091213a426b859306b618cc0e381b7065a1efc1a88edb0d7603b437d843908e2) (ReplayFast.packedGroup 6 0x76a104c07903aa074c6a2813303b7076c3f0419b838e02bc0ea81d10c82066c35986991ec20d3430d863305ae0964167885104561fda0f6c1d503a601e46a28326824b0a4c5a1407980f2073c0e98ae91231027e756834c80f307540e987fb00f20c9419b8313027e1e6203cc0790ff6094c04f84eb09b21f642c981ed1839027e16b81cf03a20bd43ee87d90ee6043c19888f3036e027c10486b705261984092822284a73b0c03c4209839e2e520f6c1d5039e311a0f0c1d503a20bd4167409f83aa2fea03cc7c100f213ac0e784d909ce074427087fb0fc20c943178bd9172a08241a786bb0d66027c0db8f88813f071c0ea81d103a62f645f28bfb03da095412983050fba397c0cd859d1f7101e603c87d307ae20f40ea81d3062604fc3de81c703da07445ec832f105101e60ea81d3062604fc03c809f06621e7a04fc33700f3071c04f807903da1f0204fc3d70fb901e60e881cf170607545ef81d317ae0c4c09f83150b9e007418187c10fde1e6416e8485036241ac04f8dc900520a540f0807887af07540e881d3062a0c4c311864486b70044004806c86b302740ed4357865a203a13bce571b9209da191c75106461d02194c1d503a63bfa192c3250fc10c9e193879906461f82193c32106661e9216dc757012e1eb213bc761003a1d420e3c1c704e707440e9872884231b746a4420d826a06bc10641c7838e09dc3a581bb0422363440242118faa1d2c04c903b04ee084416d82730c162bd4184c01709ce0fe41ce882684e71f5481d827285b71d2c81d82770faa073c0e9880b15d2297412180b107f21ffa13bd03b04ee0b6c40283f10e950b6e1088ae90c1636d213bc7d504e7073c0e983b684d70fcc75941578526055a108c1c70faa07be81d81db839e074c71641c78faa0cb43fe41b995d20eda00ec14b003906562a3826a831316bc17b415f8bf2185c2fb415986c61b3c36d83cb0c3e3c9a095c2770635048e2c58ee0820f14a436540d98a9e40aa052c5ab0a11027e3178ecb069d01ee03d83af074230aa03dcc25074a30c2021cc47183900760ea81d30bd20c6a005c123156d0006021800b0b7a13a400e800104fe2ff2021c00b00f60bd4697804280fb18d470f407b96da002a020c5a70255006604a822b15c5004e31286108017010406c801309d2007426b800b06b20d6c052807b07c200642c8809f00fa36cc24f88530aee0e84139841d02022de203ec0a500f613a426b8013003216440ca809f00fa0f846cf84b4813f004c0528019032a13a426b859100f60f845dd804106b20d6c0ac8db3095e01f61d0807c803301ec1f08bbb014a010400984e9003213941ac835b013e041c0ac8db30962299c0af817d046a150c2aa8e651941057e1f08e4682b3213c1f28844820f027c03d80a5002613a41ac835b020e0ecc0ac83a31622399420d8b1882b301ec1f08da11db1041e1d0807a813f041c03d83e10032002c1ac83b302b2368404f815b87422c520acc07b07c22eec248815907ca1d620acc07b07c22eec24b8107014a0104009801d09ae002c427830902b601f470e8210820f0294238848708f6057c24b888a80f7029403d84d709d2004c2cb835906b6309c1ac841b185901f61ac835b191a106c64c407b8032002c0ac807b16ba127c04f81b880f705641eb80a501b2004c27484d700fa16440c48577020e01ea0dcc4d709ca14dc0ed4189911e0e5c43a407d80820564052801309d20d5c0c484ab038e076c0dc8e65072e1ed43f8809b00fa0fec5858840838f12ac76c41b987ae12ac3d780a5002613a41ab81db1cca1f9c04d807d07f62c2c42a41898032002c6ba809f03dd057e0528041002611c423d8495032a062424b884b06821ed20acc0a50026056423887ab092e06520acc0a5008203641ac835b037236cc427863102be331c62f87a702620ea40ac80f71021057e06c804106b60d640dc8db3014a004c27484d70b22214c2bb815e837301040e381b90f0a0e5c2af41b981b2071c184863109761bdc38d80a505b606e41cb8aad0a2906e606c80a506ae0d6c41a8e4303722202184c88b072e21c20e3c1c71c4d0b6e06c84fd057109ce1ac835b191e0e8464d41ef86b2209a03ec35b00f9065616d8493032a1efa09bc6230c21029606c863300260d6c1ac8041108e36cc43c87e9014a1ec409a8483066607bc3ae40a580261fa4052887f06b60d6402088471b6621e400c84e50682299c11a854d10d20e5c009835918260cb440c410d826a120c199906c814b004c05283d710d21d741f380b114ba2052052c0130082211c2f6835b06b236cc25784e909ae004c2f6859106b60d6402088471b6621e424090330611010609b85f3026e029400982730f620c9c24f88790902043406c862b0baa010481988190bde1cb438d85c105d61e1a193c0a5002609cc06c81370c5613a426b80410b2240cc43d848d0f620c2424685d506b20c9c1948d3f03020c9463743298bde330c3974327891a0e841d384231ef90c2626b84e506b232641d385371955057e1938b64814b029409b849301b215dc13984e909ae004c020859102be0c245b2415f892618ac21787a305c23e4c7c040a5826e124c27484d7002601042c88b6502be04dc06c857709d2135c00980410b2200640058329093e02945954329826e03642bb84e909ae))) (q (ReplayFast.packedGroup 6 0xf84010875b202e0f943b240218eae00441f080790036005c2738009082a0e741f287651b4217943a08fd902021d8439e80f1092a0e8c1cb860b16ed006603c831d038e08ac68383528023071c04f80af003200840088079063a06ac04e87990c6a370a04ec1bd00f20c740e3809d031e02546e781b98ca21ae434941ab80f20c7443787f3109a00742978888831f1f8400e87ee813f006401080110e821d943a8801d0ec2027623c8079063a35f200cc0190042004403c831d038e1d043ab87650e9206cc099822b1bbe1a6434b86fb0d5a361430b84c28033008400881c7003221bc3f987b7045606bc04a8ddf1b76373a00cc0170042002404e8303038e00640c7879f013e1f6404a87cc8033071c0e987ad00321f920c7c18f0f32006c00480ff0ee603bc5a6418f838e08ac04c87cc8043004403c831d00423e743b2402180f2071c0108139112a21bc1a0884d0fe608ac6d38ddf072a1a5c59086ad1b4a2222010c18f004201e418e819b891a35f2010c079063a071c0e781d110de18bc6d88f610d761acc32986d50d2a1afc2928d510042082c0e881d5106e3c544418363038e14ec0e287d1194e078434488910c8e3a3402d8820831f01e418e81c7027221bc3178f610d761acc32986950d7e407c02c87d102af073c0e88222827301e418e8f9c802306e409c81d3039e004400b8009013a055c12187991b521d220abc011002e002404e807903aa139c0e9852d0c02182c1ce84cb0bca06ac0ce831b02ae071c0c787410eae2b543a8418f80f20c740e381d301322b9c11588430a5e21220abc1c70e921e643f780af031d00460088156831f066c106401187f600440e781d100123fa20abc1c7031e02bc1ad8079063a07540e7801703a6002404e81db0f2a1f2c3e081af012a032c325864d0d2a19ac6ef822b0f8e40a409887c515a6055c57541db839e0744658418f86b6073c0e88cb10e8904e60dc81390e9a063c409874d0f3e0044004806f0eee017c7ec8ba6831f1e7c41483fb031e076c2b5862b00f20c740e380971b61076e1fd907a831f20a427584d90b32131c24d80970646207209cc4eb0022136427081390b2616640c783fb098e10a47cf837d0719063e09c857500f2075400884e103a600241bc818f098e13342388347033a01bc560831b10ce1dfc2e78f46831f13647ec84e7002e0e742758599039e063c24d81db15ae073c0e881d3076e0c2455782230f81076e0ed83098022002403741db80f214b418e81cf03a2088c65887d30f2a1f3c0d88e32831f3f64184413983aa00440e784e103b6063c1fd8fd906f22ce409c83810ea6219c3d48499012e2b7209cc1cf03aa076c00884e1031e0fec1bc8b391fb204e41c0875310ae219c3d4857d159d04e60ea81cf08e2004427083791672002403c831d038e13ac00d84370936104c1928e0d015e01bc09c838310ba1ea4416877f026a06bc33b4325838e1d043ab876b0ec229ac13741b9839e074c81d83251b0606e2192c7490fca0c946c187fa864b071c03c831d0c5e36c47b086bb0d6a1b543828de71bca1fbc1d683ab003a0c943f0454580aa312a295c0971a05023e047852b046914be05881bb0132370c1cb85298196186c412864a8a2f39f41cf85270c2514562c4850d8b0611f214bcbbf052e2e8a285c0bb003d13fe29a853309fb10e42e244ed888e38342d8827e89d3154c272c6270b8d137e058811100be05642bf44d7893613240cf8e1a899f13fc80242118422010225fc2e91d4a3982000c001211512f600090988963000483f44ab80022f2a24fc0011c15125e00086ec892300042a5448980024102242c0010bc111f60009056828b00040a2445d800236b222dc0012001114e00090228277000409d444f8002406221cc0012035034e00080d2885f00042a244238002395220fc00119e1072e00081ca883700046fd4401800235721f1c0011a8508b6000822c831b00040c640a78002029a1ecc00119910f5e0008cca803f000400f4385800213b21acc56d08c2104a1abd0691721040e0818346865706dc5c5432783760d52137c48104dd0c963178e56851f0c741474323866e41aa18fc5dd1af504ae0a1812a860b150c83842dd837e228a167c21b1afd0ad61fc903c84b316a48064255800209440e38d5884a70cac2fa4161836e0582104c2eb1a3501961c2806483df0b8c66040f385be03ca0f6c2eb0d4d027e0e3880f04561f6203cc1c703a607b40f7807904562f9203cc1ed013e01e412982090fe61d240de83f11b19094e03c809f09ce005c1ce8b2103da1f943f78397182507be0ea81d300f235143f081ef03db07b4190831f0fb108261fc8da083db07540e980791a8a0d5c3f0412595c608e4569409f813e07543cf81d300f235143d281ed03b604940e3822b0f3104960ea81cf03a62fbc0928b8883b7006c00480fe813f027c0ea81d300f2351400b80090e920c8c1ac419b83aa074410487dd1e2a095204fc1ed002e00240cd809d03b6094c04f87dd0413043c3b9409f841204cc0cd81c703da06bc05781d5002e0744004809d0fba025c57f8ae1056a027a104c01700120274129419b83da06bc0ea81d300f2351400b81d100123c5404e82090336076c12982558fd604443b94253835e071c05781cf03a60254120868e83b701e40ea81d31a8a) (q (ReplayFast.packedGroup 6 0x3b0c274444f8aae113c2ac44e99ca212ac27485db0961139629a85330b3e1912227c53f09ca113c30380788f0f0bc47bc478584421e0e61982248e8f07443a3469f8d3e18a23c0c5350ef517ae2f589f08eff245450689f3141607b44f1477d887240423bdc43909fa1de62fd86288eef0c3413e4775811a0e6a3b9ccb304011dc64f6856b1e3a24423b7cf9b13d905660a081588edb1184257465d84b2162c80886230b56100430745eb866e2552094c9f502510566314813f0bd504b6088812d02b219723b5c331065e25a21a9cdc706a50d3e319834e8ed30d5c4f347678cea14223b2cfc91f2e0f8a3b1cf25141511b61c48ab086df0db41b7846c8ec3068c04883d88ebf0cb419a89768ebb11d4247894a85df1234177459189de16423adc321066625b20c4c1890b891d66839845d09de171a3abc27f1e051d562478487128d1d4e4e684831299085e10b8ab285df12644a642e585ca0bbc2b547518b6a1422366c4b30d9a12ba33ccafd173e08ec5f6415589f6055433c423f94ee2b7c11f8245171d1d3e1b7801e848f300c5c9824718191d3678b85528e973c5433f8e0c8e9323f4174890c84972bb4606824b18050d661ac84368e8f07ec1244445888a2d1a3a2cc3f048e2e6239ac735126e0b844974743972608e45f14741972e08e45f341259c5a0494122823f170d1cfe7fa856a849314cc29a80a70d61018e0318b9515de092460d411f8b5a047a39ec4b11e2d17860c085e08e6f14d422e473585be0bc4539472f840a424c2a4472d9fc60bea393c5b905f50bce17982e3116d1c8633a82d08e3f229c02f89428bcf231402f89ae8bc7178c2f34715a05640c421b43a5874a324a2a5c2210096152c11047139abe171c2d782048e2317a438f45eb8a3617aa27fc00909fd036627780d90b3119ce0ba86728e1f40ac70c42518a7a0942324c00d0c911c0e2a2837c8dff10e417d46fd857e146a37ac3d503511bb63768390846308c4119800509a6333a377cddb09aa3b4a376cf071ab51ba666980ff03b61b7600a80be8db7188c18682d48d8f34a481c46038c0618a2361c1a11eea136c81c46c18a6614d430086b18cea18a2357c623061a0b42101c04f0405116e006845a8d5b0bdc79a46ab83d603ca354cd29040501c667480708d4f188c7b486a08d4b405417d46a18a3a178c1c2445b8006116a34fcde90b6a0e121abc35716b51a6e0fb83848d2f297c04f8a5a8d270e441c983f71ab51a3e1fd85568d1312c427245e78bce0e1233dc4cf1a1519de01d8f0e8ceb16dc2d9838488db12140a2846c84a3124478b41c784a2071c2e18149096119ce75780a1023e0202293c5270c51199e2e186288cbf3f34132465b8a420e12324c015023d1786305834a876b38ac0b881650bc1022e0458cee80cb1804314405580aa0ed2011c02300c9191e29b85d90709191621c85c68c7f026c04c88ac8c733cd42a946219fe6315230dc6110c46142405345f98a36426c29b45f78a0a2cba2facde1059217ce28d83848be3356c1c8445b801e116a0c3c1a50342061a2f7c17702d606a22f2c3350666261a2f0c11f0351175e2778fa88bab13bc2cf85368b4f315c1558b5e8b4300cc787459f8a6a0364273c5fb09cd15fe39d806e8afb0aec73f455f85462efa2aacf050631153679a85568a97345422b85499a520812276c0810141139e694838489bf172c2e684ef087111e606f801e86af11e41ab44cb853e0a8c5cf44c391be0b844744467890a119a23cc2ab180111de57a8b9704762f9a222c2ab18f110466f0827e87e72e645a6829317f90f963918d911a19050e0a1801e876b11146fa43ad96122f4456243a387e601f21c1c3211f390d6e780831486a33cc467a900e852f2d5414b8b36865718a42a283d281d703ac2b88eb686531c2c01886c506bd0c967248115082503e621280f90cb60d7a191c2ab1b010c265cf821515750c0e0d4813b19a50b6e1c5844c842f085c6df4277a0623c62129c16319a5090e2a28378841b1484119808f1b21082e0be80a283c31b2c2698d0e83b7000c70341cf806a1b0a0e2c2e505ce24020dfc03501fd06ae00a8412833706fc2d184be80231be43288010831f000c7504161945212345164157882215942ec8610827306d426f4121891a33e208bc5a716b1043e0028736820318bc24c809702c1027e2468cf6813b23ec03a407189da045c2244017891a120453240098012150400e801700e200242a081cf03a232c42ab83e107f204e43e840218a8200761fb855680370fc40cd4019821e0caa00bc0090a82055c2ab83f7061100460de80ca8013002400c801107c2005c273839d207602746d08ae915a1002600c8021003a004400d80091fb20f9c16d878301fe03bc565402180320084008409d87ce0fc4437401d80320074008402187ce1eb200ec3e7102d006604e80210ed61d5c00883e1003206fc6cf876480331d2431780190ea2007419487610c4a027c238847711ba1d9204fc62f00f20c741a986b50e0a394c13b409d8e8206c404e874100421dac31781c70eae02cc0088079063a005c273839d07ca1d9439e809f0eb6126c3b0826f026a1bac37786d30ce61af433383b502420d4204fcfd908e21d043b5841501e212d41d1801d0a5a094c3a8409d8eae00441f083e5098e1d92010c7570022) (ReplayFast.packedGroup 6 0x70c0df86dd19a5217e2ff885090bb0874036485b80a239fa42cc43110a6104a42bc75b05f501466b7805086ef3eac05c80bd06ed0146028867f09a22f0a412c56b1eda209217fc6b105fd21563dc8f2b1dcd214e7ed843a90a31ac417d47b18f620bea25dc4310e462052008c0110975213e8018c168b8318c42e0484d887610c40708d16909737bc5dc48499bf20a3c52448479b1e1332422cd6f1d721b22192c4dd1a1a0c92421c22305ea39fa420c0bb040920fe6de8b98907b0aec74042639e4a296a116ccb305823dfa028cd6f0cfe08b40288262907700f46f9483983e6088a41bc1a50342060a41ac2230601095612a826690672e6c10a8ab89063022475d482f8e620b52285c4fd05f50dc61b88e0c816f02dc285482d809e0f72141c0e305051d4e3ae8752905705cc0b381a890533c5440b8682904b298c809892c9047001473848218bfe15b48484315862a31da23dc47b0421207e24a849312a1105e20b8aa4884311d452c44178842105a18ac42118f10c4e6e988a5062a0c4c2b68f38903b005c5364469828211a240dc6230c4e1a7a40cc48708f6299240bc8a51ba61c8a390c43719d20a3a146c72117aa0a34628481580862054183c291060d2056627828d17a50ea656d83a91789204e2678384902305dc0b58cb31019203e0b784ec901b05dc0b5908c901320242ac480b82fe34f22deca0511c62a1c2de8a7a901337ac1fe480792f20b844c0480591a2025c4b248038c4241ba400c56b05c228e23ffc3d50485021e2a281a9010e007a3fec0df1de51fee49d82e9124d18fe31f8b008ff30fbc57a4689801214f429f86888fef0cc44ea46738142003433943538c5e0d4a3facf8f12291e4e59687930ad5176e1c48a9886170c2c2ed47f3844a00923f8c5411b450fb61f783ed11851d860d3876085c7253c1718940830b068422981848fd340ac2fd84cf0f651f9e3f482e70fcd1fbe2ef83428fd738bc6e98f368fd315ac17889288fcf0ba449e47e58c16364a2c7c5870b1e0e120ffc437088607fa206d03108191f861e880be8fbf33cc61f47dd8e2212ca3edc543067d1f667e1907511851f566998de31a39026e04d8099115d1dce69487728e871d0c60142e58cfe0b922dec0b114b9015602a83de8a2732dc3ea87d9183906566ad867b0329002e604800b16990dd64958c0686df19d416942e5962e0dd477b850305a50b6604d8099114d0a9e45c83f11359085e1d38c9083ff10dc21d84411e2507f61b78d30838b0a9c629402583fa17346f681ff0b7a07141bf85cb0b5e085c4cc8abf1766144c6ec8024842f172c2d781ff18120b9c16c405d9222017446441ff83fe17320e2c1c503fb0b9460441c5981207f40e281ff9bda085a0e2c1c503fe23f43ed88b483ff3cd468a82e7207e0b620fec7dd1811046e82f81fd0e3207fc08d90348fbb173417247db80be2ada2d3c5a7175d1f661508b948faf038c14047d5996e300a2f2c3e5011e374a0a1c315062e08bc0a1430b86620cbc4c1415b82b61efa120ccf9142508fe120823e852f0af418581a8851f0a3c14b415982b2060a19bc5e5142a0cdc4af475b8bf61ac2242c1a30eb511be0bc816d035105160a2846e88d7121423547d382ea05a40d447cf85da1cfa087c4d11ac5039e7c28b3081c7038c07340f9968e307407c8bfa80db01b4087430383a20b0418147cd83120c023e5c5af0b890b6616c88fe8f93148c1cc40db81b604123e3c07d149d1e1e5a68c4105562e62176c2ed17262d141558c0e854b0a943c3479d9dea0b423c3c29317f51d266de8b948d0f24d452480ef12f9149e83b843a8a47148c29344cb8e72296a176c4cb16620a845a941c58f3a07141764323972e30d41918b4a84c30524343826085cb0b943c387488d5340fc3544445888a2e523e2c0e1037d1cc606f87308f8740fc17b47c18b5e146a3dfcaf5184a0eac61847bda09a3ae20a7cb27029e2dfa3ddc6f11875119e6b78d1d0d91105e20b8ca28813102423347b99882108461e47b780ca04923d5c3811905072e0e582688eef03e45c8476b887610dc24d8412848b2e6457b8245182d0ef62e1851b0921043e03a87ab07ee043c7fe8af71d760ef461f475b833e060a297c3e70a5d04e61f48138800309cc00044bd84e612f224fc49f12b11b0e196876a893f0cb43ad42518a7e094212ec25d0d8503e601780f8867f396c24f424f867e093a116c273045915be2b787768f6b01ac0348009003d1ece29a853300120e12067c51f019d1ec67c58e0c8f5f372450c47ad96622d0411d8aca8f57043c784810f0aae15047e38b1c8f1f1e3c24989888f5338ec3c789848f4f0a941538b628e8b1d1460b406d80663a8403647a5886e10ec25184128f4730fc1de8af68e430a9c1488baa85db0bb449242cd8e420744166415b875e056a1d8c3b1180d1e8600682008f3f274c178890a8f3b07144cd479b85d20b9c49d479385ce24da1d8c3b118191e465818fd5176631640148a7c81cf039c0d44147802a051c76e478f892a126454a478d93de04ba1d9cbf3164e0ecc64e43d787ae112a3c4cebb104d13a624684e88e7b12ac2a9853d0e790d661ac843a8bb725bc19b8a5281cb039484a44e98c5a34dc7be415b8766056a272cf651e21100629a8401014e37a2227c44f1d8613a4272878489d3))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac10e820706fe00240a3907307ae1cdc12c84ef03be101c2778e1d07e5101e22e85831dbd0966773825883bf2e643d38dd903bd09661bf825887af204c00b837f040e087410f841504b10ca600a840707ad09665cc83290f4d051e08a8813002e0874004838b0a9e1d440a38fdc80e338340384147a02a16b4277902b0be5050e2108124822b0454409801700d221c41c6413b814605dc27641159026005c10e811502760e2c12c88748277045400b838b10260874004854f05f614d4299876704910456409811505ea0fec76f801707c2087c03582d707ee04ec7548ee102863aa43c583450696051c3398ffc82873aa424388011dce3aa44118d251d76385c20b413b87ee153c409811505ea0fec00b821f00d601a410e820706fe002443980091dc21c9c09d834b1e06148425d8357028512ee1da84531ee9050e0a684150eed04ee20a800902860b1439086dd0276007c18b86491f9a196c40781250e910b1620a8878822b0fec76f801707c2204c10f806b043a081c29682d706fe153c1fb8e951c320b1408a84bb068a219c14a88550f6112ee2dd86290b9e15bc25d8f2b1a4a105c1ac44bb863a0d5c42a8a5f09d2296a08ace19040e105417d8345069621e408a80fb02fe1f6c4378858822b045415f835686b30a5443c42c59c320f8410f82d7058a0d64411876d1d763ff21acc0e71dce1ec2162ce190a9e087c10e8207082a0bec1ac84bb058a203c41744bb840e087410f8e1906b2105431484bb057a1ff4187880f024a20fa25dc41510f2213c42c904d0975213e105882f848a20fa1acc415022a0afc1478878822b18a41ac8115105d1ec63d889e6900333e452d47b194be0cd4131478b902a166c073475f9b2234c2393c73108210aa6199875e835706ac1cf40179026002400b87270726153c15487818a661e02154c0211d2a3b7c1548ea920291db675788008e4f1c9c29985350ef91c9e0108e9505520ef480a42a987221fac1be84f11d2d0a965a382a51729005e4098009002e14cc29a802107260e441fd854f0eda1c9c3d882230a6a333c00380031d8e0df426e850319c6197c140878b0b2e1bc420b8065109e0aa44f3478ba10e133a393c3910f161c9a3b6c3930a9e005c29a85330012217a393c69f0d2516de4f289d913d63dc44f0414384d202e40a1401790260dfc76f839307220fec2a783f71c32005c2db82230fd60bec2dc8683023a20e415d86290eda1c9c411880f1a62425c7118d91068a04947858815062a212a393cc3d06ae121a2dbc3911d2a204c27882190a6e333c001837d0b6e0bea00bc81307260fdc2a78391002e21f43f587270c5121f676f8e191d2a13c47638537199e10dc001837d0882146a00bc4151dbe3864409839307f63a54103837f001214741c284f104461fac43e843101d6100c00b829598822ff414a8b98802f005c43b487d90263a540048edf0a3a0e1427882230fd6188c20a8e1907260fec103837f05f63114341811d08563c4c0a6887b86ae1dda43cce831731203e0518039101d1dde7418777173d21de7418b9a900b01f4402481380da204a43ac54f014a1eca409c3010f9a21d412c85fb0b8613bc00483910a36204a43acedf0f9a13bc2cc83010f9a0024439ce950779083610687108e731ce44f642658e72236a101cd710406099233dc67b04d1164e2778edf0b25050e0a1865e85530aa42b548719dd6155a1f5c97112e60fac45546fd815e02cc46645b78dfa3c520a4c5b70291051e28f870907323aec2f481468eef3a0c3bb8b3090df083438882bf19d5210642083de8fbb1f741a3481d8cea0bea00bc01710392146313826690430f9c1f88a54903312c421c8148900300e408247f783ee0882063c1b5018d1fae34982228f53153c42847a7a0aa2f6a00bc01708ea29a23c7c6831f051d063fb899e85df0bbc3a089508eb31ea471d878e838b31740e2856a8e83123c4ea4737904639a41eb4487890e296c2498a6c890f121c2468a5e8e3310e42e5438f871e1c643f94091906e02422cfc5330b3d1976714829884e71c243f541cb84e6072a32dc32d140104f62da813c89c3147441044ab8c5e409212ec1a504b911e627084aa83ab075423c41d383a6196a2eac1d10ba917d63ac85588b3f07442cf43ad86fe0eb22f8c1d50be9094e0ce82528a2f021428b45a780f2197216fc7370ab1006616f801888ab169422a455f8be20892265c2990b362e82171c2e311e9007e07e80fb003d11ee04b88ce884314846918dca86a33a0c569432386461d0460a42e187060b841a843839032108452d42e188f60b8403e8a4314ca29841088a3a85c315ac49882e1070628da23dc80109950aa615488d886a327844f489e713d611ec4ef42b792220d444f642a994b60adc50e429b90de15aa14cc2a905320a6c2af8b3685370a7414d8b3e8553169c3d38bb505522cd2150cc0b07762bb20e2c1c516660a741508bb6838b2ccc0e28bb085470a8c2234299853e0a641508b6e8523300c607829117f10a8e1518b5305363072151c29d05462d1a437c2f11235111e6018c0f05522d12222c0e304f5039e2228e1301cd04f61b68446812304f4048427d8dfa09f2436cb0518d20eac63b486b906e0f7a061cab115c6030c5f345198a32304a434c0071579219e15f830d0c5121961c38c2e8dbb) (ReplayFast.packedGroup 6 0xf9c315896305e23ec4193405b915223dc0c883fb0a7a0bcc2a0895d0c4e0cac05183e7055e12744b4857700b6258468c8c9f033e175c225845f15a1016e45485390f2e016c4aa42af91ee06442a0895d11520f9c1fd896315ca0aba195c8f7098e0642179c8f7032215044ae86270f32259c29e853f04a20fec2e288a909622cec03b80fd06960f9c5b341918322259215cc3f506d2211a0c8c19104df01f411ec2e712a907b60c88964833701b4012419187e222a2085c56b13da277c4aa891113d639046b3823c816701d40124023804609bc46240238aa6066c461855907c2226c79886f30d9e0d9c0f688bd0322394429c85410a8622ec4598525016637941b08631117e11347068e3d021622dc0118455118107b60cd88c30c62064445f855907c2226c79786f70db222d42bd81ed01ea22dc34183ff084d008e45b82f30572008c6b4426f8336064445f800908f2154c29e849715f61cf416b88b5118e22f47b388c28337064445f80091f46154c45c853f0a7a066c462849706b9066e2a985391ca23cb482e88b30ab20fe445d8fa3032222fc0cd88c704de0eec460426f8c560f841cb84811bce174c36886d50e021b9c2d28d9504de116445b8131114e0ffc72181c106550eee45c84d706b9066e45c80090785064600483bb03363e8c2a988b903220f0e069835d86ba22f20cdc3bb118a15641f088c30336231c2a98d610a8222cc6c488bb0de61b3c6f28395072e230459088a7091e3cf445a419b87762314461819b11690eee2ac83e106be231c1dd88c3116a130444d43bb86be231c6b088b30aa6150445d855907c23e8c45c83630a4a1b5c35e88b511e6226a1afc0090e79064629c88c70ab20eec1af8191114d0eee4628541117614e41f086fb0dc21b547a188b907f63df4461435f918a168c31587010ba6230445a819b1fd6230a0c8c8c50a8622cc2a088bb03220ba445a41918ab20f840c886bb0df61b546e6852511860d8c7d188b8807f1a0c22588511cfd00ae01f8085005500fe0368207212e3aec61083c313ee13e41fb850f0e0e18dc34e803f1fc200ae57b8ffd0f4600ac1dd851f187a144484b8ebb1dfa30dc61089f709f20f0c036820707ee143c383870b0c6e1b1434e835f007e107403780351699144628f806d040e001400a870d06fe0e2c00b8c210bae13e47fa85110e161b141af8415020a3b9a25ac49b0806135c26486231ea90d1e1a384b51b661c24388402980520772293ccbf0d920fdc1bb4503a0621a7c20944fb9cfe20b4102438198ce0e0442544f58a9e1002274c63f15ed12ee38a876a8487153c75780a307c20fe47018ced038235d46c1909502d63a5461d8243158616f2232ce951dbe074c394445d900a2bda203cad3042a2a62202ccb30bed0fce1c48aba82a724945278a53149a3b4452541518c520b0c2a4414f82a2054c0a7415196d62c140a88c7687cb3b9c5cc8b4d18820aac43c43d9810637da1d2cf23141504864f6812113e10ade15b856a86e74024773887883ff07fc21b843b06e6180a039c9fb00e507c627d81f086f73b9c804827286e7110428185690b750cfe10c8d10864b189430742db906630e443b408b80c6022c09242a9899e0dea139ccf915050236046839c842327e450289f3140e0844504427186ee21120e1c3731c1903f636180fc822b0cb4197895a82070ee41d240fd855217aa075c4650ee903a67258102810f005c04383251e5a183c306842b02fe129c00b874d0f9a0bec0e181db00421a0c6b085530dd201ac4314087802e1f342ac8325010e1cc4075874d1ca20bec15e834b02ca05fc0b881a9086203a43da82db01120f92074c0eb002e0c940438731069605c43a682fb057a05940d4800919ca0e442a2801f01121c92043c0170ab20c9407583fb07ee09c44298431002e1d3400482fb1d3209cc1a580fd02ca05c4043838b1c1a104c271839901d1021e7288f2d0722045422180871e0509ce00b874d06023cb419280eb07f60fdc1388431080609cc6cc87091e0509ce21887c5109a1faa138c42b02fe1f743848d9c81d703ac0efc0170ab103ae0ef83f3086233a415e82bf0ae203ac3e68853002e002413884f504460f8c03582db067e101a138c0171e5a0fcc21881df0e460fdc42682731c5e19dc39241df802e1d3417d87cd07e60fdc192801700123cb472883d903be339c01c816301420c5c787808512323c2c13841df802e1f34004832507ee0fcc17d8f2d1ca20f6427a843107fe0fec1f081df080a11f21ecc431043e213410c803d1e2a0b5408a8cbd21060f620efc81503bd0fce192845d0e621f341f98f170f9610421f9c2fb057a10ac3418c4504160fdc00b84bb037e128c1f9882a89770e441118ddb1d9213440b381730e0511763e68207064a082c21583f7082a005c1bf874d1ca20bec417821f1bb608641c884d10f1d0c9600b83250ab1101e68685e50e450f5e3b785b6864b005c21d8325095a028c18f83f71ca21f243924325886e10ec1fd8415064a12cc203818f002e1d341fb82fb060239441eb811d05b6203409d803b1071101e00b87a287e7312439243d7840e0fdc1bf8d0d022a087c1ab8878864b005c21d8527094609de051872484b309dc7ac841283bf39143b841478d2620d208ac3911a1a1a4c1928f82802f04544098017043e)) (q (ReplayFast.packedGroup 6 0xa6e14d82e905ce248210bc21719490a0e3fd879b05e215aa12ec3250aa5096616e80ca845f0ca43a7402f98ca31840178b60841b27fc43d415d844201b2060c197018205720c4c3fd0a82154c08585dd0bfe421c2188189109a1f1406b410b87fa15041f080090c1e184429980a309421a7c138860f0a661ac439385a70216333c6ed80070a0610da085c143102a1dfc1c4810a83130ff40048431026e18442e280a70ada21641b882fa80ab069c02a4159869603f460b4145893e188207fc9f70e6903ee1658282803713c401581890a6a13bc07d80ff00ee17340a2831d02fe3fd43dc88f1152e006c54941458b9a144c39f40ff81ae00d41fd80ff038235d40b380350afd03fe2e68e4d069603f440140fb89e200ac27785cd0a6a03ec6768e5d028903ee278802b01ae062401a84ef0b9a14d42a784d909aa134407f80fb00da0884025801f00de0fdc1c5825d19ca05c40bf834508620abc11781f31c1a05641068258845f248c102822f0d090abe2728c08852b035c01a806d0442012c037837f040e0b1212ec0d7006a01b4110804b00de0dfc20a80d700da081c289887881ff13c401584ef0b9a14d407f814581fa1884289856a81ff13c401580d7031200d429a84ef09b20d2407f81db1dae1f1442988690d9a0fdc2f48ebb0289070e07e8620831313c401584ef029d056611082c9058e18a43578344829f17343e7402b8a6a13c427782d7002e06240a7802b02b20d5c12e41598056062400b84ef09e2153c29a807502b21c34784821d029e3c5443482d709aa0f8425d87a50696091422e402b8312005c268854f00ea08740a781591e2a39ec4348cdb037e393c023826900560f7a0acc14f0312005c29a854f09e213bc26c84d509a6056466d800d001e011c026818f08b63a240ed8e23082a09a41ef8cbb073e1c4420d8171024a3c2c3c5838082b3053c0c484ef09e2153c00b84d909a205640d0870d1e12070c21d9089098a0ff41ef86a51cf5070e77383570ed2236404c8af682b3053c0c484ef09e214d400b82d703860a3c0ac825d87c23b9c3b48a4914be27dc19a869707f2337a0acc1c30312005c29a854f09de10dc0ac81ff831e3f820acc4d509a2305c5a780fd13ee05642208e7a8387053c27784f10a9e005c0c481c308763c6c21b84d106ae2bdc0ff89e3119227dc04b8cdf1cf6110c02d83d508dd07fe57b843b086e134412189f719be39ec22183f907aa405423781fe8387053c0c484ef09e214d400b805907c23b9c3b483571492236452f809913ee032466f865107f21be47be8a5a829f062400b84d5029e060e434827e829f062427784f10a9e14d400b8075043a136426a82bf057a1c3443486291e120a0418886db061e17a40929061029e06fc66d8e4f083609a40e1817310b1053e15e88690502087415f86290db6115c1f08183029e039c26282b6830721a414082bf0c520c440c180fd1f9d090e04c88d68313090c27781890486005c29a84f109de402412e8bf1188226c42bc89ae84bb2fc44cd4243802e0b5c27884ef07c2088c12182952012311417d874b07f2097214ac24309e2005c29a84ef0446365c56182fb0446081c15d82d718820a545cc88251d05097614a87c68487090c2788223040e005c29a84ef09aa405477087cb1b2e2b0c157834b068a04fc1f2859b02e23c0c659825d07690abe3c582451586278a121c4d509e2088c7578eb7014613bc121817b06ae0ae2121c0a3002e13bc1578ced048639cc6ba42af802e0ff40c780a31d5e13c4111854f09b20abc01c8f1f016e0c0c1ef42af89aa13c41118eaf1d6e005c16b853509de0f8414782af05e50c0e01c816f083e0c0c42d42f38876121c1bd42b989de13c4051820702f60dca157c4d51d5e028c00b82d709de0f8478d820b02d605dc12183fd05721e9480a82ae8573082c23884ef06f50abe3d282fb1c1a047437a40d7844e0092017c02f01ad053e0c5814f00b50a1e15c828684df04d46a3411fa07e047a134cced07f9016e02d88f683db18a467180a703ee40b202dc1ed00b609bc4b2423d8f02154a0f6c05b03d907be1fc8cd480b7016c347823d12b6016c2ab88a903de258402f81b707c20fe44ae812d816204b20f7c1ef12ce16b402d879911520abc4ad805f05e60f841fc895d06560c9c264819f0342402c1b0867f06ba192c367852504d10d7602d86bf04d309a44a9432b80b618a2193c2f307f21e6402d82af0b5a0c9c7c884d109ba17e423e43278b9e11c445482f307f2257405883e10b5a016c1ff903108c2258c1cb84590dd61b4c1e383611e9a10a480a42f380b616b42638f9f206218a46db85c508523aaa157c5ad0b960fec68c90151fca15447cf819f0cce138469c86a683df07bc4ad805b0d1d0a1e1fa83691bba0f720f7c1ef07de22a20f7c8a9032306d402f863305e238546c3405b80b6256c0c88967050e15042a188a912ba254c47b805f036a1ccc327864b0cc21b7c36781ef16ae14944ab8f4b12c10a1e02d828712b5064602d895b03220a1e143854112b90a1e1f488a8832306444b2805b12b614e42a08543115225744a980b111ee017c0da87330c961b3c14383c9079625841ca83612016067c266854f04ed064625c819111ed016e17988f7032215044ae854307f622a44a9805b12be405c7f289690936) (q (ReplayFast.packedGroup 6 0x1212139c62900aa002434f840d08e210e435883e1057e0f341e8906110561c3461d80ff158609ca15fca6f000600f415f886a80ab33f401d805502750f1629a85ff1cf2376c0c5426386ae098a1e1ceaf01463fac84a43bb9c621f5a170c06d05ae0092132c26505c10e8e0dd8a4084fb0c441a2827d17ea21221b5cb6b083a31ca099c0d909f9030648f80c105ce2872060c8d5123e06d41dd834d0d76194c1d180c1144e017c0998733019228bc04b896b0382398a099c3ef11a903061d188d501820a1c51783e711aa0e8c0608287145e02c41dd891f036a0d3451e896b0d76194c04b80ca81830e8c46a891f036a0eec1a686bb0ca619c435980c1026604d62388fe4826728f44b5852b11a9030648f8a31022223540da83e11b3e1334263896b034211c40608641026604d45118a330bd20f9c04b8a2f018a0dac55583db00b2133c38e43a3946a247c46a83a3144e18d40da83bb069a1aec37d8fa7004228ba1ddc3bb13b90f061418c0881e724e453a80f315250eee1968a1c87732a3c54943b58a92088a1d8c6150fde18321d7c6b10821072e0fb81ca86ef35841bb8d6a874329ec1f388e2873f30641dc8c1a83973dcc0e5439789e2005c11340bf9d1202fc06d438185e23f421bdc521056d0dde07483fc86e718d43f643719a5208921b3c9e713da122c239805b198e27aa0e8c4ef03a2159c2738656841f081c036820e86bb39fc3418d5a851700cc09d80a3026201546c183fc822b04544f1833312dd026e04d847b00b50a16142828a86931ef468e432b879a322a13dc8b907ce269a0d1c4ad094a2292071c1a3033e069c07182bd1a3e09ea0edc1db19b509be23f826e864b137419240558c4e0152194c5430d1d0c9e4218226864b1354204427d89c609f2190c4ef0eb50c6e2c5860c85b3065c49942c78a820ff214ecfbf04690a5616c805b012e22c2146c8190c8907b62c685cc839f18cc31a8a88831310543dd4145813a089209eccb10446263a098c0331e3d042e74a8edf0a6e074c28f885b1ade210206ecfe11c6a011c02485ee814b38dc02780530bdd01a605284a1027a01a42a7854115ca2c72034c0a5095a129c2ff860b0c0a01a429a810b0aad029606e8069027a14d42998009026205142ab81ed07fa03a409381891c46299c0e782c7031632f426e8ec71da6007c1118e49009a029417d41cf8a6a14cc00486010c0e1ac42854189827a01a40a2855703da14d42998009039e1b043ad8188839f04f40348131028a155c0f68535039e1fa41468188839f04f409881450a6a037429980090dfe073a146c6070fca213421887c5044507b609e8069026205142ab853507f2049c3c441cf8a6a14cc67183430a120b1a093c0050e1a049a098c13d026205162a783b282630374034813d0a6610542ab85d50262073c3d941318a66155c2ea821d0432081c69485050a0e07dc30085dd0bbe372c41e87b715861d244f181311416282423a828c81bb01a409e85350a6600240a280dd0a9e0a5431180a70c0217ec2ef81ed1b960a7411087b70e8e141c32e89131faa278a14ec535052a376c84342958a66002414a829d0b1e34a43c1429d852a3b1c21d429581ba153c2998009044234a43d9858f039f40c42184145801210e42e440dd827a0eca034c0170a6a14cc004829500d217ec2c78d290ab60572034c01700d2182c25685ff052a14cc00485350e320a7421b8ec7037e073c06e8ba1062e05142b5429d80d20a5400b842b0a6a156c0a742958042005c004839307221fcc2af854f0a0e1002034c0170a6a14cc004843b08623b1c14e82270442153c03482950e8e1c9c5d0872f20621a6a18cc1d906050a7680b85330a6a00243be80211fea23bc617413d814612b409e854f0a823a3c03d413d814612b429a853300121df409e843b10ae0c6a09ec13d0a66002429a877d014612b40c7829102f600e400f82c71e3e01bc26e8b2101ae0a7417d875b10b104f629980090a6a1df405184ad031e3abc00b831b052205ec01c801f101e0b1c78784dd0632299c7698321086204f43ad86488643005c7338ba10e7d0c6e05184ad031e3abc29a8533001210ec84384330b1e140c18cc0090bba2c8469484890fe50b1e004858f058d0a760b78081023a0bea148c0390142021473c87de85172fec60e828b18050a161488285053a313a0d7cc07035e0e841d88c050a3e175a038c071081d0c4632d831113e20c8452343118bda0cd4785430f9e2e17142d585a90aae394401581d286073d7c1f383f114210996410826485e711d424089d484e3006c1c941af980e0ebc60540fb83520c6407d862882970a642b540ef81de3dbc49f40ef81de2672098c9db07f2360c31f88cb00b606bc05783e10a5a280c2a785350a66052c5048131072a379436b865516f504c63f185dd0d6227cc24e81310c521a7c75f8439140e0ffc5068113078a24520a5c483078104c66c1805b026204d45948a0881d314cc29a80090a9e07b440d83771ade2884138852708ce07dc0a587d506821ecc305856901d10ba64718a7b07ce16f2165c18f101a028a163c22b0c2214da115c51d0c8d030e53c8a0511c6289c11580c284a7047442d4215842a388467041db83b6011c001825302de1cea162c1750ffe1f4a15fc69f05510ae635081d30be20c6a15bc01b0a6d) (ReplayFast.packedGroup 6 0x12b46f8401180aa01bc2568471005e360c01a80c113ce236452d80af01320fc431a801080ab01bc061817f095a0154289883b050900d60618055006a3b1c12480f2806b01bc061817d02fe12940178d83006a018c0a884e301be02dc119812481bf138c06180df00de05cc0178055057e299c13c829d1f6a089a0a8c17d095a3b4c5338eef0e4a050e53388231c45018e6c18ad9016e050c03140b793da27ac46489e113d20fc45284035806a01bc061817302fa05fc2568471005e015415f8d83016e054456c8cd9044e40740d39065024a27b446483f119f23cfc48841518d06166a05bc03500de030c256802f09c617642d88573016e299c4118234816f1a0c707403580de030c0b9817d02fe12b42528471005e015415f80091b06410c07081a309c6135456c82331bb6049411383d7006a02dc80e40f38b8e1cfa061c055057e113c03784a5005e00246c180f302a2030c19d85531ca22024118854115ca03a40ab87f305a600dc3b0415784361bb20a8c06f057e03cc02a84a5005e00242ff84f10a6639e45378c3300060014112854920c21ac42a78b1c81e701540a7406f80aa01bc0a78167005e03cc02a82bf02a218045378c3300060dc410287f282a301bc09bc4f11a1e062a079c06f005e059c0798a67068238940c540f380de27fc0b384f1005e01540048e7914de3bd4001800701e609d40a8828109c60dbc3898283026d05464ff905905060a82079c72319b20b4416685b30a3e03ca09bc055181103ce590841281d3248c6934073809a0892037c02f00aa0afc6c1807300de154c763855300d2155c2278221044e1d1c0258cdb071608142a4872f0042137428285dd09963d34491838304c901be77480130a9e05ec1d9402f8a8600bc0b3802f00aa01bc03982bf0aae0f8422789230012360c29a853300d2197c0f581f7014e0e143089031063a31846318c6508323c9407940738bbe3b8a037c02f00aa0afc70081f31a7a04dc1a0865e805f35ac15f806f00e6150c25684a500aa081c00485ed029a03a42ff909b089e008429a85330d3e19d4206815102ae1fdc3d98de1124600bc5d0820b0f21055e03780550bda0534763802e82a3356c33d40e980de0972039cd8307fa03a412e406f8c16358202ac179068201cc02a83471b06054430585350a66055c03285410a9e150c0378dcb06321efa0abc009103905460bc834100e601540a882d71b06154c77485410a8611c425284ad1f6e0edc18183d70482055c1ab417984ba01cc0a8818b0bfe11c402a834705ae00246c185350a6605e42ab82df1ad60bec0d58125028609e47db417980121ea20abc17913fd01ce02a815105ae0afc0048d83018614d429980691d5e0a2c039831d0c02055c2a7806f00f5055e2ab83af07c227fc131407381860afc0348eaf026e004c6a7851702ae338c61d80728517030c15f8017031e14cc29a805502a200246c184a50c1617fc67e83230aae17e434f86b105160ff429383b4864715042a785431f2a2194476832280ab015473c80c384ba2a742a9405581860afc1a380550aa63ba42a0835f894a2b9439240558012360c00b80690a9e0ff402a86c105f5030e15f821f02a2360c2ac85571ad639e4278801700d215045628ccf11da001461a8b4b1c46109453380c2868f13fc1af433b8bbe3dda162c2c5061f32cc11142c59e8a3f8c0d480890fc109264058c7c82a3054412e815102fe059e774855282a30afc6c18151002e3b1c0b3817102ca18040d482490e5a005c0d482491d8e0bd411183770d8d059e76382bf02ce088c15f801719b601a474442498092336a0b3c2bf02a2059c00482fb058207ec41580130491059e15f815105ea171409b85ad095a05cc0b38e891e8105467638017034e0afc6c1880f058a0b1c1fe80e90176336c111874702a21cbc2ff8cb8858b155c2a0883116390afe3e6819a84e70d5c15d82ec842f010c18041ab81ce1ce2017c923088e00ba0bcc1a3187501be2a7827d00dd04c61c9817902620eca0bcc1ab04e605e468c84af08be05fc28f82171876005c2e683c084e706ac037868f096d06ae28f82171dbe0e341a5851f0952128c3668ec506d206aa037c51f0a82150c1cc827308be01bc29b801709e20afc1cb838e857f005c2a18541042b0e341ae815c80df147c2a0839904e6117c7e3800d000a322c384853709e201bc2a0821508ee23b477d834a842b15041d68c4d0a7e150c10a88ed1df6126c15f8223044e081415d8346857f0804107827a842b2e5c60f8215156909ce28f827284fb147c305855704e7150464583b2842f13bc82741038206085a12ac0430b120024286413d8a66137a021c043027a1532021c04304aa170c28d84ef0012160c1f1877a84ab0954021413d808604f42a786670bf6095627785c30a3614da09ec13d00da010c3f9859f027a34242a784ef031e14dc28e82be827b39e4757818f0a9e010c09e80330b4209542a580171fc104f62a78223044e175428e86668087002483d854f0146063c7578273202a171400d85cd1dc21f2c18784fd05523f842088533158639e4021822306b6047c085880f04d209f2021c6a9041e04f44cd89b106ae0cec0bd8042857f089c35487f284e7005c2e6416982d20b1202ac3c50a6614d400485410c520fdc0c686290c22353c02a82731bb6)))) (q (q (ReplayFast.packedGroup 6 0x4ae01682d701a20484272889f05c239446e2829b015e01ec1f082cf02560c7404c813107f61f9c0dc8258826340243c9412b81a2048479682e105ae39446e28e2f03c2023c392412180f604fc06882e100aa153c16b878503f6002476f801b057104767fd856a80f704fc06880b7005a0b8416b805520e63c142ac81191b8a03dc2aa812b023a13c4753807a823b227c27280990ab20b5c113811d029e3a647fe411d913e002409884890ff21e4a03dcb1d174a01ea07bce25011e2c72068c02d124502de01680b705c201542a9859502ae386205bc02d05c20b5c00480550c4e150c2a084e51246165408c80d11d9a007c21682270e1a08542a780b681a3150c16b802d053601542ca8923113e1394068853d05c214e431380f70cb2344c3ce40f7815e088411381eb00b2096c34c865301ee0f8408dc099019103de2ac8a9103a20b7416880c501263bd2068c53d0a82150c016862700aa13942ca84a30f92175c3928f951e36196448c402d801203dc01684e305ae137a016c0f700120b5c01684db09bd00b607b800905ae17d402a85cd0036166400482d70bea03dc00d85cb0b5e188c170802d009629bc2ad80031f3100b616b80f7001217d42e585af0b9a105426f8521208a006c311811b00860b841038055029a12f441b8757000e03446678b4907520a7c016411b81ee0b8400482d702363b1c11385cb03da16ac2d4854b08a6000208dc2d70b9a0b5c02a82e101ee3b3408d80d91ad5046e2a5822681ef0b5c31c40f589363f92078c1ad05d63d5a06ec4392135035e07880f71249029607880f512dd021e02a80d880e31fd41d24063891a273201ac0d7006a010c00484790aa61cf429e8f17092201c47f0806307f6060425b40719c6e012409b40638086018c2a94035808618e404380431ac205cc1f0800905ae02941fd80d70066087c2a98f2d0e7a3c7c78b8251020639d470b80711f2a246401a812081af02940b98390814b035c1fe80a501ba35d471a40a58086021c6b080d707fa115c0bc8f17014a196411140a5814a3bb206bc0431bd502960528d751c6d021e0bc808702e60b1c0368390810f3abc051818f19da0fec1fc8d830c7a3fac7c380d71e2e420404340d7814633b41fd818f1f0e18f46c183f90786021e0b9876d15860ba45a7836a810b18cc1d140118022028a041c0a301060fdc1c58173010a005c0a3805506023d1417d8127044604744088f2d0aa63e541ad8f0306220e7a042c083031e0fdc0b986770076196419f8ccf0142021c268807f06fa0bec08e87d31051020e04283f7071605cc3f98d5b0236001403f8083014635c41ae8e7f0886336409d87d300aa035c689843b102d046e1c580a1192e0092042c3f7071600e404287f30142356c148807f010635c4113811a810b005c673817d02fe0214081417f807202820b9c17300860024128855282e73abc0c7804302fe0e2c1fb907d02e6171412a90670cb20df42a98d61064e1ab4341811d195242041658d9082ff063c1e981798086154a0b9c5230655059e3d9860c82af01a476f4151808e0f7a061ca290186239a039c0730289052624d87c8828710444338ef2826f011c3e94127988a20d2079c6070c1232bc02a80a281d334a410040c3815e0e8a037c00907c501560048055002201b4012873d0601004600886070bf6181402a800900de062c65e80c305ee0c0481f87c10b16071c2588e8902863ffc76a8e48818701540cd406f80aa01b4012821700ab004403786050c0e0154766813680ab01bc06180f300aa05bc01c806901b5015606180e9002201bc6c1804300d213bc303859709ca15942b3805481e7030c008806f0c0e18140d3880f030d030e008806f0c0e181465c80f30186189c133801100de1814303818b024e030a025c221044e012c2a441278ac2189c27785fb024e01a42cb8e89044240fc2a441278ac213bc2e180690b2d030e008806f0c0e18140798a6701d2360c09385650b0e158c0614127802201bc2fd86290a36181c302818b01e6299c76a8cbd01d213bc0048d83070a140411082231c920bec735858b198e030a079c01100de181c3028cbd031613bc2fd800901e503a6008806f09de181c2fd8605001203a40c58cbd024a03ce29080f30ace1a2c0e983210cea14040a48fc105a6005c09340f380de148400886070bf6002456c8421046e03cc3148423104503ce29084ef0c4e15840e581d281d303a40378039014201a441140e981d2299c008806f0c0e010c75780f300de14cc03480110c0a181c5b484ef0012360c19086750b2e3b3c2a785411fa615942b18035075a0e0c16d40f385f6248c3a140e9802201bc27785fb0012389444e852110322b642b381d303ee05247a840e397fe2e741498b5081bf17f431440c3987a305c4fe8366816f1d140bd8e4480df154c2a08011016e196406180b700de004406f84e5181a06bc1d38b0f1809037e0378227016e00cc78781cc818701bc34440b780de02dc110835f154e097c1db86270b960aba05bc06f06be00442798ecd0c4a189c0048aa71dea16040f48371044a000c0038ecf05a21c5c2a3828d01d101be05b806f195d02de1af806f8022018c23884a50c1239d42a18f950596299c2ac865901c60f8401a89190b6d018e2ac8b0f1ff1015601a83670e7200d65b982a4805f) (q (ReplayFast.packedGroup 6 0x28c14a8a9a82070c0460440df88e2123c3ae87550bba23d4081831b013e1e5430686130eca229c2ba80df127e0fc42ce82eb02663cc2081c5dd0f2a14cc29a88a7052a028c1f88c2f0a9e1df435882fd05c62bb2080c949096a252a06dc9d1096a272a040c62d05b2333203ccacb084a2bf201cc5ab02cd007e0be8d7502de058c0818cb302f601e40408039003e39a406d81d5033e015410e8291020205f407682d7006a0bec7a28595058a1a0c116881508d20fdc1ea84871592054a040c19f020605bc10e8291020202047f1803505f5040e0d18039025e3c7c0be810283470a44111819f820200d418041018eda068c148876d02f601e40b1816f033e06940cf8101052205bc7f18080833f05ec0b7817d0eda295c03c8163033d04063b6810105f50696187801e83470404180419f8836077c386410180863b042a885850b1a01ba06bc311182d028671884448077028c01d8f1f00aa333c73c84d51e5a3abc78780a100fe04040ba8f030eae035c0ccc02d181104067868100832f0c74717865a82030c44080405b865e0cb402d4195894e02d418d415f880a057a09bc137044d062e1838c46830f16ac2e541858b160c7a0c0c1b7070105fe27583248027004c30d41718b9a071208fc11f0c5100fe01f844882bf09843b941378002152a097c01703b5034620882c901a102967fd8aec813f027c4e980a5129e360c4eb890d118a06ec4ca853101320cd42558e330d76273c3298efb178e0f842f380c8814b26540a688c5013e274c1998095014a275c051812f138212540af83fb121a3d8c33686690cd61b7c37286b51ec2185c30c813707ce26e414389c9022209bc21f89cf06c205c209bc3330376125404a8f630cd61ad47b0866f0ca2027c4e98137163e032c4dc849d032e066414389cf087a27220afc12f1382125405289d7118a027c4e989af07de04dc4dc83f9185d04de04a8333013e274c29781131ada273c1ca89a5093a3642097c14d014602944eb88c5012a027c4e9890d01fa01d42f38a98814b23140dd84ab0d6a1c1434886bb012a0ccc29880a50932093c67f815f1a06174415583ef1779027e04f894f132a04dc46283f1132a027c4a7848f012a06cc0c080cb0c9a19ac0bf812e8303027c4a7819718fd04de19c856a813f060402a89d7026e00b404f4137826e275a0c0c3f1118905fe4868fa5129d05e602f89ac82e72bcc54c8af1080e3374668836482e3127415a4165868a01541a14157815e02c450f8a2114a905461c48aa8829735dc404414787620d2a0a2c1bb069a1aec32987330d7e286a09fc5430a7e15043d08fc68277147c13e8536826f0cc42b541339a821702098c6210b9a052a095c04d02a1047660480550c1601e4302813d00d2028c44f84e500ee0264151811c825301ec343412180aa2d3a01bc03703cd046e3f883028107020c1c8411984a6365a08bc16502e206a2089c1bb016214a46d7410198260e9c60d40fd894e3f92074c0e9041d035e14b87d680c70bcc03189d081a318a41868ef28173423c4ea8493137d02de1f682a6816b1a3c7f28d1907f635dc313853f033e02d47628eb508be112a05acd190382028c1fd8b1c80a30a640e1856a8083356c220835c8003150c0048d61047a010c00080410202136c29087c10e52080c05c8219069601dc07e8125122e2daa020c0510002150c004823d1ac201042e685cb2056163425e85af0b5a342c05a80b701fa0d2c0688bf500e103466b0800909be00042a1823d069603f428f8d1500860ca41c887b5081621b2020c0510002150c2ab8d610086002411e802b077a1f2c770901509fa02dc28f85210696149c394819510ba08640928017008101466b080090a8608f474a40018a8600040048d610aae137c015823d09fa014474a84908003014467685430aae3584021852d001208f426d84d309c614843e080010e52080c0688453094620dc016831d05ba11c41f080d7181208640ec40d79afa1ebc50b40519ac2035c00b805081af35842a18101001208f405cd0510b9901460168d610086150c2ab80d71ae21ca40288d6f034e02e441882692016040428e86a918b6217410c81d900810406004823d0aae137c015813281af150c2ab8d61001208f429084df005614da068c1a50309033605780cd1ae6379205bc5530406148424884fc814b12643c68dd480e30d2c185863f1ba1010605b80a50082016c561891513c60404465404181a20b5c05b82f5014a2b0c503891513c62d3c4f981b71cc201c435b8feb19da1b7c5048041140901c6505848d00e103462e682271d9a2b0c0058914816f034417a80b681a3172c2d780b781a2015405b85cd044e162c7668917168a2b0c3fa40b780aa016c06b80b702262b0c50589e306e6245206bcac313e502de05b80d19586281a05bc0b71586245205bc05500b606c417a82d7016e1aec5618115069902de3708663022e04a41ff80ed1676129c2c58434814b2b0c507407b814a035c47c402d80aa00b405b807b05ae0d141888c1d153e16fc5b5856b050a1bbc289407b81a202dc01682e105ae01ec0908e510232371414d84e50236227c05783e105ae05141fd87e71fea02642b58635065a36ba08dc1eb025600b416b80d10242139444f82e11ca2371414d807b07c2089c02c85530a72348434c86530235) (ReplayFast.packedGroup 6 0x45a015c06100aa3a5400b8003000223244f183ef0055000e0c780028057015416b804300b200aa021c9e315860de46bb80b8807f00642b5806100aa3b7c74a80d9001e005c01c8207007e007c001867919b603048038042807f005c007806100aa3b7c01c803f008a3abc0c78eb71fc2088a022c00f03b1010e1218350807f018402a8e95001e005c01c803f03b2010c0ff822315862b1408c81688087015470480d6807f00642b5806100aa3b7c74a80d9001e00e400b814d040e083443d8243200e01e45f68b9f0bc208e407c4019801e00e400b806100aa3b7c74a8001029a081c02182f501b2000c102822319b621a413f83570032278c43d824300f100661ab822300b20bd402a82d710ca0f8401581250cf21eb4212831d008a00fc4968019147d011606f8ced11b100fe3178d87028a3c946bb8156805727644f888c9015e0a22007c06100aa13c429b851f00763ff2000c06100aa00e400084f104321192000c06100aa00043948521001d000601c821d00023d12007c2b71ad5000e006802b1d762c74007802b001a00e40018a6f044607d471181f900ae014c027806100aa3a542a783fd038240e47188141158609a426480e508e200fc0ec8210805700e4007800314de088c0fa81f900c2015474a8541021600ac27d400f809a00e404382f5001a003c10e804700920acc022806100aa164c76f81091c46087c00182071c1a02dc03d81d9161220fa022c06100aa164c76f81091c4600e41038d7703823aec71883bb02ca0c44022851917c9021e0238039043a0424024821f00c2036c6bb81c11aea3fac6768d9f035238c4050847108de20ac1f0808701160a3c2db40db80720134024800f043e000c0308055040e3a5476f827f01b201ec8398b09089a02dc1ac407b856e147c03d40d9801238641de8ea880f7153c09583fc80c300240ac85350a6600e4034801700f6153c06c807700c101ee03b80a30aae15041d68c2f0c7e0e8403d8aca81b306343bc40c79b2236641a1404598222f645fd8c1d008a13e40e481f10aba190a030c0a31dce026c57b40398072204c6bb8061041e037443280da80c3204c01c8d770cfe01846cd800900ea036407780c7069503be07a813f1586028c31f817281b300e403081c101b218942a7815f02da237206cc0d90aad018601c88131b3603740368d9f01462adc122806081bb153c06c80a301fa037206cc03907f2204c1348d8301b21f3201cc0ef007230ba07ec06d1b36083c08082f680730bdc6cd806d007203f407780f502030b0c15d851b056e167c008805500ca0c24203818b1eb503f6107803881bb0a5457b403981ba00e461e40f58a9e30ba06ec0dd01ea0c0417b87c1056d03760778c2f0bfe14d429980090a9e037417f40f581de30ba078c04d055103be00b904b11d9038e073835705da010c75780a300aa05d476f827f057a13b4019812681bf0b5c03e88da81bb14d429980dc81b709ec61740c7818e0be4360834a8107020c1c940c78a6a14cc21c80648183176c0a8823b08d902e62b588c913da09ac4f140b7882a04140c440a58902084a040c33d0101017e051815a807300e402a803908e2017c6ba80b8813f0d5c07180638086164a02fc4710072017c24680a500c618bc3a0809f0c3a173c6628ef907fe271c4618f6112161adc0888d4a813f029402f848d0e8218bc46181bb016e031c04f8f610d761acc32986d50cfa167406d835301be265c5bd86bf0756379406040df8aea150c770862881b718bc24680da813f017c052848d00c602dc06387410c5e230c0dd809f0f3e1a34359867d0b4a168c4d18dfd138d02de3ec8021016d031e30f80a500be12343a0899f118606ec06384bf013d031e24680c71185036e1df8db101b5031e3178f610d76194c06380db8002265a063c6bf0a7603064db802102f2242a052cced0071017e01c8ced118e27541f880a500be243a052c1bd0c6a362a02fc2e7134100e6060803905de11c402f8951090202944a5405f818200e424c848300be2742060c039103e251c24c89c280bf00e4177847100be029647a84c7014a0b9c49f40a5914e06ec1f084510202229c07a83f912861c7c096894480bf00e417784710932231c04b890f08a2036c463805f137604e407a89b080bf0fe4263403988e2037c077849500721d4c4df80c11186025c2ee80a3014a0614309899f0686017c72540a58bba1f4429a8aef014a031c09d87d902fe10bc70240c78bba30bc052c5330a6a181c2a786c10c5210e404f82f901490306197899e80bf242c20189c70222027c02f86e30cca03c202fc3ff080634144e3403988e203bc24a8483026a03f401c88bd1352025c1f78db9098e24140ce81a107f2017c6bc89b3072a1c2405880c70c961b3c6f28d71018100e60d880fd096a00e4480889b120e0fbc04b8db9098e06741fc8d7912060e540588363078e1b5c32a80ca807303f42ee8db9033a33ec081858b00724042081c09f05e2040a07ec9bd135623041f78097202e0fe446089ab1212017c4da80b10272031c4e286510d7203f40c0809f0b16405207ec333132503be06f894d08e203bc7f2894281df03f447a837f00ea1c7c0778077154503f606f894d0246027c07e8943114e0fbc0c888f48247037c4a6812f1286048c0ca412f914e23d41bf805f00ea))) (q (ReplayFast.packedGroup 6 0xd2c31f8025039e030c67c847101e6051a012c34b0686177c31f80150f260c7402186bb0daa001c0f7802d006223a446988ad11c218cc0868de511ca0e5424e80c6802700ec0038041123200543c980430d6a1a440208029012608a408386cb0026093401b80a3005e009201bc229002a1e4c02186b30d2a1aec3298093040e06ec02280af018a00dc12b40458d96041c04980150f26001c02280a9001607bc1ec8a2907c2028c67c802f02c1011600a8a2b0c661e4c00f83a2802700543c980130081010e1a7834d037623a2020c029012600544658a0d13b618cc00f8db080772d3c02a8114805301040908007007608fc46581bb002a1e4c5068ea30d661a544ed80af040e2ee457780290d0218ec287905509ee096a01dc03b0083045431f8aee805f001c309802f0c1d00ee02a8b4f011e3f3a01bcf3b02a900c60dd800b0746032c319865113021ae47fb402d9196283400580848057001c6b081ef002a1e4c6c188eb141e2a3453f800b0c6602641f383a2804b232c29888ea802b001c00a8808803f0f8400840158012001c00a8515068e005600880710382001c0f78feb1aea005401a8ffc8037238c67688e6803314c40038c3e8027001c123803b049500460038558800300046b0400f904602fa003c001001e0f84003838c8003001c0008199014627dc274400f802230bc1fb800f0012000409e85330a6a001c60480130cea03fa009c001002230bc1fb8009001e04f40598c09023a14d42a080070c5201943bc80a7002607ec07f400f80221504003800f07be02ec3648c2f07ee000400c85cb030e16bc102878501650066617800100221504003800f07be0fdc3878031185e000400883f7017601d466d809d0436053a007cc2f0002147c00484df00221504387801b07ee006400783f9000e00b43868869037e41e406787590f55006e0088c2f07ee147c000800909be003c1fc85410e1e3fd454688e9151215ac040802d13010066008851f185e000400484df001e0fdc0038042802330bc00c801b0ab6006c2a780190012000401285f90c46007c00885a101463c240bb8f1b041605ac74a807f01f6018c0238130803f006c00c80010336057409b801f0a9e000460487471245009600c806d004a209c00082210a9e147c8178ec5056e17743a3804a804b000400ec199014500660038ac3185e009400e800107fa089c01d81930a9e1fcc004801f0a661dec6c187471812006457b401f8a6e147c7fe401d800e0e42005c0af01622892003c00b003e007400f8007001600046ad855707161fca00fc007000215047758d5b009a1fca003c00b016a001c004836d06d2007c20080f500aa0c0c60b832d06660faa00fc00b06d2000457d80b5000e3b7c00f8591006e028c25b87590056014476f8045066e25ec02084170e120c4a022c31501362c1a020c33712f61d7c20b402b801602d43ac84b701463b7c003800909e214dc28f804113fe105c01e802a8083026c19b8b06806f00040cc401f80160da40008afb016a001c00f8ec70b2600dc0b8804911dd00de005800100360e2c7d6819a803f002c1b480371d8a02d400f838b008212cc02f404180022bec003804109e213bc14c80490ad5010600f806d00163af400f838b016a001c000806b008200ec784802d0e86046c603404180160024003801f07160da401b8ec5012241cc117401f80163b7c1b4836d001209c400f822b00de0114000800b000e1fcc04188370c5235c402040458002002c138803715f602d42598fbc806f000457d84030b2610da005c0010166000401b82e50a82002c58b85b9008a1d1c029400b9b2e002a022c001006e1cac1724037800e002400585071b2e19fc73f885b0a8202f42908401056e0f6c29080011dbe14dc1a481830325002e0008784800f017400380090002002c05a8045027a181c3058069004230bc3dc804e8017001c000800b1b2e015c57d86831812219439a400b80b2002c278803700c1002e0398007000241cc11381930b96376c01d8ac5001624dc4508b2d06e901ce1c980078002001c02e8073044a1a4c6cb4073871639ec84980f0800f01742a7800700ca014a030c00100e5001e000854f0012188c2da84f5056e14840308227000e3c0a030c5b5001213d415b8521000216e41c5885b0f090176036802480b3000411040578cfe15042208065008b000402240538a360ada027cff5077101260008ff4808f0c7418885e3062d01160cc834a80872b0c3c940258002009201fc6ab14e100e6745810f07320234235401588c603ac1cd83cf189206a40068015023d00c65618793181100ae07081fd0de1001e5378007186603443f9401f80023af403480248033130c04b8806802f01744c6400f80023022001cfaf06990006000800301ee018402a837b00070064007806100aa3b7c74a852d01b2000c01f80170a9e00ac00f809f1d5e050c073402b801e00640ec8002802f003c00c8003007e018402a8edf1d2a036400b8c2f008619e4395838711da2a44542400380c2015476f8e9501b2005c0018001007200ac01880430e560de4584903720c5010e030801f01c500c602a8207008640dc5078b9f006207746de8681092618ec621905519ba2f74611820505820de413983d51055010e3c38cdb04462b0c1f9820505820de42be818b07aa) (q (ReplayFast.packedGroup 4 0x3a2000c013002a003c2ca800f00020024003800b09e611f42b2801303de394400a8ced04ee052401c400f8002003c676801300e1003e003800b000200447288f2d20ba07bc00c8ee70f7200f4262800e8033004c003800103de0ba2009c0010012001c2a980d300aa01dc0948b4c800300441f080150f2601f400a81cf0f26239c0dd83550d6a1c1435b871b1512000402a8a8b002611c452783311ef5004e5458001002a073c3c988e703760d5435b86a31512002c0eb8007149e3944198857905620ab4076826d01aa00640498ef500260b5410c82d080272a2c0098a88803300540e7879311ce06ec1aa86bb0ca62a244308207018603246d78027015202ac0568109060a00fc033400192fe00540e7879311ce000406180951415002e0038d610015004e03e87c7097e1694538400b803e0054015800b00322832005c007005207bc009831d004a12e46c1801b001618cc0168dc3122900b601580150f26004c18e8043004a00a435a87050032278c104802c805700940158028805b15e40528feb19da2a0200dc01511d2235c45088eb0412006a014c013063a005401488e911ce3c844504029802a004c18e8029145628a4790891c805300543c9801300520c7402186bb0ca602645bd4029863a1d8a012c01300220f8400a8793000e) (ReplayFast.packedGroup 3 0x387df002600040cd801107c2002c00480550002001c38482d7000a0e5400a85390a8604fc007820f032e008c4c5899103761bf400183c8801300040038709000a0e5418082f70b5e148c1ce800d011235c4007801100120f840118991052a005a00ac0010029005e02d8112802b1f0c180400f922227644f288c9002e06d41f380cc800b00540078007076e000400381e503c6134c0028deb0739005638480138042001c0a5400f8022007401a8301000300040078083001e001c0198f1f0fbd000600081ff001d00060008083001d00068048000801f001c3d1400b800e3cb2004c0071e5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21653 : (runProg 6 (evenMask 217) (s21653,get4 s21653 0) p21653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h72 h76 h86 h88 h90 h96 h98 h102 h108 h116 h120 h128
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u34 := (R (R (R (R (R Z7526 u24 24) u44 44) u88 88) u98 98) u108 108)
  have u52 := (R (R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108) u116 116)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u50 := (R u52 (R u49 (R u34 Z2544 34) 49) 52)
  have good : Claims4 f s21653 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4340,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z966,(R Z5362 u86 86),Z966,Z966⟩,⟨Z2084,(R (R Z7500 u24 24) u88 88),Z2084,Z2084⟩,Z3212⟩,⟨⟨(R u65 Z225 65),Z4676,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1286 u90 90),Z5769,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2356 38),(R (R Z7782 u44 44) u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3489⟩,⟨⟨(R Z507 u76 76),(R Z4927 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6967,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u113 Z2633 113),Z3765⟩,⟨⟨Z717,Z5155,Z717,Z717⟩,⟨(R u52 (R u34 Z1821 34) 52),(R (R Z7166 u44 44) u108 108),(R u52 (R u34 Z1821 34) 52),(R u52 (R u34 Z1821 34) 52)⟩,(R Z2990 u50 50),(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4406 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5429 u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u34 Z2153 34),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R u34 Z2153 34),(R u34 Z2153 34)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R Z4741 u72 72) u76 76),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1303,Z6742,Z1303,Z1303⟩,⟨Z2380,(R (R Z7833 u44 44) u108 108),Z2380,Z2380⟩,Z3564⟩,⟨⟨Z568,(R Z4964 u76 76),Z568,Z568⟩,⟨(R u32 Z1502 32),Z7020,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u113 Z2733 113),Z3864⟩,⟨⟨(R u79 Z744 79),(R Z5234 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 (R u34 Z1925 34) 38),Z7215,(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,(R u63 Z3023 63),(R Z4136 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4476,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1085,(R Z5525 u90 90),Z1085,Z1085⟩,⟨Z2229,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),Z2229,Z2229⟩,Z3327⟩,⟨⟨Z357,(R Z4779 u72 72),Z357,Z357⟩,⟨Z1375,Z6849,Z1375,Z1375⟩,(R Z2478 u47 47),Z3632⟩,⟨⟨(R u79 Z648 79),Z5060,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,(R (R Z7068 u24 24) u88 88),Z1536,Z1536⟩,(R u127 (R u120 Z2840 120) 127),(R Z3978 u72 72)⟩,⟨⟨(R u79 Z788 79),Z5296,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1948 38),(R (R Z7260 u44 44) u108 108),(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R Z3094 u44 44),(R Z4190 u86 86)⟩⟩,⟨⟨⟨Z160,Z4573,Z160,Z160⟩,⟨Z1174,(R Z5573 u90 90),Z1174,Z1174⟩,⟨Z2327,(R (R Z7673 u44 44) u108 108),Z2327,Z2327⟩,Z3434⟩,⟨⟨(R u65 Z441 65),(R Z4860 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1401 32),Z6921,(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R u113 Z2533 113),Z3722⟩,⟨⟨Z697,(R Z5082 u86 86),Z697,Z697⟩,⟨Z1765,(R (R Z7113 u44 44) u108 108),Z1765,Z1765⟩,(R u113 Z2940 113),(R Z4030 u72 72)⟩,⟨⟨(R Z889 u50 50),(R (R Z5328 u86 86) u90 90),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨Z2030,(R (R Z7391 u44 44) u108 108),Z2030,Z2030⟩,(R u127 Z3162 127),(R Z4266 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4364,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,(R Z5377 u86 86),Z972,Z972⟩,⟨Z2115,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),Z2115,Z2115⟩,Z3222⟩,⟨⟨(R u65 Z233 65),Z4694,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1291,Z5784,Z1291,Z1291⟩,⟨Z2360,Z7799,Z2360,Z2360⟩,Z3505⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4932 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1471 u31 31),Z6990,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R Z2645 u116 116),Z3794⟩,⟨⟨Z721,Z5189,Z721,Z721⟩,⟨(R u52 (R u34 Z1834 34) 52),Z7191,(R u52 (R u34 Z1834 34) 52),(R u52 (R u34 Z1834 34) 52)⟩,Z3002,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4418 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z5469,Z1023,Z1023⟩,⟨Z2168,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z2168,Z2168⟩,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩,⟨⟨Z300,(R (R Z4752 u72 72) u86 86),Z300,Z300⟩,⟨Z1307,(R (R Z6750 u24 24) u88 88),Z1307,Z1307⟩,⟨Z2387,(R (R Z7848 u44 44) u108 108),Z2387,Z2387⟩,Z3579⟩,⟨⟨(R Z588 u44 44),(R (R Z4975 u76 76) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1508,(R (R Z7029 u44 44) u108 108),Z1508,Z1508⟩,(R u113 Z2744 113),Z3874⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5270,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u38 (R u34 Z1931 34) 38),(R (R Z7222 u44 44) u108 108),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,(R u127 Z3045 127),Z4150⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4494,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R Z5544 u90 90),Z1095,Z1095⟩,⟨(R (R Z2237 u108 108) u111 111),Z7587,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3359⟩,⟨⟨(R Z376 u24 24),(R (R (R Z4785 u72 72) u86 86) u90 90),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1382,(R (R Z6874 u44 44) u108 108),Z1382,Z1382⟩,(R (R (R Z2503 u108 108) u111 111) u128 128),Z3642⟩,⟨⟨(R u79 Z659 79),Z5067,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z7087 u24 24) u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R u127 Z2849 127),(R (R Z3986 u72 72) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5301,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u47 47),Z7276,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R (R Z3120 u108 108) u128 128),Z4216⟩⟩,⟨⟨⟨Z177,Z4624,Z177,Z177⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5580 u90 90),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2343 u111 111),(R (R Z7707 u44 44) u108 108),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3451⟩,⟨⟨(R u65 Z450 65),(R Z4866 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1407 32),Z6944,(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u113 Z2537 113),Z3737⟩,⟨⟨Z705,(R Z5087 u86 86),Z705,Z705⟩,⟨Z1796,Z7122,Z1796,Z1796⟩,(R u113 Z2952 113),(R Z4044 u72 72)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5334 u86 86) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2037,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),Z2037,Z2037⟩,(R u127 Z3166 127),(R Z4288 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4376 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,(R Z5393 u86 86),Z984,Z984⟩,⟨Z2134,(R (R Z7513 u24 24) u88 88),Z2134,Z2134⟩,(R Z3226 u128 128)⟩,⟨⟨Z244,Z4714,Z244,Z244⟩,⟨Z1295,Z5833,Z1295,Z1295⟩,⟨Z2364,(R (R Z7808 u44 44) u108 108),Z2364,Z2364⟩,Z3528⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1492,Z7010,Z1492,Z1492⟩,(R u52 (R Z2671 u50 50) 52),Z3842⟩,⟨⟨(R u15 Z727 15),(R Z5200 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R Z7202 u24 24) u88 88),(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,Z3012,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4440,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1070 u86 86),Z5488,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z7548 u24 24) u88 88),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z309 15),(R (R Z4768 u72 72) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1314,(R (R Z6779 u24 24) u88 88),Z1314,Z1314⟩,(R Z2396 u102 102),Z3613⟩,⟨⟨Z618,(R Z4987 u76 76),Z618,Z618⟩,⟨(R u32 Z1513 32),(R (R Z7039 u24 24) u88 88),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u38 Z2773 38),Z3879⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5276,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 (R u34 Z1936 34) 38),Z7231,(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,(R u127 Z3056 127),Z4164⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4506,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R Z5549 u90 90),Z1129,Z1129⟩,⟨Z2295,Z7629,Z2295,Z2295⟩,Z3395⟩,⟨⟨Z406,(R (R Z4795 u72 72) u86 86),Z406,Z406⟩,⟨(R Z1390 u95 95),Z6902,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u113 Z2525 113),Z3682⟩,⟨⟨Z689,Z5072,Z689,Z689⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z7093 u24 24) u88 88),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R Z4002 u72 72)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5306,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2007,(R (R Z7285 u44 44) u108 108),Z2007,Z2007⟩,(R u63 Z3125 63),Z4238⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4636,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1259,Z5613,Z1259,Z1259⟩,⟨Z2348,Z7717,Z2348,Z2348⟩,Z3456⟩,⟨⟨Z472,(R Z4887 u72 72),Z472,Z472⟩,⟨(R u32 Z1413 32),(R (R Z6950 u24 24) u88 88),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u113 Z2574 113),Z3756⟩,⟨⟨Z709,(R Z5107 u90 90),Z709,Z709⟩,⟨Z1808,(R (R Z7140 u44 44) u108 108),Z1808,Z1808⟩,(R u113 Z2958 113),(R Z4056 u76 76)⟩,⟨⟨Z941,(R (R Z5339 u86 86) u90 90),Z941,Z941⟩,⟨(R u38 Z2045 38),Z7442,(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3199,(R Z4296 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4396 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z998,(R Z5414 u86 86),Z998,Z998⟩,⟨Z2142,(R (R Z7518 u24 24) u88 88),Z2142,Z2142⟩,(R u63 Z3233 63)⟩,⟨⟨(R u38 Z263 38),Z4732,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1299,(R (R Z6717 u24 24) u88 88),Z1299,Z1299⟩,⟨(R u38 Z2368 38),Z7814,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3542⟩,⟨⟨(R u79 Z555 79),(R (R Z4950 u76 76) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1497 u95 95),Z7015,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u49 Z2719 49),Z3858⟩,⟨⟨(R u15 Z735 15),(R Z5222 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1918 u102 102),(R (R (R (R Z7210 u24 24) u44 44) u88 88) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z3016 u90 90),(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4456,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1081,(R Z5514 u90 90),Z1081,Z1081⟩,⟨(R Z2187 u98 98),(R (R Z7553 u24 24) u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3319⟩,⟨⟨(R u79 Z343 79),(R Z4774 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1366 u31 31),(R (R Z6802 u24 24) u88 88),(R Z1366 u31 31),(R Z1366 u31 31)⟩,Z2454,Z3617⟩,⟨⟨Z643,(R Z5038 u76 76),Z643,Z643⟩,⟨Z1517,Z7044,Z1517,Z1517⟩,Z2806,Z3885⟩,⟨⟨(R u15 Z765 15),Z5290,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R (R Z7243 u44 44) u108 108),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,(R u127 Z3063 127),Z4176⟩⟩,⟨⟨⟨Z141,Z4564,Z141,Z141⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5567 u90 90),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2316 u47 47),(R (R Z7655 u44 44) u108 108),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3418⟩,⟨⟨(R u1 Z426 1),(R (R Z4819 u72 72) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1395 32),Z6910,(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u113 Z2529 113),Z3710⟩,⟨⟨Z693,(R Z5076 u86 86),Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7100,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R u120 (R (R Z2911 u88 88) u116 116) 120) u128 128),(R Z4020 u72 72)⟩,⟨⟨Z875,(R (R Z5313 u86 86) u90 90),Z875,Z875⟩,⟨(R Z2025 u111 111),(R (R Z7309 u24 24) u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u127 Z3151 127),(R (R Z4258 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4656,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1274,Z5665,Z1274,Z1274⟩,⟨Z2352,(R (R Z7726 u44 44) u108 108),Z2352,Z2352⟩,Z3464⟩,⟨⟨Z484,(R Z4911 u76 76),Z484,Z484⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z6955 u24 24) u88 88),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u52 (R u49 Z2597 49) 52),Z3761⟩,⟨⟨Z713,Z5117,Z713,Z713⟩,⟨Z1814,Z7151,Z1814,Z1814⟩,Z2978,(R (R Z4068 u76 76) u90 90)⟩,⟨⟨Z951,(R Z5353 u86 86),Z951,Z951⟩,⟨(R u120 Z2064 120),(R (R Z7489 u24 24) u88 88),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3203,(R Z4308 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4344,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,(R Z5374 u86 86),Z967,Z967⟩,⟨Z2110,(R (R Z7501 u24 24) u88 88),Z2110,Z2110⟩,Z3213⟩,⟨⟨(R u65 Z226 65),Z4678,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1287,Z5770,Z1287,Z1287⟩,⟨(R u38 Z2357 38),(R (R Z7787 u44 44) u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3493⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4929 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1447,(R (R Z6977 u44 44) u108 108),Z1447,Z1447⟩,(R u113 Z2634 113),Z3771⟩,⟨⟨Z718,Z5156,Z718,Z718⟩,⟨(R u34 Z1822 34),Z7177,(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2992,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4408 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5447,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u34 Z2154 34),(R (R Z7538 u24 24) u88 88),(R u34 Z2154 34),(R u34 Z2154 34)⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R Z4747 u72 72) u76 76),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1304,(R (R Z6743 u44 44) u108 108),Z1304,Z1304⟩,⟨Z2381,(R (R Z7836 u44 44) u108 108),Z2381,Z2381⟩,Z3566⟩,⟨⟨Z579,(R (R Z4966 u76 76) u90 90),Z579,Z579⟩,⟨(R u32 Z1503 32),Z7021,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u113 Z2738 113),Z3866⟩,⟨⟨(R u79 Z747 79),Z5243,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1927 38),Z7216,(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u63 Z3024 63),Z4140⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4482,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1086,(R Z5528 u90 90),Z1086,Z1086⟩,⟨Z2230,(R (R Z7563 u24 24) u88 88),Z2230,Z2230⟩,Z3328⟩,⟨⟨Z366,(R Z4780 u72 72),Z366,Z366⟩,⟨Z1376,(R (R Z6851 u44 44) u108 108),Z1376,Z1376⟩,(R (R Z2479 u44 44) u47 47),Z3633⟩,⟨⟨(R u79 Z656 79),Z5063,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z7071,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,(R u127 (R u120 Z2841 120) 127),(R Z3980 u72 72)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),Z5297,(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1977,Z7264,Z1977,Z1977⟩,Z3101,(R Z4192 u86 86)⟩⟩,⟨⟨⟨Z161,Z4576,Z161,Z161⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5576 u90 90),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2329,(R (R Z7678 u44 44) u108 108),Z2329,Z2329⟩,Z3437⟩,⟨⟨(R u65 Z446 65),(R Z4861 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,(R (R Z6932 u24 24) u88 88),Z1404,Z1404⟩,(R u113 Z2534 113),Z3724⟩,⟨⟨Z702,(R Z5083 u86 86),Z702,Z702⟩,⟨Z1770,Z7117,Z1770,Z1770⟩,(R u113 Z2943 113),(R Z4032 u72 72)⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z5330 u86 86) u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u38 Z2031 38),(R (R Z7399 u24 24) u88 88),(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R u127 Z3163 127),(R Z4274 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4366,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,(R Z5378 u86 86),Z973,Z973⟩,⟨Z2116,(R (R Z7508 u24 24) u88 88),Z2116,Z2116⟩,Z3223⟩,⟨⟨(R u65 Z237 65),Z4696,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1292,Z5785,Z1292,Z1292⟩,⟨Z2361,Z7801,Z2361,Z2361⟩,Z3506⟩,⟨⟨Z512,(R Z4933 u76 76),Z512,Z512⟩,⟨Z1479,(R (R Z7004 u44 44) u108 108),Z1479,Z1479⟩,(R u52 Z2667 52),Z3799⟩,⟨⟨Z722,(R Z5193 u86 86),Z722,Z722⟩,⟨Z1851,Z7195,Z1851,Z1851⟩,Z3003,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4420 u90 90),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1025,Z5471,Z1025,Z1025⟩,⟨Z2169,(R (R Z7542 u24 24) u88 88),Z2169,Z2169⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z302 15),(R (R Z4754 u72 72) u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1308,Z6751,Z1308,Z1308⟩,⟨Z2390,Z7851,Z2390,Z2390⟩,Z3589⟩,⟨⟨(R Z589 u44 44),(R (R Z4977 u76 76) u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1510,(R (R Z7030 u44 44) u108 108),Z1510,Z1510⟩,(R u113 Z2745 113),Z3875⟩,⟨⟨Z758,Z5272,Z758,Z758⟩,⟨(R u38 Z1933 38),Z7223,(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u127 Z3049 127),Z4152⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4496,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1096,(R Z5545 u90 90),Z1096,Z1096⟩,⟨(R (R Z2238 u108 108) u111 111),Z7604,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3392⟩,⟨⟨(R Z377 u24 24),(R (R Z4789 u72 72) u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1383,(R (R Z6887 u24 24) u88 88),Z1383,Z1383⟩,(R (R Z2504 u111 111) u128 128),Z3651⟩,⟨⟨(R u79 Z660 79),Z5068,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R Z7088 u24 24) u88 88),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,(R u127 Z2850 127),(R Z3990 u72 72)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5302,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u47 47),Z7277,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R (R (R Z3122 u108 108) u116 116) u128 128),Z4222⟩⟩,⟨⟨⟨Z183,Z4628,Z183,Z183⟩,⟨(R Z1181 u95 95),(R Z5582 u90 90),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2344 u111 111),Z7708,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3452⟩,⟨⟨(R u65 Z452 65),(R Z4867 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,(R (R Z6946 u24 24) u88 88),Z1410,Z1410⟩,(R u113 Z2538 113),Z3738⟩,⟨⟨Z706,Z5095,Z706,Z706⟩,⟨Z1798,(R (R Z7123 u44 44) u108 108),Z1798,Z1798⟩,(R u113 Z2953 113),(R Z4046 u72 72)⟩,⟨⟨Z917,(R (R Z5335 u86 86) u90 90),Z917,Z917⟩,⟨Z2039,(R (R Z7409 u24 24) u88 88),Z2039,Z2039⟩,Z3175,(R Z4290 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4382 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z985 52),(R Z5399 u86 86),(R u52 Z985 52),(R u52 Z985 52)⟩,⟨Z2135,(R (R Z7514 u24 24) u88 88),Z2135,Z2135⟩,(R Z3227 u128 128)⟩,⟨⟨Z247,Z4716,Z247,Z247⟩,⟨Z1296,Z5848,Z1296,Z1296⟩,⟨(R u38 Z2365 38),(R (R Z7810 u44 44) u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3531⟩,⟨⟨(R u15 Z531 15),(R (R Z4939 u76 76) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1494 u95 95),(R (R Z7011 u44 44) u108 108),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R (R u52 (R Z2673 u50 50) 52) u56 56),Z3848⟩,⟨⟨(R u15 Z728 15),(R Z5203 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1870 u98 98) u108 108) u116 116),(R (R Z7203 u24 24) u88 88),(R (R (R Z1870 u98 98) u108 108) u116 116),(R (R (R Z1870 u98 98) u108 108) u116 116)⟩,(R Z3013 u90 90),(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4444,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1071 u86 86),Z5489,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R Z7550 u24 24) u88 88),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u15 Z320 15),(R Z4769 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R (R Z6794 u24 24) u88 88),Z1341,Z1341⟩,(R Z2398 u102 102),Z3614⟩,⟨⟨(R u15 Z621 15),(R Z4989 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1514 32),Z7040,(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u120 Z2781 120),Z3880⟩,⟨⟨(R u15 Z762 15),Z5285,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 (R u34 Z1937 34) 38),(R (R Z7233 u44 44) u108 108),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,(R u127 Z3057 127),Z4168⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4512,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,(R Z5550 u90 90),Z1141,Z1141⟩,⟨Z2300,Z7636,Z2300,Z2300⟩,Z3397⟩,⟨⟨(R u1 Z411 1),(R Z4803 u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1392 u95 95),(R (R Z6903 u24 24) u88 88),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u113 Z2526 113),Z3684⟩,⟨⟨Z690,(R Z5073 u86 86),Z690,Z690⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R (R Z7094 u24 24) u88 88),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,(R (R u120 (R (R Z2907 u88 88) u116 116) 120) u128 128),(R Z4010 u72 72)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5308,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2009,(R (R Z7286 u44 44) u108 108),Z2009,Z2009⟩,(R u63 Z3127 63),Z4250⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4644,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1260,Z5615,Z1260,Z1260⟩,⟨Z2349,(R (R Z7718 u44 44) u108 108),Z2349,Z2349⟩,Z3458⟩,⟨⟨Z473,(R Z4899 u72 72),Z473,Z473⟩,⟨Z1414,(R (R Z6951 u24 24) u88 88),Z1414,Z1414⟩,(R u113 Z2576 113),Z3758⟩,⟨⟨Z710,(R Z5111 u90 90),Z710,Z710⟩,⟨Z1809,Z7144,Z1809,Z1809⟩,Z2961,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨Z948,(R Z5342 u86 86),Z948,Z948⟩,⟨Z2048,Z7472,Z2048,Z2048⟩,Z3200,(R Z4298 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4400 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,(R Z5423 u90 90),Z999,Z999⟩,⟨(R u34 Z2144 34),(R (R Z7520 u24 24) u88 88),(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u38 Z267 38),(R (R Z4734 u72 72) u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1300,(R (R Z6726 u44 44) u108 108),Z1300,Z1300⟩,⟨Z2375,Z7822,Z2375,Z2375⟩,Z3553⟩,⟨⟨(R u79 Z556 79),(R (R Z4952 u76 76) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1499 u95 95),Z7016,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2727 113),Z3860⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z5225 u90 90),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R Z1919 u102 102),(R (R Z7211 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z3017 u90 90),(R Z4128 u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4464,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R Z5517 u90 90),Z1082,Z1082⟩,⟨(R (R Z2188 u98 98) u108 108),(R (R Z7556 u24 24) u88 88),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3320⟩,⟨⟨(R u79 Z344 79),(R Z4776 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R (R Z6805 u24 24) u88 88),Z1369,Z1369⟩,(R (R Z2475 u44 44) u47 47),Z3618⟩,⟨⟨(R u79 Z645 79),(R Z5040 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1518,Z7046,Z1518,Z1518⟩,(R u63 Z2826 63),Z3886⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5291,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z7244,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,Z3068,Z4184⟩⟩,⟨⟨⟨Z146,Z4568,Z146,Z146⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5568 u90 90),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z2318 u47 47),(R (R Z7662 u44 44) u108 108),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3420⟩,⟨⟨(R u65 Z434 65),(R (R Z4822 u72 72) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,(R (R Z6912 u44 44) u108 108),Z1397,Z1397⟩,(R u113 Z2530 113),Z3716⟩,⟨⟨Z694,(R Z5078 u86 86),Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7102 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2920 49),(R Z4022 u72 72)⟩,⟨⟨Z881,(R Z5317 u86 86),Z881,Z881⟩,⟨(R Z2027 u111 111),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u127 Z3152 127),(R (R Z4260 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4660,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1282 u90 90),Z5761,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2353 38),Z7728,(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3465⟩,⟨⟨Z492,(R (R Z4921 u76 76) u86 86),Z492,Z492⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z6957 u24 24) u88 88),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u52 (R u49 Z2598 49) 52),Z3762⟩,⟨⟨Z714,Z5137,Z714,Z714⟩,⟨Z1815,Z7157,Z1815,Z1815⟩,Z2981,(R Z4072 u76 76)⟩,⟨⟨Z952,(R Z5356 u86 86),Z952,Z952⟩,⟨(R u120 Z2073 120),(R (R Z7490 u24 24) u88 88),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3208,(R Z4310 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4354,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R Z5375 u86 86),Z969,Z969⟩,⟨Z2112,(R (R Z7504 u24 24) u88 88),Z2112,Z2112⟩,Z3220⟩,⟨⟨(R u65 Z227 65),Z4680,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1289,Z5772,Z1289,Z1289⟩,⟨Z2358,(R (R Z7790 u44 44) u108 108),Z2358,Z2358⟩,Z3496⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4930 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1464,(R (R Z6987 u44 44) u108 108),Z1464,Z1464⟩,(R u113 Z2635 113),Z3774⟩,⟨⟨Z719,Z5174,Z719,Z719⟩,⟨(R u52 Z1828 52),(R (R Z7183 u44 44) u108 108),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2994,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4414 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5465,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u34 Z2156 34),(R (R Z7539 u24 24) u88 88),(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4749 u72 72) u76 76),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1305,Z6744,Z1305,Z1305⟩,⟨Z2384,(R (R Z7844 u44 44) u108 108),Z2384,Z2384⟩,Z3572⟩,⟨⟨Z586,(R (R Z4969 u76 76) u90 90),Z586,Z586⟩,⟨(R u32 Z1504 32),(R (R Z7022 u44 44) u108 108),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u113 Z2739 113),Z3868⟩,⟨⟨(R u79 Z748 79),Z5256,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z7218,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,(R u63 Z3025 63),Z4142⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4484,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1093,(R Z5530 u90 90),Z1093,Z1093⟩,⟨Z2235,Z7567,Z2235,Z2235⟩,Z3352⟩,⟨⟨(R Z374 u24 24),(R Z4782 u72 72),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1377,(R (R Z6864 u44 44) u108 108),Z1377,Z1377⟩,Z2495,Z3639⟩,⟨⟨(R u79 Z657 79),Z5065,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z7083 u24 24) u88 88),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,(R u127 Z2846 127),(R Z3982 u72 72)⟩,⟨⟨Z811,Z5298,Z811,Z811⟩,⟨Z1978,(R (R Z7267 u44 44) u108 108),Z1978,Z1978⟩,(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z4198 u90 90)⟩⟩,⟨⟨⟨Z164,Z4584,Z164,Z164⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5577 u90 90),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2330,(R (R Z7681 u44 44) u108 108),Z2330,Z2330⟩,Z3439⟩,⟨⟨(R u65 Z447 65),(R Z4863 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1405 32),Z6935,(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R u113 Z2535 113),Z3733⟩,⟨⟨Z703,(R Z5084 u86 86),Z703,Z703⟩,⟨(R Z1788 u33 33),Z7120,(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u113 Z2946 113),(R Z4034 u72 72)⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R (R Z5332 u86 86) u90 90),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u38 Z2032 38),(R (R Z7400 u24 24) u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u127 Z3164 127),(R Z4282 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4368,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 Z974 52),(R Z5380 u86 86),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2130,(R (R Z7510 u24 24) u88 88),Z2130,Z2130⟩,(R Z3224 u128 128)⟩,⟨⟨(R u65 Z238 65),Z4704,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1293,Z5788,Z1293,Z1293⟩,⟨(R u38 Z2362 38),Z7804,(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3517⟩,⟨⟨(R u15 Z513 15),(R Z4935 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1480,Z7008,Z1480,Z1480⟩,(R (R u52 (R Z2668 u50 50) 52) u56 56),Z3823⟩,⟨⟨Z723,(R (R Z5194 u86 86) u90 90),Z723,Z723⟩,⟨(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R Z7197 u44 44) u108 108),(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R (R Z1865 u98 98) u108 108) u116 116)⟩,Z3005,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4430,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1048,Z5472,Z1048,Z1048⟩,⟨Z2172,(R (R Z7545 u24 24) u88 88),Z2172,Z2172⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z305 15),(R Z4758 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1310,Z6763,Z1310,Z1310⟩,Z2393,Z3591⟩,⟨⟨(R Z590 u44 44),(R (R Z4978 u76 76) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1511 32),Z7032,(R u32 Z1511 32),(R u32 Z1511 32)⟩,Z2753,Z3876⟩,⟨⟨(R u15 Z759 15),Z5273,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1934 38),Z7226,(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u127 Z3050 127),Z4158⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4498,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1100 u24 24),(R Z5546 u90 90),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7617,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3393⟩,⟨⟨(R Z378 u24 24),(R (R Z4791 u72 72) u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1388 u95 95),(R (R Z6896 u44 44) u108 108),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R (R (R Z2505 u108 108) u111 111) u128 128),Z3672⟩,⟨⟨Z671,Z5069,Z671,Z671⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,(R u127 Z2852 127),(R (R Z3994 u72 72) u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5303,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2004,(R (R Z7278 u44 44) u108 108),Z2004,Z2004⟩,(R (R (R Z3123 u108 108) u116 116) u128 128),Z4228⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4632,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1235,(R Z5583 u90 90),Z1235,Z1235⟩,⟨(R Z2345 u111 111),Z7710,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3454⟩,⟨⟨Z459,(R Z4879 u72 72),Z459,Z459⟩,⟨(R u32 Z1411 32),(R (R Z6947 u24 24) u88 88),(R u32 Z1411 32),(R u32 Z1411 32)⟩,(R u113 Z2540 113),Z3739⟩,⟨⟨Z707,(R Z5103 u90 90),Z707,Z707⟩,⟨Z1799,Z7124,Z1799,Z1799⟩,(R u113 Z2955 113),(R Z4048 u72 72)⟩,⟨⟨Z922,(R (R Z5336 u86 86) u90 90),Z922,Z922⟩,⟨(R u38 Z2041 38),(R (R Z7410 u24 24) u88 88),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3177,(R Z4292 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4384 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 Z986 52),(R Z5402 u86 86),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2136,(R (R Z7515 u24 24) u88 88),Z2136,Z2136⟩,(R Z3229 u128 128)⟩,⟨⟨Z261,Z4718,Z261,Z261⟩,⟨Z1297,Z5849,Z1297,Z1297⟩,⟨(R u38 Z2366 38),(R (R Z7811 u44 44) u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3536⟩,⟨⟨(R u79 Z550 79),(R (R Z4942 u76 76) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1495 u95 95),Z7012,(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2700,Z3849⟩,⟨⟨(R u15 Z731 15),(R Z5206 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,(R (R Z7204 u24 24) u88 88),Z1871,Z1871⟩,(R Z3014 u90 90),Z4122⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4452,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u86 86),Z5490,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2185 u108 108),(R (R Z7551 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u79 Z340 79),(R (R Z4770 u72 72) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,(R (R Z6799 u24 24) u88 88),Z1343,Z1343⟩,(R Z2399 u102 102),Z3615⟩,⟨⟨(R u15 Z622 15),(R Z5014 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1515 32),Z7041,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u120 Z2790 120),Z3881⟩,⟨⟨(R u15 Z763 15),Z5287,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1939 38),Z7237,(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u127 Z3061 127),Z4172⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4560,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,(R Z5562 u90 90),Z1142,Z1142⟩,⟨Z2303,(R (R Z7638 u44 44) u108 108),Z2303,Z2303⟩,Z3399⟩,⟨⟨(R u1 Z414 1),(R Z4806 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1393 u95 95),Z6906,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u113 Z2527 113),Z3686⟩,⟨⟨Z691,(R (R Z5074 u86 86) u90 90),Z691,Z691⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z7096,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R Z4012 u72 72)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5309,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2010,Z7289,Z2010,Z2010⟩,(R u63 Z3128 63),(R Z4254 u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4648,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1261,Z5634,Z1261,Z1261⟩,⟨(R u38 Z2350 38),Z7722,(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3460⟩,⟨⟨Z475,(R Z4904 u76 76),Z475,Z475⟩,⟨Z1429,(R (R Z6952 u24 24) u88 88),Z1429,Z1429⟩,(R (R Z2593 u98 98) u116 116),Z3759⟩,⟨⟨Z711,(R Z5113 u90 90),Z711,Z711⟩,⟨Z1812,(R (R Z7147 u44 44) u108 108),Z1812,Z1812⟩,Z2965,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨Z949,(R Z5346 u86 86),Z949,Z949⟩,⟨Z2061,(R (R Z7481 u44 44) u108 108),Z2061,Z2061⟩,Z3201,(R Z4300 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4402 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,(R Z5424 u90 90),Z1004,Z1004⟩,⟨(R u34 Z2145 34),(R (R Z7521 u24 24) u88 88),(R u34 Z2145 34),(R u34 Z2145 34)⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R (R Z4735 u72 72) u76 76) u86 86),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1301,Z6731,Z1301,Z1301⟩,⟨Z2377,(R (R Z7823 u44 44) u108 108),Z2377,Z2377⟩,Z3559⟩,⟨⟨(R u79 Z557 79),(R Z4956 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R (R Z7017 u44 44) u108 108),Z1500,Z1500⟩,(R u113 Z2731 113),Z3861⟩,⟨⟨(R u79 Z742 79),(R Z5228 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1920 u102 102),(R (R Z7213 u24 24) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3018,Z4132⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4466,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1083,(R Z5519 u90 90),Z1083,Z1083⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3321⟩,⟨⟨(R u79 Z346 79),(R Z4777 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,Z6817,Z1370,Z1370⟩,(R (R Z2476 u44 44) u47 47),Z3619⟩,⟨⟨(R u79 Z646 79),(R Z5052 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1519,(R (R Z7048 u44 44) u108 108),Z1519,Z1519⟩,(R u127 (R u120 Z2834 120) 127),(R (R Z3974 u72 72) u76 76)⟩,⟨⟨(R u15 Z767 15),Z5293,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 (R u34 Z1943 34) 38),Z7246,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,Z3071,Z4186⟩⟩,⟨⟨⟨Z158,Z4570,Z158,Z158⟩,⟨Z1167,(R Z5570 u90 90),Z1167,Z1167⟩,⟨(R Z2319 u47 47),(R (R Z7668 u44 44) u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3432⟩,⟨⟨(R u65 Z437 65),(R (R Z4824 u72 72) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1399 32),Z6913,(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u113 Z2531 113),Z3718⟩,⟨⟨Z695,(R Z5080 u86 86),Z695,Z695⟩,⟨(R u38 (R u34 Z1723 34) 38),Z7106,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,(R u49 Z2921 49),(R Z4024 u72 72)⟩,⟨⟨(R Z887 u50 50),(R Z5320 u86 86),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z2028 u111 111),(R (R Z7319 u24 24) u88 88),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u127 Z3153 127),(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4668,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1283 u90 90),Z5764,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2354,Z7729,Z2354,Z2354⟩,Z3467⟩,⟨⟨Z503,(R (R Z4923 u76 76) u90 90),Z503,Z503⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6958 u24 24) u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u49 Z2610 49),Z3763⟩,⟨⟨Z715,Z5150,Z715,Z715⟩,⟨Z1817,(R (R Z7158 u44 44) u108 108),Z1817,Z1817⟩,Z2984,(R Z4076 u76 76)⟩,⟨⟨Z964,(R Z5358 u86 86),Z964,Z964⟩,⟨(R (R Z2078 u72 72) u102 102),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,Z3210,(R Z4314 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4356,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R Z5376 u86 86),Z970,Z970⟩,⟨Z2113,(R (R Z7505 u24 24) u88 88),Z2113,Z2113⟩,Z3221⟩,⟨⟨(R u65 Z232 65),Z4692,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1290,Z5773,Z1290,Z1290⟩,⟨(R u38 Z2359 38),(R (R Z7798 u44 44) u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3498⟩,⟨⟨(R Z510 u90 90),(R Z4931 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1470 u31 31),Z6988,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u113 Z2636 113),Z3793⟩,⟨⟨Z720,Z5177,Z720,Z720⟩,⟨(R u52 (R u34 Z1830 34) 52),(R (R Z7188 u24 24) u88 88),(R u52 (R u34 Z1830 34) 52),(R u52 (R u34 Z1830 34) 52)⟩,Z2997,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z4416 u90 90),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5466,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R Z2159 u44 44),(R (R Z7540 u24 24) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4751 u72 72),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1306,Z6747,Z1306,Z1306⟩,⟨Z2386,(R (R Z7845 u44 44) u108 108),Z2386,Z2386⟩,Z3575⟩,⟨⟨(R Z587 u44 44),(R (R Z4972 u76 76) u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1506,(R (R Z7027 u44 44) u108 108),Z1506,Z1506⟩,(R u113 Z2743 113),Z3873⟩,⟨⟨(R u79 Z751 79),Z5269,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z7220,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,(R u63 Z3037 63),Z4144⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4488,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1094,(R Z5531 u90 90),Z1094,Z1094⟩,⟨(R (R Z2236 u108 108) u111 111),Z7577,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3357⟩,⟨⟨Z375,(R Z4783 u72 72),Z375,Z375⟩,⟨Z1381,Z6870,Z1381,Z1381⟩,(R (R (R Z2501 u108 108) u111 111) u128 128),Z3641⟩,⟨⟨(R u79 Z658 79),Z5066,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z7084 u24 24) u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u127 Z2847 127),(R Z3984 u72 72)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5299,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1999 u47 47),Z7270,(R Z1999 u47 47),(R Z1999 u47 47)⟩,(R (R Z3119 u116 116) u128 128),Z4206⟩⟩,⟨⟨⟨Z165,Z4586,Z165,Z165⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5579 u90 90),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2342 u111 111),(R (R Z7700 u44 44) u108 108),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3445⟩,⟨⟨(R u65 Z449 65),(R Z4864 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1406 32),Z6939,(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R u113 Z2536 113),Z3735⟩,⟨⟨Z704,(R Z5086 u86 86),Z704,Z704⟩,⟨(R Z1789 u33 33),Z7121,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2947 113),(R Z4036 u72 72)⟩,⟨⟨(R Z914 u90 90),(R (R Z5333 u86 86) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z2034 38),(R (R Z7404 u24 24) u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u127 Z3165 127),(R Z4284 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4374 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z980 52),(R Z5381 u86 86),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2133,(R (R Z7511 u24 24) u88 88),Z2133,Z2133⟩,(R Z3225 u128 128)⟩,⟨⟨(R u65 Z239 65),Z4708,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1294,Z5821,Z1294,Z1294⟩,⟨(R u38 Z2363 38),Z7807,(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3527⟩,⟨⟨(R u15 Z518 15),(R Z4936 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,Z7009,Z1491,Z1491⟩,(R (R u52 (R Z2670 u50 50) 52) u56 56),Z3830⟩,⟨⟨(R u15 Z726 15),(R Z5198 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1867 u98 98) u116 116),Z7200,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,Z3008,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4432,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1063,Z5481,Z1063,Z1063⟩,⟨Z2181,(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),Z2181,Z2181⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u15 Z308 15),(R Z4761 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1311,(R (R Z6765 u24 24) u88 88),Z1311,Z1311⟩,(R Z2395 u102 102),Z3596⟩,⟨⟨(R Z591 u44 44),(R Z4981 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1512 32),Z7033,(R u32 Z1512 32),(R u32 Z1512 32)⟩,Z2762,Z3878⟩,⟨⟨(R u15 Z760 15),Z5275,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 (R u34 Z1935 34) 38),Z7227,(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,(R u127 Z3051 127),Z4160⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4500,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1102 u24 24),(R Z5547 u90 90),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2241 u111 111),(R (R Z7626 u44 44) u108 108),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3394⟩,⟨⟨(R Z379 u24 24),(R (R Z4792 u72 72) u86 86),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1389 u95 95),Z6900,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R (R u49 (R Z2524 u33 33) 49) u50 50),Z3680⟩,⟨⟨Z688,Z5071,Z688,Z688⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R (R Z7091 u24 24) u88 88),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,(R u120 Z2888 120),(R (R Z3996 u72 72) u90 90)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5305,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2006,(R (R Z7283 u44 44) u108 108),Z2006,Z2006⟩,Z3124,Z4234⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4634,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1236,(R Z5586 u90 90),Z1236,Z1236⟩,⟨(R Z2347 u111 111),Z7711,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3455⟩,⟨⟨Z471,(R Z4881 u72 72),Z471,Z471⟩,⟨(R u32 Z1412 32),(R (R Z6948 u24 24) u88 88),(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u113 Z2572 113),Z3741⟩,⟨⟨Z708,(R Z5105 u90 90),Z708,Z708⟩,⟨Z1800,Z7127,Z1800,Z1800⟩,(R u113 Z2956 113),(R Z4052 u76 76)⟩,⟨⟨Z940,(R (R Z5338 u86 86) u90 90),Z940,Z940⟩,⟨(R u38 Z2043 38),Z7412,(R u38 Z2043 38),(R u38 Z2043 38)⟩,Z3198,(R Z4294 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4390 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 Z990 52),(R Z5408 u86 86),(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R u34 Z2141 34),(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),(R u34 Z2141 34),(R u34 Z2141 34)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u38 Z262 38),Z4720,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1298,Z5852,Z1298,Z1298⟩,⟨Z2367,Z7813,Z2367,Z2367⟩,Z3538⟩,⟨⟨(R u79 Z551 79),(R (R Z4945 u76 76) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1496 u95 95),Z7014,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u49 Z2707 49),Z3854⟩,⟨⟨(R u15 Z732 15),Z5218,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1873 38),(R (R Z7208 u24 24) u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R Z3015 u90 90),(R Z4125 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4454,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1074 u86 86),(R Z5509 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3318⟩,⟨⟨(R u79 Z341 79),(R Z4771 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1364 u31 31),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R Z2400 u102 102),Z3616⟩,⟨⟨(R u15 Z634 15),(R Z5019 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1516 32),Z7042,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R (R Z2804 u86 86) u102 102),Z3882⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5288,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u38 Z1940 38),Z7241,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u127 Z3062 127),Z4174⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4562,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5564 u90 90),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2304,Z7642,Z2304,Z2304⟩,Z3417⟩,⟨⟨(R u1 Z415 1),(R (R Z4816 u72 72) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,Z6909,Z1394,Z1394⟩,(R u113 Z2528 113),Z3688⟩,⟨⟨Z692,(R Z5075 u86 86),Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7098,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R u120 (R (R Z2910 u88 88) u116 116) 120) u128 128),(R Z4018 u72 72)⟩,⟨⟨Z864,Z5312,Z864,Z864⟩,⟨(R Z2024 u111 111),Z7296,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u63 Z3140 63),(R Z4256 u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4652,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1273,Z5648,Z1273,Z1273⟩,⟨Z2351,(R (R Z7723 u44 44) u108 108),Z2351,Z2351⟩,Z3462⟩,⟨⟨Z478,(R (R Z4905 u76 76) u86 86),Z478,Z478⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u52 (R u49 Z2595 49) 52),Z3760⟩,⟨⟨Z712,(R Z5114 u90 90),Z712,Z712⟩,⟨Z1813,Z7148,Z1813,Z1813⟩,Z2977,(R (R Z4066 u76 76) u90 90)⟩,⟨⟨Z950,(R Z5350 u86 86),Z950,Z950⟩,⟨(R u120 Z2062 120),(R (R Z7482 u44 44) u108 108),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3202,(R Z4306 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4404 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1010,(R Z5427 u90 90),Z1010,Z1010⟩,⟨Z2146,(R (R Z7532 u24 24) u88 88),Z2146,Z2146⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z4737 u72 72) u76 76) u90 90),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1302,Z6735,Z1302,Z1302⟩,⟨Z2378,(R (R Z7826 u44 44) u108 108),Z2378,Z2378⟩,Z3561⟩,⟨⟨(R Z562 u76 76),(R Z4959 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 Z1501 32),Z7018,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u113 Z2732 113),Z3863⟩,⟨⟨(R u79 Z743 79),(R Z5231 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1922 u102 102),(R (R Z7214 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u63 Z3019 63),(R Z4134 u90 90)⟩⟩,⟨⟨⟨Z88,Z4468,Z88,Z88⟩,⟨Z1084,(R Z5520 u90 90),Z1084,Z1084⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3324⟩,⟨⟨(R Z349 u72 72),(R Z4778 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1371,(R (R Z6824 u44 44) u108 108),Z1371,Z1371⟩,(R (R Z2477 u44 44) u47 47),Z3620⟩,⟨⟨(R u79 Z647 79),(R Z5059 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1520,Z7052,Z1520,Z1520⟩,(R u127 (R u120 Z2837 120) 127),(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5294,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1944 38),Z7247,(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u52 Z3086 52),Z4188⟩⟩,⟨⟨⟨Z159,Z4572,Z159,Z159⟩,⟨Z1168,(R Z5571 u90 90),Z1168,Z1168⟩,⟨Z2326,Z7672,Z2326,Z2326⟩,Z3433⟩,⟨⟨(R u65 Z440 65),(R Z4828 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1400 32),Z6915,(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u113 Z2532 113),Z3719⟩,⟨⟨Z696,(R Z5081 u86 86),Z696,Z696⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u50 50),Z7107,(R (R u34 (R Z1736 u33 33) 34) u50 50),(R (R u34 (R Z1736 u33 33) 34) u50 50)⟩,(R u49 Z2932 49),(R Z4028 u72 72)⟩,⟨⟨(R Z888 u50 50),(R (R Z5327 u86 86) u90 90),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R Z2029 u111 111),Z7321,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u127 Z3154 127),(R Z4264 u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4672,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1285 u90 90),Z5767,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2355,(R (R Z7777 u44 44) u108 108),Z2355,Z2355⟩,Z3488⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4924 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6960,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R u113 Z2632 113),Z3764⟩,⟨⟨Z716,Z5153,Z716,Z716⟩,⟨Z1818,(R (R Z7163 u44 44) u108 108),Z1818,Z1818⟩,(R Z2989 u50 50),(R Z4082 u76 76)⟩,⟨⟨Z965,(R Z5359 u86 86),Z965,Z965⟩,⟨Z2083,(R (R Z7499 u24 24) u88 88),Z2083,Z2083⟩,Z3211,Z4338⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21653 ok21653)
