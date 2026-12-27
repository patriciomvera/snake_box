import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s29378 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 945866979670638666) (lf 57349)) (node (lf 127005875364007) (lf 1008900880974118956) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020455122562727954) (lf 1004418177570586674) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 6567779561946705330196) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187977) (lf 94568939421740) (lf 1187977) (lf 1187977)) (node (lf 16040452239) (lf 1116992771199762486) (lf 16040452239) (lf 16040452239)) (node (lf 138003407855819) (lf 1044950569250971730) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 8117315080136474017828) (lf 16980599003) (lf 16980599003))) (node (node (lf 7748434236364146507923) (lf 1008885487811330064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840811) (lf 1098983321566609416) (lf 3959840811) (lf 3959840811)) (node (lf 1892581) (lf 765686710691774472) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 8117450189224807006246) (lf 17248952513) (lf 17248952513))) (node (node (lf 990879889489084564) (lf 1008900880973791272) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630405) (lf 122605479329812) (lf 1630405) (lf 1630405)) (node (lf 7315742763) (lf 90167201529868) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 7453367412465659838520) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3441009) (lf 120953527566424) (lf 1204363)) (node (lf 57728185999369) (lf 12214501430) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135158341) (lf 891820484734795844) (lf 64327135158341) (lf 64327135158341)) (node (lf 138554908754148) (lf 7453286327881157722132) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3020038157) (lf 16644333688) (lf 3020038157) (lf 3020038157)) (node (lf 105564794618000) (lf 9298276011418640646208) (lf 105564794618000) (lf 105564794618000)) (node (lf 8389369947) (lf 1099005860212703327) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 801730899531415588) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1237127) (lf 95667980976156) (lf 1237127) (lf 1237127)) (node (lf 4362444829) (lf 122607492284428) (lf 4362444829) (lf 4362444829)) (node (lf 7852597349) (lf 8560117987306438590472) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 7231925411090868355114) (lf 3211529) (lf 3211529))) (node (node (lf 1269911) (lf 14630469672) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 891802892548751396) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211051) (lf 882803388063301644) (lf 7584211051) (lf 7584211051)) (node (lf 3506497) (lf 990893079266000952) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498123) (lf 119859653066816) (lf 129204227498123) (lf 129204227498123)) (node (lf 48934106488855) (lf 107764958199876) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 7748515297854340235284) (lf 2039929) (lf 2039929))) (node (node (lf 13892968591) (lf 85771570872336) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376620322978) (lf 1135043453861691476) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138553499295962) (lf 6051198663690790535176) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105595) (lf 8560181053094384680996) (lf 2105595) (lf 2105595))) (node (node (lf 87970997764232) (lf 8264979100320919928860) (lf 87970997764232) (lf 87970997764232)) (node (lf 1564847) (lf 6376062988) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 8117513223126915891208) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 7748515314347014651954) (lf 3195157) (lf 3195157))) (node (node (lf 10805813393) (lf 1116998268757737512) (lf 10805813393) (lf 10805813393)) (node (lf 7315628045) (lf 1099000915631702052) (lf 7315628045) (lf 7315628045)) (node (lf 62129856946281) (lf 909834881834975244) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293515) (lf 909834884116725828) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208351879) (lf 774708756574732316) (lf 11208351879) (lf 11208351879)) (node (lf 7315234853) (lf 16912449620) (lf 7315234853) (lf 7315234853)) (node (lf 66526963769429) (lf 1098987168514957382) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956283625) (lf 945837292856688660) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3422724115) (lf 105562780467216) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 860288693024784392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12986944728738600517664) (lf 7748371176069194350600) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658067577) (lf 9003001990056021557284) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627467) (lf 1134992876326518812) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 860278798225293332) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 909808493555515404) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 9002920932959310135346) (lf 3326245) (lf 3326245))) (node (node (lf 1351717) (lf 6862972516317008347180) (lf 1351717) (lf 1351717)) (node (lf 1974497) (lf 105014501408806) (lf 1974497) (lf 1974497)) (node (lf 7852679251) (lf 111057922768908) (lf 7852679251) (lf 7852679251)) (node (lf 3424599) (lf 1098986069003436100) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548869) (lf 3260771) (lf 8560280153176907939914) (lf 548869)) (node (lf 1035923583015338118) (lf 102266258800686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1089990970954113218) (lf 97863783407666) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867093) (lf 738671708655091732) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2885902347) (lf 1135001675037114412) (lf 2885902347) (lf 2885902347)) (node (lf 131403384938639) (lf 9150449853951027707962) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191345281055680184474) (lf 120952655151192) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 6789167521225479897124) (lf 16846250203) (lf 16846250203))) (node (node (lf 1243039678521843730) (lf 8265123208911926280208) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 138001260044443) (lf 81370235961356) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 7748434226463977652232) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 8560199068592405823526) (lf 3187075) (lf 3187075))) (node (node (lf 120957017759892) (lf 11677319208) (lf 120957017759892) (lf 120957017759892)) (node (lf 1908933) (lf 105013293449236) (lf 1908933) (lf 1908933)) (node (lf 16846250187) (lf 882796790993436684) (lf 16846250187) (lf 16846250187)) (node (lf 3277107) (lf 8560172056890246201400) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1089541) (lf 3539313) (lf 134148204101720) (lf 1089541)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 64327672078421) (lf 1004413780731969604) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986896951) (lf 8560090972305744085012) (lf 7986896951) (lf 7986896951))) (node (node (lf 1140973579) (lf 864793393975787578) (lf 1140973579) (lf 1140973579)) (node (lf 131954281660560) (lf 8265105228598277226574) (lf 131954281660560) (lf 131954281660560)) (node (lf 53332555767837) (lf 738665108095467528) (lf 53332555767837) (lf 53332555767837)) (node (lf 140754468946140) (lf 7231952429390097743908) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14429642899) (lf 105563585773596) (lf 14429642899) (lf 14429642899)) (node (lf 1423172670513840156) (lf 107764957872140) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 7315693637) (lf 882780299661443080) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 828755797172748330) (lf 3326217) (lf 3326217))) (node (node (lf 1237135) (lf 16912449576) (lf 1237135) (lf 1237135)) (node (lf 1053955576127045770) (lf 945846088077295652) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449731119) (lf 97863783038988) (lf 7449731119) (lf 7449731119)) (node (lf 3195205) (lf 8560280143281303289912) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 138551351017536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103367511432038939215052822) (lf 1098986069003329604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528305946681) (lf 882786898073387028) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 18143082815497) (lf 9150287701274697891856) (lf 18143082815497) (lf 18143082815497)) (node (lf 1499191) (lf 107764958093380) (lf 1499191) (lf 1499191)) (node (lf 138553499295900) (lf 666607517547266056) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105535) (lf 8117477209723059650596) (lf 2105535) (lf 2105535))) (node (node (lf 101165808386184) (lf 8043645193033766928412) (lf 101165808386184) (lf 101165808386184)) (node (lf 11806492703664705568800) (lf 127550328659980) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 1044909887320686600) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 882803390747803698) (lf 3375389) (lf 3375389))) (node (node (lf 1581217) (lf 1117005965339246632) (lf 1581217) (lf 1581217)) (node (lf 1695823) (lf 1004403883113906214) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 1044942872669356044) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3359055) (lf 8560235113882099269700) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 864780749122306076) (lf 13356032135) (lf 13356032135)) (node (lf 11611234469) (lf 138552827412566) (lf 11611234469) (lf 11611234469)) (node (lf 1549304248956297302) (lf 122609103208522) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153058410315284712) (lf 81371108933652) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3422773267) (lf 123154966773776) (lf 3422773267) (lf 3422773267)) (node (lf 9076653868811560468630) (lf 891787499385962504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821469) (lf 738665112927502344) (lf 17248821469) (lf 17248821469)) (node (lf 8658034801) (lf 8560054953404329705510) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 9298140883638609985564) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 801722103908155412) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860044840) (lf 81371108376588) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309863) (lf 945853785531105330) (lf 3309863) (lf 3309863))) (node (node (lf 10773348923200854310916) (lf 113261241024556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 131956429406352) (lf 882810541734133802) (lf 131956429406352) (lf 131956429406352)) (node (lf 8255332435) (lf 115455969345548) (lf 8255332435) (lf 8255332435)) (node (lf 3293529) (lf 909835983628353606) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 286739) (lf 3211625) (lf 1098989367538319434) (lf 286739)) (node (lf 22542605918217) (lf 131953073193006) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929206034056095482002) (lf 882806688410271800) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936101522781798484) (lf 747678907909849108) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11476885643) (lf 12483584058) (lf 11476885643) (lf 11476885643)) (node (lf 16174669997) (lf 9298167921729048674362) (lf 16174669997) (lf 16174669997)) (node (lf 1810525) (lf 134153237332056) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 8117333094534983532580) (lf 2072701) (lf 2072701))) (node (node (lf 10537312403) (lf 819740897712603164) (lf 10537312403) (lf 10537312403)) (node (lf 1126004372998013082) (lf 122606552645644) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990891) (lf 801715507710803976) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 1044926379995103270) (lf 3252619) (lf 3252619))) (node (node (lf 221199) (lf 927837185984806952) (lf 221199) (lf 221199)) (node (lf 127556637982856) (lf 860278799299035172) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727060930667) (lf 1098969576328445964) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506487) (lf 8560181064089500958776) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630585349) (lf 3277173) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 117660227125306) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327403610133) (lf 107764958036036) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130775) (lf 7305739396888977145876) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 981890282822516800) (lf 5301985295) (lf 5301985295)) (node (lf 63225878437907) (lf 1008923970718318676) (lf 63225878437907) (lf 63225878437907)) (node (lf 8389369941) (lf 882780298318807048) (lf 8389369941) (lf 8389369941)) (node (lf 1056879) (lf 828752498637864996) (lf 1056879) (lf 1056879))) (node (node (lf 10134659209) (lf 119857237147676) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 122608834625548) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 9002902895471056437256) (lf 6778560549) (lf 6778560549)) (node (lf 3408145) (lf 93465736839210) (lf 3408145) (lf 3408145))) (node (node (lf 1318945) (lf 1008906378532012072) (lf 1318945) (lf 1318945)) (node (lf 7315480645) (lf 122606553071652) (lf 7315480645) (lf 7315480645)) (node (lf 16175194287) (lf 909828284765110284) (lf 16175194287) (lf 16175194287)) (node (lf 3162439) (lf 9003056044246666379320) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 123159127523406) (lf 1417261) (lf 1417261)) (node (lf 1108007568553951430) (lf 945864779774967878) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445950943288) (lf 8560181044298291658772) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1224996691971768328) (lf 864770297587630096) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 101717107957911) (lf 666607518017028104) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 9002677715489687502856) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 945846087607533604) (lf 2056383) (lf 2056383))) (node (node (lf 3959644179) (lf 8043708243428550230044) (lf 3959644179) (lf 3959644179)) (node (lf 565315) (lf 12818677772) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 990866692060708872) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 891810588660383794) (lf 3473695) (lf 3473695))) (node (node (lf 303139) (lf 136347495596072) (lf 303139) (lf 303139)) (node (lf 16040714443) (lf 1004411579695415334) (lf 16040714443) (lf 16040714443)) (node (lf 16175194345) (lf 108857557303308) (lf 16175194345) (lf 16175194345)) (node (lf 3490127) (lf 1044942872669519940) (lf 3490127) (lf 3490127)))) (node (node (node (lf 22541129293829) (lf 105564055535656) (lf 22541129293829) (lf 22541129293829)) (node (lf 61026049810471) (lf 136354475212896) (lf 61026049810471) (lf 61026049810471)) (node (lf 104576584825608357357961290) (lf 1044957722653294666) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315186360) (lf 1044916484659019796) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10403094675) (lf 7084369458605781860368) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 1004418174752014344) (lf 66524279136297) (lf 66524279136297)) (node (lf 876645) (lf 7453232278088559411208) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 828753596807315494) (lf 8657838145) (lf 8657838145))) (node (node (lf 1946329101) (lf 783720896249823272) (lf 1946329101) (lf 1946329101)) (node (lf 12027736550504384708614) (lf 891794096455729172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016103) (lf 828752495148040204) (lf 16712016103) (lf 16712016103)) (node (lf 3162411) (lf 97863783350322) (lf 3162411) (lf 3162411))) (node (node (lf 1026915284114751620) (lf 123156845821996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033483997203) (lf 105014769680426) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577896691) (lf 7248478220) (lf 16577896691) (lf 16577896691)) (node (lf 3490139) (lf 9002956972751445442630) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 9003002015344788996178) (lf 1204357)) (node (lf 57727112241161) (lf 7084387489496965791790) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933972369429) (lf 1044936275599810616) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982863588) (lf 6567806583544469602324) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944059559947) (lf 14362894422) (lf 15944059559947) (lf 15944059559947)) (node (lf 12953428113) (lf 1116998268757901376) (lf 12953428113) (lf 12953428113)) (node (lf 53332555816989) (lf 122610311331932) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389566573) (lf 7231925407792333471780) (lf 8389566573) (lf 8389566573))) (node (node (lf 3691175955) (lf 1008892084880736284) (lf 3691175955) (lf 3691175955)) (node (lf 8389140539) (lf 93464864047116) (lf 8389140539) (lf 8389140539)) (node (lf 1990819) (lf 7453313342881852227592) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 9003001991155533185062) (lf 3318163) (lf 3318163))) (node (node (lf 1319063) (lf 12482723880) (lf 1319063) (lf 1319063)) (node (lf 7181393995) (lf 860288694903832612) (lf 7181393995) (lf 7181393995)) (node (lf 7584194605) (lf 93464394285068) (lf 7584194605) (lf 7584194605)) (node (lf 3350935) (lf 909828287046959160) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 96218878664843) (lf 138550948364346) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327135043605) (lf 1004423676336767044) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 8560117993903508357140) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 131952334995540) (lf 11745222795) (lf 11745222795)) (node (lf 11289920815357025861650) (lf 1117012562409111636) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 139103322218715) (lf 74772696367112) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 882795692824231972) (lf 1007711) (lf 1007711))) (node (node (lf 12416458901) (lf 138548935098396) (lf 12416458901) (lf 12416458901)) (node (lf 516143) (lf 115461539381260) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 8560199052099731406856) (lf 16443547845) (lf 16443547845)) (node (lf 3391763) (lf 1098971775352274986) (lf 3391763) (lf 3391763))) (node (node (lf 4362346513) (lf 105558753935400) (lf 4362346513) (lf 4362346513)) (node (lf 7315480589) (lf 90167202013220) (lf 7315480589) (lf 7315480589)) (node (lf 16040911023) (lf 1044936275599491084) (lf 16040911023) (lf 16040911023)) (node (lf 3293511) (lf 7748542345840383574084) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 837759150552727568) (lf 9597689991) (lf 9597689991)) (node (lf 3020251149) (lf 14630469716) (lf 3020251149) (lf 3020251149)) (node (lf 9076798001593970114710) (lf 990900776048754758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955257345633878072) (lf 909808495837659156) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319057) (lf 774698306382430224) (lf 1319057) (lf 1319057)) (node (lf 100617327796375) (lf 1004392885984198664) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 6789140484234552836104) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 90167201955876) (lf 1958111) (lf 1958111))) (node (node (lf 12550643867) (lf 963856087936303132) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 134148203995148) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1098953083654602760) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 7748542335944778924082) (lf 3195173) (lf 3195173))) (node (node (lf 1351843) (lf 1008926169741606952) (lf 1351843) (lf 1351843)) (node (lf 1843407) (lf 105014501244966) (lf 1843407) (lf 1843407)) (node (lf 1974505) (lf 945866977925742604) (lf 1974505) (lf 1974505)) (node (lf 3277139) (lf 990899677409542212) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1188972292932182020) (lf 11543273516) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 11745452175) (lf 138555109113976) (lf 11745452175) (lf 11745452175)) (node (lf 138003542139091) (lf 1099000918181838922) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 6789149506826970382372) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 8265006115321614434320) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 1044909887320743944) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 747672312182259720) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 9002839861568947552294) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127537679366701088780) (lf 864785690750451752) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14430036103) (lf 945837291984273428) (lf 14430036103) (lf 14430036103)) (node (lf 16712081641) (lf 945846087204503564) (lf 16712081641) (lf 16712081641)) (node (lf 3309867) (lf 9003001997752602951730) (lf 3309867) (lf 3309867))) (node (node (lf 56628540203047) (lf 6863008545114027376684) (lf 56628540203047) (lf 56628540203047)) (node (lf 63228026183699) (lf 882810542271004722) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880275) (lf 1098999263142838284) (lf 16577880275) (lf 16577880275)) (node (lf 3440993) (lf 1044943972449714246) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 1044946171204403274) (lf 90117)) (node (lf 127005338427527) (lf 1135001672419541036) (lf 127005338427527) (lf 127005338427527)) (node (lf 102158438020456222074355730) (lf 105015306551346) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007157) (lf 6789140490831622602772) (lf 2007157) (lf 2007157))) (node (node (lf 1138699) (lf 981879287706239020) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 1135007169977679926) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410684874907) (lf 115455969452114) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 8560036937906308562980) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 1116971880478834704) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 1098953083654496264) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 7231925392399170682888) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 8560172046994641551398) (lf 17248821441) (lf 17248821441))) (node (node (lf 990879889489084564) (lf 1080958476085461032) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13356277897) (lf 1004423673115541524) (lf 13356277897) (lf 13356277897)) (node (lf 7181262891) (lf 1098968476816801804) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 7748515317645549535288) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335435) (lf 3457393) (lf 1098999263142838360) (lf 1335435)) (node (lf 10920940896786378440740) (lf 117659958689846) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 46734814781461) (lf 1004411581708681284) (lf 46734814781461) (lf 46734814781461)) (node (lf 138555110105316) (lf 7748434233061047418900) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3020136461) (lf 16644595832) (lf 3020136461) (lf 3020136461)) (node (lf 131954281660588) (lf 1008919572671791182) (lf 131954281660588) (lf 131954281660588)) (node (lf 6241869853) (lf 134148204101727) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719069) (lf 8117369123332002562084) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1499287) (lf 6862972507520915324956) (lf 1499287) (lf 1499287)) (node (lf 8389140525) (lf 105015708942348) (lf 8389140525) (lf 8389140525)) (node (lf 7047258181) (lf 828737105475076104) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 801734198066298922) (lf 3227913) (lf 3227913))) (node (node (lf 1269903) (lf 15033172008) (lf 1269903) (lf 1269903)) (node (lf 129207314768011) (lf 1004411579561197604) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211047) (lf 909824986230177804) (lf 7584211047) (lf 7584211047)) (node (lf 3522881) (lf 1044936275599753272) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649227) (lf 123158187999296) (lf 102816082649227) (lf 102816082649227)) (node (lf 103367511432038939215151174) (lf 107759388057668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440295513) (lf 882786896731209748) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7600842263877932630150) (lf 7084252365015470014480) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089971177395601554) (lf 9298167939321234718810) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123160135155868) (lf 6567707497755597504520) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105591) (lf 9002902910864219226148) (lf 2105591) (lf 2105591))) (node (node (lf 101165808402580) (lf 9150422815860589019164) (lf 101165808402580) (lf 101165808402580)) (node (lf 1581121) (lf 14965997580) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 945830695786921992) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 882803389405626418) (lf 3277077) (lf 3277077))) (node (node (lf 12953329821) (lf 1135012667535654952) (lf 12953329821) (lf 12953329821)) (node (lf 1495245658788495372) (lf 860285396503117862) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 70926084186217) (lf 945863679390810124) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342667) (lf 9002920942854914785348) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355835527) (lf 10940022812) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 123159664394326) (lf 59926403915789) (lf 59926403915789)) (node (lf 12691900407449987498068) (lf 1099000917913403462) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 141303956283577) (lf 9002956945263654748180) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570207763) (lf 113259361976336) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 882810539452432392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095537184) (lf 738665111585325064) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067569) (lf 1044925280752042020) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 8265105201110486532124) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 1004393986301149204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044900) (lf 81369766199308) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 945853784188928050) (lf 3162407) (lf 3162407))) (node (node (lf 10773096719422698307588) (lf 100067101294636) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1843345) (lf 122606687453222) (lf 1843345) (lf 1843345)) (node (lf 7852679219) (lf 1098989367538040844) (lf 7852679219) (lf 7852679219)) (node (lf 3178841) (lf 909835982286176326) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 90119) (lf 3309923) (lf 990902975944425546) (lf 90119)) (node (lf 1035927981061849222) (lf 105564793733166) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981902380672499858) (lf 122607492759602) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389332) (lf 9002749779680795328532) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5033517067) (lf 11678277678) (lf 5033517067) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 1135009369000935482) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675162) (lf 127550328922200) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 7231889378995314442276) (lf 16846250171) (lf 16846250171))) (node (node (lf 1243039678052057092) (lf 9150593946049359642640) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 855786745484361882) (lf 122605478772748) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925351) (lf 801715506368626696) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 8560235097389424853030) (lf 3195139) (lf 3195139))) (node (node (lf 270351) (lf 819750793317302312) (lf 270351) (lf 270351)) (node (lf 1613961) (lf 81371108990996) (lf 1613961) (lf 1613961)) (node (lf 16846250155) (lf 909818389160312844) (lf 16846250155) (lf 16846250155)) (node (lf 3309875) (lf 882806689282687032) (lf 3309875) (lf 3309875)))) (node (node (node (lf 872488965) (lf 3424627) (lf 1044956067077619804) (lf 872488965)) (node (lf 32438747504683) (lf 138550679928886) (lf 32438747504683) (lf 32438747504683)) (node (lf 51133264076821) (lf 945863686705791044) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986667575) (lf 801722104780570644) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973575) (lf 1008908582051905594) (lf 1140973575) (lf 1140973575)) (node (lf 131954281644176) (lf 8265123242996786741326) (lf 131954281644176) (lf 131954281644176)) (node (lf 8389402717) (lf 747672307484426248) (lf 8389402717) (lf 8389402717)) (node (lf 139105000128732) (lf 828752497295687716) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 12282159239) (lf 113260167282716) (lf 12282159239) (lf 12282159239)) (node (lf 11658900736126495326236) (lf 107758515421196) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 7315693605) (lf 882780301003620360) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 882798992701292586) (lf 3244301) (lf 3244301))) (node (node (lf 1564823) (lf 837769590141796392) (lf 1564823) (lf 1564823)) (node (lf 1053962173196812426) (lf 1004418176631062564) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194347) (lf 1098976173398310924) (lf 16175194347) (lf 16175194347)) (node (lf 3260741) (lf 990893080339775544) (lf 3260741) (lf 3260741)))) (node (node (node (lf 882795696851320965) (lf 3359103) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 8633859947400709554314) (lf 13825114190) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038389123694614) (lf 1099000917779185732) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 70926621024345) (lf 9002893894868871446548) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1224988445433233416) (lf 774698303698042896) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 122609640030271) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 8117233999950018412552) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 8560199067492894195748) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 8265006121918684200988) (lf 1269787) (lf 1269787)) (node (lf 12953526433) (lf 127556167467020) (lf 12953526433) (lf 12953526433)) (node (lf 16040927463) (lf 74774039166984) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 9002893911361545863218) (lf 3391773) (lf 3391773))) (node (node (lf 1843361) (lf 117653516222504) (lf 1843361) (lf 1843361)) (node (lf 12322920488879339945998) (lf 882810541465698342) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723052) (lf 107759387836428) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3408207) (lf 945863681135755332) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7305658333200028598407) (lf 1008892084880695324) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611226276) (lf 123159932829786) (lf 11611226276) (lf 11611226276)) (node (lf 1549304248956297300) (lf 1004423676739420234) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 9445854497302812360888) (lf 1098959680724205588) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570453523) (lf 131951059927056) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 1004411577682149384) (lf 1515577) (lf 1515577)) (node (lf 15101304993) (lf 9002749773083725561864) (lf 15101304993) (lf 15101304993)) (node (lf 8658034785) (lf 9002776811174164250662) (lf 8658034785) (lf 8658034785))) (node (node (lf 1946378253) (lf 9150593952646429409308) (lf 1946378253) (lf 1946378253)) (node (lf 12027736550504854511682) (lf 882810540257738772) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860028456) (lf 1098959680723648524) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326247) (lf 9002956961756329164850) (lf 3326247) (lf 3326247))) (node (node (lf 94569074278532) (lf 11543412780) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728595) (lf 882798991828877354) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 1098993765584617484) (lf 8255332403) (lf 8255332403)) (node (lf 3342681) (lf 9002920943954426413126) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 990907372917162066) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 136351119769646) (lf 57727112241189) (lf 57727112241189)) (node (lf 51133264076883) (lf 1004410481391730744) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724936103172250566740) (lf 8560036929110215540756) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13624369291) (lf 12886237248) (lf 13624369291) (lf 13624369291)) (node (lf 12953444497) (lf 9298276008120105762874) (lf 12953444497) (lf 12953444497)) (node (lf 53332555817045) (lf 134155384815704) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615733) (lf 8560054952304818077732) (lf 8389615733) (lf 8389615733))) (node (node (lf 10537312389) (lf 837755296490520604) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 105014500835340) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 9002812823478508863496) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 91266713583654) (lf 3260675) (lf 3260675))) (node (node (lf 188431) (lf 1008901980485435432) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 747687704472633380) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 828755793682972684) (lf 7584194661) (lf 7584194661)) (node (lf 3244349) (lf 909828285704781880) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1409392645) (lf 3309941) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 123157785346106) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045637) (lf 107758515585092) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 7748461254658811691028) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 1008911880586788928) (lf 9731956875) (lf 9731956875)) (node (lf 11289668611578869858322) (lf 1117010363385823316) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6241820701) (lf 891787497707765768) (lf 6241820701) (lf 6241820701)) (node (lf 1056863) (lf 9002839860469435924516) (lf 1056863) (lf 1056863))) (node (node (lf 12416376981) (lf 123155772080156) (lf 12416376981) (lf 12416376981)) (node (lf 532543) (lf 111063492804620) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 7748542312855034740744) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 990885383758381098) (lf 3457297) (lf 3457297))) (node (node (lf 2214830097) (lf 864793387331960872) (lf 2214830097) (lf 2214830097)) (node (lf 5033730061) (lf 990882084351082532) (lf 5033730061) (lf 5033730061)) (node (lf 16040943823) (lf 945857082320945164) (lf 16040943823) (lf 16040943823)) (node (lf 3211591) (lf 1098979471933669432) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764852231) (lf 734172510832263184) (lf 4764852231) (lf 4764852231)) (node (lf 3020251173) (lf 136353267253326) (lf 3020251173) (lf 3020251173)) (node (lf 999917328870719638) (lf 1004418178912763974) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445950812216) (lf 891794097328144404) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731956873) (lf 1008885487810969616) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669491) (lf 1004384089891045384) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 6125057697579801018376) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 9002956954059747770404) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 8265069172313467502620) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 7248535564) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 9003001974662858768392) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 8117459203021131530290) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 138546787287080) (lf 319523) (lf 319523)) (node (lf 13893197967) (lf 1004413778718703654) (lf 13893197967) (lf 13893197967)) (node (lf 16175194345) (lf 1044943972181000204) (lf 16175194345) (lf 16175194345)) (node (lf 3539279) (lf 107759388000324) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1188959098322862084) (lf 119857706909736) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11142328850567594852366) (lf 138553498501216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357961242) (lf 111063493083210) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410180968632) (lf 9003056024455457079316) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013707411) (lf 7896026197850478526480) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 74773166751752) (lf 66524816023593) (lf 66524816023593)) (node (lf 942181) (lf 747672310840082440) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 8117396146029278461990) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 11543085096) (lf 51129237020685) (lf 51129237020685)) (node (lf 14430101703) (lf 1004411578487455764) (lf 14430101703) (lf 14430101703)) (node (lf 136905372803301) (lf 882795691481792524) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195179) (lf 1098976173398622258) (lf 3195179) (lf 3195179))) (node (node (lf 1368103) (lf 131952938975276) (lf 1368103) (lf 1368103)) (node (lf 63227623530515) (lf 93465736896554) (lf 63227623530515) (lf 63227623530515)) (node (lf 16846332147) (lf 134148203937804) (lf 16846332147) (lf 16846332147)) (node (lf 3318163) (lf 990900775847395398) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 9003056058540317540434) (lf 1335429)) (node (lf 31338833158153) (lf 9297996778346138517550) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132995625029) (lf 105015709368376) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863588) (lf 765693307761541140) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140957195) (lf 15033172003) (lf 1140957195) (lf 1140957195)) (node (lf 16174817453) (lf 1135012667535818816) (lf 16174817453) (lf 16174817453)) (node (lf 6241869909) (lf 1099000919389798492) (lf 6241869909) (lf 6241869909)) (node (lf 8389566557) (lf 7305712384087305895972) (lf 8389566557) (lf 8389566557))) (node (node (lf 5838659603) (lf 1116978477548240924) (lf 5838659603) (lf 5838659603)) (node (lf 3959791645) (lf 122606955347980) (lf 3959791645) (lf 3959791645)) (node (lf 8929278100447367282850) (lf 7748461248061741924360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 1044926380263669798) (lf 3326211) (lf 3326211))) (node (node (lf 1319055) (lf 12885426216) (lf 1319055) (lf 1319055)) (node (lf 58829174300683) (lf 882810541331480612) (lf 58829174300683) (lf 58829174300683)) (node (lf 8389500973) (lf 1044928579017981964) (lf 8389500973) (lf 8389500973)) (node (lf 3375425) (lf 945857082723811384) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 113262583201856) (lf 129204361732267) (lf 129204361732267)) (node (lf 1761367) (lf 1044942878508122180) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 828743702544842772) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 1080983768276009050) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 1080987063388209236) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709890977949) (lf 1044909887320064008) (lf 123709890977949) (lf 123709890977949)) (node (lf 974959) (lf 8560172045895129923620) (lf 974959) (lf 974959))) (node (node (lf 12416360585) (lf 7084369465202851627036) (lf 12416360585) (lf 12416360585)) (node (lf 1581247) (lf 115455096930316) (lf 1581247) (lf 1581247)) (node (lf 16443547813) (lf 909801898767892488) (lf 16443547813) (lf 16443547813)) (node (lf 3424531) (lf 7231952437086679138354) (lf 3424531) (lf 3424531))) (node (node (lf 6509830161) (lf 963875879145439272) (lf 6509830161) (lf 6509830161)) (node (lf 7315628101) (lf 122606553235492) (lf 7315628101) (lf 7315628101)) (node (lf 16040714415) (lf 101162317971468) (lf 16040714415) (lf 16040714415)) (node (lf 3342663) (lf 909834882774548548) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134560903) (lf 864780748316999696) (lf 10134560903) (lf 10134560903)) (node (lf 7315234859) (lf 15033172052) (lf 7315234859) (lf 7315234859)) (node (lf 53332287348821) (lf 1044943972181205062) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775554793) (lf 945837291514511380) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1204243) (lf 7895981161854204739600) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 860278797419986952) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 7231862342004387381256) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 1098968476817227812) (lf 1958079) (lf 1958079))) (node (node (lf 14698127515) (lf 981870486714220572) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 134155384815628) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 738671705165299724) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 909824987169898546) (lf 3227941) (lf 3227941))) (node (node (lf 1368227) (lf 1117015860944044072) (lf 1368227) (lf 1368227)) (node (lf 1974479) (lf 122606687289382) (lf 1974479) (lf 1974479)) (node (lf 2105585) (lf 111056580591628) (lf 2105585) (lf 2105585)) (node (lf 3293523) (lf 9003002007648207601732) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9731907719) (lf 837764099630121004) (lf 9731907719) (lf 9731907719)) (node (lf 16040452267) (lf 7084387493895012302902) (lf 16040452267) (lf 16040452267)) (node (lf 121510733439131) (lf 115455096979538) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 7231871364596804927524) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 9150449830861283524624) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 105012488142856) (lf 16711688377) (lf 16711688377)) (node (lf 942187) (lf 9002758780282980319240) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 7453367402570055188518) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230805) (lf 927836086473162792) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023109831) (lf 1004418175557320724) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465828) (lf 90165859352588) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326251) (lf 9003056040948131495986) (lf 3326251) (lf 3326251))) (node (node (lf 88859811084653856798556166) (lf 7896071249239915102252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020456222141603906) (lf 882803389875388466) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 127550597431308) (lf 16577880243) (lf 16577880243)) (node (lf 3473761) (lf 9003056051943247773766) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 111057922883658) (lf 155653)) (node (lf 819750800901554310) (lf 8855446056262632734764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410953375891) (lf 97862910935090) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306159701) (lf 7231862348601457147924) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 2885787659) (lf 1008900885470511148) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 864793388674187322) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407790235) (lf 122609640243282) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 747687705345048612) (lf 16846315739) (lf 16846315739))) (node (node (lf 1243008891726479364) (lf 8265105194513416765456) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 138001260109995) (lf 1099000913752653832) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 7305712368694143107080) (lf 1990885) (lf 1990885)) (node (lf 9482761497348356702400) (lf 882796793678037030) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 120957017759898) (lf 1116987273641295912) (lf 120957017759898) (lf 120957017759898)) (node (lf 1908935) (lf 1044916484390510612) (lf 1908935) (lf 1908935)) (node (lf 16040943819) (lf 765703198936973324) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 882806687940509752) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335443) (lf 3482023) (lf 127550597431384) (lf 1335443)) (node (lf 10920940896786378440712) (lf 123157516910646) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 64327135158293) (lf 909834889686761540) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 801722103438393364) (lf 8121147479) (lf 8121147479))) (node (node (lf 80999653353768227677749252) (lf 16912769148) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131953073684624) (lf 1117005965339295822) (lf 131953073684624) (lf 131953073684624)) (node (lf 6510321749) (lf 134155384815724) (lf 6510321749) (lf 6510321749)) (node (lf 1153060609606975708) (lf 8560090981101837107236) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1761431) (lf 100066027552796) (lf 1761431) (lf 1761431)) (node (lf 8389140509) (lf 101161445556236) (lf 8389140509) (lf 8389140509)) (node (lf 7047258149) (lf 9002839845076273135624) (lf 7047258149) (lf 7047258149)) (node (lf 3260681) (lf 7231952432688632627242) (lf 3260681) (lf 3260681))) (node (node (lf 1564827) (lf 16107044904) (lf 1564827) (lf 1564827)) (node (lf 1053962173398212802) (lf 909817291058266148) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 97862440861708) (lf 7584211023) (lf 7584211023)) (node (lf 3547567) (lf 101162318233656) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 129205167055019) (lf 131954281152576) (lf 129205167055019) (lf 129205167055019)) (node (lf 103366625961301253300994070) (lf 122608700719172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528306077785) (lf 8117450179329202356244) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1187857) (lf 702640712344371216) (lf 1187857) (lf 1187857)) (node (lf 1089973376418857106) (lf 9298240000213807661152) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1135030266232520860) (lf 6789068426640514777096) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 7748542328248197529636) (lf 2105583) (lf 2105583))) (node (node (lf 101165137297544) (lf 9297996768450533867548) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362543137) (lf 120952655151116) (lf 4362543137) (lf 4362543137)) (node (lf 7047274535) (lf 9002956938666584981512) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 8117450195821876772914) (lf 3293461) (lf 3293461))) (node (node (lf 15100813469) (lf 113255335444520) (lf 15100813469) (lf 15100813469)) (node (lf 1495254456089526284) (lf 1004400584578973734) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 13577380161132323242088) (lf 107758045659148) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391821) (lf 945863679793578052) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (node (lf 7315234829) (lf 131955757547606) (lf 7315234829) (lf 7315234829)) (node (lf 1549291054346977364) (lf 1004418179181199434) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905641238713) (lf 990873288056700948) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422740499) (lf 9664364560) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 882780300131205128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695200) (lf 8117306057544056471560) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 9003056033251550101540) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698373275) (lf 9150548916650155622428) (lf 14698373275) (lf 14698373275)) (node (lf 125357547602052) (lf 1004396185324437524) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282160193960349040680) (lf 990873288056143884) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211559) (lf 8117513246216660074546) (lf 3211559) (lf 3211559))) (node (node (lf 88255274378863047984037892) (lf 102266124582956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1974417) (lf 1098983323579875366) (lf 1974417) (lf 1974417)) (node (lf 7986896979) (lf 115454627168268) (lf 7986896979) (lf 7986896979)) (node (lf 3211609) (lf 8117477228414757322822) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 155655) (lf 3342691) (lf 9003002010946742485066) (lf 155655)) (node (lf 8486322024707295297670) (lf 11677630510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089988771729391762) (lf 1099000916571226162) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936103172250681444) (lf 7231871355800711905300) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476787339) (lf 837765192699297838) (lf 11476787339) (lf 11476787339)) (node (lf 12953444525) (lf 8265123232001670463546) (lf 12953444525) (lf 12953444525)) (node (lf 9224371956933029609626) (lf 12818677848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 7748398213060121411620) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981046450943836164) (lf 774704900767809564) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1126004372998078634) (lf 105014366601228) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990887) (lf 8117369107938839773192) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 9002956955159259398182) (lf 3219847) (lf 3219847))) (node (node (lf 516129) (lf 837765192095219752) (lf 516129) (lf 516129)) (node (lf 15637979273) (lf 122605479493652) (lf 15637979273) (lf 15637979273)) (node (lf 15772246187) (lf 1044926379994693644) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 9002893914660080746552) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3178869) (lf 9003056064037875679324) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 105565599039546) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 64327403610181) (lf 945863680263340100) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130803) (lf 9002812830075578630164) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 1080966176089964602) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 8855419053356566134862) (lf 1466419) (lf 1466419)) (node (lf 6510321693) (lf 765686706262343688) (lf 6510321693) (lf 6510321693)) (node (lf 140754468896988) (lf 8117396144929766834212) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 14429642887) (lf 10469670940) (lf 14429642887) (lf 14429642887)) (node (lf 1423205655862673436) (lf 122608700391436) (lf 1423205655862673436) (lf 1423205655862673436)) (node (lf 7852564549) (lf 9002893888271801679880) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 9002893906963499352106) (lf 3260685) (lf 3260685))) (node (node (lf 1826967) (lf 864791188308672552) (lf 1826967) (lf 1826967)) (node (lf 8634058124478159274122) (lf 105014367027236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 882806686598234124) (lf 16175194343) (lf 16175194343)) (node (lf 3293509) (lf 9003002001051137835064) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 117661569302606) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 135804116164807) (lf 909835982755938374) (lf 135804116164807) (lf 135804116164807)) (node (lf 66527500640313) (lf 7748524305053594992660) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1224996691971784716) (lf 9664004112) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93696104730989123407757334) (lf 74773166129160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 8559955857719852957704) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 909817291930681380) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 9150449837458353291292) (lf 3959660571) (lf 3959660571)) (node (lf 17248559289) (lf 127550328922124) (lf 17248559289) (lf 17248559289)) (node (lf 16577798375) (lf 1098953083654438920) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 7453376416366379712562) (lf 3359007) (lf 3359007))) (node (node (lf 12953329809) (lf 119852807913512) (lf 12953329809) (lf 12953329809)) (node (lf 12322920488879339913230) (lf 882796792805621798) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723048) (lf 1098986069003108364) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3440975) (lf 9002956971651933814852) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1122313) (lf 1335336) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 136354072559706) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 1044946177043005514) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 990873289130475540) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 82814444134824463330082835) (lf 136349106503696) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953558569) (lf 909801897895477256) (lf 35737953558569) (lf 35737953558569)) (node (lf 1153045214564941984) (lf 6272640657369000624136) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 7231925408891845099558) (lf 8657969249) (lf 8657969249))) (node (node (lf 18143888187405) (lf 9298167905236374257692) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027664488512300269574) (lf 882786897200971796) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803303) (lf 747687700647411724) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375401) (lf 990889780731117618) (lf 3375401) (lf 3375401))) (node (node (lf 125355869642914) (lf 117659287601196) (lf 125355869642914) (lf 125355869642914)) (node (lf 50033618231379) (lf 1004410480452206634) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 120952453791756) (lf 7718199347) (lf 7718199347)) (node (lf 3359067) (lf 945864779305205830) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 115455969394770) (lf 1106053)) (node (lf 31338833174537) (lf 138550143057966) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933972369477) (lf 1004411580903374904) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028083) (lf 747678909252026388) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624500363) (lf 688163) (lf 13624500363) (lf 13624500363)) (node (lf 16174817455) (lf 981890277923520576) (lf 16174817455) (lf 16174817455)) (node (lf 6510321755) (lf 1044956066809110620) (lf 6510321755) (lf 6510321755)) (node (lf 8389615725) (lf 765702103854563364) (lf 8389615725) (lf 8389615725))) (node (node (lf 85771907383428) (lf 864776894657396764) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362559533) (lf 122606686879756) (lf 4362559533) (lf 4362559533)) (node (lf 1925283) (lf 7231952413996934955016) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 1098969576328855590) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614215221262) (lf 1116988373152940072) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6107553867) (lf 1004393987374891044) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 882798990016725004) (lf 8389533805) (lf 8389533805)) (node (lf 3277117) (lf 8117477220718175928376) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483134469) (lf 3342709) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 131953878499386) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132995510293) (lf 122608700555332) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 828743701202665492) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 1080969474624847936) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357227327522) (lf 1135024762163740756) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725718556701) (lf 909801896485683208) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 7453367401470543560740) (lf 1007735) (lf 1007735))) (node (node (lf 12416376969) (lf 131951865233436) (lf 12416376969) (lf 12416376969)) (node (lf 516155) (lf 111057050353676) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 909801897425715208) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 1044928579286925354) (lf 3490065) (lf 3490065))) (node (node (lf 4362346525) (lf 1008908577555300392) (lf 4362346525) (lf 4362346525)) (node (lf 7315628107) (lf 1044940127917113380) (lf 7315628107) (lf 7315628107)) (node (lf 16040943791) (lf 101160975794188) (lf 16040943791) (lf 16040943791)) (node (lf 3227975) (lf 7453376426261984362564) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764917767) (lf 774708755769425936) (lf 4764917767) (lf 4764917767)) (node (lf 24741897609229) (lf 138552290541646) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568553951382) (lf 108858027212870) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643491687329514818043960) (lf 9002902902068126203924) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1187983) (lf 1116971880478474256) (lf 1187983) (lf 1187983)) (node (lf 101717107859607) (lf 860277697908342792) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 6272631650169745866760) (lf 1843423) (lf 1843423)) (node (lf 2023647) (lf 990882084149723172) (lf 2023647) (lf 2023647))) (node (node (lf 10537361555) (lf 8855364982673246896156) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 14966161420) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1044909887589253128) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 8560181060790966075442) (lf 3522847) (lf 3522847))) (node (node (lf 352291) (lf 1008923970718318632) (lf 352291) (lf 352291)) (node (lf 16040714383) (lf 945860936248999974) (lf 16040714383) (lf 16040714383)) (node (lf 1974511) (lf 108858899480588) (lf 1974511) (lf 1974511)) (node (lf 3162451) (lf 1098986069003272260) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740061023700435124228) (lf 131952334995496) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328850567594819598) (lf 136355548954736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357895706) (lf 111057922941002) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 1098959680724369428) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 9150404794865009737744) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 122604674023432) (lf 12953526455) (lf 12953526455)) (node (lf 827427) (lf 8117315064743311228936) (lf 827427) (lf 827427)) (node (lf 17249050865) (lf 8560118003799113007142) (lf 17249050865) (lf 17249050865))) (node (node (lf 6241361941) (lf 819749693805658152) (lf 6241361941) (lf 6241361941)) (node (lf 13893165191) (lf 909808494965243924) (lf 13893165191) (lf 13893165191)) (node (lf 16175145189) (lf 891802890870751244) (lf 16175145189) (lf 16175145189)) (node (lf 3244331) (lf 8560280139982768406578) (lf 3244331) (lf 3244331))) (node (node (lf 30239724216359) (lf 136350985551916) (lf 30239724216359) (lf 30239724216359)) (node (lf 63228026216531) (lf 122606955888682) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 1044956066809085964) (lf 16443662547) (lf 16443662547)) (node (lf 3375457) (lf 108858899628102) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1098993765584830546) (lf 1138823)) (node (lf 57728185999397) (lf 102266795671606) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327672045651) (lf 122607895412792) (lf 64327672045651) (lf 64327672045651)) (node (lf 138555110105330) (lf 7231925398996240449556) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 24740957921293) (lf 15033172035) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174653585) (lf 8265123235300205346880) (lf 16174653585) (lf 16174653585)) (node (lf 68725718605909) (lf 127550597431391) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389501021) (lf 7453286336677250744356) (lf 8389501021) (lf 8389501021))) (node (node (lf 5838921751) (lf 1134992876326158364) (lf 5838921751) (lf 5838921751)) (node (lf 8389091373) (lf 105015306240012) (lf 8389091373) (lf 8389091373)) (node (lf 1876069) (lf 828737104132898824) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 9003056034351061729318) (lf 3350935) (lf 3350935))) (node (node (lf 1564833) (lf 13825065000) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 882795693293994020) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623630630956) (lf 93465736462348) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3440961) (lf 945857084065988664) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431499) (lf 12885590080) (lf 102815948431499) (lf 102815948431499)) (node (lf 48934106587207) (lf 1044942872669577284) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 9002839851673342902292) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 1135039058432458864) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 1117015860944044116) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103053766813) (lf 74774038544392) (lf 139103053766813) (lf 139103053766813)) (node (lf 909407) (lf 882795694166409252) (lf 909407) (lf 909407))) (node (node (lf 12416458889) (lf 9150404801462079504412) (lf 12416458889) (lf 12416458889)) (node (lf 1564859) (lf 122609640030220) (lf 1564859) (lf 1564859)) (node (lf 15369543845) (lf 9002920909869565952008) (lf 15369543845) (lf 15369543845)) (node (lf 3522835) (lf 7305793456577180106802) (lf 3522835) (lf 3522835))) (node (node (lf 6510092321) (lf 981890277923356712) (lf 6510092321) (lf 6510092321)) (node (lf 6241689613) (lf 1098983323445657636) (lf 6241689613) (lf 6241689613)) (node (lf 8855513644349823500462) (lf 1098979471933243404) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162443) (lf 8117477227315245695044) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 1080953530431176720) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964941) (lf 16107044948) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526426882133) (lf 108858899685446) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775554745) (lf 8117513229723985657876) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1543675923) (lf 9150359758868735950864) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418967) (lf 1004393985495842824) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843297) (lf 7305649318299359805448) (lf 1843297) (lf 1843297)) (node (lf 9445859000902036996286) (lf 8560280132286187012132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 1008892084881096732) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 738671709124853780) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 828743699054886924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 8560199075189475590194) (lf 3260709) (lf 3260709))) (node (node (lf 1400995) (lf 1135030259721961512) (lf 1400995) (lf 1400995)) (node (lf 1695889) (lf 1044940128051331110) (lf 1695889) (lf 1695889)) (node (lf 1990771) (lf 990902974870536204) (lf 1990771) (lf 1990771)) (node (lf 3342675) (lf 1044942872938086468) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1122439) (lf 864785697394393132) (lf 1122439) (lf 1122439)) (node (lf 11745419407) (lf 9297996782744185028662) (lf 11745419407) (lf 11745419407)) (node (lf 138003542139083) (lf 122609640079442) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 7453232293481722200100) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 7896134284241535614992) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 74774039224328) (lf 136352328261814) (lf 136352328261814)) (node (lf 942115) (lf 6789167505832317108232) (lf 942115) (lf 942115)) (node (lf 17249018081) (lf 7748515307749944885286) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506840682645) (lf 94563637493800) (lf 121506840682645) (lf 121506840682645)) (node (lf 127007486173319) (lf 105013293285396) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925227) (lf 990882084149297164) (lf 1925227) (lf 1925227)) (node (lf 3391789) (lf 1098976173398786098) (lf 3391789) (lf 3391789))) (node (node (lf 88859811120682653817520134) (lf 7896134299634698403884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102157552558725185994768402) (lf 1004410480989077554) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 1099005860212703244) (lf 16846315731) (lf 16846315731)) (node (lf 3490145) (lf 1098987168515063878) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3228003) (lf 1098989367538155594) (lf 286725)) (node (lf 1035927981531652258) (lf 9298167914032467279916) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 133605361344659) (lf 122607492595762) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329415253) (lf 7748371182666264117268) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5033271307) (lf 1080958479508570156) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 8265006138411358617658) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675210) (lf 1099000918718709842) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 9002758795676143108132) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981046450943836164) (lf 9150548910053085855760) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001260109979) (lf 105013292728332) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 7453286321284087955464) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 9002893904764476096550) (lf 3162371) (lf 3162371))) (node (node (lf 120956816408724) (lf 1135001672419213352) (lf 120956816408724) (lf 120956816408724)) (node (lf 1630345) (lf 81371108728852) (lf 1630345) (lf 1630345)) (node (lf 16040943787) (lf 828753594659684364) (lf 16040943787) (lf 16040943787)) (node (lf 3227955) (lf 8117450199120411656248) (lf 3227955) (lf 3227955)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 1099005860212703320) (lf 7158066364012550996100)) (node (lf 10920940896786378424328) (lf 131953610063926) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 51133264076869) (lf 909834883244310596) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147447) (lf 8117369114535909539860) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (node (lf 1080969475363537040) (lf 8043744299713359953998) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 68725987057749) (lf 666607512983797768) (lf 68725987057749) (lf 68725987057749)) (node (lf 140754468946164) (lf 9002812838871671652388) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12282159251) (lf 102265050841116) (lf 12282159251) (lf 12282159251)) (node (lf 8388976669) (lf 122607894986764) (lf 8388976669) (lf 8388976669)) (node (lf 7852630117) (lf 7453367386077380771848) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 828755795830571050) (lf 3293449) (lf 3293449))) (node (node (lf 1826971) (lf 16643981352) (lf 1826971) (lf 1826971)) (node (lf 981897982089117834) (lf 1004413778584485924) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 1044932977064558604) (lf 7584210991) (lf 7584210991)) (node (lf 3178821) (lf 1098979471933505592) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 129204361715851) (lf 136352327729216) (lf 129204361715851) (lf 129204361715851)) (node (lf 103367511432038939215151126) (lf 1098986074036666436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077753) (lf 8560172037099036901396) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9346855575561) (lf 8264843985735028801552) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 122605479125012) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138553297944732) (lf 7231790284410349322248) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105567) (lf 909817290588504100) (lf 2105567) (lf 2105567))) (node (node (lf 101165808402568) (lf 864776895999770652) (lf 101165808402568) (lf 101165808402568)) (node (lf 8657575993) (lf 122610311200780) (lf 8657575993) (lf 8657575993)) (node (lf 7986798663) (lf 990866690986934280) (lf 7986798663) (lf 7986798663)) (node (lf 3326229) (lf 8560172053591711318066) (lf 3326229) (lf 3326229))) (node (node (lf 1319057) (lf 1008919572671741992) (lf 1319057) (lf 1319057)) (node (lf 1495254456089477132) (lf 860288695038050342) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 13577380161132323242088) (lf 990899676335603724) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490125) (lf 8117513256112264724548) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355901063) (lf 837759151358033948) (lf 13355901063) (lf 13355901063)) (node (lf 11068532857727317475340) (lf 136353804124246) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1549304248486510676) (lf 111057050468426) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 141303956185273) (lf 1044916484390453268) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570224147) (lf 117657408552976) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651826838) (lf 1004410478170505224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450662432) (lf 8560027915313891016712) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067521) (lf 1098968476817391652) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 8265123215508996046876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 801722101760671764) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004648) (lf 1044916484389896204) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227943) (lf 8560235103986494619698) (lf 3227943) (lf 3227943))) (node (node (lf 10773348921001831055364) (lf 105564659515436) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16175079569) (lf 1099000915765919782) (lf 16175079569) (lf 16175079569)) (node (lf 7986896947) (lf 1044950569250865164) (lf 7986896947) (lf 7986896947)) (node (lf 3277145) (lf 8560199086184591867974) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3178857) (lf 1044946171472969802) (lf 155659)) (node (lf 31338833174565) (lf 123156980039726) (lf 31338833174565) (lf 31338833174565)) (node (lf 1089990970752647314) (lf 882810542673657912) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724918087124272316500) (lf 7748380189865518874644) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13624270987) (lf 12215148598) (lf 13624270987) (lf 13624270987)) (node (lf 11745468561) (lf 9298140900131284402234) (lf 11745468561) (lf 11745468561)) (node (lf 9224371956382669815962) (lf 7248535640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 765702102512386084) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1243039678521843716) (lf 10469310492) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1126004372998078618) (lf 90166329114636) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892515) (lf 8560090965708674318344) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 990883183661350950) (lf 3227907) (lf 3227907))) (node (node (lf 221207) (lf 864786790262095912) (lf 221207) (lf 221207)) (node (lf 1908873) (lf 1099000914557960212) (lf 1908873) (lf 1908873)) (node (lf 1126030764498567338) (lf 91266713174028) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424567) (lf 891813887195267128) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3195253) (lf 1099005860212736104) (lf 2483101701)) (node (lf 90068884532267570048622626) (lf 12482936890) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 48933972254741) (lf 1004418178778546244) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 7231952420594004721684) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 927847087293972544) (lf 5301739535) (lf 5301739535)) (node (lf 32439284424723) (lf 9298140911126400680014) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725987057693) (lf 828737101985054728) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 8560118002699601379364) (lf 1056887) (lf 1056887))) (node (node (lf 14429905047) (lf 117658213859356) (lf 14429905047) (lf 14429905047)) (node (lf 1423205656265326620) (lf 108858027065356) (lf 1423205656265326620) (lf 1423205656265326620)) (node (lf 7852564517) (lf 7453376393276635529224) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 8560199070791429079082) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627507527822) (lf 100061195714600) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241738821) (lf 90166329540644) (lf 6241738821) (lf 6241738821)) (node (lf 16175194319) (lf 891813885987192844) (lf 16175194319) (lf 16175194319)) (node (lf 3342661) (lf 1044936275868319800) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 119860592590926) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118211661586583) (lf 1004413780866187334) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943320) (lf 891794095985967124) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1224996691971784712) (lf 819734300642836496) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101717107957927) (lf 122604673400840) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 666607518889443336) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 9002920925262728740900) (lf 2056415) (lf 2056415))) (node (node (lf 6107144219) (lf 7896134290838605381660) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231119008) (lf 127558314950668) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257863) (lf 8560280116893024223240) (lf 15638257863) (lf 15638257863)) (node (lf 3408159) (lf 7748524321546269409330) (lf 3408159) (lf 3408159))) (node (node (lf 15101075617) (lf 123151745450024) (lf 15101075617) (lf 15101075617)) (node (lf 13893198023) (lf 1004410480183771174) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200706664) (lf 909835981346619404) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3457359) (lf 990899676335767620) (lf 3457359) (lf 3457359)))) (node (node (node (lf 22541129293831) (lf 102265520603176) (lf 22541129293831) (lf 22541129293831)) (node (lf 25841409253391) (lf 131956428636256) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398278219) (lf 1044946171204460618) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933496) (lf 9003001981259928535060) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10134659219) (lf 138548129792016) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 945830694914506760) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 6789149491433807593480) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 7231952430489609371686) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830093) (lf 9298275991627431346204) (lf 2214830093) (lf 2214830093)) (node (lf 12027736546106338197510) (lf 1004410478975811604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145191) (lf 765702099425329164) (lf 16175145191) (lf 16175145191)) (node (lf 3424553) (lf 1044932977064869938) (lf 3424553) (lf 3424553))) (node (node (lf 125355399856260) (lf 119858310889516) (lf 125355399856260) (lf 125355399856260)) (node (lf 63228026200147) (lf 1004411579963850794) (lf 63228026200147) (lf 63228026200147)) (node (lf 111830139851395719213236274) (lf 127550328864780) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3391835) (lf 8560235114981610897478) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1098993765584666706) (lf 1138821)) (node (lf 57728185999399) (lf 6863008546213539004462) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327403610195) (lf 1044940129259290680) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028069) (lf 9002758786880050085908) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 909820593553129611) (lf 688195) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 16174669969) (lf 1008911876090396736) (lf 16174669969) (lf 16174669969)) (node (lf 68725987057755) (lf 120953527591004) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 9002776810074652622884) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 85767544438812) (lf 1237015) (lf 1237015)) (node (lf 4362559517) (lf 105014769303564) (lf 4362559517) (lf 4362559517)) (node (lf 1990851) (lf 7305739390291907379208) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 8560280133385698639910) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 12214255656) (lf 1319067) (lf 1319067)) (node (lf 7181295691) (lf 1004400584444756004) (lf 7181295691) (lf 7181295691)) (node (lf 68727060930605) (lf 945849385739436044) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309885) (lf 8560199078488010473528) (lf 3309885) (lf 3309885)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 136351925076026) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327672045589) (lf 990899676537126980) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 8117396136133673811988) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 1080977171206242382) (lf 11745239183) (lf 11745239183)) (node (lf 11289920813158002606098) (lf 1008926169741606996) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8389369885) (lf 945830694041518088) (lf 8389369885) (lf 8389369885)) (node (lf 1007727) (lf 7748515306650433257508) (lf 1007727) (lf 1007727))) (node (node (lf 10805747849) (lf 136349911810076) (lf 10805747849) (lf 10805747849)) (node (lf 516151) (lf 122609103093772) (lf 516151) (lf 516151)) (node (lf 15638241445) (lf 8117477194329896861704) (lf 15638241445) (lf 15638241445)) (node (lf 3522833) (lf 9003056036550084984874) (lf 3522833) (lf 3522833))) (node (node (lf 6509830173) (lf 1135009369000722472) (lf 6509830173) (lf 6509830173)) (node (lf 6241738765) (lf 1044925280483532836) (lf 6241738765) (lf 6241738765)) (node (lf 16040911055) (lf 990893079265738764) (lf 16040911055) (lf 16040911055)) (node (lf 3260743) (lf 891820485607211076) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4765048839) (lf 10939924496) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964965) (lf 14362001492) (lf 59926403964965) (lf 59926403964965)) (node (lf 1108007568553853078) (lf 122608834773062) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445145505848) (lf 8560199058696801173524) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1187977) (lf 94567664025616) (lf 1187977) (lf 1187977)) (node (lf 135802102669479) (lf 738665112055087112) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 6567779555349635563528) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 1044925280483475492) (lf 2023615) (lf 2023615))) (node (node (lf 10537361547) (lf 9298086840443081441308) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 134153237331980) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 9003056017858387312648) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 9002902918560800620594) (lf 3178789) (lf 3178789))) (node (node (lf 417827) (lf 1117010363385823272) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 1004418176765280294) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 1098987168514752524) (lf 17248952553) (lf 17248952553)) (node (lf 3195219) (lf 8560280149878373056580) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1188972292462395396) (lf 11544059948) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11745452199) (lf 138554572243056) (lf 11745452199) (lf 11745452199)) (node (lf 121510733439179) (lf 122609103372362) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615723) (lf 6272640672762163413028) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013723795) (lf 7896071233846752313360) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 990866691188293640) (lf 136902151184567) (lf 136902151184567)) (node (lf 876647) (lf 8560036922513145774088) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 828753598149492774) (lf 17249050849) (lf 17249050849))) (node (node (lf 6241361933) (lf 837764092583575592) (lf 6241361933) (lf 6241361933)) (node (lf 15503909063) (lf 1004413777510744084) (lf 15503909063) (lf 15503909063)) (node (lf 16712016101) (lf 909817289648668684) (lf 16712016101) (lf 16712016101)) (node (lf 3260715) (lf 990889781804892210) (lf 3260715) (lf 3260715))) (node (node (lf 30239724199943) (lf 138550008840236) (lf 30239724199943) (lf 30239724199943)) (node (lf 63227757748243) (lf 882803388063408178) (lf 63227757748243) (lf 63227757748243)) (node (lf 16443662515) (lf 120953527566348) (lf 16443662515) (lf 16443662515)) (node (lf 3408225) (lf 1098987168514900038) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1044956066809086040) (lf 1204359)) (node (lf 57727112224777) (lf 105565330604086) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995624981) (lf 1098983324787834936) (lf 51132995624981) (lf 51132995624981)) (node (lf 136355885498596) (lf 7305712375291212873748) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1946296333) (lf 16107462768) (lf 1946296333) (lf 1946296333)) (node (lf 16174817425) (lf 9298167925027583557696) (lf 16174817425) (lf 16174817425)) (node (lf 51133398294557) (lf 127558314983528) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 7748434241857140441124) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237139) (lf 94568469331996) (lf 1237139) (lf 1237139)) (node (lf 8389091357) (lf 97862910623756) (lf 8389091357) (lf 8389091357)) (node (lf 7315726437) (lf 8117396129536604045320) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 1098969576329019430) (lf 3178761) (lf 3178761))) (node (node (lf 1826977) (lf 688168) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 1004410480049553444) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 1098971775351734284) (lf 1957999) (lf 1957999)) (node (lf 3473729) (lf 9002956965054864048184) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 129205167038635) (lf 117660629778496) (lf 129205167038635) (lf 129205167038635)) (node (lf 65426915254343) (lf 1044957722250641476) (lf 65426915254343) (lf 65426915254343)) (node (lf 9150697582724241866934) (lf 7453367392674450538516) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706439) (lf 702640709391581200) (lf 13892706439) (lf 13892706439)) (node (lf 837769598262853778) (lf 1135030259721961556) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 139103322218653) (lf 1098953083653816328) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 9002893903664964468772) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 828750302433935496) (lf 837755298235498524) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1564855) (lf 12818513932) (lf 1564855) (lf 1564855)) (node (lf 1099005867796758692) (lf 945830694444744712) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3178773) (lf 7453367409167124955186) (lf 3178773) (lf 3178773))) (node (node (lf 1319069) (lf 1008911876090232872) (lf 1319069) (lf 1319069)) (node (lf 7315431437) (lf 1098968476817285156) (lf 7315431437) (lf 7315431437)) (node (lf 1974385) (lf 891820483057057804) (lf 1974385) (lf 1974385)) (node (lf 3260747) (lf 8560199085085080240196) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355786375) (lf 1134996725959720976) (lf 13355786375) (lf 13355786375)) (node (lf 3020201997) (lf 16643981396) (lf 3020201997) (lf 3020201997)) (node (lf 66526963769431) (lf 122608834936902) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456441) (lf 8560235087493820203028) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812111379) (lf 102264245534736) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 860285394489851912) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450695256) (lf 7453223270889304653832) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105473) (lf 990882085223497764) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 1116978477548601372) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 1004392886789505044) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 882786895388639244) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 909824988512075826) (lf 3309861) (lf 3309861))) (node (node (lf 1466531) (lf 95669054717996) (lf 1466531) (lf 1466531)) (node (lf 16174932113) (lf 1044926379995160614) (lf 16174932113) (lf 16174932113)) (node (lf 8255348851) (lf 1044946171204288524) (lf 8255348851) (lf 8255348851)) (node (lf 3408215) (lf 9003056050843736145988) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122437) (lf 927836092177694764) (lf 1122437) (lf 1122437)) (node (lf 16040452263) (lf 864791189650931766) (lf 16040452263) (lf 16040452263)) (node (lf 121510733373595) (lf 1004423677276291154) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599019) (lf 747687704002871332) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 963849490866536464) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 122604674187272) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 8560054936911655288840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 882796792335859750) (lf 17249018049) (lf 17249018049))) (node (node (lf 87971467575444) (lf 963864884028997672) (lf 87971467575444) (lf 87971467575444)) (node (lf 8486466157489704943750) (lf 81370236518420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 1044925280483049484) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 7305793459875714990136) (lf 3359023) (lf 3359023))) (node (node (lf 100617059360903) (lf 8043708252224643252268) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438002440724053245970) (lf 1004411580500721714) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 134148204101644) (lf 16846315699) (lf 16846315699)) (node (lf 3514795) (lf 8560235117180634153034) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p29378 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x169c19c80ad05fe1fd43fd884d104a1d343bf884b0e66208c8808275019a033c2e585cd0452151402780850056160428f82330ef21dd43f988370e2e201c3b3801309fe07f408c8629032a1afc0a58675062144062d38339015a09ca87fc845108e207a87ec5a70b2e172a87dc4cd0dda1392117c1d50bc60c0415a9067045d43e6295858103aa021485582310ee21d5a87bc5e30862038408582b721eb1e1439f50f3a19e1bcc36e50f186b6136c26c837ea1df197c33386dca1db10c408550eb8516023c06083a88f0b21043c250e98b32165450350e783b201140f750e5a1ca086c10a8e7aa1cb3bbc1088ea882930524297852b1fc1052675e85271d7d05160a281990291438e07f8410a1c31c843d450b7866642da86fc35b00c603041bf420983b601a413f8208a1bb0b3c82450db82b6055c1d350d9909a1dfa86bc4cd09ca05e43fb874b908e1d2a86ac1c921a704940a350b58c4e42d2868c70d0f91433e33f867d0a3543360ed8208a093076c82450cb86760d3a864c5330cca15ea863c681097a1aa2862c14f08e9430e2d385cca183169c0fa8274a17f12f435550bd8de61b7433e85890a3542ee26681bd216e139485cc7a10ffb1ffc3fe50b7837a0d2285ac33703ea169c13a8193059942ce09181c905ea051a858c5ab0db942be26b833d0d1a1b720c4c60101fe0b0a0c3c187032e0622852c43901c20432851c52503cd427e2a4805706e142760e38146a13308440f2909780ea42563ac872190861c82846c26103d1141e2838fa30a6a426a7c9d08d1d551c2602880768a0f428c68e87091f4a141c7c983b91b6942460b4846d1e4f1a4426346738d061b72337c6730d8619ba384c031005e42947c245079e4e141c281870906a63e3c1e783a88f631bd435247099e4e428c68e851d0a0e140c8488f850a7a3aac7d2821f07521c2484681e48e131d5c38487b1212d424684f8fa71e4e428c68e90910f4e1c243d885070a064262848c51d0a0e140c1b18433084242541d54f279e4e3e92847c21f03c93c9e84e90a31a3a36d401580951e4e42440ea8021213e3e9c28e853d1d563e9410f858103ca1d5c384880307823e848478f9b06ae178427f854307023e3a847c5070a0a423a854c0070f4d428e7d290a321523aaa856c697086e1842855c1d1006a098c0f450a98a7a4272853c1bf0285206641b8818a14b14f475550a383c2427c2af838b0a7d428634c8610a13f14e484dcf8521363e9284ecf8521370efc6da50998752425e1e483cf1f1e150c028836ea12b3e8423b8f9aa12718f409782e4a12309747d2508f88ee103a846c2631b69422e09b8131035d42062ff868d058941f621280e3021941ee29781e8a0f318f40978454a0e70434835c75d0e87206c3a1505d8cb6198436e48398cae1e344268838a08b14dc0f6471986ba1c62748c55105aa01941054d75827204cc0d747198b1a02541d440ef8a3616f42f986dc801303c407781ae800702bc0388003006200bc01580291d2241cc6b9906d0702360c6bd8d750a4219142a1871900113a460149089006200ac6e547bd89b616ec1eb46ad84b63a42355c6ab0d821ab23dcc1df20891ece40785668ed714dc29d8fde8e3b1c743b547878ed21d963f987b8800701c40578031005e00ac01480031ae60d643b2906b1b051d96839851f005e00ac018907d1ae5000e05680af014e000a388c6bf0b9a212c386c84d1039145e42087bc800700a4001908903b200c401580291b9a14ec0f74003805241e48448002800f1c243d8400384a207640388031005e00ac0168029165a2ca46af907b00061dcc3ba870d0e221d943d9878721023684845905d001236fc0df80071b1201a42ad90490a2e048c0d74007800e00042a281faa11700b401580311abe41ec3ba87110f0e42046d080f300520452840c007000a4202844c3590a7a0d92843c7b11082203a3b8c8410ee1421601081148e331ee42b38719102941f6842870920fa421a842c02f005600c46b987b100124212843c80f0ace150c842c3811ae9000e00380030b0208c23ecc125035d1c5638a87d880130024000854306dd20463868810a107159c27c860aa1030c042f182b88f131c543c4507f8e1a1eca83ec6451af541ee1348d94a0f300a40f550778a6e418a83ac35906c941ce018802f005635cc1c48d7ea0e307640f7506f8a6e14f47ee506d86b241ae29c8364a0bb076482e81ee83d707640f5506981e604523e0c7190f81417682e8d730a6a35fa3b1c8410ec5419e3c39065906e1dd2831c1d903e141862a28566a0bf03d408a505d8a6e14f46e4505b81a241663fd9057904a1cca82ac129025a009a829c12b024e009a828c121023e009a827c68102b6122a826c0ad019d412e2cd80a107894126034820aa08f023413c824e8c4703cc161461d8c46141430e48ff9206240422f88fea08b03cc2fb82c2a08706640d08184a08341047c383b31f2941061db83bd1f0140fe0df8123028d40f60ab815b075540ee81d8f99077e3e0281dc3b907663e2a28bc15902ae145a81cc6c90d8e05ec0be81aea06f066c0d1818483cb07440f2451781e6009c28b82c4a06b018403281aea06710542138e5c994f40c4653802b005e356a653d031198200d46535031805a00cc01c8ca8a04340c46f883bd204140c61df83bb1bd9) (ReplayFast.packedGroup 6 0x100a1fec35707f911d626784748797134c1e54471899e11c239ec7a50e791ce63d287388f471e943d147378f4a1cda0cac7ff03291f1e3ff87c68fa31ffc3e847998ffe1fc239ac7ff0e69004e3cc80128ec31e643b047298f321ca238bc7f30e2d1fa63f987e88fb71fcc3ed481b904a208a3e7c8250f9d1e0641287808bdf20f42f740ed907a03b23f0c83d0fc11c6e423871a901b211c42247ef908e1fba3e2c8470f891df6423877c900f2134403473b909a1cea3f6c84d0fd91f2642687c88f1b21343c6480b903620c23f3c81b0fcd1e5640d87948f2720dc3c9472b906e1caa3f2c8430fc91d5642087548e0f210438347d590821f5235fc84f0d7d202642886be900f212c35f45ef905617ba27fc80909fd201640384fe9007201427f4755900613fa3a9c80d09fd1d4640584fe832b1d4c0ca474d8ea2065239ec75503291cee3a6819481db1cec07647398e7a03b238dc73901d9004e38d80128e2f1c5c00947138e26004a387c70f00251c2e38580128e0f1c1c00951a5879e0eb2846c1d10a4e42328d1c04720e911ce267847288871344221444789a2111a225c4d10895111626884448893134422443cd89a60f32200c3570801137e26684de89c313342705033885e40ca8c3c1dd230d138e0de84e2a2eb0cf48ba434f86760d3a8a6c4d5229945160ed914486cb0d641b2511d89b244728a9c1dd22a544ee19e913aa2930d7c8a450dd8ab64372881c1bb21f542de37890b68117160c04540bd817a440a86dc35d21b5438e30090e2a15714ac855508183be4202822c1d92089427e1a9909ea09f12f4827476b8a7a1daa8d0c04503d50a2e1a0828a83db07640f643d789b60f5a124c1dd0491092e0ee824a890f135c24343ad86ba0eb21d3c35d074d0e961ae83a48c47077c31142e3867e0b8a173c33f05cd0ba619f82e888130d7c2044313867a0c4a186c33d06190c2e19e830a8417076c105420783b6081a106c1db041909360ee824ca08f077482342bf83be0afa161c1df058510461af841088170d7c205420583b6081222cc4d908b1115e26c845688ab136422a42e1867e0b82172c33f05c90b1e0ef82c68583077c16042c583be0b12127c1dd049d0dfe1ad837e87530d741d443ab86ba0eaa207c35f081d114626c845088a7136422944ed89aa13b2247c4d7091d122e26b848a8913135c244448d89ae123281ec35d207945f61ad917ca27f0be489f514386be450a894c1dd2251467e29d90e6a2230764888507989b241e20c4c1df0311424e19f90929d23076c748519d808e41b28cdd049041615441c84e1785420f9415142098ab608223a7c74f032938467088e171e2a10bc78350df81ea002488e90dea33300ec1b151978076038c8cac10d2327441c1b151918a6615ec8c7c50d0c351dbe41e876e8f1f20f43c7518d846e0c2a8c5c15902fd07be1028207002a14040f751898c1e0d8c3d68832a2bb03848b24efd9dfa45728c3c279011a092a8c2c7451065460e030917b219946060e58146a2ff0174034839085131b7414481aea2fb01a42ad837ea2f702f405c802686c70d441b1513f867e18cc09182e489c7133437884e29dff06fc89f916300fa009a72dce5b082e10c42168e409cb7396c21284211c85396e72d84391f8910361af840c9c2345ec77f84391c2145ee218842d1c193bf68bd8e0f08723bf28bdc425084238328afc12522bd45e62128fc69f9310e42128fc8a2ef054c33d83ed08e545d6341830c89cf133427349d588c211744ea51738b5a16ac28d5171867e048c170516f8ff220ee41e883aa2db13340db84a909c545ae2a8857a9bc70ec41df8de2a20b14f488251699c963f5420c8fcca2cf39bc7ed8423203145961a8803b0216441c1b1440d8c0210328b1c15702fd458637a86a6a2bf136431c837708ad457670b8f0d08463c1a8adcb8f190e108c62551598396050a206c0ff0819455e37a90b12282146a8aac391079e0dfa8a9c35d0b1a146a8a8c4d503961bdc276430f867a0c3a8a7c197034204fa8a6c1cb09d9452e2c0808509fe08c4406877b8f321dea1b2c04906c9452607a840ea28f45048a2c05d0415450e26b84d9081145062ac85550db90ade0eb82b6a27f06fc09f513d86be03d4206513b8d060c3a6a0d13b1a8210646a3513b8856107c69f50b18dea42c21a7c6f9069d44e61af840ca26f150c0288567226b01dc40ac8150e4f1fcc393513382460b9a898c1db0aa2081a3bfc33b03920d3a386c70d0efd44be056827486230cf4188512d867a1a0c188512b82b20612894c58d012a09320f8c1d90a7607c2893c5230acd44960ea80850459448e2dc85b50a35378621e84669bbb075404282329b8f37746f08dc7076237da6f0cddd1bc20ebc6e551218a460d8a6f0c3b51bbb37846ee83bb1b81447e36586c10ce144760928454a2370cf42f985f7062544661db83b31fb1445e0cb81a10281445619e85f30bee0c32045c1d5011608ca3d6c7f30f59444e0cb81a1028d444629e804903dd443e29d861aa21b038c01c842520f641ae835810a8e8b1fcc3a2510b8bae174c36e510983be048407b820b0a1a0b0a883c7af0e8f1e643a351058092418a347c50b0a1a1a3a824c55b2091440e36886cd04060a2a3bac46109c51cce19d8703039e0d3a314c6f90d5104660dd86ed099a)) (q (ReplayFast.packedGroup 6 0x1cc425f8a790d62284c1468a47097629b453a8595063228dc0ac823706221a1c36688470682071426a817f01e60b0c4508a53018206bc16c828a914316941ca8a5e8d6322843588a668e9b415c3a64a6784561cc40e28a47225628dc18c8a790dee13b252fc5cb21a20f2a0a5d12b030a28dc0a5815b14da484423a87cb8fde1f2a358ca7511da02b411587310d624802450ca7511da02b4398822b0e060f64529914d0d63169c25d84bf14da29e490885950f9209ce40e85ca84571cc44768a71037622842ed8a5f13ea0284533822b14260a5452386f109ca1fec82b80cd07b64622115c1bb015a0334397905721b21fec27286b10dca09cc53c8229045628dc77fc1592259299e255849514f2431c5364a5f914223b453881bb0e620a6c1488a47134e284c37880ad242a139442587f50ff6436482b80cf042a20dc1ed91d0914329c445083e9054a03042dd89f514ea297c2cc88ed01421bb40dd91030ff21fdc3fd87e10f8a415c40d83c5019a172c1c981930d760f5c1b3837314ce452c22448a38b4e02b43fa87fb21b2415c40d9101240e0332450ca7114ea1bb4398921906820a344d38a4707d2136c0608eff1142297c42548a1a086061c06088a311420bb451481bf022604440c28157004e01f41ba81ff00d53bfe45188a10922212c17582ed145206fc09181af02aa05ec8a7807f1dfd486e36186cb0d5148665098a7114ea1bb447681bb134e479452f9102a42f093c13552158956125453c8a6d0dea431a909c6350db948461ca920f8b520f2a906c5fb0db9482e2d48272a413070c895520784ba172a902c04520c547fe2b391f790221d628f8d03d07ad47be3d087fd09cd475e2c5824ea3731a2c1885169a2d20612398d1ef07c21cc28dbc68109721aa2398c937236e29d48f788ed126e027c8fb8a7923e2475c5238731064227d2398c6ef0366269c8dc873120ae1d2c3cf8317069228dc17582ed0d0608dc51483110396048c0a591fea37306cc8dc51d7a3de23b449b809f03660a344fa831b146e0f648dc8a530e5e169405787c923ad480e89785a524030f6452951f1a3ee29e453a88ed126e027c0d98a13015a0334397873120ae43643a5879f220208a48f88a470dde0c5c1a48a3705d644b40a58197034247fe0bc91fd8206050a8f8ca1314ea23b449b91ef0e6606cc04f80ad019a1cbc86c8339134e43048f851fb8e0e47e63ab81e8a3ef29d44768937013e06cc371859523ea284c8fb828d064a291a8fbc937064e27d28fac0ad0b4e44ba8f9d1ab019947be4768937013e06cc53884ad23e629d42ed85d523ea291c378832109ca27d43fd829123dd47d60d9833b052a0a6c50989a713ea02b4066872f20ae43643fd91e709ca29e43588273106e08a411581f5146e28a4341912d061a065c0d3834f05a61b728f9c4ad013e06cc3769103228e1fec0369057019a064405690b11426040c8f98a47064a212c190831714f20bac4fa8a37046e453c89651f38366027c25691030ff6415c06680ad1426064c40d87f90f1e451c376828d134e27d42cc83270b96172453c81c90d760864110834f059a47c617a8a28a3df284c82b91eaa3db1a3418851eb815a03328f4c6d30515479e25786e509c947963fd881b20ae1fd486c80ad0b4e430c41b8219019d1f6626c87d8a3c7044c0888026a36746cc2e551d78d060f2c1c9839514da12e48eb51e18ec21eba33dd0d90e5d11d633d839508e9477e05883cca3bb1a3424751db899212328ecc12305c946f62d291bca3af059424651d59b32098c79851d3833606a40a051d18b52294a8e7c551239b017486651cb8aa243328e4c15b0919471e2d283caa38b19e423a45cf8da6115a2e4c5cf0d6217228e1c7350f41297e2528a5ea383010483851bf82460bf28dec0af079546ee40d85cca3730f648c480cc90531e8c41451b78966297a8dac04122ed46ce8d684e6a36316942e651af89ca46b63fe8826a3571f2439751a98aa245128d3c7150f55466e0d48146a31b440c82c80cea31302bc5295183808a45de29b9070a2d3056c536505b8376028482d84e480b7016402d81aea2af1c5c3a85155820604fa8a5c45b14bd451e82d9102a2670654404512f819a172c39b8828a24314b48c4511986e6115a886c0af019d442602081eaa1fb03fc30082c4a1f3005487bc01f0229046619e8118a1bf0d0486f50ed83b6455a85ec35d21790a261a08288a1d70d748aa50d783aa452a841c521210543160ed919aa1770cfc89950b583b6451a0ebc1d721ed42c60db90d6a15b0d7487550a581024272851c2f1216942660179098a0f7076c8c1504d9cb645a2428c02d21d91dd63758774909f1b8c87e484d8a4e42b2425c3332175211e19e918c908b133c8bb484387724462420c031224120f633f90b0906f0ce4897483182464422415c1d12219209613190f89047133c86247ff807241ea3f9c1d121451fc601d90a48567075c15941e383a2078a1a4c333069109ce19c827284670754119423583aa08d2118c1d504610e761aa839c8f4b06e482644e5899a13921b5c35306d50dc61a98370859b0cdc16641fd83a607f20fdc1d303f509d619c827483cf07440f3422d83aa08b20f4c1d103d10ae60eb82b8856b075c15a43ff86ae0ffa1b6c35306d90dbe1a9836e87f70d5c1fd440386ae) (ReplayFast.packedGroup 6 0x148493c528186e213e41ff527f8e2a1eda8ffc52523fe1fca93ed09500ed49ee84a81e4a26f148432291368e1741fc38552798bc6461293bc43d06d549d619f834120ea005410252738e2e1d7a938c33f0682156c034820ca4df0cfc1a09130a4cb15e43345261879e1c62928c43d156549362a1836a95170c5c1928a8aa30b1914218860e8c1b1d74405860c97cb00e40854bd9867a0cfc5eac0ff0c020b1a5e5c8190b392f1e08591850c1d2f0e2fb82c097230c5c51c4b61860216046ee4b139252249c18c893895b719140a5438d8a8601441b8429d8bda03ac1ff41d7867a0cfc9268b9103ae2f0c160818923a217dc5ea8b6116262f94128882a83af0a74364833f0dae0cec5e58a1f132e075c5e382f30cda052a0ebc33f053a0cec9268b9117962f9458982510bc60e3417e924f17b22b6c09d8b610072075a56dcbd90c8206ac0ce8adb028200bc9308be183d2183c5eec80b0eb92f2e9268b91053a0cfc4cb92510a7214cc5e58bdd043a087c5e38adb02762f645b0842f14412c4e19f829d249a2e444f18be104c62c4a928c29d067e0cec50f833d143a06740d28317124a05fc5f08b1323460efc5e5524da49a49645e1911117960a745f2925116c2499401d84390bc60adc3c592698e8a042a92cc33d067e0b0415f92538a0a492e00c9070a48b493c17e438d871a2f94297852d24890e369258b910a620e345e5919d16c1492e8888bcb0a522f821c6c38d020649521c6d24b17ba14748e08b910a620e345e5524b8a4a148c922cb9122222f2a14ed25324962e4492c8bd9053a04ec5b0926f24d214942979244a4df10bc2188bcb17ca49b629c926b808641d2934d259053a04ec5b0926524962e4401c810b0e861d740f48251053a0d0419d926781ae0a82932c33d067e036c07082bf17850a765ec833f067649649258b9124a619040d5833d033a0d0456d8141005e47445e1829d17ba19945f2852f0bc6498430788350ec207a412892638bb20a8a930c42d1796497e29a91a2853b492c5c8802f0676494c32083410a4a087c3f9875f0eb21c9c40880790ad6031414e525d933e0bb451e525b8bb20aa292cd25303561b240ce86d70ce20e3c0a352578bea4522925d24d249549560d5819d0281492e92986c90dae494433481ab033a14dc9255253867e0cec0a582fd178e0bbc178899aa4a32f9419f833b008a41c429b8bdd249e052c17e8647178d493e36486d70cd149360d5819d233e14ec925d07100820502924c041248f14ec838524597ba19945f25243867e0d04920c05d040948fe2d385caa3c347840f2520d8bfe483291ec1cb024a13b43618456a47702c49075239824a050291bc077212a079a91ac1650d1a122a919c6fd0cd902ce05980b5004d48c68e18348a45f18ec174522d838a13b2915c1bb0e6148a60dd84e6a44f18ac08e82cca44b1d843a952238a620d8a874c7f90ff620ec40d86570d761712562c5a50b95281656290e914092b16874859b158948869108faf0c9240ba910c6450c9a3eca90fc17502ee358a289d12903ba123c048815f049a144c01351b18ac246c290ec12f08b148663128652a01705540bf4fbd9b8e210c7de83bf201503e607e80f9035d40168028df107663f4a90ac1852256055c1265021a0423f3a905c33d02b206ba903c1590621480e0ac913aa40317dc30f418d83661b8c04f818c84e7201c13951f5a0b20332115c6ed037608aa3a6c74d019947ce02781fca3cf06dc8f34119a3ca0462840c6cb21020b928f6c7cf0ff5474607982bea31304bc22b5169824a115a8a5c6e30366165c04e912e8e7b1cf43e95119824a4462863c8110f5129e6345823f062129d601f805b004d29c6091814294db056c25d818494cf140c288861e94a714ec0f64a4783d607b400b8503049528de3f087f8945347cc1e54a138cfe09324fac2290621269e299861e926f06fc0c248ed8fde1fda450c2f50e651cc605780cc853b16fc1544297a3c20d8a115c5a5015e44ba0c6c59523e9052e115818d07ce29c414b829d053e291c0de89f5064224dc509822b038206341f38a710de21cc427287f521b21f2411581c1031a0f7c52980b12422482c0a58a6d045212f40ad8a79063247b451b418d84560f8c0c642d9846e44b20c6ca7514e21bb411582d9031606340de8a4701ae0a4c14c8a13134e27d42cc88a1216628a2450c5a721821c342e542d994ea29c4376822b05b2291c476893703821cc4272884b0fea1fec86c881b114227d42cc85cb0b4a0f7452948a1914208aa52fc15502ae009a476c2d9148e1bb411584ad09ca212c3fa87fb0642436440d89f511430a3c50989a70b4e430c10b827507ba02c452942d98dda08ac0e682d9126e0a4c14c8a1313ea169c2cc85cb104e1ff42728731892212548b442d98dda12b427287fb10360a4c14c8a1313ea169c2cc85ca845708ac1f087310456071447682d90372291c38184ed04560b640c58a750e6212ec25f8a6d14f21b8c2ca88a124010b6611582d90dbe1cc40e28a750dc629e425f84ec85b308ac47682d9015e4802358c5f522790b664768a7505b227d40508599240608aa16cc2d90d62284c1468a6685b31ac4509828d148e0d04398822b038a135425f8a79063228dc0ac8847046e0c44366868714be029c0d7828b01ee0b641614a5f8456))) (q (q (ReplayFast.packedGroup 6 0xee461441fb8a8a013c10c81faa1130114844531f805200dc01a931f174e4224614531f877230e661c8037006a31148888bba98734cfc57f8c77169e30e43d78761211e2eec8889338a11f14948474c39a67e2bfc9808b4f18722eec10f931e987301148cf90712222147461c8c44a63f14940f2875f0e4e4c7c03b533f98ee0e2c99cc3b318894c7e26c84db00a2013c62fcc5f22fa2f8a928cb7704a2099412f91a1177542e6323814a98730d8c1d98c65084231e25cac5450a862e548be8ba2970706f437883492172138a1fcc70707f21d525bbd31f08df067c0d38b7708de2e0c0c08c38989f136426d85450a862d8c8be8b7298732e3c5a786c709aa1b545c086690c8a10a499c8abd0932257a237cc3916ee11bc1db8b4f18f24944627864518d1494636386d50cd1313e63c930118ca1074634930118ca13641c09251189d1cf639e83caa67b136426d85450a864cde5e7917d184511be61c8b77169e1b1c36a8669266e30a46258c350c8a10a499c846f26774c04617533989ae2ae299bc3bd18714cd626c84db17b645f462b4c9989b2136c5f3917d18c531ae2df83e8987331ac1dc8c9896ef2ddc8ce9335266e0ecc61c5337876e4cd663583bd18514cce8cf8baa96ef4c140cf81a709ae2e0c5bb818116f611bc999895b08262e02999c17717054cc6292803503d14cbe2fb932d81e60b123c9c5310f254cae00387d507fe0ff427c839506d54c0e26a819f034e135c8ce9302a653015c2a4836e8e271c543895327a2de195a992c05f21e14c8e36786c709aa135c35384c0a6430e2c0a0531f89aa067c0d384d726054c7626c84d709b60e9c1d28021261f14442084c9f85ea432a638c4d709b602542c683ac987f17dc1624b4f993e4c3c61f931b169e31c298dc4d709b60e9c1d280172633140c83a531789b2135c97f41f1808a07c298ac1b724f61392989c4650fcb1f943d44b4f87722d3a988c1ad033e0502987cb4f077e327a986c6ef0b4a06e48ddd1bb06914c2e376910324f746b42e651bba3761e7a03cd27b00f14c2620a9307967a4c0626c84d726014c162fa9142a60705fc261530181ea102a95fc5e301c20d8c3d387af0f561e143a392bea5ff0d7c8714b31966245f458a52fd8dee12fc91652fb92c2125c4ad52f98d1a059418852f789de0d8a329c4cd094e18243ba916f0ca54bd637d86708ce71bd433950f5a1ea0ae2979c64d042e159a8c2c52123094bc602b81faa5df154496952ed84aa34023f9c25f0fe51cb63a1872ca5c7043420087d50e7d05ce021804702e64b8c66852e5801a0dc2971d2e50086011c97152e58bc24b92974c25f03d14b960248043008e3304297802904be07a43ae880b0712183c6668645199142461f084c88fe705c483981e882e70e240718043009200a400b801525ca1784212817319ce33a429087f30fae1f54408882d0702337467185430c8a41f63058f278b2a158a426c6450ac51fce2f083ff008601241c08cdd087a338a0b9c4250bc2038c29781731aaa42ac3ab875f0eba1f543a2880b080241f4426861108da05a47938d4e82e714bc21285e101c64ba40b98d510fe61d5c3af875d0faa1d14405840120fa424430847f383a21ffc3f9825104aa084c6808cf904ee092c28590cc82e7074421285e101c605cc83e873f0e861f543ae84010ffe11b423782551a763404975c58d07554ba621280e320d54b9602192e51ab14b9e8fb81e4a5cb01240218ceb01c600a46a6841920d54b8e20b8cc8a5c313040ad84c8a5bf1304264815b091d4b760df817ea5b7150c96bc05106dd49a60719268a1434b5c85052d98b0209746ee52d790661d1496ac17120f93b1e1dc8ec6a5a70b3c10552d18d061a9a8f9c54523e54b3e2a18566a59b0b3c16152cb82e20432835d06b21554b260928452a43b18f490e4793807a07a2196c1e9065a1e4c3ad52c7806a00bc65852c5847a058418552c38bea4b0623b9148a57f202c15c87f1063e18423a9c3b116a107e60eb81d3067a0d040fc81f70ea61c1c2be8083049d4af600782b8a5771d7c3a28104951f0c644f3483f8f4620fa504ca09257628724a2ca8f152212644a252bb83ea26623cbc7650f2d27864f081f512ed4ae623b83a6a533140c94c52b7867a0cfc19d8a1d143e0c5c4924b07960e49645864a85863e2a1295ac7070e7d2f663b181fa96730d8c8d383fe960f2ca49598b0703ae00f45ec81d316724adc5e18b57256a1ffa5e1c33d067e2f0a95bc26116a14ad621280e320d5428621285e121414ace19f833d23a14ac62ca912ea55f0d0419d82a8a55b098c0f25289a5122c5a955c5430ac94aa62fa9138a4e30c045f441d783ae49bc93852a7807a00c456a50e1a1c20d8a952c085010e2fa49468c24a5471d943a85275835606748738140976b2ed4292852317352ed661d8531176949c60eb927524e148fe91f870d106d4a862df8564a53f0bb4540529d88ee102294dc43922b948de01c821b246d49c6938924307214a66288861aa48b0cfc19d9244a52f0a5c0f35295803e0832949c33d067e311c5e18bf8a4fb014493e529180a24a3e38f8076a51b0cf41a0928b8b1a02541275289a51202545995289867a0d04127858d16654a1e93e81e4a4eb075c19f834124ea140410352858b021d52941c01920e949d693a81d6a4f3) (ReplayFast.packedGroup 6 0x67c0a14053872e040c1c1836506e2119c232800d00aa014c32586430c9a041c0db84ad035a13640cf884b09ca1fe43fd878f20ae0b3406788f311ee2c2e17a81429397272c22f89ce95d706b40cf8aeb020605045858b15a60a30ba585caeb072e038c9248b9f0a4a00e43f98b2c95d730d41c1855f0bca17045cf9301185e10f41c183670abe0e4461a86c709b21b542af813b0ce2304c326821d13ad2b9e2fb861a8e4300e483981e68d9f4bec4ae439b8d9e069c2fb82cf05860b0400f839a8b07497451044ff962a160c5e784ff07662f4a2c1cb15035a067c2af846f02064c8227fd31b17c62c541df8bce8737081413b8310872f2c2c57580390a4a0744390838306a60d9426c84d709b60e5c5e78c4b084a30bc1af90e30816450c5fe80db0042007c28685dd0a220eb4614839b15ce451416490cd056e1e2427f82770b062fb21cbcaeb0a4a0744390810307060d4c1b284d909ae136c21c915b17ce0d7c871840b2286303406d8021003e14342ee8511075a31e41cb82b70592082a1cdc52503a20d4c02889450eae001c383875507364b6a1cbc789072e13fa575c72115d62c2c58d8b9f08722f0258dc10309b2135c5b184391636456a5b1c4d909ae30bc58dc40b24a6450a585caeb0e424c146179305085e31f2575c7210846106461a47218e4214148a1853926462baa390d26b0706136426b91110e424a0c20547218e422bc420c8af48e43040c6538721175610645d847218a4a087c38487210eb22512575caeb1936109463f4aeb886e107c64343838abe0e0c5b9478b89b2136c99b438387060fd6081931087070e1c3c58ba316160e0c286855f0a4a0fd4575803904be05c495d81e895d7136426b80db01c610445754add859e188a3c5c3830a0247021c1c6c70daa157c992878b15ba0e0c58d8b631746492464c866b21712d8e2af8b730f162b7498b8aeb07062c6c01c821d0a4a079c3af8745266a038c20c810a8f174c945e8805d035a1b54156878b05ca082a3c5d32517a245148e6878b17460ab489f93352492052c3228c988f172d8c292826d17a209dc5f78b0b0072095404281e90eae1dc43c2823109f61e2a5b1c55f17190e0e9928382968f040c0a04b31859e0b0c00f92d295bb136426d8b6286cb150c2a283652669251610f81e68f170b241678bff01c20ada1b2c5430a8a0d945988c9887072f4402e92d286cb150c2a28365260a2baa1b2cb7b0a722d941c1878b06ca25123a0c7210e811e2e2a2854315ba2d94277855f005e087c0f3875f0e8a1c9c03b800d17ca46742e04383968e150c2a284f90a82157c1c18bd1228a017496982c922222ffc4a280eb056e1e2c3a28be5171b04ec2e04b7ba67a2d942a185450abe2dcc2778b7781c645925b2c5430a8a2d945bb8c9896cb150c2a2855f082e10c45b28aea96ef150c2a2855f260a2bac20c8b72968f150c2a2855f168e2dce2378b0a96cb4c042e04b6397fe45f45e24b47835a067c8fe4aeb89b2136c5eb917d18a52b7626c84db15d645f456e4b318c06150c2a286c70daa157c3348adb26692c6e26c84db182a45f45e44b0b89b2136c5984ad38426087c56e4ac7807a4a5a4fec5e508de2c424a2c4d909b62e523e7c00725c90e6639487ba872f135c26d8399072e293a2f2c5e508de2c2c8cf93228f0306ec8a345e983aa147c94245e58d9e1b1c354846f0bca2d1c34e8b548bcb170423791a1008a1b3c26a819f034e135c1348b4706222c6c0c2894506022c842e1c0f3058a141483845c1961611be23785c10b864c6c1df8b6e8b872d3c2e0851f08de31c426b84db26364c042e185e50bd22fb499e8c2f03aa09742c083571006435c83f826d074e0e9400e850b21e2308c21e909f219a2f3a35fc5910ac517a61df85c08bcb31c41df93010d9e069c61785e10bda312c5fe8311265d170e1df8c348b830fd45a78b8d1776170429085c28b832d3c2378b8d07ea2eec9808c8518e22fd42f284d709b60e942be85032636311401b85c10f4e0d8c21085c3a33e32922e0c1d50b82094490243f588de2d3c5b283f5171a17942e193011909179626c84db0a8a150c62f45c38b8631c45bb852503a2135c26d85c10afa0e922e1cc7116ee00d4292875703ca423c10e8aff027630722e0c3570ee21d546ee85ed0bc20bfc605932f19490fd65b2846f18e22ddc5a78ba7187231a426d84d907262b1c6278b7b07ea2d8c8be8b73010a00d426585c1043e2b4c1df838b16dd17061ab85810a4a07440f287570eb21dc40038755102208c42f485e50aca17042e186bf0f021f3c13a923b00a60dba1fac3570b02021401a852503a2136426584d709b6084c0f287570eb21dc43aa8811046217a42f2856504de09c42e186bf0f9e483c4ff83f513f931a663881e104d53196027909898734c742374ba796ca11bc6388b77169e135c26d931d074e0e9400e850b0a0643c41df91a3006a14940e88c23267a30bc1a98ba70eae4ab4847821d18c92e9e2c087710eaa4b642f685e105fe2ff49978c4a96cb11bc6388b6517ea31c426b84db074a140c8d183bf17d92dde131825517e911be2378b7724a230e484483b9174d3196573813b18252e9e98f8c39174e31941df9303185131965a78c79260231942f0851f0d3242343ae880b0c22105c634508996ee494461c9089077e)) (q (ReplayFast.packedGroup 6 0x33546564e8fa3aa3a3c12e8d7a99ab09741318cd49d5f3cc46f882551db135567578f1b1dc608446aa4eaf9d5e33a41098cf89d5f087c75749b1937e26c417789daa6bb06f40db8914a36720a48d9535b883210ac80c4e5d886210a420b8e5ca6b310c46634e8b9d1609646b94d8584be094c6c24e8d9d2e3a2c2108e8c99eb33d467282131a9d4d5e6bf82111b193be610d82111df14d5610a8e8699db33b4654825919a94d4e02b915699db4d4412a8ceca6a332ac1098cbaa69f35fc10c8d6ca12b3b7410c8e80852f1e4c298803d052d39f676582191cf93abe74282191dc53a0e071842322c939e60178073212a07a267bc525205d334e73c8cef19ce334c10b8cd899df33bc10e820f19ed33be6778d209cf339e4110821504363a0a73ccef51cf208647574ef5843e084477a534d8a52148c771534b8a4a14ac2988fdca69315548664cef842633ba9a3c03122414d162f085e31a114ce62118ed299ff084499c46118bc61842676ccff042633b29a1c5e10c214d0675b8e05084a3afa99fcd1d1d56084477849b5937e246418b89b4a67b3bc47d182191a393ba67748219043e39da774ce9304223ba2656ccad04ae32a279ac2551e694bb665e92ed19d14ce60279096a3ab095c8ea5097805e425c0f35337a0a2051a99ac415085a351280ed01d1fa63f8420b8fcaa03b4cd420a842d20394cd6814842120294c9e01d843922414bee30092faa64b14a40a453238d9a1b14354532181f2102a98fce5d084239128f7c6ef069146ce37785caa1af435c8d6d1ad0b912a4e8f790b695231bb48d9494195220c64192894095232a4418b896c92df08dc903494392de0c64192894292df25bc18b8a92872f1bac22f8c99072d401e0d081a9012e41427dec58507a20e926e3cdf30772401a421cdc71f7a210c1e083bd1f8107f602b81fca63b48648f9861ea61706f42735309861a28d2981c80d0d3d326e375862508be326a97dc0ff081d4bc625c86a4a5cb23bc19288c086eb0dd403552d5847a025a963cfaf1b720efc7c44a9f81224a0a543c94b150e0c7c54f52b58c3e1a92956c55306fd4a5e1d98e48a50b17dc16140b5816a01aa941c587049d2a7624f8a9ca3e714049414659a3e61962941c5030b79288e3128a22a4bb16141d45253802a005c06152518b0e092a921c091035d47b609791ed05d148fe32390228ca706ec32952198a1a14442de50ed923e0c5c4f242e38db61b3436c86d322e643b40ee81df243104ae17282e30256433290cc2e903420c4a908c6cd0d8a1a9a907c54b0af54816017909717c516ce2db85b2a3fb398420a8e48a3e70d7c1ad8450a3db077c1af86010a351abe09182f92139196682a84568cab19643578654a3d7056c20748c3836e230a8e4c3c11b89123622b848d08a111d6046824a82a7054c3e58474a31318244cf472181c61c828aec53d0a763f828adc4bd2391451e010801f0185450e09782e8a24f047422350f18d8a1b4c3344399873201d2246c129081d121e246848702be44e2871c6ed09cd435e37684de940712ac5014079805e01e2863d03b1b7636b41d88db08d3b1a7434c8faca183355469c83b9197542d60b2815d081d2f660178be300a2425a173c12f05cd2f2e5ec87568eb72f2c3ad50ad8a924bc241cc839244d42868078dfb07663f7284cd0251bde0efc7e8508f80ca082a844d0fd05d13b3675e8d8107663b32839c165062541ae03490cca09f019482746538c4e194a827c2d5041540461dc83ca9d6b00841d44ddd8c8e40a26bbc0f90821326e99384e6993345bc2734c7f98fe3ad41dc8d7298ff0efc1d88d7698f34ad40864c719fc240441d98dfe98d307040bf4c5f8bc6038415c4c5393860c9c48a4c4f803a092a61cc03520d530a612e90d68737124c1cd47f3806a1fca329c6e10ca5308e29390a0983b169c91f4c15a48642d2609c341215930062168bba95d706ec57549458a4a25125ffc03525592fd629191988ce70cf43394bef80664b525b0c25b16c111d6058921082a7054c23a4bed837247aa0f7c1d903dd1dd6266877497cf0ce48604bc584ba2f125f1c02f211d2f5e10c91f297a700f49634a6d838a29b2420c35110811ffe0e887fe97a3010483b4bcf820617925e4c4d7209d2f16042858104612eee2968362974f11dc1d54b95801204525c6c63d23112dee2a5854d0db9194e230865296ef08dc97c43cd89ca47b41e64b7380c606ba5b2d19f21ce14dc9224b63a28240d41054b39a41a0b121cbc45f072d2c6e18b8932962b0c5c4974b118b1a025425e83aa8b6716cc28d4aeb815a47d4881484b8de2212a47bc0af0b4a0f32479c1cf0e0613b2476c09308fe0eaa325c6f30cd1190e24a910289ff070c86544678b4a4c2a1fac419086210bc58a8c4a8737116c42288ed09c10e5e375921880a7014c02ac539233a06b40cf926b0281014e2af805308de2d0c02a855f00a6170498085e508de2bac291838316422cf458893090bda03ac21e803d167101562af80530b8217942378aeb09fe1ee41678b430a460d945888b27261200f410e864d06c6431c893405380a60e5c575852300aa4574603405595d60e5c291931716ee31f2029c4ff07ea01b457583970706148c01d83630f561f9c3d787470f4e001c08180d700a610f402a839b260a45746004055835a) (ReplayFast.packedGroup 6 0xcfc1a08a0901ca0cf41a0830117d24a2c61293f518810396074825101ca2e6c19e833f17f24a4c5ea91d1185620ac5b540e981ca2e6c15980e916524a9401a81f716d6078c1988bf883c7075c19f81e283ef03945cd8b29006a4a9407482b303ae0cf419f91d117f2078e1a289e303a60abc0fa81f710f2078a1a2c34113bd0cc619f833d17aa30ac0718b0701ca2e6c618841918723102159c2b303ae0cf41a080e913c10ace19f833d13f203a60728b9b04c23102072d25917f2223456481d7067a0cc419f833b1316303c1658b29131a09a45e18c4117d229ec5b08345068e09c413787770f120acc15a80e901ca17ac2f39132931b0cec92c8bf903ae262c60782cb067a0cfc5e889ab135a0c544ba498b96ca2dac92c8bf9067a06740d28923178605fc594897182e2249a491c3410676385a446c88d24b22fe2446c34106762234571926713162d945b5833d033a06941a08bc312462ca2446c98b16ca2dac07081d703a60cf41a0833b009e00b44b8888d131a086461d8b29254a1c5c3bc926304a209a48928be892e3075c1a0833b17860a8c2ec8c3b0432263c18a89709317075c19f8341181e285c50c8bf905962f0c4c58bd183ae085410b8ae317a230ea5e1c26924e128665838bc31881285e607833d067e0d0419d8a1714320bb44c64bc3867a0cfc5ea8bc3256630ac6238c2316d54fd61dc8b28924705fc0b88922a7e700fc5ca817b211547f68fe8e691fa6108c80a51fda3fa10bc20c8fcaa7e3011483b53ef83aa0214383535383a64d4a9f6c5d907d14fae21e838ca3ef149410f8be323ee4b3a5e5cbcb03c907160ad81c50976060a3f7c0ad0e991f7e3f787dea7d30d042dc86dca7a317d488e416382c64f429f3c08f07514f9609293e3837e05029f0c6fb0dea18629efc2f709fd4f6e0b291dd081a4f6a9eec16527b71a3418753d985f61dfa9ebcc830846310a41fc83f0ca14f5617d82a8a7a7322c2188b84a7a3057c0134c89991210b42148417186e11dc6164c89986610842198c7b08ee32229c5d38b0a3547760b291dca79f1a14344851aa79b49fc1b653c38a5a4f0a2a6c54d0c6a146a9ddd3bb27814f2e00780a4980b4bec60253c98df64f1e3188668a78b11dc010840ea78710841b191a72783133c26885e107f54efe10f93b0a77b1344266841908ca4edc9ddc7d50fc5493626984d124994ee63f38464a76f133c26880e307f94ed607a802682a301441b640898ee2022411981510e0d4ece23d840f081618d48b4407b80f6427203ac02b00e928de3ab8a36a7631eec0038761146f203c5f18599255511268718a3708914ebe37e914c84eb02c413a53ada38214048e653ab8c2a185c2d953a9867e18cc36e52eb812a4baa81ac5730ada146a106d03504194e9e31c8456a74b48341604be18a5e2f829d1c60902954e862fe85f90db9116631a86dd0bfa11622f9c551041517c62f985f10db94e7e29d8620a73b07d441b4a938de206f4549539b8c5e18b428d539989764532918c1b924613e9e7cd8fa708423e129cbc2f921754e562bc92f4a46348c406753938ae24e4a1bbc6810cfa1b2c3258617091a0ddc86752298dda48a29c9c577219d4e4637986a48e1b158437480ad21861c345f3538f8dd248a43fc87fb1076206c327938d8d7617329c5c02307554e2630a864aa70f18c422b4407880e123a9c2c5570db94ad6281851125694e0e88b8180a703044c088834122f606bc0ab91e2a56b19fc95a530d83b60a2a8f4d1e905d109d62d4923b261a09d29bfd231019904fe091813ea57700e495d81e6a6fb17d4204537b91e60aaa749c25b1d252a3e4f28a8f13ed42262c483a4825f04bc5c6907920d642229bcc1c9069d4dde2b9856d219d4c363e88782821f014c5a74109821e0014084527394ba28f4472930d1495078e93981e2a62b1bb498a43cb83220f2a9bac0e301c23d02489c31912254db61e88718950f0d6c9b649c3922a270c18f89b29283250454349498952124c4a4537388720a5a611c03318454d36298934ca3bf16a48ef4c01806230024a2c02f12892ffe2958bfea2b71a048ad42e78c7a0b9a835c55b20d50fe61ab83f88e7b134c39e53719f463aac1098ef0a6df4dbc10e82171cfd4dbe76b820f1e214db62a9851a9d13098c7444e81842e08747404ef39de63ea41098eaca6d7113c20853698b0a0e9279acee31e6a37ea6b7c26504b609846b751eda3da41e29b1c21326c54d9e09a81ae8a97152c2de536586e62e3254bd04d1cb610bc20a8e62952b2a5c4a3849915293a3602e93489b2f128c2568ab69af336546cb8e8d04b235e42108d829b2f097c1298d970842367a73bcd6d04b239da745c25f04a636141098d9a9b2b36547455363a036108c7394d9584a6097c6ca4fc9884210e49b182131cbd383670682131f923f7a99cd3632672382a9b1c4210872381a9b0cfdf04263c1a706ce051c1a084c72351af9b1235cc1098dc89d5f40b477082131e313a3e7478eae935f0bbc4d7509582ca130a67accf5212a087c1088f168aab155410345cb8dda46bc2e551b3a36647ba634d11718d14d7e12f8d9ca12f14940289096a3ab32ec10b8caa9e5347547588f2919d147568ea8f29041e33e28eacd2304223bda794c21b042a3a1212aceb11b7609547944cd59a9233cc1098ce2995b)))) (q (q (q (ReplayFast.packedGroup 6 0xf047a283b91e7e16fc2ec85d507b6176c7a3851f19863cf466b8eed22fa431431e90790dba11dc8444cd78a8a013c10c8565a26a1592661c3ff0bb201b4648c3670721313e62092da946f147c10f93b1146e4b6c3b88c408f0f10ec20841fba5b61e1c0fd4c4187720efc1ff8f3f079209d438c8c40988f0ffc1df826d04ee31065e28f2098770ee41df83ff1e7e007404a90cd1e42300e1368bc496d3162423e83aa96cf0c3c9454803967e0aa23f9d3a1081d1afe9dc87b68c27023c1e983a68a6b0ffc1df8045007e3a6468184fd84222ffa200c47d21110ffe309840107720e241c583ff1c423d746838f5b2346467429e8f611d3a191413191f687ff0e2c1c4861308020ffc7148cc31c4a147c27e8e2300224fac716906d00924efc70044fd8c260144015851f08020f047138b6916ce0d4c1f5847722224bac7008e1903a2098c10f80850b020abc51b93b10e0e03240638089071a046c38d874e87ff0e2c1c4861306ce0ee41e0919d008e0ffc7bc8d0d1eea3db429380111eca03d488890750a0a311a1ffd19d0712184c8d1851d0a06141429e92c107fe13f475285351ede3dec01a8051087a105c2f086bf0eae2e6a35fc0070faa0db41fd83c908da0e921ffc38b0712184c1a983b90a861fcc1ff8f731d42342c60185e1043e025451b85e91e450ffe0088ea71a26087c9d893ea802310f42a183530c8a105c2f083ff002200341b887b7000e41fc405880f10061afc30547f39d3e342413191f71ed619147b1461388020ee41e086130a3e0e2c1c08d051c3e3d4c7a68f5123464674282853d1eae3a6c3228263043e2f8c3ae8759101620442b585952106105c9608f4e8c270e241c08f5487ff17842a18527087a19141ff87d70faa2044416907c8a6b0e2c68744fd87123d9a04cc0e306ae00cc028843d0a6a13f427c83710f761d1c3948013020e0264039453581c600cc028843d07fe313c3ee440187720f0488886130802006406d802120ea140c29c85350fe6300c61d8c41086230e2620cf61174e3de261dcea3174e3a723f9c401003241d429a85030042184c88883b90fe6300e61d8f6e8fe7100400c91110c2641d429a838101b600cc3f9841918811fce3f98c391d49100660184010c2644441c483810fe63d9c75280e31871323629c86208fe700cc3f98ea11ec63c9c7a847f380661fcc74d8e9f00a210f41c680e30f76313e3a38729020e027c0394401989e10043099111077244e4607843b1921313e200861307823db46278f65227210ec6464c4f991a10f41c08f52980710041dc83c119ae313c309911100663a847b181d104c60d5c0718c0307022f8c71a8f509e4f07441318be306ae038c71ac051055e1d5c04d8706989f3d6c6078f6c988f147c89c843b188e303c6278ea2988f147c6238e9c99af1004309911100660ee41e08419188244e421d8c8d181e324674e852b07120e047ae8c47988e3d32646d1111d4614ac1c483811eea313e7a98c47843e4ec41c64c41a2223a7c131838907023d9c7a78be3043e49f2200c61322220ee41e085110a0a41d400b8c41080210c420c8381189e0e241d58c471eea11dc7b34c4f9eb217d47b04c478a220ea41d583c9188e17d423b8f78988f147c74f8f4f043e4ec496d4c418772300c61dc51f07023d447508f5b043e0ea49d883c925b5300e1c48f6e8803141483a80170a22177430983b90782300c1c483811eea3d747aa8ba707520eac0288f67079211b4071843d279a1002601c6130a0a41d400b85110bba44441dc83c10fe63a8c74e83ab070211b474d8c03174e3a7a601c0e3080249fc9f547f38a3e00cc1318be3043e1d7c03c87450e4e027c03b800d020d184e88883b90782300c1c58cd707120e046878d051a16150c309906d00320f04686852b0772341c6188d0901c61fca309ccd70a56344c85586450eba1d6440588111e4e184a601c38b1a1a341c601906d0032342c20c8d09186317d4607c477081d300e68984311a152fc629985351e952f663199396975b12a44254b7da386032a59fc6ff27b1229e28185110c410abe10f8bd883f306740d281f916fa05fc1578171167d0abe95b81d7068224840fa890e83f3303c07281f922222eb20fccc0f01ca4674648852f067a0cfc8e88c030bc61b443648341191a1a9c59f8699147200d45cd8c25114e28ac50a82af0eae1d840fc8bf0985714148d14c0f981e3232612cb610ee21d5c8554c238a22103a607c3bf167d2fe626c921297d348341634bd58dc64ac25e3c5e101c62f1a5e8c551178709f48664b9b8a5e4ba20c5c0e30fe613cc97140d1807e4ed2065c0cb031603425b5c6e90f3a1e7c41d881b271a195a594c6830c51073637f81cd21952b8e280850d0c412b2610382050a16313a50cd1ad2205285e0d0817e94131bfc9ef49f982b612f40c249e184920234921467b85e642da067c1f5015a169c41b867b019d0ad62f1830105691b6636686d90d8a2dec86449ad8c6619c24d5c6ed24f648a24c7c479081126362858511058a04aa4c5d189135108962b08224911b360443cc2531b391e260ee81d904d51dde1328d708bd714c42928f888bcf14a4291852d205d0d1e20a842d1bd50d167c28f9b084638d2198c50b0a0615ea159c1dd261907de83c904883c718cc17240e994be05fa072c1d7067a) (ReplayFast.packedGroup 6 0x2140f1929100a20d5c003870707ee0e32064c3ff077e04ac7a5835707d600ac0768f4717ee0ee479f9261079e3c840b681d504ba02142c08eed0432013c0f1928f0ee202243838bc526ea039c1f9827104de38748cf8e99138a4814064873c83c7013c10c854506ae00ac2f4928e82570d5c1f583bf07fe03b47a3851f07723cfc2f0812b1e7a49841e78f431e4219140b68eed0a8a08642f487b282db07dc8be412b80da0ffc64880ed877e0ffc1e08f4507723cfc1c783851a063d0c79e805101da163404a871925d62e9c1e4846d1e8210f41b687b70e2a0b7c1ff83bf071e340c7a183851e7a0ee479f83c11e8a03b42c68095174e3d0404c8e1d0e320f24028843d06da1eec3b083db16d24db47a5859d233e3bb427e8e988133106404c40ed87fe0efc1c28f3d06a60e3c681805100560b940728bfd07823d141dc8f3f1e42075412e85810bb203b4062809f02563bb42a4816d08ee3ef4309828b01f20aa46188f4b0a4e078c79d8d0b0e3e001c3aa909f0bba1e1a0f1c34301ca2ff41a693a108221a6421d83710f2e0cba0b6c3ff077e0e1479e8f2102563bb42a480ed018a176404281d506a60e3c681805100563d0c7a0843d06e21eec3bd8013178a4dd41368e1d054a460c135412b877e0ffc2ec808503aa0e1479e8353071e340c028802b1e860b940728bfd07823d141dc8f3f02561de43b287db0e4e1c5c06d816d04fe078c236847708fa3d042ce843d05bf178420b83fa83c715442ec83851e7a0e3c68180511e86078c862908f003a0e9c1d583c90a220cc41b69387087a10447a041e397fa03942ec816d04fe09f42a881db070a3cf41c78d0300a2078c74882df1e7601dc10d8e990a6e15ec85e83a10bf3005c83843a1874e0f6426041e3835e024c4768b69066243bc0f1416d8aa244c4866801d00ca01845b481af08fe23b47de83312752199c0f1412b8aa203b406283bf07fe176417280e517fa0f047a283b91e7e4b646238c3b05fe0aa489890cd003e019403081af08fe23b40b38a09066103b62c0808504ba07541ff83bf070a3cf41a9838f1a0601440158f4317ee0f047a283b91e7e17e438f87230ee2001c04487070e562f1496c80db014a09b417f816901da3bb4620855122620e841b68b8d025610f431b87731e8103b6994909f04de09c491d8441087a1cf43e6816d01d90e8617283bf07fe03945fe83c11e8a0ee479f85511d2230ec1d090cc8bf30efc1ff83851e7a0e3c6818051005601ca29ac06117a10e8603081af08fe059a172c3bf07fe3d0c1df83ff074214d4776806900ba0e4438e83a107fe0efc29a8eed00ba01a41c880d907823d142758f3d1a06330c1f483c9003e01340cc83b91e7e1dc40038c4706da0aa4898843b087a0d2c1728f410bf21dce23b84108e3b0efc1ff83b91e7e0f047a283a1003a2da429a8eed00d23cf402e8d031986036427583e907a2167401580150eae2e6c8bb8e988b3b03945fe8f4b17e241748b54535877e0ffc06c83c11e8a13ac1dc8f3f0a6a3cf41c38385079e340c7a383e90056147c2df8cd68a6b07cc1d0801d077e0ffc06c83c11e8a13ac0cd819907723cfc1b3854900d60e3c7a18f470a3e14d43dd80070e3a203c9798f3b069609942b183d107b60aa4155826d051642b413482131d31158e1f483a7075249742df85db08ee15f42b18f408a6b427c994843d07924ae47a043a187fe0efc1d08d03070e3cf429a8eed00ae0e3c7a385430a3e3d0c2ce83c906de001c40792f31a0916761ff83bf0a6a3bb41d08d03071e3d1c1c38f3d1e8603641e08f4509d603945fe83b91e7e1c641f48f210b7e17542ed825d0b02158c7a0847727424f141d345638a86147c0728bfd002210f47a5909f0be21ed40038819101e167495585630d22084c320910f1d3114d61ff83bf01b203945fe83c11e8a0ee479f85351a0e43341ed85db0a16450423e83a48a6b0ffc1df83a11a060e1c79e838f1e8e150c28f83531e8603641e08f4509d60ee479f826d04ee311c79087790ee630a43b288110bba14d41e483e90b7e158c3268d05827a3cea29ac54306d610ec21e929d1e810e861df83ff01b20f047a284eb07723cfc68283e907920f3c79e80510742005c00c85351dda341c62387790eca0db421d8f43087a3d0423b930f174d341e68482048a6b0ffc1df83b91e7e03641e08f4509d60fa41e78f3d00a20f441e4802b00da066c0f993290f761ca43b08535009634341458d0b04d23cec1a582aa87430ffc1df83b91e7e03641e08f4509d634141f483cf1e7a01441e883c90056066c1d093290f761c743948d071a1b03646858f3b06960aa2685c21500ed341e0f9826d051607ec8568f4704223a64134907687430ffc1df83b91e7e03641e08f4509d634141f483cf1e7a01441e48eed074208141058c470a821de43b2836e87430ffc1df83b91e7e03641e08f4509d634141f483cf1e7a3bb402881991a0e0e84684c199219a0aa42ac834b05c90e860ed83ff077e0ee479f83cf1e7a01441a983d1079200ac1ae80e517fa09dc6238f210ef2075404287650e2e4b6c1b680db1e8e009c1d08f43087a3d042088505274217e48b5866705c9341e1ff83bf07723cfc06c83c11e8a13ac1f483cf1e7a0f2421d909306da0d2c3dd82a90ef6311a682c02b00da0efc1ff80e517fa)) (q (ReplayFast.packedGroup 6 0x105c7e344138852109c2098fcc893f127c25a84a915853a9e18f8a4891f306dc0da81b311f13a960ef81dd0d1a0c4a150c1d903ba09ac1504ea3891e122434084c89d432984192892c831705c40c54e9f8dde46ea74ec2fb10453a6e252884a9d231bec932462b8c563a42656ccad25d93a661df8dd89cef1a0c8b04de3a08236da638cc711bc63f0c1dc8dcc9b0b361473b4e9187da449a51bc5a726291e6638084fe87971f443cc8395079647121acc359146d39ae98187f69c6b40cc72284191f8d38b62098e4089f713ec21684151f3d388e2f68e229c4f06fc0bf8c298342050a404c1bf23150d7e1c7866e86bb1584388435b8dde1732137c6ed0b4a09ba1acc80906b20d6c1af8e2d18520d741dc8e271b8538b61ad835f1c6a38b41d98de9087a3752713c43d1b7d0d761ac835b06ba0d7c7134c29877e0ec46144e3586b20d6c1af8fcb087a3eda6e7c3b31f6d30a61ad835d06be373c21e8dd891330e546ec480998522262137c8090ffa09ba716c35b06ba0d7c800843d1fd10d1e1a38dc3082e3732714cb3f0295389e7dc843d1f69389612f82969b8b027c57541a7834e1b7222ac4551b89388e07583010572419c0454e2182b20c2a70fc4d1099e100a70ec0130f860e7270cc1d10a5615fc91281e8946f0d641ae8e00941328dc5044e01a00a380470c8fba9c030ec47004e1987723712700c3bf1bb5377685483629a1b1b2c360866c83fb15240fe4d0b9cd6108c80b4d098d961a9a683c49502a534160dd80cc9a0706ec66bd1f509c9330e2b0814a99230b5c1054c7f8376172a639c1c905ea0d3a627c29507d12f562d28bd4988f4d3c10f935689bf49ec26f482383860d3a3e5d1c70f96208a620c09f0f0130ee8098fcf0842408a614c35b06be4b22356cc290d5a3b7a614c25304c23cca3dec0c10f792fde2fe840897e315e49e44a7185f229c25e8c5950b952e460df920a958f31fc7664a37864a2c4a504cb911625275e340840e938b0bd48b84181a11606024adc16125a9234624a84ad094a256a467c3bf076631ca2d4c4ab094a274a058c0b10b520f3230cc5310c31206631e91ec8fb717d431047cd934611844cf47b58de619c23d9c0ff20f11e5e75c8ed1084638223c3c6f30c411dce2fa840e8e7b0234047858e8e3f1b4c36286708e3b4d2c9a68ebd0a3e3aea387c6150c2e146a30cc03d23c20d8a2e3cddd204916760cd81428ac7118422d89d689fb1be496844fb9f06105c7c644999c9610a4722447d88fa39a42168e7488fb10bc21c902888ab0d1c6f284211be50ffe2c5830e87ef155c318837e87d713ec15c43a39c8e10c47ef43a191a20bbc46740dd81ba2f921cfc41924d10cbe18092bd04650b962988ac685bf43f48494271824a18c422a426f836e126427241fb8aa205b20fbc2f1143d078e34f90ff0b8d05b6091908e827f464c084412b8c7a450a076c47725f5039e0e4813e819308fc345831280b70efc1ff80e517fa0ee479f80ed1e8e032468183871e863cf42a180e71e8210f409581e302da023c02d837106d600341e483a508da07dc3ee83fd0832422c70e41f787fe0efc0648d03070e3cf40768f470a863d0c0738f41087a016c1b581f70ef6310202dc3ff077e07dc776812b05ca03945fe83b91e7e05b404781af0192340c02d87bb0ef607ea0fbc12b05ca0efc1ff80e517fa0ee479f816d011e06bc0648d03070e3cf47a180e71e8210f40fb416d83c604ac1ff83bf0192340c1c38f3d1e86039c7a0843d01da3d1c2a182e501ca2ff41dc8f3f07520f241e9836b035e001c407826f02da3bb2137c3ff077e032468183871e7a03b47a385431e86039c7a0843d07723cfc0f183a907920dac3dd877b02560b940728bfd07a606bc02d81fb988e048c10241e382560ffc1df80c91a063d0c0768f47070e3cf40738f41087a150c17283b91e7e0d740728bfd0a1614542c68f2103c611b41d181fb1dda47341368bc50ef21d943ed8371001a0ff420c8e1d14ea09f400441fb87720efc1ff8f3f03c60e8c1cf858d1e4209742c485850a22140c0648d031e8603b47a3851f070e3cf40738f4100223d2c21e854301ca2ff41e08f45213e001c06b880f0ac64bcc27484b91e761b7432e861883c70ee41df83ff1e7e142c07282e50192340c5fe812b070e3cf47a180e71e8210f430981af03c63bb40fbd09f210e05b20f1c123228905b61df83ff0192340c0768f47070e3cf42a18f430a3e4bcc09a8f3a82570ffc1df80c91a063d0c0768f47070e3cf40738f41087a150c1e08f4507723cfc23f809311da4bac1d385031e420f241ed83dd06d61eec3bd8bc504da0a948e0826a81cf0efc1ff82e501ca2ff41e08f4507723cfc23b861301f2039c61188ec81cf0ffc1df83b91e7e0f047a28bfd01ca0b9423b861301f206bc092840a819303b417283bf07fe03945fe83c11e8a0ee479f806d01923d0423b861301f20e441e783a7074a024c288936b035d032601583bf07fe03b47a383c11e8a0ee479f83eb06ae04ac7a580c91e7a01440738eed146e3a648cf8e1d26ea05b479081d5010a1c3c00990650f76313a0b6c58d012a09dc4768b6916cd039e1ff83bf01da3d1c0648f3d07823d141dc8f3f01ce3c842c680950e3223b45b483c916ce09b40fd40e7877e0ffc0768f470432074c0648f3d0056) (ReplayFast.packedGroup 6 0x2f3e8c18bce909b0d944264f3f807604fa642c43d213d18462978610972f17842f18b971755302e26c84d718164bfc6424b97a62e2e5a77dc2f3253d25664ae895908be257a569c1f315a6086456c4d9788de2cf263bc29b07d10d7631286e906b9315e62b838118692ff60288d9696ab17842f18c2f262e2ff259bcefb166e2d541db8c76966f0f041da8b369df74c6c77d8c4507822cb277dc3bb077a2d5277ac46122d93ba617c863317b219c42a891cd219a051481f90f89d4b0b141744e8b8956212a73fc21d043643026e2c091027a4d9a6d0d06b1719365e21e80e308ca1f8c00387d5250136163b88785065d18d697c82c6825318d4094845295cf14cc3328ae69af306248ee44a1895612845354cef84ba3b9a676c06d028931ae2568dc4989f21c40a04bd18a6618825b9c06716e52e6e2bb85710a352dae04a858d049529d68a7817e817f02fc0134a5f83fe47a250bc1bf142d28a62fa90b5227528260dd918c938b14cc2fa86650c3d18d62288b8d0c6a0b0a000c001001a042a4c7d2a306dd22e6458830902cd22ce34086a68ad712ac5e84569a49630fa277c56b09de15a23efc02d00ed1c3e2a993848c571f7c315435986b21c3a068c35901a122c61ac93ce8a9b0d642a6416386b2058a074c35901d122be1ac8a5e915b0d649c9437786b20dda452c35926ed227e1ac939a911f0d649c0488786b24eaa442c359266d220e1ac90068b670d642d942e386b20b8a059c359016522061ac91e290ff0d64891487d86b229d243dc35920f521e61ac917290ef0d64879487586b2433a077c35901dd21ce1ac905290e30d64828484986b24152013c359004d146e1ac851a879712842d285950dc619e41e588490d3d21be25d88f290db17f423c841090c700e442ec5e317c1216e1dc83bf1df521162b08b6a8f1315e431892f48db7361c1098db8834f06940d344b5885212d21adc5a706b51b661a18a088a331b6c36c437586ea33ba28ac6f1261512fe2fe898e880f00d45cd40e785ea039a03dc12100f5057e0af840687cf18b49c443df86b209b4159917a86eb086c77a42a18966365a14fc21f212d094e218935a838302fc1ba40238f12008c28a81df03ba21148ba887b10e20a840e082b310ae124425e888302a60f7443f40259e92016c6d04023804607642cc886304a609646c04023804a12fc43a82a110e2077c0ee884522ea008c28a83e707be0a7c1d4915b10de0acc18a88b3115e341c45844bf804a1e24150887103be077442291750566008c28a887b110e0f9c1ef888510fe0ea48ad8d0710e5009643882a10382211428c80250a12145400d80d710ae12f4207907510ba12fc42d485d8f1221c40ef81dd108a45d40ec850f10f2221c45c882310ba43246bc485b86b2076428c850f0a1214544228871054207043c48857097a4e2c00d9075158e035c0ed81dd053e17647458cd310fa221444082eb1d35215e0c38185207a210c8ce86aa85430a84436885705360acc0ec81db03ba216c0fa8d8510ed216e42d888e85430acc13682a090af0acc42b889f114a21b442d888f0e1a38a2455c6f7236d2296159826d05512246386814a90e31e24438488b836e43ea438c1df03ba21148ba887090c707640ee935f1d29218609182e8908b1e24422485b83be076c4e2484590ee2294193884510c5214e1f082a4908b077c0ee8e2110c10ace42d88531116211415988ab112222cc18a8885051e224e14883e89123222c14988ac90b7222c42d828f05260acc4498877062a224245ed36f26e122ee10a8e7e916b15842e6485d83b2076c0ee885c90b722b442d485d90ba33b412c8ee890e321dc448831b10c5218643b8891063a229242dc85b1116214c42281df03b607741f485b105220a2c43081a9206e124442582eb05c221b4176888e90b722ec44581d903b6077442d8871116a0a442ec887d014235bc7458d809177222c422885318d522de0929386915b222c4228853189d22a61e08d54913302bc91848699dee3ebc1098eb090cf06f42e548618566218443e8869063622a2430c86710c20c5c43d4867862a0c844334889837247ba43cc887116a0c54456485f85e6158474f42b383be0774185830d03461b34159485391160f84429485d83b2076c42ccc4726a232a242acd871ae2084465748538f120f8c28a884500460ea442c885d10f24bf4429885510c2028442f4855908a027c0d9885f10fe220c2d280af072a28a2429c85510a6028c42fc59910bd21e6284801b097241d4421485f83b236040ee887890bb145401183a910ba22dc44380a10a3200940ec850903ba006c83a88b91c02210c6ca8415097222ec207889890b307640ee885910ba221c45e80a10b36223242ccf3f1112077c0ee8ea510be0c9c4298e21063a2162752c1d903ba028444648899e7e211442a887f111202bc3718ac5104e1f448e3839511063a9443d831910fa1c0c9cc831f10c13cfe2cc85951111211606085bb05651f7e3ef88448f970e543e54f3d8e02432a799c5d90af53a960b28ea49e4f16d41454f238b764972790c5a51d3d275610c821f1cfd0a8e13b82a2939727544e545678a8a149410985669cb700ec8ca4d0b8c5e157254bce5b209a2a5c6854eed8986210a766c3590d0e1a2c81a4d13a68a344c2f68d449d7b15249a944b5885a))) (q (q (ReplayFast.packedGroup 6 0x2fe65fc86390a35315e288824c98a710e46f94c4b87b645f22e3d2210b8d31166dd8db1076a36da61cc0f9227130d66da86451b7130be94b8e58982b357c6b483b11ac1303621c84371f9d302e217843108563f6a603c63b0c6e146a5f4c589035d2f6e32e8663035d06060df8180979f02340614bc1879e436a5d8c55919212eae75184c297471bcc3534b9f8bea454a5cbcc5306420c8c48e47a9837e1f62277cc010c8a13bc3d44b95913e0d925c8c3d707d11ad62f8851a888b04f409a819e888722bc0cf418f8ff21fd43f087ed0886111435a818f08e51f6e29c87da971f068c0d48100970321d43524b7b90e2429a5b9c84908a52d8e3f3846296bf1b5c364866c96b7024c047860e9073189c41c4b55860609aa5a7c4db05850eb62c483ac86130c241264b438612093a59ec2611673097c6f8416182c22cde0ae8026965b19b431682c289df20442774b278c824e8c23084a72045194e4d1899f0ca6265a41cc1f505e220e2590c33f0246067a582c2f90c661bcc3da866d0ae215dc1ac83650b6a3ba257fc1c7016e067a57ac42708c913b637b84b909d92bc60e5812502852b6637086b50d261942569c3df05152b3e13b8b6a80cb0194030819e9597087c1724ab98a424182559c52d23311fc621c87f1220e2eea552caa51566398c2198e409567106c20e8e4a954b4c7c7374a098122067a245c3a9074e16242454285850a4a0a22bc38708ad27864cb814b05de266a029c05316e51c3e029870e93b7014c6e2488f80a64e920c0c05303011fce02987f290fb014c5c8487780a62782426c05317d120f602993e8905f014c9f9481780a64c8222cc05308b11f3e0298b388dbb014c44746d580a64e822f8c0530be10836029820c8d8f014c9d4467380a62e52307c053211517960298b628bbf014c5bd45c180a6442a2b1c0530ce5136e029920c89b3014c90540f980a603e226bc05310f9135602990de8513014c14444cb80a620f2237c05322810fd60298c148707014c877436580a621da14fc05320b909be0298d7481df014c077400980a600220d7c0530db9067e02981ae827f276c4e8410f80a64e846bb40558dfa4f1a029c10f00aa014c1c78b4f0a4604fc63e8e831e8d04fe087930117020154982931719263d54603410f902e0d9414f843d021e17042379306821f01541b2829f087a04fc417810f169e2fd43d5880b070609bc5e08645033d09be7128054821f2d3c982810f0ac62eaa09fcb4f06ca0a7c21f843d00aa0d8402985e507ea2fd43d787ab0f521d1c40588110706492402a83610bca0fd401d8b4f0d8e1b54334813f190e4c5c60680e1021504fe02a836107ea00ec29184d50996135c26d8645264e21342ef85dd09b22b2c5528abd157209bc09f44d980aa0d841fa803b09b2135c20880db25950e0e59e9305262e2d6c93c8b2086cb205c0298387169e0e0c417856306ca2e8a2b1c05504260b921b2cb4f00a61b1c36a92490cd22b6c631429f80a60a7c1c784d509b220bc558429f853e205c02a836100a613645a783650b8211bc980813b164e19343078ad3082a158c7a0810e8c1f1364559436580aa148c1b2836107ea2fd48b287cf0f4d0a7e5048053166e136436a808111ce0a7c532860f272929360fa82749413136426d8a4c905f01541b08ad3082a0fd49828d9680ab20bc02a40118a420042417c38b00a5015602a8c348c1f0bec175884b147d0a7e029806d166e0a7a02ac05515a6312c5aa805300da2cdc36384d509b21b5426d8817169e19a429086450c1e2af4552882f0102204447f884d053f02bc504405580aa2cb414f846f102f0e3c029429f80aa311402a8c3507ea4c1461780e300a630e49248b9e833f2e5c99340539ea2014c57a8bcf1762135426d819f053e205c9f68b4e902f14c426a84db06ca087c4a2875910224a841f4429f89aa136c61a8c5707122d3c1f4821f128a14942df81ad8eb22044955419f95ea2f3c5d880c5033e30d462b8389053e2d3a0cfc3e5018a2bd45e78bb1005e136426d83610a6233fc5ed917d072215448648c931686101c3af87ad2446108421c8c7d26022e02029cf5100a6067c5828b8f179e2b643208665169e043c2b38acf102d067e0d6819f02822f3c56c852f26022bc42f0841716be183c41a8acf8ec22f3c56c8acf21562bfa5afd30115e2105c5af42b98bda0ae2029cf5100a62e3e0a58b5f09aa13645b7c46108ba298a5afc4d509b22d1e52d845f14ad27f613b826a8f1714142bd40538c82014c332857913fa00bc1c48ad3168e14bc5af8b5517c2183c41988350e4e1d840f3821104a21e2c0288f5896bf19043328b47005e0a5c89085e30bc209846054b479896329414b4ad387ea2b4c6258b8f082a4c046434ad387ea10b420b933b16dd27f65e78bc1172e27f45af93011756105c9a3925f173d27f65e78b97264e0e245cf40538c822f3c0d686c7033e1b545a7866906ca014c5698f5b168e27f27adc02f23fd3d6617d8073018a0aaa7abc45f02953d56296929a9ea714b48b24f51835a067c0a34f4f8bc217a25e7cbcf26213d368e5829122d53d2e286861e9e8f11bc5a14619882a1862652c26119493d16017804f042201da2b4c53b0ad13cce3328533134e143479949db8ac6276a7a1c03f02293d061079332853b10f4642927f0539) (ReplayFast.packedGroup 6 0x361a3bbc7771eca3ac2163c0f7058d36f61558e1701aa0a2a5b1c7ab0c8a2d8a3bbc2610eed1d063a08108986b30d46de4f959e520e2442ad005077e21527b7c21b1a913bf68be83909d6709ec92848bb9f8622ea05bc0b71e4d3a4e77c8eb29c5b3a4c65641cd839a0a925e8c06523951566330865b17a1114683c904908a2114c2ac908e97a30d942f88bd08dff1bfc71648bb9176338a71ac0fb062138b637d82aa9bc703dc1624d658bb20aaa253c4a706192cde1f183e10555129e1878243166d127e24f84a71edd2a86519831914e52a26345830c929b2534544831f1541302e13d826a967b40cc71a842b1c592a6e1df8d649517302c24c4a8584be37ea49fca8b127e2a1454d495d92ba3e5231ac63525f52ce659c82651679257677e8de312b92a2e545893e9f2b4ce49a04e5f882e10c47034e0f9c1e406c20c8e729c1f105c2188e5e9c1b105c2188e0e92bb383477e42a185422572768ced11c12109476d4e3f8a0245126b7c6690daa2e6a446cd6f1119378e7e49362929b250c4a64db182c6123a631c9b91526273a07bc0f71f292a963f988b1035d10de36b86c90ce1107e6318aa5086e107a4d6c6fd13591e1e280850d0f0d19ae36b86c90cd50ebe8208de3221e0ebc6d84c15982a30be61783b9077e38fa8a7c83d0749450e2ca8abea28314441d24c0f974e14446075127a50a17dc7b9c0fb01ee3dcc16045858b0a16241c18330a24b1bcc335504f808245dc8e0853b0cdd335637c8cd497d348642f8483d8b0a2fa22b3c5670a4a4b9a144c83d209e0a22891c6c7190d448619383211491173e2c5858717b511662e78458a21f41046d650ed807a43b2885cf0510b63622648c33f1921441e9ee92eaa1ff49741d483a70d122f6a6f6cded02e23992879d139152d43be31d91cca127424c076921ca04f3f447338439204d356e01b8d5aa1db00d401c8d5ea02f056483349618d961b04334478b8a1a1e2a20dc41b202d24fe49f89610632251a874c6cb0d9a1572872d32b0e7d2c1619f8b049eb7087c7ad4ea582463a9286fc423232d275e33e89d681d3008c07446dd837e1b727bdcf7b21d930362188c0c9b8b06ac6e247f180761fc21bbc8ad06ed170e02285c28d0b00f4911415f8d0a057a867c4770a060eac0108505081d11be0f9846ea17b15640d74e1d86aa3872853c6e921d12f1e2128bc6a12f035c4ea408983aa0222433c5a510cd3bee37491b0831700e40c54e5981fa4eca097c63d025d390e0df93829817109c72c44999c86302c24c4e439f9e3f5421b8e429c6738cc71784191f0529fe77d8a7f05e22a624edc08d13b539662168e589c6710542178e32a11729cc521832512653f36011888125b931f676b8928883f107c63e8fcca1070074866507d8c0242d487e4dc79b8e40a25afd13d091d274623b92fe935f27444d789b886b32e541ac8b5e9f2b03ec0cf4b23983603941df8b2292772534178893a963734541df8d22922b0ee47ca4913922a244a4e1ca43163628ca48ac9c3064a0c5c4db4913923a244c48a4ec79d8e35ea83dc6ab1166130a753cea714593fce7508a3c855f407c76a8ff3055e351a83bc8b302cd32d68398cb5076232f2839c3bf076634ea833c091049d318e8b38c6322f22a92830c0f90fe502c637880b09cd71b9473584e497f32fe40d7505d93ee0c644f24aff82da071c0328aff2199415637a86a8a0a7024c1d3505180ca43322bac5750a3528065018a00a09b07d44f14ef585de1bc485b87a10ffa3bd281ac5f1134d3b5e179814a99ab1a040d749d599aa275478882111dad3bd677a897ca0272e347ab454d8d961532803c9e713ee0c9448f5005a1ca34527e3ceab1f46087c68e4fc38436083c679446f83ae11ba7abc9f11eae27b270cc3551c3136866d0812a940712945014fbb9dde086468a4f9f804606140c3803f115d3e6e494832312713e4e18d89289ef70c54190892682bb0c440ae8b4f06193ab668f8fa9043e3ab27bcc4ad094a245a683c999133a268c4c48d071341116622c93a70a35356e01d8d5a8c7318e42ae4f759dde3aa41098f889cf7085c10e8e7a8db71b6c6b84f73867a067a48dc02306b21a9a488c91b12220bbc48a4f6f892625a2033c067024a0dfa74ac13f1d1d39f673e8cde911b223412c825f1d292cf659e8d7a9edb14048c74f6b90e2009c00481429d7b0d4c75e4b3996723b627b3ccaf19b2098c6914f6584be36ea712c33d060638927b1c1dd02660024023819f00d602440134f359ade3cd2749c22104363a4c79a4f6184ca096c6cd4e89898622cc2644d9383da07ac28180170751278676b822119c507de4f0814b05e607da12ac2551b2609747444d939ae2095c6c94f599f263e927aacd5504c209946238ca89ea312b44254c07980e47622cec1a90b393d1e22681ae9e830244126468b8d161a1c5cd4ee98bbe4322731c6e90cad14c62968531264a3b9a72ccc0b1cdd1b1636986c50cd91ece3d990928b1f153c9d3454d8b1e1532720c89f0cd138960cf8dc581ee2d3a346c68d20e5365e029837e9aef1b5489c42df85be41e26bacdef0c8e37ca6b0c0210185272e2f8861f0a0218fa09fc9cb027d33fe0328204994b06247e5448b8916210a649d2950585324660381ae990f11bc1054129831204a263ec4351549318e552843922cd)) (q (ReplayFast.packedGroup 6 0x122a3add03f03ed1a56230845b120d194e2618d771d4518f60a58b6f168d144e3ad81e48917250c4a64459803e406a05bc0b70e662cda1acc0a30142231212dc46f20a109560928bf908b21b4c9e88a8683f726a432988cc83b7011c33940b78916096c0df81470242051408983a10f0e444c3d4903f04aa07ec0118885016e19bc38f911f03b61ee4358830f1c2e36f47dd8513030a13043da86170c5e0d6205bc48b028a096c8d083a10f0e444c3d4903f016e04fc0fb8b391e21122e12d814523420e843c391130f5202dc59f863c84b707ec12d871f09161a540a2866f0d5e1ee403d911f04aa1e1c05b9113061e201c6de91230de6244a403d113028a07ec12d866f09161abc3dc911f061e427409286b12252123c40386f309861aa2403c48b03f6096c34a9113223e051433786af0f720c3c05b89128d2b2cfc12d448b84b609544fd434f939606ba12dc2550916201c34a91130392432c3608311069e435405b8855027e096a42ac90d130e0c7c4bb406780ce0e4234ac25509161a54403c3dd05551a560e48147022e0d3c86a90b30916008c12a81fb016e05141ee82a50d2a17944c08985130624344ba897f130e232c0dd862708be0c7c224897706ce090c1c887b3808e221234ad10507220f3c3d9448b84aa07ec05b814509160aac84e8123024a21542f28978891709540fd80b7028a072485990d521960d3c0a386df10aa122c4c08985130625ec486897512fe261c26685a5036e0cdc313845f23ce2a443fa8695100d2156882804520c60e4428080668917435405b85e484ab0f6c42a848b03f64bd4318862f0e3e19bc01183a1028a09544be828b002a007470b81c91109122e42a81fb25ea18c431781450cde122c0df8147024225f2245c855028a07ec33792f50c621ac4317911f222625f438c801d091e19bc8ce92f50c621ac4261848a92fb467482048558f0e0e8405b8145222625f43d4813f234221540a291a1016e0e843c391130f5204fc81f81fb15921e6470b81f704da3d6468e8fa31d563bc47d2851f005e15140278bca92fb05148d084df12fa02dc1f2888d13022614465897b121a4d744f0497d828a468426f8e1704ee0f941d080b7222625f459082e7036217944c08985119625ec48689e18dd602bc256809f19ad25f605b897d12f326044c28979121a3bd44ba497d83ee1dda433cbab1085137e0e48f3c85df04945c693a7041507ee17785d909be0f741d082ab054a07242dd814703f60a2a26fca05213a04942ec855f016e219c4c0897f130625ec4be86ed0b4a129422d84de90cf051417793f111190bbe50281c705de176405b911307ba2cfc4f0818512e6268c4ce89a513361664248886693c30bbc3c385710aee444c0a280b70bb2278450283dd07122cfc70b827b0ab2343438c81dd154a2bfc5ca8b9713012bfe9ae871903ba2a945ca8b97130625ec4c385a50ad52a962888b5f1dd915660ee8558940b176417789fb967e0aaa4f0c5d9024a435484e82aa8f0f06740d5814685df05149f8855f016e17643c382ab213a048c09289e11d2a26044c2897912ea25fc0de82ef193527862ec87870556427409280b707ba0e2438c87b290ab3a3c4b947b3827e38023c3c14521aa4fc405b863d827e2ce44b945e5827e2ce21d0c19b23350de61d088d483e30de403541dba22640fc0df81470bca1e1c84740b7828a33cc05b81db0cde07c4669825505561abc03d919d218909563378789233a312a0edc8551246051488981db00f6427457f81230a02468c86241db828a46846798e1710aa27ec10080b713c20aac13f8277124609542ed81db0702404a0edc12303b6051462587b30c7a41e40d78aa50a7e420492b49fb90aa02dc0a290490722011c4fd81bf028e41d4280908e93f702dc42a9049072205144fd8501234527ee05b8855028a41241c8804721ee082a42ac145016e468466940b799e6248c0a2911327e202dc45d855115fe35920e6ced713cd02de05b85512226248c57f8cf31ac902de1c48cf3028a4fc40118e970af20aac84e812522263ca40e683dd10aa32ac38c80b71b7a2e6c3628615223628144f5845b20ba27ea655cac7041e086c42d8caa839b05149f885791f2a05149f881cc9d2f3d940928f57028a4fc474b8f949ecb33cc84e8d6499e705140e490b3028e04847b2910f13c233cc88290c4a21f4fc42f988ba9ecb2cfc7b24fbb848e0a2a7b2d0d51eae05147b291a11f753f1e26488429f7742cc6698ac904a93d961c48f65039205149f88147024242cc2f98e969ecb05142ec878b21aa269c89e84fb168f2d1c0a54f1193022a4c4bc4b1ba58e3d947dd8b1b077e086477b4e3d9c7a38bc2188f8c8bbf177c28d48bb91764cfa45fc0a3014222fa679d33d042b08547888cf29edf16ec8874215842e08546a44f1184420854788425b84b6099412c8f3084b7366412d8df093c33f1c4f0821d1edd443e060828a9ecb3d94716d1d5044208546c64c4b98960e4212ace2d04a941061c883db06fd2b2613b8ac8a06706bc387863ea03700740b38064839b22340e68e979e523a5c1328ca9042a35b20e6c2a304ee073274bc20f0436098c6554cef9b0633bc74b5005806201ca294c5230a523eba7e4c1711e7d02de70b80b7055538f6216842f1c793f0e2c3858b053d3d966dc8caf0432) (ReplayFast.packedGroup 6 0x296c2588a7299cb12942558a6085070a0c5e7497b92f6353c10e8ce4971f0a2c5c78ad29b4b0e3c0a24d99933226a418c899a97fb36946cc8de51c46376a04bc09708a51286230845d12c51076250841c958710645fe46cf83ba1b3a2dbc4ad158506c638c81b086f716dc1bd4cd586763352143c587050d272e248884282331bb408c498f82763d8a48dc6c313950d76268835c91730d4c4c7454d8da61532367c0911171171e379891a893f0bac2e3449d8d9e127c24e4f3d8b42168c3aa441d883a296a794c0af0e99025e0d081a9012d3c460bb81751ab93c3645781849e0f27dc48f84af13e13bf68038efd1f3538d61618e3505813bf68909006954303cc3118aa1057d3bd692a8d9691b3027c46c4ef1921e25cc18d89989b2f445c1c892391b2d08ae1158a4a89cf296c4968a5d036e1bac2734bad93d6279c4f88bad123d03ee16182c101f644b2772cf7b145a3e4c4f349c181422302143c28708e9106e4e0841b14b53b869968623024621f2315c9e513da27ac4f7862b13c53a9e210934281d301f40744e9b80fa444a74cc0bb07d13a5e03f807d004d3a560dd88e09d1f0e141eb4e6f8992107a620c4ad1881230e0dd88c29cbf0e441ec837e9cbb3eb47d086451f5139061ef82a880cf019c0a345c58dd21712478c2f305e223c2716c0450ce503de07b82be958712dc5614d3f9a7e05cc65c4d7b8366027c8974d79a37e354a6b1d1172259358672f8ed30832382a6a9c1cb02812c560e59238946328c458a8a3e92d30e045c6425392d2094c72e8e6e966f008c1c08b3707d133ce192899a995726e481b806a97230e045c84c9b80323266966850d25a531f6874851a98a7070c7cf4bed867a0afa511c62714452b0e2518ac2968f35e416042bd857a2fb22ffc2bf0bfe0c42532c45f14c90a5e5a382968e831d0403b45cb8d6e172a4dcc0231372390a61dc409152d30760ff82fc980f43e43398d610229212636a884897f31bf472049e1830a44ac833422d860208b2273c9e109cd2fde9708fcd099125b65f4861e854323444b682a0883f3fcc36c85fd083d2fb696288728337068c0cd817e91cf24bc04f88e6860f0b441698307034e067a5eecd5704223c725cbc21f042633ea5cac3d91df92dbe425899a96bf0814898917e966f02ec1eb40bf9aa63b841088f18817702ec05f461197a614bc0f48bdd0c210a5e14b8fce909b03dc426486190c20bf231cca0908b628fc518831914d10dee1bd863891a723b44694839933e295c5068a5d1072288258dcaa502812c4e99a8415085a2c4a0afc15f057d2c4e78682111da52bfe04f8858954b05f40bd819e923b04ac4ca90789093452423c8f47123920e63748838812f025c424460d8a5e18340f44aa18bfe481a183c19f060e378a439c87305d126863408bf6933b45fc752462b893618aa1e5c14b135226944ce89a123120f2a548c6e918392a1e15f888f058203dc1ea921894ff3dbc1544a7d95a60aa248ec6d5227912d625984b11239104e20984b492d312c4259849b12d11076530849714b1106e24a8a588827104c20d84330839106e209841b1fa920a641491ee854323441504a6b84e241e417e4a1b947a212c52d4a099542290a2fed2f925f617f225acc3b096a3f6c20a90188bfb0c3418585fd216928162b085c893f71584861496d893612cc4b3449d92da12744b349e18ac2429a4e3cebf1a5a084478349c1894a126c53549bfa2fe08124dcc18502ae22024dbc6230586047c0a04995932a4bea4d8c18722564cb2250c4a1094a29ca4d7c6231b8a05024cad2f921f9264e6758ee504323a1a3f7c3390fdd264604f80ca931728f45308319145d20a641485c88db31b647538b12930f4be42634985943626dc0fa8a7c93073dcc161441d883a3f1214bc2971af60ef476a498187660efc80741cd839a25ca4bfc42307623a624bec5010a1614349968c0692f7086c1108edc92f326644878317133525de4c5814a9277410c0a349119276244249eca7f135d159602785450ac924ee49d82f305da24f24bacddf076237224a6c6490c9a37f24a1ce170baa0a2a327c6eb19321bac327494190ea1a9a486c053033e0234013490b89522e0a483c08d141124164b9814b05e2278a47fc0f30f9d234e1e9819e918b0e4c3de469d8d3a3ecc34d8faa8eb74f74260463b999210e46a6443798a6358a173d2e511c108564628215077a0efc7d542159b760eec6db41b1a40e4be484440b18162176405b8391052241aa058c0b10df6176433886310c5e10dc88981450722410402981bf21f102c61f088d30bb202c410a80b705361d6c3c383a1028a444c14883e507b606c417390bb0c7643e482042e7936224441bc8f7926ba027c270905911fd06c63ec82e7036226c44888f7909c21fec82b8379013e23fa058c0b705361d6c3c383a122260a441c883db06ce241409f87d905ce06c44d88f79135e11844e0899501622722482c0b705361d6c1f28e2d120a1a5404f8c7c920b0b9c0fb48ff9a0a48ac056899091a702dc14d82910bb20f9484d911307421e1c58d813f07220f6c3d48367119623fc48c89c7137e234c4c9809f23be46ac5f648ff9d3611844e048cb922e26e47a889ce918b3e2c7c383c11b5913ee27d8fa690ab1b54204469591fe1a54482845d1215201e49f894108c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe448ce924f0d4e201a00dc0d70035091e341804b8dee1a9a00dc04b003602da064c66f0f6a188200dc04b07c60f7406482470712071c0a381230742434c889814507ca19cc00b801b051e0a64129826b0e320a4c7e1866117d22e6a149cd0d137d094e3c5833103ee30e41d48ea309860eba123c3dd07c6012c1d081c7028e048c8699113028a076c33980670722005c14c850b0a1a155c1d48c391d46130c1d781f70cde1ed457140c980960e840e38e2d0289012e025838901ae012c0e380c901aa076a064c24705f60bd41f180c9009644440e392390282048414982051e16139c4b9424781aa012c1c083dd07c6032488882eb038e0f940ed92390282445c0918e17048e0a8c287424784da0acc17e81db05d6091c38c827b1a16179414b8e511672094c46542978a72198c2e786b484a725845d191db0992205c12942479b7a3c9c36685b90b8e3bf2064c2990096071c06481a303b6445a064c1c70096444406a8b2105fa067c090828f040a047c3ec81db04a203141f183dd070203244db818901ee4a141f38de30992127415782531fe5032688882eb07ca091c29c92a90cc62fa483a80c9002e43fc75182a1098633d44da88cb26ba212c1cd424792c20c3c468404b81ae012a0b2d23d1cb24b22025c3e5052e05941c2855f07ba0f8c0e380d500960bd417d8293069a1e2c19889a7048e04cc87c86730012067c00b8c5707522fdc4214247a47230e40a5863d152e20e2025c3e5038e012c09986730012067c00b824705463acc29885770ae21b3c1c145318f1614c44d386c30d961a9c77e42479c2e09b415982470cca199c2bb857112823bf2123d04507ca0bf41988b8d075222347ab8e008097385c13682b3208a48e40a091170096047c0918c4f05fa199432f86670aa6091c04a827b1ade194c65a45e585d62eb2273cf57212d0c2672885e482cb0f741f18297038e139c09990f901aa19cc0cf801706120d3414981c70d5a2dac0b288768d5b071c5a7871d05ea431414982fb07ca03144468973212e21646aa8f5722be1ab44b685030752256a356c88d0a7e2fdc78386ac8613071c33980170266067c87c839107ca219c15183031d66257417e83f716aa2f6c2e7830896ab192c77e495d825648bc1bf4867838e2d3c2a9c2eb0a1f22345d644e7838e0a5c1ee8b4f07220f8c17583e5247205048e991171b2e45f408f81210a1a143c2a98c390096009c43382fb1e962a5c273895d0b322972433cdbd012a219a5a7d1a103da14046cb49bf97463f1a4adc3bf169d05960b28eec91a32e8c36c40b5a2620e1405a429787ba0f8c04081c7018a0a3c737829901aa0a5c35788d10cca199c2bb8571004609ac4a087191f8d2346468923904e21f640048673002e006c658826b1f8e18c4138864b0de6275c7cd48d18e3a26fc1c882eb004609ac38c88d1026643e40cf83f7255a02443798fc691a3094488b804b1b2e313c286895b1872270c75188d11096130c6a38b3d14790a5e04081c7051e0f9412882fd02462c840a080f121f219cc00b8da116aa0e443c58331134e44f4135824f02ca130c1508413052d2d56091906b06fe14342ab922f16aa3a926d0d07920fa36827cdc6170b9e0952737c081038e0f741f183e503b20a6406a82691c5a48e40a0911702460bf47cd8ef50a6e432433389411cdd3e6e280850b0a1a41c461c80170752219a29fc0230a7e2502785d1051e0718f459c4e63802e41b2709cf57055d32d62098e12969f26f48854b43809e2b7a4decac718ca26ce65a8b4e875745bc731439b937626cc1cd89bc834f130c26486f31165024e04983ab034d024604881a70b162d0a756d06704d5384e3558ff2946f384c78584231e05280e9d189f68a630c0c43041498a620522356c6ad146d280604983a892f7280c500448592f63ab21d5c48507553d2e2808f4a890f1a042434de3899248d262bc4fd20ed28de0a5891f13e6277c4f889730ac228da181c0910606315c6f14a9d953a252a396c72d020d3e5686f8f9c9f270bd485d8f7b8d86432a78bc5e71e2e3f7c2938fdc9e2f147c2908fe09a9f353c78b4a6594ca052a56fd0050062438256ac1452306439c28080669303083c781447f88fe414a4bac9751301217656f8b0110ba2b527b9cf651b9237ec1dd8df49ecb3d947ee83bd20553d961e083bf1fad3d8e850897592ea3d661dc8f58930341bc4c08dfa9eb326047df4edd9dba3bca7aac64d247d182e290860a9ea31494290851f1dcd3c5e49c84ad14e53c3e522884b14dd3b566fa902b077240226a3cf0f1a8e319476a45ff8bfe26da760c2651afd39464468ac91ea9182e322860a98fb1b44353482b9ff63fbc728882b1d810326011830f019231f276ecedd041e3c5a7a3c5d5140d367e12b8d9e821f043c8a384109a4f175c41e4cb189060e9a454ccf5115221625f6cf2b010a372a5a7cd2b1a4e0ee46584129971a04a2503cbed169d054e4f489df13de054c4f24a03940612c45034e9590f20a924aec9eb12ba25ca273c14b0c7a139a3e6c7cd0295139e273899e9c471a3416990ae9553133426884d3155125f68e6897d2481381e03e8c4e943b0b2c50e4de5882a381a34fc6e10d3d1a3e2b7855b072116de74a8a42893b16dc24e4555840e155434790bc9bb7445c96e4d4f895612dc4994ce599ca) (ReplayFast.packedGroup 6 0x60405b42c38046135c44242a785860a9a362c01b0742023402c468b82b22a8418542c3822604440ac833d037e006c0118bd9207e2c8403283df01762f3c8e7911f240d0a9e59f8113022205640df801b00462e6434580bb09b221c41618e21258a090c15342c3867a1ee41618aa10d8a143428285fb012a2df2345c023067a06c434587b905862a84362850d0a0a17ec5bec36516f92e6637d8b99061e2cb63dc8b2c97333b3488f468b82b2008c187868b223d2df60c487b905860c142fd923325bd2d967e58fe1084a39225aace7b1ee9152e13d854a969f28340fa8a209687019c724430789b60c1a0b1c163081d2cde01a85678426159a599c16122592cc6005804d046209b486642af8d961b0c23782ae96471b0c1698a0696273c7c1088ee696030e548de90d11df5138e26f82a4831f116c1f68493031e138a570c9fd05512b1633f92169567447c38f9122953b0bfc9454a7d801a4aea53ac52b10cd291e21c8ab293db01b405b41ad8a4a087c0d68be2937f14944dec21f00a211d24dcd1110161269e23b92ea92db10bc79f405b80b63df24adc53d24d5016e02d8daa929333cc487412b85fa487487e812a92831b0c3808860912700ec01b8d6a83372df444440d581620aa2021c0d5033614e483a80431bb5066e8ce80d58a9e4bf490886ab217e44441358b110336468c02385010a060e2c1c080d5119e0f5c4a08949049e0a3c4494949803a08e4866813319a6341a4a0c023047a21c206ac04725fa411c06a8e77240603cc59b48cf8d562a9481c8c7c8337066c355911104d62c44465921125fa006c96e8b910dea0a4404848938f7a224a465c6c31a1116e601185b88a9f006c2a785370a6648444658385119d03a60df807f01d1232e2bb854f8bb222b400d88cb0af6153c90788cf8bb209ac19892fd07fe42fc97583e907ae1ef482384fd0551232e59f801b0bb222b4957826b00460aa411d827b113e15c41b248ada36a460c6ed487784d229f22efc6a30d4217c42ef448d891a30ea433c04f042211d2289c52b0a251ad67a5853b0d690d762d3835c88ab495c8a4867d0d490d1e1a3845490bb3bcc7408edc9073006c152480782621b72183c30713051ece28285011661071e0c381c7123d1d6e3ad842f1bc91d6e75b84191c091d4e1ab8f4e8e5f11e483046cf872a1cbc3e491bc8d5f006c15546ad872a46f2329c6e30b2a2b122f2d1b30f421cd43e890110199173e4ef904d12e516e64568ba28b0732146d94557a1da356a2a9c8cf0ea62cca284d0210a1247247e94531a0b2032a287c14503961eca284c3bd077637c227dc0f91861139e0d782d3111d079601a81e488eb00bc943441b83ba21c4126824b07be21f21d7c277148d016602c80c2855f0b5c10341798366027c0bc429380ca2ec20fcc9b3043e2b1a0e3d21f1bd906966f48fcb07664002077c9491539035e6b384311bf9021e4f889e71d1627da040c0870afe3af2033c1711b95006e06b80ef0036019c491825107ca071c0d584e7233e075c062919d0525006e04080670356429403381d703e60cec00d80ef0dae0cf419f91d110c219040d281f9022645dc062925f124603941288149055d0696033833f0676491492781f7182e307c290806703ae2b84062892304a231945cc9111164503be03381a525ba006a05aca5d0b2a2982033c0670036071c1f2808107ba0e2405a853309ce06840908023075e3f3405b8ad5051e0ffc2b8865b0cc203bc120826a87ff1e2c4d340b580ce0e241ee80810036071c05a80b701aa0ebc0cf8b1b08e90ebe00d81258266285a05ac06707120f8c040801b038e0f9414780d5024a390c4dc8185208644ac8c180b50a621abc198412581020a6400d828f00ce071c1f284911636068408f8121024a048c50b8bd11f9a460c09983af1a1a09ac5d1823d1b3222ec31c858314350ebe3c581f7227213ec50d406781ae019a106cc1d1c2d02ce8d2884280f7480c3ad406780f6071c1ee83ff016619bc8ce8067072214042868557019102ce00d83ff0222044c03d81c705f604cc106911123464674281850912c202cc43e819f154a14c47a09391111a2a3a106c3ff0266006c0e3839101aa067c5528bc1108501ee00d850f07c6071c20d90d300f644448d1903f222602dc280828f053208340fb8cd3027e141a03dc01b0a1e0f741f181c70836434c81f807b00ce02dc56a90c50a1a3d2c14c8cd3227a07dc27d83ae8a1f106c00d81c714e9106e00d83ff0222044c09983e3038e031428791110702468c28185050a1202cc43e819f154a056c655840f08a214c47a0888d0836384a298c28f1d59143e00d83ff02660f740e380d5033e2a9423ad0db10850ffe634801a875f04fc63143459c660d12170c2e121de47621cdc45d13d9094e23a83ff10ed006e12989230035094e06b8252855f0abc216839a855f039495383af03ad094e1f281c7003606ac129925524be139c12886d707c60e148b482ae89cf051c3328f4b21910abe92a918301ca4a9c95981f903ae0f940628149055e19041cd842d075f2d0c42e439b83ae2c046328bbc855f460c0eb81f30da20cf4364833b0f1604fc89e8b130d4e24fa129c0d704a6071c00d81ab028e49545b2825103ae03141c08293976a09ac94689bc84a7006c92a81f90da20cf4364833b07c6)) (q (ReplayFast.packedGroup 6 0x5dc7369111171205a48bb8019002e05d470a84110a8f0e14729441184520a765c48c2f16d217642c28e6911da0ea45d3831107a239848fe8383053a1e2c1628e2a82eb45dc00a90450a6e07642a88bb123963d34147828d04fe0d94173400fa2ee00a48889183001e05d42a38b4282eb10440ba9183236a49542bfc53703b219942bf8519a322146419885de8aff19948c191b524aa100e2e985d72069003e0078403230646d492a9177003214dc0ba82e3082305c46ff42e3951217dc5739285187e1a8c35081af05c63ba2007c57f208a09448bb8019002a44448c18537236a10c40b88b43080632f4600852d19321e9c8b28e830ee2003c6f4818921fa180416882ff04d2367497c8233082215f42c788188aff05c46f8454988623f4a2a3c4390a5a4afa27cd10722510c2e88b830a89ef086455c448388723cfa220c73f0209103610c8f0482eb05d40b88df6880705c46d443b586023cda1cfc4bf152d070e154839f051505fe0e1817e873f09a4155436989323034545843520450cbe0aa8483184640f2086c171006603842f1830121ea043216ac2d519fd0b3e0fc802c856f32a41328ce884eb1ba445a42318dea41ea0fec8750d51020e04182ce8217433c83a80170032303a06ec52b0fba1f543b0882d0b3607a206bc08f01760ea2044c0f320d24cb40d880bb1dc1020e01680891ace09841c08dd30a560e2c04180511975020e1c08dd31bde035c1c9838b234632ec281802f03d21d5c3b8800706da427c1b883c909ee1c641d48d9b010609d411840d7887610f46f38c2b227902266f7802d0702374c1c58cbb00a200e429581e101121eec39487610fbe21640f4809984a22b3c79a40898a5600b41c08dd3071632ec0289237007207841b083930112150427c85490a8e363404c836d087610f42208de7081a369c07080d70f0a0adc16482cd0f221f1c1e1842b02161d0c3ae820703d209dc79a40d78072040c0f0873f0eae2f940f480d71e6a14e45cf40998702374c2a4803903c20e4c1e483690e323cd413a91f90e32366c1c08dd30a92363427c854109ee1dc43ea8231001e020c1d483a70a06144423690750806005400c8de7041625a489c408980a200e41a9852b03c22d245a692d706e20f2421d843d08821c646f38f351b3610342c08da701c207a473c87570ebe02bc04487450e9a06cc082402d8c6a098404c83b1077237241da86350a5607840e8857f06aa00b46b3919d23460e2c1c08def1bfa14042828cbb1ba600bc0288bb51b7242343ab875d0ee21d8c3c2880b01ba369c2f187550a92363434c832f01fe366c6f3913d12d209dc10340dd81e6188c96682c910b207f46c6402d969607846f780dd1bfa41b41c5801500320e0465d8dd300a211d491b8c471b72037c6f384190059037e29c85f525521dcc4b48479190e0d3427486a327c2198c38240dd96922d343ff8431073e1d5c3af8de70a2e1d143f480dd071632ec4288001001e037c0708da7081a4bec21d846d073a119473c81bb1e51166e2cd9342876b02641da83b91be90e5600387d506da0e541fd463581320ee41d886351b912cce0818cec8c6b02641dc82ce805b038c016843d21ca042a167d1111afd02666ef8f590132444476540998132377c7ac852b04c6377c01a81e90ebe1c9c7cb8ddf006a0e2c69c8e7f0e120e047f340ff882e4d0a04ccddf1eb20e2c6ef83c120123d646368d390132468c09c81332222140428e8ecb04c6219c78480611636076a04ccddf1eb234e48888ecb04c614ac8018e5722223b2c015838110ce3f9c784835300a202647ff80ff1e5e09dc1579169081a2ccc04d8e7881ff08a40428b3301fe0b3c300863496673b2c0e88e571eba03848fd491b89d21a8c264439f8ebe00e41cf46d78da6246a2c3c0231665152e2c3854a85271b5c1494bc383923e4a591c6f7182d2a263698b2280c301845e1455786c2155a141c0610505230e0de801b1185263e0df8caa823306ec08c490d8272263a15ec023057907760ee890c82bb0cf40ae491b8dae246a33cc0231e19129e01184a68ab3008c54444978a661562238c679092e11c260bc68125e1092e483824a97ef008c0df8f0c97b3011c82f4949929226a25decf111b6e05c471b498193023aea5a3c14b05e22892385ce750e162d1a1d7c269075d1c2e1c4870b07163342385ce751ce61c2c5ec851f17792f661c08e549783349c2c24bbd84c226f25dac21b08e92eb614a82f524812d1e72583bf1ad51c2e8888e0a82bf06245a391dd02bd0e36028870b07192e6e1808eea910b22141854b9991961b625bec6fb0cd92a8690d932306c92a3e00d82a8946f4824146824e9287250c1554885867a065c0d181591c591e5e00d93d48eb706fc2fdd163064706fc01192dd20163a5c88b4315864629244fb831514710c8e3488a8f063a0c8c51645c18eb61e5a153c20f043a28da0c0c18110110a5e17d86ae830317040c08133067a044c01181bf02220564153890d05f221f41ef8cff027617ec18786cb0d9a25842ae8297072117ee17c82fb027606fc00d89b70f7217ec33486fb055117060c0813310fa044c08883df05f60cf400d80230cbe0aa476685c0854f060417c868a8303056419e82a7030240dc3074181830240fc3454181837e0cf40ac811102260b0c153808d047a) (ReplayFast.packedGroup 6 0x29426d40f9814a03e2156c0a509ad0a7e05284ca853b02941c1426f814a0d92132c0a5053d00260528008835f02940d7419f814a067a12cc27f1d19092e1c580b6823710d408d4233814a486436a41d7814a241c12740fb81f645d20e9c017210906c60e982f90c6606c43da41d3a27e074c2fb81d6845b2cfc35741d3967e074a0d8cb3f0361075e0eb8620845300fc83441d78a662cfc17c863300364bd415541d38c660be400d8b7d0555070e0dc85a5015e179444441b1803635920d5c0a5037e110a0cec60309f906564f589f10952124c48f8bc913dd05fe216842f0e1500e601c832c82ef029413741758f6641c20b7c41505c905ae0529034823710cc385410d84fe472a083c10704be099477341079b0609846ff4105814a092a072c35911b2247a063c4a30f950316323870a814b02941c4838b035606743c38141233a4912052c923018e0294072833d0682031429d9274818f029492480e5067a0d04062c0c704d5029612880a501ca075c0628b07020e2c3401e8104820f1b2436886a703ae0cf419f834104d22c745a88b57162e1a641808984820b2d2c58e8b5116ae09ac2a285e30452386494440c7a516154a062c0a501ca0cfc19d83bf248a19ac0fb8c1a814b0d0419d808b8036496a03ad26f17a101ce35086a308dd019e3008adc805301cc03388091b96002c03980291e9243f42b48fe11f9617847248fdd17de1d1441991851fa500a60148f2b0602022c0148f2b0602019c0b4807300ea3922045c9e504b2372a03ac0e104a2372c0428033020a1cfc3b8878507d608ca033c0731c9200a4795807501163d241808067124d022e03a80731c92002c7ee85691fc23c5c045407580e600a403a8fe122ba492492391150032029417c8d630c350296942830a80eb0bfc0398e4900163f7429080751e92022e04580a50c8a3f4a052c14b178e0be4652408b80e639240198dca80eb317c3c2882d24f23f4a039c02900163f74873919f0a02140c8ae807500e6022c18686cb0d8219a456d8fd281173f747e98645029625842e38b3f0db101d6873915d0a02467c0148f2b01ca002c7ee80751e9238841808999011605f409d8133163634ac030840c81173f64355869b147101d68738505234209440148f2b00163f742e187b30c463c141648075027634aa03ac2ff17ae1da43b3876520ca022c7e081b107920f3c96d8fb680e703cc022811480533f4c0058fdd04d20ebc88491a103da07ac7828d2b1c922d0c8ae8029009e08642188740801f013c3228075102a13da005d1110016003c822918300e6061c0628269014903167ec8fe10d561a6c49c40a5a222002c7959045230601cc0c38dcb01ca46d469580c7001e45dc01480150a6e19947a681071e0a3d2402780e110ca4fbc220407380164444072857f208a09a4005911123063f846e580c7001e45dc0148019002a46d47958bed00e63d242a4810c80e73cac0ea8d2b19323c1402789951f962d941ab80e318f1002e063800f208a45dc00c8017236a002c57d8cbd04d234041de8d5100e635642968439021a34448398a8917822e9c8cb8d4280e7002c8da8cbd077a354457d857e8017460c8da9255001619941ff86650805002e8c1847d208a09a400580c7001e09448bb802900e614b479f407380b6029479c400b82d601cc8c191b524aa031c007904504a245dc0148019023609a4083902908fa002c06285d902de05d490891d303860d3427e87ce82eb05d44568ff282eb460c8da8175222e05fa0bad04504d245dc00c82f5130e0afa0b7c6ab030e3fcc1a5911705ea17fa08dd17700322a248228269018e10e40b58073230646d492a8351001e45dc01480172222046c7898f3103a6013c0428c790a1238040718bc1174e40520b5c073230646d492a80c7001e41141289177005237c421782691b3a02946d481071bfe046e296896c820f45dc00c8a890a6e411413482e3187e2b9c00d9323165244b42b181a30385029607081071cb61cfc27884f31b0901ce063800f22ee0054822853725de01cc6d487f11bfe19947a64073a2ee00548e59183236a4954063800f208a09440148017222214dc08d800b0a1238045b48f2307063d32005c42f02d601cc005800d0e5a02920b5c7250e461d0c39593cb020d046e8da8537230641148bb80150052003c06383bd07662ec4977855124aa0d4412880170136046c217816b1cb6041c27884f50a5a1cfc3838771166245dc00a90450a6e09a47a686651e7105ae07080e31eee3d7c7b48bc1174d046e9778f710fe23d343329028818f41141349177002a460c0638e15222239248da8ccf208a14dc6b48e1b010a472c13692ef1c5609441168f4d0ef219943d68e6918021c2a063d183222245dc00c8017208a10446b48e4904520ef41c28e6d053a394a007d177005200648229111230646d42af800f1712333c7248d6906a205ac0bb816f1cda05d406382690bb2386c73485190e1611f45dd87a7000e065470a804f27de046c2a34195a30644440078e491ad217648bb8029171205dc736851908fa1c2c5dd87a70f0a41141348e1b002a17cc97782c9056a38aa08dce1b17162e1c84f8c850876046c730886d032a1d3c413871b0b920ab418093088a3314dc0ec86650a3105d68c1800f208a05d4208c2691c3505d68c1800f1ad2))) (q (q (ReplayFast.packedGroup 6 0x10a46448c2d186e4bec4d38bfb16c22faa06dc4d1099a1192027c04f077e30f2027c3bf08661344266804f15ca0e1c6108c33249a191438d404f8866036c02787071739036e26884cd0eae1d7c00387e9249a0ee46108c27186619142318431082e10a45b68c2d0e4a30da027c02b0866149c12e84d3009e30841a9924d0a8601443dd877b04d22fac5b081d50b02021496c8bfb1172004c17f85dd01b60b12027c43304ba0e342698c330c8a013c33783b9184e0f3c4e4404f8c8a0e34015822f179a013c89a8ab8845f43742ad806920922fec86682c904da08bc1348bea845f09442c0822e871b00ac2938251043208845e68c1104d22fac0ea8581010a0e3461090dd20d641245fd826d059208ba1c6c4d106a649342a1838d0eca1d4406d85dd0bc64b345fd425d8db610cc12e8c8f18860e041c4838b18ba327457e924d0a421914003880f259e087c8828bb884bb1b6c21984d309a20974389872307120e2c62d8c8b15f201441b687b70e2a1f9c1dc8c6f0e561cb420b8429234632048678c948e5b0e249e08c8102160f0464a472b9916134426693d308c91c8e38984d309a2308461e838f15ca01441b687bb0ec200ac822908d17391c4e1c083851879097636d84330e261c8c1c0825d0862105c2148b6d185a30dc39283b9184d1c961e78c8922824b0212ec723070210cc36d87130c8a134c26784d1099a118c3f187d507724f046138c2d079e49845f583c104ba30dc23b89fe8e4710cc36d87130c8a1344266872318421c9423187e30faa0ee49e08c4d18a2042c1e08c588e4b10cc20b842918a2316408583b918991c8e389864509a21334926871b8f6e1f9c234471398660e041c58c5515e649343dd8761220a2ebc383c26317c51b6e21980370e0e1b5436d470788661c1c37e803708662eec3d38007077e327462e838f0e1f15a457e46fd870a1c3c37e83bf19391c3e2198707885a1b6a37ec433006e19cc36dc3bf191d1b5621686728da30db40288af88d9311e40d7467389a213343394679a1524932339cb63177519ae3358ad704422eda335c21d04362be2332d3b701c61c4a219c433194517ee92687bb0e521c22219cb5908662efc1df9111189110ce2198c49077e2d622b4c4d309a20542219cb5908660e24650443384c610cc2698be30eae001c96d838118c110ce5818b5907160efc624440780fe01f44408b7a86570efc75840e99a66350c1dc8cb681af005400e8e06810302040df80e901ae444419586c30dfa0f642748ad5030e0bf4088811321ce460c5fb912b0a0a2672195c08122220f6407481bf15aa049491680d701d2006c1f081bf1aa615a408881131c81035e07480810d920f8497e81bf00461c0c479886f167e0a3439988a107b2376c0bd91110cca439c09991f30222044c281819f0682035c1958347868e40747008c7107720efc20b8fb88657006c50688e5133e052c05a8a5d169e2a42074c0e900fa008c403832a879706e49bf4081837e17ec0df86c900360f8497e826b0222044c219817b06520cac0408a6d25d60aa459f873307b2187409981dd07221e2c20792c9080e31c434c83cb1c0229a422e814a880f187480e83cb94ba0f2c0a588e50ce62962195c3e1003604ec39982a88653008c1ef82390cd502060df86c900360f8497e826b086605ec08990750a0219e40888a6d0a0a103c281851d24be41b4975825102d20aa41a18b3f0e6622841ec83810266188c0eb82ff010235541e5408181021a64016832b0f2a1d741948adb1d8d0ca620388590795020602d808107960ca442c87950eba42aa040cceb1da63b3c6c18ec31d0e00ac2f680eb010119e613b85628867044c53686c904d64bac0df8679206e061403e9113108641d41c084330a0609dc4f046c980360f849bd875b02260444364854907be006c42946c98eb61ad60998131016d1a6e07493e287370e6c4f546739602292a335c871033d037e06f85e48ccb4bf430e463587b20e141c38ef48c3724b4307c317145d18060d7868109450e6696d805107310ffe1ff85d302d70ffc37a816a8abb0c2c30f41fda43615740fe45ff8eee2ef448f45f19922281a017c945005e49f22f2cf7516aa260206fc5e501be17c41df8ee3042e3a122f8cd7f042e35b22f2c869077e1b6a06fc20f043a36341df8f1a814b029406f42d5814a0b52222c0a508890b1e05282c68587029416145df814a2a822e3c0a516b5166e05289068b1f029435a4585814a1cba2bfc0a51565139e05284e6860f029418344fb814a13ea129c0a504a50d3e052834e8607029418141db814a076a2b4c0a5163503de05280f68ac70294828410f814a043a2aac0a50aa9154e05288488a9302945524547814a301a2a2c0a5109914ee0528a868a33029446944f5814a23fa278c0a510a9077605281dc84b7029412d4255814a095226dc0a52065135e0528d7688b3029422c4497814a125a265c0a51079128e052914e892702945f44443814a43fa220c0a5224510d60529060886702944864411814a3daa206c0a5190d100e0528bda87d7029467f43af814a1ea2032c0a500c9014e0528052870702943874365814a276a1acc0a5111d0d0605287f2867f0294417433d814a205a19dc0a50f9d0cb605286d4861702942f842e5814a19ca171c0a50fb10afe052860e856b) (ReplayFast.packedGroup 6 0x2fcc2608eff156e2a349eb842f060230120a8c0ed097a05441ed8491000a00fc1e78477077e022401f8361009e180c35e86b90d6613345c58c5d27ae097455d81e3157d0546044803f06c2001426984cf099a2aac0a883bf01ba11dc55193d71715054626684d3011200fc00283b316ea2a8c2178c6681130224076c03f000a0ecc1df8c748113022406e40a5810243e2044c08907b2013c961803f000a1344266815101120f3c02792c325910226044804f258603b496480a481db00fc0028385077e001401f8037190630246478c9d084210548d3838c814b001426984cf09a22a9c55484bb0149022601f8005009e134426681df0f7217dc99780dd2586022400b80ed079e0f6490e815195620efc6418415191d03b623f83a90e3246e206ec03f000a0efc1de8c9680ef027c484403f80ee310c03b8c33000a01dc01f80ed038a07941ed80dd02a2133c266821d156e2aec25e9142843b001403b803f16da03b420c8c2d065e4b7206ec07701ba00120f2c1c5000a00fc03b8b6d099a134c2678aab18860f040a88c3708ee30b4551841918650716002803f00ee03b426984cf07b20f8497e8c43038a2ab42ca8aae81db2db407683d907c2134c267817112a2255462183c10b2a30dc25c895681db13340b88932814b134c26883e307b2253c04f88fc80ef00fc03b804f20da005c01f832280ef07941c48381009e14e49359111194e01dc5688b71170a03b45ae4077809e41b400c801522220e241c0853924d6001410e8077014a316c10f852504be29f423a40a5800a15a43dd8761014a086c64540a58ad21eec3948051009e4ef406d87df1e8a10ac335821f17be325460c80a5190101de027906d003200548888389070213345db8ba1175e036c561856900a210ac5d487bb17661dcc9548729123611e44b48077043210345c9421da2220e241c0804f0a7249ac57c8ad715d249343dd87610437097c99841e5800a0e241c0804f0a7249ac8888ca702e2134c5688b71170a2d74292821f073202744de403f800a00fc1c082c9184e0f3c26984cf099a294452783e311c6027c49584bb01bb08bc621403f809e00fc8ce8c20807f037401f821b0f761d840f28c42843715a410d41e581ba079410dc38f15c9079606e804f0bb2467c5ce82630a56079410d821118222f342a890c8807f03742198c43187a49343dd87610a3e00fc5ce826303ca087409d8c108867037461e924d0f761d840278ae518861c1c8cf8b9c85930ee462140dda33a013a002c04f01ba2c24002919d165500165a08005168a109c26884cd15ea1f9c3d58685161e0374584803fa33e013a002cb41099e134401f8b4d0a4610cc3f187e70faa1eac1648b3b082a0d8c00283fc8593037458482c9009d10ce02780dd16122d0426884cd08ca105459d82c98bea4b041648b34807f00fc1c28b2e807f10cc566803f0fc6001c926838f169900fe06e8b0908662b3409d8b25026e00fc5a08367009e008c26884cd08ca11a420a864d16762d3435885f501ea3964299916905c64b04161808d0a9910ce5a080dd1612013c26884cd006215a43dd87b70e521f9c3848465082a467c59d8b0f0436087c59289c5169910862f680eb1c3d0e36291836281bb013c06e8b2b24da0e248888381159a40c45a68b0f165e03b610f85fa81bb03742178b4081bb03b459580dd159a0e1c597838f169a097633c8bf484af100427481ae81bb03b459584d1099a03745978b4108ca1f9c3d58841070a2d32076c04f24da0e045668b2f01bb036c5a0404f8866013c06e8257161244441c4838b161e2d3456689450ebe1fa45a0843101d9095e06e804f04ba2c3c12b838b1599097688880dc84af013c06e925f169a087c02780dd24be2d342198b530a4e2d041c08645165e4b3c843856881db1344266825c81bb03740278b2b009e2d4c1dd8b4481bb013c2198b5316560374584803b08720ec459a8b410ce62d3407689a716320e3456691b5161e095c9b9438d887213442669313180103b6027843316562c2401d93c3167503760278b53071a2c3c06e8b3b01da0ec459a40dd807a013c5a98433084203721c6c04f071a2cec219842127821f5441685e1009e2d4c34c9183169a182c5a0438d809e03b41c68b3481db013c26784cd08ee269c07692c11f7a2c642fe8b1f065a0c042748a8c871b013c164c3b116a509763228462845f0f0461b40dd81ba4f020a8c3b9077e309a06dc4d309a2133402886bf06d9013e12e8251009e036c62180370dfa31746478433085a1b545dd8c9d0f4e0e3c003870e81b710cc1c083890716317464e8c8f15fa19148fb91111771013e12e825108661344266804f07020e241c582c902a20e3406d864508c61f8c003924d07720f0411740db89a6134462d8af900a20db43dd876107720f0406d438d89a613441c687b70bba1b4462d45dd89a21334322924d08c64eec628438d89a2133438a87e72782118c3228c8082a3105c0a88c5115de3204888864523ee2ea2164cc5519162bcc92687bb0ec21c1c8888bae82a310a40a88af702160ee4576415188520ee426984d101b61d5c0038151045f31340858c5881b7036c64a870722222eca06dc10b222231bc3838ba4809f10cc26984d1009e0e3c1c283bf18662b94610805106da1eec3db877b0fce0ee461380db082e)) (q (ReplayFast.packedGroup 6 0x2fc56483dd111a09fc4bd84bb0682408c228863c817f1ad42a4820d05f6187409d91a101020c0c446897b097602fc4b9430382761ad40898023035601ac10682f502ee055c1a682fb0222037475985110b1604b609684da841b1ad40888113037e006c0118e1705560f7c0e6817709b215242c2820d12860374181850b0a06299c4a08b810629161608881131c2e0f7c35a8585017a233a2c2c6b5037e04440898e1707be136418a449f8962385a18cc39126320ea2149ca45063228d2137c0230242220c88890ea838304440898023017607040d5425ba442127c1fe41f18526096a069c0d304dd04b609681f085ab068416a40d58d821612049c4cb0125023604680d48a97174c2a5430383460c0a249c4930a35043e196810e8b1f04ec4be453da086263a15ac2b5135d07660ec858e84a7094c0cf42898a7a25d212dc28904b5151671285448b0b1b342c242e182460b8215ec637057910de0bf84368607065c18144118b5e1042051c41b11ba028c46445af8836028c46b45ad80b64744385453b8a764be43098fbd060d16a603691548aeb46ac915456f8846444a2b4c27b049a19fc0d745578dd227ea2aac6f909fa284c35343e5a4060f940618e768a9b18c45f886fb06ee0f9c30b8879035d14961c4838b0a0f19bc162d19d02890ade162825f056d13ee1fe842f007906d60da81b9118113ce27e87b9227513c687c80f3045220c464c814689cf494c2a344e38ade15d2269c6d9046e09aa268ce3d07f9013e2e9804e806300c45e98cdb005635ca019cca70aae0e2c8768d7300663812267c5b10b5a16bc841925c899b06bc88f84970cd908ce119840e897b451c07c44bb940627aa258c01b09c5126638c858d0a3111a68a282f90295118e22c8a851dc511661308ec08873010402281448867081c14a82fc884701f403f8160884304cc09c81048837027c050891e8823270448f440d918623e44a5433b8d861b2c36992070675102e0b6918087fb3e946da83fd077e3e121fec3fd1a3a141c93543fd87fa3e8c1c4909a87fb27b4128909b07023e3c4df91111d55095e1ec825681fb03f48f543fb869a1c121fbc18d13110ece2d489dd0962273a1bcc38f016d0cd61bc88f107650cce19b8333066a29ea1f1c45904150f761f5815b0aa90ef6155823b05510ece46a88fb05da23d21ccc04103b204dc2e3841087071914967403d9c760e0c717803d2222380a01ec3991aba38e428f83831c5e0e2c131803d19890e661c183891c5d0e0e71d83bf1ab900f61c483811c6226f471c40378cb6132c0274031806e00c401e8ca886fb1a8435181ae86db117c9144369846e0aaa1a8c99b1706268a174c1971851049e20592ff09e2007c093934905d10cbe0e48123161501ce0398ae28647232c32542c98baa06ba162ccbd04c232a2159ce0908723b6a140cec71db109ce34e89f684df0f4c02c425d83962c82124d2fb145108be4d28989121e31ac10ec01b1199071e59c81c683bf391472483c11abd060e1db83c11a75055623790cc81ab09e412440c38bee035416082c5024e055400f8021265e06fc59081830d461a8464f81bf0286139c14082a90b5e030a06ac1591dfe087429c85f703be2024079822f104606fc770808d04f20ab406a422f90121ee43418eff0bee04e416882d309b209e44d886a3035e31cc2ea82a8843b02f49004203a0b248a20f2c02310f1078e83680192551075e00a801d003e0b0a0bec05307ed049613682b310fd02f60c081251c4e467c09280230c2a185c37981d702fa006c08980bd0d4206bc43f8e94817b06fc41180230de61aa42ef8bf7030a19fc7a080bd1c2d05f60eb81250046185c36586d3113e486c0be817b0222044c161873d0d6a15220ebc1250046185c13581bf0222044c0eb889f243609040bd82c283af04942a786150c2e0322092c1e3037e006c32e80230c2a185c379812503ca4f5443c829f035e075c350826b21ce061a0f2c12503c6006c32e86f30046185430b92fd10fe0a440d7826f0d42061c81b813b039a080c035837d07d1078e74e81bf0cba008c30a86170de608b470b8879053e06bc13786a1030e485405e81cd82661b72002c0050fdd0716002913282a30014139411b800a1c42076c0050e7503760df859b0835036e08981aa81370194105408992e6279c0e682ed0362278a03bca8b09320da408d8e64809f14cc185851a807f072491c400d84c21e4a002c03f0112071404d804f000a2dfc21193b704ba1f5c645907f0ad20e3c5794005809e071404d8005007e00dc26984cf09a2105403b83fd07f600342798ddd06d901de01f81c50136013c20a8005006e134c26887d70e2a41fc3d592f706d5013e0e2809b009e03b406e807709d60544044803f16f231ec21780db04ba2bbc1c78c80838b03b406e807709d613a4044803f06c20f3c20083830c69054623b861309f5026e01f8005077e317203bc4cf099a054404d896709a62aac00283dd00ed026e002809b013e00fc1df80dd01120d84266801b01da2e2c23b93d71201026e0a884d3099a254c04d83dd118d026e002803f099a05441df84d312a621ac268896301ba022401b836106a2026c076837308ee2e2c6418c5d27ae199412e8051193a0e3c57e41518112061c044803f06c2001426784cd02a20efc0768b8b25d6) (ReplayFast.packedGroup 6 0x75e0eb838f03b907be180897083bb179c385847d1f9237fa0ebc38b1fc1073612d866f029507062958cf6832b0aa44fe82aa8107020c6fd418581e6010c08a417582ea005464d417d804615ba0bdc8cb223105ae11082190599055e5ee8992828f12f4119413185e6158442f83490d7620fa097c12f02624bf42488157139e12540a389cc82af04bc09892fd0922129424d89d9028f056c49b4131825e02041d9412f825e12d448b84b713a504be7bc8131096604bc4e741319ef22464097c49122a104b688983a104b9044e0fd814a82233dbc41c41079d9e087c69e40d78046035a07ec53109c103760c983ca81b7010c96e40bf892202ee021818680f7010c3ad406b8086389a031c5f7058d017e6ed80438036008c088811300be02ec05f8043053602041f4405f817e010c14680bf00be09ac011811300d622bc0ad815702f601ec02180631786474405f829b167e017c0408a9f20ce475c288833114ce18a406d813b069a04b429e40db883a21744bb89971f5a016c1658f1880d7010c03180bf167e017c1288081057e05dc1d788230c3a18f445d819480c702fc021805f00f6044408981bf04d60a34035901700c6093a035c50b040e0bd47bd898c808701ec0df8023008601ac06d80fd04ee037207ec0bf00be09aa06ec58f1275036e06d80bf00d6017c00d8ae081b704ec03581110226036c43d850123461a3a06dc0bf0266017c03d81bf033e09ac0ab828504ee0abc2ed809080d7017c05f826b017e04440898081037e006c011806b06520684457829100fa07041f4406b808601ec945806b027614f41c0884280d706fc021818502263a6c5fb40638652166c09183ea808705ec088805f017e044c0df802304d60ca4021806507d62204091859a8087006c02f80bf022206fc0bd811304d60ca4154807b0102008c02185ab0482162c44082ad00a6018c035840314cd01ae135858b00360aa4248916100d6036c45b86391315036e095863c80d70bac00d835124b62752031c0230222044c0bd81bf00be02fc1358043048221c40cf80bb06521b12021c01b00be02fc08881bf02f6044c1358329055201ec0409047067e05dc1d780b1008601ac03188bb1b3101ae30e8c8d0c5a4e52031c63d0af219ba02fc11320e214048cf801b00f6170c8c180bf02220204011805f0d56232c0bd806302ee192c05d806118ee2182031c0bf233e017c355817b022641c400d88cb2422140403d85c32306444408881bf104644948ec81f703ae0b0c1058877218e171c058405f8226467c8c19111022206fc00d802300be2cfc337813b00c6068c1ef80bb05521bec334817d0721018e8c1919f00be19bc099807b167e044c8388505222205dc2a480fd020d017e08990710a0a467c03d9111022206fc031806b00be44f406d833f020d036e09d85c307be0b840fb80da80bf01ac031813b022641c4282807b022206fc16f81f701b604c40898023057e06ac07e805f08a5036e09d911103460b0c04790c680d7018c098813b037e008c86586c30d8201f420380db18a6023c22b811320e21414040913d25bd018e05f8269022641c42809183037e018c0a390d304dd018e05f80dd051a42cc0f7829b0226006c0888081004604cc0318e9901b5018e8c1911100d6018c1c8406b803a04cc08990710a0644440bb854900d6056c05940dd817e09a403d85c30222044c01180dd07be04bc09982fd14be0732097c0bf04d2044c8388501230644440df8023028e434c09090eb11050376888801b055202c408990710a0a14048cf807b0b86460c8888111037e0bf4097913d072203740bd81078826262a06ec1330046158c0bb80bb00a6257203dc0bf0102006c0ac810701ba05dc03d816b206e0aa413483e525f213020b5c01b00460444089815901ba05dc05d80bf02d60a0c135416b8302006c03d8107055202fc1f280dd05fa04440898159026604ec53c8251010206fc15e816b0046138c31e861d13aa06564bb819482d72e340ee891c80f70444089815901ba041c05f8a79010206fc17a829b0d1608f40b5830500f628da0cacedb1a9a40a453a8f1482d70bd40118177017604ec18789b70a0a48641a685f081bb041c06e415380360fa2083c0bf02b2044408981bf07be25bc4238b210d0e260a06ec0bf02b2044408981bf01ba41c413488850a021a2c19d85632175037605f826b017e05640888113037e08f416140bf8222044c35a80bf01ba21f41ef849e81bb1ad40df8111022603740cf83df017e127a06ec0bf022606fc01188af02d612c486586c301ba07fc85d40dd82a605ac59f861d017e1e640ad817b0d6a468408881130102052c20e8195111a1ddc08380dd0c8e0cc422c902a832b2414139416b862a054e05f86b5234204440898081037e006c01188231c2e0aac1ef86dd0b620f9437a819f0a9200740ad86ab08aa486c05e816b0ad2250c446805d12e6065424240bf841a0bd405f815302b213ca0a9c20d069a06fc05f82fb0d6a054c2a492b510ad054e0df80bf13f204440898023011a02ec1ef81a323420614446849102a502fe106834d05ea0bec35a91a10222044c08181bf0c3a02fc0d183df07d6094c446868b097616b44f285cf1735094e0d18287140e094a05fc20d05f618741a682f50d6a46840888081037e05dc26c854902b6)))) (q (q (q (ReplayFast.packedGroup 6 0x164433b8150813335246668ce70132355c6878e0f10c50aa61e4810b0552087c04c882b00a20dbc3dd876103d2070629781c08553124401f8a1a84ff14941c48961024e0354104801b172209661c591d28413124429282fb07122584093911106c22e8c04082eb0036008c104825912520c7c516830f0846445a12cc259064a24d212cc2eb036a1b9c1a487a10f8e16541e384110473134c1544209803629dc4778a4903860f6452a404b821a266c040890f064a012c4d441278036008c0238043027604e409991a30482045487c83810a060084078812707b20c646d8804b098d049e1f48519175504365b789a281ab0e2487885390a4a175436683892222468c936906d00f6445c00b80d50fb61324263848f07b2110a06ac3e7045a44ec092928304d5022e010801715a608e4155406580ca01a472684311fe101a620c84170e1501967278ff7084a3fb201fcd611da1007e12c832905663844166821f02fe01a454b80770412035400f82d7171a0cb413f810d024e11ec032834b0115007e10480d5152e44c42f9827f003e0cb426b865f007e0af2104c5510bae174c19682d70cbe10ca034c2b3059a087c0bf85d905660b3410f817f00d20356333916b069a35e400d83fb00ea0aaa034c55b00c208240348bb120920acc166821f02fe2a5c03b81af097e11e406a834b00362c549f282f90556131403a916a859b0b346968cc7086234a212cc3870652384402e8bb1071e096419885db065b2a5c03b832d035e11e42464331866205fe813817f07450cc602e8bb1152e01dc12c83312482451413e850d091a11ec222433180ee124417c8b8d02960e7c2b081af09d20d34787432983e60acc108832906620cec1c79360867707cc108833104260cec1c78e46867710c41c79026866334a49ac89c686530acc109821102fe409c1c782cd82fe18ea159c2cd05663ae2107c20f19f50c4e2e58e6a861b262c8c58ff285a30b448934309874a0e9c28185f8860b08f45d14303885610a4385400f8432003a151c251054632b2174cd81043e37ea15cc9ad0c6600dc91941f983f23d8a075c0eb05710ad60238184853b0be489886670aa2008c13f8277053a0ad42ac88b107c5000621e84191bc21f8c3f580070e8e00041b842df8a5607a2166c17f1c0a10c475f410987fa426412d864702110b2e7648edf077235f2163cd871dee0efc77742c3846e1a3215ec1f705fa13420faca1103ea289a156d3551d250a962c68f2684f7061c2ff41b19a82332a027c0c11d1d00de01b8f33233e46d40a24037806e0ffc02780378036008c79985710af219841c783a1036200dc24b8e8f04f60a2c20583e884f7006c2bc8802836315e400d88031e6615c42bc86610cb606c400d828d053106c600d82a5036209ec266429998160aa20ebc1d712b10a3e375865122de1392027c0230a663db494c804f0af506561df8cae81b305cc68d407580ea14dc28180d92396007490b40d98a6e27f203ace770d5613f412385370a9e065414780d9212a01d2142c023114a0992141d1e5133d09ce2568d0284df12ac82d425d8dca12ac66b425385d601aa127c26b054909060218bd8847b3b943418efc8467440c3fd9057037644341108466809f175c027420d86d23dba105c2ed0385081e0218e42838f010c9f2409b84fa2c8404d4113834647c2080c11f020104160898043052a072400d8105008e0f6c2a34105852a0bd4089804321f2081414d91a1020a0f8438082fb0bb20f6c0e3850b14ce14fc7448d4f0a1233d43e641c7a342010c00d84210415044e0e3829b039217641ed82070bb2071c08283e1052a0a6c17a82fb039248e45af8f030225071e08283e1052a0a6c17a82fb039244442ec80d72472081418481139eae27544b94105827604d434d8bad00fe04d409d829b22120f8414a82f505f6072400d820d0c3a0bac2648d4f0226071c0828a8b01ca37e46fb8d7d04c212ea082c61d071241d4757850309760414446420d85362eb409a910905ea0bec00d81c90e020a6c14a83e100fe008c83d8f4b14ce41b4027810507b6082e446841113be173c4f189e912e646bc6c783b11499081e88481ed2342140477a41ffa3820be471f41fb80863d0a0f7c65522de1dd20eec04327c5075e250896b08b625920d8c0b700fe0de405b81b10dfe01f40eb8023223e1c7c337830b15a60a2c01081a30b3a101c3118313167e3b920ebd1a90afd058e1709240821f33bc1318d9e821337cc1df8fd480b7442414693ad22122cfc03d81c904d20a3414c81d7069a0bd409d870b222207340848a97031217f402d810f1e5a07bc6e6410f877e10da084c1cd238201048bb81632222042408783bf1be504267968dcd02121cfc3b88b6118e214ec02d41098e1605c4084410f839a224c1c687a7000e0efc6c883bb1bf2043c1c38dd6821f1414280909f2652321421d83c91bd618fc8f986c9021d058e0b1876a83af072488482690082432c36186c1217645dc83885051c6a016c18681d71f623c741da8a1c83af44240e490cb0d8642ec3608269008241c42828e3500b644448bb8f17167e01ec146829903ba07ec38582e90b3a050c07082e3023e052c879916503ad07ee03e839907a6139a0eed11118e1075e7ea864d1f19058e1df8dfc81f3067c07c8162839b075c1c7813b0399) (ReplayFast.packedGroup 6 0x2f437980c902720bec17c822d26461aa408c86830d021e5c045814d018200220a6c12500664ebc0a94119a1f227f410240498c2e41c40228049003203f601981190de603f435441258c2e04941d9906d00324aa430a81e5050a0f6c1f08017234644440d380fb0066046405e86f30d52486c3418681075a0ef40d88ed50596087c4bc41258c2a185c0f28033243607a442140fb80664c8c93680370192100c09d80fa81fb275c07940fb8066046419689a101e72cf428440c98066185430b921b019100ce59f803281db3ccc6d240338c2a185c01981e5077500ce59f86170d421bcc0d783290afa18c4317826508061b1c08c8615017a1a4407680f3024a03ec2c6824527b64df400081430b3a0d148fe830f02ba324c2a285c10066072c15382610a26247c15589df18d627c2079c0bd1dca185c35086f3035e0ca4201815d01e60f841c6826a81e71a8420180ed028a01b437981af0c6202f45188491023209744e1845b053e24a4159809f01f903b635086f3035e18c431782650806185405e913d21f200040a1823f0d421bcc0d78631017a1b1c20180f302860c3c51883330206124408c8137067e029c16089c308b60a7c12e8929143e0acc516811d029a03b43a48178853f0a7c08c42c1817a185c350840302ba04dc19f86f30d8e03cc0a1830f1dca0f841358279151d08fe72f823e8287065c0d081a302860cfc889423fa1d62eaa0aec43920e104661608b3f0c2a185c05e86f3125a0b0c51e8321062e27ac517812505d207945258a5d0d52124408c88ab14b21b3c07141258d8e06bc0ae823f0651046652d8897112a0b0c09281e5141a297408c888a85832cfc51e80bd125a1a0c3074255817a095430d429f853e2a4c05e8343067624941768978853f02f412a829f0a2a1fec82b8a9305d60b04081817119da032a160c4a9053e1bc404f83ca853f09fc18b82c084ab02f422d829f065a095214fc3431461095630b86f30c6209540d7829f0b6a0d0c54740e38366038a1f2c52d1d4d09be372826e876715e41d942898a6e0a22027c5bb009d034e04780d285ab066416a43af839a356215cc2f905710e7e2698efc81e703cc5964331873e01da017c21f005d0b262ed82c88407080c682425d8662230c12e83ae87c730d44a68d7487bb39747aa902d0c92407a1e5d0b10322340a1e1c1f31edd0c163188304877b0f6c0f28601090e0a821ddc125151d0e5e860838b1ec50316062803c80a7397c029839084bb06e412e4209829626d44618a93072e26ea0c4c02d2049006e00d82088047008c0c4408b8036022a106c01b0419093e00d824e828f006c0a340f9804603e21dac023092506d600d81b48767008c2a640a38036028a1d7c01b08190e8e00d91468743008c2114399803610421c6c01b0779030e00d80c281cb006c07241ab804606aa0b0c02302c10de6011887286ef008c2874059803601621b8c01b0b6d025e011809686d7006c93943698036239a1b0c01b179d0d4600d88be866b006c19a42e780360b9a12ac02304a90d260118b728677008c5824331803623e2068c02301a10cb601183768653008c44f43198046221a182c0230cb10ba601185b2859b008c43a42c380362392160c01b11bd0ad600d88ee8567006c47042ad803623a2013c023004d0aae00d88d68553006c48142a380361a5214cc01b11d50a5e00d88da84ff006c460425d8036231a03ac03700e9083e669803704ba34941078cea84bb3be41564259988a0f0448a423996263562110c09f122107ee07a81fa830b01140c2420984d229fa0fec37d0c02210a0f4c6f507b618020ecc10505f9069e08284de83131bec3388b7d0ae615b42e888b104c905b6050825c82cf098412f8dca82a30ba465e40ef81de2a52093c3051df904861358e16823f008c43840f794ce0762071c09f0e61035617d8732813318940dd809f095a26440668221014e06440c9864f07ae05e4223839301c610947a983c2810f10b4235400982ee00240b3404b8096149488882fb0002006c1c4838b010e25849c882070471021e29286630a720e241c0804b22220bec000801b0f2e021c31082990615021e331802307ce04944fe81fc80970a5c292400180020ad412c80990a4a00041c482f90046012c4c191270a2214141f38bf90991012e06a8099009614940cb81cb010e132206ac0990a4a00041c482f905f60b041f386d88133149400082b505f206fc0c0825901ed021e17d801b0f2e0b64155404b810e047c1c581dd010e006402540878df6000429282f91e8d012e1c586fb0a4a000415a82f903120e2483690750cd2445c1ed83e10a062a2475a8baa8003021c011852501aa012c00088cb1d21021e06a85250046012c000808700864242043c0d50a4a008c02580010716445c1f092dd0991012e32e86630a720df418588a715c6146a000c38b000206fc0e581a68003149417d838912c2049c00d814104120fa40008797041a285c46840018a4a0bec17c838912c2049c0a0816d0a82140409080d508821bcc36f820500361904888827f070208241f483c909220bac787804b021600cc15480991ea207a415180871982338c66e800119c1021e0a8808683d31c2c6a68d45000234c20a8c1e90eae001c0e88d130c1a2f8403284c120ea0d4c1b582c31a7e1d5479e843f0666)) (q (ReplayFast.packedGroup 6 0x9ac157854b012101560a48ac718e210b46008adf0f5e02843b087928097373c7f4400f98e213747b1814d0c8a00a4563800f00aa3c12007c645001e028459b40458056004401280a3023204ec0e58f330722467c0528ac70e3a07e407a861d1e9613b472f825f24ae41e443381a520921864782402b8022210c27480250146020408c813b07720efc0158fb5070a3d8c28f804518e2467c0528ac7059e098c07a807910ce187420d885b13fa1a840aa4045870a3d8c42184e9027604cc0e584dd00ce191423587eb0fce1d84409870709ee2b1c42d804522fe2e542ad906b21ce2ec422884d50a0a21ec07c402b80220094051813b039602041b383911e66460c563932504c6219c42d802b0aee0a72015c011014604ec1b383911e66460c9928025158e098c433885b0aa201840bb811907c245ac1b383bf0772210c1f0808102ca39641a38fb901ca297421e80750b2a2ad2008c0a3004a00ac08c83e1233a012c04383c107720044806838107123f940169137043e444476440118772467408c925f2346444401685010a3a004456d83811fd5004601683b90056004489b8ecf04c626f2008c367005a04ec083821f1cfa00440308ec51cb205da043c047004a028c04081190276072c92f91a32222140428e808702723b8c1c08ff900a2043c1a8847482730f840258ada821f04e46aa4087a22246748178ee7043e0e047fe83511379009608c8025010e497c8ce8dff07c2012c56d8082810f0094051811909ba372c04391831ec605348cf8c70810f00946e580a302320f8426e810f070a3ccc6ea8c71085a30043d587e7010e1194320843b087a1e2c89e8de8821f00946e580a3023213747b1810f18e205363228c010fca021a087c13b004a05445638dcb0232072c07a861d09da495c0b781a481eb02040ae40258146020408c813b039603d4012810f18e2467c56382cf029a05741d8861d09da098492b86191bb1053607a80810232028c0878c71014a04ec012839107b2072c56382cf029a057617d8009129105367b1851f0c3a3d2c276837f02ce495c433907920923622087c0251ec604ec1c8884309d21374301864500ce11ac3f387ab1026300427b8d8900ab2e5402a814a80cf3d8c322860310860d1c2a990f102950096421813b02660f840e5808109ba0e14799918318e205245638025068e10b472c819f00ce09446ca82791071019e5638f330292219c29a8d88804b29742ca85990c22219c0a6810f004a019c6c4414d8762362c2788da2821f37046df8dc300a210f42f08465072a1f8a07ad25f070200b4051811907c2012c8ce91a30a0603d456d8dd681eb444428f81cb01022b6c6c189bd04a2043c8c381da8147046409d89b3233a028c65f8cbd07020e2465990c10022090465b40a383960f8409d89b30096011c8ce8081023203d41d7925f23464444860850119d2191401a80a304a2159c67c813980c20b9207ac13b030626cc023919d077234dc69e925f23460e0488890c10a0214146978cdf0c8a00441318b371a6633c407a913d1cb221ec1714119827638041c483810232049669a8cb90772352a08cc1891c0204646e88df1222200bc76341198312380408c8ff5222200bc76c411987723f8c8888ec704c626fa080c02d01063b541db900e81fb4f9c0cf40fb801219ba047c08f088903be0ef8509084e2a6c73640a58396029406b4099916e0e1c58a408b8192290c159807b125206cc04580bd148a03bc04f80988193032451e82b300f624a40d980bd148a022c2d280af0dda118425483cd08b6052c1b388b7147d0326064808b079202f40a940c9947a02f452280c901de292430e93a30b2a40a2077c08b079202f445580fc8193022c1e480bd019229240048b2301f90326159807b125206cc04580bd148a027c07d409981f62922045ca3b01320f6405e8a4514860dc40648a0b0b4e15ac04540c9819201ec49440c98066290c05e8a45056629248f384af0fee1f142ca809f078a0e4c07787bc8133040451d8099147e4d940fb409980f624a40a5811907b216ec05e899b0d5e02f452282b314860db43fd90570fee1f143a587f90fc2117c04f80c90131046605e8a8e8207158408c41019476052c08083d91486118451e4101856601ec49481b3029602f45228103020204664d590e30d760eaa081c0bd148a15844cd40bd87c2290c05e807b12520acc1ed8a3b013e12b40578d0282030f6452140fd856629145208a3b0d5a1f2440e80fd0ca6292207ec2b31482291451d86ad0f921fd43218a430fa61cdc97e80e31251031e05780c681f702bc5ea40ef85662914077809f019103be0b489e701f60c9c52440c986ce290c52286ed05660dc40778a3b06e628fc064814b00662924257831f0f022bac1e58a2d00da282c08182371ede051417c904881f70d9c494837114860acc4f3809d01de28ec1b98a3f0192052c004812681df15d447b40c988be18942248193040502f637586e50296022e0198a4880933dbc5474033801216e41914009806e2cfc01993af001204940a9400980661bcc3548049024a1a0c34080091cc61abc562804913fa00cc02480fb017a25e467a89d501de09544e14009a23e0124092822d0f2e27f418c86f30d06447c17c835901f6002488b8617059a0dec4d0810101f9002602481250066) (ReplayFast.packedGroup 6 0x5400f81f900fe01f42ed85d507b600b4148807b073e00d411e8ee503fa076416984a6805b008c0828e17002a007c2ec803903f20f841ed807d13960bac135807b06c202f4222884b0742270a00fc023020a0bac00a89cb07c20432000c02d0bb20054000801f1ec62b6c638401f8702008c00081d907c200b45c6863c800300e400f83e1006200041038023020a0bac026812f0219013637d85d912c21a943348039004622a41cf82ae806300b42ec93c9002a16fc0fc80310e3a3d8c63889b309de1594625910a803f008c082813b07c20e2c01c802d00460bac00a801f1396286a00fc2eb003e0c0c08640398baa00e42ed803b861603dc019939e8073444400a85db10860f8403d8e88805b00b400a8e00805b176400a85bf222206241408b39071604940d683811ba23fd41dc8fe280470f8400a802d007201ac264806b0046005401690c7028a46741184039807209647d5402d804602c4016855f0046141c016855f004600540a5864d058a00ea016c015009a0e24080802d07120f8400a87890cde03ec88f81e325bd00b600a804d04960a6c1c48083004600b44b48335038e0882016c015009a0e24016818907c2008c09f8e7f22223b8a026c5d91ec500ee6e3866f2171008e03583e1071e0e2c0368015218e0e5c70088430c9a052c07d84c8802b0f6c00a401d81a6111200ac0150e3209ac01d8023003a0ff41c3838b07c2176400a804d00a2017410a84010bb615fc80983f480a3037c4b9401d809a00740d380888077008c00e80b68047041401d85b10e32008c609858905220b24361828b01720e9c0d180db00a207647118ee480a31c64082803b052216c40118c130b120a2c0d180db0806049a01dc105002a1c640904023899e008c380834b052a0abc16a84cb012603f2011c03b05fa007470b80510cba18bc011812680a3007401d82fd0df6133c2518601215e0c5201dc01d1c2e0b5c1008023047a0b22011d0db037e026a00ec0150e3209aa00ac023003a0ea428183090d12144438c81050076005410380510886187a028d0e722221ec420f4015804600741d4850320e20054184850b020a00ec888847714d61764875401d804600ec1849111002e00748bb90710a020414875839114d6120422682c88077470428183a91402023a011c7191b26008c1d29089074e4da48298311004226e44ad85c700d60f8414d838f00761bec07d8341099203cc49f403b85360f841c7806b09860a8482a929907ba01dc5608a99064a257a011d111016217646c9829100da256c1c385db01a6008c01283fd0a520854200847f08ee01f415f8155008e00f4163803b06c61e9c003805102e20efc7ca40518b0636ba011cd9305361c6497c82910bb2008c2ed895b00d60f8492488b3091604241f184c90c9a3d92011c95b00d60f8401186330cde03ec920919f0992353c10a893f12263dcc28480ef042e10bc780404d809a223412881ed03d6140c00b83db075101361ed87188097052c17989a2808f13ec01240398922096462283b71f3100d60198efc805704fc0eb8aff05450096008838f003300646d68051006a00e400c8011004a00aa022c839034e385a015c02b008a01ac48f4045842a0e1c6d6809f1efe0ff40948297087a27447c1403580720064008802500aa36b479d8f8b00563aa42f58f8900ae1d5c3af8771006a17945678f251806058a01ac04700ce1d8c3b88dad006a0744026803d01c2011479280850b022f1413683c1009501165678b6b1dde09b4856804480cf1e141ab85ed01d617a417f91291e4901363c28dad009a09b45b58c251e49013601a88251e4a2b3c89480951dde0bfc5e580eb009a03447c140579f1642ac7544055803236b4028c0192075012e7c18f87070e11dc7bf83530a861c5c3aa80570bc63bbc7c6924121264df2023c543008b0e1c7bf4039803236b400c8011004a08541fe8ea91f163e2410d826b0eae001c1dc8f81070e1c644d38f7f07923e0c2a1927680573aa41308f8a804b0064008924907fa0e3c7c48f8d0cde2b6a00cc38b0023348c0088d150032444466c401983c200640128603041e00ac13b80111a2a00e468f906d002a01cc8664039878232ba015c1e104d602da012ccaf03c23d9c00c80111a2a3494012803d0ffe1d5c0288d2106ea00e467e8825078209b468f906b1a2e150c3a98d1b021600aa01cc1e11ece00640288375004a00f46928caf0a5609dc1dc869902e2346454e8038804b004468a8d2524be348465781e11ece4cc43ae880b0a561a641fe80111a2a03fc1208d1a803332bc0288d210022345400c906d004900660288d21008a004468a8047007a00645ff875719fa0144690852b03c209ac0b8827b077234641c0810b1a2e346c1a9854302e61c842f483ef0095014600883891a2901160088d15195e011400c8047007a0ee468c92eb08da0f0468f804b02160362025cc311a360ff420c818a808b32bc012801120da3452015c3b91a3100960088d150702345c5ff8759102214ac692838307f900460ca8d22801f04ec040811901460094008802b008a003c1c291830292012c563805100aa019c782886704220d42033c0810232028c0128011108613a401580450276003c1ec855100c205dc03382510731019e8c18149158e0e14025805100ce106c73c406793fa))) (q (q (ReplayFast.packedGroup 6 0x3d2c0768052803b02543538675004500168a884b909d61bdc97e800522220074353867507b2023c54b8025812a008e49682c314b2031c525401d800a00cc37b8a671e9600ec1ec805e800b00cc37b8005003a299c7a5853907b2021200ed15109d600141c58141024648e425c91d3067a051401986f725fa232c35392110cea007412b838100ca0b541c4803f03820e2c00a801f807e329c0f3875f0e4e1c2407480691a9a109466440058066454425c84eb0dee4bf400280ed071e1a9c91c81410cea0cc4091801c800b1bdc011853f000a454435080330dee0f64035801f069d00168a886f7000a008c29f8009097213ac57883d900fe0e1c047834906ca025a011d15f22a21bdc0198f4b0d4e19d425c92fd0662007400fc8a100b9007604a8a0d0b4e0ce40a58a21144624b41618a5714b21ba40d980ad023a053c0e240058066454425c84eb25fa474c91c8141067a045c00e8f4b152e24b41618a59141a027c0d9814f000900768a884eb2472445c029401983520b42006c00d003200741c78dbb00da009434287af0ec2086c7d7400d803201b4012801d0d0a1ebc3b0800c803b00046b8800100da0cac012401980da011c01283fd082a07ec7ce83bf1b6500069249109005a01dc000835f00f601b41c7801912be0aa404a809f18822af4399801d03362a6200ed1590e66048c49e401992b63c5c04a806d04b60f8c00e8171122e158400c801f1e7e3f4200cc3bf0031007e32482f300b6251a00ec03d0e1603143248e6680034704282804122ee09a4016813d003a000403a81ff12c243c45388e35171d000609e807b05d601dc04a802d03c201b4000830d051a016c1978a0d12ee169c00f82270eda1dbc86c878d1042008c85185c50d322a0a011c0950b4e0aa49ce8a80803f02542b082a91502257c0d980ce80030bac03b801f004605d40008021812a00840a54023803e0174134804124221aac00e813d2382140c28082eb00ee02540168b8f00c2026c1c388ed07ae11a4010c99f0ac2018a00fc01d1196447403b828d069a1a9c33a8022803b04f409a807d2382141428082690082265407c8061003e008400e88cb24223354430401d8042007c8e0895b0132016c00e847701720a2200ec28d008204f403e81352382141407c81a312b60074421409984d217f403d86d8804309a42fe807b0179007e020813d00fa04d48e0850501f201ec281802d12b610242078021003e00cc1828099098a02ca00fd1c10a020184134891d034601ec4ad82fd051a007c1ec911911961314069884280ef09a4016895b008201dc54b85fd01624704280850500fa01ec09a813d01f2068c03080bd01461024207891d00420af414684c702f6007a051c02d12b609a454b85fd016201048e0850500f602f4280807d026a04f407c806121fa028c0108405016a0bd45cc8378817b190401980bc816b2a5c03b847903460af431f828d069a007c1ea81ae8147256c8e0850100c23844020850522ee05fc87983df123a017403a805b069a22cc4bb814b0ac2028a058c02d016a256c0368047236a413c0bf814b016207da05ac07b005a09a44ad8a970bfa265405a91d8805b09a409b80430082074c8e082e50a02140c03080c3005a3dbc1d4402d85ca00b408a40c3830a04ec8b8804300820454078807d03a60344827813712b603249bc90cb0d82030c24784c6819307dc86340c392b6210a05ece290db102e60a586451c0102d636188cb0efe1b62058c64700b5006e11d8f268003000400d40a3800207d204ac00114b9024e000820c812300044d2408f8002051a043c0010525021600083b480b7000402d4083800227ca03cc001045d01d6000879680e7000405a406b80024c72033c00114c9018e000836a80bf00042de4059800224d202bc001144d01560008a3480a30004508404d80020a62024c00114dd00ae0008a768013000401a804d001212e4975861305160144127400980ae0144004804900ce00aa024cb1104d50026000804900aa054c1e7803506fa002402c913a8057000402482eb00a201540a983d3079e00dc02680090c0611141c8810b259200ac4ea82088093015c028805500be44ec03580670002015402f913b00a2054c1e78037009a01244d38063058a0e42031c00924da01cc964807480bf000402b805100aa054c1e983cf006e013401a837d0012030c02f932f00ce01244d3814524da018c0cc845300e601d606f813e80e722f44bc4063833e0b74031404980020122033c28d251609aa02fc05700aa0b649bc805d80022a3a02bc00100ae1aba02cc2d302521b5a02bc00102a60f4c02680350d464de41a5830709f20442028c0350d46014202ac001032e068424c80350d46054c476804d07a60a94022826b00a3002407b404d8d46002401a80f714ce23b4350846f06160df4026826b13fa2d9c16d8c92809b1a8c00486a114ce23b401c9379039207c201cc0010d5d00d600083d11f7a12e40a94023806a052a00ac0150046275201ac00114ba283452b899f06720d72018c00114e61654537402d87a60e8a011ce0d007e084c707401f80b2111200ac993172e055a000c001003e005400486f50a7217542ae4015803e0e2c00f80010fb6008c082919d05d6005488b805f07c21324244849d2116212c064401f8002008c08280390bb2) (ReplayFast.packedGroup 6 0x15c18d862702d601540ce828e800f1bac320804d0376010c00387f90ff61e3c41d905701960334036819301ce015c0e3862705e205ac0338656800f1bac0dd80bf09c9000e2cc80030922001c6a7893702b61072003c013000e000c24886ab006e4092009c003092202ec00080330296118490d82c30c7a24b488c809d0455001e019814b0ac204bc001c001002a000c15a80330296001c000801500060ad4019814b21ae158410e40038dda06ec8818c7f1432028482d87f90fea1fdc40088a30d761adc2d285a30b42340c3f6877d0f8a06440c980a90156000c1e283c706aa148c00f801b08e60e7470e87c30f82005c3a882b1002617ba00dc35500360e7470e85170f821e9c3a883f306c5007e0e881d504cd006e1fc87a706c60fc41f791568027148c1aa801b0ec2005c4a2826703aa0c04009801f073a1efc28b880b0f4e0f945238738803f11cc1fc882d07c9006e3e18835073a0f9423940178ef61d8411a894504cd005600086ed0b2e00540dd8017220631fc50c83130fee228c18e85a30b4214843be87c5014209bc0b6904b078e02a400183550036099c7ad86091595006e0ea82350ef241943d688050c0e0d8a00bc69119c90056193801180f609fa003c4610585000600380390002283c59f801480030044539800713e200041758049055a169c056884f063a452c40e8a331266436427f815922021b044fa4015800e27c40088a7300020bac4d18b470392048c86586c3217609f418e8a3310fa0c9c4994007800e00545394007800e01ec4998049055a06340104015800e0046000800d85d64de2003c0010116012c019908b03022822000c00d00920ab44d1800122220044128803914a641148d081eb002e00540a585610036165c0038f60803709448228f17005240bc6fd8e71013a120a00ac01104a2003417d80388023012415689a3001a27c400a8011011606e44148561029600cc5398325004500564f8800100920ab44d1800d04d20044045805d11121e743cf876f103600540a580330061005600081e10092268c2b08efb04460f0c52840078aaa29ca000c049134600340008251007201141a682fb05ea052c51286e90ac20cdc313800714a2169477d811b104219d441d86510c061a9c3498a72800f012400682fb029615841a5834d04a203042dd830708c6223427c804e8003268c4f8800100220032000c049055a268c000808b11121e843e8800706ce0e141c088f714a20f3c0fc4007855a01244d1808b11121e8439a879b21b21e7c40d8025141e1e743c7876f0dde27c400388992462294405387bd132224cc00d81f3002a08940a5401b8086006c06d88ed030d001e15680491346022c44487a10e6a1e6c86c879f10360094507879d0f1e06e44f8807100de009c74f8f210b3e2944060800703e6007c00d811301b5001e024808b055a06e44d188290b26165474f85a30d763c84444879d0f1e1dbc3f086ef0002003444d889d04460b7c3ab875f0eba001c79e87e910160dbc00a814b05fa04c4422812301fe18140ee84651266112c04f80dc802b00540064027801a01242b082190296005617c88b7002a2892012c5a70f4a0d6c10c8836803f024c4e14001801a007c4d1804900220bec4f8814b0ac20002011c07b12650006000838f08c5007e006806d00920ab404586ef033648c409a807f00fa029c0d5809f1265004602482ad051a0bec17a8a0f11222892006c00d0022051200ad22714c5004615680490046022c444879f10361e843e8801f02961ba402189330366003400889a310be15840378131108a3bec50285a30b42149c0a5889b14b618f42168605002a22e47c883891efd008e4d1800d003e052c02482ad216602dc512870d00430a34507401f803e00cc539401f808624cc59f801d864a022a00ccb3f0115005602482ad06ce0dcc47b8a50801f00340084009810206d2002d1510012001425c83d9001e184c23f81768013006400a800902fa44ea00ac00525fa1ee4114812c80130064019800522a2050c7a5801500121ccc275932f218e07dc096917101360b8200cc015000a002439986f70066091c465921109ea47640644015800a4bf41c581d306ed00168a884b909d61bdc97e8033000a00741c59111028a474c91c8141222e0cf409183d90702002400a86a114ce41b400c834f002e44ec605824d111a052c1cc839b17f900568a884eb09720cf41c49111071600cc37b92fd0d4e091c33a814b004a00fc03280210382007c7078463002a27f43154021807e3d4401782b7003e00542b089fd01050076002803322a212e427586f725fa0f6406b8009003a3d2c07680230c6a01b403f8027005a025401a828d147a25e476b8020806b0e5c6618ef0804f1a8401982490b0e090c0b084a7259208dc08f8027033e0aec143834e805b00cc00e915109d61bdc7a5863501da002401680d7000a12e497e803b0da600d457892c905de10d4095828d011a223448f82ab182a380404f8973085e46ba01ad2fd22a212e4004801d006600d201dc03322d200d69be91fd182a38044bf84190296370c22e8368803b45441ec84b90dee4bf446586a70cfa007454b8331091a113c22b8b148013454400480351196095a016c3d90066454425c84eb0dee4bf4000923900461a9c198801c8047454488b84eb2472)) (q (ReplayFast.packedGroup 5 0x4002802b0102001e19280588007000400180d5000a02041734003800e0004006808b001208740458ed7029601342b080070002001415a80030d2e20a2006c49111e5001e10e814b009a1584003814b009a000400282b50b2a1ccc17585c91042207c41d880d15b21a7c30482c2800f022c0a58001000a0ad403d81b505864e8c001c08b009a000400282b50dc604c410e4001801a0b0c001805d001a001c0078b3f029600049bc82f514421c344cf400180020034530400f80060034506400180060034506807b002602b400385a700021bb448780110f06209c41b8be704ea173410c8217124a052c17b800e802700040dd8007001a1bb414191e6802300043fe91e70025000e00880028027003449640038026005c00140138116000c00081bb0296004c00380010922003437686ab0c0604c44cf401399ca000e00680070002440c40087a30022022c44480031dae267a001c0110116000c006801303023a82009c00d1315000e001800d133e0a34006808b143600cc76b4011851a000e006800313d5003600380030002006400882ab220620043d1800d01160224444400d800600444b98001055606ec0038b3f029611842b0938f002a003425d40118002004400d808b0032094c42540118026006c04580010032001c13f8011124206f487d88010f46222400e803312721fd43f680bd046e2ddc2fe893104e2243c4978233031e0fb44958367118a11c200eced7121d006e008801300f60a344904019894a0002008c001094a004200bc03319c900460098011000e000437681bb2206479403d890e802700040db8007095243ec40087a3002e004c85b808a8027004c71440178026052c59f82eb0002001c25486ed002e027c6208b330795005e009814b003a00cc15a40138002118400b808b1216005c00980010c8212a40458ed705d605a400080070dda00e402e81f712f2087409182d9013e31040cb85a90795005e009800d00261be40008461095206dc0b48007002a0a3483d80790c0615840f74015800e000c00082ab020625ca009c00108c2005400b80130115005e4858000802b004c320808b1dae0c944d44013800605a400084a90c82132400981b7000e43ec3fd881b051a00544d4855714290056320861d164e0002009c61d073212ec6fc40078002004c0a586eb000e022c0018083009a01ec02c828d00a202b404f827280270064003c0070296000400988010f4619ec0484013829614542308094800f0d0c019802b064a021c0c080588007094401c8e29000601340508091000206ec375800700b20c9c256802b09ca340c82d93790ff2064c17582f50f1e) (q (ReplayFast.packedGroup 3 0xe646ff400b800e022c000800501aa4e8c30e807b001216540e690b3014a052c001820500160fdc487400b839a158411c902f00161cca004c00101020004003808b0e064534000800701161ccc0008059000a00ac003808b039e1c0c17a831f00aa131c97c93dd02be12649b68dc4800f000c0008005000e052c004800f05720f645158a5503860bb44d4400f8012001c0a5800105720f6403d8003064a2494495820b121d001e03d8001000a003c003802a801f000c0dc8001000a003c1ec8a550b4a217c4d4400f80f60004192800f07b224aa007c07b000606e41a18001000a169442f8948801b00040028a608013) (ReplayFast.packedGroup 2 0x9012a00041ec8007011603540a5800b0dc20024001800500e6292c05785a51af60204496400b801a00260008007011603540a58003000a002403d83d9001624e452a80e30e6a209c77d89a88017001c045800f051a002a007c0090b2a0004003808b01aa4e8c002807b0c3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29378 : (runProg 6 (evenMask 217) (s29378,get4 s29378 0) p29378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h30 h38 h70 h76 h84 h88 h90 h94 h100 h102 h104 h106 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29378 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R Z7806 u118 118),(R u1 Z3 1)⟩,⟨Z961,(R Z5399 u106 106),Z961,Z961⟩,⟨Z2108,Z6428,Z2108,Z2108⟩,⟨(R u113 Z2958 113),Z7040,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4286 u106 106),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u88 Z1165 88),(R Z5636 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2338,Z6663,Z2338,Z2338⟩,⟨(R u127 Z3153 127),Z7184,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z455,(R Z4885 u106 106),Z455,Z455⟩,⟨(R u30 Z1452 30),Z6026,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2525 113),(R Z6791 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),Z7358,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z5204 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6152 u108 108),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2707 49),(R (R Z6915 u70 70) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,Z7644,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,(R (R Z7844 u108 108) u118 118),(R u65 Z28 65)⟩,⟨Z990,(R (R (R Z5514 u26 26) u90 90) u106 106),Z990,Z990⟩,⟨Z2144,Z6535,Z2144,Z2144⟩,⟨(R (R Z3016 u90 90) u106 106),Z7099,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4414 u26 26) u90 90),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5752,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u38 Z2356 38),Z6707,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3209,(R Z7222 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5088 u26 26) u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u30 Z1514 30),(R Z6052 u70 70),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u49 Z2543 49),Z6826,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,Z7413,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5230 u26 26) u84 84) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,Z6199,Z1912,Z1912⟩,⟨(R u63 Z2808 63),(R Z6961 u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3618,(R Z7678 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1059,(R (R Z5537 u26 26) u90 90),Z1059,Z1059⟩,⟨Z2198,(R Z6562 u118 118),Z2198,Z2198⟩,⟨Z3071,Z7131,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4754 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1283 u90 90),(R Z5852 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6731,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),Z7262,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z5134,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6083 u70 70) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,Z6870,Z2594,Z2594⟩,⟨Z3413,Z7591,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z786 79),(R Z5266 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1944 38),Z6232,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2860,(R Z6993 u70 70),Z2860,Z2860⟩,⟨Z3668,(R Z7746 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1094 30),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2254,Z6599,Z2254,Z2254⟩,⟨Z3108,(R Z7161 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4815 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z5982,Z1388,Z1388⟩,⟨(R Z2476 u40 40),Z6758,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3265 63),Z7289,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5177 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,Z6106,Z1712,Z1712⟩,⟨Z2665,(R Z6893 u70 70),Z2665,Z2665⟩,⟨Z3496,Z7611,Z3496,Z3496⟩⟩,⟨⟨Z864,Z5315,Z864,Z864⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6286 u118 118),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u49 Z2920 49),(R (R Z7014 u70 70) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3719,(R Z7768 u118 118),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3771,Z7812,(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R Z5419 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2130 u106 106),(R Z6443 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2977,(R Z7048 u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z211 1),Z4310,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1174,Z5661,Z1174,Z1174⟩,⟨Z2343,(R Z6675 u108 108),Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z7190,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4894,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1493,(R Z6031 u70 70),Z1493,Z1493⟩,⟨(R u113 Z2529 113),Z6812,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,Z7374,Z3318,Z3318⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R (R Z5208 u26 26) u84 84) u90 90),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6162 u118 118),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2743 113),(R Z6922 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3559,Z7649,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z35,Z3832,(R (R Z7848 u108 108) u118 118),Z35⟩,⟨Z1023,(R (R Z5519 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2148,Z6540,Z2148,Z2148⟩,⟨(R u63 Z3031 63),Z7104,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4470,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5824,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2361,(R Z6714 u70 70),Z2361,Z2361⟩,⟨(R (R Z3227 u94 94) u118 118),Z7228,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5104 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u30 (R Z1521 u26 26) 30),(R Z6062 u70 70),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨(R u49 Z2547 49),(R Z6843 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,(R Z7432 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5234 u26 26) u84 84) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1920 u102 102),Z6211,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2826 63),(R (R Z6969 u70 70) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3633,Z7682,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,(R (R Z5541 u26 26) u90 90),Z1070,Z1070⟩,⟨Z2214,Z6567,Z2214,Z2214⟩,⟨Z3087,(R Z7135 u118 118),Z3087,Z3087⟩⟩,⟨⟨Z364,Z4766,Z364,Z364⟩,⟨Z1341,Z5915,Z1341,Z1341⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6743 u108 108),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3252 127),Z7268,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z5143,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R Z1631 u24 24),(R Z6089 u70 70),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),(R Z6875 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,(R Z7595 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5290 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1977,Z6248,Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6998 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3680,Z7756,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1103 88),(R (R Z5576 u26 26) u90 90),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6612 u108 108),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R Z3118 u108 108),(R (R Z7165 u108 108) u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4822 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1393,Z5995,Z1393,Z1393⟩,⟨(R u104 Z2494 104),(R Z6762 u118 118),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3269 63),Z7304,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,Z5186,Z671,Z671⟩,⟨Z1782,Z6119,Z1782,Z1782⟩,⟨(R Z2672 u36 36),(R (R Z6899 u70 70) u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3505,(R Z7621 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z5332 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6310,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u49 Z2929 49),(R (R Z7025 u70 70) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3730,(R Z7774 u118 118),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3794,(R Z7817 u118 118),(R u1 Z15 1)⟩,⟨Z973,(R (R Z5428 u26 26) u90 90),Z973,Z973⟩,⟨Z2135,Z6455,Z2135,Z2135⟩,⟨(R Z2990 u26 26),(R Z7063 u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4374 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1212 88),Z5704,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2348,(R Z6686 u108 108),Z2348,Z2348⟩,⟨Z3177,Z7198,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z486 76),(R Z5060 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1497 u94 94),(R Z6036 u70 70),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2534 113),(R Z6816 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3322,(R Z7389 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z732 15),(R Z5214 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6170,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2755,(R Z6931 u70 70),Z2755,Z2755⟩,⟨Z3578,Z7657,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R (R Z5526 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2152,(R Z6550 u108 108),Z2152,Z2152⟩,⟨(R u127 Z3050 127),Z7109,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4534,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1254,(R Z5839 u106 106),Z1254,Z1254⟩,⟨(R u38 Z2365 38),(R Z6721 u70 70),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3234 63),(R Z7236 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5110 u26 26) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1553,(R Z6068 u70 70),Z1553,Z1553⟩,⟨(R u49 Z2551 49),Z6855,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3393,(R (R Z7481 u108 108) u118 118),Z3393,Z3393⟩⟩,⟨⟨Z758,(R Z5243 u84 84),Z758,Z758⟩,⟨(R u38 Z1930 38),(R Z6216 u108 108),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2841 127),(R Z6974 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3642,Z7686,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1076,(R (R Z5562 u26 26) u90 90),Z1076,Z1076⟩,⟨(R Z2236 u108 108),Z6579,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3093,Z7142,Z3093,Z3093⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4773 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1370,Z5959,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6747,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7278 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z630 15),Z5167,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6094 u70 70) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6879 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3464,(R Z7600 u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5296 u84 84) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2006 104),Z6260,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2891 104),(R (R Z7004 u70 70) u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3686,(R Z7760 u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z153,(R Z4210 u84 84),Z153,Z153⟩,⟨Z1142,(R (R Z5582 u26 26) u90 90),Z1142,Z1142⟩,⟨Z2316,Z6620,Z2316,Z2316⟩,⟨(R Z3122 u108 108),(R Z7170 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4827,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z6008,Z1403,Z1403⟩,⟨(R u49 Z2510 49),Z6771,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),(R Z7338 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u30 Z688 30),(R Z5193 u84 84),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1789 u36 36),Z6135,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2681 100),(R Z6905 u70 70),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3517,(R (R Z7625 u108 108) u118 118),Z3517,Z3517⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5336 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2090,(R Z6330 u108 108),Z2090,Z2090⟩,⟨(R u113 Z2940 113),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3739,Z7786,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,Z7839,(R u65 Z21 65)⟩,⟨Z980,Z5443,Z980,Z980⟩,⟨Z2140,Z6483,Z2140,Z2140⟩,⟨(R Z3012 u106 106),Z7069,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z249,(R (R Z4400 u26 26) u90 90),Z249,Z249⟩,⟨(R u88 Z1222 88),(R Z5736 u106 106),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2352,(R Z6696 u118 118),Z2352,Z2352⟩,⟨(R u30 Z3195 30),Z7217,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z524 15),(R Z5069 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u30 Z1504 30),(R Z6043 u70 70),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2538 113),Z6821,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,Z7394,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5223 u26 26) u84 84) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1879 38),Z6186,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u38 Z2769 38),(R (R Z6941 u70 70) u108 108),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3613,(R Z7665 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1052,(R (R Z5531 u26 26) u90 90),Z1052,Z1052⟩,⟨Z2156,Z6556,Z2156,Z2156⟩,⟨(R u127 Z3061 127),Z7115,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4662 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1260 u26 26),(R Z5845 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2377,(R (R Z6726 u70 70) u108 108),Z2377,Z2377⟩,⟨(R u63 Z3239 63),(R Z7252 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z5114 u26 26) u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6078 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),Z6860,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3403,(R Z7488 u118 118),Z3403,Z3403⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5261 u84 84) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1934 38),(R Z6227 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2850 127),(R Z6979 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3649,Z7742,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4002,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 Z1084 30),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2241,Z6587,Z2241,Z2241⟩,⟨Z3097,(R Z7150 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4792 u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1381,Z5964,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6752,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7285 u108 108) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5172 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6099 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6883 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,Z7606,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5303 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6274 u108 108),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7010 u70 70),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3703,(R Z7764 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4259 u26 26) u90 90),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 Z1158 88),(R (R Z5586 u26 26) u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2327,Z6628,Z2327,Z2327⟩,⟨(R u63 Z3127 63),Z7176,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4855,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1430 76),Z6019,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2515 49),(R Z6777 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),Z7342,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z693,(R Z5197 u84 84),Z693,Z693⟩,⟨(R u100 Z1800 100),Z6147,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2690 100),(R Z6911 u70 70),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3524,Z7629,Z3524,Z3524⟩⟩,⟨⟨Z935,Z5340,Z935,Z935⟩,⟨Z2102,Z6410,Z2102,Z2102⟩,⟨(R u113 Z2952 113),(R Z7033 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3760,(R Z7794 u118 118),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R Z7809 u108 108),(R u1 Z4 1)⟩,⟨Z962,(R Z5402 u106 106),Z962,Z962⟩,⟨Z2109,(R Z6430 u108 108),Z2109,Z2109⟩,⟨Z2965,Z7041,Z2965,Z2965⟩⟩,⟨⟨Z194,Z4294,Z194,Z194⟩,⟨Z1167,(R Z5637 u106 106),Z1167,Z1167⟩,⟨Z2339,(R Z6667 u118 118),Z2339,Z2339⟩,⟨(R u127 Z3154 127),Z7185,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,(R Z4887 u106 106),Z459,Z459⟩,⟨Z1490,Z6027,Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6808,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),Z7359,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z5205 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z1848 100),Z6156,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2719 49),(R Z6916 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,Z7646,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R Z7845 u108 108),(R u65 Z29 65)⟩,⟨(R Z992 u24 24),(R (R Z5515 u26 26) u90 90),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2145,Z6536,Z2145,Z2145⟩,⟨(R (R Z3017 u90 90) u106 106),Z7101,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4416 u26 26) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z5819 u106 106),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u38 Z2357 38),(R Z6711 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3215,Z7223,Z3215,Z3215⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5090,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u30 Z1515 30),(R Z6054 u70 70),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u49 Z2544 49),(R Z6827 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3353,(R Z7418 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5231 u26 26) u84 84) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1917,Z6200,Z1917,Z1917⟩,⟨(R u63 Z2811 63),(R Z6963 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3619,(R Z7679 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1063,(R (R Z5538 u26 26) u90 90),Z1063,Z1063⟩,⟨Z2210,(R Z6563 u118 118),Z2210,Z2210⟩,⟨Z3079,(R Z7132 u108 108),Z3079,Z3079⟩⟩,⟨⟨Z349,Z4757,Z349,Z349⟩,⟨(R Z1285 u90 90),Z5865,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6735,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),Z7264,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z5136,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1606,(R (R Z6084 u70 70) u108 108),Z1606,Z1606⟩,⟨(R u49 Z2597 49),(R Z6872 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,(R Z7592 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z787 79),(R Z5267 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u38 Z1946 38) u40 40),Z6242,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨Z2870,(R Z6995 u70 70),Z2870,Z2870⟩,⟨Z3670,Z7747,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4134 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,(R (R Z5573 u26 26) u90 90),Z1095,Z1095⟩,⟨(R Z2263 u36 36),Z6600,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3110,Z7162,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4818 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z5990,Z1389,Z1389⟩,⟨Z2477,(R Z6759 u108 108),Z2477,Z2477⟩,⟨(R u63 Z3266 63),(R Z7290 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5179,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u36 36),Z6108,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2668 u36 36),(R (R Z6896 u70 70) u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3498,(R Z7618 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5327 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6288 u118 118),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u49 Z2921 49),(R Z7015 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3725,(R Z7771 u108 108),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R Z7813 u118 118),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),(R (R Z5420 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2131 u106 106),(R Z6444 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2986,Z7052,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4314 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1181,(R Z5692 u106 106),Z1181,Z1181⟩,⟨Z2344,(R Z6679 u108 108),Z2344,Z2344⟩,⟨(R u127 Z3165 127),Z7192,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4899,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1494 u94 94),(R Z6032 u70 70),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2530 113),(R Z6813 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,Z7385,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z728 15),(R Z5209 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6163 u118 118),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2744 113),(R Z6924 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3560,(R Z7650 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3837,(R Z7849 u118 118),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z5520 u26 26) u90 90),Z1025,Z1025⟩,⟨Z2149,Z6546,Z2149,Z2149⟩,⟨(R u63 Z3037 63),(R Z7105 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4498,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5828,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u38 Z2362 38),(R Z6715 u70 70),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7233 u108 108),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5107 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u30 Z1524 30),(R Z6063 u70 70),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u49 Z2548 49),(R Z6846 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,(R Z7451 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z752 79),(R Z5235 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1922 u102 102),Z6212,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6970 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3637,(R Z7683 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3880,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1072,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1072,Z1072⟩,⟨Z2215,Z6568,Z2215,Z2215⟩,⟨Z3088,Z7136,Z3088,Z3088⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4768 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1343,Z5930,Z1343,Z1343⟩,⟨Z2401,Z6744,Z2401,Z2401⟩,⟨(R u127 Z3253 127),Z7269,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,Z5144,Z618,Z618⟩,⟨(R u88 Z1649 88),(R Z6090 u70 70),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2621 113),(R (R Z6876 u108 108) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,Z7596,Z3452,Z3452⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5292 u84 84) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z2001 u40 40),Z6254,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6999 u70 70) u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3682,(R Z7757 u118 118),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z139,Z4173,Z139,Z139⟩,⟨(R (R (R Z1127 u70 70) u94 94) u118 118),(R (R Z5577 u26 26) u90 90),(R (R (R Z1127 u70 70) u94 94) u118 118),(R (R (R Z1127 u70 70) u94 94) u118 118)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6616,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3119,(R Z7166 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4823 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,Z5996,Z1394,Z1394⟩,⟨(R u104 Z2495 104),Z6763,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3270 63),Z7306,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u30 Z679 30),Z5188,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R Z1786 u36 36),Z6130,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2673 u36 36),(R Z6900 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3506,Z7622,Z3506,Z3506⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5333 u26 26) u90 90) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2083,Z6311,Z2083,Z2083⟩,⟨(R u49 Z2930 49),(R Z7026 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3732,Z7775,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3797,(R Z7833 u108 108),(R u1 Z18 1)⟩,⟨Z974,(R (R Z5429 u26 26) u90 90),Z974,Z974⟩,⟨Z2137,Z6456,Z2137,Z2137⟩,⟨(R Z2991 u26 26),Z7065,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4378 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1216 88),Z5707,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2349,(R Z6688 u108 108),Z2349,Z2349⟩,⟨(R u30 Z3184 30),Z7199,(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨(R u76 Z496 76),(R Z5061 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1499,(R Z6038 u70 70),Z1499,Z1499⟩,⟨(R u113 Z2535 113),Z6817,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3323,(R (R Z7390 u108 108) u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z735 15),(R Z5218 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,Z6171,Z1871,Z1871⟩,⟨(R u38 Z2765 38),(R Z6934 u70 70),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3601,(R Z7662 u108 108),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3848,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1048,(R (R Z5528 u26 26) u90 90),Z1048,Z1048⟩,⟨Z2153,(R Z6551 u108 108),Z2153,Z2153⟩,⟨(R u127 Z3051 127),Z7112,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4538,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1256 u26 26),(R Z5841 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u38 Z2366 38),(R Z6722 u70 70),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3235 63),Z7237,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5111 u26 26) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6070 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),Z6857,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,(R Z7484 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z760 15),(R Z5247 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1931 38),Z6219,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2846 127),(R Z6976 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3644,(R Z7687 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3978,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u30 Z1081 30),(R (R Z5564 u26 26) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2237 u108 108),Z6580,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3094,(R Z7143 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u104 Z386 104),(R Z4780 u84 84),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1371,Z5960,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6748,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),Z7282,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5168,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6095 u70 70) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6880,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,Z7601,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5297 u84 84) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2007 104),Z6264,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u88 Z2892 88),(R Z7006 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3688,(R (R Z7761 u108 108) u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4234 u84 84),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1153 u24 24),(R (R Z5583 u26 26) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2318,(R Z6622 u118 118),Z2318,Z2318⟩,⟨(R Z3123 u108 108),Z7171,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4832,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R Z6011 u108 108),Z1412,Z1412⟩,⟨(R u49 Z2511 49),(R Z6774 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),Z7339,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z689,(R (R (R Z5194 u26 26) u84 84) u90 90),Z689,Z689⟩,⟨(R u100 Z1796 100),Z6136,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2684,(R Z6907 u70 70),Z2684,Z2684⟩,⟨Z3519,(R Z7626 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z917,(R (R Z5337 u26 26) u90 90),Z917,Z917⟩,⟨Z2093,(R Z6343 u118 118),Z2093,Z2093⟩,⟨(R u113 Z2943 113),(R (R Z7030 u70 70) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3756,(R Z7787 u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,Z7841,(R u65 Z22 65)⟩,⟨Z984,Z5453,Z984,Z984⟩,⟨Z2141,(R Z6486 u118 118),Z2141,Z2141⟩,⟨(R Z3013 u90 90),(R Z7080 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4405 u26 26) u90 90),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u88 Z1223 88),(R Z5737 u106 106),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u38 Z2353 38),Z6700,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u30 Z3196 30),Z7218,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u15 Z525 15),(R Z5071 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u30 Z1508 30),(R Z6044 u70 70),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u113 Z2540 113),Z6823,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,(R Z7395 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5224 u26 26) u84 84) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1887,Z6194,Z1887,Z1887⟩,⟨(R u38 Z2773 38),(R Z6943 u70 70),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3614,(R Z7673 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1053,(R (R Z5534 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2189,Z6558,Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z7116 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4698,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,(R Z5847 u106 106),Z1273,Z1273⟩,⟨Z2378,(R Z6728 u70 70),Z2378,Z2378⟩,⟨(R u63 Z3241 63),Z7254,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z605 76),Z5116,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6079 u70 70),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2576 113),(R Z6861 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3405,Z7568,Z3405,Z3405⟩⟩,⟨⟨(R u15 Z767 15),(R Z5262 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1941 38),(R Z6228 u118 118),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2852 127),(R (R Z6980 u70 70) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3651,(R Z7743 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u30 Z1085 30),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2243,Z6591,Z2243,Z2243⟩,⟨Z3099,(R Z7158 u108 108),Z3099,Z3099⟩⟩,⟨⟨Z406,Z4793,Z406,Z406⟩,⟨Z1382,Z5966,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6754,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),(R Z7286 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5173 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6100 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6884 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,(R Z7607 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5308 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6276 u108 108),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7011 u70 70) u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3704,Z7765,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4266,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1159 88),Z5587,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2328,(R Z6655 u108 108),Z2328,Z2328⟩,⟨(R u63 Z3140 63),Z7178,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4857,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1439 76),(R Z6022 u118 118),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2518 49),Z6778,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),Z7354,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z704,(R Z5200 u84 84),Z704,Z704⟩,⟨Z1808,Z6148,Z1808,Z1808⟩,⟨(R Z2695 u84 84),(R (R Z6912 u70 70) u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3525,Z7631,Z3525,Z3525⟩⟩,⟨⟨Z940,Z5367,Z940,Z940⟩,⟨Z2104,Z6411,Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R (R Z7034 u70 70) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3761,Z7795,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R (R Z7810 u108 108) u118 118),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),Z5412,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2122,(R Z6431 u108 108),Z2122,Z2122⟩,⟨Z2968,Z7043,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z200 1),Z4298,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,(R Z5656 u106 106),Z1168,Z1168⟩,⟨Z2341,(R Z6668 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3162 127),(R Z7186 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4890,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1491,Z6028,Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z6809,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3316,(R Z7360 u118 118),Z3316,Z3316⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5206 u84 84),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6159,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2738 113),(R Z6917 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,(R Z7647 u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R (R Z7846 u108 108) u118 118),(R u65 Z31 65)⟩,⟨(R Z995 u24 24),(R (R Z5517 u26 26) u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2146,Z6538,Z2146,Z2146⟩,⟨(R u63 Z3024 63),(R Z7102 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z268,(R (R Z4418 u26 26) u90 90),Z268,Z268⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5821 u106 106),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u38 Z2359 38),(R Z6712 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3224 u118 118),Z7224,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5102 u26 26) u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u30 Z1516 30),(R Z6055 u70 70),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u49 Z2545 49),Z6828,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3355,Z7424,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5232 u26 26) u84 84) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1918 u102 102),Z6203,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),(R (R Z6966 u70 70) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3620,(R (R Z7680 u108 108) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1064,(R (R Z5539 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2211,(R Z6564 u118 118),Z2211,Z2211⟩,⟨Z3085,Z7133,Z3085,Z3085⟩⟩,⟨⟨Z353,(R Z4761 u106 106),Z353,Z353⟩,⟨(R Z1286 u90 90),Z5870,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2397 u106 106),Z6736,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3250 127),Z7266,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5137,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u30 Z1618 30),(R Z6087 u70 70),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u49 Z2598 49),Z6873,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,Z7593,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5285 u84 84) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6244,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R Z2880 u40 40),(R (R Z6996 u70 70) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3672,(R Z7754 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4135 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z1096 30),(R (R Z5574 u26 26) u90 90),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6608,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3112,(R Z7163 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4819 u26 26) u90 90) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1390,Z5991,Z1390,Z1390⟩,⟨(R Z2478 u40 40),Z6760,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3267 63),Z7291,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z660 79),Z5181,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6112,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2670 u36 36),(R Z6897 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3500,Z7619,Z3500,Z3500⟩⟩,⟨⟨Z887,(R (R Z5328 u26 26) u90 90),Z887,Z887⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6290,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u49 Z2926 49),(R (R Z7022 u70 70) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3726,Z7772,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3774,Z7814,(R u1 Z9 1)⟩,⟨Z969,(R (R (R Z5424 u26 26) u90 90) u106 106),Z969,Z969⟩,⟨(R Z2133 u106 106),Z6448,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2987 u26 26),Z7058,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),Z4323,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1210 88),Z5698,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2345,(R (R Z6682 u108 108) u118 118),Z2345,Z2345⟩,⟨(R u127 Z3166 127),Z7196,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z5057 u84 84),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1495 u94 94),(R Z6034 u70 70),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2531 113),Z6814,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,Z7387,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z729 15),(R Z5210 u84 84),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u100 Z1860 100),(R Z6164 u118 118),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2745 113),(R Z6929 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,Z7651,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,Z7850,(R u1 Z37 1)⟩,⟨Z1044,(R (R Z5521 u26 26) u90 90),Z1044,Z1044⟩,⟨Z2150,Z6547,Z2150,Z2150⟩,⟨(R u127 Z3045 127),Z7106,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4502,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,Z5829,Z1235,Z1235⟩,⟨(R u38 Z2363 38),(R Z6716 u70 70),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R (R Z3229 u94 94) u118 118),Z7234,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u30 (R Z1525 u26 26) 30),(R Z6064 u70 70),(R u30 (R Z1525 u26 26) 30),(R u30 (R Z1525 u26 26) 30)⟩,⟨(R u49 Z2549 49),Z6847,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3376,Z7452,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z753 79),(R Z5236 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1923,(R Z6214 u108 108),Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R Z6972 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3639,Z7684,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z1074,(R (R Z5560 u26 26) u90 90),Z1074,Z1074⟩,⟨Z2229,Z6571,Z2229,Z2229⟩,⟨Z3091,Z7139,Z3091,Z3091⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4770 u26 26) u84 84) u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1366,(R Z5955 u70 70),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6745,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7270 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5146,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1650 88),(R Z6091 u70 70),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2622 113),(R Z6877 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,Z7597,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5293 u84 84) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2002 u40 40),Z6255,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7000 u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3683,Z7758,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4198 u26 26) u84 84) u90 90),Z141,Z141⟩,⟨Z1129,(R (R Z5579 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2295,Z6618,Z2295,Z2295⟩,⟨(R Z3120 u108 108),(R Z7168 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z429,(R (R Z4824 u26 26) u90 90),Z429,Z429⟩,⟨Z1399,Z5999,Z1399,Z1399⟩,⟨(R Z2503 u108 108),Z6764,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3272 63),Z7322,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z682,Z5189,Z682,Z682⟩,⟨(R Z1787 u36 36),Z6131,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2678,(R Z6901 u70 70),Z2678,Z2678⟩,⟨Z3508,(R Z7623 u108 108),Z3508,Z3508⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5334 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2084,Z6312,Z2084,Z2084⟩,⟨(R u49 Z2932 49),(R (R Z7027 u70 70) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3733,(R Z7782 u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R (R Z7835 u108 108) u118 118),(R u65 Z19 65)⟩,⟨Z978,(R (R Z5430 u26 26) u90 90),Z978,Z978⟩,⟨Z2138,Z6460,Z2138,Z2138⟩,⟨Z2992,(R Z7066 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4393 u26 26) u90 90) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1217 88),(R Z5733 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u38 Z2350 38),Z6691,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u30 Z3186 30),(R Z7200 u118 118),(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5062 u84 84),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u30 Z1502 30),(R Z6040 u70 70),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u113 Z2536 113),Z6819,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,(R Z7391 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z741 15),(R Z5220 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1873 38),Z6172,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2767 38),(R Z6936 u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3602,Z7663,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3849,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,(R (R Z5529 u26 26) u90 90),Z1049,Z1049⟩,⟨Z2154,(R Z6552 u108 108),Z2154,Z2154⟩,⟨(R u127 Z3056 127),(R Z7113 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4542,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1257 u26 26),(R Z5842 u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2367,(R Z6723 u70 70),Z2367,Z2367⟩,⟨(R u63 Z3237 63),Z7249,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5112 u26 26) u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6071 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),(R Z6858 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,(R Z7486 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z761 15),(R Z5254 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1932 38),Z6222,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2847 127),(R (R Z6977 u70 70) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3645,Z7733,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3986,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1082,(R (R Z5565 u26 26) u90 90),Z1082,Z1082⟩,⟨(R Z2238 u108 108),(R Z6583 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3095,Z7144,Z3095,Z3095⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4782 u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1375,Z5962,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6749,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7283 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5169,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6096 u70 70) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6881 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,Z7602,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5299 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2013 104),Z6270,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7007 u70 70) u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3697,(R Z7762 u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4242 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1154 u24 24),(R (R Z5584 u26 26) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2319,(R Z6623 u118 118),Z2319,Z2319⟩,⟨Z3124,(R Z7172 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z441 65),Z4836,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1426 76),(R Z6012 u108 108),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2513 49),Z6775,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3292 127),Z7340,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u30 Z690 30),(R Z5195 u84 84),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u100 Z1798 100),Z6139,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2685 100),(R Z6908 u70 70),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3521,Z7627,Z3521,Z3521⟩⟩,⟨⟨Z922,(R (R Z5338 u26 26) u90 90),Z922,Z922⟩,⟨Z2095,(R Z6344 u118 118),Z2095,Z2095⟩,⟨(R u113 Z2946 113),(R Z7031 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3758,(R (R Z7789 u108 108) u118 118),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R Z7842 u118 118),(R u65 Z24 65)⟩,⟨Z985,(R (R Z5509 u26 26) u90 90),Z985,Z985⟩,⟨Z2142,(R Z6488 u118 118),Z2142,Z2142⟩,⟨(R (R Z3014 u90 90) u106 106),Z7097,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z261,(R (R Z4407 u26 26) u90 90),Z261,Z261⟩,⟨(R u88 Z1224 88),Z5743,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2354,(R Z6703 u118 118),Z2354,Z2354⟩,⟨(R u30 Z3197 30),Z7219,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5072 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u30 Z1509 30),(R Z6050 u70 70),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2541,(R Z6824 u108 108),Z2541,Z2541⟩,⟨Z3328,Z7396,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5227 u26 26) u84 84) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1897,Z6195,Z1897,Z1897⟩,⟨Z2775,(R (R Z6944 u70 70) u118 118),Z2775,Z2775⟩,⟨Z3616,(R Z7676 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1057,(R (R (R Z5535 u26 26) u90 90) u106 106),Z1057,Z1057⟩,⟨Z2191,Z6559,Z2191,Z2191⟩,⟨(R u127 Z3063 127),Z7117,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4726,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,(R Z5848 u106 106),Z1274,Z1274⟩,⟨Z2384,(R (R Z6729 u70 70) u118 118),Z2384,Z2384⟩,⟨(R u63 Z3244 63),(R Z7255 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u76 Z608 76),Z5125,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6080 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2577 113),Z6862,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3410,Z7588,Z3410,Z3410⟩⟩,⟨⟨(R u15 Z768 15),(R Z5263 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1942 38),Z6230,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2855,(R Z6981 u70 70),Z2855,Z2855⟩,⟨Z3661,Z7744,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4038,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1086,(R (R (R Z5569 u26 26) u90 90) u106 106),Z1086,Z1086⟩,⟨Z2245,(R Z6595 u118 118),Z2245,Z2245⟩,⟨Z3101,Z7159,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z408 1),Z4797,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,Z5968,Z1383,Z1383⟩,⟨Z2454,Z6755,Z2454,Z2454⟩,⟨(R u127 Z3263 127),Z7287,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5174 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6103,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R Z6889 u70 70),Z2645,Z2645⟩,⟨Z3493,Z7609,Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5309 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6282,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2912,(R Z7012 u70 70),Z2912,Z2912⟩,⟨Z3706,(R Z7766 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4270,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u88 Z1161 88),Z5597,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2329,(R Z6656 u108 108),Z2329,Z2329⟩,⟨(R u127 Z3151 127),Z7180,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4877,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6023 u118 118),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 Z2522 49),Z6781,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3296 127),Z7356,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z710,(R (R Z5201 u84 84) u106 106),Z710,Z710⟩,⟨Z1810,(R Z6150 u108 108),Z1810,Z1810⟩,⟨Z2700,(R Z6913 u70 70),Z2700,Z2700⟩,⟨Z3528,(R Z7632 u118 118),Z3528,Z3528⟩⟩,⟨⟨Z941,Z5391,Z941,Z941⟩,⟨Z2105,Z6412,Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R Z7035 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3762,(R Z7796 u118 118),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3769,(R Z7811 u108 108),(R u1 Z6 1)⟩,⟨(R Z965 u84 84),Z5414,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2128,(R Z6432 u108 108),Z2128,Z2128⟩,⟨Z2971,Z7047,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z201 1),Z4302,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1171,Z5659,Z1171,Z1171⟩,⟨Z2342,Z6672,Z2342,Z2342⟩,⟨(R u127 Z3163 127),Z7187,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4892,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1492,(R Z6030 u70 70),Z1492,Z1492⟩,⟨(R u113 Z2528 113),Z6810,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z7361,Z3317,Z3317⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5207 u84 84),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6161 u118 118),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2739 113),(R Z6920 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3557,Z7648,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R Z7847 u108 108),(R u65 Z34 65)⟩,⟨(R Z996 u24 24),(R (R Z5518 u26 26) u90 90),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2147,Z6539,Z2147,Z2147⟩,⟨(R u63 Z3025 63),Z7103,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z300,(R (R Z4419 u26 26) u90 90),Z300,Z300⟩,⟨(R u88 Z1232 88),Z5823,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2360,(R Z6713 u70 70),Z2360,Z2360⟩,⟨(R (R Z3225 u94 94) u118 118),Z7226,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5103 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u30 Z1520 30),(R Z6056 u70 70),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u49 Z2546 49),Z6840,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R Z7429 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5233 u26 26) u84 84) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1919 u102 102),Z6204,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),(R Z6968 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3632,(R Z7681 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1065,(R (R Z5540 u26 26) u90 90),Z1065,Z1065⟩,⟨Z2212,Z6566,Z2212,Z2212⟩,⟨Z3086,Z7134,Z3086,Z3086⟩⟩,⟨⟨Z354,Z4764,Z354,Z354⟩,⟨Z1287,Z5882,Z1287,Z1287⟩,⟨(R (R Z2399 u102 102) u106 106),Z6738,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3251 127),(R Z7267 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z5141 u106 106),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u30 Z1619 30),(R Z6088 u70 70),(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R u49 Z2608 49),(R Z6874 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3420,Z7594,Z3420,Z3420⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5288 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6246,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R Z2881 u24 24),(R Z6997 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3677,Z7755,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1099 u24 24),(R (R Z5575 u26 26) u90 90),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6611 u108 108),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3115,(R Z7164 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4820 u26 26) u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1392,Z5992,Z1392,Z1392⟩,⟨(R Z2479 u40 40),Z6761,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3268 63),(R Z7292 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,Z5183,Z669,Z669⟩,⟨Z1765,Z6117,Z1765,Z1765⟩,⟨(R Z2671 u36 36),(R Z6898 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3501,Z7620,Z3501,Z3501⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5329 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 Z2076 104),Z6292,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2927 49),(R Z7024 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3729,Z7773,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3793,(R Z7815 u118 118),(R u1 Z12 1)⟩,⟨Z972,(R (R Z5427 u26 26) u90 90),Z972,Z972⟩,⟨(R Z2134 u106 106),Z6454,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2989 u26 26),Z7062,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4370 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1211 88),Z5701,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2347,(R (R Z6683 u108 108) u118 118),Z2347,Z2347⟩,⟨Z3175,(R Z7197 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R (R Z5059 u26 26) u84 84) u90 90),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R Z1496 u94 94),(R Z6035 u70 70),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2533 113),Z6815,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,(R Z7388 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z731 15),(R Z5211 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6168,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z2750 u118 118),(R (R Z6930 u70 70) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3575,(R Z7655 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3843,(R Z7852 u118 118),(R u1 Z38 1)⟩,⟨Z1045,(R (R (R Z5525 u26 26) u90 90) u106 106),Z1045,Z1045⟩,⟨Z2151,Z6548,Z2151,Z2151⟩,⟨(R u127 Z3049 127),Z7108,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4522,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1247,Z5831,Z1247,Z1247⟩,⟨Z2364,(R Z6719 u70 70),Z2364,Z2364⟩,⟨(R u63 Z3233 63),Z7235,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5109 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u30 (R Z1526 u26 26) 30),(R Z6067 u70 70),(R u30 (R Z1526 u26 26) 30),(R u30 (R Z1526 u26 26) 30)⟩,⟨(R u49 Z2550 49),Z6848,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,Z7465,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5240 u84 84) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1929 38),(R Z6215 u108 108),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2840 127),(R Z6973 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3641,(R Z7685 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1075,(R (R Z5561 u26 26) u90 90),Z1075,Z1075⟩,⟨Z2230,Z6572,Z2230,Z2230⟩,⟨Z3092,(R Z7140 u108 108),Z3092,Z3092⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4771 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1369,(R Z5956 u70 70),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6746 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),Z7271,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5166,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1655 u94 94),(R Z6092 u70 70),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2623 113),Z6878,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3462,Z7599,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5294 u84 84) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2004 104),Z6256,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7001 u70 70),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3684,(R Z7759 u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z147,(R Z4206 u84 84),Z147,Z147⟩,⟨Z1141,(R (R Z5581 u26 26) u90 90),Z1141,Z1141⟩,⟨Z2300,Z6619,Z2300,Z2300⟩,⟨(R Z3121 u108 108),Z7169,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4825 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,Z6007,Z1401,Z1401⟩,⟨(R u49 Z2509 49),Z6767,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z7333,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u30 Z685 30),Z5192,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R Z1788 u36 36),Z6132,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2679 100),(R Z6902 u70 70),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3510,(R Z7624 u108 108),Z3510,Z3510⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5335 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2089,Z6316,Z2089,Z2089⟩,⟨Z2935,(R (R Z7028 u70 70) u108 108),Z2935,Z2935⟩,⟨Z3735,Z7784,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R Z7836 u108 108),(R u65 Z20 65)⟩,⟨Z979,Z5431,Z979,Z979⟩,⟨Z2139,Z6482,Z2139,Z2139⟩,⟨Z3002,Z7067,Z3002,Z3002⟩⟩,⟨⟨(R Z244 u70 70),(R (R (R Z4395 u26 26) u90 90) u106 106),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u88 Z1218 88),(R Z5734 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2351,(R Z6695 u118 118),Z2351,Z2351⟩,⟨Z3194,Z7201,Z3194,Z3194⟩⟩,⟨⟨Z512,(R (R Z5066 u84 84) u106 106),Z512,Z512⟩,⟨(R u30 Z1503 30),(R Z6042 u70 70),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2537 113),Z6820,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,Z7392,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5222 u26 26) u84 84) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1874 38),Z6184,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2768,(R Z6940 u70 70),Z2768,Z2768⟩,⟨Z3603,Z7664,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,(R (R Z5530 u26 26) u90 90),Z1051,Z1051⟩,⟨Z2155,Z6555,Z2155,Z2155⟩,⟨(R u127 Z3057 127),Z7114,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4638,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1259 u26 26),(R Z5843 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u38 Z2368 38),(R Z6725 u70 70),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3238 63),Z7251,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z5113 u26 26) u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6072 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2571 113),Z6859,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3399,Z7487,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z762 15),(R Z5257 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1933 38),Z6223,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2849 127),(R Z6978 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3647,(R Z7739 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3994 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1083,(R (R (R Z5566 u26 26) u90 90) u106 106),Z1083,Z1083⟩,⟨(R Z2240 u108 108),(R Z6584 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3096,Z7149,Z3096,Z3096⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4785 u26 26) u90 90),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1376,Z5963,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6751,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),(R Z7284 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5171,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6098 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6882,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,Z7604,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5301 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,Z6272,Z2029,Z2029⟩,⟨(R u88 Z2903 88),(R Z7008 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3699,Z7763,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4258 u26 26) u90 90),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 Z1156 88),(R (R Z5585 u26 26) u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2326,(R Z6624 u118 118),Z2326,Z2326⟩,⟨(R u63 Z3126 63),Z7173,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4853,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1427,Z6015,Z1427,Z1427⟩,⟨(R u49 Z2514 49),Z6776,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),(R Z7341 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u30 Z691 30),(R Z5196 u84 84),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u100 Z1799 100),Z6140,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2687 100),(R Z6909 u70 70),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3522,(R Z7628 u118 118),Z3522,Z3522⟩⟩,⟨⟨Z934,(R (R Z5339 u26 26) u90 90),Z934,Z934⟩,⟨Z2099,Z6409,Z2099,Z2099⟩,⟨(R u113 Z2947 113),(R (R Z7032 u70 70) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3759,(R Z7790 u108 108),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R Z7843 u108 108),(R u65 Z25 65)⟩,⟨Z986,(R (R Z5510 u26 26) u90 90),Z986,Z986⟩,⟨Z2143,Z6490,Z2143,Z2143⟩,⟨(R (R Z3015 u90 90) u106 106),Z7098,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4410 u26 26) u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u88 Z1228 88),Z5749,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2355,(R Z6704 u118 118),Z2355,Z2355⟩,⟨Z3198,Z7221,Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5074 u26 26) u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u30 Z1510 30),(R Z6051 u70 70),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u49 Z2542 49),Z6825,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,(R Z7397 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R (R Z5228 u26 26) u84 84) u90 90) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,Z6196,Z1911,Z1911⟩,⟨Z2806,(R Z6945 u70 70),Z2806,Z2806⟩,⟨Z3617,Z7677,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1058,(R (R Z5536 u26 26) u90 90),Z1058,Z1058⟩,⟨Z2197,Z6560,Z2197,Z2197⟩,⟨Z3068,Z7129,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z344 79),(R Z4751 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1282 u90 90),(R Z5849 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2390,(R Z6730 u70 70),Z2390,Z2390⟩,⟨(R u63 Z3247 63),Z7256,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z612 76),(R Z5131 u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6082 u70 70) u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2593 u118 118),(R Z6869 u108 108),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3412,Z7589,Z3412,Z3412⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5264 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u38 Z1943 38),Z6231,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2859,(R Z6992 u70 70),Z2859,Z2859⟩,⟨Z3666,Z7745,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4046,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 Z1093 30),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2248,(R Z6596 u118 118),Z2248,Z2248⟩,⟨Z3106,Z7160,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4814 u26 26) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1387,Z5978,Z1387,Z1387⟩,⟨(R Z2475 u40 40),Z6756,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3264,(R Z7288 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),(R Z5176 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6104,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R Z6891 u70 70),Z2647,Z2647⟩,⟨Z3495,(R Z7610 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5313 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2066 104),Z6283,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2917 49),(R Z7013 u70 70),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3718,Z7767,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4282,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u88 Z1162 88),(R Z5601 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2330,Z6660,Z2330,Z2330⟩,⟨(R u127 Z3152 127),(R Z7183 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4883 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,(R Z6024 u118 118),Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z6790,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),(R Z7357 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5202 u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1817,(R Z6151 u108 108),Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R Z6914 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,Z7643,Z3536,Z3536⟩⟩,⟨⟨Z960,Z5392,Z960,Z960⟩,⟨Z2107,Z6416,Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R (R Z7036 u70 70) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3763,Z7805,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29378 ok29378)
