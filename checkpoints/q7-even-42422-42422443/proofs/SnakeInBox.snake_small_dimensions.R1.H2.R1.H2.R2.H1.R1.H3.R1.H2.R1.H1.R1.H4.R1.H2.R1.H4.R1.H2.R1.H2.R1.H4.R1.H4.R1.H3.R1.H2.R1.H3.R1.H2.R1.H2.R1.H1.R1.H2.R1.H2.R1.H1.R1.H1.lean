import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s34659 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 8560235080896750436360) (lf 57349)) (node (lf 31338833174565) (lf 702640709391581200) (lf 9003001997752602951730) (lf 31338833174565)) (node (lf 15101190289) (lf 963864884029161516) (lf 15101190289) (lf 15101190289)) (node (lf 7584210991) (lf 1004396185324437524) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 3285391) (lf 1098993765584617484) (lf 5033271307)) (node (lf 16174669997) (lf 1008892084880736284) (lf 1098989367538155594) (lf 16174669997)) (node (lf 66526963769417) (lf 123151745286196) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104933028069) (lf 1062954526560845862) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182836931262867980292) (lf 1134996726765027356) (lf 9003074038853966594068) (lf 10182836931262867980292)) (node (lf 66524279136309) (lf 1008892084881096732) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 113254932742208) (lf 1843297) (lf 1843297)) (node (lf 8389566573) (lf 1062958370959122502) (lf 8389566573) (lf 8389566573))) (node (node (lf 270351) (lf 107214866546746) (lf 882803394639970342) (lf 270351)) (node (lf 1728707) (lf 138546787123240) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 8265123247394833252438) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326211) (lf 666607517547266056) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3440973) (lf 1062930883167813644) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1008885487810969616) (lf 990893079266000952) (lf 90068884478223274941366282)) (node (lf 63227757748243) (lf 963864884029325356) (lf 63227757748243) (lf 63227757748243)) (node (lf 1657386792662171752) (lf 122605479329812) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 8560027921910960783380) (lf 80999653353768227677749252)) (node (lf 133603213631667) (lf 9150359765465805717532) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410684874907) (lf 123151745450036) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130743) (lf 107764085415986) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 94562496708652) (lf 8707628904894762926116) (lf 12282159251)) (node (lf 138001260044443) (lf 94562295316520) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 1080981565829988416) (lf 1892581) (lf 1892581)) (node (lf 1153060609204256988) (lf 1098989367538212938) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1564815) (lf 117660831105088) (lf 945847187119161382) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 1008923970718318632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 860288693024784392) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178773) (lf 9002749773083725561864) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 91265370996748) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 1134986279256490000) (lf 990902981850005578) (lf 8633913991695749628042)) (node (lf 64327135158293) (lf 1135002771930906670) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248952553) (lf 122608701177892) (lf 17248952553) (lf 17248952553))) (node (node (lf 9346855575561) (lf 837759150552727568) (lf 801722103438393364) (lf 9346855575561)) (node (lf 3825639461) (lf 1134992876326256668) (lf 3825639461) (lf 3825639461)) (node (lf 8389369947) (lf 100060390490166) (lf 8389369947) (lf 8389369947)) (node (lf 113643491687329514818043960) (lf 1098983324787834936) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101165808402568) (lf 95668450787374) (lf 9002839860469435924516) (lf 101165808402568)) (node (lf 4362510381) (lf 1116988373152940072) (lf 4362510381) (lf 4362510381)) (node (lf 7315726437) (lf 117653516222536) (lf 7315726437) (lf 7315726437)) (node (lf 2056383) (lf 1044957723861254236) (lf 2056383) (lf 2056383))) (node (node (lf 352291) (lf 119859854393416) (lf 1044942877098836010) (lf 352291)) (node (lf 6107553867) (lf 783720897457799212) (lf 6107553867) (lf 6107553867)) (node (lf 16040943787) (lf 1099000913752653832) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 7748434226463977652232) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 111063828348940) (lf 13356032135)) (node (lf 129753983303844) (lf 1008885487811330064) (lf 1099005865581510760) (lf 129753983303844)) (node (lf 135804116164759) (lf 1116992771199516724) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880243) (lf 1098968476817285156) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422740499) (lf 837759151358033948) (lf 1062957274131955732) (lf 3422740499)) (node (lf 101717107957927) (lf 981870486714056732) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218653) (lf 963872580610555962) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056315) (lf 127556503724136) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 123158389325876) (lf 9002920925262728740900) (lf 14698373275)) (node (lf 516151) (lf 100061195714600) (lf 516151) (lf 516151)) (node (lf 9003074085041038983332) (lf 1135030259721961544) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8657969249) (lf 828737101985054728) (lf 8657969249) (lf 8657969249))) (node (node (lf 125355399856260) (lf 136352529055828) (lf 1044942877635706930) (lf 125355399856260)) (node (lf 7315628045) (lf 6863008545114027376684) (lf 7315628045) (lf 7315628045)) (node (lf 110016824881924623630630956) (lf 108864469516300) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506479) (lf 945863683014803464) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 1044909887320686600) (lf 286739)) (node (lf 57728185999399) (lf 702640711539064848) (lf 891820490707484728) (lf 57728185999399)) (node (lf 15034073232) (lf 1135001672419377196) (lf 15034073232) (lf 15034073232)) (node (lf 16175194319) (lf 1004403881905946644) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 3482023) (lf 134148203937804) (lf 13624270987)) (node (lf 16107552940) (lf 6420241642551826022428) (lf 1044950569250914386) (lf 16107552940)) (node (lf 12691900407449987481672) (lf 113254932742196) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136355885498596) (lf 1099000915765919782) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 83418980840616371454885892) (lf 4496719912) (lf 882796797435887652) (lf 83418980840616371454885892)) (node (lf 35737953542185) (lf 8043744272225569259548) (lf 35737953542185) (lf 35737953542185)) (node (lf 12987084341976450695200) (lf 123151745351744) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245805) (lf 945866978798223434) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319067) (lf 1008908582051905594) (lf 8560118003799113007142) (lf 1319067)) (node (lf 125357547602052) (lf 119852807815208) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500738633) (lf 122605479125012) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293449) (lf 6125057697579801018376) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 828752495148040204) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 774698305040252944) (lf 8560280143281303289912) (lf 129204361732267)) (node (lf 102158438002440724053245970) (lf 1135001672419541036) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192107241) (lf 1062930883168428052) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301985295) (lf 3219847) (lf 882796796362145812) (lf 5301985295)) (node (lf 1089971177395601554) (lf 783712101901647900) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191345281055680184474) (lf 1008923970718318644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781943) (lf 1004411580500721714) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 94568939323436) (lf 7453286336677250744356) (lf 14429905047)) (node (lf 1126004372998013082) (lf 963864884028997672) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 1080983764853276736) (lf 1876131) (lf 1876131)) (node (lf 1007735) (lf 1004423677276291154) (lf 1007735) (lf 1007735))) (node (node (lf 6509830173) (lf 123158389325888) (lf 1044926379995103270) (lf 6509830173)) (node (lf 963883583311200390) (lf 1008926169741606952) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355080093924) (lf 1004411577682149384) (lf 136355080093924) (lf 136355080093924)) (node (lf 3293461) (lf 747672310840082440) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 891806189405683724) (lf 2617319431)) (node (lf 59926403964965) (lf 79170474868752) (lf 115461874974802) (lf 59926403964965)) (node (lf 64327672045589) (lf 95662343979054) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679251) (lf 909817291058266148) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971784716) (lf 927831143100301328) (lf 9002812830075578630164) (lf 1224996691971784716)) (node (lf 64325255864357) (lf 9150404801462079504412) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555767837) (lf 1135007169977516086) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775554745) (lf 122608835657798) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107144219) (lf 107214061174830) (lf 107763146096676) (lf 6107144219)) (node (lf 8389140525) (lf 4832264232) (lf 8389140525) (lf 8389140525)) (node (lf 7315693605) (lf 136347495596104) (lf 7315693605) (lf 7315693605)) (node (lf 1958111) (lf 1062977062656868447) (lf 1958111) (lf 1958111))) (node (node (lf 1400995) (lf 136352529055816) (lf 8707773023381373927466) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 819749693805723692) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 105014366601228) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162407) (lf 9002812823478508863496) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133315338245) (lf 3162467) (lf 127556503011340) (lf 40133315338245)) (node (lf 11142328850567594852366) (lf 9298122862643030704144) (lf 945864779305205830) (lf 11142328850567594852366)) (node (lf 1108007568553951382) (lf 102260219002932) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056519836713138) (lf 1004400584578973734) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 89620667236380) (lf 8707754996888236507156) (lf 10134659219)) (node (lf 135802102669479) (lf 1134992876326354972) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232520860) (lf 1116994970222854202) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599027) (lf 129755526299743) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946329101) (lf 138549404860468) (lf 9002956954059747770404) (lf 1946329101)) (node (lf 1564847) (lf 102259413696552) (lf 1564847) (lf 1564847)) (node (lf 7986798663) (lf 1080977167783460942) (lf 7986798663) (lf 7986798663)) (node (lf 17249050865) (lf 945830694041518088) (lf 17249050865) (lf 17249050865))) (node (node (lf 30239724199943) (lf 1008923977362178134) (lf 8560181060790966075442) (lf 30239724199943)) (node (lf 182526178721804) (lf 8264961094718503436332) (lf 182526178721804) (lf 182526178721804)) (node (lf 139104396091621) (lf 122610311200780) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277107) (lf 1062957273326649352) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 8707908112678497615880) (lf 1204357)) (node (lf 57727112224777) (lf 8855139796094808195088) (lf 990899682509815864) (lf 57727112224777)) (node (lf 16107962512) (lf 1008900880974020652) (lf 16107962512) (lf 16107962512)) (node (lf 16040911055) (lf 1004411578487455764) (lf 16040911055) (lf 16040911055))) (node (node (lf 909820593553129611) (lf 3277173) (lf 6125057704176870785044) (lf 909820593553129611)) (node (lf 16107536528) (lf 774704902110019612) (lf 9003002015344788996178) (lf 16107536528)) (node (lf 104576584825608357357961242) (lf 123151745351732) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147479) (lf 891817740988891178) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 4832387112) (lf 8560036937906308562980) (lf 85771907383428)) (node (lf 16711622839) (lf 9298167905236374257692) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564941984) (lf 113255335444544) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719069) (lf 990902975072010314) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826977) (lf 13086818368) (lf 909834888009039910) (lf 1826977)) (node (lf 56630151028807) (lf 138546787188776) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129453998121) (lf 122604673400840) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293453) (lf 882795696045195272) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 1044925280483049484) (lf 2483101701)) (node (lf 102816082649227) (lf 8264916043329066860560) (lf 909835989533933638) (lf 102816082649227)) (node (lf 1089988771729391762) (lf 8265123224305089069100) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194345) (lf 1004393987374891044) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892722831) (lf 3383707) (lf 9002758786880050085908) (lf 13892722831)) (node (lf 31339638579237) (lf 85766202359836) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810525) (lf 1117012562409111604) (lf 1810525) (lf 1810525)) (node (lf 66528440295513) (lf 1062972119552196658) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10805747849) (lf 107213927120940) (lf 8560090981101837107236) (lf 10805747849)) (node (lf 4362559517) (lf 1116987273641295912) (lf 4362559517) (lf 4362559517)) (node (lf 1892515) (lf 1135039055815114816) (lf 1892515) (lf 1892515)) (node (lf 2105595) (lf 1099000918718709842) (lf 2105595) (lf 2105595))) (node (node (lf 1319069) (lf 136352529055808) (lf 8707908129171172032550) (lf 1319069)) (node (lf 57730333745223) (lf 1117015860944044072) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742795) (lf 1004418174752014344) (lf 7315742795) (lf 7315742795)) (node (lf 3473693) (lf 9002758780282980319240) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 107764085309452) (lf 9597689991)) (node (lf 3020201997) (lf 1134986279256588304) (lf 120959433146456) (lf 3020201997)) (node (lf 12544308438262711230484) (lf 927837186387722286) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8255332435) (lf 1004418176631062564) (lf 8255332435) (lf 8255332435))) (node (node (lf 1187983) (lf 1116982327450206224) (lf 8707691946493453205524) (lf 1187983)) (node (lf 7852171285) (lf 7896044218846057807900) (lf 7852171285) (lf 7852171285)) (node (lf 8389369941) (lf 1116992771199664182) (lf 8389369941) (lf 8389369941)) (node (lf 136905641238713) (lf 115461875818578) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361555) (lf 102265520603188) (lf 1098986072224727076) (lf 10537361555)) (node (lf 8389042205) (lf 119852807651368) (lf 8389042205) (lf 8389042205)) (node (lf 15638241477) (lf 1080981565829988424) (lf 15638241477) (lf 15638241477)) (node (lf 2105473) (lf 1099008064269221996) (lf 2105473) (lf 2105473))) (node (node (lf 88253503491431971867082756) (lf 1135020366734786638) (lf 8707908131370195288106) (lf 88253503491431971867082756)) (node (lf 1053962173398212802) (lf 927836086473228332) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8389501035) (lf 122606686879756) (lf 8389501035) (lf 8389501035)) (node (lf 3162411) (lf 7748461248061741924360) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605864921497911300) (lf 3309923) (lf 990900775847247884) (lf 79791760605864921497911300)) (node (lf 16040452267) (lf 783712100156768284) (lf 1062958370959065158) (lf 16040452267)) (node (lf 48934106603593) (lf 1080966172666970164) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727597867061) (lf 107763280371750) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 85767544397852) (lf 8707773011286746021908) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 981870486714122268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 1135009369000837178) (lf 794719) (lf 794719)) (node (lf 16846315739) (lf 134155385471092) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230805) (lf 100066497396790) (lf 1098968476817227812) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 1135009369000722472) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 1008923970718318676) (lf 16577798375) (lf 16577798375)) (node (lf 17248952545) (lf 1062924286097981448) (lf 17248952545) (lf 17248952545))) (node (node (lf 100617059360903) (lf 1008926169741606947) (lf 9002920932959310135346) (lf 100617059360903)) (node (lf 13893198023) (lf 837764094328520748) (lf 13893198023) (lf 13893198023)) (node (lf 1135039063399416036) (lf 129755190755340) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3244349) (lf 9002902895471056437256) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 747678904554258444) (lf 1204359)) (node (lf 10920940896786378424328) (lf 79168327188496) (lf 891813887195267128) (lf 10920940896786378424328)) (node (lf 47834460741651) (lf 927836086876094508) (lf 47834460741651) (lf 47834460741651)) (node (lf 1974385) (lf 945837291984273428) (lf 1974385) (lf 1974385))) (node (node (lf 1946296333) (lf 3277175) (lf 7305649324896429572116) (lf 1946296333)) (node (lf 92484965266054652776169490) (lf 7895981168451274506268) (lf 1099005860212703320) (lf 92484965266054652776169490)) (node (lf 121510733439131) (lf 113255335444532) (lf 121510733439131) (lf 121510733439131)) (node (lf 113038991888536552793096246) (lf 1044940128319766570) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1237139) (lf 123158389325864) (lf 882798996459175972) (lf 1237139)) (node (lf 8254873643) (lf 783720896249823272) (lf 8254873643) (lf 8254873643)) (node (lf 876647) (lf 131948912214080) (lf 876647) (lf 876647)) (node (lf 1153060609606975724) (lf 1044957722653294666) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1826971) (lf 10939433024) (lf 1062957275339915302) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 123151745450024) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807456308923179341512744) (lf 860278797419986952) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457297) (lf 738665111585325064) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3277139) (lf 801731996492808204) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 79169132593168) (lf 1062958376864809030) (lf 6862972516324592599178)) (node (lf 64327403610195) (lf 95661807009838) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248952557) (lf 860288694903832612) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706439) (lf 13086752803) (lf 882803393432010772) (lf 13892706439)) (node (lf 7852171315) (lf 981870486713958428) (lf 7852171315) (lf 7852171315)) (node (lf 53332555816989) (lf 1117024657037197364) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926621024345) (lf 1004411580903374904) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 828750302433935496) (lf 1008900885470511148) (lf 828752497295687716) (lf 828750302433935496)) (node (lf 8389091381) (lf 837765192095219752) (lf 8389091381) (lf 8389091381)) (node (lf 1990851) (lf 981897974504865864) (lf 1990851) (lf 1990851)) (node (lf 2105535) (lf 129749620613208) (lf 2105535) (lf 2105535))) (node (node (lf 1843361) (lf 5637734435) (lf 828755795830571050) (lf 1843361)) (node (lf 1477237858288345158) (lf 1135043453861691432) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 16846266603) (lf 1062954524547579912) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 6789203534629336137736) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3342685) (lf 101160975794188) (lf 11208351879)) (node (lf 11611234469) (lf 981863889644355600) (lf 1044956072983199836) (lf 11611234469)) (node (lf 103367511432038939215151126) (lf 837769590141796404) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846332147) (lf 1044940127917113380) (lf 16846332147) (lf 16846332147))) (node (node (lf 1543675923) (lf 783715955829489692) (lf 945863683820109844) (lf 1543675923)) (node (lf 65424767508519) (lf 9297996768450533867548) (lf 65424767508519) (lf 65424767508519)) (node (lf 105181121531399715726983196) (lf 9150666024534118629430) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1153058410315284664) (lf 13154115672) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627475) (lf 5637570595) (lf 9002902910864219226148) (lf 12550627475)) (node (lf 11658900736126092673052) (lf 138546787024936) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 15906676901) (lf 1117012562409111624) (lf 15906676901) (lf 15906676901)) (node (lf 8658067521) (lf 738665108095467528) (lf 8658067521) (lf 8658067521))) (node (node (lf 88255274414894044026257412) (lf 123156241842260) (lf 909834888814346290) (lf 88255274414894044026257412)) (node (lf 8634058124478159274122) (lf 1008900880973856812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 122607492284428) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326251) (lf 8707691939896383438856) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9731907717) (lf 3260777) (lf 1044946171204288524) (lf 9731907717)) (node (lf 96218744414351) (lf 85766202261532) (lf 9003056051943247773766) (lf 96218744414351)) (node (lf 66526426882121) (lf 113254932676660) (lf 66526426882121) (lf 66526426882121)) (node (lf 112434676557187077582389332) (lf 1004418176765280294) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161436819) (lf 963877533110681628) (lf 1062930883168370708) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1134992876326420508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 9298140900131284402234) (lf 1843423) (lf 1843423)) (node (lf 16846119099) (lf 1004418178912763974) (lf 16846119099) (lf 16846119099))) (node (node (lf 990879889489084564) (lf 1008913531129298998) (lf 9003056033251550101540) (lf 990879889489084564)) (node (lf 680003) (lf 117653516058664) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1080987063388209236) (lf 16040911015) (lf 16040911015)) (node (lf 3195139) (lf 6567707497755597504520) (lf 3195139) (lf 3195139))) (node (node (lf 1035927981531652258) (lf 1117015865977405536) (lf 990889780731117618) (lf 1035927981531652258)) (node (lf 13893165199) (lf 9297996777246626889772) (lf 13893165199) (lf 13893165199)) (node (lf 1135037413930598572) (lf 860277698713649172) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3408193) (lf 8707773004689676255240) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 8707809033486695284744) (lf 155653)) (node (lf 22542605918217) (lf 6346382602065745772560) (lf 8707908135768241799218) (lf 22542605918217)) (node (lf 16174932113) (lf 981879282807078956) (lf 16174932113) (lf 16174932113)) (node (lf 7449731119) (lf 801722101760671764) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 3375473) (lf 120952453791756) (lf 2885902347)) (node (lf 16174669969) (lf 1080949679992406044) (lf 8560280153176907939914) (lf 16174669969)) (node (lf 103972048137830297584173128) (lf 131948912050228) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1135043461982863588) (lf 1062972118746890278) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981046450943836164) (lf 94568939094056) (lf 6272640672762163413028) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 1080949679992766492) (lf 35737953558569) (lf 35737953558569)) (node (lf 12987084341976450695256) (lf 5637734464) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8389566557) (lf 1062972120894373958) (lf 8389566557) (lf 8389566557))) (node (node (lf 778273) (lf 927843788759089210) (lf 8707664934791293583398) (lf 778273)) (node (lf 15302435010) (lf 113254932742184) (lf 15302435010) (lf 15302435010)) (node (lf 1908841) (lf 9150593984532266614870) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 8559955857719852957704) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3457357) (lf 1098959680723648524) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 1080943082922639376) (lf 1044936275599753272) (lf 90068884532266470469812234)) (node (lf 63228026183699) (lf 981879282807242796) (lf 63228026183699) (lf 63228026183699)) (node (lf 1657395039200723052) (lf 990873288258060308) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1171471) (lf 3473785) (lf 8707601874500905631764) (lf 1171471)) (node (lf 133603213598867) (lf 9297933718055750565916) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003407855771) (lf 131948912214068) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577880279) (lf 107764958773298) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 837764099630121004) (lf 6789203550022498926628) (lf 14429642899)) (node (lf 855786745484361882) (lf 94562832187432) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 1117010363385823296) (lf 1925349) (lf 1925349)) (node (lf 1056891) (lf 1099000918181838922) (lf 1056891) (lf 1056891))) (node (node (lf 8191210140627507527822) (lf 119857706909760) (lf 8117513239619590307878) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 1080981565829988392) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465828) (lf 107764958429192) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195157) (lf 6789149491433807593480) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 1044926379994693644) (lf 13221798021)) (node (lf 1417261) (lf 819734301314039824) (lf 1044946177378549834) (lf 1417261)) (node (lf 64327672078421) (lf 6863008546213539004462) (lf 64327672078421) (lf 64327672078421)) (node (lf 1974505) (lf 891817740586237988) (lf 1974505) (lf 1974505))) (node (node (lf 18143082815497) (lf 89619861864464) (lf 8117369114535909539860) (lf 18143082815497)) (node (lf 3825639445) (lf 6863008536317934354460) (lf 3825639445) (lf 3825639445)) (node (lf 6241869853) (lf 100061195796534) (lf 6241869853) (lf 6241869853)) (node (lf 113643749955258445145505848) (lf 1099000916973879352) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 101165808386184) (lf 837765199141748782) (lf 891820489365307428) (lf 101165808386184)) (node (lf 4362510365) (lf 100059182432296) (lf 4362510365) (lf 4362510365)) (node (lf 7852597349) (lf 119852807913544) (lf 7852597349) (lf 7852597349)) (node (lf 2023663) (lf 1062972122370768988) (lf 2023663) (lf 2023663))) (node (node (lf 417827) (lf 123156241842248) (lf 1062957275608350762) (lf 417827)) (node (lf 7181295691) (lf 783720897994670124) (lf 7181295691) (lf 7181295691)) (node (lf 16846250187) (lf 105013292728332) (lf 16846250187) (lf 16846250187)) (node (lf 3260709) (lf 801715506368626696) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 115461874925580) (lf 7305658333200028598407)) (node (lf 1433647) (lf 1080943082922999824) (lf 1099008064604766316) (lf 1433647)) (node (lf 135804116066455) (lf 1135007169977434164) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315731) (lf 1099000915631702052) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422773267) (lf 878304192388087836) (lf 1098986071150985236) (lf 3422773267)) (node (lf 101717107957911) (lf 1008892084880932892) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553499295962) (lf 981886979388473402) (lf 138553499295962) (lf 138553499295962)) (node (lf 8389615707) (lf 127556503011423) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 131952334995508) (lf 945846087607533604) (lf 8043618171440365453450)) (node (lf 516143) (lf 1008906378532012072) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1117024657037197384) (lf 1892455) (lf 1892455)) (node (lf 8657969217) (lf 107761266425864) (lf 8657969217) (lf 8657969217))) (node (node (lf 1026915284114751620) (lf 138551552344148) (lf 1062957276145221682) (lf 1026915284114751620)) (node (lf 182526178721866) (lf 819749694476828716) (lf 182526178721866) (lf 182526178721866)) (node (lf 139104396091627) (lf 122608834625548) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522863) (lf 107761267048456) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 1062924286098604040) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 702640712344371216) (lf 909834889216999480) (lf 57727112241161)) (node (lf 16107815056) (lf 927836086473392172) (lf 16107815056) (lf 16107815056)) (node (lf 16175194287) (lf 107764958527508) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 3506545) (lf 1044956066809085964) (lf 11476885643)) (node (lf 131953073684624) (lf 774704901304713244) (lf 1062964968028831826) (lf 131953073684624)) (node (lf 1794139) (lf 5637734452) (lf 1794139) (lf 1794139)) (node (lf 138554908754148) (lf 107764958707754) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10182981059645553156100) (lf 102265520603176) (lf 7748380198661611896868) (lf 10182981059645553156100)) (node (lf 66524816023605) (lf 8265123215508996046876) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450662432) (lf 131948912115776) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139105067245789) (lf 1004418179181199434) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319063) (lf 1080966176089964602) (lf 8707691956389057855526) (lf 1319063)) (node (lf 125357547602052) (lf 123151745351720) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500738601) (lf 13154902111) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326217) (lf 6272631650169745866760) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3408207) (lf 107763145670668) (lf 1089541)) (node (lf 102815948431499) (lf 774698305577123856) (lf 8707908139066776682552) (lf 102815948431499)) (node (lf 102158438020455122562727954) (lf 8265105209906579554348) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194349) (lf 1062972117538930708) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956875) (lf 3391869) (lf 747678907909849108) (lf 9731956875)) (node (lf 1089973376418857106) (lf 783712102706954268) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675162) (lf 1117010363385823284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577650871) (lf 105015306551346) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659209) (lf 107213927022636) (lf 7748434241857140441124) (lf 10134659209)) (node (lf 9224227823600260169882) (lf 981879282806915112) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1117015860944044096) (lf 1925351) (lf 1925351)) (node (lf 1007727) (lf 1044950569250971730) (lf 1007727) (lf 1007727))) (node (node (lf 4362346513) (lf 131952334995520) (lf 1062940778773020710) (lf 4362346513)) (node (lf 1035941177349128326) (lf 1080983764853276712) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880550) (lf 909801897895477256) (lf 136355549880550) (lf 136355549880550)) (node (lf 3326229) (lf 8117315064743311228936) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764803079) (lf 3178841) (lf 93464394285068) (lf 4764803079)) (node (lf 3020251149) (lf 1008885487811166224) (lf 990907379896516690) (lf 3020251149)) (node (lf 12544308438262711230546) (lf 95663149285422) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7852679219) (lf 1004413778584485924) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784712) (lf 107212048072720) (lf 882806691966943252) (lf 1224996691971784712)) (node (lf 64325255864341) (lf 837755296893321244) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389402717) (lf 100061195862070) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456441) (lf 111063829307466) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3959644179) (lf 107214061338670) (lf 990899681167638564) (lf 3959644179)) (node (lf 8389140509) (lf 113254932578344) (lf 8389140509) (lf 8389140509)) (node (lf 7852564517) (lf 138546787287112) (lf 7852564517) (lf 7852564517)) (node (lf 1958079) (lf 1062977070374420584) (lf 1958079) (lf 1958079))) (node (node (lf 1466531) (lf 138551552344136) (lf 990885382684606506) (lf 1466531)) (node (lf 129207314800843) (lf 837764092583641132) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 90166329114636) (lf 1941613) (lf 1941613)) (node (lf 3227943) (lf 882806691161636872) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40134926016521) (lf 3195235) (lf 129755526299660) (lf 40134926016521)) (node (lf 11142328850567594819598) (lf 9150593946049359642640) (lf 8560235114981610897478) (lf 11142328850567594819598)) (node (lf 1108007568553853078) (lf 963872580610506804) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007157) (lf 860288695038050342) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 107212853280796) (lf 9002902902068126203924) (lf 10403094675)) (node (lf 135802102669463) (lf 927827290380369948) (lf 135802102669463) (lf 135802102669463)) (node (lf 138553297944732) (lf 1135009369000771642) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980599019) (lf 129757338959980) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237020685) (lf 138546787147828) (lf 990882084149723172) (lf 51129237020685)) (node (lf 4362543137) (lf 102260219002920) (lf 4362543137) (lf 4362543137)) (node (lf 7986798631) (lf 1135020364117213262) (lf 7986798631) (lf 7986798631)) (node (lf 17249050849) (lf 74772696367112) (lf 17249050849) (lf 17249050849))) (node (node (lf 56628540203047) (lf 1080981571400237142) (lf 9002902918560800620594) (lf 56628540203047)) (node (lf 1695823) (lf 9150404810258172526636) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 127550328659980) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309875) (lf 1098986070345678856) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 9003056017858387312648) (lf 1335429)) (node (lf 57728185999369) (lf 9150287701274697891856) (lf 1044942878038360120) (lf 57728185999369)) (node (lf 1728595) (lf 1080958476085690412) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 909832138022010900) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957195) (lf 3309941) (lf 6567779561946705330196) (lf 1140957195)) (node (lf 1466419) (lf 774704902646890524) (lf 1044956066809086040) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 131948912115764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147447) (lf 1004411579963850794) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 13086818344) (lf 8707610890496253411364) (lf 3691175955)) (node (lf 16644513974) (lf 9150666010240467468316) (lf 16644513974) (lf 16644513974)) (node (lf 843877) (lf 117653516222528) (lf 843877) (lf 843877)) (node (lf 141304224653533) (lf 1004423676739420234) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269911) (lf 113260637044800) (lf 945863685028069414) (lf 1269911)) (node (lf 43435608825863) (lf 1117005965339246632) (lf 43435608825863) (lf 43435608825863)) (node (lf 66527500509225) (lf 1004384089891045384) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375377) (lf 7305649318299359805448) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 1062939679260966924) (lf 1409392645)) (node (lf 129205167055019) (lf 9150359758868735950864) (lf 108864805208134) (lf 129205167055019)) (node (lf 1089990970752647314) (lf 9150593961442522431532) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1974511) (lf 860280998322323492) (lf 1974511) (lf 1974511))) (node (node (lf 11745222795) (lf 3441023) (lf 6567806583544469602324) (lf 11745222795)) (node (lf 64325255864371) (lf 85766739230748) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555817045) (lf 1080987063388209204) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528306077785) (lf 107764958822456) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416458901) (lf 963864889196724268) (lf 9002812838871671652388) (lf 12416458901)) (node (lf 8389140539) (lf 1135001672419213352) (lf 8389140539) (lf 8389140539)) (node (lf 1990891) (lf 1135043453861691456) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 120952655151192) (lf 2105591) (lf 2105591))) (node (node (lf 10805813393) (lf 138549404860480) (lf 9003056034351061729318) (lf 10805813393)) (node (lf 48933166964745) (lf 1135030259721961512) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742763) (lf 122604674023432) (lf 7315742763) (lf 7315742763)) (node (lf 3359007) (lf 6789167505832317108232) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 1044932977064558604) (lf 10134560903)) (node (lf 7315234853) (lf 927820693310603280) (lf 127556503011416) (lf 7315234853)) (node (lf 1761367) (lf 1008901980485746734) (lf 1761367) (lf 1761367)) (node (lf 8255332403) (lf 105014367027236) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187977) (lf 1134996725959720976) (lf 9002839851673342902292) (lf 1187977)) (node (lf 64324987297813) (lf 8264979100320919928860) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820701) (lf 1116992771199762486) (lf 6241820701) (lf 6241820701)) (node (lf 141303956185273) (lf 115461875032146) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361547) (lf 10939269172) (lf 891802892078989348) (lf 10537361547)) (node (lf 8388976669) (lf 123151745187880) (lf 8388976669) (lf 8388976669)) (node (lf 15638241445) (lf 1117010363385823304) (lf 15638241445) (lf 15638241445)) (node (lf 8658067577) (lf 1099008059235991647) (lf 8658067577) (lf 8658067577))) (node (node (lf 88255274414894044227608610) (lf 117658683621460) (lf 882806693980209202) (lf 88255274414894044227608610)) (node (lf 981897982089117834) (lf 94563637559340) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68726792478765) (lf 105014769303564) (lf 68726792478765) (lf 68726792478765)) (node (lf 3244331) (lf 828737104132898824) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205152082650513412) (lf 3342691) (lf 1044943972181000204) (lf 9740205152082650513412)) (node (lf 11745419407) (lf 85765396955164) (lf 1098987168514900038) (lf 11745419407)) (node (lf 66526426882133) (lf 1116994970222805044) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528305913909) (lf 122608701194278) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 89620667334684) (lf 9002920916466635718676) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1008892084880998428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 1008908577555513402) (lf 778331) (lf 778331)) (node (lf 16846315707) (lf 909835989198389318) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 107214598111286) (lf 8560280132286187012132) (lf 121506840682645)) (node (lf 1597507) (lf 4832362536) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 1117010363385823316) (lf 15638257863) (lf 15638257863)) (node (lf 1157563659344281824) (lf 1098953083653816328) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 127005875364007) (lf 1008926176385433690) (lf 945853784188928050) (lf 127005875364007)) (node (lf 16040714443) (lf 8043618180232095678508) (lf 16040714443) (lf 16040714443)) (node (lf 9298240007368016167084) (lf 129757338238988) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3277117) (lf 7748542312855034740744) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 107762071797772) (lf 1335431)) (node (lf 1400875) (lf 819734300642836496) (lf 909828285704781880) (lf 1400875)) (node (lf 63228026200147) (lf 7896134299634698403884) (lf 63228026200147) (lf 63228026200147)) (node (lf 62129856946281) (lf 1004418175557320724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3020038157) (lf 3375481) (lf 7453223277486374420500) (lf 3020038157)) (node (lf 92487031319406406334308386) (lf 8043555121041219354652) (lf 1099008059235991640) (lf 92487031319406406334308386)) (node (lf 138003542139083) (lf 1117005965339246644) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130803) (lf 1062972119015325738) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237127) (lf 131952334995496) (lf 7305676355290286866468) (lf 1237127)) (node (lf 102816351084699) (lf 94561490010152) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 136347495596096) (lf 942183) (lf 942183)) (node (lf 1153060609606975708) (lf 1062960575552520266) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237135) (lf 5637693504) (lf 1098986072358944806) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 131948912214056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 1004393985495842824) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490065) (lf 8117306057544056471560) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074084997) (lf 3293523) (lf 828753594659684364) (lf 11074084997)) (node (lf 8633913991695816810658) (lf 79169669464080) (lf 1098987173883838534) (lf 8633913991695816810658)) (node (lf 48933972369429) (lf 95662343880750) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248952557) (lf 1004403882979688484) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892968591) (lf 734172510832263184) (lf 7305712375291212873748) (lf 13892968591)) (node (lf 29140480991253) (lf 1008892084880834588) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869909) (lf 1135039055815114804) (lf 6241869909) (lf 6241869909)) (node (lf 66527500640313) (lf 105015709204536) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 87970997764232) (lf 1080958479508570156) (lf 8117396144929766834212) (lf 87970997764232)) (node (lf 3959791645) (lf 95661806960680) (lf 3959791645) (lf 3959791645)) (node (lf 1990819) (lf 1008919572671742024) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 129757338239064) (lf 2056439) (lf 2056439))) (node (node (lf 15100813457) (lf 10939433032) (lf 8707691958588081111082) (lf 15100813457)) (node (lf 1477229061188665352) (lf 783720896652492844) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 15906726091) (lf 1062924286098661384) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 882803392626704392) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 1044936275599491084) (lf 13355835527)) (node (lf 15906218155) (lf 1008885487811231760) (lf 1062970471492714588) (lf 15906218155)) (node (lf 103367511432038939215052822) (lf 100059853537332) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662547) (lf 1062954526426628132) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812111379) (lf 89620667072540) (lf 107762072354836) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 85766739329052) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103322218715) (lf 9298276005921082507318) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121531563521933496) (lf 14966882392) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698111123) (lf 5637693492) (lf 909817290588504100) (lf 14698111123)) (node (lf 1564735) (lf 837769590141796392) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 1135026961187029064) (lf 16443547845) (lf 16443547845)) (node (lf 8658034801) (lf 747672307484426248) (lf 8658034801) (lf 8658034801))) (node (node (lf 125905692565637) (lf 123158389325908) (lf 945863685833375794) (lf 125905692565637)) (node (lf 7315628107) (lf 1080958476085526572) (lf 7315628107) (lf 7315628107)) (node (lf 7584194605) (lf 13154902028) (lf 7584194605) (lf 7584194605)) (node (lf 3359023) (lf 9002839845076273135624) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79174032212100) (lf 3309929) (lf 1062960569982205964) (lf 79174032212100)) (node (lf 131403384971407) (lf 85766739132444) (lf 8117513259410799607882) (lf 131403384971407)) (node (lf 53332287332425) (lf 5637668916) (lf 53332287332425) (lf 53332287332425)) (node (lf 112434528969722038816768052) (lf 105014501244966) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7748434236364146507923) (lf 1008913529384468508) (lf 1098959680724205588) (lf 7748434236364146507923)) (node (lf 1515577) (lf 927827290783072284) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 9298167921729048674362) (lf 1827035) (lf 1827035)) (node (lf 9298289549712696230074) (lf 122608834773062) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 120957017759898) (lf 1080963977066709046) (lf 9003074047650059616292) (lf 120957017759898)) (node (lf 1614019) (lf 123151745286184) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 1117015860944044116) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 6789068426640514777096) (lf 3219847) (lf 3219847))) (node (node (lf 1035923583015338118) (lf 1135030264486920288) (lf 1044932977064869938) (lf 1035923583015338118)) (node (lf 16040714383) (lf 94562832351276) (lf 16040714383) (lf 16040714383)) (node (lf 1135039063399366828) (lf 1004392886789505044) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3440961) (lf 9002920909869565952008) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 9002956938666584981512) (lf 155655)) (node (lf 57727112241189) (lf 702640710196887568) (lf 9003056040948131495986) (lf 57727112241189)) (node (lf 16175079569) (lf 1008900880973955116) (lf 16175079569) (lf 16175079569)) (node (lf 16175194347) (lf 801722103908155412) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 3441009) (lf 127550328864780) (lf 5033517067)) (node (lf 16174653585) (lf 1116978477548240924) (lf 8707908148962381332554) (lf 16174653585)) (node (lf 12691792317210438565960) (lf 136347495432244) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1135043461982863588) (lf 1098983323579875366) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981059645553156114) (lf 3489988643) (lf 6567788577942053109796) (lf 10182981059645553156114)) (node (lf 66524816023607) (lf 1116978477548601372) (lf 66524816023607) (lf 66524816023607)) (node (lf 12986944728738600517664) (lf 117653516124224) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8389501021) (lf 1098987168514957382) (lf 8389501021) (lf 8389501021))) (node (node (lf 221199) (lf 107214866645050) (lf 882806693174902822) (lf 221199)) (node (lf 13222035588) (lf 5637734440) (lf 13222035588) (lf 13222035588)) (node (lf 66527500755017) (lf 9298167939321234718810) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211529) (lf 8707529810309797806088) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3490125) (lf 747687700647411724) (lf 1335443)) (node (lf 102816082665643) (lf 1116971880478474256) (lf 1062950674377670712) (lf 102816082665643)) (node (lf 102158438020456222141603906) (lf 1008900880974118956) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1657395039200723048) (lf 1004423673115541524) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3154255887) (lf 3539321) (lf 9002749779680795328532) (lf 3154255887)) (node (lf 837769598262853778) (lf 783712100559470620) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407790235) (lf 136347495596084) (lf 138003407790235) (lf 138003407790235)) (node (lf 16577880247) (lf 107764085678130) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 94568939257900) (lf 882803394505752612) (lf 12282159239)) (node (lf 1126004372998078634) (lf 927836086473162792) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 1135024762163740736) (lf 1990885) (lf 1990885)) (node (lf 1056887) (lf 115461539430482) (lf 1056887) (lf 1056887))) (node (node (lf 2214830097) (lf 119859854393408) (lf 8560235097389424853030) (lf 2214830097)) (node (lf 127007486173319) (lf 1117010363385823272) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117024664621465828) (lf 107761267105800) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227925) (lf 882796795556839432) (lf 3227925) (lf 3227925)))) (node (node (node (lf 882795696851320965) (lf 3359063) (lf 828755793682972684) (lf 882795696851320965)) (node (lf 3020251173) (lf 9150404794865009737744) (lf 1062960575888064586) (lf 3020251173)) (node (lf 51133264076821) (lf 837765192497971246) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105585) (lf 1004411579561197604) (lf 2105585) (lf 2105585))) (node (node (lf 10035172900632860393480) (lf 107212047908880) (lf 8560090972305744085012) (lf 10035172900632860393480)) (node (lf 7852204085) (lf 819740898383806492) (lf 7852204085) (lf 7852204085)) (node (lf 6510321749) (lf 1080963973643763766) (lf 6510321749) (lf 6510321749)) (node (lf 113643749955257345633878072) (lf 108864806051910) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269787) (lf 837765192699297838) (lf 909834887874822180) (lf 1269787)) (node (lf 8389140533) (lf 102258474123304) (lf 8389140533) (lf 8389140533)) (node (lf 7047258149) (lf 123151745450056) (lf 7047258149) (lf 7047258149)) (node (lf 2023647) (lf 1099000919389798492) (lf 2023647) (lf 2023647))) (node (node (lf 1351843) (lf 123158389325896) (lf 8707755008982864412714) (lf 1351843)) (node (lf 7181393995) (lf 783720898799976492) (lf 7181393995) (lf 7181393995)) (node (lf 16846250155) (lf 81370235961356) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 8117369107938839773192) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3490145) (lf 13154058252) (lf 1122313)) (node (lf 25841409253391) (lf 1134986279256752144) (lf 909835982286176326) (lf 25841409253391)) (node (lf 1108007568553951430) (lf 102258876825652) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315699) (lf 860280998456541222) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 89620667170844) (lf 891794095985967124) (lf 5570453523)) (node (lf 135802102669491) (lf 1080949679992602652) (lf 135802102669491) (lf 135802102669491)) (node (lf 123160135155868) (lf 1008908577555349562) (lf 123160135155868) (lf 123160135155868)) (node (lf 8255332411) (lf 127558315704424) (lf 8255332411) (lf 8255332411))) (node (node (lf 1286173) (lf 136347495333923) (lf 8117513238520078680100) (lf 1286173)) (node (lf 1564859) (lf 1116992771199516712) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 1135043453861691464) (lf 7047274567) (lf 7047274567)) (node (lf 8657838145) (lf 891787497707765768) (lf 8657838145) (lf 8657838145))) (node (node (lf 1368103) (lf 981902379597906006) (lf 1098986073164251186) (lf 1368103)) (node (lf 182525104832524) (lf 819749695013699628) (lf 182525104832524) (lf 182525104832524)) (node (lf 132507057873069) (lf 12818513932) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162419) (lf 990899679288590344) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1098953083654438920) (lf 1106053)) (node (lf 31338833158153) (lf 7895909104260166680592) (lf 945863686236028984) (lf 31338833158153)) (node (lf 131956429406352) (lf 94563637723180) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040943823) (lf 107762072412180) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 3539313) (lf 1062977062656868364) (lf 13624369291)) (node (lf 131953073684624) (lf 6715389547731715719196) (lf 1098993765584666706) (lf 131953073684624)) (node (lf 51133398278219) (lf 117653516124212) (lf 51133398278219) (lf 51133398278219)) (node (lf 138555110105316) (lf 107763548807210) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10537312403) (lf 10939269160) (lf 747687704002871332) (lf 10537312403)) (node (lf 66524279119913) (lf 9298140883638609985564) (lf 66524279119913) (lf 66524279119913)) (node (lf 17248821469) (lf 136347495497792) (lf 17248821469) (lf 17248821469)) (node (lf 139105067180253) (lf 111057050468426) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319055) (lf 1135009371618508858) (lf 9002839861568947552294) (lf 1319055)) (node (lf 1630279) (lf 131948912115752) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 105012487356424) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178765) (lf 6567779555349635563528) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3440975) (lf 891802890870751244) (lf 872488965)) (node (lf 129205167038635) (lf 774698306382430224) (lf 9003056044246666379320) (lf 129205167038635)) (node (lf 1089990970954113218) (lf 9150548925446248644652) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194349) (lf 1099000914557960212) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956871) (lf 3416479) (lf 8560036929110215540756) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 819740897712701468) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 1135024762163740724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9150697582724241866934) (lf 122607492595762) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416376981) (lf 927836092177694764) (lf 801730899531415588) (lf 12416376981)) (node (lf 4362559541) (lf 1008900880973791272) (lf 4362559541) (lf 4362559541)) (node (lf 1990887) (lf 1135030259721961536) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 1062964973599031378) (lf 974959) (lf 974959))) (node (node (lf 6509830161) (lf 131954482479168) (lf 1098969576328855590) (lf 6509830161)) (node (lf 1035945575395639430) (lf 1117012562409111592) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549880548) (lf 1004413776705437704) (lf 136355549880548) (lf 136355549880548)) (node (lf 3375389) (lf 8560036922513145774088) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3277145) (lf 1044928579017981964) (lf 4764852231)) (node (lf 7315234859) (lf 1080943082922835984) (lf 1062964973934575698) (lf 7315234859)) (node (lf 12544200349672429731860) (lf 95663149350958) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7986896979) (lf 945860936114782244) (lf 7986896979) (lf 7986896979))) (node (node (lf 1224996691971768328) (lf 981874338628845584) (lf 828743701202665492) (lf 1224996691971768328)) (node (lf 3557072917) (lf 837755297430192156) (lf 3557072917) (lf 3557072917)) (node (lf 6510321693) (lf 1008906378532159542) (lf 6510321693) (lf 6510321693)) (node (lf 141303956283625) (lf 111063828521034) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107127819) (lf 1135002774548742190) (lf 1044942876696182820) (lf 6107127819)) (node (lf 3557138461) (lf 5637570600) (lf 3557138461) (lf 3557138461)) (node (lf 15906709733) (lf 981902372551442504) (lf 15906709733) (lf 15906709733)) (node (lf 1827007) (lf 1099005865245966440) (lf 1827007) (lf 1827007))) (node (node (lf 1351717) (lf 113262784577614) (lf 1044928579018358826) (lf 1351717)) (node (lf 120410416439435) (lf 94562295382060) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930667) (lf 122606552645644) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309863) (lf 7305739390291907379208) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740061023700435124228) (lf 3228003) (lf 134153572876300) (lf 9740061023700435124228)) (node (lf 11745452199) (lf 9298239956233342550032) (lf 990900775847395398) (lf 11745452199)) (node (lf 9076798001593970114710) (lf 981886979388424244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867123) (lf 1004403883113906214) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013707411) (lf 927831143905607708) (lf 909808494495481876) (lf 12013707411)) (node (lf 100617327796375) (lf 85767544700956) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553499295900) (lf 927843783054786618) (lf 138553499295900) (lf 138553499295900)) (node (lf 16980599003) (lf 134153573490804) (lf 16980599003) (lf 16980599003))) (node (node (lf 6241361933) (lf 138551552344116) (lf 1044925280483475492) (lf 6241361933)) (node (lf 8657575993) (lf 1080966172666970152) (lf 8657575993) (lf 8657575993)) (node (lf 6912794663) (lf 9298239990318203011150) (lf 6912794663) (lf 6912794663)) (node (lf 17249018097) (lf 990866690986311688) (lf 17249018097) (lf 17249018097))) (node (node (lf 88859811084653856798556166) (lf 1117010368419266646) (lf 909824987169898546) (lf 88859811084653856798556166)) (node (lf 12322920488879339945998) (lf 837764092986343468) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091565) (lf 127550328922124) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424567) (lf 7748524298456525225992) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 9003074032256896827400) (lf 1597573)) (node (lf 10920940888539839889416) (lf 9297861653864642740240) (lf 1062957276547874872) (lf 10920940888539839889416)) (node (lf 50033618231379) (lf 1116987273641525292) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 909808494965243924) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946263563) (lf 3342709) (lf 6789140490831622602772) (lf 1946263563)) (node (lf 32439284441139) (lf 7600833263271384809500) (lf 1098999263142838360) (lf 32439284441139)) (node (lf 121510733439179) (lf 136347495497780) (lf 121510733439179) (lf 121510733439179)) (node (lf 7986896951) (lf 909832139498405930) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838659603) (lf 117660831105064) (lf 9002758795676143108132) (lf 5838659603)) (node (lf 1531963) (lf 9298239962830412316700) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 119852807913536) (lf 876645) (lf 876645)) (node (lf 139104664527069) (lf 1044946177043005514) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269903) (lf 113262784528448) (lf 107763280314406) (lf 1269903)) (node (lf 56630687899719) (lf 117653516222504) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807751488355205487820872) (lf 860277697908342792) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408145) (lf 7453223270889304653832) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483134469) (lf 3162451) (lf 1098968476816801804) (lf 2483134469)) (node (lf 129204361715851) (lf 783705505637187600) (lf 990900782826750022) (lf 129204361715851)) (node (lf 8929206034056095482002) (lf 819750793317351470) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175177961) (lf 860285396368900132) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892706443) (lf 3473791) (lf 9002776801278559600660) (lf 13892706443)) (node (lf 3557187621) (lf 85767544537116) (lf 3557187621) (lf 3557187621)) (node (lf 6510321755) (lf 1117015860944044084) (lf 6510321755) (lf 6510321755)) (node (lf 66528306077753) (lf 107764488331320) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416360585) (lf 963877534184423468) (lf 882806693040685092) (lf 12416360585)) (node (lf 3959857197) (lf 95661001654312) (lf 3959857197) (lf 3959857197)) (node (lf 1925315) (lf 113255335444552) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 127556167467096) (lf 2105583) (lf 2105583))) (node (node (lf 15100813469) (lf 138551552344128) (lf 882803394908405802) (lf 15100813469)) (node (lf 57729259986953) (lf 1117024657037197352) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 990866691188293640) (lf 7181262891) (lf 7181262891)) (node (lf 3408159) (lf 882798994580127752) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3473755) (lf 1098976173398310924) (lf 11208302727)) (node (lf 59926403915789) (lf 79170474934288) (lf 129755526299736) (lf 59926403915789)) (node (lf 48934106587207) (lf 1080959575597416494) (lf 48934106587207) (lf 48934106587207)) (node (lf 7718199347) (lf 122606553071652) (lf 7718199347) (lf 7718199347))) (node (node (lf 1319057) (lf 89620666974236) (lf 891820488291565588) (lf 1319057)) (node (lf 1499191) (lf 8855274910680699322396) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 9150548930943806783542) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284712) (lf 122609640964178) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12550643867) (lf 13086752820) (lf 8560181053094384680996) (lf 12550643867)) (node (lf 11658900736126495391788) (lf 131948911951912) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 16443613413) (lf 1135024762163740744) (lf 16443613413) (lf 16443613413)) (node (lf 8658067569) (lf 1099008066416705644) (lf 8658067569) (lf 8658067569))) (node (node (lf 88255274378863047984037892) (lf 117660831105108) (lf 9002839868166017318962) (lf 88255274378863047984037892)) (node (lf 1053955576127045770) (lf 963864884029063212) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194661) (lf 122606955347980) (lf 7584194661) (lf 7584194661)) (node (lf 3260715) (lf 8117396129536604045320) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740205152083120300036) (lf 3178857) (lf 1062958370958917644) (lf 9740205152083120300036)) (node (lf 16040452263) (lf 819740897712603164) (lf 8560280150977884684358) (lf 16040452263)) (node (lf 53332287348809) (lf 1135009369000722484) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329300565) (lf 1004411579695415334) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013756563) (lf 85767544659996) (lf 945837291514511380) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1080949679992668188) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 1080966172667183162) (lf 778327) (lf 778327)) (node (lf 16846250203) (lf 1004413780866187334) (lf 16846250203) (lf 16846250203))) (node (node (lf 87971467575444) (lf 963877534855512118) (lf 9003001990056021557284) (lf 87971467575444)) (node (lf 581699) (lf 113254932676648) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 1008926169741606996) (lf 15638257831) (lf 15638257831)) (node (lf 3162371) (lf 6051198663690790535176) (lf 3162371) (lf 3162371))) (node (node (lf 127005338427527) (lf 1080983770423492698) (lf 8560235103986494619698) (lf 127005338427527)) (node (lf 13893197967) (lf 8264979109117012951084) (lf 13893197967) (lf 13893197967)) (node (lf 1080994218402152620) (lf 134148203995148) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3350935) (lf 909801897425715208) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 81369766199308) (lf 1597575)) (node (lf 32438747504683) (lf 79169132494864) (lf 945857082723811384) (lf 32438747504683)) (node (lf 50033483997203) (lf 8043708252224643252268) (lf 50033483997203) (lf 50033483997203)) (node (lf 70926084186217) (lf 105013293285396) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1946263557) (lf 3408249) (lf 7748371182666264117268) (lf 1946263557)) (node (lf 92487031301390908245950482) (lf 8264916049926136627228) (lf 8707908158857985982556) (lf 92487031301390908245950482)) (node (lf 121510733373595) (lf 117653516222516) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130791) (lf 860288695843356722) (lf 16712130791) (lf 16712130791))) (node (node (lf 1499287) (lf 138549404860456) (lf 765702102512386084) (lf 1499287)) (node (lf 138001260109995) (lf 819749693805658152) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 138546787287104) (lf 942187) (lf 942187)) (node (lf 1153060609606910172) (lf 1062960569982378058) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1564823) (lf 13086916672) (lf 8117459196424061763622) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 136347495596072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205353373736) (lf 860280996443275272) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522833) (lf 8560027915313891016712) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3342675) (lf 107763279904780) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 79170474770448) (lf 945866985576218698) (lf 8633859947400709554314)) (node (lf 64327672045651) (lf 95663149187118) (lf 64327672045651) (lf 64327672045651)) (node (lf 1974509) (lf 107764958658596) (lf 1974509) (lf 1974509))) (node (node (lf 7600842263877932630150) (lf 89619861667856) (lf 7453286327881157722132) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 1080949679992504348) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605909) (lf 1135043453861691444) (lf 68725718605909) (lf 68725718605909)) (node (lf 113643749955258445950943320) (lf 1044940129259290680) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 101165808402580) (lf 1116987276527599660) (lf 8560118002699601379364) (lf 101165808402580)) (node (lf 8389091373) (lf 95662343831592) (lf 8389091373) (lf 8389091373)) (node (lf 8929278100447367282850) (lf 1117005965339246664) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056431) (lf 134153237332056) (lf 2056431) (lf 2056431))) (node (node (lf 303139) (lf 13086916680) (lf 891820489767960618) (lf 303139)) (node (lf 1477237858288345096) (lf 6715398563727063498796) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 15906726059) (lf 1062972116733624328) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 7305712368694143107080) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 1062950674377408524) (lf 11208417415)) (node (lf 130303739125925) (lf 1134986279256653840) (lf 1098999268511744092) (lf 130303739125925)) (node (lf 135804116164807) (lf 100061195714612) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 1062939679261450276) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 85766403686428) (lf 990899680093896724) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 85767544635420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 102259413745722) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315186360) (lf 120959433171036) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550627467) (lf 13086916660) (lf 8560199067492894195748) (lf 12550627467)) (node (lf 532543) (lf 100059853537320) (lf 532543) (lf 532543)) (node (lf 16443547813) (lf 1080987063388209224) (lf 16443547813) (lf 16443547813)) (node (lf 8658034785) (lf 765686706262343688) (lf 8658034785) (lf 8658034785))) (node (node (lf 94569074278532) (lf 131952334995540) (lf 107764085620786) (lf 94569074278532)) (node (lf 6241738765) (lf 1116987273641361452) (lf 6241738765) (lf 6241738765)) (node (lf 8389501029) (lf 13154115596) (lf 8389501029) (lf 8389501029)) (node (lf 3440943) (lf 891820487486259208) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1138699) (lf 3244397) (lf 990907372917112844) (lf 1138699)) (node (lf 8781505959233624260750) (lf 85767544438812) (lf 8707809069770579001418) (lf 8781505959233624260750)) (node (lf 66526963769429) (lf 117653516058676) (lf 66526963769429) (lf 66526963769429)) (node (lf 112434676543674628493180980) (lf 122606687289382) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1220629) (lf 1080953531236483100) (lf 8707908119275567382548) (lf 1220629)) (node (lf 35737953558581) (lf 963856087936303132) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827031) (lf 9298239979323086733370) (lf 1827031) (lf 1827031)) (node (lf 2072701) (lf 990900776048754758) (lf 2072701) (lf 2072701))) (node (node (lf 120956816408724) (lf 102265520652346) (lf 882798996593393702) (lf 120956816408724)) (node (lf 1630403) (lf 131948912050216) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 1135030259721961556) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 882786899952041992) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981061849222) (lf 1135039058432458864) (lf 1098976173398622258) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 927836086473326636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 860278798225293332) (lf 1957999) (lf 1957999)) (node (lf 3473729) (lf 945830694444744712) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155659) (lf 3211591) (lf 990866690986934280) (lf 155659)) (node (lf 31338833174537) (lf 702640711002193936) (lf 9003074055346641010738) (lf 31338833174537)) (node (lf 16107962574) (lf 1116987273641459756) (lf 16107962574) (lf 16107962574)) (node (lf 16175194343) (lf 1004400583371014164) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 3457393) (lf 129749620555788) (lf 11476787339)) (node (lf 11678351504) (lf 1134992876326158364) (lf 9003056054142271029322) (lf 11678351504)) (node (lf 12691900407449987498056) (lf 138546787123252) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 138555110105330) (lf 1098969576328912934) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10182981059645083369476) (lf 10939170856) (lf 6789149506826970382372) (lf 10182981059645083369476)) (node (lf 66524279136297) (lf 1134992876326518812) (lf 66524279136297) (lf 66524279136297)) (node (lf 106390194929471084095537184) (lf 119852807815232) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672658419804) (lf 1099000917913403462) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86441664369572614215221262) (lf 963877535123947578) (lf 828753596807315494) (lf 86441664369572614215221262)) (node (lf 125357547602052) (lf 117653516124200) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500754985) (lf 9150666047623862812768) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227913) (lf 9002677715489687502856) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3539277) (lf 765702099425329164) (lf 1597587)) (node (lf 96218878664843) (lf 774698304234946576) (lf 1098979471933505592) (lf 96218878664843)) (node (lf 102157552558725185994768402) (lf 1116987273641623596) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657395039200706664) (lf 1062954525352886292) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301739535) (lf 3187075) (lf 6567788569145960087572) (lf 5301739535)) (node (lf 1089973376620322978) (lf 6862972507520915324956) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675210) (lf 138546787287092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781975) (lf 122608701292594) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 107213926957100) (lf 7305712384087305895972) (lf 14429642887)) (node (lf 1126004372998078618) (lf 94563637493800) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 1008926169741606976) (lf 1876163) (lf 1876163)) (node (lf 1056879) (lf 115455096979538) (lf 1056879) (lf 1056879))) (node (node (lf 4362346525) (lf 123156241842240) (lf 990883183661350950) (lf 4362346525)) (node (lf 1035945575865442498) (lf 1135024762163740712) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131957033582820) (lf 122608700948488) (lf 131957033582820) (lf 131957033582820)) (node (lf 3277077) (lf 7748380183268449107976) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3408215) (lf 107763548373004) (lf 1105927)) (node (lf 24741897609229) (lf 79169669562384) (lf 1098989372907094090) (lf 24741897609229)) (node (lf 64327403610133) (lf 837765193840148526) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 909832139095752740) (lf 1990771) (lf 1990771))) (node (node (lf 1224988445433233416) (lf 89619861930000) (lf 8707664924895688933396) (lf 1224988445433233416)) (node (lf 31339638464533) (lf 819740899725983772) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057749) (lf 1116992771199598646) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775554793) (lf 108864805265478) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 95668450885678) (lf 945863684893851684) (lf 3959660571)) (node (lf 4362444829) (lf 4295393320) (lf 4362444829) (lf 4362444829)) (node (lf 7852630117) (lf 131948912214088) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 1062977068226936936) (lf 2023615) (lf 2023615))) (node (node (lf 1368227) (lf 131954482479176) (lf 8560199070791429079082) (lf 1368227)) (node (lf 58829174300683) (lf 8264925065921484406828) (lf 58829174300683) (lf 58829174300683)) (node (lf 15772246187) (lf 122605478772748) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 8560090965708674318344) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40133315338247) (lf 3514795) (lf 120959433146380) (lf 40133315338247)) (node (lf 61026049810471) (lf 8043744265628499492880) (lf 8707773038774536716358) (lf 61026049810471)) (node (lf 999917328870719638) (lf 102259413696564) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16309182643) (lf 860285396503117862) (lf 16309182643) (lf 16309182643))) (node (node (lf 82814444134824463330082835) (lf 107212853215260) (lf 8560181044298291658772) (lf 82814444134824463330082835)) (node (lf 101717107859607) (lf 1116978477548437532) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520860) (lf 1080966172667019322) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8255135803) (lf 129755526979692) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143888187405) (lf 136347495456820) (lf 8560235096289913225252) (lf 18143888187405)) (node (lf 1564855) (lf 102258876825640) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 981897974504915022) (lf 7047274535) (lf 7047274535)) (node (lf 17249050873) (lf 909801896485683208) (lf 17249050873) (lf 17249050873))) (node (node (lf 30239724216359) (lf 1008923975214694486) (lf 891810588660383794) (lf 30239724216359)) (node (lf 1495254456089526284) (lf 819749695819005996) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 139104127639725) (lf 6376062988) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227955) (lf 1044942874817134600) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 8560280116893024223240) (lf 1138821)) (node (lf 57728185999397) (lf 8264843985735028801552) (lf 107764488273976) (lf 57728185999397)) (node (lf 131956429406352) (lf 963864884029227052) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040943791) (lf 122608701046804) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 3178869) (lf 1099005860212703244) (lf 13624500363)) (node (lf 16107552912) (lf 6862963500321660567580) (lf 8560280157574954451026) (lf 16107552912)) (node (lf 104576584825608357357961290) (lf 119852807815220) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023543) (lf 122608701227050) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 13086752808) (lf 8117315080136474017828) (lf 10537312389)) (node (lf 66524816023593) (lf 9150593952646429409308) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101304993) (lf 138546787188800) (lf 15101304993) (lf 15101304993)) (node (lf 141304224719085) (lf 122609103208522) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564833) (lf 10939334720) (lf 891820489499525158) (lf 1564833)) (node (lf 47834058006599) (lf 136347495497768) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 74773166129160) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244301) (lf 6789140484234552836104) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 90165859352588) (lf 1409359877)) (node (lf 129204227498123) (lf 7895981161854204739600) (lf 9003074058645175894072) (lf 129204227498123)) (node (lf 981902380672499858) (lf 9298122878036193493036) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194345) (lf 860278799299035172) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745239183) (lf 3359103) (lf 8707610881700160389140) (lf 11745239183)) (node (lf 3825639475) (lf 837755296490618908) (lf 3825639475) (lf 3825639475)) (node (lf 9224371956382669815962) (lf 1008926169741606964) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2039929) (lf 1062954527366152242) (lf 2039929) (lf 2039929))) (node (node (lf 12416376969) (lf 94568939421740) (lf 8117369123332002562084) (lf 12416376969)) (node (lf 4362559533) (lf 1080958476085461032) (lf 4362559533) (lf 4362559533)) (node (lf 1892547) (lf 1117024657037197376) (lf 1892547) (lf 1892547)) (node (lf 115457138689183988937637950) (lf 1062972121699680338) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6510092321) (lf 136350381572160) (lf 8560280133385698639910) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 1080987063388209192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 945830694914506760) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 8707610875103090622472) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3293529) (lf 1062942977795899404) (lf 4765048839)) (node (lf 59926403964941) (lf 1116971880478670864) (lf 1098993770953605202) (lf 59926403964941)) (node (lf 102762974726248130400632852) (lf 1008901980485648430) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896947) (lf 945846088077295652) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956873) (lf 1080953530431176720) (lf 8560117993903508357140) (lf 9731956873)) (node (lf 7852171301) (lf 837755298235498524) (lf 7852171301) (lf 7852171301)) (node (lf 68725987057693) (lf 1080963973643829302) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956283577) (lf 122609104093258) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107389979) (lf 100066497314868) (lf 1062957275205697572) (lf 6107389979)) (node (lf 8389042221) (lf 117653515960360) (lf 8389042221) (lf 8389042221)) (node (lf 16443580645) (lf 1008923970718318664) (lf 16443580645) (lf 16443580645)) (node (lf 9445859000902036996286) (lf 1099005860212703327) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 29140078370853) (lf 1080977173353726030) (lf 1062942977796276266) (lf 29140078370853)) (node (lf 129206509461643) (lf 94562832252972) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584194667) (lf 105014500835340) (lf 7584194667) (lf 7584194667)) (node (lf 3424553) (lf 7453313342881852227592) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740205138888510980100) (lf 3260771) (lf 108857557303308) (lf 9740205138888510980100)) (node (lf 11745452175) (lf 774704900767809564) (lf 1044943972181147718) (lf 11745452175)) (node (lf 53332287348821) (lf 1008908577555300404) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727597867093) (lf 107764958674982) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161191059) (lf 927848736091652124) (lf 8560199058696801173524) (lf 14161191059)) (node (lf 135801968320663) (lf 963856087936204828) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 1008908577555415098) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 134153572876383) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 837769597188259894) (lf 1062939679261392932) (lf 85837127537679366701088780)) (node (lf 8657575969) (lf 1116994970222805032) (lf 8657575969) (lf 8657575969)) (node (lf 16040927463) (lf 981902372551442516) (lf 16040927463) (lf 16040927463)) (node (lf 17249018081) (lf 1044909887320064008) (lf 17249018081) (lf 17249018081))) (node (node (lf 88859811120682653817520134) (lf 1135024766928781398) (lf 8560199075189475590194) (lf 88859811120682653817520134)) (node (lf 12322920488879339913230) (lf 837764093523214380) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127590573) (lf 127558314950668) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506487) (lf 8707754990291166740488) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3539273) (lf 738671705165299724) (lf 1138823)) (node (lf 10920940896786378440712) (lf 774698303698042896) (lf 1098986073566904376) (lf 10920940896786378440712)) (node (lf 63227757764691) (lf 1135001672419442732) (lf 63227757764691) (lf 63227757764691)) (node (lf 8855513644349823500462) (lf 1004413777510744084) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140957189) (lf 3252619) (lf 882795696850501652) (lf 1140957189)) (node (lf 32439284424723) (lf 774704903452196892) (lf 1062977062656868440) (lf 32439284424723)) (node (lf 138003542139091) (lf 138546787188788) (lf 138003542139091) (lf 138003542139091)) (node (lf 7986667575) (lf 105014769680426) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 119857706909736) (lf 6789167521225479897124) (lf 5838921751)) (node (lf 3959840811) (lf 9298275991627431346204) (lf 3959840811) (lf 3959840811)) (node (lf 942181) (lf 123151745450048) (lf 942181) (lf 942181)) (node (lf 9445872513900345131228) (lf 1044946171204460618) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564827) (lf 5637668899) (lf 1044942876830400550) (lf 1564827)) (node (lf 47833655336967) (lf 119852807913512) (lf 47833655336967) (lf 47833655336967)) (node (lf 108807751488355205487820840) (lf 1004392885984198664) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440913) (lf 7748371176069194350600) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 765703198936973324) (lf 2483200005)) (node (lf 129205167022219) (lf 837748699420852240) (lf 1044943978355294278) (lf 129205167022219)) (node (lf 51133264076883) (lf 837765192095268910) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175177961) (lf 1004400584444756004) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745222791) (lf 3506559) (lf 6789203541226405904404) (lf 11745222791)) (node (lf 3557187605) (lf 963856087936040988) (lf 3557187605) (lf 3557187605)) (node (lf 68725987057755) (lf 1135030259721961524) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528305946681) (lf 122608701341752) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12416458889) (lf 981879287706239020) (lf 7453313358275015016484) (lf 12416458889)) (node (lf 3959857181) (lf 819750793317302312) (lf 3959857181) (lf 3959857181)) (node (lf 1925283) (lf 963883575726948424) (lf 1925283) (lf 1925283)) (node (lf 2105567) (lf 129755190755416) (lf 2105567) (lf 2105567))) (node (node (lf 1319057) (lf 113262784528456) (lf 882806693443338282) (lf 1319057)) (node (lf 57730333745161) (lf 1135039055815114792) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 1044940126038065160) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 8707628889501600137224) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 107764488011788) (lf 13355786375)) (node (lf 7315234829) (lf 963849490866438160) (lf 134153572876376) (lf 7315234829)) (node (lf 48934106488855) (lf 1116988373153251374) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896691) (lf 990882084351082532) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 774708756574732316) (lf 909834886801080340) (lf 1204243)) (node (lf 31339772796967) (lf 9150422815860589019164) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369885) (lf 9150593966940080570422) (lf 8389369885) (lf 8389369885)) (node (lf 9445854497302812360888) (lf 13154902104) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698127515) (lf 13086818356) (lf 8707755005684329529380) (lf 14698127515)) (node (lf 11658900732827557789724) (lf 136347495333928) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 15906676933) (lf 1008926169741606984) (lf 15906676933) (lf 15906676933)) (node (lf 8658067553) (lf 666607512983797768) (lf 8658067553) (lf 8658067553))) (node (node (lf 88255274414891845003001860) (lf 119859854393428) (lf 891820490304831538) (lf 88255274414891845003001860)) (node (lf 1053962173196812426) (lf 981879282806980652) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389533805) (lf 105015306240012) (lf 8389533805) (lf 8389533805)) (node (lf 3309867) (lf 8560117987306438590472) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9731907719) (lf 3211625) (lf 111056580591628) (lf 9731907719)) (node (lf 16040452239) (lf 837755296490520604) (lf 8707908146763358076998) (lf 16040452239)) (node (lf 66526963769431) (lf 4832362548) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329169461) (lf 945860936248999974) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161240211) (lf 107212853379100) (lf 1044916484390453268) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1116978477548503068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 1135009369000935482) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 945864779774967878) (lf 16846250171) (lf 16846250171))) (node (node (lf 990879889489084564) (lf 1008906383028650038) (lf 8707908128071660404772) (lf 990879889489084564)) (node (lf 614467) (lf 5637668904) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1117012562409111636) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 6124985639985762959368) (lf 3187075) (lf 3187075))) (node (node (lf 819750800901554310) (lf 1117012567442522202) (lf 9002956961756329164850) (lf 819750800901554310)) (node (lf 16040714439) (lf 9150422824656682041388) (lf 16040714439) (lf 16040714439)) (node (lf 1135039063399415980) (lf 134155384815628) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3375425) (lf 8560199052099731406856) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1044916484389896204) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 79169669365776) (lf 8117513249515194957880) (lf 90067113590792198824411146)) (node (lf 63228026216531) (lf 8265069181109560524844) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323242088) (lf 81370236518420) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3020136461) (lf 3424633) (lf 738671708655091732) (lf 3020136461)) (node (lf 92487031319405306755432466) (lf 8855211860285916020764) (lf 9003074085033454960744) (lf 92487031319405306755432466)) (node (lf 138003542139035) (lf 119852807913524) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130775) (lf 1004403883919212594) (lf 16712130775) (lf 16712130775))) (node (node (lf 1761431) (lf 94568939159596) (lf 8560054952304818077732) (lf 1761431)) (node (lf 138001260109979) (lf 837764092583575592) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 1008923970718318656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703836) (lf 1062972121162809418) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1826967) (lf 117658683621440) (lf 8707773021182350671910) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 138546787287080) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803303) (lf 1004400582565707784) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391763) (lf 8707601867903835865096) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11074183301) (lf 3375445) (lf 909818389160312844) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 1116971880478572560) (lf 111063828463690) (lf 8633913990596238000266)) (node (lf 51132995624981) (lf 1116988373152989230) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248952553) (lf 107763146154020) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187857) (lf 774708755769425936) (lf 7748434233061047418900) (lf 1187857)) (node (lf 64324987412501) (lf 1116978477548339228) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398294557) (lf 837769590544482358) (lf 51133398294557) (lf 51133398294557)) (node (lf 113643749955258445950812216) (lf 1062972119954849848) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 101165137297544) (lf 1135001675037114412) (lf 8707691955289546227748) (lf 101165137297544)) (node (lf 8389091357) (lf 95663149137960) (lf 8389091357) (lf 8389091357)) (node (lf 1876069) (lf 1135020364117164104) (lf 1876069) (lf 1876069)) (node (lf 2056415) (lf 1044956066809110620) (lf 2056415) (lf 2056415))) (node (node (lf 319523) (lf 117660831105096) (lf 909834888277475370) (lf 319523)) (node (lf 1663051) (lf 6862972516317008347180) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1098953083654496264) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 7453286321284087955464) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 108864805060620) (lf 13355901063)) (node (lf 15906218149) (lf 927820693713305616) (lf 1062977068562481256) (lf 15906218149)) (node (lf 118211661586583) (lf 1080963973643681844) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 1062972118612672548) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 819744752848519196) (lf 1044942875622440980) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 963856087936139292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 102260219052090) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058410180968632) (lf 122610312052828) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14698111115) (lf 117660831105076) (lf 8707773020082839044132) (lf 14698111115)) (node (lf 516155) (lf 100060390408232) (lf 516155) (lf 516155)) (node (lf 15369543845) (lf 1117015860944044104) (lf 15369543845) (lf 15369543845)) (node (lf 8658034753) (lf 801715503818178568) (lf 8658034753) (lf 8658034753))) (node (node (lf 125355869642914) (lf 131954482479188) (lf 990899682107162674) (lf 125355869642914)) (node (lf 7315480589) (lf 1135001672419278892) (lf 7315480589) (lf 7315480589)) (node (lf 8389500973) (lf 14966882316) (lf 8389500973) (lf 8389500973)) (node (lf 3457327) (lf 909834885995773960) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2885787659) (lf 3342701) (lf 1044950569250865164) (lf 2885787659)) (node (lf 11745468561) (lf 963856087935942684) (lf 1044946171204403274) (lf 11745468561)) (node (lf 66526426865737) (lf 119852807749684) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104933028083) (lf 1044940128051331110) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46732801187861) (lf 1116982328255512604) (lf 9003056024455457079316) (lf 46732801187861)) (node (lf 31339772813353) (lf 981870486714220572) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827023) (lf 9298276008120105762874) (lf 1827023) (lf 1827023)) (node (lf 68727329366109) (lf 1062958376529264710) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120957017759892) (lf 107214866481210) (lf 8560054953404329705510) (lf 120957017759892)) (node (lf 1663171) (lf 136347495432232) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1117024657037197396) (lf 15503777959) (lf 15503777959)) (node (lf 3293443) (lf 7748299118475156291592) (lf 3293443) (lf 3293443))) (node (node (lf 8486322024707295297670) (lf 1135043458626453624) (lf 8560280139982768406578) (lf 8486322024707295297670)) (node (lf 16175079631) (lf 94563637657644) (lf 16175079631) (lf 16175079631)) (node (lf 7584211023) (lf 1004393986301149204) (lf 7584211023) (lf 7584211023)) (node (lf 3506497) (lf 8117513223126915891208) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p34659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fde9d48c0706622fda9e2c4f903721dac288432786ca0c9a9e1c189032604e29e0c1b90a214efe2d9807f0a3e088443987d98fea1f621c5c04307154ef60d8819302f14eee0778432a7734ec49da53b7a28e10dc8a453b580aa07f29d9c4fb09fa10b29d8c57d0af21d3a9d7c22506490a760e1829ca75b10ec7f153ab836204e29d4c33b068e33a29d3c38101de10c29d2c6ef064d4cb63b4932ca7470e0421853a18aca012c9cfc59b273b01cc43d878990b61e22955c7470e8a4aaa9cdc11d05ed4bbe0e3857503f11f6e97787daa7330294135432986ca0ca29cbc3650dde0ca29cac15502f54e4e2e3808f047d4e46270841083c707142ae81e2a71f070403f821ea71b184c307853ca717070403f8222a713494c1da923287b7419c83583db20c14e1e39d87310db94e1608f8468a7070f7492d53818312064c09d537f86ca196432e8324a6fb07040428222a6f706240c98140a6f3157c02181e0a6ef037c01b82d308824c0c9bad2fd020d1ea642d87a8a6e71904318874e8f571fd43d54ce380864b3a436c52b0a5a1bea3e9c57f19c51e662a6857526911a563a0873d03ea09f2089c1ad0ec213c43008363014a0c5442e8863116222243d987db115e1e64443937104d6032406586230c4a086c2b3804900fe00b42d9854104461f5c3e9885b112e1dfc43687cb0016147c0f781130d2a061c39781450dc20ca29b8c60106c60294134536f89e21d84284536d8a9216cc0e0807f265208843e887bca6d7192c22380dd020e0a749b4c7e50f414d9e9a487670e9d4d961be84ff09fa0eba9b1c6cb0da61d3a9b0c447020d4d7e13e808901760f523f2c8a70fc94d760e2803f03c14d6e9ad820d040e44229add185040644d20c5c18b0a961524931418ba29e151c8a841438a7a19fc2f8413f827e062c0a1535981f210d216ec36105b94cbe1ae932e83f7071c030827503f54d5e1708ce2a6ab055c0a983d2a6a71fdc9a8c8b10fb54d3e278850902de217c3d7c8ad0f5d4d3608f8140a6974bbc41453498dd61ba429e5347838e07ea671c1c719c54d162a786d10b494d0e247849107be061406453418dda137c38e533f8292124a99ec6010c494cee30081e704d54ce63b3874f0dd2170c29e53378a9a16ec2fa533589e206bc997850926671ffc432c86710c94cc61b08303265f06bc1b8532d8c0a1d3a995c4fb06ca1be43a7438780820e1a991c66701f20aa20bfc6570a7a1a74344417d82fa06240bf531b8a8a075a98cc56d009e0e7a98ac1b702814c4610181d5261b01c4454c7bf0f0b22a43c251b9859e094c0ec4385870a488c2a8920e900b4c3489c4777809601ca1c2c3851fa620149078557244a1ddc90d83df20b11b7e377874e8db71b7c39986da900b00c49914777a372149c291877706ea48641f883d48eef46e41c28fd30a7e149c291920f0abe155c89c922504220f543bb930d03a91dde3de8777100a4c641f883b5243146e68dc920ea61f08440ea51b9870a3f4c82c802d011e46e498a81c1003e005c98d92270a7e149c290855f0aae44e491282110b6607543de877710d20f849109311243a0de4324851f0aca4c3c90c53118a4e14949885323a64644e237fc6ff089219f21c2c527241e00f41c25329837a00d412a81d8a64f06f4167824503b14c960d8813ca647157c907487d912e21f2990c2cf263f1c0433e531d81a6102a98dc55b241d4c661f583f124321594025839ca62f1aac09482f4a62b093c12392250ab244e2989c0d300f54c4624a8432a61f0fc41d5530d84aa4162985c023001e0e12984c017001e01ea40cc819114e1ef2983c1310256068a982c44101be0422981c54b05a60762980c6ab025211a297fc10925fb1f0c3d3c8810f4d4bee36386cd0e9d4be637684aaa5ef154c0ef52e786fe4b9a97ac57505ce01740fe52f3826604b40d152e78b8e023c1ea40e981d603a40d147c9a5ce1f22971c37b25c51c8627f861507f91c7e38f87310e414ae60e592b8a5e31f34406c85b10194bbe4588882a5db229c40c52eb8eee2012974c37b0abe0e2a973c8a710e9208e44488228fa3229c3e852e5803e0442971c55707154b861bd83849073047c0d1477d8efa20e243bc56507391dee3bd88768fd31df43f448078ef6201a96fc553259d4b7612f906aa5b707140f052d986f60e1a96bc37b0ab60e2a96ac6430b4d07760e281dca5a7229c3e447e78fce4b4644b87d2a59f07140f152cd81de0442965c0cd2593218c963c8890f3117ee0918127005117de2fd85230bed0496092812100514b1608d811900514b0e376815709554b0605280caa57f177c04d83e699c701840fe4cc7810e09bc120468d81da0aa2343c68d0a4a1a1a5b2ccc706160bf41848b64998f338c66382ff16fd338e180830d16b92fce6718341065a2fcc5fa84b317e1338e95f8ce3066a300c2598c0499c733942598ce2a57f2ffc95ec33519bd4aee907843724194ae6076865d05514ade0c5819302f54ad690883dd24154ace0d8811d02814ac60a9815707ad4abe90583df24294ab639c8737255705c40b981a2a55306340ca817a83ab06f40ea52a7a54e0b1415782c122654a9e95382b9059e448a953d141056a4752952c7390e6e4a8e02c805d03454a8695092a3005a00c480b52a3a5423dd401a8f56a54300bc01980371eb1) (ReplayFast.packedGroup 6 0x188631387270c4150ce3cd87fea86300ec96d542f827e50b608e8312a857029c1f65429a58e032aa13c54f0b5150964438624a84717fc1c783eea8432004446541f89a63292a0ec03b2771506e9d0807aa83302640665417880a100465c8c9b0b2217fc31254058a124fbe432888aa7cf20a43c953e3850a09fc65c8c3f0b224cf29eac60304d54f462ba93b4a797032c9cc8624a78f066c0a053bf807e4ee62a992daa75f055c65852cb835a026c9658508a743014402981a28f6f1dfc3db4871a596504a0c3c18710e14e6e064862327331e7444653838dc622429bbc0a701954db601d81dca6d703e433382aaa6c3003400c811082270d94089534389e64d0a9afc1c7278d4ce61bf9338a69f07049df41438aaa050a99fc1c727954cd61b3939aa6630ed49d0532d838e4ee20e1c1c326d54c9e0d4934ea6430dfc9af531180624c4298dd3ef27a14c0e01793608dff151c37f52c18a964c8245bc35d266922d61b29404916713cc9f348b186d24f8a457c3df270522b6375932c9157071c9ea48a786c64e62450c369275d1e660e38798913306f49bb489784aa4db2448c4f3267d21de1ba8876911300dc98148678a964c9a42dc1bd2635215e3b293308533070c14c41d1837a07421b8c35d06e109a61b18268844707041114221838208821e4c3770791200e0d592c08a1313c4284439986ea0e621cfc375073d0b7e1b082de83df06fc0f741ed837e07b2135c36304d50b6e1b082da83af06f40eb41d3837a074a10fc1c1043d07660de81d8853f070c14f429b83860a6a214c37908510e6e1ba839a873b0dd41ce43a186ea0e82212c3790849109e1bc8426892713cc24943ed89ee0fb2247c4f3091d1e7e401879e9003200c40047e390061f8a3cec8030f39061e4338186904b219c412483190ce20c23fac86710ad1e6e433879a80171fd400547c78fea1f1a3c5c7f50f151dfe42d877e909f216c427479190b61e4241dc85b1075221e4448886905f22244174815911220523efc8890fbd210e45088429093228442448139142204a073c8ad01cd220645688aa90a722b44294841915a210240fc8ad103d21ae458886a8f0322c43c0485191622142422c8b1108920a645888288d33220434c487391022242426c88110991fce44087f29037225c40d47f1912e1fc23c7c8970f1d1eee45387ba8eeb229c3ba4835914e20d2397c8b50e5d21c645b872e90df22cc397486b915e1cba34cc8990d31147e437851e90d321ac28f47bb90d2147a3dcc8730a3d1ede438851e830f1ee40c347b38f6e061a3cfc7bb030d1e063d9818681cf1e7c073400b8f02002a3bfc77f00151de63bc800a8eeb1dd4005541587e20f628dcc1bd0a8e46e2248c4f30921116627a845888b713d422d43ef89ee0fba215c3790855141e27885068a0713c4281450589e21412a00c1c928014ff627d93fca7e306bc9f853e586ca4f921c4c37b07114be627d92f8a78313e49e053b5838e4ed21c5c37b07154e1627e9384a75307249d453a586ca4e929ddc38127754d5e2bf9356a82706b49b7532f8eca4cba9bec5b526f91a5605b8694a6ab0dfc9aa53598cce4d62994c54926514bde0e292f6a6330dd498c438786f60e1a961c4df2585504601f81dc84fb0da413e41df838a077a1fec4ff07f908e60e48238847b072411e423b839208ea253c4fb094d0e0e1bd838287b30dfc1ec43d386fe0f4a1e8c37f07a11a360e5868c85e70d9c17942f786ce0bda17cc36705f110b61c0842c86570d94195432586ca0c92191c365064507f60e381fc83f3071c0fc41ff838e07fa11fc1c9047d331e0e48cc6854b072c15242a983960aa221ac381086910be1c0842e83ef071c0fb43ad86fa0eb2236c4fd08d911ae27e846a88d313f423442f186ce0bc217ac36705e90ab60e582ac854f072c15342ab83960aaa120c1c904810ebe1be83ae87570df41d543a786fa0e9a1d4c37d07510f561bf83d487af0dfc1eb4433870210ca232c4fd08c9119e27e84668a2313e428844af89f612ba255c4fb095512a627d84a8895b13ec25652b186fe4ac29fdc37d27f5503e18893f2a7670e049d9539383924e4aa06c55d26b94de60e29378a60313f4980532383964c8a98bc367262d4bd60e392f4a817010496b41fb8afe07ea3dac7b5030d46568ca919aa813153c2d294078a5a1a123e7c8a10f9d4f2e08f93cb02751fb645087eca80b0894191540382aa05d20f0c1f703f2003429081e0a7d74fac8cd540184de021c11e53ff8f52224a9fec15f25f14fee030857f075d4fe605b80b300514fde00a8527259d4fd6297801d268d4fce1b386a1023a0bd29f8c4f10eca141a9f7d3ef0872111c86c53efa492110486d53ed8dda137c38d4431870210c28cad195088e42a29f5d193088242a29f4c54d0b514f9e0a786e7082a12429f2c6ef06494f8e11983248a1713c428553e188fa11cc5d04389807a0e229efc6070c0a14f29eec367023a0bc29edc861113f228444f53d989e206a42648506a7af15d42d253d584da08ea9e9c55904be4b3a671c55f19c54f4687192570876493a840d081204610ec84453cf8e661cec38b44318cce10c25fbcbf715ce2b5c1978aa0a79b1da42f68718a79713f43e993b50d4e11aa9e4c1b9027910c607c8430a78f1da499693b10a794ea61bf85c70a79)) (q (ReplayFast.packedGroup 6 0x528e05580ad005152863b79498a93f054c0a8807900ee00a2a4ed43306e1526e35482f8a93306d428854978eca52560d6850aa9271a5c08b82dea92317fc311548f8e56187a917d22f24561adc94f522f8d661aec917548d8b1a2ebaa45d393039212bc045815b047e14d40145489825211b2a43c6910d7d52160a88174a4830f6c4579240a90703dc07981a2a90305ec9ca8153047d51fe26584cd098a2c1aa3dc36502aa068aa37c15506510b7608b82dca8cf4cec95354638b7a08f2a2ec15527494f2e32e868890d713840da939485b306943aa809905b116b643593ca8b5716ac29085aca8474b24064541782aa1f6a9f1c22506514ebea4080c8a6e34dc40ad82a4a737155434241ef809207ba9b8d32326e20a9a99ec1a928b9044e99e8112a6e31994255533b81da0a9265ec12908d532e608f846a996b0e041bf84a885bb1a5c16e445b88b620b23cfc79f106532c60a48490995700e49d08028993700f49704c958af60eb2642c11d027931ce0ab84dd02f5318629185330d1130fe2ae81de97bb07740ef800f0a4608f25abd46707d92afe2a78688947f221c310488d836205ea34cc85310bd15ae05380c885db186414742d98bae4e6a10ac2d9042a101465a8283050a32140d78bdd068e2afc61f82d9036608542028cb50eca0bb4284885d26a220a416c81b3042a100c64d80a928ea51bca3d8cb10436137c0ab8cbd0666518c639421585b232e434c8c95190a1d8c10a8a3f1052220ca0b8b56842b0b646428699037608545ee834706920cbc2b58abe842b32e4642876306ba0b6434c8401193617fc64a827f187e2d5c0548591282e22144458883111a1f3c41893511002508c135933b06e232ac103820118c21aac10a4a3f990a069c55f818119720b6434c8401193617fca1183ef07da32ac1c683bf0782047c658846b02ae137439d84ac8fb708949cb4699996a1a640d78c848ea3180499d87db0c451a6665c8cb50ec20b6451f8abf03660bb42848863110e1a645ee85db0ea2188234cc69905b132960a88153005128fe642876105b213342848863068e221c5ee869996ae4f8c64a42ed896212d49d742d9947e4dc465282ed0c8a0ffc64d947f036a144405382d917ba026c34c80c90f3a209a16cc4e1197a0a0464282d9187d0bb651f82ed28ff06ac6424751992a16445ab42ed994a0bb43a89371036a32e43aa8cbd09c21442176ccb9147e0bb45ee809b0bb632549a18b56a8fb196c9d353438b2201ac310939901990bb6a3f9343187e32141b49371194a06d427c84e1197a0ccc6398155116a0894194873d0de651f405181a304fa03c417682a8a8fb32949b884e1197a4d0c61f8c8509ba32c465c85d7066631cc0aa822506521bcc39e88b506d206d427c817501da0aa4a3e8c9b0176068c176827ca8fb17fc1e0947ca9034b1c3d9547f994a4dc40da8c85272a31cc1998cbd0ed61442a3ec62326960fb2a3dd39502f631cc0a28157196251d4a29944790a620aa9a1ccb90c0228fc0528b57268632529e5c8830c454d0e2c8806b279532969b88a3f196a1044322863d194a2f749a18c8516ae1d94a2392caa8f305549cb5343899612d465e9341196132962088a3f196a06b49b88281190a2d5c61f8765014a51e42848863258e511c06549678ab61a224b2c7330e761c723f1c24104c11a6625884dd09c232c465e83c1257d17763b586ef0e3915ae6398cbd09c24e5216cc7590c06029c27b835d12ce259425884dd196232943719475078220ac419882f103e214c3ce87e310021cbc1f19343114e0dc416c856b0c9a17442ee84150d3151e626584b5197a32c43b485ed268151de351874ea8eb0f04a39c60307d951c6330874ea8df180c134546d807e4b3aa34c59b28cb1dec3df541fa5620ff2432c7ff10ca142a9d7d3af02f54dc651f8abf28ca4dc4322863d07fe326ca0f8c3f050251b4642541f834a026405380c90f2620a430183ed078232c4642834b197a506637684db0e394dc655f941f1972519451f8abf013251a465e9371190a5064a36c34717b950663b181a516ae50643ca92c70f5e1ff4198837118e60bec18186ef044a318419481b9023a0514a365419834a511ca0c5371a8d232f465c8a3f157e02640d28c3f014a03243c98795258e4d443d787fd26e2086c642876306620dc463982fb272e05140c4819328db05bca35c0fd027951a655f834b19094e6e05286012735519e9f380c8a8cb28fc55f8099034a32d42669467197232143b283470a122f74431828128c9519e2668099034a1d84a09887110c6019496380c9030a02949938c3f01fa32141a588b7068e0cc465e82fb17ba31cc11293c3272d519661f92c728c1518e37c8328a8c30294064545f8e8609f2a2ec4cf0eae142299ec863110e4b1c42e9351014a180499e88a70416032aa2dc5bd047520e627e88388d331a6428f5459821e0434014445b9092116aa11c401192a508c64d5457a6a21e4aa2ac19b0271514e37383c10925514605483eea89f1be425745eb8bd614f2a26c697022e116aa25c11d05e950ae2ff942aa893412c12a91cea88f01ac64a5445831a066c09d4215842a08640f282fb06064cd463054438aea510602a9346a87f15d49a3543d8aae0e0aa1dc157095950e62ff83eca86f01ac06554358afe0eb2313c74308d5) (q (ReplayFast.packedGroup 6 0x555caacd32925831f0c43992c0aaaf0af415490c49077104c41d83ad08a64c04aae95592aae4a7aaaed557211d556606f955722f25564aadd3752651556615d82a92409555e06f8649085220f43d58107057e0b4c1549130907720ec839915524ee49e4aaac255113120ee06f84552aaa0ecc80890131f3a3dbc32481bd04aa10a441d8888aaab11542098d412aa7047c2335551887610e487f54898d565222aa7c5230a420fc41d5954d802e0f521abc1d906ae1fc43e0554b845605741914517806e0c5c06e82230faa1f443f487bd053e145c0ec554983860d9c1028203062604d43688db6aa8f12549dd55458e2a550e2aa868a83d7070c0df836506d207ac0f487b90eea16bc03e8240aa830374080553f800e0a7a62cc7c50f520402452c3331799200640088a4986f30dca9f8c5899f333e467d84b915b154fe0f38b44aa7b1d7c1b84bbf977e079c58f553b86962fe2a8ac5232a2954e61b2836718b2316c1988aacaa6f0cfc66f55358eea1e82a99d2d303d954c629685250b5139be1b283671cdd4c7e2208649263d54be14285a6aa5b0d9c1b2933aaa57190c208552986d20a3aa86c25503a9074e3e381d29e2b16cc2d88e992a1a3c52a91d5231b45549e2b28598aa4b196c9d141e1862e3a2a0e1c1c329de0782726c533048138d606e80df1c6a4bf47264f3580fe0204745950d1d9507860e181e11e69548e0168ddaa9db08eca76823883c3071c1b3836903c153c631e82889e6b070ca788f34aa4314ac2f8551f8ac607e2a8ec5550d06546e29985f0aa330c0c66955178aaa1c5434154a9806e0834a5455158a661a12a60c3672981544ea3285969e6b0d941b383691e6a3a8ca898019055a14b40fc551386ce0da40fb41ff803207faa87c36506ce3bb47378ea29e6b3b8479a94bb1b453cd679a82111c793cd679a8ec52a1e38f2a88c04b29ed543e01883b5009653dc15a885aaa1b0d941b4950b8b8e023c1205509a9ee0752a83c78900e553c60e1836706d253c429081f8aa0b20ec214550380620af442d5501a8ca1662a7fc5b30f7553f600892d8a9f714ac1ea54f1a9e2070aa79c543057e53caa7cc77d101551a62a2946910b553de4548072a9eb22a40ea54f38c96530a1ccc455073120ee41d87c4a9e30d9c1b492d9001a07da7a6c77f0f893cd61b383690afe01840ff4ebb9d763d3479e86b51e693d3635d86b71e993aee75d8ebd0d663b02a77c36706d24bbaa76c52b002e07faa75c643080d53a61f892e6a9cf15941cc54df80ae0eb2a68c331069633daa61c6b3088e19ea971c36506d216f4971800f048152f601b8106a8b715441c152fd86ca0d9c742c0f90cce0ab2740c5bb0be139fe43e85e09cf70d941b4945a9cef041c9ff867a9cdf19741534e6b866231d2733c3170b664e2a732c78f0f8138be0ba81691bfb2ac455783331581373e35982149b330ed42b2804b073d30d601b82ed820e4bf40eb421d8ae60eb20e1c36506ce39fc71781c31cce0a9c991933b297a197473b8dfd043a3a141218898838739fc71782ed0e720d9c3a38c351d0a0af462d8b43038639ac18786d90429070e1b382ed1cfe38bc61a8e85057a0c4ca628e7b1b3204d46fe8037038536660ce818f29be04ea61ace7f1c5e0bb41b38c3505760ac4a688dfd1cd60c4c09a8d9929862d7a61ad4e70ab639ba10ec36706d20bb461a836518b239fc7178bc9043a399411d85bd1d0209546e754e785da0d9c62d836518b2063c0cb8331155a05d41c38e6ea9cb1ea408354d786ca0d9c15382a529ab1494a63c01125b55306a6283129cff4de473742eda9aa531c71794d71cf60bb409a8dfd29ca39fc2a2854b298153962238e6f1d0a52fe2ad83889cff535c17681351bfa39fca638e2f006e52fc08387a70f86076412182ed06d2538e06982869cff0d941b380d701ba0a9473342ed833a063c6cc813b05da537c73f54e18c860a22a6fce6f0b3b15441c342eda98e38bc0188e7b29aa1abca5f83690a8a0edc108885b0f8a1efc3c4877b00ea167405f82eca9af535439c874729ae1b62a6ecb4d060631eaa6dc55107115366321828ea9af53540ce8739031e1d1c36e81410a9e0e2473754cf8cb64eeaa63d4cf298d534e0ce818f0275531ea6a94bf0e721d1ca6986d5033a063c2a994c6a9ab52fc1b38215062639ac1828307168d534e7428367007e4b6c2a98e7f298a085418986b51cd5531639c87470da952fe39c83670e8e52f473394bf29a238bca678e85057e0acc6fe8e6b26ba531418954d1a97a399c1b382b105760af47358dfd1d0a0c4c09a86d11cf636641db8e7ea99f06740c7940d299b1574a63d2db007604eaa5fd4bd1cce52fc1b2836719ba2da417e8e6b0626531c09a8dfd05760afc7178e85299700eca64c55d25b552f61b283672979531e6cc819d031e530c717813b0e721d1ca06935d298b154c36a54c384220af4a60ce7f0da23a12a5fc36506ce0a5473394bd854e0a9499d85250cba00446fe92db1d0a0b4c71754bb86ce0da4a5cc05503ed52de3008622a96b52d463b833318cd52d619c834519b949ee1c08995134226944ce8415078212ec93d54718cca51c2a59c1b9023e1444399846aa9631a4423c86bca95f1dd43d08106a95b02a4a3954ab823e04eaa54c0731152075aa53c1610df212aaa52c76f0db1) (ReplayFast.packedGroup 6 0x12e46af4edf8ef2201cab14dad9dbe12341ee8def1e463bd46d686b31e1d3bd639b87450da936b6791956f1e1610f46f78f0f1a920edc1d88dad1dca3bd23cfc79f07d93bee27e84ff0ace159473993fb1d9135de27d8d769cfb13f427f8e7d27f63bea783c4fd09fe3a249fd8f069e2718642064edf9e263d0cacb8ede9e870f7c7a1448d891a502c76f83dd1d9d4fbe1288e409c2f4fbc311448daada06440cc84fb1c4a385c0bb8e1b091a567c57f84371c41567e0b68e24ab3b1514acdc03503b1562632e957b81da0aaa12ec25d2af94ffe27c8191033213eca05956aa60b19249ff93049e334f6c3614defab123c64abd8deeab33148c11f559380ae4d927a5c73f0e6e13e427d871909c53b9627e84ff2aa137be7728dee9e831c542714ee59e96564c7a095951dca565e2ab8386ab2b13e40c8819909f655aaac9d58907ba3c62ac8c4fd09f613fc1e983d1003e14cc21a5589aab25622ac7c4fb09fe563604785c707b1562e32e82aaab133d2c77295872af63c62ac3c4fb09fe0f4c1e89585801e148c96c55838e4e1422ac0c4fd09f6559aabfc4fd09f613fc1d383a90a56005c1ec53ffa7fe19f2abec03f03c555ee1ef8deeaaf3067c0c8813aa84b50941b85577a7de1892a12d4250ff901d6a7a8074aaeb0ed476d8efb07520e9cab9c00d0a424b62ab8c0ef086955be27e84fb2ad151b62ac825f28d955b632d93b2aad705d4272556981de10baab3c38126b14f4e01d93d29bc70b4c0eb4dd19bc64fec6e8555d8ab251b2aacc4fb09fe55562dd83d0aaa3015c1d455058ed61384a4c5503960e12dc57f54f98df20584194543580c250d2a61c76d0db91b7e3b486dea6d34da414f52ff8a86530a960c04f03d943e612a88889f6f091c7db4f799ef20af415f8f749ef33de41698f8ca1e318d42f8852b0b7216dc9b193e8a1db15cc1d5501784a2405a874c2e105494346a7c8424a18f0b3c12881d8a15f0f0c1c150a385a2557284dc6ed094d42062de85f4a06b1ef40ea50218a5a07f280ec63d0be9405e166816925fe07627c2c5bb07a93d9e33c85d70b291eae11e852b268d174e2e383d68b0f51940ea43c3807a010c020802b001e156c2ab855105da0f0c21d8441201a003c01583c30882104c840800f00560f0c21d844122e2003c01583c30b0e110421d929a8b0f003c01583c30882174c29f8211005609540ea87c50f52037c2c345978b2e1864208458780560b342c345d3a53e45e484782cd26521f143d480df0056161e0b4810087870f0caa890f687870f0c7c384391f010f0e291853f0786174c2c387ab214a43cc108825507aa07541f587bd25d6558c1f890ea8f57148c29f8439213e1eac21c90ec9eaf138c0ab84ec9373138c2768157095d1eae1ea821104aa07543de92eb07d6558c21c83f121c91bfe0d881748b0f428c878858707aa1ef41f592eb2ac60fc487445d387be440421c90f88b0f08444dc43c3a04610e480e42ed80560044007800d0dfe0bb42c383c32042405c8118649258246e21e1c5250a4614fc29083790f5644048518649037a08442e990e9076a012c1e187830f7a01c404d81d48787159497587bb2ac60f0c1f583d521e1174e1088649075a114c7b390c713723d5c3de90f1106a174c1eb4f678422192407295052a053d5e10881bd0c920de44dc87bd0f8620d44398425078a1eec2b390af1eae0b2415482e121a13d5e33d86b321f126e612881d48f57148c29f87ab214a26e484c954f07be426a4dcc64907be426c1eb83d509160facab1880b0efa109422a909e8f57084412a81d50f7a4bac3d583df21e60f541f883eb2ac643aa3d5c6490422095496081d48ba7122c21245879f0a3dd47c38f570c920b3caac42ed8a4614fc290802b001e00344dc82ed0b0e3e7c98f8f588b0f192406f8379037a0b4c3d58f710b0e10a4215845309160eb41eb8f651ece15942d8848d0a3e3db443987a70cfa4c1437e816509d5161e16981bd107a1df441a87c7111e216c444867d0cf6161c2e9851e8f570b4c0de9035107a1eac3e39305013e222281ad5550c92037c2148453075a3fbc22a900a85db14fc1769034aac715941da804b0739539606f94e4a63f0b44ab1931e85db0b4417655658b66093c9c542ed85da558e44987a92abb05a498242ed8a7e0bb432480df0a46530caae864901be10ac24583d722de456e1ef915a85db037c16982ecaaaf0ed4938503581be0b4481a82ed84220bb281ac2d1206640d4aab555f85c207f2aabc895263d40d616880df2aad07be2b381ee937314fc01589b9206a3dca9bac565076a166a81ac0df206a084416682ec9373037c29f802b137245ec80a8211059a0bb48bd49b9805626e47d082cd01be556c7d04427a9f2109a4dcc0df0a4614fc015800f06f24dd41ef916107aa553c1f591590aca0ed4025839d1372203c3d5800b012a040a9bac0df0056095410881d5059a4dd287ec2e1055120ee2eb8d468dff1494290802b0022003487e883b0dfe4a7c8bc908f059a037c015955a8dff037c29f802b0c924a5c8b69085037a0954169955f111210ac3e287c309161ea443993050cfa1bfc0b286fd2ac313ac949555f85a6557641e95578f56041a87ed0fd21fe42847c1901f2aae114c1d690e708aa43daaabd0f72aae0eb46a083b321cd555e32484132602)))) (q (q (ReplayFast.packedGroup 6 0x37c21d81068a27564c73a8055033e1d14149851305ea07f2289d5931cea4ed4a20851318363914a658f07057e0a4ca078e7d299608543598f069837144c2a282bb04c639d41368e931b1200dc123807f03b21ef43e887e5044214746e845138b0637fa1c5c5830ac6159c2b2838b1b5a366cac98513091a306c6f482b51bb137a62b185670aca36b46cd95930a261fac6f48dc68fd7564c3f545138ace15946d68d9b0716158c73a8513183650c4a6585251e0e0b2c15f8dc71c223762289c2bb058e37642898dc69b5b01940cf81911b5a03f409d4e119cea380617082a90032557a6d6c5831b59376627e84ff1bb137a61c58583091a0b0460d438b8aca159c1c58e7c9bab08440eb4dd185aa0b8475480dd05390e2e2b285670716374478347eb9cea144e02a955e871715942b3838b2ada36a21c5cefb0ab637a43f585130716306a3d1c7850f45144e2b385651b360edc6f485130b0600c410881d70f8a1ea43c48073000a52f4a0584ee8fd737542b285670a36158c2c18ee51cea4ed402a955f05aa4de47548c1b01ca0a743f587a9297a37fe09a84ee9bd315942b38de91bfe3c1a6f4c5650ace160c21c84471bd236a26ffc5650ace160cab68da9087637ca6eac5650ace160c6ea8df3883e36226f4d56f09dd376675493fb1cd137560cf819128d536a627e84ff1cf24fec77c4d9b89fa13fc6d493fb1b35374633585650ace1cdc3a285830daa373c73e4dc789fa13fc75c93fb1cd936b620f8def0ace15946c44d93864e08fa6c4c4fd09fe37426bbc03129ed33e61678dce983b123420f8dcc983713f427f94f091570b0415a8e9e90e31e2c407482f89de107ca058dde8e0b0ec476d448d891a107c6e3940d0e0a3d2a3c8c5d70cf11cbe0d688708e0b565c6ef465183821504a7f448d8e7e1cdc246871d091a107c3288de90e0a37ca328c4ef083e504401f873f09f206440cc84fb04b237a41948dd502f633e418b8dd90c9b03b4155852525b513be20f8dc6891b107ca368dc6883f1234aac848d083e561c707441f9bde107c2a0848d2b1e13ec27f95872ade3b6c2778e8f1df63b540e0824f0b660de4434934f100e098c1e983d1002e14ac9b28ec90762115498c93471ce517362e6859489df563cab7873f03323b5432486551de23a9c1949588883f1234ac38eea809b12346f787911aee013471584ef083e55bc79744ef89fa13fc2b385651d05107e277958f115615140de84fb09fe107c2d783d089df563c45580350a8a1ef40ea8f3b041e36f409a8ebe883f0de43e887bb2716195432483151d6256247aa404d9aee1234ac78791115637bc7008e4b1d360134abf8e0f1b5a3842026c4ff09fa0efc6c48e211c36107c6ff93fb1c2201fc01a84f909de013410895a11b2501361bc85b30a8a06f40ea87bd0f7e1f4497587bb0ef60884328864d0b32186c30e872f0fbe20bc13594ad009a0e7220fc3790b6601fc01a8545037a13f427784fb09fe08140ea87bd0f7e1f443dd877b04421944326859904ca099c30e872f105e51cc60e841f18353a6eac781cd04c1397e02493109c9756442464e019aee1234ac78791115637bc27d84ff2b220f4c1e880170a56148c9b28387006a15140de8ec91df63b541ba8e010f7a543479d820f1cbd38062d987d10f76559432a8649062a3a9cac48ef09aef1234ac78e012b1e13ec27f83d10a460e1c74748ab84aa091c74d4791aab212362468d77115643a43c88f0307be392a785c16509c9397e6d381351d6d392e72f87911c963c2c9ff8ece9e1737bc791956f1e1619242a0870123720b3c3e188730cfa10e47874f039aee22ac87487911e060f7c76741ed8ace012410581ec9e0700fc9744e5f805600d472f8e4b25d23b3a72fc3df0f231e4401a8f031cbd3cee2a2930e8f233cec6de8f1f1bde3c0c72f82110a8a1e4481a4f03a6f23baa3c8cf0301020ddc0de85450eea075406b87c50f224fc40208eeaa7e313e427f811102ca028405f84089e7737bc0cf87370e8a4fbc02a81350dba3cec75f82f716ca1aec10a53ef80724c4a781c4fd09fe012c0248e839e064fec74150e9915635dc121825704a2504472f4f418d6a0852744c2c9042922ae6bb88ab2b2e51b49f748ab891a35dc455946d2b2e3902712c5bd047d22aeab784f909f63d04acb8ef11bde15140de8e252b2e1cdc3a28ecf1daa3bec753837701ca195415e959d0f7a1f943dd829f0b5e16d418a8e8f04b622ac739820527e13896acb8def0e7e0664ac080ed2b3e389412f825b065239040de85451d121ef47678ef11daa3bec74783770c9216d43dd4e89806a15140ea9595041e081476190e91d1156860698408ab2b0b3cace54f18ace159471893fb1c893896acb8e252aba3902712cdef2b2e3894a789595040a084409a8d9aab2b567cacb9594ab3f1974aa255958e6e1d149f8c6d52b294cce0d7876506e24ccc9f8559589fa2ca427c8b2d166211dc76d54f19bde067c39b874505ee4ae436b8eb7041e3d0e58e8b31060a2c82712d5971c4a3d0c1078eb70e7e0664170832926753d0e76784fb165613fc1e08b249c4b09b4a784dad876a326c6c94d77ab2a12360c88199091a36b471281771aed388627e84ff0ace15946ff93fb1c2135de7168def0e6e13e43a28e210daa1acc2218d771af612e45824ef595ee) (ReplayFast.packedGroup 6 0x572e68684711a3557266918d0508fe344a758c5771d61571e00b83aaab8b163494b4929925624a429e55c3865a2c7aae0c56f0b4d540600d83aa9d63540475855bf8a5a14cc30b4c2398320f0461155bdab7e2a2c1988bcaa6bf1d2c39e87490e864f7c9af81c9039656f2adfc343065a2a3aadec2f903260caa9edc1c703960bca360d3db0d8156ee39e87350e3156e62db85f49c43184471055b78ea619bc35f55b586a22a42ad9ccb921f23c1aad8c46908ca049c1d555af87020df423255ad823a0c4498a4c2d85a245c2597c2bf22591246373814f09211c96392847908e2309a392cc2108fe30b21f7c0a707dd1b162c68593165d1b0636287250d813ac687c83a7075652ac00c8eb102e20442ad5c157086556a60ab8176ab4f06a4503444f8cee03fc22755a58ce619c45cf53eb83ce4faaad1c3e120c954ce235953308c95686043823cab2b35946a58673192d564e7949447a88e3cbaac8c0a907df045c1f7558f8cee0852ac3c6710cde2d321f7c38f0d2e0fbaac0c593077955fe2af855d24c555b626883e8a877137ca1d555b8eba142aaacc099152554d600f801901794e2e09482f8a6cb3a3c74983b51ef1116608b8458a1331cd43a186d49d1f3a3c84c936522f13de67bc938aa6cb0afc16991309f8f4d94960445b9f3a0af47e343ef88b60fba442c75b110954ce0918432aa1b134c833550383260be2a80c00d075553fe3b0850aa9fb1d8428150999d1e4282749ce93213153de26d84aca9eb4e247f154f1876a450aa6ec74b0e921d0c17c831b034501d60188074a9ab4abc82b4ff7a0223fdc1ef8f6ea97715b41d054a982c20564219549380623c3c1da804b261951d609482f6a8e754cc3de546b88fe19bc3624e7f9cfe1f02960c56d25815186a418432a8a73fa49ffd239076649527bcc1cd1ef23e1c15d8fc8a2b300dc0ea512780ba07f284cd15921320afc89353fba6d60be2974c75d25d14fc60b0832aa76701849a3535980ba4d623e4c56703da1f242cc538b9ef23e82848d091057e44129b2c7cd101a4c629acc2e703f94d3e8a48f910766450a996c3df07d94c863fd87ed29254c7e5928b23071e2ca2988c3b524714c3e35a929aa60b520c21a52e989023c6678c850a910b187c361889f11092fe69748345065a2fe2974cbed067230228a2d14507be40aa961d53502114a8e0d98174a3732cbc2ef8bb6a1f3015c1d550e98c96037414f50a381ea0aa2599cb3314de0d2c590406d806201b281ac0352ab5145e15b8516a043093c9a74ddf8966377a80bc547263d3d5616394a89e9752ec9964f4586d24c8275cc56f1d7139b607a8e6c9c3706b470d4dd58a8a37527a0c0352a191b7e1b286de9e7706f487c4f318066428a733c24d1ccd3cbe05494749e53053ca294f238356518277cc24f1df13c3e0188f3a83df082c0f74c73836a31ca783c1b9269922c637b88b0911306f44444f0380764b7a77dc0fd091913ee27d92c29bb311046ec4ef980fe16cc1104eeb892a0f5a772c0e9022132f63558cbc9db715bc2b8874e9dab0894a7c4ecf82ae12aa764c2c705963e8275fc05f07513ae62db854d0a793ade2bb83aa9d631d2c3a184fd024e11ac754c05b03453a6e74d90c1056a427a74dc2cd056e44b2749ce93057a0aec8754e93a1760b4c8f54e8f9d1e481416990c49d1f0af415d90fe9d0748ec15e91d69cfb070c10282011d7939e65a98b4908f62d3273ad40d26ba154ca60406d840653d40364e73a7624a8c0fe4e6d8332065c728d4710555392e27f80b1034539160e3837d0afe4d22715c32d06622aea55bc32d06622ada710c60d0a79386e0529423282522de3b288b69c23029c2ff83ee9be7023424e83d69bd31d9c36a4ddf88de22cc34c85049bb300dc1699304878f0f1c6cdc55b2816067c0c8838902751c1627c84ff2b4113be5ca847717310f1e0cf819109de03f409d8d9b09de0f1c06f94cb1c82151401b90171bbd13be76d804d0b0612342778e412ade3b5422a85451db6013438284f909fa37646d382110062353c6a0847d2661376676d873709fa1d142c181350dba3adc35d820f1749374632e86849b8f540c5804da984b20ca26c4c2b7059a38da21fd4dd18b90f6622a8d40878f36a46c480370a8a06f421f804d06ea0e2c27e84fb09fe39cc77882d308823b541c09359085e4ecc75380d7003e006429686470a660f6476783c71b4e4ed416a9347053a1fa428f826d0b6a3a3a1e3c545037a0dd40258dd50f7a4bac3ba87bb078e558a6c4c43f1b12390427e84fb1daa10bca6a93b29b5b00648104da99b1210fc6cdd56d1da9362621f843b1db510fe6c485252766156c21f85571e9536261c4804d09fa13ec9bc8d8929fa10ba6c4cd891b6210ec6d94d8981fa4a846c48e51087639526c4c3b50a8a08443bb87850f7e0b346ea443f887e3d142208f28887f112421f8f30983720343e2404d8b0601346f947eb85c20c4a026c04d01fa55e2026cee50fd639140268d888a2754040eb404d8a2614b42c18545009a306c166803704a205a462c81d8983713f427d80d701be10d46d447eb8a261484a1845138e6e1d142c195930a2637643f58dc71836391424694cb1e0e1b5c1658f409837144c6ec87eb1b8e0b042c18df30a263764ac08da90fd6371c01b820f0a8a075c3e287a91cfa)) (q (ReplayFast.packedGroup 6 0x75e01b8c5903ad4af632d842c97e34af4b428bd3065a2fc2b42c341065e31a295ecbff257a31eaa80c5312a015a0eb408c770692325ab40c341069e343ab3fc47113c159f675f813aacf7148429585f2a23f093488f43ef8bfe0fbaaf7c1cb02320474af75679832a05e2452cbcb114a2f7ab3bc05700f559d65ce858d173559ce02092e0ace3170c1e856118eb658429fdc129197a4c0493d93faacdf1cec3858de890cb1d7c0d7932f090221921e3c5a10b3e4d22085c8310fc104161e38dee8007042c00181049e9b15cc2d346e39e9a074230fc3c10bfe1d542eb84c10dc6187c44587f51062124c0c283eca4e74a641da9272acdb037c06e91daacd70ccc53b52a39eae4a8c276566786fa599ab11ca7917020cfc5b34b1586662c52570c4c909662b82b0fc5910c4155fe5ce8471174937662a58dd8a02f00cc80b54f78dda53daa3ac5592afd514630194509bab00c46ea4f418a923d02a1dc6ed28754ece3559474a4f715fc9d9479f89ee1e7a878c54d21e1354e1bf927a8ea30d8c3a84d419a82588c6af846f1aa5334eae48cd706060c3c23d8cd2aaef18543048288a9ff55dca7f4cd1aca63344183830f1981573eae7961ea30f488c89c8205230d334666883031a193ade1fb8eb6ac4f18a4b135669acd2083c104910cacd345b410091a8accf15dc29e511784aa445ab11cd4108fa588a6a0cd451a9211dc6a04be797ce079c5e25119acce09541279118accf411c124902a93eb085c3e787fa93d727ac4fa841513bd3ede8bb8fb72119409e12b824d04a6409ab32c08b063603d40b1566380ae3ada30bd5e3080d15be2b786168973345c56e84b91a2959862ab8388acbf0154b16565d898613346ba50a9a89205a4854565b8882418ab2ccc4718960cc4555563d84a20914b1e8205209958feb1f824504a2411ab2bd261040a466a854d0972152081486f5449a07a40ac1029068a36351248d854fd9f16441aa02c30516c122162c78884a35f069cb214cd786060c3c66b510f82c2139270bc7611c2e53f27d5cfab221e084410191ae8af315e40fc46238ec25014311565584be1c62b29cb73171e0c145af5643ac8658328e8d3812545440e2b785530b4d3e2e7ae91d11f16440ab28cb73116e2e2ab27c251209d462e7b782091eb5444e258871c9f5f3ebc89f91131f3d3ebe8c5911304023eba8c5cfd90406462a889c20d040e444ab26d13f20ba091c8dd51d184aa4742b25d0091f5208147cc4f8b849e58ca7aecf8b1eb9474610191d0a893512488e824f205d3e2e12782551f1546c68e79087048e45ba883d107236245dc1019010a20f441c7cf82051f5d441e1089106ac2b15dc1fb8616ac0f581cb0a564996f62a041a38b2cac8f2dcc591834714f52d8e5bd8b63060a2ec2b22c1af035229e26bfc5930b2235fab21d4212c1559062238f7cac7f4464125902aac7b09441229036a7fb4ff47c24fab9f563e6c102900eac7740c41019042a31b0834101918cac73081c88a5637809e1edab1acf5b040a3dbab19d03104164092887d1730416443a888c8992001441e889820b22ed3eb6187830717c522a6018806f115207627c4d1071f463e747c482091f1d3e8e7d1820f04023eb27d1cfa31fad441e8838213040e08348885107ac62441c105913cac6308441019188ac5f15142a4925eac5b15e49a34fa3840a3e8ab15c6490cf958a623c847f13a9589e2b796258a9a169ab11c4731a9d01b6024806cac433f4c89c8203230d4fae9f58cc0ab9f573c23c84811741587e5c793e1170945fe5c78b8508fa2e2a881d17f04160844881517fa23e080c8bf4f5d9eba09247ac51d1849240da7dbc24723a13dc67b88fb71f3d51261249448a61b00c498681d6ac3b453c12291c2ac374b140a05619a4aa498c21c924c81f3199c07c5615ac2a2b8a5f7cbef15b62fec19d8cdcac2f1cf439a871caaef1d84abb561599ca0cec6024befac2a0d1c1988beeac2b2a4c1978accac27520c2175611a9fe1634abb560f8e8615dcad895e4ac1b1d8c1b8560b8ec6188ab04c865265d581eb038ad3065e2a72b03c34706622fd267fc22528dd2c5e40f885e95af2c5c199834b15ad2c5e58b833119fd57de3a195f6a1470ca48518324abdf0aa429c92c48123064c0cd809125894a062df83f307a142263a587490b820904af78087034522be84483df25010f6e1ed9241115e0f84922560594a20d4451c5487866e0ce457448019002521ab01c5b70be1332664383011991580625b8ae0abff06bc28555fd8bde14f278cc75d0d2211dc78c40f981f210caafdc4db0e2d52ee02794baabf357e41a2834b140957e650a8343148157de1fb8cb8abeb41bc1da9084abe70cdc66e55f184560242af7c08b2bd157b61998acc99cf19741544c7198e2320c673833715c957ae1a88d32abd3170412055e7897213246a14d27897e349aaf2c577074d578e0dd8510abc31484af051d5856e4752949cd3115ca0cfc673526da4da4a4c1da9006ab970cb41a1834515b15726ae495cb08f211cc68155e18a46185aaefc0ff21b957761a18345162d576e552834b188131c6aed8abd066231c2aedc343065a2b52aecc5bf07a9575e4c888eb0686255aaeac00d001e02f2ae9c05b075557462e0823cab9f2ec423a8ba4ab9b022c0d14eb18e6a1d0c65c8eb10a21) (q (ReplayFast.packedGroup 6 0xe4b6a40c7818e060406646258eb61fec3fe889f110e189436145078a0e1144420885e97c312d41e086998a121a642494bbf8a4214b43454bbd832605d25adc63d0bed2ce69a58f2e966f02ecb5b9460954f08e404395cc8e931cf43a487351db64d124a2c6a10db9248624b842c8fd3561c5ac42178b1e085a3eac5bb07ad1b8e8198653848a413a327c1c9038a09821b6c25720510dae0e691bd23ca0aec871435b8a8a484a16bc03503b2399405042cb8a9a0a642f8429b8a6a149c2f842998a56148c2d141e983925a120f0ccbd24f64eca0e8c3690ee2182c3a74187994a05d2071d1192c3903860708e3d03860d941b38369030e038c15a8c3681c7061c071836506d20c5c745950b04b63b2cb8f8ee6830f038c12180e11c7a0d941b38ea32a1e3a1499d8ed11132382a071c0e11c7a0d9c0c380e31bb63cd401a82991c160784751950f05a607445e441e183860d9c15d81e103d22f2214cc0e11c7a376c01a8f3501c6061c0e1836506ce4cec75181e103d22f2415e82b11dda3accaa48b1c83d306fc14b829503ce07a449086e283c30d9c1b48bbb052a2ef20e8c36706ca3a1476880df1bb6038471e81c306d2074410282891dae3b8431b843b206a3b9a0e8c36706ca3a14768837901c238f40e18ddb006a3cd406f81bf06d207443de877503d22c620c3c18703860d941b480e3177d061e1b3836517c2038e0708e3d04a609147738e7b1d150386a6b8ea30596362c0e1836506b60d9c4a28eb305ae376c553825f04b207847738e8b197e0abc733836b06da099c13287d50fd20a6414d80e301c2194c3278186954f535c75181c3128a3acc16b836506ce31145ad8b5d065e2c724a2ce751c16535c7518365031e065c1b383130d5e25140f081751bb60adc0b48aae928b070c1b4828705124bdc0ef936d03ba3b84290853f1b46548c006840304164cc41d58ec485970b2ca6b8ea285970da44a28da329c60b2c73a8e0b06ca063c0cb836903c22a9c6ed4945859639d470580dd038606fc1b28369009200bc59b89451672082c7708ddb1e6a1dfc3eb94e1048609649c78e8a966f070c1b481e10512190c770820b16760cbc58c42cb83860d9c1b48eb318860b2c75182d703c22cdc622c1c3040e08246d18f031dc1078612c81e08597070c1b283671d0a376c737952d1da23cd47768e0b06f2037c2208033059631146d193d32e423b9a622c1bf009252ba621ceb306ca0d9c1b48c43188a0c0c59c572186ca0d9c7428e6f2a5a3b4477690171c155c7e1ef8dda954f05d40b48aa6ae3b159c2cc571b80723b940b89306ae334954870843b2499564608e83672b215c5e08e83670d5656463a782f9063e39b2301c6032b214b7e01f92deae2b070403f8774ac6f06fcb1b57138b3a107ab88c4551b3151962a686370be510ae220864908554dd62a282111e1e51949ba5473a8e60752b87c157036a13740bc570d897a22ca658c4bf1961211e42988468c270da4309874eae1706cc0bd4f5f9ebe3dcc15e8f58ae13196c9c2415f89b64be20adc15f02b55c1e04483d4ae0b047cb81c1b102755c062aa85f0adfb0584a2784312df95bfe0b096fd8df20c9ab7dc55b07055be62a78682adcf0dfc2aa96e6907720ec6a5415b82b600a2b74ce1f2dd15bde76c844308723b7424a8ed2adeb1824ae0569bad3614f2b79c3c70e9d5bc60ca84aeaddf1bb4257544f82c2513ab76c6f10dea14f2b75c5710d4614f2b74ce23088e3cca70fc4430892387ab73c5bb0a7918b6316874eadcb13dc27980850b6a0f22b71c52b0be95b863b696df8d3e1b52b6ec2d31ba95b6e27984f50c921092b6cc84d1015539e27b84f529cd5b5e4268484adab03bc014414b80960e6a041c7d10106088c0a58774ada71264219842f0d4632e2b68c077262901c60168070ad9b1ef4b6656cf901e4bac3e396cd90ea3c3c2ed9526ad971abc337868725315b263b793c082171c042a385e0815302a408556c78076015403d56c58cfe1a0471045eb86ce1a843a745e58bca17aa2e9c08f0ba55b0603096c0ad8716842cf853cad771a7c36b51bdad760b4c15e90b89f6b46f48e083b51f69556604d9558a9e33e44a78914cad8315fc1d556bf9d1e0ec474956bd8d4e11aab5dd097057e4492b5cc52b0a4616a2acad471054d19c6aca958f191619c46a4496dad72278c4ff867312d95ae6ac789e10ce22572ac7c66f2b1d5ade331865f0e9d5ad6351874f0cc611b2b59c57503f95ac632c86570e9d20060d5875f10020dc2b57c55d0d155ab6377832aa86f06aca1b53d581524f52b04c765035e5822b55c69d0d3614f2afec5e72bf95aa626e93c0ad4706acb5156a7823a06e4350940f062204f4ac494a4ad4b0c4499a56a3a93a032ab50c76129295a7e1e683fcad3b1d9c38b46bd8eb652544308863113e221c35e86258e5a1892b4dc02107ad5a66983949f0a6e4ac2b4bc67f1bd15a5634f846aab63148429295b12a6610cc00c83aaaceb59d45c25693874e5794b48c57b0e9d5a3e76d85a28cef569433b426ba96a09aab46d38102ed5a2e3b78510ad13043c086836927f2068c0a994588cef08545ce867717715a1e2c68b54ad0b071c13e545fa8be0be2a56c05b07514a4619c834519bd09ae687832d19e1042e30194ad021609aa62cc4bd082a4a4209cc11d0271) (ReplayFast.packedGroup 6 0x1684b55406f80ea0f7c8ec806f07ea0454068840a80df01d406090b907c2477c1ef91d901ce475c2b6804f00de0fac05091b50b8e023c2e98eeb091659b48ed91dd08aa10ec21383a082cf0c9ca8540a180ea4784321807507c2477c06090b90066039c8eb806f07d601fc1ef91d907e6079410d827d02ce093c0504167809e15b41ba81bf0ef2201c1ce80d702ce3eea050c3f32cda125405080d781a60a3a050d66d01ae038475380a108221434133d6b708650996b6b880a81433eec1f5804f0ada00cc05f84011e1602843c692eb073a059e1d991dc80df01d407391d7009e15b41ba81bf018242e40198ea107be476497391b5049e01fc2d991dd022a102c05f80d31f760ecc03787830f0e1f4497580830eea1e3c77c839d01b20284132826702ce1e7a08ac0750c864782073c07523c2038475383e123be0f7c8ec83f121da005c02f83d3093a068c28794ea818301d48f083df23b203048c0842501ce173408a91d707e243b400b83d28b9b02241fa83d2822b01d41f091df084a0f7c8ec918101ce04540468df307a614ac29183ff0b4d04561f0807523be143c0708ea723ba0f7c8ec850d01ce4a0408a877723b5039e03a83e123be4774287850d01c23a9c1ef91d9092a126c24e84dd23b6039c1f883f50f21039e03a8ea701c2476c8ee85cd23ae013c22a88710336119c0738fbb005a0ecc98c8aef101e02643c5806e90e347748ed8ea701c217343c8d1d70eef11540d180e11d4e4c1c0968fbb23a600b41d98207263219e643887768b9b3b6cb4990ed2ba6049c0d1442580ea46040708ea707c2477c1ef91d9084a122c24a849b23b6173414b92fb23ca19248ee843929d60fac1f891d70ada013c22a90d10741173631783f3080d10960df807507c2477c1ef91d90ba6138c8da85b3084a173431f8711080e47941f583f10a8e475c2b6804f0cf2476caa385a38a5a14942d14679a3ae0dd432486788b9b109403a83df23b2174c8da85b307c2477c2719281037e0384753811523b60de42e6874f0e1659c48f283eb07e2151c32491d70ada013c33cd1dd10d2115440383a08b9b172c39d8571284e1c62212c3e100ea477c27185cb0ece109439d86c70e31109603a83df23b20f848ef8ea701c24a042718767022a476c1bc85d3236a16cc03f824f09ca05940df837f0e9e170c385967107ae47941f883f50042151c32491d7188215b420887bb017e5a643c68fbb005a028208ad6b72a8d030603a91e101c23a9c1f091df07be47640e385750182476c24a954725021494b5b865f0c7e14342d1933909c503061ef807523b20f848ef8ea701c2478408a8425018110a624d9670884b15d496a80751cde10e48ee42978c8616aa060c4130aea4b5403a8fbb018239ba08ac575022a0a5c2918df2852f015401c944100f602bc9834115826a4f449f985a881cf034c061c6430815030603a91db0c92151c8ee83df23b2148c2a9954f224a475c22a804b07661094214888f040608348c091d325ea190c23385ab1aa21abc3c84075ace601d4060945b218903061ef83e11cea15041ef80751d164de474b83b52ce6424c0608211217e5b3cb8890c081833a5c025802d0a8201d41f090c31c0a380c1ba8413092a4de42e99093216606f412a821100fe16cc14b96cd2d9e1dd406180c10106366408a80e70f6910969758835073610941f5848b07a110a601a95111e81002622a856506ea1acc21c864908520024002839f10164bac403887310ea21a42e686789d2f01d41ef8e8b1d0a59cc85d4e8bace642f2742d54f07e24b64006800f29f60eaa214c6490aca151c22a86b3085220dc41a877b111e3d9a03ac0751ca70044970410385a640d203ace8b020601d2176c55b0d1501d6742806526f203f42e5945b07065bec97082ed23e644ac03a91f48207394c74581031d0a4de41ef83e11d4639dc894945b23de01d61db80749ca73a149bc83e1225e47e474b82d31e761f0c4398e5328b647fa745c10307be0f847458ea323e61104b7d91fc9d4747b473b91f89d17040c1ef83e1088e10ec7458e971cee5bec8f84e97adf64802745d6fb23ed040e292838280eb150401982551e1e08443e280750f521e2404c8073000a040a742c3df07c239d273dc65b1cef12542194e758706326c97085231f8a3efc00783c31dd63f02737c54f0aa24792729c211006e1acc97f83b70a3651a2717c2cd056a432270ec4150e5632c26fec6a12d49379626488b69bb350cc0634c418ece18bcb794aa58a4614cc34542978422524a0f5c18f032e07ac70e8175052e05a46f24297852e54e40e18369154a079c5394297852e07ac70e82b71cde3aaa4b5cdfd2b96521c565429783d6387479e82d1052e1d0439c87190dfa25ac72981eb1c3a3cf416880e106ca063c0cb8de502ea05a45578dd91e4a4bf475592e3062e3a5a4b5cf3d01c21d0439c8ce32caa07ac70e82d1052f07ac70e8365031e065c7178de483d703840f593791ca507ae070940b01c23cf42a5836506ce4cec755864b056a1d0439c83692b2e3cdc38c8de50e0231d401a8c371c7a25ac6318c41052e1ef43e381eb1d2d399e06b84329ccb153431a85f09c7b399c15a87d10f7a4ca2705c5330865376e27e94769b4751c41564d8b8a4a17c2622c64901be39da621c273268d30de2a590c6819b))))) (q (q (q (ReplayFast.packedGroup 6 0x2672390c0bb0e413c2e167912c9e07198c2164eedace605da773c31119093b860d8947a9daf45148a74ed1869625aa735c96b2b9639aa765c1b12b513b168bf8eb3176211fc5cc4eb3890211ec5ce4eab890211ec68d4ea38dda10ca717cea3059e38ba751cea3214a0ae48494ea3856e0b448994ea1968a0ccc5ac4e978e261c343a74e8b87fe43e273ac57b0d56537a737c1e72311399e98381769c0b0574af84e03896a13342628afe9aa315ec34f94de99fb132c2628b9e80eb46f403a45b78b6e16e43a74c418aaa2c5632d868a95ab43ec84f82bd2181286e3b386dc92234a4c43bc87715aa0d2c67e487786622c52438c7670d1521be32d843290d3021c04485c88faf1d0c39a86dc8f3f58bc8a7854122991e4633f86810a791e3e98792968f1b063409e478786a233aa3c1c47d08de2e923bbd20d0872485a372d0e308864372358c57b0d3e0eba28ec51d053d1a0e86f844724c119e632d96e68cdb28741828a1a81b30364a5e461d8876539230dc3172a7e088a21ac7152e0110ae9b59316884f42bc9704423823e108634f846886d719bc91642e7860e316a16ec1ad2ab5059e08e912681cf1aac9c5407586d64542038c49501f101be9df8260805b003c96d400980ea0f848ef83df23b201bc2a08071001e023c8da81c1049e16cc0b391dd0012143c01691d706ea0ec406a840908220fac30c80e71f76558c407880925d6201c3e3887d10ea21a478785e10b2a449433694c923c9039e00480d5261201c2060d559145500b628783f101aa1022004c07507be47640388089011a005c0708ea707c2477c0d1800923ae0fc475b81ed0756118c29583d109361d3c2868645080d002603a800923020b747dd83df23b201c48ee801f00de0f848ef838d005a1acc8f28e7b23b61154173402d841600b42a09330801301d48ee806f05ba3eec1db83df23b201c4046808901c23a9c0d1801f001e15041f091df03ca039c8eb8421224a030410991d329924d648f2852d001239dc8ed40c180ea0b747dd83df23b2039c8eb804b23ba01bc1db802d0182541c3eb40c180ea01bc1ef91d900e2023c8da91dd05ba3eec07391d700960dd40f283b7005a023404480e11d4e068c0b385b30382007c00b807d0a82030421584272ac62e0c0fb852d101e201c1e68129086a002c3c688688843150410896cf2d9a558c3e880c085bb01d41ef91d900e202340708ea7001e034ca0d41ed87e23afa0b3c5670aca460407391d680e301bc03a8071230207b47dd820b009200b41ef91d907c2477c0b391b50ace15047508ea523ba0edc21084230b32166c30e861b0d761ac403987830fa24b4cab281ef05ba1fb443789110dca1942211c07503da3eec03791dd076e01c48c0820b009200b49ce442180ea07b47dd806f23ba0edc03891810416012401685670a8210848f286b3273d108603a81ed1f7601bc8ee83b700e2460410583df23b20f848ef8167236a093c21082e707e2102420382851645108603a80e11d4e0f848ef83df23b2143c21084950b9a520c73d442187c201d48ef850d23ba07b47dd83df23b201bc0389181022a038475382e72a9e0fc4b49960f07a6376c3a784db0d3e1a0a173c075076e082c01691d70cf236620f6c06f00ea01c48c085670a820f848ef83df23b2034c0f683d307aa102c20484950a56148c299861909b647748ed90f923ae013c1d8845500120e7c8f292eb0d0621d4357859483db01d406983df23b20f848ef806f00e246040b391b500fe159c0df83eb07e2475c027842105ce07b41ef807523b20f848ef849d0326476c038918123ae013c1ba806f02ce46d42d9807f0ace06fc2a0880710d2477423383b108aa353452b8423012e1de2210c375092a3bac29993bb217200cc210880f1cce002a210c3a108a610b2173c07500e246041ef91d907e2475c02783f507d60f848ef806f02ce46d403f81bf06ea03847539307217200ccb368779100e07b643b83b123b9059e08a85410b8e4b9ca748df31dd60fac8eb816723b6098c0f68fbb23ba0ec4004845523ca3f1c1029125007609640f141edaac64bc40f6407180ea0f7c8ec80e723ae07941f091df022a01bc0708ea70eee14ac9d88df307aa143432283eb07ea104405f80d501a6068c9528fbb076a012cab18421101e1f5c3c5842b00e207dc10982e723a51dde037807507be476407391d703ca1ddc3eb87d10f7a10847dd805501a65b1c03d912500724ca416690b8884320342b283750a820f8403a91df07be4764016804b2ac636641f580a925ce0f4c8da8495038201fc81091db08421dfa3bbc1e507be01d48ec83e123be0454215934703f2510402380191f7603043bb91b50b8e37cc0b3477780ea0f7c8ec80e723ae01bcab1880f0f8e201c01683b50aca0dd40e3854107c2477c0e0824f00fe16cc787877910d2449432387770f0e10cc3c6d1db291210842118d4c8f0f191c1bf84950796476c29e86490aba47923bbc3d3092a476ca4484211a6d03061ef807523b20fac05492e7018110ae03a826304da030677c91b480df01d41f091df07be47648f080c1217201bc8c085750c86169c29185531cde449412a88890f7a1f4441a842707ae3bac245966d0856476a213c3df00ea476400b808f268e46d4212c2631df104562e1849b07ad039e1f896c08143) (ReplayFast.packedGroup 6 0xa52391c2cf059a43ea2ecd5450839173e7688e6a883b495420e923e8a6b494491f83dd20c9140e29c85270d1510761ef906486e726dc20483c11f8a270214ac52706f614bc1be829525aa53d214ac37b12ae0dcc7f19149052a244c1bd81cf042224ac2819252852b0dec4ab8539004e25cc15491dd057a0aec14a925721b610744c045038a4e14bc2d385a90502129e9fa8dfc883b14e40138527002a1a2ca2e811086e7149c00a92da813b1cec39886d8812b1cec38c4023812a26a401188e7004e0dec00a84cd094e25544ce84e50222577a011c373136a107404e899509fe02c41be837f07fa008c4bf943b134a02544d484b513223f1c20189ad0ec2140c42e88510e860e044ce88b308ca2682011c1b300460054a2e95ef28f502761bf8373136a50ec4d2841d036602544d489911f8e0e444a480230a6a0fac2e7897f0dde51e40aa809d080e08f479793cd133a20b442185d88b9f0e444a4837f06e626d4a1d85cf1349187e25a9592813b0554b85409593220dcc4da809d134a10741c88949080a10044d6899507823cbc415881f0c3e239c26180950b960f8a30fc373136a02744d28391129221ac4bf85cfab2612ec4ce441d87220a3c1b989b5118a413c20e85cf132a3d9c0ca818d03362644391861f13391c8e1bf83812ddd187e1b989b513523f1c25881ad0a0a218442185d910be207c1be8381134a13940ba861f01fa1cec226846d082a268230fc373136a1da438c93cd0b96249c04d83e88bb312c41bf83810cd61c2c22884af01fa55aa2e7c8c5083a26a40d6904f09620dcc4da8391129214e401384a7134a3cbc1e09593105620a44bf885310ba142428287230eba22444d888e728ba267415486a10b9d129e1b989b506fe0e04a2784fb11ce25fc19b8954883b413c1b989b507fe20cc4ca4393835a03221b9c39311ce10741b985df124e175c4d6837f0702055ca2784a686e717641b986fd09c5176620e85cb1261173e23795af1341107620e89ad07263c941b986fd0b9e122c27145d5835a508c28445cf883a26b41c988e706fe0e044d2944f02ae25fc19e8927094f0e4c47383910dfe008c29a82410a4e18f49ae8260883b1bf430c829b08390dce1c988e71f8a269425383ff06e62652253c6fd135a0a6c2eb841d933a1bf429c852706f60e04345961887271bf41c9863d05350e4e1c981650dfa0dec1bf838107b613a4a27872e87270e444a4837f07020cfc4bf944f072626541ff89ad05b210044624393934a135c1c889490782511c9c14391894e17641c889b511ce0d4c13f892687233cd44ca861f013a26941b9c3c1132a0dec1be837f070242f44c8409d89b623ba04ac8b906e60dec1be837f070224c426d899d134a0f049189245247a41841c983910b9e175420d841d013a02543db461f9e6a129c14184068bb3129c13f84a70506129c4938ff9136a26b479a89950a4e14d42f981b306fe0e0448793f720f6513c0aa89a5217e1764297837f0782187c78f915f041e09b4810964ca0f7249c4da833d12fd3fe6253837f287626944938f35132a0a0c4d6890f27ee430c7fc826d0bb60f048af91c9048e41ea861c5270a6a17d27fcc37f2876269406985db0782467c8af82031ff142fe9fb890f135a249c293853506f614bc1c089b50be6176406991071f5e4d14b0c899ca1770ba40fe50b3ac660844b1d509b85520c9a810c36904e64d640d148ef86fe0e0484d44a79e6a2654462837f0702129c477897f289e26941e090bb06f60dfc83048efa16626a4253902111de23141bd80992a1a2672810d0b31352231479a8995094e20cc81089b4a17b48c41c79553134120ce462837b06fe138426d88e710662692810d021067e239a810c4b11e6a26547e289a507823ca442a8823257e4082859d0bd136a0e041bf90b3134a513c4bf833912a942f61c0837f21662694a27897f094e13ec473833b204142ee04d9020a16742cc25888c5035a140479a8995094e029c24583c12176172c85e83e70136249c2f684e2a17b2074411882910c6560c1f650bb9e6a26541e084a7118a0dec1bf8281124e4fdc04d8ed704a641ea859c4a7209f0dec1bf90358c7a0f6a810c281124d3c9679289909f8f11ec4ce44a7894e243a7e2c4dd17c1354e2409610894f3efc2538d53135a26d41bd829b1f83175c7f44d539aa62312397c33f12fd129e79a837f07021cbc4d286ed094e136c206472f918a1cbc6a9c06b132120ce1e0809920c11cbe24589ad1e6a2654053837d0e5e26a41e0943910661e7406581a511ce1384a598d529f7f007400a807a8e5f1cbc4d281ad01964b1c431941309662672397c37f070250ec37688e7094e12c426d89a901321cba79ac61506fa0dfc05d83fc9e4b23bc4c28f351e493d9e1be837f0c120ff279ec37d0702554a79bc38108f611fc23889f9084627a279ac63d1e6a0dec1bf92409e6b2f8426284bb13e53c96477898511f611ec1bd84c524a123be1be8cb511de52cc47c48ef91d60dec1be837f07fe23bc1c7905f246a0f749184cb58ee252625f0c1571969261647b8145926218f40a289db12624f1414d493186f60dfc1ed4145911a055c4eb8155130a1b9c0ca814506f60df41bf8f25126212d41ed85cb133a06bc3b2833313c617b44ef8be1139a0ff42fe86229e4b22340aa8985065e)) (q (ReplayFast.packedGroup 6 0x24de4a38099034a194c49689370bfe029c1e08b56932322fc45d809f0ca7176c329494d8a52004c26d88d3a5b20f6a329c1c52066072432948cf8a6e14a42fa893b038a14a40e4801325b2038a3aac1c503921d54467893b13fa026c2ef86e28eab25343aa81cb03922644469835311761cbc19e88c0932307140e4809b0dc51d564a68947117e24b449f80a70eaa5244445883128720f0449b895d12460ccc49248fb8a6e251c01083d5050602bc13f88fb03d125362ed85d7127d23ee29b85290bea006c0e285310392004c0698eb725b2169c47d80e3120523ee0e28ed70a7614a429b81c70a6207248838f8b127624a42c88ff7040623ea4a3c0bb0c2a07a2423c84711650df634b837c928314a429b901c91b3250446c49438dda1c6a46cc947129a250c1a588d8928725344a389910666250a4c8c1cb03921cba4a0c947039607249f28943065a25024bfc6430b4925760b0895c92df25bc19888de92f3183c13e495f8ebe5a8a29cc539292d232e1058211221919a613682888c5718ac31c96b089df4f8427744a99cea4cd21e1c5670a8a08142cd41a1802a12a41e1852d0a7613fc0d0876d0c125ac4b5b94710d3619a42929349017202d4a2c88cb2dda0ffc27148cb831a59e21e1c4a907fe02ec05c80b1016a25e41fc83f512fe0f0a2eccc771a1e0ce466e43c3802a0c440fb82fb031a065405186af07862644a2c944500ca01ec00893a302ee17646848b8b14b6333462796a303ce1c9c46545d9896222dc6818d0512be11bc2ec49919386263c48989ba92bf340c5b993eb18910f0e0fb9379130a516cb3992e107063bb4b7d92a1002214fc1e184b105524e8c143824312be261e64888b718ed25fe0c6819512fe59cc0ba4985807a01ea4bfc18d032a25fc09a8174930311c420e497f8336063400a813b28b225fc32194f492ff25fc4f3847113b125fe23d847513a525e60cd89788953066c254897987f25a524bac07b007a40d2254c3f507fe12a405c80b1033606344ba863d09ca59cc1ed4975827601ec01e863d12db13941ed495f9ef23a3c74993752662255e105910a8def005437986f72d851bc62b69636897f10e49254437888610dc92744ad897e13542648d84895300541fa895712be12b439d86f50de25b0c4b686f9017602d4120876d0daa13b42544973867e321a254c19b031a0654254947d0276532c1308195188212a24b6c0bb01620a1a256c3f512be065425683ff09d925860d481a7034a292a4afc6090eda02c405c81a1033606340ca84ff0dda12bc3a796b70d3e4e8c9d3801100f604ea4aec1cb03921be41954957816202ec4aac1c503920a1c4a5c63d04c1252625784a90dda13b249ac015033602d405c8141019a04f2498c931068a0d0c5834931994e0d2c55a492b8ec65092493c54d0be124661da9208922b18f420e4913898a22da47dd197076a463a1bdc69706f523e63008b392c1523de4188f2e8bf31c542fc4803a8a24f9c40148ef9eba3dc2465c80328ae229a29cd2c9100514be35082f68a4f19cc18588008a071bbc9e644a78d260c1435f43918e761c6a1c0d25920d20f74921437fa4c6491c1ef906c86fb0dec423970c86f7105422c429b868a085214ac09920c905161878864804f066c1fe401d860a219200ac2951e7a0a6c1bd96c906fa00541bf89fa802b0df414d837b2d92276c00e88fb004e005447789f3097e05121bfc29b06f65b241be801d094e23ea1bdc8f906f50df61bd846f003a23dc1bd846f0a050dee00e837c828b044414d837b0702008e86e843b249500761bf829b294200744f48be113ca2754259814512ea24544af82ff116e008a0a2c9151bfa4fd41c8895f061222da00ec29b29422f840b28145130a0a6c293837b002a0e0423789f312c2105448c92db003a0c446fe93f507220c2495d921e803b246414d801d0a5e0e044bc81fd05fe14e490f9165234604d41018ffe8a730dec1c093b72576464c09a82031fc1051614d94a117c20dec1c0814508de27cc20a90d9088a492a0a2c29b02890dfe1bf88cb05362f8429c852707021a240a2847313f227dc9e289ff12da3162487c43721b123e647c89c908e626f247cc4792cfd23ae0d888e782ea238e0c9813c919711bc23b89e0918b06c4a01450380460d0c4ae44a78696008a1bec8e711f10a6e79e88c5053623e41be89ef00460d144af437f921e27b21bec9d50a7254144f4847d13da008c013895f06820cb449a8987282e517425382a88537231479e829b06fa3cdc23789c486fb276c23a89bc86e7029ca14429b8536541447b847111d50a6e14d89e308e2272a14dc37f07020a6c275944f00460ccc471429b86f60dfc1c08fc512560a6c20283ff06fa11c420a837324790df6011834512b90a6e7e2892b06f60df414d8913124e3cd420085031196277c4de894b0eaa175c9ff94b700464e64401450385360dec1c084710a06271a495c9d708e22702281c5d70a065862493c37b07020f044e689cf082a175c926491386f60dfc1c089130bae27ac91e491386fa0dfc1c0927d08aa499a487d629137d231679e88c511cf008c1a1895e918b0594011834312ba11c4aeb48b98132386a435c3c1270520ce141807a905b06643a7482b8c7a0a423f3c6a105e51ede18b829f0fce4df2397c15506450a5614a80d31f7e) (q (ReplayFast.packedGroup 6 0x6047d141b3837206ca301c4750c05220e3b295fe8ea3198c490468f806a30da311c11b2da116b601d92ce83a313e40e8453b8d365a5a29bc01504c6006c9fc436f99a635020d9d5f71d61060e3a9946a83030834b18408589a65972012c32d290d008600a81810396072401293e5010a248c1b783170a6e14a401086190bea22ec46181b30a7614c4009818309be4b64b4d8517a08e470c1ef91be86df060429b8529004218642fa81cb00264b6418cd1e300124142042c0210c3206040e285290a6e17d42ed8085048a092c819402186320dbc48d88c31176072c0e4802527ca008429b840508060f54a1d890b00360cbc4d389930c3e268a1b7c3190302230c45d81cb039200949f2801b004214dc491893b080a100c49c892d07aa50ec30f89168633060445d88c3036600942948537002625040c192d906de138418c436f830207240e2963f12750c6600a81c50a7614c42948537004a22ec46181b3030225040c184df2d36004c96c8ed701a6071c0e486432c7a3e244928939125e0bec489418382fa05ec95883db28161c7a0c0c8c30396072401293e5050a23340c0818313160c644d541839176034c0128183287607140e482610b96006c29481c7002618042d688bd06de138428b8fab11e6263c96c83dd0b22490a2d6c01b0c02172c0e581c72c860bec18488a686df590c4d389a3096a188a0c1c015004a22ec29d85290a6e14c4958969b09be5c2a0c0c01b11860a140c189ab0c02233445e8181038a072413085cb0396071c1b787610ea225c4073811d1bfa0be44cf89af0d1e11dc442436f91762324012418380360dbc300818286df230c14281cb039200949f2898b06330cb44b1418386de060446688bb004a07140e482610b96072c9f2801b0ea254140c0801b2c16220c9a8826906de06bc0c183630396071c4c489770632047417c868f0b59233601281c903964f94485890d065a241a464d505134d22f60e581c705f64f744b882ff12a5229e9ee88bc8e4f06ac3c992c726a21ff4453872706e1230e461801b04c6255245dc1cb039200949f288bb11c2236c19688e49177072401281cb27ca22ea463c76b2831230e00d8263051d22ee46188bb12f9230e198833712a522ee1a189508ca706a49b74085838a0724b279120804b194c04282430049194e04281cb039226cc19783470ca6263228bc5290a6254ba042c0850a2e249449f8333124516d608e82f88a2f071429485370392098428b801b04c618f41474517850a17c2042c0851366072c0e4832302aa24041a18968810b072c0e4832302aa0214472834511b5021600d81cb03920c8c0aa88c7117623240f3895d038a071c1a5892504c2233404288c3204902160e581c70392234481c9037207e16d404285172032565c81e48d186962494461c5290a6e17c404c82851185233600a853b0a5214dc298969a919325c41a588de918f24341a588d49177072c0e381c9064a0c8c39d95028ca71cbc480402586a60d3c46d81cb03921cbc45d401b8ca6006c46c8947004a26244d3832f127209fc140840c8ca7236447d8652918359a48c348bf840e443245dc8bb123e254419e8968917722ec19c834f124522ee49f83351319194e45d88d9004a006c4a381cb038e0724206860b050209f4329819b255212c445b82fb05e222f4184832d121522f64838303129d22ee45d88d9038a071c0e488c3121a26ac14086430c7a249404d90272c7a40ca45dc8d9128e006c789488b823e5a523f3c3e1220d194e0128653124a239419d897c8ca7194c46b83311245194e197834711c1193e053895e8b4b06acb0641e9947e228a012c1cb03920c8c19281950e7a07a200dc8d9128e008429b81c703920f5447d80250502182c13e80a3032a06340cd85a50c9e22fc45e86530fce027c45d888b11a222f429b802107aa006c0e285290a620724009950125b2231c03d85a929e2164c12391c6911722f400d81c5038e0f741e088cd09ba190c4ba8faa8fcf22f400d80130fcd193e2d2801b0026193c492890d01361f9e321807b11e5193e0e581c90c9e240c1a4891d2d5a0cbc485464f8c9e194c29d801b0a5214dc298801300f616a4479809b127a24a4035895e8ca714dc01083d5003614a4009950125b201ec29d81c50a5214dc0e38531039218f4321910711e65a547c583df126624a41c792308c9f006c00982fb00f605022d2c1cb039224b44c9834913a25ab41978982804b23ec4a381cb0a5214dc0e381c90c9e172c2f893e52a0a00942d28653117623f447288d5035617fcb2182fb061e0c0c47f87e711bd194e04c88c3066223022d2c8c9013223b2012c1cb039214a429b85f127ca251c01288ed13260cc44c140258396072429485370be24f9432985a5004a222a479c1c5038e233e85996351eb1222e294801325b207140e3903d1ec6080c815402585f614a429b85f10b9614ec0128013026a4f1438a84db25b210cc98d89dd11e626643aac5ff235d169629485370be2072c0e493e50b96006c009807b0396071429481c70a623e242c185a50fce1d5444589ab060625ea445c62111161e6c46788c311ca029c0d280c8919f0c0c4b74755838a071c81d902904063d82329c90d11aa0cc4485464f8c9e23ec29b894700420f5429485f50eaa233c4a69505132224dc46b809b0ca5) (ReplayFast.packedGroup 6 0x18b2315c04d0c552766026959493af013473345b7809a16da133c04d04cd27560268ee093a7013474b49d1809a2a9a4e7c04d1b45184e0268612939b0134ac849cb809a5c6a4e4c04d2c25271e02696b4938b013472849c1809a5a3a47fc04d11fd26fe02696b6937b0134b5849bb809a5a4a4dbc04d283517ae02685ea936b013477249b3809a4c1a4d8c04d1ce526be0268eda935701349b946df809a1b7a4d4c04d21e126860269470933b0134a3d4995809a520a46ac04d11a925fe02693a0915b01344564955809a4ec249cc04d1e95246e0269362919b013446648ab809a4bea44ac04d25e503a602680e88e9f01343a741a3809a068a417c15709be22323a2c1b1277a04f239fc04d2d6e4c12382c9010db119ee026894d075516663b796de89ff079c05444fd861e347a27cc16904a20b5a026c705009913be29685250b4d0e2e648847719190bd666681e7189d067e23a8d72832315b43dd404d83220132082c7bf0ef6549a026c19f1b660bd472a84f909fe13bc08284f909fe0e2c02682111baa151498687bf017e1dec7898598833f36cc27e84ff0e8a55d46f741918e7e06446e096fb1b4d06460cf819102760bd46cb854b020a55bc6d88649087220bc33d88950f8e369c17a8d97020a565c6c893291b7920beab78db1087220ba14fc655053d20be08284f909fa328423b8c9c8e9b09b4130473f8e7e041427c84fd129d1d1627c84ff29d51cfe27c84ff076e13bea758dee891b05a4539441f8c92194217ac9a92af10a4ea1f828127ad06662968688820b041420f829303320b346ff419983320bd46cd8e4085270bd42a78105083e1b440cc82932796362409a8e06883f0bd40cc8105052612346cb8d9f059a19746c88955083d123624682f52af203f4417448d85ea066408282930da2153c24693cb1c6d123617a848d0406153c08286d105264f2c4ce8e68891b0bd42a781050da20a4c24693cb1d59123617a81050da213ba17ac19905ea398c246945b1de11236166841f1bed0bd60cc82cf1c820b3c1688dfb2e2637320ccc19905264de475341998e7e0664246832905ea4de477887378aba246a246c2f5091a157412c81de891b4de477842f585a226a49bc8e0e820b0bd40828ec3059e0b4471d848d1c11041617a82931d3e067c3a28737020a079417b92b913560bd41498e9f0cba1d140cf8737020a079417b82a900220a9c2ae874d259d1cde0cf81910e6e04f23a6c73f033236a239bc54f05ea0a4c74f865d03961d3439f819f0e6e06643a292b92b1222ac17b429385ea0ae415b82b512720a4c4d08e08927338b473189391df50a4e60e819f03220a4c9df94cc852730742a786d105262674718429385261d140cf81e505f21b441894939a77e398a246d3bf09191e0e368854f157e14b44bf44ef89f213f44ca84ef0f062ec217ac2af05ea24e42a992db002226bc39f819903be0964194958b281a0b0c70349af858a0bd449c93bf058638b249cc2f505861232455c93927950bd64d782fb033e06443a282f503ca0bdc4d842f5935e0bec082854f135626bc17d874d0e7e067c39b81990e8a22ac9ed82f505ee19749e59589127324e429e898904660ca24d8c8ab027926be16082c51cc526b601c811091570bec95c88ab055e38da4d5c9ab059a0b0470449ab9c760b0c6fd49a9a77e3bea4d3cef51ab126962c68591150924be4978af89347097c67149a1a81a38ea4cfc30f2a31267632193d6932b13e427e84ef1739264e57e84771609264623c8d70931f14cc29285f4931b097c2fa404d8092012c026498b88fa4f624c4c3110d4237f436e857528824d1c09f92b326c1260e15582f892fb4b841c1800d0a420eaa40ec14907820f9440e882910a20fb4395849292f7132c45b49778c2a13fc1b48b3692eb083c1068ff6917739f445d492fabda2b6a22cc69708b118b631d862c8cfb49ec65e461b8c96151c38085b30cfa223c3e887e50c35048e497812308cd25c62a786d11ba125be0b086f929f20c9c4a09323289d130626584c1195d25a634f86d892c735dc787495d80ca04fa4aac6d1157d22e626688b892a7230c09d49518a9e1a2a4a7cc8d192211bc645494d80be3aa24a3c8d502ed250604785c7047924fe0d893c302e924f615592a692770ffc2008290927307949d88575020902e605c8028926f07c4a2f493383622ef2497c465197a1a8c154400180020014083492da7260a04a854929831a01449a649258a6215d42b980630051248e0cc971692431bb438c491f8e861cd436b491d8aea169a48dd4c72b1500be0178072908f15dcb484791908e0dea00ac0150f21245e00a95fc8143005405040cd802a0332486c0152dd9242e00a96ea82b700540ad4187802a061a481c01519490f1e00a83c692030054b5548ff802a5a2247ec0152d8923ee00a96c28bcb00542f248f3802a586a048c015012123b600a8e2091cb00549af48e1802a3ae246fc015293d236e00a94a291b30054a2c48d7802a4e3246ac0151955234600a93de8f3300543cc48cd802a4d9a0a1c015028505fe00a817e919300549a44125802a0492461c015258917ee00a85fa80530054014453d802a14f245ec3df232122ee0e18e59041238e2453c69f298520b60cb882c897f110c25f486b898221aa3a4c74b0e91221605394368303)))) (q (q (ReplayFast.packedGroup 6 0x1bc61ba86f089ff2f848b7423b9ec23e3c12a8fd882bb094482e41298476190c094815d0d421db412180d30c6613fc0ef855d06221b5a45dcb732c122e2a27fc76d0bd6090c1b796830dde27fc19a834119b90dbe47790271f6e0edc8d8423b825205743b68243050618cc2f585c504760c74a0742eb878213fa0aec24302ba077c2ae82eb0c8604a43b686d50e761c64b4142eb82ba190c069824319c604a4201836f049e30fc175436f8506090c5ee415d82521db4202840302ba0a0c06986430c66035459c88ef11763e8c59a86c906de0084a7e81e503f207dc4a681c30a56003400b805d0e9e0f544a983db02e21c2c2764b358daa1a740fc94fd16e62e2c45b897b09624f3c5c848bb9f8e20e65a48b7305fa2d7a175c76d0daa1d1c175415d8252100c0698643050618cc06a815d04861db41b788bb1f7e4b9c41c8e0706ca534c7b395491dad20e63b6836f0daa1a740fc8f8a86df2d241a08b7282bb034c32180d50c66034414181290eda100c41c836506de057459a4b4b86ca0c6c76d483984863cf47b38f6482bb090c70385c5047a08ec007815d034620e475f92d71ec92cd6069864308061014094876d050618cc06a836f01a21b54b7087470d3a0e9c0fc8f651f162cd45a593651da204ea5a5c1c9025a03a402081a300c6022c0144b35969e2d0c59a8b530c062d2a7f7d0271f6d3f1e109820d223e3eda7e2cb87170a11bc5c54fbf848617147c5823d002e07da59cc8ef23620ecc071897d16710bae3b686d52dc20baa1b7c6dd0db64e1c3a3869f2df626ec7b241298486034c06880d502520dbc0ee803f270227ca1b7c1290626090c069836e9ebb095c12591ba849f399c7da824f1bed248e272892109d90dbea08813e8643399c12b8df68253034c20184050506034432186330c8a03541b7812913e623bc8d883212d822ce465e83b31a810c86a7e89232b9d0bae39d89ba82530d9c1218f5d05f60bac09489f301160c840aa823d0e9e26ec29182e91f163dc41c18f6482530d9c09486ab03460c843a749d181ce5b0465e42eb86ce08ec4e885c505d53d769bd89f2900b45b41098f9886df1014402831306dd25360fc957303ed0dbe7ae836e85cf253410a830f05cd0dbe7d191b106de573a7d1d64d1f46093c88b4fa3a0520924822480581aa191432180d3050610141218313117625347ae95cf100a48927c5d10704a6095c8598f589ee32dcc5c58a7b099a22da7aec0d501a64d3245dcf8911763d74a7683211d3d3d9e11d958504713d767c488bb1eb93d96a788df704aa399a7aec95503f13d36291838295b30cbc1a48ad89e970d1c1a9833b19d53cf611d82390a56571a79bc7690e313cd61a0834d069e2ba2792cab3099a3242741c3b31d051e360cd878c816f06340cd80b7028204f401c807a9e3f11743a74f13811608fa77dc54d0be93bd64d793448d871d6c3614ef18e861cd436c4eed8ae65af2772c747033a11aa770c9010da9133e26796009db7068c768c0f119293b0e37c93f08c571554315868a9d7326f49cd42eb85d61d3a758c9bf274510ae21593009d5b01341d64ea9803e02f2753c9bd0d1214843564e9f80ba07da74bd323249907fe0ff82a89cfb1a943a74e7380b207f2735c7670bd537060ee81df001a3702734c95503f9399e82f9069076a3d8a091d3230245376e68a84b51a2d2076261881c96af376c353853c965f478c15d90e095ab2b545ab8b2f22e1398e299823e9cab417c1d890689ca3450c1d8914c9c8357d47b54e098a5638223c7d22f0f1d38ee4df8e37932a4e8a718c447088a4972716c8470755388686f8f7d076a4352352c6a90d4a14f270dc76704c6006c36486130029383e2e1874e9c1314cc3564e078d921b3c3a749d78362275a6ffc3b707623d92231c9a10d19017e02f84629bf7021c05e4df7a4be4c447f44defa0220ec47f74de39a8a579c5764dd592021b5a6e8c09f013628226e6d2e70839370629081fc9b7b15f485d4db3929213926d8c7670e3136466d88d9115b536c61a4834715f136a636f932b09c5369e32d93a88bf315542fc4da3836220e2151c2a30a79367e48088cc9b371c3c4de4d97937a14f26c8c3531a1d362609b812f034535de48181a29ae7232438b4d7191864c926acc3050429347e2a580371bc5334ea53950a8bf717ec2334ccdadb2120a655c7470e721b621c5c38b042932a604680891365329618d8260992b26841544b399672325483a82472389325612482552091316631895c08947128c4164c41864208fa4fac9f506e11c9e3938884986f0c8412049fd93fa2f3a5dec3650dee1d3a1c5cbbd071530761298be184a2421a5dec48108f232a25abcad505a60aec8fe4b39a05a455c127911a966f0574553c159005128fe36c869b055127fe5e78c77065e319a4fecbd908ea2f52231c463192927ee04683d693f3153474047278606079c39349f7831a51524f9c367023a068a4f7c1b7015e068a4f6c3cb0dea5bc41fe49eb8c6a15347a649e98ed6136c28849e588ba125c24c89e493cf326cb39813a93cb1d3c0268eb693c706e408f813c93c314dc13e49df84da250202ec05d00b2068a0f1c03b03c50bd61b4836705ea070a4eec08b0345276e34f86dc929b2d945a18215060a2d1a026c04d1299211e0268846928f01344a3462d809a) (ReplayFast.packedGroup 6 0x57641ea83d30dea381a884d3a32635393618d8e4d055943c608a83fc8d531aa4a204071a62e01c4a4450dd8a56148c2d350d9806a00dc80d50d182aa2c62864c73b0e621b5285fd0bf2a15431e20383fd2187174cb7f950aa17f5bfcac64b6b96d62ddc1998b9ea17b2ddc5cf834b14f942ee1a58cdc88071d9c20150b3959e2c1c1998adc9627063c0ba49a5934a2c4c2c98a82a0f716442c68b7e889349842249258a0eb1484b714d8b8a66362a79ac2cd056a4312768d125056e425a5dec76d177913e616684f8889f13542274983823a260a30dc2b90c35149e2398526926b063449a4ea38dd23a8a47fc1b111fd18ee31d95bc8c3f3cd430f463b868218ea4f6c19d1da1129e3af84a68c9b00fc326460d8c1a27b2830c4950a460f5c00f8525086517a62f485e3004214f24aac1e512a931162208c44a09f034c46540838382020a824c0f72da5411e35593fa9c6306c4b4647c984161f22612d47f184a2c0260bc2cd059e434a151cc17180105660ac82a28dcb411c71886e4a08f494492b844921b540b6865843b2419267e4cf8cc3060e346a810d021205a0d141a58abaa08b0b3c15c912e962f008446c86fe87c70f8c58b8508a06b57ac5735033802e4d1a816cc8106a22b8a810cb111a5a0d0c65b4ff992623f4e68e835115b9199e33394a926d522be457929a9d674e9c2574eab892a559a715c3b3241136a64df846899e32e74a028b769867367c00a8caa854700841518328985f03d40d14991932235ea378c64b0de1236e01088da985729ec5c8834b16e5309e3b686d6958b2b9c1838ac496e32dc46134ad395a630ac640833719c930ae715834318dd2b4e5718e2b15a52dc6b11834b06622dc2613ca872cd629e2612c4d309ae35f260fc3dd1fbd30661988cee97fb456c8174ad5ad7e2b525f3c71f1242139217ac2f517152d5e7558d0d08fa340a151c22d05460c9a4b9c97318c92cae4988c7a8f0f00943c3486b990e21ac63f4b25866233c20f3cb731892079c6604b1981160902551ceb3170a11f45c749ef8a0235040cfc47b0902067a4c5cab318ee0d2c64b4989932a099a4b7cc1517f60c145f248f78d3e286a452d22324320e1490783b507123f4a16dc2db17f51f765ab874e8d83187c816469397f2229230fcaa32b6a30220b3c167036e01744f793468c0753c41668e20880b3044b048bfa8807240477087090e9d0a161868bc3180d0a0e04683d2825301749a3407782520a1403b8b210506100c6058b1b02aa570a141c129050a01dc1419020880729bc1a18b1a85070a1403b812916422c741418b1908062c9458d832d05fa2c7c997896f0ffe23dc5954077880a01da16dca9306862f3a03bc2db02520a1403b8be70c0630146038bcd061a187c5488bfb0b2619cc5ff461f85060a140948bc10806302c5fe815702aa300c30f8bec85b704a4142828300ee2f9c3018c05180e1d745e6830d17822f8c0f382db0fba262216dc6930fda227c16d82b90d7d19ce3ae86730d82262a605c1b701a227ca4c4d3d518311f8619f8bec8c070a140948077180a2fec3b68283178226242018be317fa079c30193d518021f844458831071a51425f3c285025201dc6028bfb08f62ffa175c9bd157d01de03b8129050a2f9c5e182eb2c1240d25fac9f30d4a2732175c07717862f9c0db828502520bacb04811d17b20cb460f8bf497cf01dc1428129178f309c5e38c1108fe30ca5e3c47b08fa30525e1c309061e0852067c3312a7501de3218129050a01dc81a80cf0eda0a0c4c48bc2819f033c61780cf06862a5c5e2c47b1525033e8228bce80ef1db40db8077019e0bac188940f0d4204e436b810d0c6636a4ac542eb88060a0c142812905d62f0eb04830906062f22175cbd9065a2fd44b782ea819f04a4142876d00ee100c0db82832b5a033c17d8309269a27f2067c0cf208a0cb45e18bc7184a2fd45f3847102aa3fe46154bc388f64cbc9a98bc4819f30445e18be518164cbc0f3903280ef06dc0678076a08b2f6423d8bd2a07f1bbc79b5037ac1230ca6d4cda9272940d65ec8c2f86862a7260cc40317f9305e54c834b185d232eb2588cb2352080c8b64be9982e0d2c5494aa3868a0d0c5514be786ce070c0f38be8978b2f1460c8be727a940ce9a993d4a05b2f345ef834b151540862028b2c9f5b070c8108207040236525f5cfad180e0c0c5f55021838636841018e38a0334d6c7e55011a272488c1088fd29f5308341008fa89fff529c2188ec2986307940fc895583862552613cc0d184e12046124c1f81a22672175cbc7165a2fa460f82eb18613fe60688da28cfb19f40734fbfa30a082c7e54fb79e6a2ac41a48ac09f170cec55848df88624c6a31dc32f068e2aba122c5e90bc618ec31b89011baa1c2431641878652056464a832480f301e48258245205d01e61258251223901de010807700f2237c0c3817b026a04ac95586dc9ecf3f5491482112275216ea89885a9e9713342628a7c825318f409449c7938e5af429e46a78d4e160279ed185226a08149094edb8412083c8844c1da2fa08148e04b6586ca068a173cb6505cd2f8601080150e312ce63378b7694eb2a1453a830514f12c362598b0c8dc71b8c125825122412cd660e902e95d309348224ad98a42501a4ffc8c3005203a409e494d9e962b64565833d15d1)) (q (ReplayFast.packedGroup 6 0xa1c1368077014204fc122933527661cecae7941109fe285c5378b3301323cdca059064848b028400e80a1048a338c762904a972b017c1fe4b6380ee1022551c245003923be6d983da803b2cb45988b21163a007459140b791de190c14b82912b5a188cb5980b691df4dec43891a1036e23bc8fa8643052e41d4277866d262a0464ad694eb07fa174c9c986f9213527f64fe8ba108e22e624fec47508f62e52477c643023e4c541484871831e06740a0485783e20a1a402d5cf09fd19b60c693c6854719b4512424589fe05745518b62814334ac7d6813f26f60a1c05086db0fae4e1cabe8f8904da1684151832917de0914148862302ce44e43b3967a848b0084122894d10ad16869bd92b3036205044d88871224d0a8e14380a1027e34ac36d957d1f1209b440293870fae3eb49bd85a1052256b43119315257244e408f832b0ece25345f7960708ea0a8a2d0c287014204fc69586db2afa3e2413681e5270e1f5c9bd876d298617ac34f92b9065623bc2d08857a9861a7c40296070be711ec23a8c20814334ac7d6813f25be02842e5854d0c6e17cc86e85a7013a45fca3240a19f5a4dec7ad80a08b432fec6088be5181e0c0c9908856814304fc14380211a563eb49bd80b704de09c44fe81b11b46043c0a091f5118608d404783fd080e1db42d0859f014246fc36c49fd827e16744fe40b7816e01dc83a91f0816f0a1c14880b723fd27f690c813f1f5a34ac6fe92df117e4dec8d08077262a06dc277811f023247d415489fd2032487e5fd83431525486609f92df1eb947fe318827ca3eb15cc7565019a69e406481282b11f7541d6778854f2b8134ae09f941126f63eb48fa8d2b23fe01dc83a8166a3ff20ac69551f7978634341868c769a570a5c4028bc7050e47d4136829711dd335e668899f08f611fc66b8d2aa3eb0a5c09f94111f113d6e2ba816723410a165e18285179922f676b8201041a22f47ad4fa584023e9211ac23504f947ce27683da9ebb3d740ae51ef965a58245904fbf9f7e484a8e7d13923e1462e8658447242d454e4d7853c917f22fcb105081a8c601e282ed0812b7209f2500c09f01362802825d25504ae4192574c61515d140ee34f83aca023404412b824b239d4046825824d210d20168088805041e47ba7d1d2972aae402a7cccf99076a454a574c0bb04f9081e574918b0426081c82148ef91de3e8a4bcc23312f10bce35282f2a04b081c1d9918e9ebb3ebc7ae82571eb2081c8124f5d8402083412a8f5a95d3416c7b0820b20750db67ae8ae920b905761b6815d227d47c6148828701a209f21b6c25306d91e8e3d18002a3df083480451ed87a253528f0d57b254d477e01080149f5309c4ae848bf9f5222fa7e3d18d228123be7e388eea3b70174a1f51bf8d9a1b1c8df51c98cb21c2c4a8457da86a4c043e9846508ce15f489351bf919a26f44a84fad86d20a1a2f9cfad0a9e1b3436395c10b4e1d3c2ba85f31f5d049e0f081f724f607e409396bc917f22fc7cc51b9985e0aaa8d0c643052133a62ed91b8961b190c36d4aa7864a0c9c1188aa692232dc448891a10b1e2b9a263cb011a2e0cc467944ad895a131c5864c6f98de0ccc65b4ae795ce33a419f8d329fa724c47e98c7a9a5b34b4687835115b50a2606e80df23e50a1e14380770511243e21d923d07be418a011c023088a243a8b1c6cf137a46fa820d04122de458c84f9171202e40ba8e3c251211946ae686858f1a1542cea468bb0a15742ac85995371a3934b61a2834315f121b643683ac99cb351445b8d02991f339419c8d2c84d752d41358c969877323c63b8c3b192623e46444d5b8966131c6ad4b359a06352c1a58aec89ff13fc12b8b34a3432dc4488858f15ad009601285cf19bd42aea6890b28a27151410285670a25427621c844721394106820820525324a2494b9085202e43da820d1ad234246ac8559017208125e629b8978a38b16dc49351c1810a2c02813d163213e11048b846e3a04e1b8a8dfc6fb1c0d449689282cf237b0ad48f25125a2a20ae4892510d8bce44328ddd151229210e48a34ae795ae2b9a436c86d108d46d638787091cf946c62dd8df282b7056c25751a98a662c62617c0f1185d468e3a387390db91b1682786c49ca339448a4519f8ede1dac34349458ede2512438c5210a5a21c28c9c9552881447676b82c7232141ee83d911c8d8b2c8c98f8b310d8a49ba452d1291149304e5918c150b1e304a8c8d01b21af43841ef90d68be715542db87090be546262df83d0a30f14cc1e85183968e58245a951819922582463b4e779dd614cc73b44a3894626228bfc767135d45f6673865d16cb03d40788b65054d459610a915f1692163c649515f8b265a1a8add66f0d15455e2df83d68daf1d9c36b44498892437a8a7c01509cd451601d93b92862157436d4e0fab7e26f22dfc5bf1c1d450e43784208b0f125421743c3878615142c3513b954a5c0289cc5eb1cd144ce29d88d708050d4e1a98347190d44be2e285c11c0d44b61b386a10b6d271e29095208c4f189c4e3512ba56a415a894d2130762482281cd0390012460a81ed199117a40f2890c4cd15f1447e86e8926a0f7164c83d8d2ea23b41ec5be4dd58ece375277dd0dd1df52fa65f48bfaa2370fc4a7d90f8a2331dbc36a51178ece1c6a73ec3671cf944362f78402a217) (q (ReplayFast.packedGroup 6 0x271259ec3a7075214acaa64b29a0ca3d8c1db9068964f36445f440c19ba20302591c69d20752b9e1fa81a282cf0c740b34ad78eda00845de89c4940f57e4b028a06931734b44c54919a42624647e549fd8112068a2f4cd9b0e12211c2f4499f95220264514498fa8de53e4b38493b85720b4485b48718e761602204cb7726662e620f0cb4716ce0ce45c041278812190c00e828124f621c4093893b024e190c204801d050221c40f281c326f619b44c781e0824f483c3218409003a0a0493d88a510e2049c0f281c326f619b46a0898f837227cc74f490ba4263f2c108913490e31db43eb93870bd630c2362c28124f5102632184090eda468c36d87d7270e1b742f5869f0d8a04fca068f8910e20ffc4dd883929ea190c36d813f281a39443b686dd0d3e1f5c9c385eb154e11c41608b4e90e3190c36d876d0dba1a7c09f947d26f61f5c34e93870bd6468c27e883929ea26ec1f88ead095e06c44b646c588121db432187d70dba1a7c9c385eb0db600741408077241e3efc362813f257213f41ff96c916e62cf450f8b8716be0d7405281ab09ea045c4388a7b2a0a137455291ec90e302649d78149028e2e24b7f8b688813190c20488711e0e4dec33681b907fe27cc0a08cd11d7e53d445ed5c9117a33c423f957e917b267c181830f08e23352438d20f0d8a3efc5c78b851e0e11cc5c344098c8601dc43888bd0812242c49dd4f50641242e1f8841c917b007414081e090e3190c9078fbf1d891b1690983b71f951ade90a921107c2415a31bc777241d17d6776853d121636a22c5cfdb05a63dea164c9bd2df10ace2c582c905663e322c5cfc905623e8227ec9fd1f89100e7158fca864347dc5b98b4906162e3a0f0cec519ae07846a089ef2b920c8418784711af50c8627e8d82816f39fc0ea40af95ae2b9a00ec01d064202bc3b784030be902be2c585ab064202dc00e8fad05220a1c0dd80af1e0e4dec09f814113e655742fb876b1276578c75f870d13621ada2c5c63d06430c84b39813e8643162c19080b7003a3eb4783937b027e19b40dc89f305221b143b786db0fae4e1c200957d136218dc8f846c58cda4dec00e81b913e602dc36287c997d63d0a362c58b052200740dc81411e0e0c8405b84011d7e229460992128d6f3e243628b23166211e4594458b803a0c843b880b71f5a3c1c9bd813f0cda06e44f983ff0c660a1c2c586db270e55f44d8827d0c6f3e2497386b71645162e00e80b7064206e4336937b13e605041ff8f071d7e162c668872529e9162e00e80b7064206e4336937b13e605041ff8f071d7e0a1c13180770c323f2c4528b23182a28ac5fd8be5181e1d7c0d5921306e2162c3e493208643516c00e82970ede02dc7d6864321ba0a4483a81bb08020344af1863729aa3c1c9bd813f13e6188c8fa92df2d660c84a2988bd0d6f2ca44c08b268c6f1dbc7d692e707aa0f448f88017093644e2190c3211645168635b8e88864322f47d740b78642007405b876f0b4217d636d863d0522578c38a85f68b430c84201c54d0c6e43742fa4321816e0c8436d96fb064202dc36d813f2afa468c00e81b90ede25149bd938713623e2436e869d0d3e3ab47b2883902b90c86a2d80b7003a190c83a866d26f606e44f9814102365acc4388f0723ea04fc96f96c90ede3d740ae8321013a1c64674945310710c868e488aa846b027c04d8a0a82cf171437d40b7a6f621c400e81b90cda068c08d89f3027e03a4143829702ce02dc2fb898f0ed65414288870d0e2a39a482e85591f12168415492a6816f00740b382910cda06e49bd887103463c1c2008ebf052e27cc09f80b719a259cc19040b7803a059c1488401016d059e09f9673003a18f49bd8871037219b40d18f0707fe3afc14b89f3027e059c1908cd082cf50440ae40b786da05749738ce329a9028661782a8803b08d43118077003a02dc05086db0aaa4e1c3eb887100422d8420187670b7a473a050c287014208d498a811f2b9e04740b382e70709059e11a8077003a21c4336937b20ba17d429581668c4f047c3ee86270e865c24b334b61803a08d403b85f6846b08d41484aa384624e5a2d0ca73068e2d1a195c041136908d631e801d954606c40a0811b027e043c336887126f6368c959801d016e0084479832b0db61f5c9c385a1257251f4193828723e208d4a45817b09c6286c340869d18652cce59095c316352a9e5b08b7705fa2d32551c0b706561f5c551813f0db656b495c8623270e007443880a126f60c9c55391f122721d9c5b84aa7a6f604fc05b832b0db62a8cad692b9270e0c9c98a811f28fa4e4c2578aa70ece139438e4aa7954602dc195937b270e04fc36d95ad25720c9c0508b70954700741484805876e3f72195c01d014204fc1489315023a504455142459d5a0ff200ec2450362050408d8021027e043c479866d10e24dec6d192b316c6182405b817b050e007436d93870eda530c89c92b928fa2a9c34e827d046a522c5f084e2803b091409f94110cda21c49bd8da325660284402801c848b2d8c30480b7014204fc9bd824516661b6c9c3876d2afa17ac95c832b0dc629bc5908331163d2cce12280a116662cb45988b21164621945d0c30b16352cce7629010848b02dc09f937b050e09b41228dfd0db64ae436d940b29861a7ca3e9387064e4e4c257896c848b) (ReplayFast.packedGroup 6 0x57241a18af515522bac47c8af0971b2dcc5c691af14f5302e1b3802516d6035c012825b051e198c06a8c0b0d871b0c08e81710275302e1b384b10042096c2e584ed09ca17bc2f3870d0e2653e4352874f0daa2b4c63885fd13de385a5b5c54d0b56316486e86a113a617c2592c27f08212bfe0b98171034524c60738e7d2601198e823866326011b0e605828e898f4eec24b8f1f098d0d5649896590d86069c198835519e9260e45b8b56926334546258cdf2b2634421aad6430c0217fc628431f86d217bc2f3870d0ece44cc48086130b4d0b5e332946e8597068c18f91b8824b049417c40eb8dda3c0a012c0d70042096c12f82430b9600941aa816502fa06d463992a902f64e540a980eb2a0a5264a5082cb0e661cd418988d91b161f544c193bb03e2018421b828f07fa02fc61282d718751e6615a82cf1f920844902454b9ba20b5e73394f1182a3ed403f854b05ad0d56012825b06aa0b2c3b5871b0f321444af1873d16490b2e165876f0d9614440c791c486ab00941aa80d704b6097c0dc96c90a220c4c39887350ed6047409d8aff0fd639f49808b6b0652065413e828f217a24c4ae4904e96d706e4288876b1b1655ea57fc1b90a221dac57f90aa964b06346374aff864a0c8c39881890a21264e200897395d20a3a488c9e1051d1b0e56e8b0315f623e457f44c7937e4e9a25fc4d309a22a1a1aac25b06aa39f421bc437097d0d561aa802504b606e4b6485110e620c9426386c31222494c22192608d87244492c44c7ad920b2a21ecb251a1d0d569e28024810b3354147402586aa10f43618025010a362c4c9408582fa54b4076825b1cfa0beca3c84fb16d64cec6ed930112e639fcb04402584b610f41aa8c8f004a096c3618e7d087a0d5406b825f010a3d2c70194f90dda4dc497c911706ce0b849808189032a46e42d189ef119502165808085098d1b0e21e835504b61b0c39781b102f6055c67b87f3184a12de65384b7193d33de01086c302fa043c0d8817b1206055c0a9810d25524adc21e835501ae096c12f85ef0bce25cc6788ce919ee240488b8de9124a232267bc3130d4a0be40f8867d1cfd33c625a8c9e92e725cc6504c25a52234741968cf68d8710f41aa8c2506aa10f412d82fb27ca131c70186ed222e1b0a647cca1099a2ad221ec35504b6323c73e8437886e10f421b9256991f097c6478f5b036205ec0ab8cae991f33a422191bd22a131be13e828e96d71d9c88b94790e7a27123f9c7f3160b323c1a2832d19f51b0e26686c290cb36ccb0646c395ba2c144328aec83d307a436144cf9c06470223bc4b71a851026a1a94f486ab035c12d825f05f60d542178cf108123fe40be92b72552264c4ea933b16d60c4417085a31f55102617d842f19e239f45d084cf0fd61024ae78fab0b46264c23b8972932706c474444cf86221d9c267911688ef0bec3f5840913260d0c23b4ba188464c0418949739a2e3d0c196947919e511de68d84771a251026803916b0812080c8d3442f98f622dc650435581ae008412d825f05f612fc1aa817d01de06c4087817b1cfa055c4818cf1277610bc32f8cb900c213bc7d58e7923051fce6378c8086ab096c25f866304be0d5473e896b0b9e33c44b94355897e096c12f824305f61bf47ae8e7d19e20d5423d8ba086ab420c8e5916b252a4ccc8fc868f062e1f0c3f983549ebb096c25f8ad30cc753e407c8662897f494425f925c9eb713142698aba8cc70c94191866329512c2e25d84d316152c4658884bd16150216a7c80849e87345c1a18b00899f1cf43a086ef13b100960129021126253e42678d1c9e1745447f58203233532be26284bb195d3bb60bd815311b13a8634682a9023204ea73ece7d01f13a260be93952af5130626084c5196d39fe0cf8d409cfb53e49b54dd19ba253c2715cfa122f2082c88a4dd1856a0b3c8f5920526ea3f226d4cfa105723e3206bc0d719ae04dc270c555233e1444aa287152a35112604c80c681af04dc09a8cd704be035c1b484490dfe05f4a42940302ae13840ca8d8b237210cc717931b1a5731ec653833318d1112666b80d704fe04dc09a80650042096c17d8d2b1a664c6c6e885ab0626459410a9253089236a4239847f0e2617bc2f3870d191a06cc73e4dd186221dbcb64840b12ee125466a4db3a84218826d4d25308fe262a695c25f19ae035c13f9309026e04d412d8e2f1a560b84574840a9a570c4cb648d2b081627a43ea8cd49b2303e476a936a9af7173c4b9896a9a6731ec51e8ca3156a169404c8dd89a57362c27594f9054d33c68229175056a4802674cce905723c2a674d1fd056a45c25b2c73b0e861d1c3ee49fb8b7627ea4c8cb650551067e0cf899099af034c2084cd595d21f4c3904ba1991632444898c76887b10f492448df91be38ba587d099192a38ba535ca6b01322c3a142c285174133267f483e11ec530ce106821322e530865a28a7306622d1a0f0d4f103c20b047504c159fd648ec1da92609827022c6204c0f921a12ba5f5c3a912311fa633b87e904292fa66648d32958b406cb2d906c94eb2b1453a4ac994f2026450e4ac5958a0c3c1818ac8946328c404c8a9c824f18f40934be5850e18cc13e4bbd8ed213b25d0cb2117422cc25c4c8c90e312dc602681a30cf602d40144b61809a068c043802893bb021c4ee4b5f81da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e2e3198c949ec74cac17296fe9d870afc18c4b8989420f4a3f3cfab0fce233a438c71910e22e226d4d1c300fe41aa657cfe91fbe0f7c7b14123997a048a30fccaf085d0d4e30f8352992b36a464a4eb391a20a2a4abc9571f2d29de1a6833514ed2c9676182e52655184e00a89010c2512b659284ac818b06aca4e80c4986742147b58211205d24369c086fe8fab132c26b8aba87c706b41f147898e9e1604486427984f237ea199cc33201e083c7cd4073968a2d641998b46800b1e24002807289834be43ea44b7898212da726d1e1182d2fe6a338c16964b1334592498fa5ce263a30dc08b1c990936126861a869f0d3c5fc41bb8c2206ea4edc76f13b509ee2e0827a92c712c41ed47618416258a089c76102253a9e4868eb29b8f1ccc7534be18dfa5b2a339c47d0ce52c463b38be08f1f0bec3c744ad9b8e12b45884f85956a0d1c63d44b7896e32827bdc0a7275d33ae35193ba963f305c34692a695970cdc58f4903920605ea360c34d0c760cd456543538d820d4c7db434f86820cd41a78cea86a70d4c3604bdb97b60d341a18c0497b72a741a08ae285af03b434682d7054928b604c8a2c8eab2f345ed8a8b0eaa2f4219dca7316360cec5a24f7797a62f345ec8de5151503d615482a701ea4e5a678c63b18ca3e2c5e649438ed6136c4a149fd8136281213dc27b2b4127ee4fd89fd0fa932be6578cf119413d96abd868d023a27526c3cd872c1234ba60bcc1705820b1416190a4982f305c8a082d121293d76112957a9eb718542064f43835a569a78fc68d26764e5c6c54159855205641534a43861e0c1c5214ea9807e26d2616cc2f05491c8e3918c2d213d33de01e90af20023e5c1028fa6964b135c67b49b1a87a00922f8cb250429155e208825b004a155c75496030be216e40dc8f1f0ede44b414796612b2e0da49c09445136209f278fc411004a155c1c392d9007a3886a168e209d5310440128557070e4b6401e81b9288a4e0475489f306253c0e9c093969ddb42748b4843b21493aa62ab80210bce1d9ca2d8ee0930b01544c245798fa61c842bc4e21837204ea635c1b929552ade6358ab718f91e466328c7f18b61e4463e4e1786962d1a701ccf52552018a6edd27320191a9635283129ba343f4296955e9b6742241fe4da986ca0a926c2c0571d6d351e6a3858f1a91257e052895e9af70c9c39e90c69a873f7c1db924297eb2fd41894d13863a2d7a67dcfeb057a3eea67bc4c31b091996152866506512706384870f13811e8e3d18072995b32b487d82b723f906a60d4850a99eb00847768e30995b0b4415c90c0991f10b498d46bf8eba1afa639cc731a86130c5764c738976134c5784c6f950a026451241f183e20c4a633d361136a3aa408844c7937e131a623c76f1dc130ee0bd9395163116de28685b70be1087e18b821e88ef11dc6a54b0b98ce31dc1988ab2899f380c58584ce981730f41968c46971b0cb453b4b6b98f6337c19b8adc96cb12d42668af08d4b1a9406b496b832a06340ba492f81123e120f4c58d03d10b2e17182e5059620b40d147998f3225aa21ec92f087a42ec18a833f125d2c96aee903492d70b3c809820323651e661678211040a3ec218fc31f0f320ae46d49105041644c23c3c2051eed173e6bd896b0b9e1e1a2bcd27b03ee15e402c83fc955322dc5a344f989f2388205cc0b501711b0e1968acc8b6b30bc4e743918e660e4206bc5b50625009601280d722761b3c36880210e2a1b0c30bc61708151b0e47e80e122191a9e3f9846f18fa31ac1998cac88cb4ff4aaa40d7804a15549e580210d0e1a242f386a7004a1554344865b0cae1a1c2f386c30b56035c010841104fe0c4c8da961508ca27bea7a819f833e264e4f7847f08e2360a361c0250aaa4f2c01086870d12179c35380250d0e179c01085550d12196c343854b062646d498084071a820fcc29a46a78cae155418991b5023a0be413a828f080256fa2a5c7152a39079e38a93c483770e8c353402596d606ec012825b1552079c13f8b2483cf00945b58aa9138e06ec0fc828f01ae079c0128b6b1552447c07090c91b161abc0dd825b04be090c05f80d501a2028436183250ede264c88c869f137653d42a58b6502ca34ac2e7847118f92aa601085ef0bce1c4c770890118b22aa25b5c1bb06252d9660a82cf29e10c7e3cc8e2a83cf06ec012802104b6079c13f8313063e2c961b484110a1e1434205911f15d2335486491b113612b9e57b847315dd23e66f98ae683cf079c012850d0376096c18988f90a9a3164365911f155303844e948f9804253148649099030e443413541e78376079c01242f596ca11a20f3c4b105f6104406880d506261b0c2a68c59223e1b2c4e981c305ea22dc0f346c38042531484c910d1eae1b0c951470d95fe04ea361c12d0345198e7e9847b204106ee0dd827f06ce009406b825b023a1b0c0dc813b0cc606e41b3840b0a1a02ec574861513e60ba44e9882d093e13aa361cb250375198e087810d0a6e2bfa0ddc02501ae096c12f8c0b11f21c341478663080206ec188811d02761b0c9b083a929ea3054a7882cf042a11e423f8c9c91f30d9c5b5470d9816009406b82fb051e06ec18886c3051e100412d86630376047409d936104be262c28683670042172c2f785e70e1a136c352874f187617f4b168b8d209e) (ReplayFast.packedGroup 6 0x11ec74d424785f606dca55813b023a04649c0824719ce3562123c247129e237c6a28ce5099a2bb2123c2db196e46020cfc07706aa091c0cf8409209d091e03b8d4112de413c6c38c330cd245b412391cc875f02440db8077282204ec08e9381062630fc0ee81df1b824264864800f0a4614948f8823f1d420c9a1aad5cf1e3102c6073949b075d02862ed8ca28123034c03b8025036e09fc1aa8091025a02842d586cb0da602c420084ac816301dc05085ab036e02449b0827f0da61b2c36890dd025a0d54012861b0162392c252861f07fa1cf46d891f28c3f0fdc10e84a30845186e03b85ab0da61b2c0968025036e12b682e826101a230dc0d140a18142100403b802506aa02449b0812d036e09fc12180bf04c2034497381a30c3642541d48601095a0f6c6de962d0a1a30da300c6011651186e973831303ee1dbc2568b290c023adc3588c368c0353d480c9452895b1e7c81e40a181224d840968355036e09fc03b802505f6034407489b50346003c0098261209612b4ad69095014227bc1d6927b0a56526c18d8b18895b4d8418981f70c36430c60690c326c2426c25683ad0a562c640b0896c895b0ff420e873d213257a447e84fd137205842568faa81433dc46a08d8724a502461aa81b704fe01dc01282fb017e52ac09d9445008a046408d811d06260244200876f0752028481d802104c2254c03e822b0c3e160c368931b1c5e31ec55a8ca30c0230f230fc79f09f22c2a122c075191502460db813b288a04741898355008a52ac17d8077012207244a9822b185a091427786d11c6e4c6c7178c8b18f6328464e84752c11091604881b706aa01140e48953011e04eca22811d06264e0408c94ab00ee009482588ef2a4a38dc84c852d048902460db813b288a04741898355008a52ac03b82fb0042254c048866509de1b447508e372636101c1e680750c3d19960db813b29560114010809112a6047413f93811d3e01dc0128243017e1e7c82583cd09ca133c7ef8fab09f90d560db835501a23aa21aac1b704fe01dc01294ab02764e0408c811b023a096433283230f1210041d483552772437400783d5195e107458583b328a6383e82f83df24610d5603b81b7288a52ac09d8119023a0c4c3b7903b02360ea4b6484b12702199419182fb213e5324707800f2d5e442ca7b90b3161632bc20e835521062ca2859d71916162ca4a7a901987be350a585cb0b0d8740641a186c28f1306dc09d82592702046408e8665288a0c4c13f8e9f295601dc0128323080e1e249dc91f522061b44007900f07fa045438f85ce8f13101c19181c5213e1b3ca64855d2a4a1b2400788ef03da0fcc3c49156a13f432484ecdb10b9d426eab493a702c246a2606d1f30d3e108c6f487671d4630320c5c18b2079425698086670cf93036340912f0c4d2b2e5658c0c812304b40484e8399d233ee9a78e8319f5422e0c58ed7195e0dfc03682bd2071420e1db8c14a0eb003c96b4e5f9cbe3b5c15a9038a07b40f472fced71cbe32ba661d5a50cde2d62252c3f3094920b61fe84a5811a12944164beba6c20b9c5f5443f887e0c2417f8cc2a0db332c1818d02986f022c41685c5186d3f7683d8d871fb926964d28a7b15ee163c57a4fc580ee26c26bfcb1904c114a629885290b4d351eb3a8d7f1a8d2b2e681834715d929de1a18bd2838f32dc7e24029838e0184014433b867629dc5658a6ea0bb5784ae04f67811a0f52199c3331ecd129625283d6a09701dc203504586120bfc5f1503b9c6e56fc75841998a4206624b7c96f080902460228090985f05842e949cf985e0c6c4e74e6381160c6c73191b89a4f349c57140a1985e028281ac11b03da0eb42988090a05f0eb47fc852b29360c6c11f501ba03649842a3925ea03715042a19262a02340448705019abe62b6a808c2d124c5401e65b921e9f8b0d0c5fd4d5997de4e945934cb786820d3456d47d58faa32da66cc2fd0616336262fcd5918bd33ee67d934e9f2f16ac1738f9681430284adf8c9497172e2c7e28d5e8b431074a6a837f0b423b5a24ec201232d0a0e24e828297db2fb419b8a909f233e441db914c988331048074ff9a86a09f457495e49f871c842034fb5a0d2497c1f092589bef497c8348c1587be490a495cfb51cce37dc60a824d001113e69a784f916511b063608cf088b7116c7e146018c0224aa7dec5450a8615048bd4cb79582133465b445b9f7a116c1d990069f87376c7e18ff922d93f0e7c982bd1f860ed48f34cb3990622dc659500f923616aa7f6cfed2115116e22d9012a00f455493c82bd23d13ef61d883b71f263ef415e8ff09ff30af48fd4feda53a0f7c9414fdfa34e401c036916a9b0f361cb048f8c8c4b16343124f19ac8e5924b22960916f22dfc83d8f189f1b41ec8d54d879f8a3e346c34fc58b26163c6ae4f9ba88a4e044f98313219242649bc8243004204ec08d94ab05f608ac1938b4b11863a8499187670ede14b41d68f9b1f8a232a7cdd37918563e6c39191829fbb582485946658cca3a827e4c257206124ae0d3892a9f8b3e6c4c54f999c5e0c9c6784f939f320edc1d88f928de303743784fbfa0263e0c1698f9c9f373eec7cd83b320263e0c8888f9c9f770ec41db90af1fd93ede3a087189f4f068c617861a9f3749e493590e7113245527cbd1650716488a7c6c5911abd)) (q (ReplayFast.packedGroup 6 0x562c0a981570052533ca0680ad03c2108c0458ff9050d078600989d5036e068c05681530d0e0a1c5d080d71ff238944b240ab848a004c25781b700ee02fc05583af256605049bd934d2572503400e824304fe3a7c7c48601270e4adc19386032a0a137420084e1154a1e7c1e8861b03c2229230dce5f1691180e27e94f5107222ea300d2b30d0e0b9ca8289192b9e22ea1d7c013021a043c0db8077025a176c4ea81a3281a054c0ab8cf51c0602b40f896c90d9e1b2414391571f8507c60f88286815b01dc01282610982148c299912f0d1102ae0098195015602b458b4245802612bc08781b700ee09141d792b30c4605049a686db003a0eb475f90350a5a100412c8b1f1f2d0ebe00984af021e043412280d1036e04b42ed81a302a6055c1d786030026043c086812d0bb606dc0d1815302ae00a44ea86010cca039c9b58ba08c03004c0ab8077062642648f88f130c0214cc9dd4603802604b4068861a875f4d74a368523282a0f6a122c013095e043c0db807701a2180c959937b269a1b6c00e827f1d3e0b9c48c83af0c6e4e9cab48525105e4b6c3388f89048a489a301c013021e04340db812d0bb6068c0ab8cf51c06180c30f88570026043c086812d0bb606dc0d181570c06187c4ea8313111619964e486008c3f04b4009861b93aa01dc13f802504c2542c1ed4603825a004c4ea941126ba51b432682590a4a1c7c9dd8437125609aa300c43717e117ce1c294f519a1176e46d8afe8513325c2eb8c9283af0a240eb44f99b0e3f7445d44cd804a0f6a260c27f1afd12be8e88012895b0dfc7619190875f2e146a48ccb060e0eba22dd02d241d0ebe5c28c4d1a8e39bc66542f185e21aa4a25408b811644bc11f43558b3a0382009c0d30026534cb3980e08027034c00942db8dde01163b5871880270114009801c838f1b6c50d868a831722fc3bb91bb041a3e92009c1b7008a4d3433686230282046403b81c709de38dc2d5811d2d664dec8fa813f0b3a437412180bf136a3aa4154800f002609fc16d84010ede5b241ea905d067602744d784af09d6245c19588bf0316100c9a790251f490cae195841c8677254438588aa8657062c2018cfb154e11c45a742db808a06dc09f866d136a09fc009800f0282046403b81c709de04741548ea9269a38dc9bd91f500ee16ac86e84ef080e0b6c2a688e1223e24041fe89d309810b6e03b90dd04c235ec1204245970e11cc5c741c7836e011409f866d1d52188c0a0811d04fe07dc7c4832b269a4dec03b81c708023afc122825b09c23c7c36d92a717d62d22122c26125ce180441c94d4838f06dc022813f0cda3aa43118141023a09fc0fb8f8906564d349bd84fd038e53d475681ed0a5a38dc4a484e50a69071e41c8f708143286c5df4045808a516c069804501420e0c29192e1001e06dc4f3852126b204740c985252df601dc7508313213243246c991f0833f156c367912f1b2d028602281b7014206541959380814301140db827f01a20cac0d189f302360c4c0fb8fc52df64de413090c91f364272048c98b274a2c2a03ccf791d1e084410590911c5501160698091036e01dc02285ab09de4374ad686d125ee3a8403c80d1033e100477d80a1025a4d840d190ed1ece222c9a794531d06094c5e9898117a9028697b94ab270201d48fa8e3728a64c6c0508bd2833f0244022807701a216acad681b709de3a8497b86d30d961b440cf812d26c2071c0d1419fa95601d471b931b1f0a2f4a03cc077008a16acad681b709de3a8404892f70da2437405f8079025a4d84b5980d1136a068c007824508023bec1ea819f0dc63ea46204245812201140db807709de16ac36895ad1d4201e49b080d1025a068c36986cb038f43742d584072aee187c416419fa1162f3a03cd2f72956511471b931b048901160688091036e01dc14383af033e1004022812d01d2068c03c95ad0ede5b2408893610506003c0e382db16520d4c4f4853b2cde058c75084331c5a22c45d094f129ea350c70d82511846116c2388bd485b70becb2388cf17de2c9c377853b1d4222c470d8db1063e172c3aa809f1565071e3b781fd1b7a39a4290852d22b6446203cc1b7025a068c0748079038e2ca2123d4b32092554a0e3c11106264d841a9800f13d21dac0b186ef1c5a32f4a7894f504a21c9203cc12d2c8e06dc0d1831300f2071c5d0866713a1071e56595c915ce0d1c0e38bce808b067c20083af01220a1c131801b05f606dc03b80bf295604ec9c080451d7e254c03e8247165253c430184f904a215243aa424797de2a8c1a9419f875e034404882fb036e091c09681a3033e56b49b082db16520d4c1aa876706765a54211869f1d6e128a19dc33b0d8209443778e510813211c1d6433b9eee17cc5ed42db81a206dc0d182fb1ee201e416d969508461a7c75b84a30ece0d4a16dd007129d01e603b807905b5067e06881b701220ebc123812d034603a417d8077033e0c4c65e93010d564d8433380d71d6e19a4251873108120c9419d960717ee2fc431d8cf10d82164c3398a908813035c334832517dd0d56a7a91490fa6094482791ee80f301e4334904e833f04b414382fb00ee067c0889361001e0d544f79435205d0d567b882db1a8246046c381cf22d9091e17d81b7295604ec9c0811d033e091c1a9853b1d424e94678960717e2) (q (ReplayFast.packedGroup 6 0x167c357829680cf2d340098a19036a06b40e8850510be207c42e885122be019c3358cc30ed20f1420d8b4509224fb45a8441b8a061bbc58d8f370136172c1f443c580ce160c0da81d1084e11b492840678d5e2d340098a19036a06b40e8850510c2210c2258413084e019c5a884fb029b1a1c92b4067802628640da81ad03a214144308843169a112c209875d0a0e037c44f881302ca2424482841508362d3c03383bb071a52245a384a71685019e07e85890b0a06b4282885d10a2218444f806500ce01a409f810105f61e8435f87bb0eea1ca41e2814d092511b65a6842701c206d40098a1903a206b42828861108621744288aa70a02167c8af875d102606c43358cc309be2d4420a8b4f023e11b41dd806524661c341fc82fe88db0e341da846d25961cec9e68b1a8b3f2d340098a1916a606d40d681d10a0a217442888611086204c2cf883107720e345539289084e4e22553cb4d0826112c66184df16a203e4248945d1689167e0e8925925c2109cb39838300224a3c2928ecb086507462628b4c836b06d45538214836b2b2c570876d169a39e423881b507fe5aa45a781d10b32108c44581b30b3e0384ae9898895c32d3473c84710ede06d4b548b4f0b32004c211888b0366038420583f913112b2ea828e78954f11fc5a646038e761ccc4aa860295471ccc1728c9495431bac3f14a9fa70e1f5c89c4a9d862a542a54dc54912552a66093828119c52a5e0b480ca952b0bec4ae4a93824e16aa537d05514de50f48f241058a8a084478783b502092a462a2810522b12a3e2a28a8d84220ed4545c04b00612a2601d931294df00249034a03892a174a4f7c9ef06a2385a4f7ca73068a29e24f3c31329124dac07349d38e66035a4cacdd90b4924ee49d91d521a5264e093828e92df50f44b789930ab64b6401e890c9327502c4b7d67312dd260638f8aff255a3eda4b7d37904c20254add950500261bfc2088769050230da04ac733012925b600984108c3f004c321861e92a7065c589491184b224424a7c7110e1626f48a94949aa66323a495c049040600c205bc549016d24961428bd1042a289c5e688ef0c9d06660cc855d1b2d24667fc8720922f533c9dd86e90e2d23be5138bcf00d62c6a46fc8fb2191236e0cd8b949177004c41548b38e8639d41fe42cb85962642458c5250a42380242ad1470876425a314c7690a9e1c242f186291b36454a416c03b2ced205e99194a726e1107e1bc841e81a326740684599adf6516c2cc448fa8a632bc1d98e0e880f125c4c4438f8a221dc42054373871238c217fcb63080d07462cc869f084656c458a40cb8026280c2478a9705fe2a7442a8a9f0ee22a4c40b8aa12d920ffc54a838f01960eec2388a990d3e108c54881d103560dca1c7c855153e2a5c17f8a9d102e2a841ff8a9515260e341c7882c902f2a5c549847f091e032cac08a6e8197205c3ce8013140622c454a80a7091e2a440d580ca91632a5c17f8a9d10aa0ffc54f485787821e4c414942a90ab1864423c013052120c623f83bc905f18942d24803878250aa247c013105e280a17fcbc506a62a4417f8a6f1106582442e830f10a2123c55042ff951a29bc54582ff2c122a42247d40f106239ac37786ed152e2a3c54d80f9096622cc2118a9883a301dc50188310e9e07447728a8915220e3440143738dc212c403b8a0307fe2a54209849715360f04247837310a920c631980132aee102a417ca9300d629ba416c88b15310326b2187ff0f3620c499680c8898313043a747e1a10213fa164c8ab05911e2692895a324a91d5620a8423169d1cb696480c68e4b265473d46c18e9e0b944ec40f3a7464e9c079813c8d5339fc4c98d408ce700d40ea403180625422334c1c9118608fc11e853713a90afe15f90e88ccb09b45ee407b8022006403d463b8bda009231bc0510179188e31e84108c3f5414208461ba70206e402683ff037252ac1d440af815e10f423f90aa8c070ba40fc46018c7a00920b7c1a5013205ba2edcc1f1fc9169e5be9333175d138627083b1076e3fc2122cf93048a3e72294ccaf04223b5a270d2790766404a260c5c5047912be39692e8887f2b8469343afa03e111c847435585c6398c0d1432ba06e301a0f4c5d703d109161d9915483c3417c0dbd23107be48e20b3c63b0d822fb467840d1a3720be2056c9a102ce1d3a036c7e1181100a60b4906a802700a4036801328160382036c02906ca0d9c009933b00ee01b409a8cab0b560b9c75d8e9d1d82085407082bd26f238e2036c02900260d540148367298253141738ebd1d82150c01481c31b4202fc7d6824300da38e49bc80e0802700a40cb86ff0025022e46c813c8053034c045801d00ee00a42d595ad036e13bc0688013132204fc294862311b2552c9a68e372d6608740a092b70b3a4efc13f8243017e0784130950b015a54144a8832b163e22fc0c5843f0806322a0f0c5ab21ba14a42a69627223e24044e940ad880e542c863873d1de223f44dc408b80ee00a42d581b709de034400990dd0da2022c4ea81a302761c340a9815102ae043c9df859d124a4eec2d384370a9a13045f840ab9946175c65340a18b462afa045c01300bf04b4499402981a612bcb3984af036e091405580d10052188c0a0934d075a017c05081988053004c087810d036e04b42ed89d50346) (ReplayFast.packedGroup 6 0x3dbc02583b31eaa416c01b81cd077e0fac9738fef015201f43de80d99112076484782bb0ab6414c96c865d002243f203ed2e7209a14643e8822100fa020e7a683d480070ecc025803706ea15240e68deb1bda172c001839f07d6114c22a845725ce41fc7f7904d086216cc82982bb01ba076445487bd0f8a029c04187a9275e0694080400380960ecc1ce40019122094c00183df20d222442a485b10002001eb39901e8003421400096fb211d00066f58ded05a62224223861d0f7a1f1483f92ed0f52213c06c8c9b1ede4c0c000800701b60374829843101f2114c24583c907d6240c24288a9035a3dea481c3b312fa41ca002c0371a3e30d400287c491b7177cb15489180060f7c44890688f6f0b4406e864b0f6d224600183df10eb4de4818485f887258aa001d079182a59cc83c8c1521de4de48ae825524fe5bec943844711120b4c3e287a902d2000a42ac633082118763e2803705a61872251c19709451ca63a1872888c754b423141b5804206d21cbc5c1072d212605d89188def1dac37b47b98e862a8a02cc05918851d5e3a188da8eab02d4b4f408d811a2e2213cc05904f11d1e0d780131e85044e0d681128e57010c67b41c983922d820c3c365030d128e0c484a28e531d1c6e345e98ed217a2389c013142d1bde37695fa87db17b446343c1814e05241e0816f0f5a20a442883ed0e56224235fc0210362240a349c041259919d650080cb0132285a332c25b1175184e4f78b8116b20d0c54345f78ece184c6ea4025804a17da330c0130c4511a623484670af60eaa31bc6370eba1d7c68446379abe1d94686449d893a4532314c2d324c1106612c8664806300c4871421f93c6103a018d45b0062326c7c34031a1fe408c20c9101152a00c44d190a48063434c01885451176090c12d8f0f216a1ef403f87d1043e2a34875421fa4f64d5c131821f14dd106687f9023083218dc2a083b50c5118de1ef90eb1d0a43ca314c25304222a2a2e8c0552625167e06982908b2f00f498945899236007220cd379214900c68118589083200c488090e31d0a0f7c8794031a16216242a2803121f5162612890228063080c0248031076e0ecc87f89eb21d516162dd84951dd64a0400f843304ce149438986391d0116069348ffd076a4a22265c58109ae132c5794581a2423582283d43515d252b47fc445988b20c8a26fc76d0db1129e4b296171199124e78a8f4688db2f941484305842a318c1828c8688b30d940c4819502aa3aa2226c5550c522702220c1230861106e009840a88332a3c875434f80260a3a197c34f0832321c5ef832f18e9106637e8693067a0d24632441790aa45221f1c201041e465a0cfc19f118908c60058b48833f105c118812d06ca043c01081b1021a05541f18b610622275429b8e9f017204d420c945d064e42fc39d873d0de643242c096af2a86067c20d841d0882514c80c8e6688832dcc5a483451721106e46791070a52305220cc311026a06c40098ea12572198436a876d051d105e118812d13aa043c086853706ca004c01086cb051e1bdc4d543e384620c4416b423182aa0d9411883e3255226ca1f1c3e325660b5a1f1c1b106ca0554086810f077a08c4043822b13ae00721dec02111aa23ca118c3bd04610f0e009866d010e18da16bc15505ae0c8a1dec10f021a05541b281b1002600846fe92b313e6017429b80b91bf6510c9c3946e8463043c08681550362004c01083c307c602e44ce88c3077a1cbcaa5823105190ef61b292b905520b5c778852d0a4a198404783bc87c700840aa83c308150ef646683bc87871db41e18327078b4ae451f43c38dee4e1a1ded32325720aa418e8661294a26e21ddd24d24c6110487043b99db63cf21cbc2710add0bd67ed82bd1f71067617a819d0fb900a601490e085972684165439586c20d745f141d7806a08141e141d1ab16305a0dacb37272d04e632180698aa62472033d379283a2a4a005c1b500162d4ca828b59169a13440d8816500ce13745a880692df61a1c09c92490cb6024a09cc4130ea901a609c9257084e01a209ccb5103d62d3448386752b1e1dbc09c8423169e105492493792ce60e0c64d90271dce43d42928ea103ad04e604985330a4a26fc62c8ee08127004c219842d277601eca554069a4ae4a341c1943d20c222ba033d50529421a1cac792948017004c50c81b5035a074428288611086212440981b1169a019c10a80930826108c5a78415082e2d440ab84fb16b20e54034800b0cd651341dd84511686019407e831102710e5633a845101fa05d2049c067042a2d340098a19036a06b40e8850510c2210c42485010362113407e8093072a2d3c08f813d05f6460a1cac45308b210c4a078b4281272d340098a19036a06b40e8850510c2210c22680fd089619ac03382151092204c2808423169e11645a1811d06221a849d58065077a160c613841080d3019c10a8013143206d40d681d10a0a218442488130826108c5a7800b289a0ee45a1858306221b6a005cb4d00ce08542098423169e10545a88419002628640da81ad03a2141442f881f10c2204c2808909120a0e5c1ca841b0126002c04b8775077a21d42cb400b802628640498b4d0826108c5a7841516a210645ac875712122414034800b0f7217441e283e288370f941e2c3bf289e01ca033c50100ce)))) (q (q (ReplayFast.packedGroup 6 0x2cf2156c03d044109eeaed8c388497542c6d94037859a00dc1ab42498012225211cc2b52b3508d600491630d0d082e00482ea83d74a041f984db05fd070e00980c0837f401c5e78c77068e2aca0cbc2c1055e0b0c849419191c2247a0c7d45b29a905de11a8a2d0195038668e85d71a31037e53285d714c5020e004827b098100be3058f5a801303849bc82d300124b8407040098496002418b800904960384020803d0056063c30c82bf01c2070c0df863d1be23d1c6dc8e271ea23ef40248d1f0f7a1efc3bd971d076a3bfc7428f1b06ee02043ba80dd01be3abc97e8f2c8013092c30c80e1008200f40158011001e0d941b385cb02ee0ffc0178549031e08e40ea87bd03d6065c2d98191055a0024041820b0646370a041c08301c1082e06e818f0a9207543de85cb057e0384000820b12fa0c92105c1c306ea013c08297151b190646007800d038606fc29686470a660eac0c883d5064907ae00780e106ca0da47a68240805f070c1b283691b9236546fc8e35009200bc0f58e332a160f7c72341eb81c2070c0df807f0ef20f7c1ba8e471d0a390a017c2bf1cb2070c10580490f0a00bc0f54177857e0384020803d0056070c0df836506d20bfc1f581771b9236546fc8e591c6a01241ef8e472a163a147198e4300fe0dd476f4177849618640708041007a00ac007817704720eec37e895309d9065e15f80e11ba63a646ce83df032d08e6007836506d2090c12a82490472374a1ddc18f0a92172c15f80e106ca0da40ea87c110fa17842d784930b6216cc1208d9d032f3a540828e851d2105de2e580e1001e0d941b483830a4609040bb418f857e070c10282031b6d05de1b3874b0e72004464a80e100821d040c7819702ee09847cc42d3adf60382002c2d300090c967798eff07be3782191c3df1c2500266eb80091d5d0c5e31e8e5a85ab004c22242bf86d20a4e00994d88497004ca9441f9a9de476a0f7c70b0e2225520e0c9af0db9042613e8ae92cc500a60f78029118a41ac08481ef03f207048f1936b0e6e498c926864921c2497c79887a911264bfc92a42238fe21e920e0c1f90382470c18b824b0382470c18b802902ca07bc11190e084972f2c125906a8447037412192dd00fe00cc08087a10fa21f9428e8222805307bc87081c1238600a414981f9057e478c18b8aaf02d24b7215fc29303f207bc870810924be1cdc931901b057d07e60f790e1056e404439b91e2805341ac01481f8852707bc0e0829324c651d4a6594c926fe004416a83111e061a1216acce706450a4e18a81ef21c2042492f854305a20a4c8f182bf857e0b54359925485ab085462283111d2d0afe0f790e1005600cc96e81dc85270afc3f2888f29e649520f7c1c10212497c9ae940d0a42148ca3a83bb03de0a4c16a83250e761cc436a8dcf24a90b5692f92550d6608548648b110b9d07be1dd935d28ea1484a0681c123860384084925f03de478c3978317168a0b540b98135025a1c347f4805909090b5692d871f0e0631d20f7d35d0a4a504412181c12386042492f864d11621a348cc82d503de04d47f443bba6ba51d429281c10212497c15c91e30c9a22c43469199052651e41dd41ef862a07bc3e687cb101a4b449be9245131e0fac1f8956324710eee09a83111fd2082c33b429381da00fc08841c1a4aa042492f825908324db4a0881df03ba30fc8cc8fe921c200a4a3a802b2022012410583b7088e1e8a017c3b7005d04269bc851b25ee4efc084817d052609640e04293a4b6498c38f90110e062b020e0d37923864bdc9df810902fa41ac070941d1fd215b428d93b9005600342a986d1052615648cc91e30092037415b88dd2e2a1282084d37901c215a497b825926f24efc808926320d615b428d93b900560044006941d238636a40e091e30a2e04220e0d1c3038240447f48dd12332012473e924d07760de406f92c28ab34ee400887b90aa64bdc12c85592b1625c40099617272e1b7c0ca84448adb4efc9bc90e08ad3154c0e286d10ad250243a48299129d15a636893bf283a534c318864105d515663dc865d12e2339cac587110e161d3c4728ef48a374de49df80288a2f111c92a4323a7020c8a250c7a102011216105919888af1d4498d4445851e09f412c82908863004cb3b9049136d0ebe0d3953c873f05442508e0b256104260b4803301ba192c18b936902110e761ce905123c60f7c8ec439d8a2e09343db924485f3156412f85bb20390a7606993092235088602b931283230dd40c841f98496032a083ce7505f1040e01e85d081b715941d8859a81b30064008931281535bec001800101b2036cb3980a881b7000406d8e8524dd036e80b83e10002111c742927524d64de424a915501f2040c06e800881b33a1493c40a99d0a439a001c00310e901f683092d9001e004473b40078a9220f441a87c7111e236c0ec4003800e42140008e8520e6326c7b7804b006e15240e685cb07663d5482d8003101e1e2c3e3802f119e036412189df1fdd000e2a480011d0a41cc64d8f6f00960ecc7aa8037039a0efc2e580030ac6146c2b68569208601f41cd845308aa115c83f843120a60aec06e80a90fca0a7416a82df0fde20941f28445020e1e9c3e181f903b209b47f740a9806e03f40e687a10f7a52f40ec83af1fde156c6d3407d9d0a41cc2b690431936) (ReplayFast.packedGroup 6 0x143426e9505118a1e2a067c4dd2a0a06c40c780cf027e5c14b81938105f60ce408e82af06f60e0ca2d84270a421a142c0437baa0a13740c780cf2e0a04fc17d9703023a0abc08d81b1067214341bd819f0f1653d4368931b11b631ea1bdd381027e0dec98d8d1b06fa186c342877501c234644e395c486fb53d422294530c8603821bdcad9064a1a14a7a42af9a0634146878d0719820dec1be8697108a337444d819f2b6e3432067d67311ba049c28681b12a0a13740c7810f2ce623743ae88e5256619b4009802108160f3c0678d8b03221ab49f485f30b6d033e0d8950509ba063c087967311ba1d744728339256605042b880cf28a6038428684dd0962107494085d313da0b5c8ee82af0f2115c66818d051a1e341c68584150bae4a2a1e7d5050a5a18441fe85d305ae0f3c2b894f50bb123960a0811b004223cc336850d057e1e2c702801c91bb04340878013004206c4096870d017259cc0c784dd0b9a245420548d583620084096810d021e05c43dc80b90f4301341d443cf879e0d9a19cd569288a147214cc1b10f4223520c7c4dd031e0a6408f846b2aa633acb824299aa0a57240cf85d90532236c2388d250672338246dcd1d0672337a315caa5299218ac1208261065d063e26e95050362063cae4876f033e1e2c02b811b00b61c320c7c18f174213743d081b3002601ec28682668f43047c01081b12e061c34086810f02e2016c05c87a108d214b49dd48d5823e119c23586a30125063e0c788ea8bcb541401096e716b60ff42f2841a879f1d3c1e786fa831f1d74ae495050542067c3b784dd002600840d8810d021e05c4b39933b077a005c3c588d5033604ac093840b0322063c36d87d709820ff4b57808f0dc609845ff8c0108e22fea0c7c0170f1659ccae4806f031e32bc13583b305320abc8eb429998fa11c463d406fa502023c1e7806f09821a6c36c406f8df601bc14c4191a276362c0c886db13f20ff246ac1b1021e05c400984a102811d7626e80210362047c9a689e3021a043c2ac8929017211a49dd852d0d4656ca363c75d189630f4363819f06862aaa363cc0b1895137e277869b09bd196636389510a9e1b3432c96f506cd233634e96248ebb1d7462b8c4b0ebe004c51a8c51014e313446696a300d62cfa3aecc57189a1d742408c5307fe0d3a409c11f03720fc41fa824703451d766268c57002628d446a8c530eba52544308813167e01acac048d591aa0ffc62a48d59896004c51a8c4d18ae20bc466c30f167d22c645883410692329a458cc29068a2f4a456cab511570cc463448a986ce1bb43a0467780ba19da050c0a10ed2082a226c0210899225606581a7034a28a224ec63d0816096c4b943b99e7a0ee424e4431a8064344844852b0b8a1ab41b34009801210c20e0c0090381224e0048d888b0b00242c243bd80120ef2253c009094d1136004844c911f0024654487d801227720ccc0090331101e004840690eb00244a740d180120342436c009153d0b2600482c88c37002430d46c180121b02204c00908110b2e00482ca8e4b0024392480d8012273a3f8c0091cc51fbe0048ea88e1b0024386433b80120cea3eec009185904a600481288f9b002480747cb80123ae23e0c00913f516de00485b6898f002426347b980122bfa3dbc009161d1e9e0048c668b6b00242da47a5801223e23d1c009221917d600485f48bd300242f441c9801207223d0c00916e11e2e004886c8c4f0024313478580123ac23bcc00923711dd600491f48e9f00248ab474b801244ba3a4c0091c6d16fe00485be8e8300248c4473f801244e239cc009131118ae004862a8e6f00243ee468b801227fa342c0091d5919ee0048e2c8cef002473446478012381a316c0091d3d18760048d9a8bff00246d145e1801227922e8c0091b3d0176004805c8b47002439f4589801219ea026c009009915be00489468adb0024316456980122762133c00904cd156600489ca8a3b00244e4451b8012271228bc009137d130600489bc895f00244dd44a1801226da249c0091369121600489b288c700244d74445801226a220cc00911a90eee004897e876b002445643978012246a1bbc00911990da600488aa81d30024074436780121d3a0d1c00903450d9613795d486af09d4b2f4355801238ea192d5312df10c8e10a858d1915090600489dd048103d607a93e4863b003c972428d80260a32056c31d06221a840568a1a863b503c18e865d0d16153c18886a10026530c148406d929a01b218ec6a10622004c26f82908543503c18886a10ede5a9c36c894505422542067c385027e0e1c90740c9835617fc05380c90b4901b606580cf00d90b6616c834b16750c6e7c6907b16e50a660048588815b004c8d04083810602b414c8271050d0a660998009010602b407687b9064a0e5c369832307f60a640968fa6815b0024369891b16be1bbc056429985c60b84a6e9088815b002407687b908c62d7c7b180ac8107002407687b902660c4c171808306aa0c8c1ab85a3053255ec18e831b0e9e068c1fd856e86af00243188d1313550d5607687b902660c4c04180130c82168c7ae828e81070024171835513ba500413780830c820a62192c0090c622b5a191c009044a09c45af43179aa6163425742eb801206c46bb42d397a62f6426484b3019613ec5eb42bf87e2)) (q (ReplayFast.packedGroup 6 0x111c706807d07be385221cced900fa0f7c78643a1887259cc21383a1088e3c9a21cced908723b4a221c4f709ea52ea218c3df1d990f3e6cc8ef68743109c70c439d83aa110c70f96731db1099619c8f3906723ba40ea83cf073a3c041328dbb07f63d242a883a087f713d427883b10d663334a73426586723ba41e7839d1e0213dc27a84f10766012c132839a879f0ce40ea84472ce638a21cec3391dd23a1478e839d055a36ea1d0c33907123ba21cec3391dd20e741db945b1e910e76040833903aa13dc27984f509e20e0c29f85510abe3d2472e86b30422120c425884d25da21e41e485190b350e061f896f7230e551a1bece491cae01f4727437b84aa3c3a1b9c91d1ce10ce645d825f287a37740ea8373287a38fc76c803504b60dec21c833886f71a3c3de8835006a096cb6d833986721614769437383aa50f476e837308863b621b9c37302da37721b9c4f309e21c0c26c88590f8e38fc3478ddc86733a34766833910cd0cf63b7896883ab07547a9943d1ddd0ce640c96e483ab075473093791ddd07567778df503aa516c7a741d584aa075427b8f0f0f7a4bacab183df1e0a3a1479041d59b7e034c6df8eef1bea00d412a854929b63d3c19c8f211d0a3c140ea89851d0d07562b284f709ea081402781d518360e8219cc3df1be90a869c28cb903721dbc2f096c884cf26743bc424b9122497a0c8c3830a464b8400793792ce6109cb7d943d193614941eb8011086606c4009896b02ea500c78986e303221de471788ee83233fcc80183df1ed105366128d2a816b50bcb81406f804214dc113806e80cf04b4095801c8013092c0048067016a04d40c884dd029a541400982a10ee24db4319807b04ce146c19c8235954a08d219cd31b1c5e2f4c634833d194d0a8600488468497019c05a81351189002605a814d0c02019c004803b002609841258229051e053403380b5026a06440d884dd049614cc0499505002601ec004803b04c208a41509515263617042e283730a5651040ba800d280604bc1ff877108d230dc21882e506710a862e085c506e6004c3b782a1051e1d2c98d83ff0f6e2d346458a3d0d8e326462e872718f50dce1cb96b8849706c40338191001200ec13080b5026a500c09784dd2a0a0904140827104961f3427786fa849706c40338191001200ec13080b5025e04d4a01824104da09c426e896b029a541401082350ac2311c2868bf4801306c403380b5026a004c0c894030486053498984a10012014412594312996148c292931b25621de412c93d323220e741bf424b816a053430081b100ce02d4097813500260644a01967726260144250826109ba174c125824700f60534a8283730542106c1528281163214cc3a591091c5e34aa1b9c1b100ce02d4097813500260644a01967726260144250826109ba174c125824700aa00240a695050d0e4c6c20d87710c8618cc165833984d638bc1188215193a11e4820424b8e42092a05ac067036202d40cd8051027a043c98940b58362019c0c88299016a239a157d0d50762437a14cc021001a005c08d87b91ae106460a680670362004c28896c9071e1ccc39a819101160a6402b811b00aa0eec1fe933502ae1f0417386b68533019c0d88013071e06440458745016b0084087812b05d5022e0d880210336014405a808a8323019c09a817c829b326c03340cf80420fe402b82ea80cf06c403380cf029a59ccb82938106e61484342414d8362004c033838f019e0fc40a68191165214d41c083b70bb5064603396c9196a16aa0a6c14d0362019c009838f019e0fc4b648cb506421334895414d8026019c0a640cf80ce033c718418f86f653d20a6ccb50521033e03394b30362004c1c785110e6a1cc465a8021021a043c05c83fd019e3b3c2e992b703461f04958852326ba098414840cf821e008408680b907fa06c4ab4839f0eaa01be46181a280cf137414c84dd03620ce4033814d00de067c0aa82af019e063c14b837a819f06c426e833900ce05340378155055e067c06795050042043c3438191256623cc45e82d70eee08ac4584191821e04340d884dd0672019c0a6806f02aa0abc009802103210dee1bd83b307623f9a1bdc805246d01be0a68067036213740098021121a0434087967300de064609688d50e1a02e42e6840b0c7a123a037c37b121a59cc087814d00ce1374a8281b1002600843368141256623cc08d850d0f16100c45e812708163bc436d819100de0ff21bdc90d2ce605c4087814d00ce1374a8281b1002600848cf8687177e1a14197837b0cda0504479812708160df489d806f091d0df6a828bbf0d0e467c26e86dd0fae1a6c2f296af04c2174c3ab437baa0a2a94087810d09ba06c4009812d046a1c341fd85370c56102a157d2e10706516c21385210d0a3eec93583b320010536157814d00ce033ca82837b08e635541a28c8c86f708541a28d64829b033ca828d4b068a322a033c90d00ce5414b3982af0ce20532157d5050187067c1354067aa0a06c448681712ce6019c46a8685024e271c15f841c80cf2434b39950500260084a7a80c30cda190c2058067138e06449f4406780262434b3994f50186190c20580210362043c47992b30a1a1374a82841d0ba60b5c197806f00ce0982061d67329ea043c08681b100260084096870d0172030a0c7d7030236) (q (ReplayFast.packedGroup 6 0x18c1d2840c84bb06c436480210cfe1a043b38847050e23441da836706ee1c2c0be94810d2a095609688fe800f001c3da424d800e1eca11cc0070f01082e5f982d283b706c443e866883ab0da4105416b8e160d9a056c28502d602b48228b2105fa2c720cec05d03f905ae58d8bcd050a0c0c0568bc8829711a41d4414384d61cbc4c540df859638ba046c4950b9a1c92040c69f054101a60049360804f0bfc14184290a1e1434026867a804b1b344a891c908c60052003c0690296009476e80271dc6075476e8643000e008406f854f0b76067474086cd02861c242314027804a3b74013814b1db20edc1d88da51d8e02041f08ee903aa16ec1f88f67125e224a040c0271db20edc6d283b11d8e36142c1800702d602042f48639011905ae0128edd01be052a040c0271db20edc6d283b11d8e160c0128081029502363e58d510db9020676e800701021c3c30b83f103a9020600389c72a3a537c4ed896c804b009c00380811dd2155438a816b2c06271c0128ed9011a3b8c1db83b11b4a3b1ca6f854b13b6335a046c715011905ae040863d1dd10206013814b010201dc218816b1b4a4c240ed83f32bb1076e03b9309022a0a74763800703b63b8c1d88ed883b7153c31f836908c616a20b5c1db0c863b8a040c027029602040b5931d1b4905ae0b58ee303b70edc76c416b87be3b34141842905fe3b64287850d0766118c2c48ec68103004c2088081004e052c0b5843109b63b64286800707e20fcc24d8ec705920ec4771416b829605ac409843082d713cc27a8b090132299a040c0090821009e040814b09ee13cc27a84f1004e35346a78d370802295c04c970f15dd009e04080691c1a052c00384f709e613d427881db004e3b740b58aeb15e62bc4474840107fe0f741f08ecd1dd20f2c2aa8e810e1e1bb4132402783b602040348e0d029608e4287850d1db2004c27b84f30042093404c8aeb15e2009c576424d804213dc2798a5914aa294c013c43b004e1784769423983b613c403480811c1a052c0b48af283b7020427984f10012355c0ab86fe804f001c21d8ed30cb612542188ee90aaa545c47680272d2907561ee8ecc82db0944166959c8103052c0b6808109ee13cc2788d391a76137426d8aeb1a7e0d2c6804081800e0204a0584f309ea13c41f883f908623ba42aa871503aa355c4e18d4f09da3d5c1d187b908be303a0eac0070e2a0ffc89d416d8296001ca058edd01be18f4003808128163b741ee8ecd07e2106a06fc3e11dd10206003808128163b1a040c00703b605b42a780df101e1f1c0ea8ee9010218d476685bb1d0210d4384870f0042118c33c96e708ca0fcc30e40df89ee13d406f839b1b4a011c9f741d5800e153c0ed81d51b4a04d475a940d1c7e152412a86730402190c1b941d583b6001c321940d1c7e09542a48673041a080c75a8e710aea4d120b6c1db000e3b8ca73880f0f8e05b477481d5049a36920b6c1db1dc6539c040816d1d99020600388091036203c3e384f709e60204b7283c907ba3a3428a85af1dba0974acf85f91c7e3a94121823882db18f42dd80070aaa13d474084350e121c3c76e802102da004c132c411081654141f9873715dd075677194e7101e1f1c2a081d51c7e0954339820f026a3ad2126c37b281a38fa0edd40b000d0756a068006833b16ec2268e648297001cb7d8ddc811b18d419289270b720da2034d6fb000f07540038069029637149bc945b1936372c6f68d8f2dba1f144278de7088e02320a5d67300d1023627a84f10119037e27b84f5029501a60038ddc8097034cb63400780d2001c1d0838104ca075406f967300960f84711404b83aa09941c083a1000e4de403480df033a104c0ed837d1e761ef49758f331d0a3bf427b84f507f63cfca6d8db500960ecc1cd41db87c209920cec3e11e21037e9bc841309ea13c4258967300fa0df470a945b19363cec78b8dab0f8a213c21c808d8d660edc2414069800e0e841c0826503aa01a478496db107a1f1cb3993791c2a3cec7244069800e0e841c0826503aa3a1403484f528b6326c2138f2b079e36ba034d379101e202c3e3877d2db60f841be8f3b2ce63862003c3a107020754132854709e613d42788ecd00d23b4c1bc86492db620f441b877d0fb2201c00382ff07e23b1c2218e71011a174c4f88d811d1a52242d98ef90a3e098ca8f408d800e07541328069070213c404684fb160202640098a60811b13c41ce400784ca0e0403483e11dba0e8476680070672037c37b808c81bf0e041d08ecd09ee13cc27a8d6f1026359a046c4f709ea13740ce83ff0802023406f809915f906766b58afb0bae02646b4807714bd023626e849b0a1a07141f983f1080218341e6819d02ee076c2fd406984ca01a41f08edc80d30e84766838109e613c424a8d7507423b345018e8d00fe09942d9849525021734003838103aa151c286850f0a2e3b642d193bb1c1a00cc04683f107fe3b1c1fd8ee3024601a475286f11ce10236046874108c2068a003c3a11d9a0e0413281d51c7e0f8476e80071da6125412680f91d4909360ea8e3f04ca0e041d08ecd000e3b4c1f08edd140609347464007806a5b6c167800687430f7c132439d8e0235f21c0c1d5073a0e04b7496731db90e0613281d507421114b3980ef07be3b34aa383810b0e197c65c44458872) (ReplayFast.packedGroup 6 0x110c04f8a2685370d245d8829b2a0a2a143b58b7f06622dbc37783a30e365bec5ce801318de54321d1c29b06922ec4a828a8516fe0d1c598833116de1bbc5c783a3176a12c426d8b9d175a05240098a2518de13dc0b780fd09f61e5c3ca92c71086207c3fe83e90b4a172c17d82db13c619ac5d2957f082a112a27dcf23018e2d04032938127c513de1a48bb1053654145428b7f068e2cc41988b6f0962136c5d6801318de28941d18bb50f5a1ec43d78829258e208c3fc88031e46031c1f285a517262d0403283bf05f60894783884887470d245d883a300122a121d1c3a309ee2ee21d1cb7f07462cc427d8b9300ee28940b28c6f0bda0d245d8828116823c8c3c988291e5e231c5d644fb86920ffc5d843a3868e2dfa1a4cb7f06922a141a18214869313ec5bf851116620e8c1a48bb884e309c411f86eb06cd1446288829b97720a6c5bf451196fe1454009828f0c7a13d42884515a82e2dfc288cb6f065a08521d1c013144a0e8c5d68b3116fe1d9400e8065259612cc5ce43a380260a1c148860b074513ee17d8b7f12262e7227bc34b16fd13d6a2e8077003240fa279c6db281604fa278d45b2df61b6a169c2d30da9009e1f8802689bb0b341e444d99caa419225bc2151a1a0d0c57b4301896e0c02266d3e904c10c066628c83060234ba25bccd918bd129e0d381ab140910ce260954285e7148429581f305e50dee2e7815f844a0982012c0d3004a190c3b7841081e7462c14240258c8613bc86e80d300f6536c0108065283a129c00496c9004a03cc17d8135062210cc1548e2f1a6503ce06980210c8613bc86e84a72d9200940dc930900f6027477886d912d217ac6a880f3032a10643c640f381a6190c27781b901e6008486e96c9004a536c2ac837b0816034cb6481b90ab20e6c03d84ef0552008486e80251de20024a0e930929b60ff41eb815f00ea2caa253c64319ad10ce884931b0dca222c4b48433026e1782067c0cf006600ac0349312819f036406984a7019e54ac36d40cf806600ac01080b9090a04c406784cd281604442ac8157096e1372067c0330056034c26c84a7019e190c277859f051e0984112893d099a1962067c02b094e00cc36d84cd0222129c36d8033025600ac067819f297e09ac45282c11ca11376833803522951366069807b01a60084019802b017218f408884d92942104226cc12b0f71133602f8110894f04d4019448f8a4214b434e81c680674a8464d90d9205600cc84b44838c16181c30490332bb111ae30586092a6911a631e840a86db0db412188ba88cb0edc20e446388c6471c8bb446384a63f22155c0570555118622f8013027e0e6c250445f807600fc09f444d823e0df42354269888e0edc002424d849a1f7c13444458aae0a42221c0990136032a21cc6212732112221ac9fd019510c63a3896115c50b16399873b0e8651bc28d42c3858a0b0c0184387923a12721c2c07b13590a169078387244a416414283df2df60e1490d4387a87a483a1c2d227070a0e1c03e83c9202e4872201d20f043a100a17ac2f51f1d1006717821482970fe40a540f781ee56aa06fc0df182d0d8667e8bb309a22e621afc2cd059e00c2151c2a3148610021aec36106ba0d7c65f4429997a4c042f080f90cfa25dc4e84229852208a414743cf86fe0f3c20e4401944a293c1818a4487f744fc89b83df2051036e35980da879f1acc000922e879b257464d8fda8793432c1e690cd26f20f24b7d8030879b516c86543c98cd6305c33590cf0db6373a1d3c3a70582162a1d3cf8f1d923dd21c8c05f0e3d07564b281d507210e96385871106cd0e8e3b486ed27da4d040ea836687430894148439d968e4ccc5a9439b8312238a1c0cf7d275a3f82002c543042200120f7c1ef177d0df60098021023e4d349c2813d00ae4c24066437b8e924c6a1b9c48f08390ce639682dc866f1a84192c64329850b8e319836685a71cec34f8408859337fc83983b31edd0aae02883fc85432ff48b74285a44a48841f0905884ef06e44f942659d4e55c212ec2ff0c1a13920e5c013143105e6610815114f20cdc5b3415186862e32090ca7717fd02b607180ac817b25549a340198cba072c15382ab0242054400c801f2b1206c44f981790e221c2c0d8813d0d8209dc14786090179072e0aa947904ba156c32e81cb118a03b413281b11eca021c13784191325099646292b90dde51e432e813305c60b944ce826f1d121c441b38633051d097602f93ca84830fdc1d341d58cae1554344805f8d02017c384802103aa178c480856c83ab004c3b3805f0e1209040ea80210f460a42120c05f004219fc340874300362384009828b1362071a0fac02111a105ee006801700320ef2031c04d0d61006e131801b11ad017e0cf805f00c623aa0b9c26108d9018ea0680210cfe1a043b3806302e6004c087817b0e160d9c46b8eb282f706c401087670e3a129c35f817b0dd63c4c34a828682e7018c02f80210d021cec3a1890112ca05cc0b8810d021e0ef443480670f71018e02f80210d0209840d8810d021e018c4808965045e05c41de406380be187c33f8681038d017e12e81b100261b24010867f0d021d9c02f8063051e23441da836704821c2c130935d02f9018e02f825d00261b243b380210cfe1a04a8288d705020d9c1bb870b02fa4aa409a825503ea))))) (q (q (q (ReplayFast.packedGroup 6 0x9542b4417582ea2edc5be834516a905d65be81751756004c51182b9150600245d781ad17360a44147861f282e2db4161829b0ece017c4898ddf05f65aec5d142c385722a0c0268b9b00122ebc0ba8bab096611f42d382fb11d505d615c8a83036201340ab817485732d541a18b7c84ef01343a242718072278a132cd0d06962bda12ac2a508d61f72117c04d2e0508ae2e28c1284470134009838484170bc4a5c41f19936498a0eac64300b9072628d86db053506462ba828f052209b42664003800642320bec0ed009a04420bdc1b3098d05ae209938482cb05940b59505096205ec5cc84b502e22e5a0bdc16502d6541425884c509762ea40b8c157111905ae0b2800906c105960b284bf14fa135c5cf41659e9605ac2698165173105ae7a58a8102cb12c49e24153a6f619b413b4143876a1bbc36f8607162103de026893e812f015423640738826108a00cc0091902013437f815702fa004c0048a4b02ca03dc0a186fd02d6025c04d81530e2a006402f8c611be601cc18c4153809a1bfc0048d170286055c0b58013149603dc04d8c0526360e7c33384ad0c760b0a0a1c009009a06c4a018b0481ef004c00481b1009a1bfc07b8c9b270103dea018b051a2e054c0ab948512d605f40a180f7073e199c43784070a3a14cc29286a3095a38bc2b6898c828705f456287150032017c0a18c6107ad05ae4b781908287464415b83188257334c2e9412999923f92087c6bb053504368b082111ff5040639685048173013437f40b1916e12c4050c04d02f901ce8c880dd056e0404111835880df1ca40b54067809a23aa018c06700620ae48624067856e0b445374063921a013628f804d00c6252c033404d809a019c00980090502104202ec0250b5501360d8804d187601740508523021e542c469405d8b7a30ea026c013009a0024311404d82e204340318067021e06c4010826100de013402e862d11b2047443e404d8026018c033810d036205c4087826100de0a3c0508009004201cc302822f0b8a236420c804d016202e43238c60817314ccabd82610b8a004c14785230a56542c25893cd017204a409594d9063d04ae09589e72b9d04ae010888b04ca26e2094c12911161a9c0a6412993ce0e2a05cc2fb002633a41ce94d9119502c6010810d021e05c40d8806300ce0984039822f1186068c05c806f078501ce009806300ce04340d88171021e0984037828f014200240108cc70ab209244f985ff024e25bca058bf9016222fc03940b197f20e2c36d84df11f5018e08792db0a425034a3680a10c9a4efc031871f012a05c405882491bd2016406b40b180ce5034a3680630e3e05c408792db00260254add8521014219349df9379021a06c436b944b05ce05ec1de81fd12225354447812680c7019c12c810f281a028432693bf26f204340d88013004202c436d81350252065429b80b9051e1db436a8063028504a69df940d01621b6c09680a1021e4b6c292937904921ee407b81288163043c96d8525281a02849bc810d036202c409593a70392156409441c9826a193429b82f105ce0722095c0b1026a043c96d8525014204340d8842b05ce0724095810f0042121417580f700ae119a0e4c13528da4de40ca83bd01125352058c06704b20284326810d021e00840588537039204b4189893704a907260338259021e4b6c29080a10c9a4efc9bc81b102824d3408d83ad028502c69bc8013051e049c0338259021e4b6c2928521281a028432693bf26f204340d88313208e4e9c0a180b102e204a621b814c816304b40108129049202e402680b08287063c0a140a180ce0024009815503aa028412481c928da4aa4147825909ea53e427141c980260084086810f02aa028412480b903aa019c147863d039209e413041c9833e004c0ea828f00ce18f427a868701420c4c010810d021e055412480b9025a04d41218009036207240f887a10d52536422588cb0fd107c634386710d5207c20e4ccbd039224c20f8d171201a4a6c54d91ac8143075405041db802610320eac06702aa043408781b10a6e33fc45a89f30de62642050c06702aa043408781b101424b6c12c84590a420b5c1628129266902860338013051e18f4130806702aa043408781b104560ef2033c10d021e019c05089d50a6e0a1a050c32f03b622ec0339411021a043c00481b10026008414382910a6e23fc30584f50ed2068c3dc801702ae1c7c48b81d500be0284138846d0dc60154599820b0665076e45d8067021a043c0d8801300420a1c29b8255049226743dc853103e211b40ed84350a56148c63089d31ae60cba298c10d021e0a1c29b88bb00ce14c402f89808a63019c0d8810d021e0a1c29b899d065d0c161828be905fa0c2c66d451f801225b228dd22f0f1e0a1228cc60b13c114561a183410195022e045866c8a2317b44d841c18d3a0702203c731080d0b0e161893a89c3065427044a3832a128a179c53105e509062bb8240886b065421a446b80ee11aa0e2c02110e101260248760833307140cc44fb84861f82261cb4b0b690f0626183c0880f1cf420344f78a9e21d2164c2c91c8112962df84a485e3047417844e18312203219dc33b157d112e2708dda88873e448a4443583121fc2005cb490016184a20ac28129710e8ea6f812686930d2421a409f888628cc04f8a128693) (ReplayFast.packedGroup 6 0x9441588318821f18f46e68df70772043a128ce5109b200d431e86191b9a37dc1dc86bb051e089a0ebc3ff25ce18f458685a0815b08dc0dc8c9b07fe18f40568a8907760a0ca6a40ad9936074c32188a5015a0a0403b823726120ffc3b8863d00ca075c12894d507720f4c24d919284a30a6c5c18b730c9e287a0ebcc9b03a6229405682430d5e2514a5c9135242646140eb9056815b074c0048c9b07fe02b41288643077a070c82b4251837218f420294d4815b2c3405641d383720ffc74595510af60df20a2c20f1bed02b69b68c9b07fe18f40e98145015a171c2d0414599364db41ff807700f60514973836d124a0ae460b41d3993601dc984936d0c7a0f542d041458c7a5352085c2e71149030608582cf03a621fa04fc0c1013e19d4128899f028a28c20cccc61033109ae0098c9306862bd40cf831f04d50ade04c856a85270d14648424d86c60932148c1a503562b6a147c5650ace463a124ca7501321362113c54510b5065e1c8801c831b065c1e482cd056e448a074c24901d2058a03cc00b2d9225b2005c00b07e601e40c6828e80f3089c278800b28b60c440108079132245f429985250a76311c27640798522089c0228189037201e42764291844e13c4005945b06220a9c29d85ce844f13c400583f3062206c40cf828f0fb901e6009834f0fb60a42022ce530eda002c27883111f15002e009802109e2089c149804528b60e44005876d063e0254490911909c9002e113945b09e2008414980450eda01e4b39800a80f34b8400682d280170084278822705260114a2d937900664324b7083830a7e326c3b686af25c2109c00680110e7e1e1403c800b0e560fa48d2820322cd0fa6108895680f33a3c7498f7900f24cc2149c6c90d9e156c1d284c1154a2efc29e4045ace64de44b68e2f00890a3e0098195288a00f42504045896213c41c8945b21924de46d8800905f60e44022801305260a3c5588c83147206942eb8099268631da147c28f06962af2147c2fb094e1d641b887ff104a0e442eb83e906920dec14742938012004c5608cbb1482321c04c899500d6262a022c293168e0024539834b008a2d62149caa916a5089ea2d96fb213107ee9b09380803f007c00789e1044e0a420aac6a9050903ce776902680c30554235832b232a0d5c10884ad00c2115c0fd80f305d212bc13a829281e7115c0fd92ef04ea12bc36580f288af190431884af05d21b2c189406186560d5c10884ad0c860cac1ab8211095a01840fdc6d327ae3884009877301aa0a42030c1fb00c236f43e9832b06ae0844256931b0dca0d9c3a88497002631acb8283110522139c06a93d686af3fac7be84471fc5055623581d5095a465422b93570fa601d418882150b26163c649857f00b201546de835726361b1444984a30ed2055222bc46b232a01546de81d506ae127422b8645095f4c6c372851706ce125c4a4445788ae12b6341925288af01546de931b0dca0d5c22b94b9276a09cc29689490932224a24ed31b088201d222bc6e509620c4465e821508ae163c1b3850d196511ae0f2832b040611ac24e81d52cad12760f2820308d6081424e81d521bd127622381d524a511ae7f196411e150cae1959148840308047d843d18b8e09820a6c14d28063f4a016c3d107a6148c0164469870a36c20aac35302aa0cba233c027031d116698d8ce4888b1ad414d42bf857e0f6a21cc58d0b220a6a21bc18f270e12ba208c9450d4209fca52440598c21a1c4f483d0853f14a46fb42459f2609148b640e581ca0a7a1f9c04102f90cae84b844722a10c5e1958405062e3014b06862506550e1e31783f308350be6009912b0d6e18f417c854d070e4cda17cc2f901a7034c35b8469086e1adc895866512e6104402a828f086a06e49e2839b138e0b4221bc63d0d6d0be635b912b24220be44858164886b04c401c81350042223c1fa868a885701ec250930902c5044606c811081e70b9c18980f2881b58e47e3437791fa0dda205c1652ca109fe3c1827f03aa04fa13fc40d03aa502c00980210f06153c62c8a9308160f1c13f440d8c8650242a78c5909de004c13fc41106765b2211bc771278106d600b8237036907e66c188b71a45069e0d581a7142106468578fd081ab153406a85530a460644a1f80170fc506462a9854d0e9903562ba86ef0a9a148c58885030e3e0b6c2a9861f032209fc06a910f03f10f1e01083c706d1035e9b580d6881714b429985250ba254c2203cca1080e33cc1968d16880f067c5808d17068632821e1c4eb2d9102c60588b031a320d0c65143bd8db65bec45240b1801235e468c80b107430bec03340bf817e03860098a48817f02fc3218d191332160c1de85010742102c00c8add0872172c07085ab21ba0a3cb64861509ee0b6c5b543bd817e54aa1d0cd0300d62dda145c26105150e7e55d8ab509662ae21cec04d0d250e4600983910a2220aa1c8cb5b0c7a26c21c2c1670dde0d4a1b0c8fd2b750d661ac96250aea1274148435980420a4414785e70bde375438485f6863f019c1ac831f00be11121acc31f27220e4218fc7670c7a0c7c321805f0da90c7e02f809485e30e8457442eb809a38c2043c087011e0ff216bc8b715010b4613989f303390b160ca941e81df4d84249811101de052a07dc11901f50b0ea6f937b0d090ae602689ac84ab)) (q (ReplayFast.packedGroup 6 0x8dc3b88df30c66273420e824b06fe025435985f08217056c20d4097a6da004c02581ad00764c4c048813725b61494291852126f2532c9b6941d00a6004c03d882d27a6044404b969521922c44884814c812f4c4c028813705f6014c009807b062632f488486a9012e32b413387790a063f4a048c03b25b614949bc94cb283a4c4c029801300f620b49e981110096451423088eb03720714048810b0352025417b4091873600a41548090838b4db40258013035b056c207410ba83a004c4169379021506a636d88a50c2617c48108bc3061a164c28d8481190e1c0494c4111809a00ec0884171843e0ea20b5c03f02f9056e12c8972802b00843758681002a39140dd82fe82ab0c24185829a81ff15840e240298026055401483ff148e34040048adb18ee053c68180ff0782341c1f681be829f00244c5402982aa18f4009815b02d6291c68481ad00ce0134188863718ee05c4687876909ea25bc9a082810c6633746838c49029e1b9c25a80a50d3217541df83df21ae1bfc0148e6d059a3b420b8c15b03620134a0194b482d705545fd815b18ee05ac19a8cdc82d731dc5fd863d09ea5a020adc1551a122b6c0ad92c710c605c431b816a82e31a84188832482d72d5c0d4415b82aa2b6c0098d09148e02641c980a518920a040df41438c7a050c585415582d6004c0aa8a09068628ea0aac15b07fe1dc40aa831102d605c40e881e30ebe12da0e8c1b908524f120b8c16b1315056e0ad8c9102b605ac1a18af282d7055417d815b0c7a004c18880091abe324452d81ab2a7a1ffc3fa81710c1207446b0876909ea33bc6a285271a9e1aac1b386ed1aae12ec0b5849083a30024149417180120bfa0aac06702e21abc190815502b6004c99a81d703ca06aca9e87f726a20744579822f1a764f541a38208845f18241a58d610dbe30620e8c3ff03a108261048c10844f0004915417182aa056c192811d02e2357a0ebc11d02e2296a0aac6a106421aac0e883ff02a9074608e82ff02e306e4056814082b7056c03381d082b70c440b89609116e12c40ad85010c7a004c0eb82272c2e1da41b386ed16c9089e3b48633004204740d8822f261201ec354856f09464c020ebc171116e12c40ad863d12c907460b89609116e12c40ad863d12ca0cdc25887690a0218f4b0b83670dda07444d3417185f60cdc190415b82b60e84009876512f6075a0adcc2b00261d940eb834b02b60c24559415b8a0222dc258817102b622da0ebc1d714b905c60b884ca84130a0462741e383560c841b887ff0f3600240f18d35056e2bb20f1c1ab06420dc43ff879b03c6082469b82b715dd08260d583710ffe18f423988010cd61bdc81f8c730fea1e6c1048aeb15e23ca4566420983560adc1988cec83c72bdc15b8d3c83af2e440eb8309192d075e0d583710ffe1e6c0eb8d611226352a0ebc3ff001234fc15b8af883a718f46308f3683a311f46f141ad835a0a440048d0882ef09fc4ed40e381c609ac68540e381c605dc57a40e39ac602c40048d5d08fa038c0e98d5c81c7358c0718ccf060e05d2071c1d101c5074eb048d0a83a305dc57a80091aba0bec05889131a1505de64983431a1505ce21f84b882bb11a41a9415b9ab611da095c26f044a1de2062ca2b018a2fea071c1b1009a321204bcca12c1231ea043c1d1031901de03b8643012e090c043811d0a5e12a4190936d193618f406940878c86021c173809681a713fc23183b109b2095c91c40cf89020ce203bc24300ee033c02a826d26121eaa067c63d00961b8a04bc36d019e00ec06982430c7a01dc98492cf03c6148c11f903f164e033c1218ce30c86025c45240d383620134121807706da033c2d6930928065662067c63d02b9025e31e8077105a0572045c643010f326c056876d05fe18f404583db07e2222c7da80d300ee021c03d828110aa530c36d93870f1209dc3508939012e51f4a06812b04c1025e445839b0f0a13f401184ab20da082426783b12339022e03b80ad00f6215417f94c3114e1b6c6a8808b1cf6019c071408b85564fbc357863d0c320aac6fb94d51512033c76b911d041e089c2b183a30e4251041474087815a01dc42a82ff0042530c6a88097010e05cc0ad872107fa08f4045893504b9056e9c9819f02b505ce36d94c30cae4e1c3b681c1114e18f43c483db2752277c2ae83b909f9025ea618d51270e1db40e086db114e02b403b885505fe18f4010809707361e341fe81730f1209dc0bb81d3079600547ff85ce83a7530c36d8657114e10b20bbc4ab0046133c0bb8e5520fa0f648384173a986354405680770eda215417f878d07fa056c14c886d08d9056e272849501c74e1c3b681c10db60084272860d002a13b204bc021009a00e4a3e809705560f6c2e4815b229d025e21a83f5012d02b664d80ad07fe18f432181d30372002411b80e31512012c23083bb281a0a0c58681d7266a02541e785f0821f098414340e3815a190c03b83ff021e038c00481b90c6605cc0ca839b04fa00e43d34173815a190c03b810f01c606e403d9309004218f420c878d02e5075e03b832104920a8a071c1b90ee218f402a931310da00e41cd878d01c627cc20a87c8821f01dc0dc83ff021e015413c826d262607dc4f980390735043e03b83ff25ce074c03d8643015a075c087894519ce18f41dc8ed71072) (q (ReplayFast.packedGroup 6 0x191c2f5867f0d02001c0ac80c902260632064c70b0c8e017c3b385eb0d02001c0c383670d3a002c1b4936101920086385876706ce1a7c34e83690c8e1c5402f8b0b004210da064c1310ab2044c73983b902f102960c48193032a04f42ac937a800f1a04385876706ce09e434f86470bd6006c33f805f02ce03d40da821b0b8e08ccb7e8007069a2b7c05293a50326062409e822326f502961548011259e13ec00e846f051a02b4571400781962f041ca821f066a2f8c6008c03014a045c0a48007049a214c70e401b8d02017c3b381af03a2006c0648add16d60d340c381208227117c96d40c982a2061c28a401b80b206bc3b391130cfe1a040fa80b100361b1c12e81d100be070410488f111ea2b7457d81ab02a21d8c1a081131602032417e8235158d044e0898508838319fc340801b03ea02c4363825d00b2074402f8343069a265c5b5899b01c2344411681c1080d08b607088c7045a34520e8c1af0cfe1a0402f8767156a094463d834706622f4c634818704ba07d402c8c9901621c7425881d1118e327c116c8570335061e2f58367030e08b413c41d19942256c4ac8251003607d436380b10383044c32941af835e31ec02f8ab50dde22aa0d7c6ef00be06165b58151865a0d0c56740c780be031c12a88ac818f017c196834303822b3a039c05f2c120544063805f2c12220c0a88073156e06144308843035e14045578ddf15721bb433586610ece1c74258845082a30c240a841c180be11ec5854185818e017c0d7825500e62adc5578ddf1572140433086ed2c120bec07e805f0ece1c740b3800b038204fc20e91df29960f42063c05f04aa07444418863258e582417d818501fa05a44ae80c6830b13240e88765013206120e8c1d10662092a039c2552c120bec33f868100be06bc3b3869f00e60d9c2fe81f518e253fc2c188f680e70954441885d10a2017c28086e10dda097c557839f157201cc248425f866231b40398cb084ab1a0402f876708f611bc55b811f04aa1cf437582570572123c55982fb1bc9095634087670d3e0a641b383b50c1e0d3a0cdc1a5056d016e0cd805a836b003c0da423d8dde22820f8c1f1202908d6188841084630dec1a941d38806063a0abc709154103b607683c4829719845f341078cc2248a02dc05b0295035e15982f481a3137ca9840b586aa0d8c3c240a1808a0174031404d809a00ec4864061809a02d202bc51f008b013437f9381009a015c37f815712d606c4188819f0eda09540508045063e12c4004803b0c660bec39c8235263638bc217405783a60134004866103621bfca42940312d624cc0ab80630076015c15683131cea041c068936b01ae49ec3a682fb009a01d4118806117e103460d88ba10afa0eb429680d0820f21bcac5857d020d074e00482ff0c12028402686ff12d60b141fe85c303a63d5a10bc64505c5079e2328cae838b0a3c3a381c506c9065e31e839106b103c6332836c80b3198402c819d0c7a0e4407888cd294903c602c863d0b55016602c863d069d01660ce80f10722065c01d92a70cca06741c886db042a065c31e805901c631dc190823d03560194b0687fb0ffe1f3c3cd937719122ba40f28217169101661c881970cc250f402c88a50a0e09c41104059833a0e4436d81970cc203c414982e703720bcc9ee811d00b2015409e80390521065e1c8801d032e0674a1e83910db603c431e825b254e45940f3832112162d220f3c6db031e141c98b82e72425065e12f8196833b06740f38660833b1a1c13f866107221f5c3b7843281e319841d1837701e20aa42968391037206721d1c37701e20a9431e834f05e2106a0ced3b526f60672078c0ed01e20e449e4866086ef19841c8837702a60474111813c86ef06e43304185a64e06142ea433b80360d3a153c2a51b5a0a9a010c67f0d0200841bb833b1646063a13ac275069d07160d581c487433c944c34393856a42e21b0c029062505c60009296804300841b04013802605c20adc01302b5031600980c4813f004c04f401f8026007a1c7c0210d49069e00981a686fb004c215437780420dda178c01305e10a2e009828a86b3004c1ac431f80260c7a1b2c01308610d8e009953486930084382433780260d22114c01304510cd60098894864b004c1b24319802619d2017c013005d0c36009846c8617004c1c7412580420492183c02111bd0bde0098a6a810b004c04242d38026280215cc0210be90ac60098ac8855f004c4cf42a38026281a14cc0210c4d0a4e009930885230084345428f80262582066c021019909e6010890084ef008447e426b802657e2133c0132ba9097601088ec82ff00840bf425780422322128c0131479092e0098a368493004c520423f802628e211ec013147508de0098a1c845f004c513421f802628a2104c013141508060098a4c83c7004c51041d7802628ba0e8c013140907160098a0e835b004c53641a98026293a0bbc013141905360098a148223004c534410b8026294206ad141042248b204bc91d04fe0352048cf8904fe02447ed82011f4102468c6840c80f72d64539833f1689014e0bb833c80970abc86d403b822200ec025801327a620b4989807b00a60144a0e936d29964de496d82590a42148c29280911126025c004810b1bfa5a548648b112212428c855410b80124de40e683130216) (ReplayFast.packedGroup 6 0x10482b807180820164957404fa41a484414e849524120dd42b2877f0f76013c3259185242e52e403892bc81d31594110920881b7010482b8041006e032417c805904c2036c02c94d525ce171c1fa8df30909036e14283c9226a016490a921302da09843de92eb07be482c14e92e7140644a490483eb241a15941cc40d781e244d412992148037198431e801a819300ec01b401b8036278a020cc9b006f3f2c01b943d1fb100de7e5803726f23e3a01bc1cd01ae00dc3358091008209b47e580c91faa4b5c00681ef268d03261f08f608083172c0e68261003900de7b085cb039a08ec06b8fcb1fb601041e483a711121ef40748fd7030200dc7d9889707c2098c7ea927b1f9a159420f8fd100fa036a01bc5cb039a08ec06b80e9030201041e48fdb1ec2152413683df0e0205a47e78a9d006d01067e580411fb607342ce80c91fae3d842e581cd047656743e188730a921c041428fcb10be0e747e840d781d2035c7eb40e9a8b63f2a06bcfcb1ec2035c1ef8fcf07c23f5403e819081af3d8406b92d71f95035e06b80db87be3f3a06bcfcb1d0a3f347a087bf0ef615247ed80db050903260be80d6816b098442340699fea3dac1ef900a8093088c0398049016a59cc03440c78002000c7f683dd250901a61c8808906e60f6c03481b3048101a6286812d098e01a4210829680d315cc03483ac816b01cc0968049044659cc0538391037202dc05a830b0f1204a41f883b327fe48d41f0905e816f5b242338387072d02d623396b90155029e0dc87310b8602ac9e04049ace601cc053812d0722088c0dc8009161606fc4c580a5048617743b580150dde31840348361015632bc6fb80b5053205fc9ae840906ce3b5c13a8049151e463a05ac98b002a0d841c881bf161615741308225069d02ae6f987a52e0e068a053c39100121e0c052cb0b05b6262a04bd6c90ede5a540bd842080f70a5c0c740738446006cb398126803706e4111866d08363c1c00480730ede017403d89e9000e124c36d8ef1001e006c1fe407b8372088c78380730ede01740a980ed2d92002c0a0811b0cda00243f784eb00f6063c24781fd2dfe3e245c88a7b067e2da203dc0730ede01ec299852504fe0d2203dc1b9044619b400480732d9213ac3f78f070ede054c076800b0282046c4a893a71de2027439f96ff17f2016403d818b01563eba039d6730372088c336805902a63c1c00480730ed627a424987ef001e025c20e8caf29aa3b5c10688bd2ca5025e3a78e0907ad01ce0dc82230282046c02c81531e0e053c03981ed043a02260f38df680e701640e994530602175c182405f85e20d3a02ec2c30ae615ec36e4043808a019a019c0891125008e021823f00422ac40d28c77002a321c0118c830bae02640194043847e008402181a51561010e0108ab1042a31dc0118c83047e026401980211562008c6418c770b1a172c0214023804601741ff8c7880bb08fc0118009156206e43b8805d190e0fac319809909ae066c3c9879510a2207c435833f18ca31ec995956d0bbe0f945e683bf05025bfca2780b508ba1102011c0211562320402e8c8718ee008c99e405d80ba00845588c77190208fc00a821509020b74011c863258e08fc011844880bb18f411f8009156231dc63d8099002a08541ff847f18f20a5405396fb103a1bdc63f404398ee08fc04c8c7b08fe0a54a2d800280674d0c5a3402380d62d1a010c05700cd006e86e83d6802b001c3b38015063e052a00ac007032e36c437586e9063e250c0dc809321920c1c423834f0836108c02e809715d2174c390821d03f61dd2003c27f000e5b2400d801503b5006e33080070ece1c7401180150dde1bb400d9075108e055c33080230e9a001c011803300be05e47d588cb02e6031c569401b8cc2008c00a8847069e1d3413b87670dde4e1c1888569006600849c0868104ae06ec07580fb003500860118015000e017c3b396c90cc200840998311108e585c38e80430dde1bb41a7801f00e602ec0744073802a001cb6481da80874d843a681f680471a0496d803f0086004400dc00700361d9c0ce80230e390056340838300be001c31e89650286001c31e87670e3a01cc33f868103ea0f1c019818f002a0afa039c007278900ce02c80072c2e52fc13f80210c8e04d402c800700360364011cea300461e22010c059000e19fc3408965038d001e33f8681000e07d419d40078d021c2c3b3836704f216bc34f869d06d2191c2f58715003619fc02f86fd000e0084039818701ea171c11996fd257a002c052878d08b65c64193811303fe130c20b803303720f8c12980b7019608bc5dd88b917b101ce02f816700421a04385876706ce09e43238715027e044c03980ad04520982039c70b0c8e008409f80650ece0d9c34f800700be2adc258801b038a2b4c2378073156208fc04c810080431c2c3b386470bd6017c07693610016029419380210e161d9c1b3869f000e017c2f5864701da02941938ab706ba03f4258801b0262156405180c915a611bc03981c51562316c11f8c65022e051c11c87ad02dd01ce039801a8193017c340870b0c8e044c09885590ece17ac07680a5064e059c38a80ad04c209bc1a740078d021c2c3b383670d3e191c2f5801b00be001c28a832d0686061c5688ac305fa0a142388b0a800f1c2c3b383670d3a)))) (q (q (ReplayFast.packedGroup 6 0x2cc1e98195017200f41898b2502cd00f697380330502182c0168f450b8609f40ca80b90c7a191c0ae4033802e4b9c31e810e805b00f4189802d050e18f402686c90d3a00cc0ae404d805a00f4189876d09061d04454932b065d00f6016828705d207cc0198385042d00ce9aa81b105a100b600b92e71295005e17f803d002e0f54291935d005a1bd401993791c425c3c0dc89e9016e262a00bc03d006600b49bc863d001e005ca6493b925b6148417f83ab008a1bdc021c18f131500cea18852307aa3d9c019403da6f200aa008c0110c7a1b8c00882430c7a338c9b692f703be0774291800f07aa0fc41fa824f00523704186401180860044973824307fe53a44a0864313be00f40068243008a070c1698337031e073c9bc8244807b003454c8f89007a102a021c00d0486010a008c24300220034021c2fb00390046973800d04864e4c2e986f907fe53a40218011096218f432189df040e233c6718c3f1cce0d84b4e804d0995004602192e7001a090c9c985d30df20ffca74864313be085c10388cf19c6504461f8e6706c2077434f869b00224e8c22c404382ca4b9c1ff9651001a53a41218643007a338c733403d8c860594006863d06de4b9ca7483ff0072026c1644039846e22dc0f1402b824e0036032802b002600ac056808b00ee010c047803d001a00ec1498321007201b46028b7b05021914321805a80db01940368c07043e0abc067406d80ca0a04322864300b60ac411b80cf0535016e31e83b924f602f402d81451dad016e31e81151f6a083c728403980ca010c01580ad00ee022c190803902aa08541878481014a1d940e2850b10c64b1c14081cb0a72112453840398056022c0568155042a0c3c5a9402b8086023c01e863d00b6107401d896307b600ac17f82fb001a190c6fb80390762034c1fc889300da127c24c82170afa2c8c4c18ec50b260bdca24406d8086023c01e863d00b600ac17f83f911260f6c304800d0526036427481630dbe22cc59183128073010c047803d0c7a016c3218df70076191401c91911dae258c01582ff05f6594401482050af20d84304813705f6010c31e81a105960e8415d903880b700ac17f83f51126010c047800d0076191406584a51b7a0322015c12f00860a4c3b883ff278200ac140805b0506029c97383d309b60ca4036405b8c8600ac14086330086023c01e863d00761e7c1ff87710a0200e406c80650c3210748c88df7019a224c051832500b615941d881c30126165443d884f0912121c21d84530f0a418a049c2fb0c7a1ae437180c480b70ffc3b88043011e00f4006805b0cf6034a02dc043011e0334449803d0ee24f041ff813701a643e4049805a819b010c047803d0c7a190c6fb841d00560a041ff8771001a065406683b101a65b0433d822b021103360158281008606fa015c6430c66010c047803d0c7a00ec3cf877127820ffc01c802b001a186413382871126090c1418ed7232237dc06680292972098461b84e1059a1cec0ec85130cf61f1481c80d30f522a44854954081a718f40f040cd801a18f420e8df70762098461b873b0cf606dc26c40938a5a125c049408f8c86023a052c29b06321c4c19c8b2c811f03340459313014a0bfc04786090442014497080550076034c49685d30196121406b832109b2394402583b9058e123206bc64501b222940148c952dfd034e98980510076015406440cd814a0bfc9898051011e015401d88930192032e617892c819318f4130830c814b4b84989805100aa088401d863d0ee202b411181b905f6224c31980cb050e03342b080ff04c230dc39d82cb014a173c06481870801033605680cb050e4c4c028889307fe1dc49e082830c664b8401d863d0442098461b86c906c2136420e8df7076206da065d2e10076088c9898051015a224c02a822101b20a0428c822b042e032c36483610c7a034c26c8a970095032e140931300a202b4449805501b2146411582170ee24f040dc92e1007618f42b080cb09b6058403640cba6260144449805501b20df4b32897904f20e3a064c03b04422b54032827b0546257c011408f8c120aaa03fcf5907be3e52038c01506a5013e02481b918d659f2020c63d07663a1493b40359c5e305c02082e5009e4dac07c86f9042e00d2027ce2f182e010418893010e4601641af80f30d5200247e982db0309011e09582608083305c9918313002a0d7c0798fd3033e309201ac8471daa0d3a013c25b0039004e01b81d50082415c038801301b6010401b80c901ae009c03380ca804f0be414e905701324824142812303ae1154755920c8027036c02080370192016490a913523a603ac82b801300720f2415d93290f7a4b4c01a91b713be25048c283b904c64b04904802705f100d689a905700b2485471e91d28027415c8e98059242a035c89a835b242603b43de87c50fa203c400983b913be46dc212820a802703a406692d30fa2415c01a81bd011e0f2406e8013236e01fc2d98ef904c60f840274013a0ae00d44ef8941230a098ca3992c1008e48241f88833002503363f283790caa03943288315272646da047c7e520ae023c13189411c7a46da047c035112e46dc4ef9393011e461418a947301ca011c066920c81e3474c15a913481db474c02c9215226a3d0499483b9057601541e481310416223c139829081d7) (q (ReplayFast.packedGroup 6 0x2e04010844f16ed01be3a6802c80d3003c00840558d5e02ca021c05527dd008e1a8802180460044021800f16b2010c010834b14e5010e0378011001e010c004834b00d101be0378011001e01640d5809d042a01dc5e1953d10ca1fec04d87cf00d6086400481cd046200b204ec06f013a16943fe88870022003c004801f0696175cb0f8ab2813b00440078303001208d400f834b155901be008800f00120a8a018d38704fe027200bc0152042067c3f9400f80924f1402c850f005a005c64d944529564e043b5803d2df618540078718802f00b400a93c509b6143c3b5803d0c2a02ec4bb8017027e52ac09d811d00de005414b876b278a143c165931b0182021401840c1814a016410a8c9d1916163423c846702e1005e01693c50a1e136c3b5803d12ee02ec30a801500b200ec0ea8017012a037c98d9385042a32740528c8b0b1a11e4929401783aa00ec00a80170181003e9e2850f007a0e0c9708521001e1a1487840c180b20304b8c9191121e1072060c0a523223b5c6fb82cd064502ce2c980b28017096400540ad86aa5c62053c62921bd012e1218028803f012c00f803d00bf04bc3b782350012017c2e7802d01461c84053893880bf0a4c06c96c90ede08d400483f70fa635441fc83671126127c02f8162803f012c1c881b900f25b2411a8009017202d4024803d0276046c0168029003e50d40568230803f18540c787212d660e5c00f8114816b047c04b8c6a809700e400480d9135a1dbc0dc80d9016a017401d8079001202e401288a51ca2136402582c70492026456040bd88e20fba05ac081023e02d205cc0b7029e358205bc501002102d68a1833c816710e404f4001800202d202fc00100bd02c600080e2815b00040ad4079800201e200fc001003d02a600081a6814b000405840a380020bc204fc00102e9026e00082888127000416a408f80022e2a045c00109f1022600089a4810b00046a3407f800220ea03ec001063501ee000808480ef00048b24073800213ba038c00110ed01b6000910280d3000455e40618002080202dc00115c9013e0008d2e809b00046944045800206b2021c001197501060008d20807b000420d4033800234c2015c0011ad9005e000871503d6005c00884db0ba6173413e802b051500b6000834e805707ac38880070331005e000801712d900a60008846802f001c63081eb074a1c4438589550a1e02ac1779126802300044b6400d85c20a9a005c55d26fe1a22002c2730249000e09a803480030004b7d80408003010c00b8643002218f4006800b00020a7c6fb803d06fd0006015800d002e002c0308313000a010c32180110c7a00040148ff7000600b4019804507be07c2019c011008600a4321863d1fee33e400b402dac6a3dcc17086b31ebe0852001c643002218f47fb801700560bec14d80330d663dca000c02b001a005c0058061000a010c32180110c7a01340168361076e00040019177220e1b1404f402d809a00ac0058313000a003402180170c86004431e8cbd005a000494f9177220e0b8490182bd071500b60158017001600b2026c02b001a005c0058061000a190c17d863d0066000c016c3b706c1002e002800d0056010c00b864305f6004431e876d06224324026800b018e0bac38b802d076e013c205402d8086190c01582fb06a60a04618802d02ca00cc7b6404f8c7a1db432190c90e2e1b54021802b005a08c4301404d8c8600ac17d80110c7a0a7c044840a800b003401580430c86004431e87712782012463581b91c4204ec88c800b02321a6c6fb837f23223b5c657808922120012022c10d250d010e9bc8041802218f4321800d011200ac1b080150186262a00bc63d002e004420e40178c8600ac17d80110c7a18649bc8171008213fc0068545002e084402180630066421c83b96fb0b62030445740438c7a004432183ff26f213fc30c804102e2003400b8105009e41bc93883df24c9010631e82a0807b1acc14d403980e604fa015c00d002218f401594d5006e516c9bc96732df60a141fd83c9079a09a4113402b805600f4006801128b6010410980430d7600e2021d6fb0c7a22bc36d844480834de4a2d800d002218f4b7d800122ee25d40e4403d802218f40068caf28b63fdc00b86bb26f200a44ba803989e60a6a014c63d00fe3e7a00bc63d00d100463218011001a03dc00b83ff00522ef401c4029802200a400b937907fe003431e96732df6305c38f87d50666184a01cc01700520ffcb7d8106805300ac008c01100520114038402980220c4401482810c7a00e49bc82610ba6205c8614039802e190c0228011002a0fc400680428053004400a801707fe011427640118626005c014804507e2190c01e803907fe0bec006863d059232f400895cf0716010402683e11bdd0136026859305ee11d40fc404dadf659cc7df4041876e0ecc0548040802300e400b83f1001a190c12282c9007a004431e8fa307c249b4b7d807d2ce6112c2c0889921ee3e0454790e4807b005c1f8800d00f60d8201cc643002e00341f89379031e0d82016c63d0fcd005e17f800d005a00e401e8153002d00f617f87710b7e4c2c1ea4017802e00b417f92e70e761dc400681b900e627dc9e18677019100e6016802a8067059401c82b101320b5a016c0330c164b9c0168f450b860a0410b873304fa) (ReplayFast.packedGroup 6 0x62002c00500760034004802d00ae001a006c057131600544c5800f000a00b40148135026e00ec01082fb0626008c01a801b001a197409589310d51003611e86c2800b018c000800d025a04cc00280330886063c01f80ee800b00e40068133063a262c009940d007e05ac3f7802d062602540024013801a0bec0588049038a0074016831300461aa45d08d910086039a006c02105f60034015801f001200b41888019002e51140c7802f0025005e0008f912c12005a00fc00f0012007c01ec345003100ae0158020807300544c5400d85f600340158009002a005c00c86632c1100ae69681bf0d864e043ed802c80470004045916c803b012c02640138fa6024a006c00f0066262a003c01504610006011800700420004020400780425bec1af4001801a197400082ed000e259a006c00107e60112000c01d000200a40168059039a1d32000c00d00b2008413f81cd00260d7c04180008027004c0e682cf012100760068297005a003400e80150142184a00ec029004209fc00981cd00624dec06893e31c990036025802900420074009801900564d5c00687eb033e00541a18345031e2be2015c01d005a00ac01083910026073416687990072197402340398026073401c402b803a004c031802b06260054309402b805a073400e839105c20c44004802b0cba00f4023c133008d00f60098063005a4e0434387db02f100ae01081cd07221e7c01e401d8026007401681cd00560164027815f2b11013e01080190026073436d8155006e013c16780d4809f019c9bd81790fb6184a026cbc7062d00f616780131fd624ac8cd4039807a08443c3402b80420b0426e4013844600ac009803900120bec02b840b001e30aa01cc1cd00b2004c0168057008a001c11840138042019416080128057088c010803909ba00ac00c4039807200a401681cd01b2013c188804d044a0a92027c021026a073401a803901b200a401681cd0722562c65287db0d0d0136014839104c100e6010804d04fe00a40168135072207343a682cd056a00e2026c13506bd01161af8020808700b43a6802880830b341c9403980723cd201ed0a1215a080c7c14039840a429a019c079001100ae1848020804f01b412c813904f9008e02480108013008c0088009001e17c2011c0110012003c015802313de2a1a011c02b0022008c00c802d004e00cc1a28020806700641878009001e0534417847f160d00ae00c83430041009e00c875f00aa0024007809f01520c3c1b889f50ff61ffc0f2889f0f3600cc4428039004e00aa01cc019014601c2019c30f001e009c022402380321d7c02a80110012003c011809f015201ac1878371008a1fec44f802783060292011c0190022008c17d802700ca0024007804918d600cc31283af029a05dc34881e8806711e4088834b02ed009e032801903720024007806b105e11e402494ab174e0d2c53f402380ca00e4008401b807601ba00cc0110032003c00d802700461644035810b01c200cc14b81a908fe2f82019c01b001e009c00c802300d6042c07080650ede01e401681b9009200e401e85d718d651141c886150159008e00780b90012008c56d4027804e00cc024807d052e40240dc94ab2b91009e0dc802700921dbc019801b001e0064a2d96fb007a166436d9099072200b405d8355084e40047fe8f7f200a400c2c8844700fd009e02480330036003c00c802d00823f9c2c880b903725a2c681838106ae02347e08391004e251466a803c808300cc024827f06ae02fa019c019007600cc3b78079046a00940208135270e24e41dc4041846a1dbc0dc803b0032010c1c88040808701e49c383b9073619da020c0d9046a003c00f80792d921dbc0208c9519ce4262020c0210076003c00c8075154a2efc9da83b9025e06e401d801b0156175c5978ed6806706e400c829700fa00cc2cb82ad020601441dd8029048606e401d8389297e091c29295c90e9223048b69299251204d444c90f6806701f414b81b9001200ec0078019229a494c0198391026a497cae48041005200b4131804320d2225c60e8225015d010e34380a680834cfc17080210d0e01d2019c07d052e494c01d80190772010c4f195c8803700cc05880a50036013403080090102016c03c8041013211c48324033801e00cc05284d10162018400c806b009e01f43a9866f08fe20c440888151082228c2288183296203f417d89e30081006e052848b001e00241e1800f006612f424580b1009e01f423f82970012003cab04019803201a45c04019813e2dcc00c86af00fa017c03b85cb00362de40048a7916ee1d6c33784d5296222744518881110e523c383401b80ee0e4400d407780be027c00c86af00fa0a5c2eb80090562423202fcb7b013e0064357807d16e6120411b8b390d79006605b805f16f20a6c5bd823516ba1a5c08b96c90962003c5c08237003229e404f804b164201dc02480990bae0b6419f8b67044a028c03d81e5077e0f9c41088270fda1e7416f8a95089101de5b98237013e2dd405e90bc80bf0a6c08f842300be2dec11a807900424c8c0408097016a00ec06c886f00e9017e02f8b7308f62dda02fc29b11160e34211869f046e027c03b883f108620a44308e112d422dd45bd95f7001e1dbc0dc96c9089a131c02f94aa80ef0a6c2118413016e00645bd8a79001e))) (q (ReplayFast.packedGroup 3 0xdaa006c015001a02e401e8020801b000c00c80150076000407b8005006e184c035826a800f4de49094005800600ec00080f70042001c00a80190612184a001c005001a000c010800101ee0054696400d80060004008876f0372014c02e80790036009400940058042000c06c80010062088c1cd8017010d000e0048297004200040338321003200341a1808880030e44002827f0042000401d800280030e440028001277e511400e40018722001414b8311004209fc039945b00021a348924001802a0284a2d80011fa50076013802c80030004195401b8002394200bd3e30059004e000934e801b000489e400782aa) (q (ReplayFast.packedGroup 1 0x2400182970076000407b80050032002c00780070112023c6f2808480170064006800900060a5c01d800101ee001405c843d0696099459a800b0112) (ReplayFast.packedGroup 0 0x29001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34659 : (runProg 6 (evenMask 217) (s34659,get4 s34659 0) p34659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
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
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h34 h38 h70 h76 h84 h88 h90 h94 h96 h100 h102 h104 h106 h108
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34659 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,Z6871,(R u1 Z3 1)⟩,⟨Z972,(R Z4751 u84 84),Z7629,Z972⟩,⟨(R u104 Z2065 104),(R Z5367 u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2815 63),Z6112,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,(R Z7026 u70 70),(R u1 Z201 1)⟩,⟨(R u88 Z1212 88),(R Z5069 u84 84),(R Z7811 u108 108),(R u88 Z1212 88)⟩,⟨Z2259,(R (R Z5538 u90 90) u96 96),Z2259,Z2259⟩,⟨Z3002,Z6286,Z3002,Z3002⟩⟩,⟨⟨(R Z480 u12 12),Z4186,Z7172,(R Z480 u12 12)⟩,⟨Z1398,(R Z5174 u106 106),Z1398,Z1398⟩,⟨Z2454,(R (R Z5709 u96 96) u100 100),Z2454,Z2454⟩,⟨(R u30 Z3195 30),Z6595,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4476 u100 100),(R Z7322 u34 34),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5267 u84 84) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,Z5853,Z2645,Z2645⟩,⟨Z3327,(R Z6743 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3674,(R Z6899 u70 70),(R u65 Z29 65)⟩,⟨Z1046,(R Z4780 u84 84),(R Z7678 u108 108),Z1046⟩,⟨Z2099,(R Z5397 u106 106),Z2099,Z2099⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6152 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z268,Z3861,Z7050,Z268⟩,⟨Z1274,Z5086,Z1274,Z1274⟩,⟨Z2339,(R (R Z5568 u90 90) u106 106),Z2339,Z2339⟩,⟨(R u127 Z3051 127),(R Z6409 u34 34),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4259 u90 90),Z7200,(R u79 Z550 79)⟩,⟨Z1493,(R (R Z5197 u84 84) u96 96),Z1493,Z1493⟩,⟨(R u113 Z2525 113),(R Z5740 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3229 u94 94),Z6627,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4532 u96 96),(R Z7383 u108 108),(R u79 Z754 79)⟩,⟨Z1791,(R Z5299 u84 84),Z1791,Z1791⟩,⟨Z2684,Z5982,Z2684,Z2684⟩,⟨Z3412,Z6763,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R (R Z6927 u70 70) u108 108),(R u65 Z70 65)⟩,⟨Z1075,(R Z4825 u90 90),(R Z7744 u34 34),Z1075⟩,⟨Z2146,(R Z5430 u90 90),Z2146,Z2146⟩,⟨(R u88 Z2903 88),(R Z6196 u34 34),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z354,Z4002,(R Z7102 u108 108),Z354⟩,⟨(R u30 Z1299 30),(R Z5114 u90 90),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u38 Z2356 38),(R (R Z5598 u96 96) u100 100),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3095,Z6490,Z3095,Z3095⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4314 u90 90),Z7237,(R (R u76 Z616 76) u108 108)⟩,⟨(R u30 Z1511 30),(R Z5220 u84 84),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u49 Z2542 49),(R (R Z5768 u100 100) u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3256 127),Z6692,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4572 u100 100),(R Z7450 u34 34),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1873 38),(R Z5316 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2739 113),Z6028,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,Z6812,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R (R Z6993 u34 34) u70 70),(R u65 Z130 65)⟩,⟨(R (R Z1127 u70 70) u94 94),(R Z4885 u106 106),(R Z7767 u34 34),(R (R Z1127 u70 70) u94 94)⟩,⟨Z2231,(R Z5519 u90 90),Z2231,Z2231⟩,⟨(R u113 Z2953 113),Z6231,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4142,(R Z7135 u34 34),(R u1 Z420 1)⟩,⟨Z1369,(R Z5143 u96 96),Z1369,Z1369⟩,⟨Z2390,(R Z5657 u96 96),Z2390,Z2390⟩,⟨Z3124,(R Z6558 u34 34),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),(R Z4408 u90 90),Z7271,(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5240 u84 84) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2593,(R Z5785 u100 100),Z2593,Z2593⟩,⟨(R u63 Z3272 63),(R Z6719 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4668 u106 106),(R Z7594 u34 34),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1944 38),Z5340,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2775,(R Z6066 u70 70),Z2775,Z2775⟩,⟨Z3542,(R Z6842 u34 34),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R Z6875 u108 108),(R u1 Z15 1)⟩,⟨Z979,(R Z4758 u100 100),(R Z7643 u34 34),Z979⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5372 u96 96),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u127 Z2840 127),Z6124,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R (R Z7030 u70 70) u108 108),(R u65 Z233 65)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),Z5073,(R Z7834 u108 108),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨(R Z2268 u12 12),(R (R Z5543 u90 90) u100 100),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6292,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z484,(R (R Z4199 u84 84) u90 90),(R Z7178 u34 34),Z484⟩,⟨Z1405,Z5178,Z1405,Z1405⟩,⟨(R Z2478 u40 40),(R (R Z5713 u96 96) u100 100),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3208,Z6607,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z742 79),Z4498,Z7340,(R u79 Z742 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5272 u84 84) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2661,Z5882,Z2661,Z2661⟩,⟨Z3357,Z6748,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R Z6905 u70 70),(R u65 Z34 65)⟩,⟨Z1053,(R Z4788 u96 96),Z7682,Z1053⟩,⟨Z2107,(R Z5402 u106 106),Z2107,Z2107⟩,⟨Z2886,Z6163,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z320 15),Z3868,(R Z7058 u34 34),(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),(R Z5092 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2343,(R Z5573 u90 90),Z2343,Z2343⟩,⟨(R u127 Z3062 127),Z6416,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4274 u100 100),Z7219,(R u79 Z557 79)⟩,⟨(R Z1497 u94 94),(R Z5202 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2529 113),(R Z5744 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3237 63),Z6660,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4540 u96 96),(R Z7389 u108 108),(R u15 Z762 15)⟩,⟨(R Z1813 u100 100),(R Z5303 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),Z5996,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3418,(R Z6774 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R Z6937 u70 70),(R u1 Z91 1)⟩,⟨Z1083,(R (R Z4852 u96 96) u106 106),(R (R Z7754 u34 34) u108 108),Z1083⟩,⟨Z2155,(R (R Z5454 u96 96) u100 100),Z2155,Z2155⟩,⟨(R u49 Z2920 49),Z6203,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4018,Z7106,(R (R Z377 u24 24) u40 40)⟩,⟨Z1303,Z5125,Z1303,Z1303⟩,⟨Z2361,(R Z5607 u96 96),Z2361,Z2361⟩,⟨Z3101,(R Z6536 u34 34),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z622 15),(R Z4328 u96 96),(R (R Z7252 u34 34) u108 108),(R u15 Z622 15)⟩,⟨(R u30 Z1515 30),(R (R (R Z5225 u84 84) u90 90) u100 100),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u49 Z2548 49),(R (R Z5772 u100 100) u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3260 127),Z6703,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4584 u100 100),Z7466,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,(R Z5327 u90 90),Z1897,Z1897⟩,⟨Z2750,(R Z6034 u70 70),Z2750,Z2750⟩,⟨Z3498,Z6817,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z154,Z3765,(R (R Z6998 u34 34) u70 70),Z154⟩,⟨(R Z1153 u24 24),Z4893,(R Z7782 u108 108),(R Z1153 u24 24)⟩,⟨(R Z2238 u108 108),(R (R Z5525 u90 90) u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2961,Z6244,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),(R Z4150 u100 100),Z7143,(R u65 Z434 65)⟩,⟨Z1376,(R Z5147 u96 96),Z1376,Z1376⟩,⟨(R Z2398 u102 102),(R Z5661 u96 96),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3151 127),(R Z6563 u34 34),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4418 u90 90),Z7282,(R u30 Z688 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5248 u84 84) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2608 49),(R Z5820 u106 106),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3292 127),(R Z6725 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z934,Z4680,Z7602,Z934⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u40 40),Z5348,(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R u38 (R Z1950 u34 34) 38) u40 40)⟩,⟨Z2790,(R Z6088 u70 70),Z2790,Z2790⟩,⟨Z3559,(R Z6846 u34 34),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,Z6881,(R u65 Z21 65)⟩,⟨Z986,Z4765,(R Z7648 u34 34),Z986⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z5378 u100 100),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u127 Z2849 127),Z6136,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z244 u70 70),Z3847,Z7037,(R Z244 u70 70)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R Z5077 u96 96),Z7839,(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2318,(R (R Z5547 u90 90) u100 100),Z2318,Z2318⟩,⟨(R u63 Z3024 63),Z6314,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4215 u84 84) u100 100),Z7185,(R (R Z510 u90 90) u106 106)⟩,⟨(R u76 Z1430 76),Z5189,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2503 u108 108),(R (R Z5725 u96 96) u106 106),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3215,Z6615,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4516 u96 96) u100 100),(R Z7354 u34 34),(R u79 Z746 79)⟩,⟨Z1771,(R (R Z5276 u84 84) u100 100),Z1771,Z1771⟩,⟨Z2666,(R Z5956 u70 70),Z2666,Z2666⟩,⟨Z3378,(R Z6754 u34 34),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R Z6914 u70 70),(R u1 Z38 1)⟩,⟨Z1063,Z4795,(R Z7733 u34 34),Z1063⟩,⟨(R Z2133 u106 106),Z5408,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2892 88),Z6172,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z335 79),Z3881,Z7067,(R u79 Z335 79)⟩,⟨Z1290,(R (R Z5104 u90 90) u96 96),Z1290,Z1290⟩,⟨Z2348,(R Z5579 u90 90),Z2348,Z2348⟩,⟨Z3079,Z6444,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z602 76),(R Z4288 u106 106),Z7224,(R u76 Z602 76)⟩,⟨(R u30 Z1503 30),(R Z5206 u84 84),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2533 113),(R Z5751 u96 96),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3248 127),Z6672,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4548 u96 96),Z7395,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1826,(R Z5308 u84 84),Z1826,Z1826⟩,⟨(R u49 Z2706 49),Z6008,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3455,Z6778,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R (R Z6961 u34 34) u70 70),(R u65 Z115 65)⟩,⟨(R u30 Z1093 30),(R Z4858 u96 96),(R (R Z7759 u34 34) u108 108),(R u30 Z1093 30)⟩,⟨(R Z2162 u34 34),(R Z5481 u106 106),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u49 Z2929 49),Z6212,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4042,Z7116,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u30 Z1307 30),Z5132,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u38 Z2365 38),(R Z5615 u100 100),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3112,(R Z6546 u34 34),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z645 79),(R Z4374 u90 90),(R Z7256 u34 34),(R u79 Z645 79)⟩,⟨(R u30 Z1519 30),(R (R Z5230 u84 84) u90 90),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2570 113),(R Z5776 u100 100),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3264,Z6710,Z3264,Z3264⟩⟩,⟨⟨Z885,Z4646,Z7486,Z885⟩,⟨(R Z1918 u102 102),(R Z5332 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2761 38),(R Z6040 u70 70),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3517,Z6823,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z164,Z3773,(R Z7005 u70 70),Z164⟩,⟨(R u88 Z1159 88),(R Z5058 u84 84),(R Z7789 u108 108),(R u88 Z1159 88)⟩,⟨Z2244,(R Z5529 u90 90),Z2244,Z2244⟩,⟨Z2978,(R Z6255 u34 34),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),(R Z4161 u106 106),Z7150,(R u65 Z446 65)⟩,⟨Z1388,(R Z5152 u100 100),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5671 u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3162 127),(R Z6568 u34 34),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z704,(R Z4426 u96 96),(R Z7286 u108 108),Z704⟩,⟨(R Z1631 u24 24),(R Z5257 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2622 113),(R Z5839 u106 106),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3298 127),(R Z6729 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z960,Z4693,Z7611,Z960⟩,⟨(R u104 Z2004 104),(R Z5356 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2800 u102 102),(R Z6094 u70 70),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3601,Z6855,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R Z6885 u70 70),(R u65 Z25 65)⟩,⟨(R Z996 u24 24),(R (R Z4770 u84 84) u90 90),(R Z7655 u108 108),(R Z996 u24 24)⟩,⟨Z2087,(R Z5390 u106 106),Z2087,Z2087⟩,⟨Z2859,Z6147,Z2859,Z2859⟩⟩,⟨⟨(R u38 Z262 38),Z3855,Z7044,(R u38 Z262 38)⟩,⟨Z1256,Z5082,(R Z7847 u108 108),Z1256⟩,⟨Z2328,(R (R Z5559 u90 90) u106 106),Z2328,Z2328⟩,⟨Z3042,Z6338,Z3042,Z3042⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4240 u84 84),(R Z7192 u34 34),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u30 Z1456 30),(R Z5193 u84 84),(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R u49 Z2514 49),(R (R Z5735 u96 96) u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3225 u94 94),Z6620,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4526 u96 96) u106 106),(R Z7360 u34 34),(R u79 Z750 79)⟩,⟨Z1786,(R (R Z5294 u84 84) u106 106),Z1786,Z1786⟩,⟨Z2670,Z5966,Z2670,Z2670⟩,⟨Z3395,(R Z6759 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3703,(R Z6919 u70 70),(R u65 Z63 65)⟩,⟨Z1070,(R (R Z4815 u90 90) u96 96),(R Z7739 u34 34),Z1070⟩,⟨Z2139,(R (R Z5420 u90 90) u96 96),Z2139,Z2139⟩,⟨(R u104 Z2899 104),Z6186,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3930 u96 96),(R Z7097 u34 34),(R u79 Z344 79)⟩,⟨(R u30 Z1295 30),(R Z5110 u90 90),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2352,(R Z5584 u90 90),Z2352,Z2352⟩,⟨Z3088,Z6460,Z3088,Z3088⟩⟩,⟨⟨(R u76 Z612 76),Z4298,(R Z7233 u108 108),(R u76 Z612 76)⟩,⟨(R u30 Z1507 30),(R Z5210 u84 84),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 Z2537 113),(R Z5763 u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3252 127),(R Z6683 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4561 u100 100) u106 106),(R Z7429 u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1839 u34 34) u40 40),(R Z5312 u84 84),(R (R Z1839 u34 34) u40 40),(R (R Z1839 u34 34) u40 40)⟩,⟨(R u113 Z2731 113),Z6022,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3465,Z6806,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3749,(R (R Z6977 u70 70) u108 108),(R u65 Z126 65)⟩,⟨(R u88 Z1103 88),(R Z4863 u100 100),(R Z7763 u34 34),(R u88 Z1103 88)⟩,⟨Z2212,(R Z5509 u90 90),Z2212,Z2212⟩,⟨(R u113 Z2943 113),Z6222,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4130,(R Z7131 u34 34),(R u1 Z408 1)⟩,⟨Z1350,Z5137,Z1350,Z1350⟩,⟨Z2371,Z5650,Z2371,Z2371⟩,⟨(R Z3120 u108 108),(R (R Z6551 u34 34) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4393 u90 90) u106 106),Z7264,(R u79 Z656 79)⟩,⟨(R u30 Z1526 30),(R (R Z5234 u84 84) u90 90),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u113 Z2574 113),(R Z5781 u100 100),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3268 63),(R Z6714 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z889,(R Z4658 u106 106),(R Z7589 u34 34),Z889⟩,⟨Z1923,(R Z5336 u90 90),Z1923,Z1923⟩,⟨Z2768,(R Z6052 u70 70),Z2768,Z2768⟩,⟨Z3525,Z6827,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3797,(R Z7013 u70 70),(R u76 Z178 76)⟩,⟨Z1167,(R (R Z5062 u84 84) u96 96),Z7795,Z1167⟩,⟨Z2250,(R (R Z5534 u90 90) u96 96),Z2250,Z2250⟩,⟨Z2986,Z6272,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z452 65),Z4168,(R Z7165 u108 108),(R u65 Z452 65)⟩,⟨Z1393,(R Z5156 u100 100),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5701,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3166 127),Z6580,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4456,Z7291,(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5262 u84 84) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R Z5847 u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3319,Z6735,Z3319,Z3319⟩⟩,⟨⟨(R Z965 u84 84),Z4716,(R Z7623 u108 108),(R Z965 u84 84)⟩,⟨(R u104 Z2010 104),Z5362,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2804 u102 102),Z6102,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3615,Z6861,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z6872,(R u1 Z5 1)⟩,⟨Z973,Z4752,Z7630,Z973⟩,⟨(R u104 Z2066 104),(R Z5368 u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z2826 63),Z6117,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3826,(R (R Z7027 u70 70) u108 108),(R u1 Z211 1)⟩,⟨(R u88 Z1218 88),(R Z5070 u84 84),Z7812,(R u88 Z1218 88)⟩,⟨Z2263,(R (R Z5539 u90 90) u96 96),Z2263,Z2263⟩,⟨(R Z3012 u106 106),Z6288,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4190 u84 84),Z7173,(R Z481 u12 12)⟩,⟨Z1399,(R Z5175 u106 106),Z1399,Z1399⟩,⟨(R Z2475 u40 40),(R (R (R Z5710 u96 96) u100 100) u106 106),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u30 Z3196 30),Z6596,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u15 Z730 15),Z4482,Z7330,(R u15 Z730 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R Z5269 u84 84) u100 100),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2647,Z5858,Z2647,Z2647⟩,⟨Z3351,Z6745,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R Z6900 u70 70),(R u65 Z30 65)⟩,⟨Z1048,(R Z4781 u84 84),(R Z7679 u108 108),Z1048⟩,⟨Z2102,(R Z5398 u106 106),Z2102,Z2102⟩,⟨(R (R Z2883 u24 24) u40 40),Z6155,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3862,Z7051,Z300⟩,⟨Z1280,Z5087,Z1280,Z1280⟩,⟨Z2340,(R (R Z5569 u90 90) u106 106),Z2340,Z2340⟩,⟨(R u127 Z3056 127),(R Z6410 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4266,Z7215,(R u79 Z551 79)⟩,⟨(R Z1494 u94 94),(R (R Z5198 u84 84) u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2526 113),(R Z5741 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3232 63),Z6628,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4534 u96 96),Z7384,(R u79 Z757 79)⟩,⟨Z1808,(R Z5300 u84 84),Z1808,Z1808⟩,⟨(R Z2694 u100 100),(R Z5990 u34 34),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3413,Z6767,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R Z6929 u70 70),(R u65 Z71 65)⟩,⟨Z1076,(R Z4827 u96 96),(R Z7745 u34 34),Z1076⟩,⟨Z2148,Z5431,Z2148,Z2148⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6198,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z364,(R Z4006 u96 96),Z7103,Z364⟩,⟨(R u30 Z1300 30),Z5115,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u38 Z2357 38),(R (R Z5601 u96 96) u106 106),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3096,Z6492,Z3096,Z3096⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4322,(R Z7248 u34 34),(R (R u76 Z617 76) u108 108)⟩,⟨(R u30 Z1512 30),(R (R Z5222 u84 84) u90 90),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u49 Z2543 49),(R (R Z5769 u100 100) u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3257 127),Z6696,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4574 u100 100),(R Z7451 u34 34),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1874 38),(R Z5317 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2743 113),(R Z6030 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3493,(R Z6813 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3761,(R (R Z6995 u34 34) u70 70),Z139⟩,⟨Z1129,(R Z4886 u106 106),(R Z7768 u34 34),Z1129⟩,⟨Z2235,(R Z5520 u90 90),Z2235,Z2235⟩,⟨(R u113 Z2955 113),Z6232,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4144,(R Z7136 u34 34),(R u1 Z423 1)⟩,⟨Z1370,(R Z5144 u96 96),Z1370,Z1370⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5658 u96 96),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3127 63),(R Z6559 u34 34),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,(R Z4410 u90 90),(R Z7278 u108 108),Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5243 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R Z5786 u100 100),Z2594,Z2594⟩,⟨(R u63 Z3273 63),(R (R Z6721 u34 34) u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4672 u106 106),(R Z7595 u34 34),(R Z915 u90 90)⟩,⟨(R (R u38 (R Z1945 u34 34) 38) u40 40),(R Z5341 u96 96),(R (R u38 (R Z1945 u34 34) 38) u40 40),(R (R u38 (R Z1945 u34 34) 38) u40 40)⟩,⟨Z2781,(R Z6068 u70 70),Z2781,Z2781⟩,⟨Z3543,(R (R Z6843 u34 34) u108 108),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R Z6876 u108 108),(R u1 Z18 1)⟩,⟨Z980,(R Z4761 u106 106),(R Z7644 u34 34),Z980⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z5374 u100 100),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u127 Z2841 127),(R Z6130 u34 34),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3831,(R Z7031 u70 70),(R u65 Z237 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5074 u90 90),(R Z7835 u108 108),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2295,(R (R (R Z5544 u90 90) u100 100) u106 106),Z2295,Z2295⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6310 u34 34),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4206 u84 84),Z7182,(R Z485 u12 12)⟩,⟨Z1407,Z5183,Z1407,Z1407⟩,⟨(R Z2479 u40 40),(R (R Z5714 u96 96) u100 100),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3209,Z6608,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z743 79),Z4502,Z7341,(R u79 Z743 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5273 u84 84) u100 100),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2662,(R Z5915 u34 34),Z2662,Z2662⟩,⟨Z3359,Z6749,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3682,(R (R Z6907 u34 34) u70 70),Z35⟩,⟨Z1057,(R Z4789 u100 100),Z7685,Z1057⟩,⟨Z2108,Z5404,Z2108,Z2108⟩,⟨(R u104 Z2888 104),Z6164,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3874,(R Z7063 u108 108),(R u79 Z328 79)⟩,⟨(R Z1286 u90 90),(R Z5095 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2344,(R Z5575 u90 90),Z2344,Z2344⟩,⟨(R u127 Z3063 127),(R Z6430 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4276 u100 100),Z7221,(R u76 Z593 76)⟩,⟨Z1499,(R Z5203 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R Z5748 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3238 63),Z6663,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4542 u96 96),(R Z7390 u108 108),(R u15 Z766 15)⟩,⟨(R Z1814 u100 100),(R Z5304 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2698 u84 84) u100 100),Z5999,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3420,Z6775,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3725,(R (R Z6941 u70 70) u108 108),(R u1 Z92 1)⟩,⟨(R u30 Z1084 30),(R Z4855 u96 96),(R Z7755 u34 34),(R u30 Z1084 30)⟩,⟨(R Z2157 u34 34),(R (R Z5457 u96 96) u106 106),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u49 Z2921 49),Z6204,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4024 u106 106),(R Z7108 u34 34),(R (R Z378 u24 24) u40 40)⟩,⟨Z1304,(R Z5127 u96 96),Z1304,Z1304⟩,⟨(R u38 Z2362 38),(R (R Z5610 u100 100) u106 106),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3106,(R Z6538 u34 34),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z630 15),(R Z4344 u106 106),(R Z7253 u34 34),(R u15 Z630 15)⟩,⟨(R u30 Z1516 30),(R (R Z5227 u84 84) u90 90),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u49 Z2550 49),(R (R Z5773 u100 100) u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3261 127),Z6704,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4588 u100 100),(R Z7479 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,(R Z5328 u90 90),Z1911,Z1911⟩,⟨Z2753,(R Z6035 u70 70),Z2753,Z2753⟩,⟨Z3501,(R Z6819 u34 34),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z160,Z3767,(R (R Z6999 u34 34) u70 70),Z160⟩,⟨(R Z1154 u24 24),Z4899,Z7784,(R Z1154 u24 24)⟩,⟨(R Z2240 u108 108),(R Z5526 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2965,Z6246,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),(R Z4152 u100 100),Z7144,(R u65 Z437 65)⟩,⟨Z1377,(R Z5149 u100 100),Z1377,Z1377⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5662 u96 96),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3152 127),(R Z6564 u34 34),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z689,(R Z4419 u90 90),(R Z7283 u108 108),Z689⟩,⟨(R u30 Z1618 30),(R (R Z5251 u84 84) u106 106),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u49 Z2609 49),(R Z5822 u106 106),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3293 127),(R (R Z6726 u70 70) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z935,Z4684,Z7604,Z935⟩,⟨Z1977,Z5350,Z1977,Z1977⟩,⟨Z2792,(R Z6089 u70 70),Z2792,Z2792⟩,⟨Z3560,(R Z6847 u34 34),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,Z6882,(R u65 Z22 65)⟩,⟨Z990,Z4766,(R Z7649 u34 34),Z990⟩,⟨Z2083,(R Z5379 u100 100),Z2083,Z2083⟩,⟨(R u127 Z2850 127),Z6138,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u38 Z251 38),Z3848,Z7040,(R u38 Z251 38)⟩,⟨Z1235,(R Z5078 u100 100),(R Z7843 u108 108),Z1235⟩,⟨Z2319,(R (R Z5548 u90 90) u100 100),Z2319,Z2319⟩,⟨(R u63 Z3025 63),Z6316,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4216 u84 84) u100 100),Z7186,(R u15 Z524 15)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5190,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u49 Z2509 49),(R (R Z5732 u96 96) u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3217,Z6616,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z747 79),(R Z4522 u96 96),(R Z7356 u34 34),(R u79 Z747 79)⟩,⟨Z1772,(R Z5290 u84 84),Z1772,Z1772⟩,⟨Z2667,Z5960,Z2667,Z2667⟩,⟨Z3392,Z6755,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,(R Z6915 u70 70),(R u1 Z40 1)⟩,⟨Z1064,Z4797,(R (R Z7736 u34 34) u108 108),Z1064⟩,⟨(R Z2134 u106 106),Z5413,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6174,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3883,Z7069,(R u79 Z340 79)⟩,⟨Z1292,(R (R Z5105 u90 90) u100 100),Z1292,Z1292⟩,⟨Z2349,(R Z5581 u90 90),Z2349,Z2349⟩,⟨Z3085,(R Z6454 u34 34),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z603 76),Z4290,Z7226,(R u76 Z603 76)⟩,⟨(R u30 Z1504 30),(R Z5207 u84 84),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2534 113),(R Z5752 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),(R Z6675 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4550 u96 96),Z7396,(R u79 Z786 79)⟩,⟨Z1827,(R Z5309 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2707 49),(R Z6012 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3460,Z6781,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R Z6968 u70 70),(R u65 Z116 65)⟩,⟨(R u30 Z1094 30),(R Z4860 u100 100),(R (R Z7760 u34 34) u108 108),(R u30 Z1094 30)⟩,⟨Z2189,(R Z5490 u106 106),Z2189,Z2189⟩,⟨(R u49 Z2930 49),(R Z6214 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4046,Z7117,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1308,Z5134,Z1308,Z1308⟩,⟨(R u38 Z2366 38),(R Z5636 u106 106),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3115,(R Z6547 u34 34),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4378 u90 90) u96 96),(R Z7260 u108 108),(R u79 Z646 79)⟩,⟨(R u30 Z1520 30),(R (R Z5231 u84 84) u90 90),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u113 Z2571 113),(R Z5777 u100 100),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3265 63),Z6711,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z886,(R Z4650 u106 106),(R Z7568 u34 34),Z886⟩,⟨(R Z1919 u102 102),(R (R Z5333 u90 90) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2762,(R Z6042 u70 70),Z2762,Z2762⟩,⟨Z3521,(R Z6824 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3774,(R Z7006 u70 70),(R Z165 u12 12)⟩,⟨(R u88 Z1161 88),(R (R Z5059 u84 84) u90 90),(R Z7790 u108 108),(R u88 Z1161 88)⟩,⟨Z2245,(R Z5530 u90 90),Z2245,Z2245⟩,⟨Z2981,(R Z6256 u34 34),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z447 65),(R Z4162 u106 106),Z7151,(R u65 Z447 65)⟩,⟨Z1389,(R Z5153 u100 100),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5689 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3163 127),Z6570,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,(R Z4432 u100 100),Z7287,Z710⟩,⟨Z1659,(R (R (R Z5258 u84 84) u96 96) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2623 113),(R Z5841 u106 106),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R Z3316 u96 96),(R Z6730 u70 70),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z961,Z4696,(R Z7618 u108 108),Z961⟩,⟨(R u104 Z2006 104),Z5358,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2801,(R Z6096 u70 70),Z2801,Z2801⟩,⟨Z3602,Z6857,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R (R Z6891 u34 34) u70 70),(R u65 Z26 65)⟩,⟨Z1023,(R Z4771 u84 84),(R Z7662 u108 108),Z1023⟩,⟨Z2089,Z5391,Z2089,Z2089⟩,⟨Z2860,Z6148,Z2860,Z2860⟩⟩,⟨⟨(R u38 Z263 38),Z3858,Z7045,(R u38 Z263 38)⟩,⟨Z1257,Z5083,(R Z7848 u108 108),Z1257⟩,⟨Z2329,(R Z5564 u90 90),Z2329,Z2329⟩,⟨(R u127 Z3045 127),Z6344,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4242 u84 84),Z7193,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1490,(R (R Z5194 u84 84) u90 90),Z1490,Z1490⟩,⟨(R u49 Z2515 49),(R (R Z5736 u96 96) u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3226 u94 94),Z6622,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4527 u96 96) u106 106),(R Z7361 u34 34),(R u79 Z751 79)⟩,⟨Z1787,(R (R Z5295 u84 84) u106 106),Z1787,Z1787⟩,⟨Z2671,Z5968,Z2671,Z2671⟩,⟨Z3397,Z6760,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3704,(R Z6920 u70 70),(R u65 Z64 65)⟩,⟨Z1071,(R (R Z4816 u90 90) u100 100),(R Z7740 u34 34),Z1071⟩,⟨Z2140,(R (R Z5421 u90 90) u100 100),Z2140,Z2140⟩,⟨(R u88 Z2900 88),Z6188,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3978,Z7098,(R u79 Z346 79)⟩,⟨Z1296,(R Z5111 u90 90),Z1296,Z1296⟩,⟨(R u38 Z2353 38),(R Z5585 u90 90),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3091,(R Z6474 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4302,Z7234,(R (R u76 Z613 76) u108 108)⟩,⟨(R u30 Z1508 30),(R (R Z5211 u84 84) u96 96),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u113 Z2538 113),(R Z5764 u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),(R Z6684 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4562 u100 100) u106 106),Z7432,(R u79 Z793 79)⟩,⟨(R (R Z1840 u34 34) u40 40),(R Z5313 u90 90),(R (R Z1840 u34 34) u40 40),(R (R Z1840 u34 34) u40 40)⟩,⟨(R u113 Z2732 113),Z6023,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3467,(R Z6808 u34 34),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R Z6979 u70 70),(R u65 Z127 65)⟩,⟨(R u88 Z1106 88),(R Z4864 u100 100),(R Z7764 u34 34),(R u88 Z1106 88)⟩,⟨Z2214,(R (R Z5510 u90 90) u96 96),Z2214,Z2214⟩,⟨(R u113 Z2946 113),Z6226,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4134 u90 90),(R (R Z7132 u34 34) u108 108),(R u1 Z411 1)⟩,⟨Z1363,(R (R Z5138 u96 96) u100 100),Z1363,Z1363⟩,⟨Z2377,Z5652,Z2377,Z2377⟩,⟨(R Z3121 u108 108),(R (R Z6552 u34 34) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4395 u90 90) u106 106),(R Z7267 u108 108),(R u79 Z657 79)⟩,⟨Z1553,(R Z5235 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2575 113),(R Z5782 u100 100),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3269 63),(R Z6715 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z909,(R Z4660 u106 106),(R Z7591 u34 34),Z909⟩,⟨(R u38 Z1932 38),(R Z5337 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2769 38),(R (R Z6062 u34 34) u70 70),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3536,Z6828,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3799,(R Z7014 u70 70),(R (R Z190 u84 84) u100 100)⟩,⟨Z1171,(R (R Z5063 u84 84) u100 100),Z7804,Z1171⟩,⟨Z2253,(R (R (R Z5535 u90 90) u96 96) u106 106),Z2253,Z2253⟩,⟨Z2989,(R Z6274 u108 108),Z2989,Z2989⟩⟩,⟨⟨Z455,Z4176,(R Z7166 u108 108),Z455⟩,⟨Z1394,(R Z5165 u106 106),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5704,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3175,(R Z6584 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4458,Z7292,(R (R Z721 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5264 u84 84) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R Z5848 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3320,Z6736,Z3320,Z3320⟩⟩,⟨⟨(R Z966 u84 84),Z4720,(R Z7624 u108 108),(R Z966 u84 84)⟩,⟨(R u104 Z2013 104),(R (R Z5363 u96 96) u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2805 u102 102),Z6104,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3616,Z6862,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,Z6873,(R u1 Z9 1)⟩,⟨Z974,(R Z4754 u90 90),Z7631,Z974⟩,⟨(R u104 Z2076 104),(R Z5369 u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2834 127),Z6119,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3828,(R (R Z7028 u70 70) u108 108),(R u1 Z213 1)⟩,⟨(R u88 Z1224 88),(R Z5071 u84 84),Z7815,(R u88 Z1224 88)⟩,⟨(R Z2264 u12 12),(R (R Z5540 u90 90) u96 96),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3013 u90 90),Z6290,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4197 u84 84) u90 90),Z7175,(R Z482 u12 12)⟩,⟨Z1401,(R Z5176 u106 106),Z1401,Z1401⟩,⟨(R Z2476 u40 40),(R (R Z5711 u96 96) u100 100),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u30 Z3197 30),Z6599,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4488 u106 106),(R Z7333 u34 34),(R u15 Z732 15)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z5270 u84 84) u100 100) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2655,Z5865,Z2655,Z2655⟩,⟨Z3352,Z6746,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R Z6901 u70 70),(R u65 Z31 65)⟩,⟨Z1051,(R Z4782 u84 84),(R Z7680 u108 108),Z1051⟩,⟨Z2104,(R Z5399 u106 106),Z2104,Z2104⟩,⟨(R (R Z2884 u24 24) u40 40),Z6156,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3864,Z7052,(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),(R Z5088 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2341,(R (R Z5570 u90 90) u106 106),Z2341,Z2341⟩,⟨(R u127 Z3057 127),(R Z6411 u34 34),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4270 u96 96),(R Z7217 u34 34),(R u79 Z555 79)⟩,⟨(R Z1495 u94 94),(R Z5200 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2527 113),(R Z5742 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3233 63),(R Z6654 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4536 u96 96),Z7385,(R u15 Z760 15)⟩,⟨Z1810,(R Z5301 u84 84),Z1810,Z1810⟩,⟨(R Z2695 u84 84),(R Z5991 u34 34),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3415,(R Z6769 u34 34),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3716,(R Z6934 u70 70),(R Z87 u70 70)⟩,⟨(R u30 Z1081 30),Z4836,(R Z7746 u34 34),(R u30 Z1081 30)⟩,⟨Z2149,(R Z5443 u96 96),Z2149,Z2149⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6200,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4008 u96 96),Z7104,(R Z374 u24 24)⟩,⟨(R u30 Z1301 30),(R Z5116 u96 96),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R u38 Z2359 38),(R Z5605 u96 96),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3097,(R Z6534 u34 34),Z3097,Z3097⟩⟩,⟨⟨Z618,Z4323,(R Z7249 u34 34),Z618⟩,⟨(R u30 Z1513 30),(R (R Z5223 u84 84) u90 90),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u49 Z2545 49),(R (R Z5770 u100 100) u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3258 127),Z6700,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4576 u100 100),Z7459,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1879 38),(R Z5320 u106 106),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2744 113),(R Z6031 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3495,Z6814,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3762,(R (R (R Z6996 u34 34) u70 70) u108 108),Z141⟩,⟨Z1141,(R Z4888 u106 106),(R Z7771 u108 108),Z1141⟩,⟨(R Z2236 u108 108),(R (R Z5521 u90 90) u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2956 113),Z6234,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4146 u96 96),(R Z7140 u108 108),(R u1 Z426 1)⟩,⟨Z1371,(R Z5145 u96 96),Z1371,Z1371⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5659 u96 96),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3137 63),(R Z6560 u34 34),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z671,(R Z4413 u90 90),Z7279,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5245 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R Z5788 u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3274 63),(R Z6722 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z917,Z4676,(R Z7596 u34 34),Z917⟩,⟨(R (R u38 (R Z1946 u34 34) 38) u40 40),(R Z5342 u100 100),(R (R u38 (R Z1946 u34 34) 38) u40 40),(R (R u38 (R Z1946 u34 34) 38) u40 40)⟩,⟨Z2783,(R (R Z6082 u70 70) u108 108),Z2783,Z2783⟩,⟨Z3553,(R Z6844 u34 34),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z6877 u108 108),(R u65 Z19 65)⟩,⟨Z984,Z4762,(R Z7646 u34 34),Z984⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5375 u100 100) u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2846 127),(R Z6131 u34 34),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3832,(R Z7034 u70 70),(R u65 Z238 65)⟩,⟨(R (R u88 Z1232 88) u96 96),Z5075,(R Z7836 u108 108),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2300,(R (R Z5545 u90 90) u100 100),Z2300,Z2300⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6311 u34 34),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4210 u84 84) u96 96),(R Z7183 u108 108),(R u76 Z486 76)⟩,⟨Z1409,Z5186,Z1409,Z1409⟩,⟨(R u104 Z2494 104),(R (R Z5715 u96 96) u100 100),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3211,(R Z6611 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z744 79),Z4510,Z7342,(R u79 Z744 79)⟩,⟨Z1765,(R (R Z5274 u84 84) u100 100),Z1765,Z1765⟩,⟨Z2664,(R Z5954 u70 70),Z2664,Z2664⟩,⟨Z3372,Z6751,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R Z6908 u70 70),(R u1 Z36 1)⟩,⟨Z1058,(R Z4792 u106 106),Z7686,Z1058⟩,⟨(R Z2130 u106 106),Z5406,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u88 Z2889 88),Z6168,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3875,Z7065,(R u79 Z331 79)⟩,⟨Z1287,(R Z5102 u90 90),Z1287,Z1287⟩,⟨Z2345,(R Z5576 u90 90),Z2345,Z2345⟩,⟨Z3068,(R Z6432 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z594 76),Z4282,(R Z7222 u108 108),(R u76 Z594 76)⟩,⟨(R u30 Z1501 30),(R Z5204 u84 84),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u113 Z2531 113),(R Z5749 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),Z6666,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4544 u96 96),(R Z7391 u108 108),(R u15 Z767 15)⟩,⟨(R Z1815 u100 100),(R Z5305 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6000,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3451,Z6776,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3729,(R Z6943 u70 70),(R u1 Z101 1)⟩,⟨(R u30 Z1085 30),(R Z4856 u96 96),(R Z7757 u34 34),(R u30 Z1085 30)⟩,⟨(R Z2158 u34 34),(R (R Z5466 u100 100) u106 106),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u49 Z2926 49),Z6210,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4030,(R Z7113 u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨(R u30 Z1305 30),(R Z5128 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u38 Z2363 38),(R Z5613 u100 100),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3108,(R Z6539 u34 34),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z633 15),Z4366,(R Z7254 u34 34),(R u15 Z633 15)⟩,⟨(R u30 Z1517 30),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u113 Z2568 113),(R Z5774 u100 100),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3262 127),Z6706,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z864,(R Z4624 u106 106),(R Z7480 u108 108),Z864⟩,⟨Z1912,(R (R Z5329 u90 90) u96 96),Z1912,Z1912⟩,⟨Z2755,(R Z6036 u70 70),Z2755,Z2755⟩,⟨Z3505,Z6820,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3769,(R (R Z7000 u34 34) u70 70),(R Z162 u12 12)⟩,⟨(R u88 Z1156 88),Z4902,(R Z7787 u108 108),(R u88 Z1156 88)⟩,⟨Z2241,(R Z5527 u90 90),Z2241,Z2241⟩,⟨Z2966,Z6248,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z440 65),Z4158,(R Z7147 u108 108),(R u65 Z440 65)⟩,⟨Z1381,(R (R Z5150 u100 100) u106 106),Z1381,Z1381⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5664 u100 100),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3153 127),(R Z6566 u34 34),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4420 u90 90),(R Z7284 u108 108),(R u30 Z691 30)⟩,⟨(R u30 Z1619 30),(R Z5255 u84 84),(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R u49 Z2610 49),Z5836,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3295 127),(R Z6727 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z940,Z4688,(R Z7607 u108 108),Z940⟩,⟨(R Z2001 u40 40),(R Z5352 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2794,(R Z6091 u70 70),Z2794,Z2794⟩,⟨Z3575,Z6850,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,Z6883,(R u65 Z23 65)⟩,⟨(R Z993 u24 24),Z4767,(R Z7650 u34 34),(R Z993 u24 24)⟩,⟨Z2084,(R Z5380 u100 100),Z2084,Z2084⟩,⟨(R u127 Z2852 127),Z6139,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u38 Z256 38),Z3849,Z7041,(R u38 Z256 38)⟩,⟨Z1236,Z5080,(R Z7845 u108 108),Z1236⟩,⟨Z2326,(R (R Z5549 u90 90) u100 100),Z2326,Z2326⟩,⟨(R u63 Z3031 63),Z6318,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4232 u84 84),Z7187,(R u15 Z525 15)⟩,⟨Z1447,Z5191,Z1447,Z1447⟩,⟨(R u49 Z2510 49),(R (R Z5733 u96 96) u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3220,Z6618,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z748 79),(R Z4524 u96 96),(R (R Z7357 u34 34) u108 108),(R u79 Z748 79)⟩,⟨Z1773,(R (R Z5292 u84 84) u106 106),Z1773,Z1773⟩,⟨Z2668,Z5962,Z2668,Z2668⟩,⟨Z3393,Z6756,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,(R Z6916 u70 70),(R u1 Z41 1)⟩,⟨Z1065,(R Z4806 u106 106),(R Z7737 u34 34),Z1065⟩,⟨Z2135,(R Z5418 u90 90),Z2135,Z2135⟩,⟨(R u104 Z2897 104),Z6182,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3884,Z7081,(R u79 Z341 79)⟩,⟨(R u30 Z1293 30),(R (R Z5108 u90 90) u106 106),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u38 Z2350 38),(R Z5582 u90 90),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3086,(R Z6455 u34 34),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z605 76),Z4292,(R Z7228 u34 34),(R u76 Z605 76)⟩,⟨(R u30 Z1505 30),(R (R Z5208 u84 84) u90 90),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u113 Z2535 113),(R (R Z5761 u100 100) u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),(R Z6678 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4552 u96 96),(R Z7413 u34 34),(R u79 Z788 79)⟩,⟨Z1828,(R Z5310 u84 84),Z1828,Z1828⟩,⟨(R u49 Z2719 49),Z6015,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3462,(R Z6783 u34 34),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3738,(R Z6970 u70 70),(R u65 Z117 65)⟩,⟨Z1095,(R (R Z4861 u100 100) u106 106),(R (R Z7761 u34 34) u108 108),Z1095⟩,⟨Z2191,(R Z5491 u106 106),Z2191,Z2191⟩,⟨(R u49 Z2932 49),(R Z6216 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4122 u84 84),(R Z7128 u34 34),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1341,Z5135,Z1341,Z1341⟩,⟨Z2367,Z5641,Z2367,Z2367⟩,⟨(R Z3118 u108 108),(R Z6548 u34 34),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4380 u90 90) u96 96),Z7262,(R u79 Z647 79)⟩,⟨(R u30 Z1522 30),(R (R Z5232 u84 84) u90 90),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u113 Z2572 113),(R Z5778 u100 100),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3266 63),Z6712,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z887,(R Z4652 u106 106),Z7577,Z887⟩,⟨(R Z1920 u102 102),(R Z5334 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2765 38),(R Z6044 u70 70),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3522,Z6825,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3793,(R Z7007 u70 70),(R Z167 u12 12)⟩,⟨(R u88 Z1162 88),(R Z5060 u84 84),Z7791,(R u88 Z1162 88)⟩,⟨Z2247,(R Z5531 u90 90),Z2247,Z2247⟩,⟨Z2982,Z6260,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z449 65),(R Z4163 u106 106),(R Z7158 u108 108),(R u65 Z449 65)⟩,⟨Z1390,(R Z5154 u100 100),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5690 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3164 127),Z6572,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4448,Z7289,(R (R Z718 u70 70) u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5260 u84 84) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),(R Z5843 u106 106),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3317,Z6731,Z3317,Z3317⟩⟩,⟨⟨Z962,Z4700,Z7620,Z962⟩,⟨(R u104 Z2007 104),Z5359,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2802 u102 102),(R Z6099 u70 70),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3613,(R Z6858 u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R (R Z6896 u70 70) u108 108),(R u65 Z27 65)⟩,⟨Z1025,(R (R Z4773 u84 84) u96 96),(R Z7673 u108 108),Z1025⟩,⟨Z2090,Z5392,Z2090,Z2090⟩,⟨Z2870,(R Z6150 u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u38 Z265 38),Z3859,Z7047,(R u38 Z265 38)⟩,⟨Z1259,Z5084,Z7849,Z1259⟩,⟨Z2330,(R (R Z5566 u90 90) u106 106),Z2330,Z2330⟩,⟨(R u127 Z3049 127),Z6402,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4250 u84 84),(R Z7197 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1491,(R Z5195 u84 84),Z1491,Z1491⟩,⟨(R u49 Z2518 49),(R (R Z5737 u96 96) u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3227 u94 94),Z6623,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4528 u96 96) u106 106),Z7366,(R u79 Z752 79)⟩,⟨Z1788,(R (R Z5296 u84 84) u106 106),Z1788,Z1788⟩,⟨Z2673,Z5970,Z2673,Z2673⟩,⟨Z3399,Z6761,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3706,(R (R Z6922 u34 34) u70 70),(R u65 Z65 65)⟩,⟨Z1072,(R (R Z4819 u90 90) u106 106),(R Z7742 u34 34),Z1072⟩,⟨Z2142,(R (R Z5424 u90 90) u106 106),Z2142,Z2142⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6194 u34 34),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z349,(R Z3982 u84 84),Z7099,Z349⟩,⟨Z1297,(R Z5112 u90 90),Z1297,Z1297⟩,⟨Z2354,(R Z5586 u90 90),Z2354,Z2354⟩,⟨Z3092,Z6482,Z3092,Z3092⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4306,Z7235,(R (R u76 Z614 76) u108 108)⟩,⟨(R u30 Z1509 30),(R (R Z5212 u84 84) u100 100),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u113 Z2540 113),(R Z5766 u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3254 127),(R Z6686 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4564 u100 100) u106 106),(R Z7444 u34 34),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1844 u34 34) u40 40),Z5314,(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨(R u113 Z2733 113),Z6024,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3488,Z6809,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R Z6980 u70 70),(R u65 Z128 65)⟩,⟨Z1109,(R Z4867 u100 100),(R Z7765 u34 34),Z1109⟩,⟨Z2229,(R (R Z5514 u90 90) u106 106),Z2229,Z2229⟩,⟨(R u113 Z2947 113),Z6227,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4135 u90 90),(R Z7133 u34 34),(R u1 Z414 1)⟩,⟨Z1364,(R (R Z5141 u96 96) u106 106),Z1364,Z1364⟩,⟨Z2378,(R (R Z5653 u96 96) u100 100),Z2378,Z2378⟩,⟨(R Z3122 u108 108),(R Z6555 u34 34),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4396 u90 90) u106 106),Z7269,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5236 u84 84) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2576 113),(R Z5783 u100 100),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3270 63),(R Z6716 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4662 u106 106),(R (R Z7592 u34 34) u108 108),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1933 38),(R Z5338 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2770 38),(R (R Z6063 u34 34) u70 70),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3539,(R Z6839 u34 34),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z194,Z3813,(R Z7023 u70 70),Z194⟩,⟨Z1181,(R (R Z5066 u84 84) u106 106),Z7806,Z1181⟩,⟨Z2254,(R (R Z5536 u90 90) u96 96),Z2254,Z2254⟩,⟨Z2990,(R Z6276 u108 108),Z2990,Z2990⟩⟩,⟨⟨Z459,Z4178,Z7170,Z459⟩,⟨Z1395,(R Z5172 u106 106),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5706,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3177,Z6587,Z3177,Z3177⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4470 u96 96),(R Z7297 u34 34),(R (R Z722 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5265 u84 84) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R Z5849 u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3324,(R Z6738 u34 34),Z3324,Z3324⟩⟩,⟨⟨(R Z967 u84 84),Z4726,(R Z7626 u108 108),(R Z967 u84 84)⟩,⟨Z2029,(R Z5365 u96 96),Z2029,Z2029⟩,⟨Z2806,Z6106,Z2806,Z2806⟩,⟨Z3617,(R Z6869 u108 108),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z6874 u108 108),(R u1 Z12 1)⟩,⟨Z978,(R Z4757 u96 96),Z7632,Z978⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z5371 u96 96),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u127 Z2837 127),Z6120,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R (R Z7029 u70 70) u108 108),(R u65 Z232 65)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z5072 u84 84),Z7816,(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R Z2267 u12 12),(R (R Z5541 u90 90) u96 96),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6291,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4198 u84 84) u90 90),Z7176,(R Z483 u12 12)⟩,⟨Z1403,(R Z5177 u106 106),Z1403,Z1403⟩,⟨Z2477,(R (R Z5712 u96 96) u100 100),Z2477,Z2477⟩,⟨Z3198,Z6600,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z741 15),Z4492,(R Z7338 u108 108),(R u15 Z741 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5271 u84 84) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2656,Z5869,Z2656,Z2656⟩,⟨Z3353,Z6747,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3679,(R Z6902 u70 70),(R u65 Z32 65)⟩,⟨Z1052,(R Z4785 u90 90),(R Z7681 u108 108),Z1052⟩,⟨Z2105,(R Z5401 u106 106),Z2105,Z2105⟩,⟨(R (R Z2885 u24 24) u40 40),Z6162,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3866,Z7055,(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),Z5090,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2342,(R (R Z5571 u90 90) u106 106),Z2342,Z2342⟩,⟨(R u127 Z3061 127),(R Z6412 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4272 u96 96),Z7218,(R u79 Z556 79)⟩,⟨(R Z1496 u94 94),(R (R Z5201 u84 84) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2528 113),(R Z5743 u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3234 63),(R Z6655 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4538 u96 96),(R Z7388 u108 108),(R u15 Z761 15)⟩,⟨(R Z1812 u100 100),(R Z5302 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z5992 u34 34),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3417,Z6773,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R (R Z6936 u34 34) u70 70),Z88⟩,⟨Z1082,(R (R Z4849 u96 96) u100 100),(R Z7747 u34 34),Z1082⟩,⟨Z2152,(R Z5447 u106 106),Z2152,Z2152⟩,⟨Z2912,Z6202,Z2912,Z2912⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4010 u100 100),Z7105,(R (R Z376 u24 24) u40 40)⟩,⟨Z1302,(R Z5120 u106 106),Z1302,Z1302⟩,⟨Z2360,(R Z5606 u96 96),Z2360,Z2360⟩,⟨Z3099,(R Z6535 u34 34),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),(R Z4326 u96 96),(R Z7251 u34 34),(R u15 Z621 15)⟩,⟨(R u30 Z1514 30),(R (R (R Z5224 u84 84) u90 90) u96 96),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u49 Z2546 49),(R (R Z5771 u100 100) u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),Z6702,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4580 u100 100),Z7465,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1887,Z5323,Z1887,Z1887⟩,⟨(R u113 Z2745 113),(R Z6032 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,Z6815,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z148,Z3763,(R (R Z6997 u34 34) u70 70),Z148⟩,⟨Z1142,Z4889,Z7774,Z1142⟩,⟨(R Z2237 u108 108),(R (R Z5522 u90 90) u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2958 113),Z6242,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z429,(R Z4148 u96 96),Z7142,Z429⟩,⟨Z1375,(R Z5146 u96 96),Z1375,Z1375⟩,⟨(R Z2397 u106 106),(R Z5660 u96 96),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3140 63),(R Z6562 u34 34),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z682,(R Z4415 u90 90),Z7280,Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5247 u84 84) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R Z5818 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3291 127),(R Z6723 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z922,Z4678,(R Z7600 u108 108),Z922⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5345 u106 106),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2788,(R (R Z6083 u70 70) u108 108),Z2788,Z2788⟩,⟨Z3557,(R Z6845 u34 34),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z6878,(R u65 Z20 65)⟩,⟨Z985,Z4764,(R (R Z7647 u34 34) u108 108),Z985⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5376 u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2847 127),(R Z6132 u34 34),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R Z7035 u70 70),(R u65 Z239 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5076,Z7837,(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2316,(R (R Z5546 u90 90) u100 100),Z2316,Z2316⟩,⟨Z3018,(R Z6312 u34 34),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4212 u84 84) u96 96),Z7184,(R u76 Z496 76)⟩,⟨Z1412,Z5188,Z1412,Z1412⟩,⟨(R u104 Z2495 104),(R (R Z5716 u96 96) u100 100),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3214,(R Z6612 u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4514 u96 96) u100 100),(R Z7353 u34 34),(R u79 Z745 79)⟩,⟨Z1770,(R (R Z5275 u84 84) u100 100),Z1770,Z1770⟩,⟨Z2665,(R Z5955 u70 70),Z2665,Z2665⟩,⟨Z3375,Z6752,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R (R Z6912 u70 70) u108 108),(R u1 Z37 1)⟩,⟨Z1059,Z4793,Z7687,Z1059⟩,⟨(R Z2131 u106 106),Z5407,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 Z2891 104),Z6170,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3880,Z7066,(R u79 Z334 79)⟩,⟨(R u30 Z1289 30),(R Z5103 u90 90),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2347,(R Z5577 u90 90),Z2347,Z2347⟩,⟨Z3071,Z6442,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z599 76),(R Z4286 u106 106),Z7223,(R u76 Z599 76)⟩,⟨(R u30 Z1502 30),(R Z5205 u84 84),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u113 Z2532 113),(R Z5750 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3247 63),Z6668,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4546 u96 96),Z7392,(R u15 Z768 15)⟩,⟨Z1817,(R Z5307 u84 84),Z1817,Z1817⟩,⟨Z2700,Z6007,Z2700,Z2700⟩,⟨Z3452,Z6777,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3730,(R Z6944 u70 70),(R u1 Z104 1)⟩,⟨Z1086,(R Z4857 u96 96),(R Z7758 u34 34),Z1086⟩,⟨Z2159,(R Z5469 u100 100),Z2159,Z2159⟩,⟨(R u49 Z2927 49),Z6211,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z385 88),Z4038,Z7115,(R u88 Z385 88)⟩,⟨(R u30 Z1306 30),(R Z5131 u106 106),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2364,(R Z5614 u100 100),Z2364,Z2364⟩,⟨Z3110,(R Z6540 u34 34),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z634 15),(R Z4370 u90 90),(R Z7255 u34 34),(R u15 Z634 15)⟩,⟨(R u30 Z1518 30),(R (R Z5229 u84 84) u90 90),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u113 Z2569 113),(R Z5775 u100 100),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3263 127),Z6707,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z875,Z4640,(R Z7481 u108 108),Z875⟩,⟨Z1913,(R (R Z5330 u90 90) u100 100),Z1913,Z1913⟩,⟨(R u38 Z2756 38),(R Z6038 u70 70),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3510,Z6821,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3771,(R (R Z7004 u70 70) u108 108),(R Z163 u12 12)⟩,⟨(R u88 Z1158 88),(R Z5057 u84 84),(R Z7788 u108 108),(R u88 Z1158 88)⟩,⟨Z2243,(R Z5528 u90 90),Z2243,Z2243⟩,⟨Z2977,(R Z6254 u34 34),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z441 65),Z4160,Z7149,(R u65 Z441 65)⟩,⟨Z1387,(R Z5151 u100 100),Z1387,Z1387⟩,⟨Z2401,(R Z5668 u100 100),Z2401,Z2401⟩,⟨(R u127 Z3154 127),(R Z6567 u34 34),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,Z4422,(R Z7285 u108 108),Z693⟩,⟨(R u30 Z1622 30),(R Z5256 u84 84),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u113 Z2621 113),(R Z5838 u106 106),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3296 127),(R Z6728 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z941,Z4692,Z7609,Z941⟩,⟨(R Z2002 u40 40),(R Z5353 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2797,(R Z6092 u70 70),Z2797,Z2797⟩,⟨Z3578,Z6854,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3660,(R Z6884 u70 70),(R u65 Z24 65)⟩,⟨(R Z995 u24 24),(R Z4768 u84 84),(R Z7651 u34 34),(R Z995 u24 24)⟩,⟨Z2086,(R Z5381 u100 100),Z2086,Z2086⟩,⟨Z2855,Z6140,Z2855,Z2855⟩⟩,⟨⟨(R u38 Z260 38),Z3854,(R Z7043 u34 34),(R u38 Z260 38)⟩,⟨Z1247,(R Z5081 u106 106),(R Z7846 u108 108),Z1247⟩,⟨Z2327,(R (R Z5550 u90 90) u100 100),Z2327,Z2327⟩,⟨(R u63 Z3037 63),(R Z6330 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4234 u84 84),Z7190,(R u15 Z531 15)⟩,⟨(R u30 Z1452 30),Z5192,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2511 49),(R (R Z5734 u96 96) u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3224,Z6619,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4525 u96 96) u106 106),(R Z7359 u34 34),(R u79 Z749 79)⟩,⟨Z1774,(R (R Z5293 u84 84) u106 106),Z1774,Z1774⟩,⟨Z2669,Z5964,Z2669,Z2669⟩,⟨Z3394,Z6758,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,(R Z6917 u70 70),(R u1 Z43 1)⟩,⟨Z1069,(R Z4814 u90 90),(R Z7738 u34 34),Z1069⟩,⟨Z2137,(R Z5419 u90 90),Z2137,Z2137⟩,⟨(R u88 Z2898 88),Z6184,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3885,Z7095,(R u79 Z343 79)⟩,⟨(R u30 Z1294 30),(R Z5109 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2351,(R Z5583 u90 90),Z2351,Z2351⟩,⟨Z3087,(R Z6456 u34 34),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z608 76),Z4294,Z7230,(R u76 Z608 76)⟩,⟨(R u30 Z1506 30),(R Z5209 u84 84),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u113 Z2536 113),(R Z5762 u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3251 127),(R Z6682 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4560 u100 100),(R Z7424 u34 34),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1838,(R Z5311 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2727 113),Z6018,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3464,Z6791,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R (R Z6972 u34 34) u70 70),(R u65 Z118 65)⟩,⟨(R u30 Z1096 30),(R Z4862 u100 100),(R (R Z7762 u34 34) u108 108),(R u30 Z1096 30)⟩,⟨Z2198,(R Z5492 u106 106),Z2198,Z2198⟩,⟨(R u113 Z2940 113),Z6219,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,Z4126,(R Z7129 u34 34),Z406⟩,⟨Z1343,Z5136,Z1343,Z1343⟩,⟨(R u38 Z2368 38),Z5648,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3119,(R (R Z6550 u34 34) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4384 u90 90) u100 100),Z7263,(R u79 Z648 79)⟩,⟨(R u30 Z1525 30),(R (R Z5233 u84 84) u90 90),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u113 Z2573 113),(R Z5779 u100 100),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3267 63),(R Z6713 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z888,(R Z4656 u106 106),(R Z7588 u34 34),Z888⟩,⟨(R Z1922 u102 102),(R Z5335 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2767 38),(R Z6050 u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3524,Z6826,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3794,(R (R Z7011 u70 70) u108 108),(R u76 Z172 76)⟩,⟨(R u88 Z1165 88),(R Z5061 u84 84),Z7794,(R u88 Z1165 88)⟩,⟨Z2248,(R (R (R Z5532 u90 90) u96 96) u100 100),Z2248,Z2248⟩,⟨Z2984,Z6270,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z450 65),(R Z4164 u106 106),(R Z7164 u108 108),(R u65 Z450 65)⟩,⟨Z1392,(R Z5155 u100 100),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5692 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3165 127),Z6579,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4454,Z7290,(R Z719 u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5261 u84 84) u96 96) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z5845 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3318,Z6732,Z3318,Z3318⟩⟩,⟨⟨(R Z964 u84 84),Z4704,Z7622,(R Z964 u84 84)⟩,⟨(R u104 Z2009 104),Z5361,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2803 u102 102),(R Z6100 u70 70),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3614,Z6860,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R Z6898 u70 70),(R u65 Z28 65)⟩,⟨Z1044,(R (R Z4774 u84 84) u100 100),Z7674,Z1044⟩,⟨Z2095,Z5393,Z2095,Z2095⟩,⟨(R Z2880 u40 40),(R Z6151 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u38 Z267 38),Z3860,(R Z7048 u108 108),(R u38 Z267 38)⟩,⟨Z1260,Z5085,Z7852,Z1260⟩,⟨Z2331,(R (R Z5567 u90 90) u106 106),Z2331,Z2331⟩,⟨(R u127 Z3050 127),Z6404,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4258 u90 90),Z7199,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1492,(R Z5196 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R Z5739 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3228 u94 94),Z6624,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4530 u96 96),Z7375,(R u79 Z753 79)⟩,⟨Z1789,(R (R Z5297 u84 84) u106 106),Z1789,Z1789⟩,⟨Z2678,Z5980,Z2678,Z2678⟩,⟨Z3403,Z6762,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R Z6924 u70 70),(R u65 Z69 65)⟩,⟨Z1074,(R Z4824 u90 90),(R (R Z7743 u34 34) u108 108),Z1074⟩,⟨Z2143,(R Z5429 u90 90),Z2143,Z2143⟩,⟨(R u104 Z2902 104),(R Z6195 u34 34),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z353,Z3986,Z7101,Z353⟩,⟨Z1298,(R Z5113 u90 90),Z1298,Z1298⟩,⟨Z2355,(R Z5587 u96 96),Z2355,Z2355⟩,⟨Z3094,Z6488,Z3094,Z3094⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4310,Z7236,(R (R u76 Z615 76) u108 108)⟩,⟨(R u30 Z1510 30),(R (R Z5215 u84 84) u106 106),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2541,(R Z5767 u100 100),Z2541,Z2541⟩,⟨(R u127 Z3255 127),Z6691,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4568 u100 100),(R Z7445 u34 34),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,Z5315,Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6027,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,Z6810,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R (R Z6992 u34 34) u70 70),(R u65 Z129 65)⟩,⟨(R u88 Z1115 88),(R Z4876 u106 106),(R Z7766 u34 34),(R u88 Z1115 88)⟩,⟨Z2230,(R Z5518 u90 90),Z2230,Z2230⟩,⟨(R u113 Z2952 113),Z6228,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4138,(R Z7134 u34 34),(R u1 Z415 1)⟩,⟨Z1366,(R Z5142 u96 96),Z1366,Z1366⟩,⟨Z2384,(R (R Z5656 u96 96) u106 106),Z2384,Z2384⟩,⟨(R Z3123 u108 108),(R Z6556 u34 34),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4400 u90 90),Z7270,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5237 u84 84) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2577 113),(R Z5784 u100 100),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3271 63),(R Z6718 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4664 u106 106),(R Z7593 u34 34),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1934 38),(R Z5339 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2773 38),(R (R Z6064 u34 34) u70 70),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3540,(R Z6840 u34 34),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3817,(R Z7024 u70 70),(R u1 Z200 1)⟩,⟨(R u88 Z1211 88),(R Z5067 u84 84),(R Z7809 u108 108),(R u88 Z1211 88)⟩,⟨Z2256,(R (R Z5537 u90 90) u96 96),Z2256,Z2256⟩,⟨Z2992,Z6282,Z2992,Z2992⟩⟩,⟨⟨Z478,Z4182,Z7171,Z478⟩,⟨Z1396,(R Z5173 u106 106),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5707,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3194,Z6594,Z3194,Z3194⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4472 u96 96),Z7304,(R (R Z723 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5266 u84 84) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R Z5850 u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3325,Z6742,Z3325,Z3325⟩⟩,⟨⟨Z969,Z4732,Z7627,Z969⟩,⟨(R u104 Z2064 104),(R (R Z5366 u96 96) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2814 63),Z6108,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3618,Z6870,Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34659 ok34659)
