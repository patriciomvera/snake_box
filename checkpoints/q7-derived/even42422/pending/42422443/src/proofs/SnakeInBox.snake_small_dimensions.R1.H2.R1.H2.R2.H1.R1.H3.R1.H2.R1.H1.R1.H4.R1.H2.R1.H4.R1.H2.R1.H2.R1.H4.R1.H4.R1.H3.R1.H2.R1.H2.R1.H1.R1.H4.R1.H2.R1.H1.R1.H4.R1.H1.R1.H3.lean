import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s32604 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 8117540251321749930004) (lf 57349)) (node (lf 10846928735012479320070) (lf 102260219002896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 1080977167783411776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 891810589130145842) (lf 16175194347) (lf 16175194347))) (node (node (lf 1006739467) (lf 136350381572112) (lf 7969885246033140170794) (lf 1006739467)) (node (lf 103365704237220) (lf 8855220867485170778140) (lf 103365704237220) (lf 103365704237220)) (node (lf 50033618231379) (lf 1135026961187029076) (lf 50033618231379) (lf 50033618231379)) (node (lf 17249018041) (lf 972886377539240006) (lf 17249018041) (lf 17249018041))) (node (node (lf 46731190509573) (lf 927841589735833654) (lf 7674737355146901635140) (lf 46731190509573)) (node (lf 135802102669491) (lf 1080958476085624876) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 1004400582834143244) (lf 1794139) (lf 1794139)) (node (lf 17249050865) (lf 6789203534629336137736) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914386186381) (lf 136352529055828) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551150084252) (lf 8265105211006091182126) (lf 138551150084252) (lf 138551150084252)) (node (lf 9445746397716005191888) (lf 1004406082002976804) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3408193) (lf 846753703007846412) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597575) (lf 3252619) (lf 7231952429390097743908) (lf 1597575)) (node (lf 1515685) (lf 119852807815184) (lf 1515685) (lf 1515685)) (node (lf 14027366541) (lf 1117015860944044096) (lf 14027366541) (lf 14027366541)) (node (lf 140753663541456) (lf 882810542673657912) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 15944059559941) (lf 963877533110681628) (lf 7674728338052042227762) (lf 15944059559941)) (node (lf 4362461229) (lf 927827290380369948) (lf 4362461229) (lf 4362461229)) (node (lf 48933972369477) (lf 9298276029010826690656) (lf 48933972369477) (lf 48933972369477)) (node (lf 2072701) (lf 1004418179583852624) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 1135009371618508858) (lf 7969903275824812474438) (lf 14429642887)) (node (lf 1531963) (lf 8265105209906579554348) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 990896930777956364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 828737105475076104) (lf 3260681) (lf 3260681))) (node (node (lf 778273) (lf 1117015865977405536) (lf 778273) (lf 778273)) (node (lf 680003) (lf 981884780365217846) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 972867685841567780) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 7748371182666264117268) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 7969876235535350530084) (lf 4630814725)) (node (lf 129205167022219) (lf 136347495596048) (lf 129205167022219) (lf 129205167022219)) (node (lf 114912858300559) (lf 1008923970718318664) (lf 114912858300559) (lf 114912858300559)) (node (lf 2064626) (lf 936852082962071612) (lf 2064626) (lf 2064626))) (node (node (lf 5301739535) (lf 927836092177694764) (lf 7969876246530466807864) (lf 5301739535)) (node (lf 7718002739) (lf 9298140883638609985564) (lf 7718002739) (lf 7718002739)) (node (lf 103367511432038939215151126) (lf 747672311309844488) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007727) (lf 990910671653404760) (lf 1007727) (lf 1007727))) (node (node (lf 972865490509791368) (lf 136350381572160) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9224227824150620029082) (lf 9150404811357684154414) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861148) (lf 1004403881905946644) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3522847) (lf 7969930263337716285448) (lf 3522847) (lf 3522847))) (node (node (lf 1237135) (lf 94562295316496) (lf 1237135) (lf 1237135)) (node (lf 47834058006599) (lf 9150666024534118629430) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 909818390569893926) (lf 16040911047) (lf 16040911047)) (node (lf 3244369) (lf 7231952420594004721684) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208302727) (lf 10939269136) (lf 7674692302657953431590) (lf 11208302727)) (node (lf 59926403964941) (lf 774704902646890524) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523123217) (lf 8265105228598277226574) (lf 44535523123217) (lf 44535523123217)) (node (lf 2039929) (lf 1004417079266902084) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 107214061240366) (lf 7674728343549600366652) (lf 1204243)) (node (lf 4094107685) (lf 819749694476828716) (lf 4094107685) (lf 4094107685)) (node (lf 66526426882133) (lf 1004417075240370184) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023615) (lf 7305577260705321746440) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 113260637093966) (lf 12550627467) (lf 12550627467)) (node (lf 8389140541) (lf 1135002771931004974) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 1004421474092253204) (lf 1843423) (lf 1843423)) (node (lf 3408175) (lf 6936741460621285212172) (lf 3408175) (lf 3408175))) (node (node (lf 303139) (lf 981880382318559248) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 8265105217603160948794) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 882798991828877354) (lf 16040943787) (lf 16040943787)) (node (lf 3211609) (lf 7305793440084505690132) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 90119) (lf 3162467) (lf 747687705345048612) (lf 90119)) (node (lf 11745419399) (lf 4832362512) (lf 11745419399) (lf 11745419399)) (node (lf 15772377291) (lf 123151745450048) (lf 15772377291) (lf 15772377291)) (node (lf 16040943823) (lf 936846585403932722) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 819744752848519196) (lf 972870985248866346) (lf 9597722763)) (node (lf 1433647) (lf 9297978754052024352796) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 1117024657037197396) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615675) (lf 108858899685446) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771907383428) (lf 1080971125167358006) (lf 891820485607211076) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 981879282807144492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626072694859) (lf 846753702135431180) (lf 67626072694859) (lf 67626072694859)) (node (lf 17248952545) (lf 7674647250169005228040) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914386137229) (lf 1008923975214694486) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 8855419035764380090414) (lf 516143) (lf 516143)) (node (lf 9445746397715736690848) (lf 891802892548751396) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3547567) (lf 882782500026875916) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3449251) (lf 828752498637864996) (lf 1335443)) (node (lf 1400875) (lf 138546787188752) (lf 1400875) (lf 1400875)) (node (lf 114362766885004) (lf 113255335444552) (lf 114362766885004) (lf 114362766885004)) (node (lf 2056435) (lf 936853738202202168) (lf 2056435) (lf 2056435))) (node (node (lf 9887652997285959254020) (lf 1116999920441557020) (lf 7969903264829696196658) (lf 9887652997285959254020)) (node (lf 7583834159) (lf 1080949679992668188) (lf 7583834159) (lf 7583834159)) (node (lf 46734814781461) (lf 105015709261880) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672121417788) (lf 990906273606893648) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14563860629) (lf 113262784528448) (lf 936857581392625734) (lf 14563860629)) (node (lf 67623924949019) (lf 9298140892434703007788) (lf 67623924949019) (lf 67623924949019)) (node (lf 53332555817045) (lf 76973062479884) (lf 53332555817045) (lf 53332555817045)) (node (lf 3195149) (lf 7674692286165279014920) (lf 3195149) (lf 3195149))) (node (node (lf 188431) (lf 783712100156669968) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 1080963973643829302) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1004423674189283364) (lf 1990819) (lf 1990819)) (node (lf 3162443) (lf 6789149498030877360148) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 7969885242734605287460) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 1117010363385823248) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532717255) (lf 1080983764853276744) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 972880879981101116) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 963877534184423468) (lf 7748524324844804292664) (lf 11745222791)) (node (lf 133603213598867) (lf 6715398563727063498796) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415303) (lf 860288693024784392) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457138689183988937637950) (lf 120959097733212) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 972878685320413320) (lf 138551552344128) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4362575931) (lf 7896044228741662457902) (lf 4362575931) (lf 4362575931)) (node (lf 14832853149) (lf 882810540257738772) (lf 14832853149) (lf 14832853149)) (node (lf 3260709) (lf 6789068428839538032652) (lf 3260709) (lf 3260709))) (node (node (lf 1826959) (lf 963864884028997648) (lf 1826959) (lf 1826959)) (node (lf 98530627489893313900199942) (lf 1008908577555349562) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 972882534013272102) (lf 15503777959) (lf 15503777959)) (node (lf 3227987) (lf 7748461254658811691028) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208417415) (lf 113260637044752) (lf 7969885243834116915238) (lf 11208417415)) (node (lf 4094009357) (lf 8043555121041219354652) (lf 4094009357) (lf 4094009357)) (node (lf 62128917192777) (lf 9298140911126400680014) (lf 62128917192777) (lf 62128917192777)) (node (lf 1693419988264353848) (lf 972885278027612228) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 5570453523) (lf 1008901984982138926) (lf 882808888305942588) (lf 5570453523)) (node (lf 11363464596172407341076) (lf 8855256905078282829868) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 53332287332425) (lf 990866691188293640) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105473) (lf 6789140484234552836104) (lf 2105473) (lf 2105473))) (node (node (lf 33537050976269) (lf 1008919579315667022) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094009373) (lf 1080959575597318190) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 105013293449236) (lf 1843297) (lf 1843297)) (node (lf 3326257) (lf 7969795157547918180364) (lf 3326257) (lf 3326257))) (node (node (lf 1368227) (lf 1135002771930857488) (lf 1368227) (lf 1368227)) (node (lf 48933703852101) (lf 113254932742208) (lf 48933703852101) (lf 48933703852101)) (node (lf 1126030764498567338) (lf 972882534281707562) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3391835) (lf 882786898073387028) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 7969759141945038684196) (lf 1106053)) (node (lf 100617059360903) (lf 119852807749648) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 981902372551442496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 1004421476105519154) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 107212853215260) (lf 7305739413381651562546) (lf 11476787339)) (node (lf 131403384971431) (lf 9297996768450533867548) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092909203) (lf 9150566962934502342742) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599019) (lf 972888583004946506) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 102265520717882) (lf 7969930296323065118788) (lf 5838921751)) (node (lf 4362543159) (lf 8265069181109560524844) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608357357895706) (lf 891789698409218060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3219847) (lf 6936804508817045258248) (lf 3219847) (lf 3219847))) (node (node (lf 6936696433977169445004) (lf 1117010368419266646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4362575929) (lf 9298167915131978907694) (lf 4362575929) (lf 4362575929)) (node (lf 876647) (lf 1004413778584485924) (lf 876647) (lf 876647)) (node (lf 3260741) (lf 936825695555420172) (lf 3260741) (lf 3260741)))) (node (node (node (lf 872488965) (lf 3187075) (lf 7674692301558441803812) (lf 872488965)) (node (lf 90068884532266470469812234) (lf 1008919572671741968) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 1080977167783411784) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 105015709368376) (lf 16577880243) (lf 16577880243))) (node (node (lf 11610988683) (lf 878297596391964716) (lf 972875383295377458) (lf 11610988683)) (node (lf 7583670289) (lf 8265069172313467502620) (lf 7583670289) (lf 7583670289)) (node (lf 51132995510293) (lf 120959097626716) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249050813) (lf 972892981051457618) (lf 17249050813) (lf 17249050813))) (node (node (lf 12416458901) (lf 117660831105088) (lf 972886378411655238) (lf 12416458901)) (node (lf 94905178124558541550600218) (lf 9150666019036560490540) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 860278798225293332) (lf 51133398294557) (lf 51133398294557)) (node (lf 3457297) (lf 7305793433487435923464) (lf 3457297) (lf 3457297))) (node (node (lf 1319063) (lf 85767544340496) (lf 1319063) (lf 1319063)) (node (lf 55530236715013) (lf 1008906378532257846) (lf 55530236715013) (lf 55530236715013)) (node (lf 6778560549) (lf 860285396503117862) (lf 6778560549) (lf 6778560549)) (node (lf 3293515) (lf 6936741465019331723284) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221666949) (lf 107212852920336) (lf 936838889694953508) (lf 13221666949)) (node (lf 4094009387) (lf 1080987063388209168) (lf 4094009387) (lf 4094009387)) (node (lf 8781650092566125297862) (lf 1117024657037197384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130775) (lf 103361341546556) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973581) (lf 1008913530458210348) (lf 7969930289725995352120) (lf 1140973581)) (node (lf 1089973376418857106) (lf 7600842279266732589100) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798002144061571270) (lf 1004406080123928584) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105567) (lf 6567671468958578475016) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 119857706909768) (lf 6107144219) (lf 6107144219)) (node (lf 4094124077) (lf 95662343979054) (lf 4094124077) (lf 4094124077)) (node (lf 139103322218653) (lf 909808494965243924) (lf 139103322218653) (lf 139103322218653)) (node (lf 3211559) (lf 6789140486433576091660) (lf 3211559) (lf 3211559))) (node (node (lf 4362346525) (lf 1135001672419213328) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 1080966172667084858) (lf 118211393151111) (lf 118211393151111)) (node (lf 2040049) (lf 1004423674323501094) (lf 2040049) (lf 2040049)) (node (lf 3490133) (lf 7231970434992514236436) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 117658683621392) (lf 7969822195638356869162) (lf 1122313)) (node (lf 59927477723173) (lf 9297933718055750565916) (lf 59927477723173) (lf 59927477723173)) (node (lf 12396716465226540187664) (lf 981902372551442516) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130777) (lf 1004423676336767044) (lf 16712130777) (lf 16712130777))) (node (node (lf 14161191059) (lf 1116988376039227438) (lf 7969903270327254335548) (lf 14161191059)) (node (lf 30239992635415) (lf 8855274919476792344620) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691792317210438565960) (lf 666609717040283660) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 8658067521) (lf 7674584199774221926408) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127537679366701088780) (lf 117658683621460) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399599773) (lf 8265069182209072152622) (lf 103916399599773) (lf 103916399599773)) (node (lf 106390194929471084095537184) (lf 860280998322323492) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3506487) (lf 7674674273965792755724) (lf 3506487) (lf 3506487))) (node (node (lf 3020201989) (lf 100061195714576) (lf 3020201989) (lf 3020201989)) (node (lf 12101460473106039095304) (lf 123151745351744) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 13429788193594314407980) (lf 860288695843356722) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195229) (lf 8117459186528457113620) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 6936777502612443775012) (lf 1597573)) (node (lf 12416508041) (lf 138546787123216) (lf 12416508041) (lf 12416508041)) (node (lf 14832722117) (lf 1008926169741606976) (lf 14832722117) (lf 14832722117)) (node (lf 7584194641) (lf 105015306715186) (lf 7584194641) (lf 7584194641))) (node (node (lf 13624500363) (lf 927848736091652124) (lf 7674692309255023198258) (lf 13624500363)) (node (lf 1071961176664260774) (lf 1008892084880932892) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1089988771729391762) (lf 9150666042126304673878) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315707) (lf 1004423676739420234) (lf 16846315707) (lf 16846315707))) (node (node (lf 1761431) (lf 963872585778118714) (lf 945863681135755332) (lf 1761431)) (node (lf 1515703) (lf 1008900880974118956) (lf 1515703) (lf 1515703)) (node (lf 138003407855819) (lf 945860934504169484) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326211) (lf 7674674271766769500168) (lf 3326211) (lf 3326211))) (node (node (lf 8117414155484147122316) (lf 1080983770423492698) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1597507) (lf 100060390490166) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 945860936114782244) (lf 1925351) (lf 1925351)) (node (lf 3211591) (lf 6789140490831622602772) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 846766897147379748) (lf 1409392645)) (node (lf 102815948431499) (lf 117653516222480) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929432590) (lf 123151745450056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980582643) (lf 891816086688284732) (lf 16980582643) (lf 16980582643))) (node (node (lf 11611119757) (lf 94568939257900) (lf 7305793459875714990136) (lf 11611119757)) (node (lf 1466419) (lf 1116978477548601372) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 860277697908342792) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056887) (lf 1004423677276291154) (lf 1056887) (lf 1056887))) (node (node (lf 14564139157) (lf 123158389325888) (lf 8117513262709334491216) (lf 14564139157)) (node (lf 103916399583387) (lf 819750794525327406) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057693) (lf 860285395295158292) (lf 68725987057693) (lf 68725987057693)) (node (lf 3522845) (lf 7674737322161552801800) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 1134992876326060048) (lf 1269911) (lf 1269911)) (node (lf 97926681115941660810297348) (lf 8855401025763917086774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958119) (lf 1004406082137194534) (lf 1958119) (lf 1958119)) (node (lf 3440975) (lf 7674647256766074994708) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4764803079) (lf 107214061027344) (lf 972867686713983012) (lf 4764803079)) (node (lf 24741897609229) (lf 1135039055815114768) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 1008919572671791182) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781975) (lf 909834889686761540) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731785) (lf 819750800632234030) (lf 8117513249515194957880) (lf 2214731785)) (node (lf 3825623061) (lf 8264925065921484406828) (lf 3825623061) (lf 3825623061)) (node (lf 9076798001593970114710) (lf 891787499385962504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056415) (lf 7969624018563054534664) (lf 2056415) (lf 2056415))) (node (node (lf 12550643867) (lf 131952334995528) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860077) (lf 981880382318706734) (lf 68723570860077) (lf 68723570860077)) (node (lf 794719) (lf 945837291984273428) (lf 794719) (lf 794719)) (node (lf 3162411) (lf 7674584201973245181964) (lf 3162411) (lf 3162411))) (node (node (lf 6510092321) (lf 95662343831568) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575395639430) (lf 981886979388637242) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 1004400584847409194) (lf 7315742795) (lf 7315742795)) (node (lf 3473751) (lf 7748479269057321205780) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1188989884648439812) (lf 123156241842192) (lf 846770195682263082) (lf 1188989884648439812)) (node (lf 95119232770189) (lf 783712101901647900) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 1135024762163740756) (lf 132506252353743) (lf 132506252353743)) (node (lf 2040025) (lf 936857586962661446) (lf 2040025) (lf 2040025))) (node (node (lf 14161240211) (lf 100066497396790) (lf 8117513251714218213436) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 94563637657644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 747674510333100044) (lf 15101272279) (lf 15101272279)) (node (lf 8657969249) (lf 7969741112153366380552) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736230924) (lf 123156241842260) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916332482716) (lf 1008901980485746734) (lf 103916332482716) (lf 103916332482716)) (node (lf 141302345474257) (lf 860288694903832612) (lf 141302345474257) (lf 141302345474257)) (node (lf 3506491) (lf 7305757406889440149516) (lf 3506491) (lf 3506491))) (node (node (lf 94569074278532) (lf 1116992771199516688) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175328519692063694914) (lf 113255335444544) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211023) (lf 1004406082942500914) (lf 7584211023) (lf 7584211023)) (node (lf 3318163) (lf 7969930269934786052116) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 972858890620960788) (lf 90117)) (node (lf 10847144907794593103878) (lf 1008908577555300368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698537163) (lf 1117005965339246656) (lf 14698537163) (lf 14698537163)) (node (lf 16175194343) (lf 1004411580500721714) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 136352529055760) (lf 8117459198623085019178) (lf 2885787659)) (node (lf 95119165653132) (lf 9150368772665060474908) (lf 95119165653132) (lf 95119165653132)) (node (lf 102158438020456222141603906) (lf 1080987063388209236) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16711884985) (lf 1004421477447696454) (lf 16711884985) (lf 16711884985))) (node (node (lf 5704491029) (lf 100066497560630) (lf 7748524331441874059332) (lf 5704491029)) (node (lf 135801968418983) (lf 1116987273641459756) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 860288693293219852) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050849) (lf 7231925392399170682888) (lf 17249050849) (lf 17249050849))) (node (node (lf 88521223348365) (lf 138549404860500) (lf 88521223348365) (lf 88521223348365)) (node (lf 532543) (lf 8855401021365870575662) (lf 532543) (lf 532543)) (node (lf 8302034753247350751392) (lf 882810541331480612) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440961) (lf 7674728317161321299980) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204363) (lf 3375481) (lf 7305739405685070168100) (lf 1204363)) (node (lf 1351817) (lf 123151745351696) (lf 1351817) (lf 1351817)) (node (lf 14832771213) (lf 1135030259721961536) (lf 14832771213) (lf 14832771213)) (node (lf 1990771) (lf 882806688410271800) (lf 1990771) (lf 1990771))) (node (node (lf 24740957921293) (lf 981874339434151964) (lf 7969876243231931924530) (lf 24740957921293)) (node (lf 3154485265) (lf 85767544700956) (lf 3154485265) (lf 3154485265)) (node (lf 48933972369429) (lf 105013293342740) (lf 48933972369429) (lf 48933972369429)) (node (lf 68726792364093) (lf 972891881539829840) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 10939334720) (lf 7748569368537659473990) (lf 14429905047)) (node (lf 33539064487979) (lf 8855401020266358947884) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 990868890211549196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 7231970428395444469768) (lf 3293449) (lf 3293449))) (node (node (lf 221207) (lf 1117024659922944112) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 1008906378532094006) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1004421475165995044) (lf 1925315) (lf 1925315)) (node (lf 3424585) (lf 7969732111551181389844) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 8117450188125295378468) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 138546787287056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131405666967751) (lf 1080981565829988424) (lf 131405666967751) (lf 131405666967751)) (node (lf 2064632) (lf 1004417078730031164) (lf 2064632) (lf 2064632))) (node (node (lf 5301985295) (lf 94568939421740) (lf 8117450199120411656248) (lf 5301985295)) (node (lf 102816619585683) (lf 8855446047466539712540) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215052822) (lf 860285394489851912) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007711) (lf 1004423677678944344) (lf 1007711) (lf 1007711))) (node (node (lf 972878685320429716) (lf 136347495456832) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9224227824150619963546) (lf 9297978763947629002798) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305051) (lf 860290892853379092) (lf 15101305051) (lf 15101305051)) (node (lf 3178789) (lf 936823496532164616) (lf 3178789) (lf 3178789))) (node (node (lf 1564823) (lf 94562832187408) (lf 1564823) (lf 1564823)) (node (lf 56630151028807) (lf 102259413745722) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911015) (lf 936853736994242598) (lf 16040911015) (lf 16040911015)) (node (lf 3293521) (lf 7305739396888977145876) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355786375) (lf 13086752784) (lf 846767996659007526) (lf 13355786375)) (node (lf 4094009381) (lf 7600833263271384809500) (lf 4094009381) (lf 4094009381)) (node (lf 62128917192783) (lf 8855401038958056620110) (lf 62128917192783) (lf 62128917192783)) (node (lf 1693423836756623448) (lf 945863686705791044) (lf 1693423836756623448) (lf 1693423836756623448))) (node (node (lf 1543675923) (lf 95668451049518) (lf 7748515319844572790844) (lf 1543675923)) (node (lf 4094107669) (lf 819749695819005996) (lf 4094107669) (lf 4094107669)) (node (lf 53332287348809) (lf 945830694914506760) (lf 53332287348809) (lf 53332287348809)) (node (lf 1958111) (lf 7674512142180183867400) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 963883580894396494) (lf 14698111115) (lf 14698111115)) (node (lf 35738221912093) (lf 927837185985019950) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827035) (lf 990896931314827284) (lf 1827035) (lf 1827035)) (node (lf 3178801) (lf 7969759128750899150860) (lf 3178801) (lf 3178801))) (node (node (lf 319523) (lf 1008901980485435408) (lf 319523) (lf 319523)) (node (lf 48933703852103) (lf 8265123232001670463546) (lf 48933703852103) (lf 48933703852103)) (node (lf 16846250187) (lf 909832139498405930) (lf 16846250187) (lf 16846250187)) (node (lf 3277145) (lf 7674728321559367811092) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155655) (lf 3342691) (lf 6789167521225479897124) (lf 155655)) (node (lf 15503581351) (lf 113254932676624) (lf 15503581351) (lf 15503581351)) (node (lf 14698504331) (lf 131948912214080) (lf 14698504331) (lf 14698504331)) (node (lf 16040943791) (lf 1004418177570586674) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 878301993364799516) (lf 990885383758381098) (lf 10403029131)) (node (lf 3154468903) (lf 837755297430192156) (lf 3154468903) (lf 3154468903)) (node (lf 102158438020456222074355730) (lf 1135039055815114836) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332443) (lf 936859779543466058) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237015) (lf 1135007172595253302) (lf 7674755369545411149892) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1008900880974020652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 1004406080392364044) (lf 50033349713947) (lf 50033349713947)) (node (lf 1157563659344281824) (lf 7969795155348894924808) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 121506572181645) (lf 1008923977362178134) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564859) (lf 9298140893534214635566) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 1004411579561197604) (lf 843877) (lf 843877)) (node (lf 3178821) (lf 7969885229540465754124) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 3473785) (lf 7231970443788607258660) (lf 1597587)) (node (lf 32438747504683) (lf 113255335444496) (lf 32438747504683) (lf 32438747504683)) (node (lf 120960239353996) (lf 963883575726948424) (lf 120960239353996) (lf 120960239353996)) (node (lf 1990867) (lf 1004418177973239864) (lf 1990867) (lf 1990867))) (node (node (lf 9887652997286160605188) (lf 1134996726765027356) (lf 7969930286427460468786) (lf 9887652997286160605188)) (node (lf 7583686673) (lf 1134992876326420508) (lf 7583686673) (lf 7583686673)) (node (lf 51133264076869) (lf 105015977697340) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980599005) (lf 1004423677142073424) (lf 16980599005) (lf 16980599005))) (node (node (lf 14563860617) (lf 10939433024) (lf 7969939304621831503942) (lf 14563860617)) (node (lf 94902964506261946789871642) (lf 8855446056262632734764) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057755) (lf 860277698713649172) (lf 68725987057755) (lf 68725987057755)) (node (lf 3244301) (lf 7969840191345168711688) (lf 3244301) (lf 3244301))) (node (node (lf 778263) (lf 85766202163216) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 1116992771199664182) (lf 1613893) (lf 1613893)) (node (lf 1089999768120737954) (lf 105014367191076) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3195211) (lf 6936723450620822208532) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 891802893421166628) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 1008926169741606928) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 1080987063388209224) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986667575) (lf 1004421476776607804) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 981879287706239020) (lf 7969885253729721565240) (lf 13892706439)) (node (lf 837769598262853778) (lf 6862972516317008347180) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311441649815) (lf 828737104602660872) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105595) (lf 120953527591004) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 10939433032) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 8264979110216524578862) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766813) (lf 882786897200971796) (lf 139103053766813) (lf 139103053766813)) (node (lf 3309861) (lf 6936642381429482881036) (lf 3309861) (lf 3309861))) (node (node (lf 8191210140627507527822) (lf 1008900880973791248) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821732469624815622) (lf 1080966172667019322) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712081639) (lf 972868785353195558) (lf 16712081639) (lf 16712081639)) (node (lf 3277139) (lf 7969822183543728963604) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355901063) (lf 113262784528400) (lf 7969939287029645459494) (lf 13355901063)) (node (lf 7315365933) (lf 8264916049926136627228) (lf 7315365933) (lf 7315365933)) (node (lf 53331750363153) (lf 8855446074954330406990) (lf 53331750363153) (lf 53331750363153)) (node (lf 13872528070710259286072) (lf 1004421477313478724) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10134659219) (lf 1008913530592428078) (lf 7969885255928744820796) (lf 10134659219)) (node (lf 1387141674337452052) (lf 9150404810258172526636) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 66526963769429) (lf 1004423672310235144) (lf 66526963769429) (lf 66526963769429)) (node (lf 8658067577) (lf 6936714436824497684488) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237020685) (lf 1080977171206242382) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107757) (lf 1116988373153153070) (lf 8389107757) (lf 8389107757)) (node (lf 53332555800657) (lf 81371108990996) (lf 53332555800657) (lf 53332555800657)) (node (lf 3424565) (lf 6936804511016068513804) (lf 3424565) (lf 3424565))) (node (node (lf 1400995) (lf 837769590141796368) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 5637734464) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930605) (lf 990896932791222314) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490139) (lf 7674737328758622568468) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 8117333094534983532580) (lf 1138821)) (node (lf 8486322024707295297670) (lf 123151745286160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027415749) (lf 1008923970718318656) (lf 14027415749) (lf 14027415749)) (node (lf 8855513644349823500462) (lf 990896933328093234) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624270987) (lf 89620667236380) (lf 7674674294856513683506) (lf 13624270987)) (node (lf 131403384971407) (lf 85766739329052) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361344659) (lf 9298140915524447191126) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599003) (lf 972888576562495562) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237139) (lf 107214866546746) (lf 936856481880997956) (lf 1237139)) (node (lf 8120639543) (lf 8855364991469339918380) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439179) (lf 909832137485139980) (lf 121510733439179) (lf 121510733439179)) (node (lf 3285391) (lf 7231952413996934955016) (lf 3285391) (lf 3285391))) (node (node (lf 8117288054694580748428) (lf 1135024764781297750) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362543137) (lf 9150666020136072118318) (lf 4362543137) (lf 4362543137)) (node (lf 942183) (lf 936853736860024868) (lf 942183) (lf 942183)) (node (lf 3293509) (lf 8117540246923703418892) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 7748479277853414228004) (lf 1409359877)) (node (lf 102816082665643) (lf 1080977167783411728) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523139655) (lf 1117005965339246664) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 882810542942093372) (lf 16846315731) (lf 16846315731))) (node (node (lf 95118293049477) (lf 819749701120606252) (lf 7231970454783723536440) (lf 95118293049477)) (node (lf 7583834129) (lf 981870486714220572) (lf 7583834129) (lf 7583834129)) (node (lf 12544200349672429731908) (lf 860264503768612872) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16980353213) (lf 972892974609006674) (lf 16980353213) (lf 16980353213))) (node (node (lf 14563942549) (lf 119857706909760) (lf 990900776921169990) (lf 14563942549)) (node (lf 103916399648939) (lf 9298239971626505338924) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 747678908379611156) (lf 68725718605853) (lf 68725718605853)) (node (lf 3375389) (lf 7674728314962298044424) (lf 3375389) (lf 3375389))) (node (node (lf 1319055) (lf 1008892084880637968) (lf 1319055) (lf 1319055)) (node (lf 11953940565910847266882) (lf 1080963973643927606) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1603340847750348836) (lf 860288695038050342) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3342667) (lf 7305676346494193844244) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221798021) (lf 94568939094032) (lf 7969939285930133831716) (lf 13221798021)) (node (lf 3020251149) (lf 1117015860944044048) (lf 3020251149) (lf 3020251149)) (node (lf 8191291231262545068174) (lf 1135039055815114824) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712130743) (lf 122608163848252) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 1080958479508570156) (lf 8117504242315940200504) (lf 1140957193)) (node (lf 8929061901273685835922) (lf 783720898799976492) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191327264458147414166) (lf 882810539452432392) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105535) (lf 6789032397843495747592) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 119859854393416) (lf 6107389979) (lf 6107389979)) (node (lf 4094124061) (lf 927837185984954414) (lf 4094124061) (lf 4094124061)) (node (lf 16980353181) (lf 1004413777510744084) (lf 16980353181) (lf 16980353181)) (node (lf 3227943) (lf 6936714439023520940044) (lf 3227943) (lf 3227943))) (node (node (lf 6509830173) (lf 819750793317302288) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575865442498) (lf 1135009369000837178) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16644964582) (lf 105014501408806) (lf 16644964582) (lf 16644964582)) (node (lf 3359063) (lf 7305757411287486660628) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188959098322862084) (lf 117660831105040) (lf 828755797172748330) (lf 1188959098322862084)) (node (lf 59926403915789) (lf 6715398554930970476572) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396716473473078771728) (lf 1008923970718318676) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130745) (lf 107764958199876) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013723795) (lf 1116999921649516590) (lf 909830486070214716) (lf 12013723795)) (node (lf 65424633258023) (lf 9297996777246626889772) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691900407449987498068) (lf 860277698176778252) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8658034801) (lf 7969732104954111623176) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 117660831105108) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021037) (lf 9150512897748741242926) (lf 139100906021037) (lf 139100906021037)) (node (lf 106390194929471084095471648) (lf 765702102982148132) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359035) (lf 7969822179145682452492) (lf 3359035) (lf 3359035))) (node (node (lf 6778363941) (lf 981884780365135888) (lf 6778363941) (lf 6778363941)) (node (lf 1663051) (lf 131948912115776) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590572) (lf 1004403883919212594) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244381) (lf 891794097328144404) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 7674647265562168016932) (lf 1138823)) (node (lf 1515687) (lf 113254932742160) (lf 1515687) (lf 1515687)) (node (lf 13624713357) (lf 1117012562409111616) (lf 13624713357) (lf 13624713357)) (node (lf 13577380161132323242064) (lf 122607492759602) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7453250302387237781643) (lf 89620667334684) (lf 7969840214434912895026) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 1080949679992602652) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089990970752647314) (lf 8855446081551400173658) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250203) (lf 111057922941002) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 981886984287633466) (lf 8117540277710028996676) (lf 12282159251)) (node (lf 16711622839) (lf 1080958476085788716) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 945832893937762316) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 7748461248061741924360) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615890572) (lf 1135026963804553306) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 565315) (lf 927841584031465526) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 945846088077295652) (lf 1990887) (lf 1990887)) (node (lf 3227975) (lf 6936714443421567451156) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 7305793448880598712356) (lf 2483134469)) (node (lf 129205167038635) (lf 119852807913488) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644899552838074382) (lf 131948912214088) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16913465586) (lf 1004411581171810364) (lf 16913465586) (lf 16913465586))) (node (node (lf 774704907278172292) (lf 107213926957100) (lf 7453367412465659838520) (lf 774704907278172292)) (node (lf 3959873587) (lf 1134992876326518812) (lf 3959873587) (lf 3959873587)) (node (lf 65426781003799) (lf 738665112055087112) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056879) (lf 115455969452114) (lf 1056879) (lf 1056879))) (node (node (lf 14563942537) (lf 131952334995520) (lf 8117540284307098763344) (lf 14563942537)) (node (lf 138001394393259) (lf 819750795330633774) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718556701) (lf 801722103908155412) (lf 68725718556701) (lf 68725718556701)) (node (lf 3359007) (lf 7969885227341442498568) (lf 3359007) (lf 3359007))) (node (node (lf 1269903) (lf 783720896249823248) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 8265123229802647207990) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2023655) (lf 882810541465698342) (lf 2023655) (lf 2023655)) (node (lf 3457359) (lf 7748434233061047418900) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 100066497314832) (lf 6936741474914936373286) (lf 4765048839)) (node (lf 59926403964965) (lf 6420241642551826022428) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 1080977167783460942) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 909834883244310596) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957257) (lf 837765199141748782) (lf 8117540271112959230008) (lf 5435957257)) (node (lf 4094058533) (lf 8855220876281263800364) (lf 4094058533) (lf 4094058533)) (node (lf 1777753) (lf 1004411577682149384) (lf 1777753) (lf 1777753)) (node (lf 2056383) (lf 630578721870413832) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 131954482479176) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 1008901980485582894) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 1004418175557320724) (lf 778331) (lf 778331)) (node (lf 3195179) (lf 7969732107153134878732) (lf 3195179) (lf 3195179))) (node (node (lf 1319069) (lf 927837185984806928) (lf 1319069) (lf 1319069)) (node (lf 8486466157489704943750) (lf 1008908577555513402) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 860288695306485802) (lf 7315742763) (lf 7315742763)) (node (lf 3490135) (lf 7969840197942238478356) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122439) (lf 123158389325840) (lf 7305793452179133595690) (lf 1122439)) (node (lf 103915460059277) (lf 7600842270470639566876) (lf 103915460059277) (lf 103915460059277)) (node (lf 16175079633) (lf 1008926169741606996) (lf 16175079633) (lf 16175079633)) (node (lf 2039993) (lf 936857580520210502) (lf 2039993) (lf 2039993))) (node (node (lf 14161436819) (lf 107214598045750) (lf 8117540273311982485564) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 963864884029161516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885015) (lf 860280996711710732) (lf 16711885015) (lf 16711885015)) (node (lf 8657969217) (lf 6789167505832317108232) (lf 8657969217) (lf 8657969217))) (node (node (lf 86322065875085) (lf 123158389325908) (lf 86322065875085) (lf 86322065875085)) (node (lf 138551150198956) (lf 1080959575597416494) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709890896033) (lf 1004403882979688484) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522875) (lf 7674692288364302270476) (lf 3522875) (lf 3522875))) (node (node (lf 1368103) (lf 1135007169977434128) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 963883575726948416) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584210991) (lf 882810542271004722) (lf 7584210991) (lf 7584210991)) (node (lf 3375457) (lf 8117504222524730900500) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 990873289130475540) (lf 155653)) (node (lf 10847144912192639614982) (lf 1080966172666970128) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772278987) (lf 117653516222528) (lf 15772278987) (lf 15772278987)) (node (lf 16175194319) (lf 1004413779524010034) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 138549404860432) (lf 936842188229836842) (lf 5033271307)) (node (lf 103365704237196) (lf 9297942725255005323292) (lf 103365704237196) (lf 103365704237196)) (node (lf 102157552558725185994768402) (lf 1117015860944044116) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056315) (lf 990900776048754758) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 981884785264377910) (lf 7969885260326791331908) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 1135001672419377196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626206978123) (lf 828739303625916428) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018097) (lf 7305712368694143107080) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506840682645) (lf 138551552344148) (lf 121506840682645) (lf 121506840682645)) (node (lf 516155) (lf 9150548926545760272430) (lf 516155) (lf 516155)) (node (lf 9445746397716005191840) (lf 882795693293994020) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3506497) (lf 7748515293456293724172) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335435) (lf 3408249) (lf 7674674287159932289060) (lf 1335435)) (node (lf 1515657) (lf 131948912115728) (lf 1515657) (lf 1515657)) (node (lf 14832672909) (lf 1117024657037197376) (lf 14832672909) (lf 14832672909)) (node (lf 7718199347) (lf 891813887665029176) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887652990688889487364) (lf 981891931620196380) (lf 882803390747803698) (lf 9887652990688889487364)) (node (lf 7583686701) (lf 981870486714122268) (lf 7583686701) (lf 7583686701)) (node (lf 51132995625029) (lf 105014769737770) (lf 51132995625029) (lf 51132995625029)) (node (lf 14020102025499227553884) (lf 972891875097378896) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10134659209) (lf 13086818368) (lf 7969930297422576746566) (lf 10134659209)) (node (lf 32439015923739) (lf 8265123224305089069100) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 1004423672578670604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 7305757404690416893960) (lf 3326217) (lf 3326217))) (node (node (lf 516123) (lf 1135039058432458864) (lf 516123) (lf 516123)) (node (lf 1630403) (lf 1080963973643763766) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 990896932388569124) (lf 1925283) (lf 1925283)) (node (lf 3457353) (lf 8117306064141126238228) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 882795694166409252) (lf 10000343173)) (node (lf 8633913991695816810658) (lf 1008923970718318608) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 114912858267791) (lf 1117010363385823304) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 1004418178241675324) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 107213927120940) (lf 882806689282687032) (lf 11745222795)) (node (lf 133603213631667) (lf 9298167905236374257692) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441748167) (lf 801715506838388744) (lf 119311441748167) (lf 119311441748167)) (node (lf 974943) (lf 118760074477656) (lf 974943) (lf 974943))) (node (node (lf 972878684649324680) (lf 136352529055808) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9224227823600260169882) (lf 837765192497971246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218715) (lf 846758100181942292) (lf 139103322218715) (lf 139103322218715)) (node (lf 3195173) (lf 7969939270536971042824) (lf 3195173) (lf 3195173))) (node (node (lf 1826967) (lf 927836086473162768) (lf 1826967) (lf 1826967)) (node (lf 43435608825863) (lf 102260219052090) (lf 43435608825863) (lf 43435608825863)) (node (lf 16577781959) (lf 936839988334166054) (lf 16577781959) (lf 16577781959)) (node (lf 3162451) (lf 7453313349478921994260) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208351879) (lf 10939334672) (lf 7674728331454972461094) (lf 11208351879)) (node (lf 3020201997) (lf 774704903452196892) (lf 3020201997) (lf 3020201997)) (node (lf 53331750412305) (lf 9298122896727891165262) (lf 53331750412305) (lf 53331750412305)) (node (lf 1693423836756623416) (lf 945863680263340100) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 3422724115) (lf 963877534318641198) (lf 7969876248729490063420) (lf 3422724115)) (node (lf 3825508373) (lf 8043600165833586163756) (lf 3825508373) (lf 3825508373)) (node (lf 66526963769431) (lf 972852292678778888) (lf 66526963769431) (lf 66526963769431)) (node (lf 1958079) (lf 7969660047360073564168) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 981897979403911246) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311917) (lf 95663149350958) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827031) (lf 990873288258060308) (lf 1827031) (lf 1827031)) (node (lf 3211569) (lf 765688909715030028) (lf 3211569) (lf 3211569))) (node (node (lf 352291) (lf 1080959575597105168) (lf 352291) (lf 352291)) (node (lf 44535120453641) (lf 9150566947541339553850) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846250155) (lf 1004413778987139114) (lf 16846250155) (lf 16846250155)) (node (lf 3342681) (lf 7969876226739257507860) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 6936741473815424745508) (lf 155659)) (node (lf 12282290311) (lf 5637668880) (lf 12282290311) (lf 12282290311)) (node (lf 15772246155) (lf 136347495596096) (lf 15772246155) (lf 15772246155)) (node (lf 16040911055) (lf 972882534818578482) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 837759151358033948) (lf 6936804531906789441586) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 8264979100320919928860) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605361377491) (lf 1135043453861691476) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255135803) (lf 945866978798223434) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175955) (lf 102265520652346) (lf 7969903274725300846660) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 1080958476085690412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072629275) (lf 882810539720867852) (lf 67626072629275) (lf 67626072629275)) (node (lf 3162371) (lf 8117369107938839773192) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730837) (lf 1080981569252753494) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564855) (lf 8855446057362144362542) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 909832139095752740) (lf 876645) (lf 876645)) (node (lf 3195205) (lf 891789699281633292) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 7305757420083579682852) (lf 7158066364012550996100)) (node (lf 90068884532267570048622626) (lf 963883575726948368) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 120959836651660) (lf 981897974504865864) (lf 120959836651660) (lf 120959836651660)) (node (lf 1990835) (lf 972882535221231672) (lf 1990835) (lf 1990835))) (node (node (lf 95118293049483) (lf 1135014318951071772) (lf 7969939293626715226162) (lf 95118293049483)) (node (lf 4362444817) (lf 7896134290838605381660) (lf 4362444817) (lf 4362444817)) (node (lf 51133264076821) (lf 107764958093380) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980598973) (lf 114356457824336) (lf 16980598973) (lf 16980598973))) (node (node (lf 14564139159) (lf 13086916672) (lf 8117513257211776352326) (lf 14564139159)) (node (lf 94905178124558541550665770) (lf 9150593961442522431532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555816989) (lf 738671709124853780) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293453) (lf 8117414143935113560072) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614215221262) (lf 85766739034128) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 55531042054213) (lf 8265069186607118663734) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693637) (lf 90167202013220) (lf 7315693637) (lf 7315693637)) (node (lf 3244363) (lf 7674593213570546450452) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221601413) (lf 13086752803) (lf 7969903257133114802212) (lf 13221601413)) (node (lf 1417261) (lf 1117012562409111568) (lf 1417261) (lf 1417261)) (node (lf 131405532717199) (lf 1117015860944044104) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130803) (lf 990895278490615868) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 981891932693938220) (lf 891813888537444408) (lf 13892968591)) (node (lf 1089973376620322978) (lf 783720897457799212) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804116164807) (lf 1004403881100640264) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105591) (lf 122610311331932) (lf 2105591) (lf 2105591))) (node (node (lf 1946378259) (lf 13086916680) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026781) (lf 8855274920576303972398) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980386013) (lf 1004410478975811604) (lf 16980386013) (lf 16980386013)) (node (lf 3326245) (lf 666609717912698892) (lf 3326245) (lf 3326245))) (node (node (lf 1318945) (lf 1080958476085461008) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 1116994970222854202) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974503) (lf 1004421475300212774) (lf 1974503) (lf 1974503)) (node (lf 3391829) (lf 8117396136133673811988) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13356032135) (lf 10939432976) (lf 8117540261217354580006) (lf 13356032135)) (node (lf 7315234829) (lf 8855211860285916020764) (lf 7315234829) (lf 7315234829)) (node (lf 62127843385361) (lf 9150593980134220103758) (lf 62127843385361) (lf 62127843385361)) (node (lf 1693423836756377656) (lf 990899676335603775) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 10403094675) (lf 1080959579020197934) (lf 8117459208518689669180) (lf 10403094675)) (node (lf 1499191) (lf 837764092986343468) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 74774039224328) (lf 66526426865737) (lf 66526426865737)) (node (lf 8658067569) (lf 7231862342004387381256) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569869) (lf 1080977173353726030) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107741) (lf 1135002771931070510) (lf 8389107741) (lf 8389107741)) (node (lf 106390194929471084095537232) (lf 122605479493652) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3359031) (lf 7231952416195958210572) (lf 3359031) (lf 3359031))) (node (node (lf 1466531) (lf 100059853537296) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 117653516124224) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429788193594314408036) (lf 1004423674591936554) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539291) (lf 7748524305053594992660) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 765702103854563364) (lf 1204357)) (node (lf 12416508069) (lf 131948912050192) (lf 12416508069) (lf 12416508069)) (node (lf 14832771275) (lf 1080981565829988416) (lf 14832771275) (lf 14832771275)) (node (lf 1974385) (lf 990889780932476978) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 107212853280796) (lf 7969822200036403380274) (lf 11476885643)) (node (lf 131403384938639) (lf 85767544635420) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089990970954113218) (lf 9150593984532266614870) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980598971) (lf 1004421477716131914) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237127) (lf 927843788759089210) (lf 7969939303522319876164) (lf 1237127)) (node (lf 66524816023607) (lf 963864884029325356) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139091) (lf 909804096918732812) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293443) (lf 7305739390291907379208) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939732) (lf 1008926174237950042) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8657575993) (lf 9298239972726016966702) (lf 8657575993) (lf 8657575993)) (node (lf 942187) (lf 936838888822538276) (lf 942187) (lf 942187)) (node (lf 3342661) (lf 972854492574449676) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 7969840206738331500580) (lf 2483101701)) (node (lf 96218878664843) (lf 1117005965339246608) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028197556295) (lf 117653516222536) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 882808887433527356) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246853) (lf 837764099630121004) (lf 7969840217733447778360) (lf 10537246853)) (node (lf 1369155863667130412) (lf 1008892084881096732) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 12544200349672429731860) (lf 630578720997998600) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1153060609606779068) (lf 1004421478253002834) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12416360585) (lf 119859854393408) (lf 8117504252211544850506) (lf 12416360585)) (node (lf 103916399648923) (lf 6863008546213539004462) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057749) (lf 860280997248581652) (lf 68725987057749) (lf 68725987057749)) (node (lf 3391773) (lf 7969876220142187741192) (lf 3391773) (lf 3391773))) (node (node (lf 1564833) (lf 1080949679992307728) (lf 1564833) (lf 1564833)) (node (lf 11953868501719538221060) (lf 1135007169977679926) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 1004403883113906214) (lf 1892455) (lf 1892455)) (node (lf 3359055) (lf 6936777493816350752788) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1105927) (lf 107213926793232) (lf 8117513238520078680100) (lf 1105927)) (node (lf 7315234859) (lf 1135030259721961488) (lf 7315234859) (lf 7315234859)) (node (lf 8781650092566125297806) (lf 963883575726997582) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880279) (lf 891820491177246788) (lf 16577880279) (lf 16577880279))) (node (node (lf 44531361882121) (lf 1080971124496269356) (lf 936849884811231288) (lf 44531361882121)) (node (lf 4094107699) (lf 7895990184446622285868) (lf 4094107699) (lf 4094107699)) (node (lf 9076798002144061571222) (lf 882780300131205128) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 6936606350433440595976) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 123156241842248) (lf 10537361555) (lf 10537361555)) (node (lf 8389107771) (lf 95663149285422) (lf 8389107771) (lf 8389107771)) (node (lf 1135030266232520860) (lf 936830092729516052) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3309863) (lf 7231862344203410636812) (lf 3309863) (lf 3309863))) (node (node (lf 4362346513) (lf 837765192095219728) (lf 4362346513) (lf 4362346513)) (node (lf 963883583311200390) (lf 7896134307331279798330) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 91266713640998) (lf 1925227) (lf 1925227)) (node (lf 3408215) (lf 7453331363877431509012) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205138888510980100) (lf 119857706909712) (lf 7674692304856976687146) (lf 9740205138888510980100)) (node (lf 59927477723149) (lf 6862972507520915324956) (lf 59927477723149) (lf 59927477723149)) (node (lf 15101206735) (lf 1080981565829988436) (lf 15101206735) (lf 15101206735)) (node (lf 2105593) (lf 107759388057668) (lf 2105593) (lf 2105593))) (node (node (lf 14161207443) (lf 1135002774548742190) (lf 7969930291925018607676) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 94562832351276) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691900407449987498056) (lf 738667311078342668) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8658034785) (lf 738665112927502344) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280076) (lf 119857706909780) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 963865983540953134) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471083827036192) (lf 860285396368900132) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3391803) (lf 828739304498331660) (lf 3391803) (lf 3391803))) (node (node (lf 10773348923200854310916) (lf 1008906378532012048) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 136347495497792) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314358828) (lf 860290894866645042) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3277149) (lf 7674755343157132083220) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 7969795170742057713700) (lf 1204359)) (node (lf 1368201) (lf 5637734416) (lf 1368201) (lf 1368201)) (node (lf 14832722061) (lf 1135026961187029056) (lf 14832722061) (lf 14832722061)) (node (lf 16175194321) (lf 860290895269298232) (lf 16175194321) (lf 16175194321))) (node (node (lf 1155085) (lf 107212853379100) (lf 846774593728774194) (lf 1155085)) (node (lf 1071961176664227982) (lf 1116978477548437532) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056095482002) (lf 9150593986731289870426) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250171) (lf 122609103372362) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 1008913531397734458) (lf 972885278900027460) (lf 14429642899)) (node (lf 16711622839) (lf 1135001672419541036) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 972882532268441612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 7969822176946659196936) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 1080987066810892384) (lf 270363) (lf 270363)) (node (lf 581699) (lf 100061195796534) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1004418176631062564) (lf 1892547) (lf 1892547)) (node (lf 3260743) (lf 7231862348601457147924) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 7674728330355460833316) (lf 4630618117)) (node (lf 102816082649227) (lf 123151745450000) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858300615) (lf 136347495596104) (lf 114912858300615) (lf 114912858300615)) (node (lf 16913465586) (lf 909830485197799484) (lf 16913465586) (lf 16913465586))) (node (node (lf 1171471) (lf 94568939323436) (lf 7674728341350577111096) (lf 1171471)) (node (lf 3691405331) (lf 8265105201110486532124) (lf 3691405331) (lf 3691405331)) (node (lf 65426780905495) (lf 1004392885984198664) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056863) (lf 122609640243282) (lf 1056863) (lf 1056863))) (node (node (lf 14564139169) (lf 131954482479168) (lf 972891875969794128) (lf 14564139169)) (node (lf 7010609527555859234970) (lf 8264961095818015064110) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492374438441861204) (lf 1004400583371014164) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3440927) (lf 891787500258377736) (lf 3440927) (lf 3440927))) (node (node (lf 1564827) (lf 819749693805658128) (lf 1564827) (lf 1564827)) (node (lf 13222035588) (lf 9298140897932261146678) (lf 13222035588) (lf 13222035588)) (node (lf 1892551) (lf 882796792805621798) (lf 1892551) (lf 1892551)) (node (lf 3490127) (lf 7969795161945964691476) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9597689991) (lf 107214597963792) (lf 7231952430489609371686) (lf 9597689991)) (node (lf 33538124898317) (lf 6715389547731715719196) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412361) (lf 1135020364117213262) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577650871) (lf 1004413780731969604) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436088337) (lf 95668450885678) (lf 972878681830260792) (lf 5436088337)) (node (lf 4094058517) (lf 9150368781461153497132) (lf 4094058517) (lf 4094058517)) (node (lf 53332287348821) (lf 909801897895477256) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023663) (lf 6789068426640514777096) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 136352529055816) (lf 12550627475) (lf 12550627475)) (node (lf 4362575917) (lf 1080959575597252654) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 972882532805312532) (lf 778327) (lf 778327)) (node (lf 3244331) (lf 738667311950757900) (lf 3244331) (lf 3244331))) (node (node (lf 15100813469) (lf 95663149137936) (lf 15100813469) (lf 15100813469)) (node (lf 44535120453701) (lf 1080966172667183162) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181262891) (lf 860290894329774122) (lf 7181262891) (lf 7181262891)) (node (lf 3539287) (lf 8117414150532183326740) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1122437) (lf 131952334995472) (lf 7674728333653995716650) (lf 1122437)) (node (lf 103915460010125) (lf 783712102706954268) (lf 103915460010125) (lf 103915460010125)) (node (lf 131956429430990) (lf 1080983764853276756) (lf 131956429430990) (lf 131956429430990)) (node (lf 16711884985) (lf 945864779774967878) (lf 16711884985) (lf 16711884985))) (node (node (lf 7748434236364146507923) (lf 100066497462326) (lf 972880880853516348) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 981879282807078956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711950553) (lf 860285394758287372) (lf 16711950553) (lf 16711950553)) (node (lf 8657838145) (lf 6936741458422261956616) (lf 8657838145) (lf 8657838145))) (node (node (lf 103914386186389) (lf 131952334995540) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551150198940) (lf 1116988373153251374) (lf 138551150198940) (lf 138551150198940)) (node (lf 141302345441489) (lf 860290893927120932) (lf 141302345441489) (lf 141302345441489)) (node (lf 3350935) (lf 7969840193544191967244) (lf 3350935) (lf 3350935))) (node (node (lf 56628540203047) (lf 102258876825616) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094792527882) (lf 981897974504865856) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449927759) (lf 882803389875388466) (lf 7449927759) (lf 7449927759)) (node (lf 3408225) (lf 936830093601931284) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 6936723459416915230756) (lf 286725)) (node (lf 12282355879) (lf 1116994970222805008) (lf 12282355879) (lf 12282355879)) (node (lf 13893197963) (lf 119852807913536) (lf 13893197963) (lf 13893197963)) (node (lf 16175194287) (lf 936853737799548978) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 783715955829489692) (lf 8117540263416377835562) (lf 5033517067)) (node (lf 103365704188044) (lf 819740898383806492) (lf 103365704188044) (lf 103365704188044)) (node (lf 102158438002440724053245970) (lf 1135030259721961556) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615707) (lf 1004423676470984774) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312389) (lf 1080963977066709046) (lf 8117459212916736180292) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 927836086473392172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 860290892316508172) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018081) (lf 7453286321284087955464) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914654638221) (lf 981902377450422358) (lf 103914654638221) (lf 103914654638221)) (node (lf 516151) (lf 8265123225404600696878) (lf 516151) (lf 516151)) (node (lf 9445746397716005126304) (lf 891817740586237988) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522881) (lf 7969876222341210996748) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 3424633) (lf 7969822192339821985828) (lf 1597579)) (node (lf 101166211170440) (lf 136347495497744) (lf 101166211170440) (lf 101166211170440)) (node (lf 120960239354052) (lf 1135039055815114816) (lf 120960239354052) (lf 120960239354052)) (node (lf 2023667) (lf 1004411580903374904) (lf 2023667) (lf 2023667))) (node (node (lf 9887652997286160605194) (lf 1008913529384468508) (lf 7969885250431186681906) (lf 9887652997286160605194)) (node (lf 4362461201) (lf 1008892084880998428) (lf 4362461201) (lf 4362461201)) (node (lf 51132995624981) (lf 105015306608690) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020102025499227422780) (lf 990906273405468735) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12416376981) (lf 113260637044800) (lf 8117504250012521594950) (lf 12416376981)) (node (lf 67623924949035) (lf 8855419034664868462636) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810525) (lf 105012756578316) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 7453331357280361742344) (lf 3178765) (lf 3178765))) (node (node (lf 778267) (lf 774704900767711248) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 1116992771199598646) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 990882084351082532) (lf 1990851) (lf 1990851)) (node (lf 3490121) (lf 738671709997269012) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 7674737337554715590692) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 1080981565829988368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405666967695) (lf 1008926169741606984) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121147479) (lf 972882535489667132) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 963864889196724268) (lf 7674737348549831868472) (lf 13892706443)) (node (lf 133602945163411) (lf 9298239962830412316700) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804250415315) (lf 1004400582565707784) (lf 135804250415315) (lf 135804250415315)) (node (lf 909407) (lf 118754504335448) (lf 909407) (lf 909407))) (node (node (lf 972878685320429704) (lf 138549404860480) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1548349) (lf 837765193840148526) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 1004406080929234964) (lf 16980353243) (lf 16980353243)) (node (lf 3227941) (lf 972852293551194120) (lf 3227941) (lf 3227941))) (node (node (lf 1564815) (lf 94563637493776) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768226848834) (lf 963872580610555962) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781927) (lf 945847187588923430) (lf 16577781927) (lf 16577781927)) (node (lf 3195219) (lf 7674674278363839266836) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355835527) (lf 13086818320) (lf 7969876236634862157862) (lf 13355835527)) (node (lf 7315234853) (lf 7895981168451274506268) (lf 7315234853) (lf 7315234853)) (node (lf 62127843434513) (lf 8265123242996786741326) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872528070710259286072) (lf 1004418178778546244) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5570207763) (lf 981880387217866798) (lf 8117450201319434911804) (lf 5570207763)) (node (lf 4093943829) (lf 8264961094718503436332) (lf 4093943829) (lf 4093943829)) (node (lf 66526426882121) (lf 1004421473286946824) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445859000902036996286) (lf 8117233999950018412552) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 1008919577168183374) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 1008901980485648430) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 1004423673115541524) (lf 1827023) (lf 1827023)) (node (lf 3244337) (lf 7231925394598193938444) (lf 3244337) (lf 3244337))) (node (node (lf 1351843) (lf 1116988373152940048) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 9298167921729048674362) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 936842187357421610) (lf 15772246187) (lf 15772246187)) (node (lf 3359067) (lf 8117450179329202356244) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 7674611236765148987428) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 117653516058640) (lf 15503646887) (lf 15503646887)) (node (lf 129207314800843) (lf 138546787287104) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 972875382422962226) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 89620667170844) (lf 7231952437086679138354) (lf 13624254603)) (node (lf 96218744414351) (lf 8855274910680699322396) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953375891) (lf 8265123247394833252438) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599027) (lf 1004418179181199434) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175943) (lf 107214866481210) (lf 8117477227315245695044) (lf 3691175943)) (node (lf 1515577) (lf 8043708252224643252268) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 882782499154460684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3187075) (lf 801715507710803976) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730829) (lf 1080981571400237142) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564847) (lf 9150593962542034059310) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 909817291058266148) (lf 942181) (lf 942181)) (node (lf 3227973) (lf 7969903243938975268876) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 3539321) (lf 7453331372673524531236) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 981897974504865808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960239304844) (lf 1008919572671742024) (lf 120960239304844) (lf 120960239304844)) (node (lf 16577880275) (lf 1004421476508172344) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246859) (lf 783720904101576748) (lf 8117540267814424346674) (lf 10537246859)) (node (lf 7583834157) (lf 8043708243428550230044) (lf 7583834157) (lf 7583834157)) (node (lf 48933972254741) (lf 115461539487826) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249050845) (lf 122609506025552) (lf 17249050845) (lf 17249050845))) (node (node (lf 10805747849) (lf 117658683621440) (lf 8117540278809540624454) (lf 10805747849)) (node (lf 94905178124558541550665754) (lf 9298167914032467279916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 1004392886789505044) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326221) (lf 846751503984590856) (lf 3326221) (lf 3326221))) (node (node (lf 1319067) (lf 927827290380009488) (lf 1319067) (lf 1319067)) (node (lf 46734143692805) (lf 981884780365381686) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693605) (lf 860280998456541222) (lf 7315693605) (lf 7315693605)) (node (lf 3260747) (lf 6789167512429386874900) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074183301) (lf 89620666875920) (lf 7969930278730879074340) (lf 11074183301)) (node (lf 3020251173) (lf 1135026961187029008) (lf 3020251173) (lf 3020251173)) (node (lf 131405532684431) (lf 1135030259721961544) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130791) (lf 105015977803836) (lf 16712130791) (lf 16712130791))) (node (node (lf 927837190347636870) (lf 1008900885470511148) (lf 7969903268128231079992) (lf 927837190347636870)) (node (lf 1089971177395601554) (lf 783720897994670124) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 118211661586583) (lf 846751503112175624) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105583) (lf 6051162634893771505672) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 117660831105096) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 9150422825756193669166) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101304989) (lf 891794096455729172) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 6272631652368769122316) (lf 3162407) (lf 3162407))) (node (node (lf 2214830097) (lf 1116987273641295888) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 1135009369000771642) (lf 127008023109831) (lf 127008023109831)) (node (lf 2040039) (lf 990896932522786854) (lf 2040039) (lf 2040039)) (node (lf 3424597) (lf 828743702544842772) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7305658333200028598407) (lf 13086916624) (lf 7231952432688632627242) (lf 7305658333200028598407)) (node (lf 33538124849165) (lf 9150359765465805717532) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192721) (lf 9298167932724164952142) (lf 62128917192721) (lf 62128917192721)) (node (lf 2040055) (lf 990899676537126980) (lf 2040055) (lf 2040055))) (node (node (lf 12013707411) (lf 1080971124630487086) (lf 891816087560699964) (lf 12013707411)) (node (lf 31339772796967) (lf 837764094328520748) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769417) (lf 860268902083624972) (lf 66526963769417) (lf 66526963769417)) (node (lf 8658067553) (lf 7305649318299359805448) (lf 8658067553) (lf 8658067553))) (node (node (lf 85835946946058649289785356) (lf 1135020366734786638) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570745373) (lf 927837186387722286) (lf 68723570745373) (lf 68723570745373)) (node (lf 106389051217826615441096736) (lf 860278799299035172) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3424567) (lf 7305739392490930634764) (lf 3424567) (lf 3424567))) (node (node (lf 1351717) (lf 100060390408208) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 119852807815232) (lf 48933703852041) (lf 48933703852041)) (node (lf 13429734148749317144620) (lf 105014769844266) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178845) (lf 7969885233938512265236) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 6789203550022498926628) (lf 1335429)) (node (lf 1368229) (lf 136347495432208) (lf 1368229) (lf 1368229)) (node (lf 14027415693) (lf 1117010363385823296) (lf 14027415693) (lf 14027415693)) (node (lf 8657969261) (lf 1004423675128807474) (lf 8657969261) (lf 8657969261))) (node (node (lf 13624369291) (lf 927831143905607708) (lf 7231970451485188653106) (lf 13624369291)) (node (lf 855780147877691534) (lf 981870486714056732) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 981902380672499858) (lf 9298167937122211463254) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315739) (lf 990902975072010314) (lf 16846315739) (lf 16846315739))) (node (node (lf 1499287) (lf 102265520816186) (lf 8117513256112264724548) (lf 1499287)) (node (lf 8120705081) (lf 981879282807242796) (lf 8120705081) (lf 8120705081)) (node (lf 121510733439131) (lf 936825694683004940) (lf 121510733439131) (lf 121510733439131)) (node (lf 3318163) (lf 7453313342881852227592) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939724) (lf 1080983768276009050) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 837769590544482358) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 1004417077119418404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162439) (lf 6567779561946705330196) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 8117414159328276348964) (lf 4630585349)) (node (lf 129204361732267) (lf 1135020364117164048) (lf 129204361732267) (lf 129204361732267)) (node (lf 100949364644900102929465358) (lf 119852807913544) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 1004410481660166204) (lf 16309182643) (lf 16309182643))) (node (node (lf 11610988677) (lf 878304193461829676) (lf 846777892263657528) (lf 11610988677)) (node (lf 1369155863667114000) (lf 1080949679992766492) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 12544200349672429617172) (lf 666607518017028104) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1056891) (lf 990907373118521426) (lf 1056891) (lf 1056891))) (node (node (lf 14563844233) (lf 123156241842240) (lf 7969939306820854759498) (lf 14563844233)) (node (lf 138001394393267) (lf 819750793988456494) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555767837) (lf 1004396185324437524) (lf 53332555767837) (lf 53332555767837)) (node (lf 3490077) (lf 882780301003620360) (lf 3490077) (lf 3490077))) (node (node (lf 1826977) (lf 1116978477548142608) (lf 1826977) (lf 1826977)) (node (lf 11953940559313576148996) (lf 8265105215404137693238) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 860290894061338662) (lf 6912794663) (lf 6912794663)) (node (lf 3408207) (lf 7231925398996240449556) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617319431) (lf 95668450738192) (lf 8117540260117842952228) (lf 2617319431)) (node (lf 33538124898341) (lf 1117024657037197328) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125265038) (lf 981897974504915022) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880247) (lf 891820484734795844) (lf 16577880247) (lf 16577880247))) (node (node (lf 5435957261) (lf 1135001675037114412) (lf 7969939296925250109496) (lf 5435957261)) (node (lf 3825623077) (lf 8043564137036567134252) (lf 3825623077) (lf 3825623077)) (node (lf 9076798002144061472918) (lf 1004410478170505224) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056431) (lf 7231754255613330292744) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 123158389325896) (lf 10537361547) (lf 10537361547)) (node (lf 33539064438813) (lf 963865983540789294) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 945860935041040404) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 7305649320498383061004) (lf 3326247) (lf 3326247))) (node (node (lf 6509830161) (lf 95661806960656) (lf 6509830161) (lf 6509830161)) (node (lf 1035941177349128326) (lf 8265069188806141919290) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449976939) (lf 860285396771553322) (lf 7449976939) (lf 7449976939)) (node (lf 3424599) (lf 7674692292762348781588) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205138888510980100) (lf 119859854393360) (lf 7969840210036866383914) (lf 9740205138888510980100)) (node (lf 103915460059301) (lf 783712101364776988) (lf 103915460059301) (lf 103915460059301)) (node (lf 16174948559) (lf 1117010363385823316) (lf 16174948559) (lf 16174948559)) (node (lf 17249018073) (lf 909835982755938374) (lf 17249018073) (lf 17249018073))) (node (node (lf 12013756563) (lf 837769597188259894) (lf 936852083834486844) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 927836086473326636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930391) (lf 860278797688422412) (lf 136904298930391) (lf 136904298930391)) (node (lf 8658034753) (lf 6789149491433807593480) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663780156267462668) (lf 119859854393428) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139100905906333) (lf 981880382318870574) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709890961617) (lf 1004400584444756004) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440955) (lf 7231970430594467725324) (lf 3440955) (lf 3440955))) (node (node (lf 11611185285) (lf 1080963973643681808) (lf 11611185285) (lf 11611185285)) (node (lf 50033081278475) (lf 138546787188800) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 846774592856358962) (lf 1957999) (lf 1957999)) (node (lf 3342685) (lf 7969903248337021779988) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 6936804524210208047140) (lf 1335431)) (node (lf 12416491657) (lf 117653516124176) (lf 12416491657) (lf 12416491657)) (node (lf 14832771269) (lf 1080987063388209216) (lf 14832771269) (lf 14832771269)) (node (lf 17248952529) (lf 1004406083345154104) (lf 17248952529) (lf 17248952529))) (node (node (lf 15944059559947) (lf 963859940924637212) (lf 7305793456577180106802) (lf 15944059559947)) (node (lf 8781505959233624260750) (lf 1134992876326354972) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076883) (lf 9298167939321234718810) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846119099) (lf 945870277333106768) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 1080966176089964602) (lf 990899677409542212) (lf 12282159239)) (node (lf 2039993) (lf 8043744281021662281772) (lf 2039993) (lf 2039993)) (node (lf 8191345281055680184474) (lf 972854491702034444) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3227913) (lf 8117396129536604045320) (lf 3227913) (lf 3227913))) (node (node (lf 270359) (lf 1080987068958376032) (lf 270359) (lf 270359)) (node (lf 614467) (lf 963870381587300406) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 972882533879054372) (lf 1892515) (lf 1892515)) (node (lf 3293511) (lf 7674584206371291693076) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 7748515306650433257508) (lf 4630683653)) (node (lf 129205167055019) (lf 131948912214032) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405666967755) (lf 138546787287112) (lf 131405666967755) (lf 131405666967755)) (node (lf 2031858) (lf 1004413780195098684) (lf 2031858) (lf 2031858))) (node (node (lf 3154255887) (lf 107213927022636) (lf 7748515317645549535288) (lf 3154255887)) (node (lf 3959840787) (lf 8265123215508996046876) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151174) (lf 860278797419986952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007735) (lf 990910678095855704) (lf 1007735) (lf 1007735))) (node (node (lf 828750302433935496) (lf 136347495432227) (lf 990907373990936658) (lf 828750302433935496)) (node (lf 9224227824150620029098) (lf 8855256906177794457646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839366271999406669852) (lf 860288693830090772) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3490079) (lf 7969903241739952013320) (lf 3490079) (lf 3490079))) (node (node (lf 1826971) (lf 837764092583575568) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 9298167919530025418806) (lf 1630279) (lf 1630279)) (node (lf 1892519) (lf 909832139229970470) (lf 1892519) (lf 1892519)) (node (lf 3211601) (lf 6936804515414115024916) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 102265520603152) (lf 7969822193439333613606) (lf 10134560903)) (node (lf 59927477723179) (lf 774704902110019612) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434569) (lf 8043744299713359953998) (lf 62127843434569) (lf 62127843434569)) (node (lf 9150697582724241866934) (lf 936856481008582724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 82209907356971112272592904) (lf 107214061174830) (lf 7305793462074738245692) (lf 82209907356971112272592904)) (node (lf 3422855189) (lf 9297942734051098345516) (lf 3422855189) (lf 3422855189)) (node (lf 48934106603593) (lf 936823495659749384) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023647) (lf 6936642379230459625480) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 138551552344136) (lf 14698111123) (lf 14698111123)) (node (lf 4362575901) (lf 1116988373153087534) (lf 4362575901) (lf 4362575901)) (node (lf 778319) (lf 972858889748545556) (lf 778319) (lf 778319)) (node (lf 3309867) (lf 6936723446222775697420) (lf 3309867) (lf 3309867))) (node (node (lf 1843361) (lf 963865983540641808) (lf 1843361) (lf 1843361)) (node (lf 48933166964805) (lf 1135009369000935482) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 882810541734133802) (lf 16040943819) (lf 16040943819)) (node (lf 3178841) (lf 846758101054357524) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1138699) (lf 131954482479120) (lf 7969876238833885413418) (lf 1138699)) (node (lf 846771849111306380) (lf 8264925057125391384604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 1117012562409111636) (lf 1728595) (lf 1728595)) (node (lf 17249018073) (lf 972886383981690950) (lf 17249018073) (lf 17249018073))) (node (node (lf 1220629) (lf 107214598111286) (lf 990895279363031100) (lf 1220629)) (node (lf 101717107957927) (lf 1008900880973955116) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354476007638) (lf 801717705861644300) (lf 136354476007638) (lf 136354476007638)) (node (lf 17249050873) (lf 7969759126551875895304) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572230805) (lf 131954482479188) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135011022429847708) (lf 1135002771931168814) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 123709622460577) (lf 846766896274964516) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375425) (lf 8117414146134136815628) (lf 3375425) (lf 3375425))) (node (node (lf 56628003266567) (lf 102259413696528) (lf 56628003266567) (lf 56628003266567)) (node (lf 12175328519691862294538) (lf 1008919572671742016) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 1004410480989077554) (lf 7449731119) (lf 7449731119)) (node (lf 3440993) (lf 7969939277134040809492) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p32604 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ce0f59232a0ab0e2c82a5229875248a2025c1e70095479e0eb91e6a3ef17748fb51df8c6e477a8e1c38523850f2e1ce83caa3030e3c8c051698a9645a214cc38f05310a7e1c7829e88b3159c22c424383d6090a123c1eb048d09160f582448a3b158c28e4411874e10428b3c1ed22cd114e2b3845288a3159c22844578ace115a183c38d060d0c2e1c6830a861b0e341864495875212521a2c38b06890cfe1c5833e867b0e2c19e421383d2084a124c1eb04910b2e0f682ca859f07b4167449d8752127224bc3a9092d0f661d283d889b3159426c44d78aca135a26ac56509a90c161c6830486130e3418442d383da0b4a166c1ed05990b460f682d0849707ac12543db874a0f6a1ebc3a507ad0f4e1d283d287ab0e941ea449b8752126a268c56509a1134e2b284d28b0b15842c245258ac61492290c5630a41147e2b1851e8a47158c29145838ac2160a2c0c5610b01161e2b08586a4ab0e9492a5251863a49422e3c3a90b8d48460f59210a31b15948c651bb83da46ea8cbc38d232d496e2cd863ca4b31dc43edc8050fb51dbe414876ea4af05640c842958dce0a540e5525580da17241ed52538192031401643b987360ee2928c38d0ca6045c184524f8ab21bf42b8449987521262926c6f509d614dc91c924b83a6201c0b987398f121ce2821c1530d1a12042874fa58d2a0cfa2bacfa5207e3e742539042877b15642ba4047808e0ef2924c5650ac213fa923c6030c0216aa922c38d022e0c12921c155005949060e98537247f156437a91eb247b198c91dc7ff104f20a441352398ab2074c29b8570893318dc24c523782ae02b40c8449981f6126291ac701237e170c2d55233874e179c2d5434187160d02918c1af037204fa917c1b7038a04fa916d2212457076c0dc8194a45303c424d5227a44e129424f9040a44f414c255903ea44b1b3c35a45c78ac6159424a45c38b8e170c373522384660cfa910c1db027d487e1558b5ea43b0ea40788498a0ab1a541a04fa5a0aa3e842528fa4a0ab12c42549054a37f1c048df521b87521262391c7f90e45486608b830aa42f0e942de83d686870e2c1a1521587161a541a1521382b2065a908c5e701320922907c6eb0d4d0a761c7829ca41b48347b082551f01483613582511ec945861349160a4170a64904c60f0c1616aa1dac39b076908c60f280830461481e208843f085d48165b58bf5054e289a901c7590e4d480606b80db1da547fe37686a6a3fb046426a51fb807a47ca8fcc1af037205028fbc1e5010e08c28fac1e704fa012a8f9c5ad07751e4e3fc879283f306bc0dc81468097012c0fc51f18d66190a8f7c1dd0db21b2c23a854f0b0d47b60818172a3d713ac2b851e98de20e5a8f3c5590df211bc2b951e5873616b41db51e38eb21d0a8f0d1cb0dfe1b9a340c3a50ace15941ed46738ce61a043734149810e08ba0a2c145036205228efc0fb09390be61c382f8a3bb00dc1db807580ea476e38e878ca3b300dc0188f82a3af00dc1db42c7805a45b41638308a3ab123c62b51d3805a05540e551d18ab215cc0b891cf8ffa1cd641c8734a39b04640a351cb8d221a3c2d551c98d26152c35a44558ace033422a51c78f0a200e4028802a38b0124075802ca3871a340a9832ea3830e2c34e91bf8c021b9a8dec56307161a7c37351bb8c6e03ec167419b8c4e16ac327863e833306640d7819aa353165c8d485f2879716dc02d83caa37307d403b87458e8a1c76419871ca36f181c31051b5831204228d9c05900f146c634a86e6a35f204c3a351ad8062035405251ab8e1e1e2a8d4c80f106220228d3c5d90bdd46962ed82610bdd468e0ed8142a34302ec0bd81830395467e1db85f3233b1e3c409c8211025466e1459070a333108c7b951978cba048c1845191811646423d4c7a910621e2a8cac0d31e39464e3d488310e854646044918f825e04940e5518d8cba048c26a518b83a606b42b8873b10821fea8c4c7a910621c9a8c3c66f0cea1b9a8c2c4772307181431051818c0e0a7276dc6930a413b3e767826704ca3b6a767cecf04da3bd233fc08d017516262b085888ce3174c2fac6710cfe1b9a2f8c5f50b1a17c28bfc131024e072a8bec5d90be545ee2d586130c521b9a075c0ed01d6072a22ac61108a90a6e1c7829aa2bb159c30884588f9707b48ae47578ace115238dc71b0ead1e7e3fc879e8f2f20c43d4470f8e1e1e5a3acc8310eb1001e00380030bb608ba3ccc11903951c4e38987ca8e231c443cc51798f5a20843e447178e2e1d7a3d8c5f30eb71ea4418880e852f0e3c14b47178e2e1ec23a8c75110661d6a3a7c8310e9d45de1d183bc8ebb20843ae517583ce07e28b9c0f1021145c64008731903e1cc28b7c11d024200b28b6c11f023600b28b5c115022600b28b4c69302b614828b3c0ef059d45961338265049e3d928b1d05904da3d6a8b0c26d04a641e251cca41147a139451c515fa2be127c25590bea2bf430425290d6a2bb03bc31682cea2b706c40dc8196a2b3076c08b8146a2af06cc0dd819683eb07840fa515583d2166c1628212a2a723bc49e886322a30aac46f48efa2a223bc153887e93ab0aa415989d4a2a30aa41598858a29f1b4c368914d80ca01a40e5514b85520acc4f35149842a0a1a8a3c6d10d96059429051458632045c0a25143809204228a0c1d9072d) (ReplayFast.packedGroup 6 0x47129b0c5330a62321a931d2630ae14d7e13682671ea14d767ba826520514d6e3239357105a200c3ed83bd033e13028b1d16304ce09947ca5359824613629abc6470ccd4d560aa8190a6a703e407a81caa6a30e2c0ac81caa69f05641a1534d82b61024291534b8d9618829a4c7e7268f20d435353458c22033422b526782ae031c933530d82224c329a1c7750f0130ce6198a3508ba289a619c46b08ca30ca9a0c5530d694cfe0ac9054a67b0c444fc533b8c5a18fa99cc55103ba484a8f6c1510a6247b2969c15925a54cde088864b035a1dc417c53358192084414e51478d96451a999c04301754ca6994815f05954c3e308930ea6630a5c997c1c106194ca68dd932905994cb62f28248a6571de40b953298c6a1482993c437264b1eec400532381720dc490953218576470a98fc0ef05954c7609184d6a637046426b53198ae24c5e8f486a6a62b030405f8b72a627494c14e531187520e9c28f530f819a0a72986c64b05f14c2e22a921124154c2620581630a454c162019304a54f4a9c3dc53078222192c8df53058d961b3c291930383761d5a980c83d02e91de639b8778a5ff012433f52fd809202ea92ec53924b94bee11a829aa563081c14c82970dba4ac297cc4150a494bde103829d25630704185514782ca4ac48a352f58b9201b41ec52f38466482e066920aa5e30294977c72f0f294bb638a875ea55f077495752c587164b12975c04500be00b2935c69324d54ba608b8142a5cf168431f52d584724b52972cf7b04da43da971c7d70ffd4b863f487fca5bf05d496ec7370f0949ce3819272a5b71c048db52838dae4a0a96cc7d325af1fec1de52d5858600b2969c23324294ace0a792b2a5a305540ab802ca5670d6c95952cf877e10e2966c6cd0daa1ad2965c72f10314b2632a86e6a58f17fc21b52c58d320d04318c6310dcd4b0e0279174a5831e1440183bca56f056495b52bf807a02a295ec69d06854aee29c92b98dde15ca95bc23325064ad636b8342a5671a2419852b1a3760d02957c7090b0d1e662b28798a55b1c248ee52ab90361e02954c107020a00b2953c7d709854a9627c91cca547056c93552a1a4a60a6a94fc297053a182c124529d8e9a1e5294dc1c1027d4a6623d91b6a52f077c2c252778e0249da94ac47b24e94a4e11b85e8a52345b4185528f818610e2946c69f0a494a2e27183c12513192c08884c2a50f045c18452858d3205741648344a50708cc14d52818fce1cca41ec739107949fe0a9868d066149f61618304a4f7092c1415279836607040a0527788f6153493ac1df0b0d49ce0ee85510b0d49c62a68586a3bb07748ee526f82b6148a936c1510a6614463438510a4d7100c2915269a35e17ca933c407013549960b2869f0a45498e8e78174a4c3471c2b9525f829e05d2920c6930a4548fe2fc83c1087148d61e083f0a447054434384810a1d4866303829aa417184414d52078e261e428f9c6870a1d47ae0e08146a3d3206c3fe51dd8a9e161a8ebc7410ff5474638c87fa80bf017402f81caa37f06b440551b98c0e0a628d0c77b100d467e07d863705a1462e008801d021145060f49234852b0e3c14a504380924682425c3a7240d0b1e1c682c6909315648c548478736467a422c4eb247d210e1c6921890830e3c905483983a6474241bc39b23b920ce01a91b8906313ac92048298dea47aa410c55b2085207e34891be900b0e3c91147f9870647a23f5c39b23e51e261cd91d6829317740a4422d83ca08b2117c1e5045d10061cf84008ae715642b943c7873a0f1a17dc38705f508160f182048407078c101420183c608021fec39f07f90bf61c382fc85ef0e1c17b42f5870e0bd2196c38506590a361c4828c890f0e0c8a0439787060e5a1dbc39b076d0ece1cd83b287770e6c1dd43a18742121a1e4c39d07910f361ce83cc89070e84241448b8742122a242c3a1090914462ad8510886f157c21b473d8f121cf23c3c7890f0d1dee3c4877a835b20140d647d1900a1f4239bc8050e6d1ef640287bc8f4f20143f5477d900a1e9a007c77d001d1da63be87688e9b1df43a6472f8efa1cba392c77d0e491c563fc87148f871fe43e1472d8ff21cb240ec81f10391eee40f87ba8f4b207c3d245b3905216ca3e7c8290f9d1dae414876a8faf20a43eb47a390521e8a40dc839106d1fa641c87e88f9b20e43e6477590721dd23a0c8410e811c6642087188fcf21043f347d390821f4a3dac8410f691dce42087728edb21043b647f590361fd23f1c81b0fc51fce41087f28f8320843e047ad90421eb23b3c8210ecd1cae410872a8fc320cc3f047bf90661efa3b2c8330ec9165e41885968e1b20c438647c590621f12364c8470d9120fe42586c8901b210c364480b90921b22404c8450d911d0641f86c88b6720342d945979012165a39fc80b0b2d06b639f81ac8e7b1d040d6473b8e7a06b238cc73b0359003e38c800e8e2b1c54007470d8e1a003a92ec1d30ab215cc3fe8839106e1a24353432b870a0caa197c385065d0cc61c283308a1f156c28744bf8aba12fa260c55d0981130e2ae84c28877157c21d44398abe10e21fdc39f07f50ffe1cf83fe87f30e7c1fc4489874212222b8c5590ae115b62ac856c8adf15642b7524f83b2493a7d2c38b1f49011e1d180469db7158c76d52258dae48928fec56523f9)) (q (ReplayFast.packedGroup 6 0x4fe640b838b049a09ec6d58d710b5a176c05c837d0d4217ca9f9c03f27e31e4c3f58daa9b334fcc6cc838b27e236949fbc18f27eb1acc1be53f38952128469581391b3d4fb6679838b27da4fcc9fa93f71b3212a4695818906f94fde9fa93f307164fc41be818f1b494fd69fa8d74a7e735d49f993f585aa35f29f9d3f51b324fcc9f8c4b11a5601249f853f5894a4fce3598da4a7df36646d280f127dd4fc60c49172a7df062c08453ed9aea4fb46798d2b00fe0bbc1c5838d071e0b546be818906f209ec6b8828b16754fb616c8d74a7d71c6c3ca53e984f232fa9f3c74f04054f961dd919d0bdd4f8e6b781f480eb0fac03a53e180ae01ca9e3c2b9278d4f7e1c5838d263d4f7603f81fb044d4f5625483ba9adf35bc3a553c984e607d273fd1af0bdd32ce659803700623432659ccd3007a32ca689c2a3055a2d7267dccfb2782344a73cc2ab05662d426e7c2ab0bdd361e315921a80ff01fc10e81c3036a086c6c3813e9b7f08740a34d93838606d40a34d87871a01fc1c785bf042600448bb8d8700fe0e3410d82171b0638843e582d71bf5361e03f838d043608746c38d9319921f2c16b8cc29b2701fc2df8dcf1cf20f841f68d931cfe19e42e9863f08f636fa73ccd870b620e3403f838f042e08749ed85bf042601549e44d9387c20fac73c4d87871a01fc1c78217043a4f6c2df821300aa373c6c38cb907c2364c9ea80770e4a1e543c485ad1b55364e1c6807f071e085c3e58d750b7e084c00e80111b2646d46be4d9380fe087410b8cb91b9e361c1f0821b1af24f6c1c586e5038e0e449ee84571b26036c4fe8a0b064610cc6b893c11b194f7620b84231b1a36946d585d90b5a1a8c1358846a7b7010401b8cb8a7b319e42e953d7810602146ef93c11cb14f560698cf2a7a719842e94075806e01d41dc53d183ea1d2c3c983b69b930e2c1c6838f048a372412153cf85660aac5aa53cd8a2612529dad3b507714f2e315921ca7934ed41db53c787160e349d68dfaa78b020c05253c38f261e229e0c38b071e4eee2f3809904954ed63ca93ab8e4a01e29d2c7db0985374e389879c8e8b1d140fa4dcf871a0e3c2e4c5c900da084a6e4c5990036084a6e1c7430e961d1c3cb872d10260ff405284670bdd36fe0e186e10c5619e426c84fe9a6302146984dbb80c60f626dbc0870bba0ffa6d7c085015135be3c983ba9a631d2c39680a899ef18ac31d4cbf87160e3c9db4a9180a645da03fc07f005e34c46b78223197e00dc6dd407f80fe34c46b78223274a2a260e181b5027d01fe1c58d311ade013c1c79175049a2a2454881671b6e36bc13c8cf7015201fc0428dc89b6f059c1268db1017233da6d8c08301512a466988d6f038606d4548831f27552a466988d6f009e04240118a8922ea0e341c5931f1b620e3c321863f0b42092c6d78a91044632fa548c24d1a6235bc5488cf7010636ce06980a49523374c36d838b0dca1b4c13e8db70d6a0c8c2118dc30c42186406d8a049513374c9dd872f10321c9c3ac8db71a6235bc0279175049a0e341c5931f1b622a2467b82791b5e0c8c8fb8dbf15221b6c369841d0d692a266db8d311ade013c8ba824d071a0e2c98f8db11512373c9da8daf1b66154c548c38d07164c7c5488db09b6734c46b7804f22ea0e2c1c781090046092c6d985a1277f1a8432053b58646176c1184db3849a0e2c1c7824b0baa16842f9863f0b5a0c7c9da4a918c860c7c16a8db29513027436d838b0da606d40de838d0a4e05b435181970d6a2a2415d8a90a7771cbc40c8d311ade013c8ba824d071609dc6e98daf0bb64eec1be86a1277e17ca9ddcd311ade013c8ba83770c864e949dd53bf8b5a36ee8bb8dbaa77734c46b781c3036a4eae1118679028d4e9669882211add37266df85e7049534c69d593af1b620b5c6d982df1a6204d465f80351b921d2c9d281f4a7574ebc6d882db1b6e0b7c698838b049a0de40c493aa9b934ebc6d882df1a620b5c6d98135197e00d409c8dc90f264efc6dd85b127754efe9d78db105be4ea469853bd838606d40a053bb87da0eda9dcc18b22854ede0468242a76b36ec9d1c1c3036a4e8a9d9c62b0c7d4ec62de83d88743189407483a0a75f0e2c1c693ad8c5a0b329d5cdd304e633da9d4c05122ed4e9e26d8140a74b16bc6e953a3a2ee011c028813ea74318ac914539f8cf2050a9c0c47927014e761b087f8a7370e143448740a7330d541b08bc2a72f0d3c088864b05760c4417c87f9272b1db43bf5393a7264e54617846714454e56237846314354e4e5128c3108ca312a94ec04107664a740fa53918b360f5c248538f83d607a414c449189221362318c6350c614e365d18b9908d627b29c5c64905760c4c17b46a98d121aa297dc02d24a64bea9c4c1cf02e94e1e14d829d046e082c2d5538583be04642c286cd09ad4e0e32384e70cc54e063848588a58f030c963537f82320502993c52b0d0e1bbc0e992bb06da4c5a8edc1d701824c9c1de46bb81821f643e987bb0ff610e435d936c876b015c01b807923b60ed29bec1650d3e148298cc6ef26314dee0ef92718e0649c29bcc14f26ef1a24197537586e648529b9c54d0e060dcc35a53718dde14ac2b9536f83ba16129b6c1d708d60ef29b5c64b02220bea9b4c53902e94d9e3b78776a6cb1dd440653638b620ee28e2c08d03d6) (ReplayFast.packedGroup 6 0x530e1b58b6095e7530c1b0834915e5530e57683551609530603183d6a97f110ca4a54bda97a09ac1348f5ca97b3d4c13690388e8b00d43a252fba71e4bea9c3d209270d4cde2ae9336a6b713949ad534b8dae4d2a425c5df10950b1e2d382c6908f16b44234cfba75e33eaa3bc52928ed4f5601f93d49a4f00f469348298dd620a29acc03126b11aee23086baa53b16c494e51db88ca476a9b4c1d326d149761aa925ca913074ca4454798a5a51e29e4c03b279146c61c591b0a84300f41dd541fa842507aa5bc5ad22f94d862969360a56f0dc495b523f88be48fa911c5312445514e2d89452a91f0984a5b411f823e523aa06c1172819340e0208d0289231954248538589f24e129bcc35b26f14dce34a9372a5a70dcc969534d8a924d3295dc1d3257549ae2a3926aa54b077c95252a38a924a8a8fdc39b23f505260f28148890f1bf4243548188ea52028b4c56322d152ee0f681eb06f652e61c08159068952de04185db045d52d694f8242a967013ca58c18d021152be0758108a63b197498e54ad8b7216ec373482989d620a2a55c64905f152a604680890535529e2b994a5a64a10e2517ca2f188e28842328c2ca72731ac9c954a382b61482a50c1dd0b0528be517846b08c2319a517ca4b08ba28baa4fc59d0ba5527603583d4a937526c1f583e52209526e79d83dd1e69525e0dc81b103254e4600e811d272131aea4b949b08c211b4635549ba92e28c422f8a50a933177c208549788d611a422e8a32a92b17041eb54938dca1b742b2812109ae524603381caa91f0834185548d97fe11845f8501da03a3ef416d8fa2a03b0b9c16e901ca9170ac41598af48e8b1d140394cfb99f6343292cc1110c960c4415d84c124b24c32a44c52d0ae1521e2ac855d1929521615d82eaa90718242d554818a86100c9828587035e06cc291947f8dae1d5aa3ec0c108ce17e421c54439ade176421894430bdd51ee0468248a8f30544a3a547789ba2084970856ea8eb074c0ba5473855e0acc4e554718312023413d92fc85ff18b417f546f8c5a18f2a09d413156951b6a368d7705ce37e2a36c2df05ba3602a35c001077151a61199374a8cf12b42538eb4a8cb00cc8d953a7838a06dc9d3546381fe07140db8140a3c7478c8fb546181de0422a2fc01122ed51760c492fca8b715942b38e2724aa36d2a2cc08d048d515ea2b82d705c237e2a2bce1f05b637caa2acc570a6a31a2a29c041076d51462b18567011e104275ece9d0a063af2a27c04f22ed51360118108a897120462c544997960aac5a252ef87764bbc0545447831a15842b19428a88b4bbc1db54438c2a11f255ccc7f190a14b455c45058a0e14148df54419ba24954743522f808e48baa1fc503091150f6316943b81de0b42a1cc09d085950de3d487eaa86b17643e487130f5a1e441ff80030fd550ce2ec850307f148be917867d8cfa4922a18c1c50aca1b7c2b3925507a60c2c2cd82ce893b168424e4abb8ac2158c55d8c810a5a321aa17c285258550b62b18567285702642f38410a8531acc2aa54278c5a0b42a12c8270cd5508e2b2856323bd50862b285630a5614d4638541f8aca158c63c852919251e3627887e10f194d963469365264150760cf83bca8370ac41598afaa833076437e86870a560d849ce9417a5561a9aa0ac28b04054dbe2b2856326dd171e31585c6a6df03c424b51df8752477a2a8c7030aa24dbaa09cabb156714ac55954118bb24f962d693e4a55b11ec95648298ab214d4414940fa476199a8d8c7012361503618c830aa817016c1014dc3810a17646e154098e5a1d2c0fa54078d2614729acc0d501554ce604280a49daf04f409681ca9adf02142ec83fc8463176c130823085ff0bfc1674d2787be0eda690c65d26b11ec604285d90f620ff268cc3752671340e01d80351dad33ee2d880410db606f467e82db05ae341c68193f50272348468e84ab280e34649d0852307e633ec6b785b1008207d412d8d26a80f12ac2d88041280e50242449207a40e0eeaa04cd270b6201042818cfb04b607d2a03c4ab1add4fd61c5818d27e9501631594038a2648a29f8c2ef1a054fb602085b10775384e0a082250285358e37b83971b32199a677cd2b275e33bc6fd82df1a9134d66ef828b00fd33be9f68d2b275e34d467e82df19dd355e33e91f09a6b34d46ab8d3909624fc47094d579a6a358c25884a50956355ca008d5c9ac70b7c6b154018c564fde33c863e9ac74fc46b14d35a7fa4fdc69a93fd05be375a9ffc8270eed4ff613d8cbea7ef4fdc6b482df1c314fee1778e30891303a424453f98b6201040fa53f784b64f8e2d8804127c54fce3a681f4a7e30e2c9fb44898c4a12229f6cd2b275e4fb46fa82df1a854fb669593af27d94fbe9d782db1bf54fb616d82e71a714f6e2ed85f28d071a0c2e94d998f0e20ba695d3af1aea36649ed8d2b05ba35f29edd3af1b0633cc9f68d991afa35e46ba838d0272367c9ed93ef05760d245ce53ef9b0604e46cf93db07160e3c5a38bc5054e28029edc049094212ac9f753b58cf618fa6ccd3af1b064fb46bc8cf3071636641bc818927e634aa6ccd3ed1af233cc6cc93b51a5600fc67993f127f14ed66cc8dab0b5a04e46cf807f026a32e49ed805707da4ed29f9cd9927e6205c1c593f9197e0dec6b886a11b5616b42ed82550be5))) (q (q (ReplayFast.packedGroup 6 0xfccab18b26a837181c4688b1b0c222c4c4e680c111a6235490485f70dba2caca65941b29aa2ba4586862b09d24a9c8fe8b22a8372344a0d86070c222caca658b13139a03042fb86dd09b6535427d8ae92b6e2c32a0dc6110c0e2caca6589cd16362cc427581d70dea0ef43ff88270dba535458095bb15d12346a9d88d12b8a183c30886dd29da522c26f831f2b56506aa9dc8d12b8a183c30885f70dba551ca45953d29aa0c7c27e953b2b56570c1e9941b13820f04ae5c3112195571e1b68a5ea3a745ac8e955c3856603049538afaab575414a6092a4aac30444a785473904e4d5a468c8d128e553ae104806ea9cf0c44ab048d1a916234427494ec91a3183c30595c30c22522c14494eb0dba56ac15981d92aca1ffc3eb94e72b8e234427d95c98c5647f2ae3c207063618b418354e7851253acad581d92aca1ffc41386f90dba539cadd94d52a7556ae30895470df2522c36e89c126da1fec3da947d2b56571630786070ba5570ead982b3117222ec2d5412189aa134409083d6ab830ea41d284d0ab7f0d24a8355bd83da0ea431b85aa91a327144de928b1391233e46788d10b5556ee18a9424ab731a340a9850eab6f4a9c59155b58b5e07d2336c46101824a9a334c66d0d7219a2ad9c85510a616aaa53c3bf294d56c6ad882a12b4556c65a882a314114216a6083d307ae4dfc00e949302fe042256ec9cf054e2b72567cacf054e270a56ccad91395403e842900eab5f561c1518b5aab5b139c95355ab877e0f0457d811909f6135aad4c15b032554ce08c9532a58f200c3de856d24724b1c29489ab07e649bc50855a7819e072aaccc6f52b3156960e989aaab472d4415689d8a74b20b41e081112749568608184b4ab3f1924a1282bb29b2208c0cf876d29555676324959b8dea53d2accc56d2b2f1ffc3fe88271036199c35f920ea8eb51d42b755958122091aac5c52503721362842c26721094046ac59010ab27030c953c111254d564634381512b1f1a9c41e8172a10b42141279050ab1b1a2419652a78782192c953558b849e099c844516586c2471a129d16504a5562629a8a0cab0f284cac2c2a113c549be2a5926e95a32bdc1538ad0ab072b7c1538b0495b32bfc1538ad8ab03156c9b2557f967a0aec5a5557d8dea0ef217ac76d05e955ee011801d019d0bd63b982f505160cb2abcc123061954ae1b6952aaaef04442605575a9e64a7a9b2c38726c9492e9258572a997532c4e651cfa39e15c2a3ad1cf28e955ce3cf940aaae31bbc29a8570a54f4a9c21c556f8a720d9c8e3556d854a5372a75d4eb15b22c2c308845f162153ae234846329d61844583556b80220f5a92fc1d306ae497aab4c5230a3a057c90d556786ba541a930c6fd24c2121aab2c6f90779558e2a28522aac30d7ca83555f835210e2aaec2a529ba554aaadc4ef22531174a834f43a2523d0aaacc35f238d555e2db83ccaaab05940ae849a8e8b015c3a25553939a2b6c1538b00aaa3048c185554f8f0e4e72aa6c4691395552e1f08f8ca7cf4f9c3a1554989da19b2aa3caf705662712aa2c46b0dea54fa003c0070be5550e1f093d180824f42aa0c5db0bde001e40788190eb21d3400381f4a253444c1f09128aa7f075c27783bd22e345c406f540b8b6e502aa39d47315fd54f6236845f138954ee57082b313790cd607b8334aa7307441b387f8a3271fa43c04f3d807650249e24f37833a3d1c79e83df1e6d06760ce910907ce44720cec3e107da44c20bcd19307fd05de0bb819d02f154de29386b4aa6b15345995533877e135aa98c14f249b040c926552f831a10b2a96c26704ca3e02a95c5392576473c0bc55299046199292ec6ef24b9549e00083b6aa4b0c4c4f655239912302c18a8bb2aa330abc1588a0ca0170abc1588a169a27095480542a59a260abc15882a513ad094ea8c8252aa4308f41bd5515aa2a0abc1588a08aa1b022ca86551fa08a09b47aa551d84da412a7acd05104da3d62778c6f529b13bb6a8e8ef107de0fa47764ef1a07a0fb4778551d9de6413c1f59040aa3705941a25011a0b209548084253a02a094c7ae54f3818a53caa8cc26d04aa3d3a807d05104aa403aa80cef12a0240f2a8bc649105153ee0dd94fb052d132e03584cb07b10cd619a82d0aa2b28941568bf29a27344c50a82a113c9544e375866695d753e4575831116055446199947aaa1f1c8c3af550d830202eaa85d19d0fd5540e3a882028f3f1d543cf83caa837506c4e4504787be411a777d5032a163bb41ef8eeeaa170f9c1f6903aaa1300dc423550783b24b02a82c4f92635540e779904107c24122a80c3e1208d53fe0369216a917522c4e154fda4064f1203ac0db00e90bee411882f0eda1e1c17d819f072d53ee19c8095253d53e6189831715c153de0ec94d8a9eb074ca6c54f3811a0a5aa78c3c1098553be0ec84ef258153b64e382b315f1471e92791c7090d4b0637e92c1090d53ae57a82a9159d53a602c8836a9cf2c0ca72c2b3139d538e18b89cea9c31a348eb54df804602eaa6ed4dd05560aa44e054dd959a536e15989baa9b313bca07d40f0779535e2a98108a9ab081ca0654d38e5a4ce2a68c8030ad95096324866a81571ffc3249424814f02ac00180a6a99f15dc23e54cd80c6485aa65c465162540de2119036a99348ec1de54c785662742a62c31714ad) (ReplayFast.packedGroup 6 0x4a9c5d15599909610b2ac3c6472839559e492835f112955860ec9324a83b0f0421c87b90f6a1f5c3fd941d29e1557e5cc84c3173554ae37286e3294f022c04481caa94b004400980cea68f019c1eb44c38c8e0f04aaf84c2a58f1784123508585764c3256ac09503951f4e36786dd09f254143e9858493b72fd426f8c0c90b3305c5f684ed18091f4e2e08ad48c07074ca95428da8361434303828d29c21f4c18c86010c061b7408b83092a8e181c28688590dba045c18495472ba91f4e84286072b62181496382ad0542577437b89d313b6277c32484e72ac21f4c4119356a58f181cad886050bee4b1c4eb8b3716a62d5c23080c12b594b1e30395b103be181436785f707120a8c50589ed141e030c32484e7254e116c8a0858714324ab42a186eb141a26aca658a10a283116c9bd4761929224a44988891121e1bac2af8647268d0a3630386050a1a1b74acc94e12ace503418c828d2bbe568c3b084ef055a276c1ae831722511d8630389d70c0a2d4c23280c10dea1804301850d0bee048cad18b5709de4db41e094a4851b180430186dd250e56f415c81fb0c0a1b9436b86e30bee0a8c1508a0b10c6030c8a082c513fa0d44115828d0ec21dd48e1832b1422053c8b489aa916319243028a0b0186180c300886310c216ac37a855907121b5c2fb86dd141213bc22e88b1141e046450692c710161a3450895ab091a26ac26c81d30a6e529aab3c50d2b0e181caef86052b4613bcaf482ad2bba276c22e9566abd313bc37a860713ae2cdc9b683130155561e303850d05460a84ac395e793da578e32483130dea181450586d7141213bc22e8a0d258e20b43334b7589d613945ba55cf8c922112accc6070a1a5384af186010c06181c28686dd2b324a1caa395d510b32164ae755d58c02180c28682a30542218cae755998c0e1434acc95d52bba57961898b36ab33181c302850d05460a84ac38a19141627b41b583132b31578e18c830f0a1a578caeac6072baa577aaf1c30f0c0e181428682a30542561c50c8a0b06d6566650484ef08ba5624acc55e184ce41e2aead5d5055a0764af055d593ae2d8459b95d516a9216646f82ad10b157864f489d32a2e2772aefc9e3055a56baaeec2ad062a274aaedc4ef2ac557660dd8344abaf551c47c54e1a9c2279c1568b5ea9c30a8c1508a16a9134d9c19553698ab25384a44483d8d0e14cc0a8883ca39f14e48e79368abab075ca8b529f8036032494f55d1983e0ab4528535f8a864df2906c255201945868b0920ca6bb4d7c9ae55c5ab8a21f4156893aab8b0abc1588860ab2f4cc449e82ad10fd4cc615782b110c52c4e0f581e903da4cc2286c50d0ba22c4a091c6dd023e465c09194952b7a1362ab5c8bf117a16aaa7cc7bd0f094e963da928ea64b11741e083bd264a4a3a458c0c308ba4a9a286c50d15ba1434458958309da2b3a568c6f70c924e94add49d181de4ee2458c50d13a2506c56786050bee421445894f915a122c6a0d88b113a1554e23d858891631b742fb850d0c0a2b3c84295532a8e4a1c45883171176431e316924691631b7494386050c0642141e9850d159e11ec4588af715f627041e08461218d554e187831915a142160ef86030c0a1b3c36e84f92a0a161456ad56b21092b465688af713821184aa94ad18dee575c3248667105a1f6cacb8ad1054e558456a5597938a55844e4559383a20d7c1cb5553959a2bdc57d959315c12b3e5678af493a327442868adc93a35714aa989d0aa6f565c0a2516583d2079c11349d18a1a2b6458986030c021b744e8830f062e53e4aa392871176573a4e8cb132b8a57448b295d513a21bd428686d70d9e57341a395d70c92199c41688032a6e493aaebcac9054e26f2ae6c4872b9a1e0a4e8c50d13a1575658986dd022e0c6418488b18c5a22c2ae8c6f50c0a2bdcae88ae10c92199c41688031382574e0eb84650779574645c86030c0222ec2d586dd022e0c643168308ab9f18b42d552398dea48ec91c55cd904e19a2ae2c50d2b05554e27584ed16152c4e589850d2aa5459629a9164aab30c5caac55c383a20d9c3fc95139b32544aad9c59b0b42184a458c6030c021434ad988b1054e22ba458c6030c021434ad99247054e22c2ac1caf915a60a9c4e349d1ab06274241ec173107a483aadbd49509b156ae246916895bb2b74581558f8a76563aab1c6eb2ac555b6ab68570ab2f046427f556d8ffe4c6441386bf0cc5558e0e99534aa8f07a40f68306aa7b1784a2c523ba47619a2a9ac36d0a72565c2b85347a7361a241ad9346a997157491186870fd22032a41c53b26574de41ad814f2655506e2dc85d2a5af1cd40b94b138c2a1434ab648d18c1a520a3ddc4e5077a51cc3ff46c981820f0435d843909861ed435c92d68a1b184430388d116262734060860f0bee1b7458d941b0a1a535418f8ae9161a56ac2308b2309be4a9a286d4cb0c22181c4688b130182234c46a92090d9e17dc36e8b3129aa077c5808ae90b120c540ea86f70c92116c3648b2309c20444a39850d0f064e7459946c983be162422d83830b0a157c8fe931b091a0efc59384390f761b243439534aa77150c59354ed94da0d9c59954cb91a2136c3088607162603042fb86dd29aa13e45748b0d1646522e23092a68a1b0e1c323855f0dae17dca3987b90e76202421b814b0a1a)) (q (ReplayFast.packedGroup 6 0x2e645cd938d11f62e8c59b924701821bd40eb95d32a7e4c943ff87fb173e1f3c3da811908722e741df83e109b211fc24684b30a522e82539c605051a17dc36e93152c5a23ccb0b95d5248e30cc9c88a3717ea300c05c8c0d03ae02748a18a9d0a6e040c2b78ffb0ff6200421287b50e623f8c21c83e101bd28de15383111681037630292cf14e6037430285f70dba28dc08c8a7b126e2ffc49c924701822ce2539c28d03aa0a9c96f835f017229ca967c605051a17dc36e962d11e6585caea924718664e4496780b9181a450c54e81031f8d4b3e302828d01722a0a927d14b2c460c5c1898b4396862e9253fca7f2477506c30e89fa94ff2a1453f941a950b2a14a928a16950b0c5c99e4a7f8c0a0a3453f8a85141227b44eb8a0b14261924af186f508ba19ac50c882d2b125342542c28d017226ba06ed48d271a037454249af8c0a26bc1a3924e94ff02e4b184a7394e629fc53c8649062a24fa8d4ca9b224b0aac53b4c27984e0aac5b04ffd8c920c546b14ff58b624f427d6c05b2aad048e2dc86010c0a048a4fbc9ed2c4a27da5a1c2ab166d07f614680b903f929ee0eb86f524760ef249fc1d7127d28dead181d70dea2a145cc8b9b166e4c945cf49438dee53da0fed41b0c3a4494110821b061e04e40968319146e29ec4fd84db03fa250c5a18ba317321bd4b104b43839e181426d85f70dba2a14a468bff12722d6c49b95a30186491c59cc669105a18ac3de92cf09b12a1632486f5127e50945f4882d1006574a4a1ca9315322a1c0eb8649127f1bd423594d883fb181404e828d049a585c619962d128a2a7449f8b5f174e250c9238c0d0c46040c29b8f9f1ffa180c7d68ffb0b5e07f420e91a90bb23fd253dc12d027a54ac30284db061e17dc53d84f92baa4dec1538a85167129ee0ea82a70c0a136c18786d70d9e2a0c53d92df068e1ad45a1852714fa29fcae78a72a5bf358cae6864916792d0e37b830f013a0a3436b86cf05021ad499d85272bee052c96f4a7b968629e453f8a7b150a556a5a1d60b0c922cf4ab78b4295070a9cb0b8c331506539c5a04a37827a181430e830f0d9e28dcb068a17141227b450589ab0c9253d4ace8a12a9eb1bd422e94f4ac1b0d1c09e860509b60c3c367924f2b3b355c2c3524fac6257344fa9611136528de30e84db061e26bc4fdd37b0c8526e61b0835f137126be3029631135e28244f68a0b142626ac22e959c935f181436b86cf0dee26bc35a85270cd220b441788030f0e493cac989b2935f58344fd8a37135a26ccaad89ae946f0744ab78d630c9227d24fdca3713f62952b06d60d2c5e0d844fdca2913f626e422e94e6ac63285c4db89f914a630cca734b3983aa1bdc15395ff1ac61e0c32488271672552459d48f3928a0a9c479562f935e0d9c51b55d5a62a58bc15395d5180611845fa562fa62a2d045b58b7329162e12b16c941054e23c2470c8e1054e2492b15c6f70de62852b14c87d05522182b13c2a7167d589615489d2ac47452c60f86f516d2588691d936ca24b0a3405c912494b327a41548a589cf3077c2c44b699cf22da2b0fd50508861622892d1250d9e077c2c284230b11582e0e8960aac230744324960aa43f282490f8a24ac1358444efd61f13bd307e60f9608ac23588415582a718294496b0e9124983f307c1599610ac432d5c1598b82ac135824528561f941e0aa4523561dac265864b0d961d17e20a9c5b3561dac3613b45bc82a71811586e27784eb2c360a9c5f5561b89d613bc5b25619ac32288c2768a3cac3313bc2758a1cac27584cb0b9615ac2a2fd41538b6aac2f2e3c1538c20ac2b13a45be82a71819584e5138a5309d22902afdd14b2bf6584c60f84ef16d1307e60f82a71719584e15982ab16b613bc5a855fbabf629442778a24abf758242778a09243f0aa44ec514babf6452c61282a71725452e8a5921eabf757ec52b561185562d6ab07c1d92b4944962dc86dd2836181489295c102424c6c1eb801f0c56491a892c28d049a16e411282212836187430280b707a645dc892560dac1a0a9c542560d86be26ca892c30f1e82449418c8a27141227bc51189ad0c920764b05c35f1ac558264f182a9142557ee8a58a16abdf1b74af783092bf6491ab03cf1d01b64342aa1cb67054e288a892d12501b6550a5b4cb69054e2fcaac5c6d70dba562a995c2bb265556d601d95b4ac0b0d4c5e1409b8472026ab01c6fb072d580618482190619444604a9110abff1bdc1cb55fd95322f241ad8c22abf700ac16855f98c5a0b3aafbc6d704f60d0488855f580b220caa4dc5ad29d144967798f471e6a16bc9e84bb98c8e19245dc419d833a3d1a843d087051641b2888c5e104953d06a4d8f4122220f8489255f3802607dc93d55f18b820f4aaa1d04f227a44947a091110b5e550aaf7c11f058d57b60f581e705052eae18b8baa93b71bdc37d8c5090b321644ed84e709c22faaaf5c4ef09ca2fb25f2c151029e2f92af4c5ad106d4b760e8835f2b264b740b752df83a20d7c96f9592abbf1bd430286d70d9e17dc36e86b50c7e18ac29384d90ada0efc3ff87fb104e1ed43338649166e4a3c5cd55a396b6304c5ff80c32b4529d61af834914e957761af8349151d2b1e56382a9150957565fa8c1718064a9c5d34a8586be0d845424ac786be0d8456355ad868a0df2ad1cbf117fe) (q (ReplayFast.packedGroup 6 0x1ffca398b488d93309c14244b38186184c321806f0c0a1b3c1469123186628d498a855903ae1b245e68ba7070a22c42598c1702221cf43ee928b17e912ce5af806f0c0a28d4259828d016e57b436e8119248e30344d787fb136e15bc26d862b09a926de36b86cf0a4e14dc35a8377153926be2fb86dd0f6a4a3c1df862b09b122c60a78153153a306c1bb91c88d9317dc36e82a7146e2d3c5a086c905760d2426d84870f061e143b787bd261a10e4a998b848187184c54280c31162284c4f189f514061bdc32482bb069226bcb0c8666935f192437b882305f61db43b9828b2956068c19548b18186184c321806f135e27b44fe88b113ad26be0618a850c8601bc146923d135d12ee888828481872a14309806f0c0a17dc36e9123146a279c50b8a0713f230cc06186fd03b20aec1a484bb072e136c3c187850ede1ef498684392a662922309c9df136e0a3405b864306e60a1411c828703ee01bca6c95ed15062b1c187831311f6184c9234a8386e646a414349df936e1b3c32186d7051a0dcc35a8527016e01bca6c89df0c0a57b42fb86dd0966448c6198a35248e075c31596152baa2a0c2b784d916be1fec1df93a4936f26dc91d8a12936f26dc321806f2476579c4eb523b936e2a14146864300de53644d749b7851a190c03794d90c0a448c50b89f9186626dcb0994e6a3530c5c56351498dea503a888c1db184d0bd63bf87730f760bd2863c221050d26beb0c89ae958f0884111861d1805277e14381f7022e044c0dc95ed050a0d0411c82cf0b4e45aa037c06f218e190a091c9f7158e0db48d4406fa2960a344ef806f024648f48a589df00de307c8a491a92892053c1a9924d2221452615382b32bba2d34540814f249a2dea091cc1f03ae27dc091944906aa1a24a0e9111a79e302a613c6e50dc6178412591110122072a59cd4ab0f77068c197412383ae0a9c1598361169a1a24a0e8b7a80df454c14680b72bda1eec0918373050e0a140fb823900de18fc309c6d70dca1b8c3168341035e06ec0ae94af005a01ec918406f851a02dcaf691530f76048c1b9828504720a1c0fb916b0bc21b5c8a4821f26760d040dd815d005a01bc2e086130892110c8bb84288f771b5c37186dd03b605641b8934f03220d0411c8107020a4aa48b594f726a1048e4ef86dd1672048ca3792868247452c60f89f70246075c44183130f752ce68a58c1f13be27dc09181d7061e1eeeafd87ba82470a9c15983171502048cab149f796720acc61349df983e0a34a6889df11e648f44fb914b2476053c1a9924d055153d610b828293bf27dc60f914b06aa1a24a7a952513ee54ac34483550dea156436b85f70dba1dcc9cd86470c92277c4418119250e047c15c919f23860cbc26c8a11029652542248524aa571a241aa86f50ab217dc18c88830c924e6ca92c8352b12483aa7ac9f70d120d540ec941d0551534660f9153051a02dcaf686e50dae1b8c36e94d111e653d40ed815906e24d3c0c883410472041c082916b2552072ca7bc06501965034ad982cea9eb452c60f86f52c1e48ec29c836d2bf655b2a68c6cf22961bd48a9828d016e57b436b86dd06e61ad414382850a4e07dca6894d92c1e15c43ff882729ee53d4943811f25a953d68a58a8529e953de187831929eb199c3248882a9b30dcc99d933ea9a313ac154523ba47626d2a0ec4eb0a6a4c624fbc9f714094e36232846b17d147a68f4920ea67b13644985201a2ee153423d842e980748047b880d31e312dce0f581e704fd28661b68a18946b28d45b982a71805313e2308c4ea5bf1bd405595d2a59f17dc21c8437077e0fccac5524f80b608125b1c46b08ca2d8a91ec3770dae1b3c9a0523b81ba26aa4fbc9d513f9220e44189f691d721ec47582a7127145c606080bf16e12cf65d182a71679448eb0b8a52907b0db441e50c7a6f611d4ad9863e9ff71bac0ea8317273a36666cc935696d713e40a14b4385562de253fd3cf14fe302a59ccc27054e2e5253fc2a716f50aa65068a3f0552277253dcb6106aa2d12539cfbf211a0b7c80f4a5983b20ef24d9c5372ab123ce52c8a1891072d0c15996268f771bd48d49535184d1b26153950706922d3a25dca172b7e281a259c8f311050b1e8b8857283fb1bd43dd412389d62dea06ec2a9135102de05b81fd01ba0b1c30e86cf0dba503408b81df0246087409f858700564ee2163c0b701ba07f48a981238dba047caa3940d022e4a1c0ef821d2a5604fc02480ef2552042205bc1fd0dba037408f95470b7217dca0d861d0c02181409183d7016e5034943961d043a56f416384b309761b245f88be917da1bd4323923d2ba51b263648939218d1b2637a936d0ffe209c9c18931218d12ee47990c6896707541538395062e4c54b0b8b8516e62dac61983c10d92507425d9122858f13fcb0340b783fa1b7406e811f28361814091861d051a17dca0692872c3a0b1c2598317016d0b1e50b8a0913ae282c5098a0f0186117437a9586816f181436e95470bee12cc16381d9016e219c50f92470c8e45546b1834913fd0b1e52286472c1602e44d940b78c0a1b74aa38a7308ba02c405b886b058e491a539c4ff21a112ce51389e7146a294c52486fd2ac1037636780dd09b658740ef85890c3a506a06ed23b14fe07f404e85f70dba493c30e860501ba29cc18b83132bae) (ReplayFast.packedGroup 6 0x2d495681dd0ac22b6c26181b903760a347a989cd10a621547a794dc89874ab405c8c4d09fa130c0ee854f09f2282c56d8195068e28cc57a84db13892b6e26192ad0172313427e8a0b05662b6a57bc5d3142b166c31f44c3a55a02e462684fd14163004210847508b613e426d8af70985282e09c813725863d52261ca0b141228545078a170bf2191cb158663105a1f6c3de84c29803313427e8a56979b0e9c1d1842695b7313427c84fd09b602e405780b50a9e4ab40ee856114660ab415388d511a62b6c8b58f4f037606541a38d9895ef3d5c62684f9017202bc05a854f255a07742b08af717e63054580893b127a45ac1528f3d179a300423083c11eb2441c7f891270952105c89691330c56095424a8f6121053d6605c80af1eb23f847f584a5082e3fb47f9862b04aa12547d98f61969e49941244f59817202bc25384b12202440c20b862b2212125412a8b4f24ca092483d4afb8c56125257bc0b9255a2bd462684fd01722bdc9568b0295ef02e43798af7056222ec57d4f5781724ab44e44f55844e16fc2e94d278b36174a52bd2730c85291e2de85d29393272469382b3055a2c6a4e4c9c9141928ce37d86f7139f295c1568b30938b3d5c4e28f54939328fc15789c6938b313427c84fd017202bc05a92ad105a20bc3ed8787072e067c4e289cd14ae291c43f887d054a30f48b58f3d1465271662684f909fa02e405780b5055e214c42a89c9139e53748b58c3d1e7a27127abd4c5055e538a7aacf57055e27247aa89ce9eaf295c5238f55862e4d5a6ccc2b3055a07545918b31062e36641cb4f4f871e4d440e58f4f2ae92bde05e8c4d09fa02e405780b5255a07742b0828d1ea622e445d89c1160253748b580c11e7a2bda7a9d5c52b2e0a948b5838f053a072c7a7c20924853cf60ee85611e792bee62684f9017202bc05a81dd0ac23d3c45c8afb29ba45ac9c1882d0f7a48fc79e8af69e9f313427c80b9015e02d495681dd0ac2571415282b122d6283c9c1882d0f7a48fc5058f3d88ea03349a8930a9a4f2be4a8c8c0a989b153c0ee85850aa23096383864296072c0c8058c24988b167c2e9498189be260261ec64709ce53c257acc3d2a2a2bd261ecc3d2a2a270a61ec2b32a2a2c3245ec8bd117e00b2619c59b268d309e50e8c3b182f0acc5f5466d8bf219b25e6d5f125ea0f4ca4e83d50b32019c9a88249053d1eee3c1877f0ede1dcc3dd82f8978f02e40cc45cb8b96472a5d3c5cd23952e860ef84fd0e0e16225cfc0b920852e6e2dc93d896970e945a54329865257f254bc5370a522a5a019c03327c12e5e2d68d26970b17fc9474b818caa4e425bac5af27912dc6349926e96c71974aa84491823a12425a7c69b269928de1ba933e8a0b156c2824999933228dc62684dd18892d2e2e085aa8ef32a343bc4a37933213ac51b4999987230f42728c3492ff263c4cc848112fd2a36546827504be09c47a74a8d951a3d4c12d8f60951b09cc5464b4980c6525254acc09152a14b46034b47877614f45a0c7f30f1d2cf640c85f0967713b42738c74958f2ac41a68bd6951f09bc7b24a8d84c209d48064a8786c62c02541c1eb03ce0a0253ad435091129260e99474946f13846204a3589fe27e608c84d893bf0a4496349b7a2d6051a4d7c27324d123ae7aa83e11ead22c67ac82671f2209947ac47dd98a20c545d447b9aa6e04fa3bccf8120f2096481c436386c629b41a58a8e8d931b742e081212be1199e28189528c27192417b46018e6e05ba25dc40308a50d8e1b1834d15e112ce12c8f3c86530ca41a7836715190ca65f3834d1589030e119815906e20d0a05bc23306e60a02055c1df0d9e1b7427c961e80df0a340378601016e030caf980ab2402190a061c0ab051a4dcc32140ab80de180414680b72bda1b740558319022e4a1c06195f32bde008ca1340c381560c6436e9287058a18fa055c06f0c0a0a3405b95ed0c26030c25980ab11d62cf49238329291a030c0558b3d0c2601bc302864309660a3405b95ed11d6491c1948bc905762ffc18991710976304c08c8c090cce30643648a99039e1de2364c1db06ee1b223bcc35323861de48f64667ab56123454c92cf06a6040c3dc876b290912ee06180ab167a184c037860509660a3405b95ed11d6491c1948bc905762d6c5ff83130bee4c343b887bd251e0f045f84329862619242fb86dd054e075437b8b4b16e255fc1a4855f072e4d943c18b870ede209c9868b81091a199c26d91fc815712cc061861300de181405b828d09764e3414680b72bda01bc30980c3096612ec37a81d70c0a17dc36e80ab062623ec59b8b9b172e491c1948b9f02322e7427583bd0ff61ed43f3928f077e136423f848d174214a4adc4329851a02dc03784bb166e18145cd86f503ae17dc2729325173102ae14680b700de184c06184b30c8612ec19481192c36577c1a3837701562e5c5ce9531150d02ae37a81d701560ef2194d5eb0dea075c30285f7077a1ffc3fd87d70f6a1f741c480bf0652557c5cf43298dea075c1de87ff0ff6156430288b102220ca438c48b1a5be2fea194c76f0bee1924a558741065251cc5e347dda8e62d5a25dc1d70c0a0a9c18b8b632bda1b743ee81190976121ca83877f09b613ac3b995c109aa2cec5a39321248e12345bb44bb868e12ec53a47dd96ea1bd496083bd0692))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7422981c1089e136431581bb24d618f2229c45308b6521430684530976131422d8b4b08924c0c2a38642969713ec30644bb88b612ea229c45b0c1a329c652875708a613e45a54ca9a2ee005c2d54b4b8c12156c2ac8995169532961d38ca708b61834652849b098a00a44688456994b183427c855b0ab232a41c7807f278232941458b869953329c2ac855b132a116c08c934308ae0f3c30684c9074e155c37385e30b55329e3069449195a18ac316855b0aae156427c81192686420c1c6807f194e328c5dd82ef027232a2656c62b0aae04649a19083195e12a42538cad083232c2a24c60d08b6503e3ab860517351836306940f0dba572436e95c128922342a07c60d0aae116c3ab845727920f3ca2483a7281d51262ad855908b639e44ca460d88b61834a4253c9a10618ac31381c309a9183622d94490c561b74ae086090c1a4f242d554498dba512426a844928fd4f26302855929024f22a71c59b0b3e0f3ca5d54d982be00b2a68d49d008e53441f183ef19b1534674083e519c953162468655024152ee468845108ae103c0e091230b555276a4e8e6907ba3a02a4ec3e307d2395aa46d48d1cd20fac672548d87de0fa466a547f83720704a3f8524a90b100c3ab54738376112c292544989a613440e086dd08ad32465d08c908b031c0c2a68580a71b4e3461b540f880a16aa9e7c45108a61b740e084d8a793255443c846d13394c0e28e851f0dae4c0a946c16525194e962ad855918f54e662288757098a0f3c0dd93650a494e46ac58450a71b28ec2368c7ca6cb1a5c34d85aaa69b1d345ba53438dba112426c533f88da292a996c5bb0caa16aa98bc7010c414c561ee83eb1d12533467640038abe156c001530b8fea14fa96fc7070b0117762af855b010e177420052cf851217222f6c5d924e61d6c2f652c78ab615642a4854f188d4b062ed926880071e6c38787ad0f160fec00183b6a4cb157c2ad9264a5430234016528f8112023c3ab52738abe156c2ec83f8a4df1f8c2785265810a0fea930c16b0a7d490e2ad855d01ce121291ec3fb0f2e1fba91dc0f10059487e02c83c8892f145c24d84970caa4c6a900c5d907fd47be2d881f480a7014c8ba51dd84464b0c8e4c22102893d3e27d8f4ea3531be42b9517183b249828adc63911a1455e1c686530dcd45368a68212a247196426b511986764cb2318c63105993c167858f0507be3c0a888c5770c4118ce319862f0dcd442632a86e70c6613627f4cfe9223e129c88c5103a42e16f49a3806d23011f063e0878ea10718a431386e6a0f719ec8f846a58d0e14bc352432da6860cb2717c705236d15b637785350d124c5c2b64e2d9c5e38b40e5464d8c9e19342d54ff3863a210a7f6d339231235ba7f0c65329a93ece37c81d708de0ef27b0c09d0db633bc0c581890d693d4e0c9809d19dd3d3e32884d694ff124c2924a57809a45da154ca7f05511a3e2e286e6898752b42e944998a9e130c2b081dd255a3d642be849914ae3d3c2a887030d1e064c0ab815b037a2b6c9738411085a45dc31f80170b363d4a347c137025204e4347819703960ddc96193dc8d1f05f43474f538c4e45ea347c6b50d1e18fa7a7c54f1e9d3056189888297a74e645e94a5783ba153c7ac847514ad12660ee854f098606ec8ab8193093247bc23a80c7019649cc2158c15074e4aa40f38283297512662a784c30932024c7b04f4f83ba3d643214b6996d2487a24cc54f098607747ac9157093234661bb8642893315f406780670376153c24c84c322ae0dec68c81dd0a9e130c0c981071e9d34660ee854f270a130c0c98f59255a346479e84109a334f2c8b44499982a07742a784c30376064c8ab92ad06e2346456d8f531f6610449be869f29760d14954849900ce4e127d9c54f09863d860ee81bb0326041c8bb854f098610b27a9c1dd1eb23cf62cc85d2982b07742a784c30376064c08391570afa30541b895950bce3d3a60ad3bb1e9d15f60ee854f1eb2130c79e8105020e3d4c7b08f3d0afa04a427c81dd0a9e3d647a981eb0986158456d8f57182a3e4697a829d0c2257c22bec1dd0a9e3d647a981eb1e7a041c082857d09864ab42b085850aa21b3c7b08f91028e456c56d8147022a07ac4db92fb2a413e4614e8127293e08247ab4f6183d62b6c9294f598e0e13f42c24f5389863d4c14181e7255a527c2e982170b3621027abc107020a0e3c9298f589ea73d4c27e8f569eb3072c0ab92a89eaf3cf40838105255a0a349c7829b293e494a7a9cf3d020e0414261854f03ba16143678adb271e4a8279ecf3d03ba153c26181930afa47e427e92ad28353d3e8bb842c9e7b07742a784c3032615f40dd829d292e086c09f457d871e07742b0857d024a3cf40ab80c503953cf60ee854f0afa04dc2c286cf020e04142618adb1b334e3c016925300c20a722bec4c30a9e07740c981bb02b6055c2be91dd0b0a11d427e8d991e7a0a6c11b841118993cf6a4c8c4c9b3305640dd8d99051a0a6a2bec4c303ba153c0c981bb02ae056c0ac94970d9e0a7414d857d0432050a2bec6cf09f215f46cc92f5046e115c208842a853f07a414f4d99a4223136023842c982b01eca754bc586aa0d845e24bd397ee0d245e94c0189020f048964adb874e0e8c2164a33822e04fa505c47508a927160ea8d628987313427e80b9015e) (ReplayFast.packedGroup 6 0x360c5ba803b073f534c3a540e5a78e37ec111838f07164eec72c8e73137e34349eb839f05a6093403f81e319a632cc02b93390e4e1e5c386920101d203942808e63274235224dfc2d304f2360c9fe93ef1c650b4e1c58e73169e32fc6868bff15da0a9c1c782450b420e34121802305a637ec13689bf057626f2576ce73169e32fc686826d071a2b841c58aed071e09142d0824300460b4c5a04bff871e39cc5a78cbf1a1a09b41c68ac9071609142d0824300460b4c6fd82bb15952d3e7398ddf1a6a09541c6838f15920e2c56593c716830aec6fd4b39808a52bc0bf918e81cf039c7664ac78cf213fa073cac71ce2039c6d4822319d600dc5a085ad0f121e543928b4f00f12b1e0738a911b51039e59c80e7158e39c42b0856708424e4c75541ab8aca159c0d54b39958e39c407384210dc61b443104ac78b6201040738ac70ac2159c59c841708fa3a6430a8ecd0bb22ede2f793f310312ce659c85b1158e4f42073c0e719d62edc0238e70976f039c6758d2500762b1c2d881f50e961e4c1dd85610dbe159c2e38eb909423b0ca668bad8cf228d25cfd2f10f11039e692803b158e07840698b9f1d0e0e745db8e99010a2eb473880a5169e1c9c38680e72752359a5d6cac717592edea168ded096616bc7664b9f969e00ec56385650ace49546e88b9f1d3250b46f6828b13f12eb62d88b4127a12e7e04280d300762b1c052872d0e962dd47664b4f8aca159c02b805928812d062b2856707c206ac7434b398ace3aac1ee83eb1d0e53346754ac784ce3b32073c0e701ca385ca118eb893f716c41f693d093f3020c4fc858d0b16540c11749f983ea25e43a185910eb208ba4bcd3e703e91fa618982bb0c921a2437595290eda1dcc59c46b98a5e208235bc53123da4a04410450f8d721adc24084c10a1e1f563f487d48c1f0e3c30786e6881f074c931405188b601445d089fa835716f41e9416382c65362028c9f90aba15642af840f18c230bc5a089790992136ca7f80511562156c63386c5034206ac35e867918da198ca068823175a2ffc3b683151ffa52ac2a58347158e0ae4637816520a92d0620789f922ee2c46008921693f3157c2ac840f185e53442ac840f0abe157463089f909f618fa4fcc5590abe1574630862b0c4e27e24bcc40f291a5334a4e4051881e157c2ad855918ce1524028425f83b60502028c40f0abe156c2ac8c6704be295c0ad917700a225a212fc25f08b610ba4b4c1db0325097e207855f0ab2116c05c8b1112f2109c133825e8aaf393471a84b11a89097e2ae85590abe31844b3855b18ce25a45a780af016a45bc05c855704be1a7c9be848f18b22d040258da71b0a12c46964b41871602d405c80af173e06249299595269d097e2af85591622059c2ad92110096369c6c28d7304be35fc0c48d2d096200fc29f8b410fd525e62078e75262a15642af8c2e905f1c3c1e3444da6021a9a207c45b081e20bc22693050d5e1902382c7050e0218ea417cbb70ab2156c4bc882f062e3062417c55b0ab22edc623897919462edc207855b034215644178c25193520be3808c9f105e3062651c6c50d7a1992417d54f105d30962ad8559267d2ede207870312f21984226863a92f3103c226845b12f22e84381863a92f3103c36986cf0d96156c2ab8559230e3272226c40f089a1c0c61244bb8d4e4aacaff444d889a18ac20786cd0ab615742ac8c8f23fa103c33b8d270cee113e3808642889b18ac20786cf0d96116c201845128e61d5a207c45b089a113c5db840f0c5218ac31384bb279e4e94a3f9473281e135225dc44f089a156c2ac840318f5103e5db844f089a156422d8ca30976103c4bc88d108064e62207c45b176e328c25d844f089a155c2ac8979081d12ee1d483a7074a4e42207c8d129c652ec9b285ab081e1d5c0e384bb0dcd328e227844d27492f869b285ab081e148a5dbc44f0aba15642268c72889f113c226855b0aba5204638444f89f2113a55ed481186d113ea40844f089a156c2ab938d0c0a15349e489898ba218ea227c45b24e9113622d844f24ea11342a6844e8a970c54ae1444d889a198432144538c5218aca51444f889a1984321855b0ab215742278c8f08b6151c2ad85590aba323c34984032ad218ac981444d889e1b0c2ad8557034e068435e855d0ab2114c647898b1312521c2a58abd020611341a3958f192e1a4c8ad86390d662f84ab493cb081e328c5db4be18d26456c31c86b31db655a40de840f176f066c3734b4b86fa100c946444d88a6157422785590a962af408194870ab6323c2ab8b4b195635149e58bb724a21134077812f2286291466780d51a112ede2ad85590aba323c5db87cb1bee0aec5f08c9182ca1a7c1a0444d8ca6494408b862d2876059494691bd089a072a5a5c35f1825152e22784530ab215742ab855b191e262c4c4948703b6152c32086290ab21574229844f0ab64a8c647454b82b61a4c8ad8b7122d2152c20793cb033606540c986e723ea106c7b04453a902114a306c5bd1b75114e227855b0aba116c648444f889e156c2ac8453188e113c229855b0ab2292c23691851935114e22981b308b613e42c444bb8daa1334a39444f88a6071c2ab844f210607040dd845b080649ac22883a5079e190c27d86510dce135434d85151952109a227c45303821b7422784d709f6)) (q (ReplayFast.packedGroup 6 0x15244a489350d0e47fc1a388ad86aa0a14119890e914b077c7ac46a986b61aa22bec1cf0afa224221ac611086922664878687251a24d2437c9352016224235dc3c12516138c35d4435874a0e9c066845884af415443784350b4e095c4c4488b8b4e190243bc5a70c7521461d484e909da137c4d08d491315095e1d183a7084e116c38086b50d2a009c2d18851259a21dc274888b0492402c45288ad21f6570482b8257113122b61d283a91759229611192c3044248b212bc25704e2422a44cc8cd10aa22dc46481d728ed21de49c8877111702e456d4877923a169c2d183a30b3a0ea4467834b21ce43e47fe84a1095243ec09b8fdc90a3169c2d183a30b3a0e9c428842d017221ec46782ad1271214680583a3074e14a421680b910ee23341568934886b415443783a70752229c21a85350a5222b4a0388a4886b4154453886f10a211ac0eb84e9074a0e9c1d4856f0ff6222c89d8ea7226a44e48938435113222a63028450911721bc4459055114e21440eb84e908d615bc4008731005600641d283a9115244b425481091fe122a623b88990182229c23581d707460e9c1f0943901bd222e82a88a710de21440eb84e908d615bc3fd83a3074a0e9c1d4911b222e441c8878e6d086a11dc44c4435914e15641d283a707520f0421a88a11a4213ec44588a9146a1bd432486d50e82147428488a4a0ab1c2494a500b82b64c427fec3a3074a439c87683e11e59231643188bb0546237a437c89d15b624b443780b9055a23127f9c47708a13d96066915c9ec3116c2134f5da84e467c07b8eda9d9b1a1c91186eb26913b1618e92e89d87076c9a84ebf83b656a275cc4ef09d23032196c68906593ac66a4919f24a11f0637385191d4511c63e084709d5708cc1be82869d4718cc24d4e99a77610b2748c4ef062e541a743c37124ad39ce8c781928137058404d440f8a6e103a738c1d30a5a492a731c5e50676092a72cd4a72b4d395631586409c9b53e421d49b5936a0a9c5404e4781f64632719d04120a612a47d14d83823a360a710c62b0935385e31c85aa9c1b409413390d49bf752a49994df788de4972581c1db1eae050a4e7cb03139e402ca724ded8dae0a626f4d0bd01ae3db26efc6b30c81374601e83b69b5307ac03183a500864a826cfd4fd19a5360e32884d49a3b168468e4d7fa336417a6b9c60700dd359e143808d050135768cf91969a93046432884fb09a935160eb957c9a6b0d1c13194bc9a4b1974abc4d1d846e2102686c35505764c849b3930c99f7015c03c4ceb887a53fa667d26f0f3929d621e83d68a2718ac289849a8583081c14e42618ca63fca0bac14f06b605d2118c5a10c8107fe11290d0800f3b141308d9f0462391c0038d1d27fa37a40ff80e500fe108475182bf84b616bc14586192a81001e76282611b3e09cc01d800700fe0e2c1c78b750e861d2c3ac872d19a637a49dd8daf1d21001e76282311c8e0e2c0b38379049a0df4350807f057e09846cf85af058234749fe8de90516001a160c2611b3e16bc1c582311c8e059c1be82bf06f2093435085f3269a206215fc38b071e176c2ec8de927763a42130c1ff15220392118c2311aba0b749d78e0c846307fc0728231289e367a118c38b071a4c7c16d8e0c83ff3b141c5838d03fe4eb470641ff8386071c0da81bd03fe08c46cf91f5199e391a118c1ff013a0eac0f78cef14ea37a412d80410b5a0e2c16d8e4703120df435092c103e907fe53a8de90bb616b41cd807f1a3a00f413080830462059c6d881ff0e4d08c653a8de91a3a33ac6cf82db1c8e020c130803d0bb616b41cd807f19f607fe3ac8231291e078c16082bf0b2e07fc3864cfb8716203c9ed86a106f933ae68e803d14ea37a42d68cfb02ce33ac7238169285e3572675c26100fe0e2c1be86a127b633ac4074cfb84c201fc6d88cf38e4e33ae3ac8cd38516523a53aca751c8e070c0e381b5037a0b6c6cf8ccf84420b547164cafa7d233ba53ac38f07164eec1d593fd14ea32bc659c6b3085929d61c7838b27764ff453a8d5d0386071c0da81bd032641ec16c8e2c9963076498c4caf87160df253ace910db606f49fa85231d7e4e847588503094a29d2656c2bb211932ae96c928a995315949644ca78e1211ec310432b829e0caa652c04524751f3627786f908d2567a25bc571096e1f343fe432f8d7e0cba651c59b0c811fa61aa87e895ab090c0488ad498db117c2fc92a6984b173c2d54bff99f633ca5a7cf5d04ae3d9259ad0c121ae12a47e5429f83d60a7a4dfc54f29410bae18b836105d50b4e3298308845b4b440c840e580fe0e2c1c6838f05a603946ef8d35137e34349d78dfb045a09f47198323166a0bbc1108e20845b01fc5a78cd300ae4ebc6fd8e7301ca377c2ed8d3505a609346c185af006a07d43a187590e9e08b415d8200969f088c1128d83275e37ec16b8e20937f0394169809d0506088c4df4b41887a53324dfc0e51bbe39cc69a948f0ebe1cb49eb809d05a609346698cb31b6503964df8d0d01ca034c6698b41137e343407280d319a62d3c1c7838b27763964739807f16ea1d0c3a78797281635bc72a843129992d3e4df8d0d01ca0aac0698cd31ce626fc68682d3049a0e3c1c593bb1cb217645768b418446360a576c5af1cfe2dd2072c9bf1a1a0e3c1c593bb1cb20b4c1268e7301ca) (ReplayFast.packedGroup 6 0xf141e083f707ea24c42b28d2109b223ec32286d50dba05d408689450dea202c9b4868b0a12243c06f80a3014222ec007837310321cfc14385f1075a07bc2d940df87460ea406f83e11f09038e43182571292006401384510aa624b430a809d084602ec386824d1252249412b89490a9a24e439e8547126a156c2a9889102a2073c29385fb013e237c05f8389109a0e641d183a520aa1fec3fe88010f6a1c6439a8731087210dc0b880df078a0fdc071810100e2003c59e8f4288a324b412b89490bf6027c46f8863017e0e241d183a5074e0ea42be8adb1072109c49a809d1272116c23b855b03ae14a4494892508a22f34448856f02a251d43fd83470f6a1c64966843902160f0499e4451813e1d8212bc76504ae15c449c84511122149c29586a48ecb15c449c88630e7b116c2378465127a1c34494425788a2224404f87610ae224e4377886303ae15cc3fd892d0eca15c449c886303ae027c46f86ef0ab221bc1c483a3074e0ea42fd84290e8211dc32282571252249439e8945264a422a3b0c0b911891cf626d84dd2b8224c2386c3a5074e22a22b8c45109322242228c451039e218a228c4510f462514375886f0bf6027c46f838904ae15c449c870d101a1dd49bc82b9107e053c40883a707521cf444c8931022223ec3b089350a86147436a8319250d1d8604f88df07121e8c4a282570dd621bc2fd857112721c3441f8451029e204439e880911320c840b386a10a661d82404c57112722264498845106b61e8c4a29481126a14cc766892c8e1b156c2af8935290224a2228c5711272114449881190e191146456819f08a21e8c4a286eb0bf6027c46f838910de095c1d483a7121e4a3449a855b10121f5c61e8924915b21bc1d483a7121e4a3449a81510f4625143758257013e237c1c485fb0ab620fc2b8893910221cf444c8931299624b244cc10b0e19114604f88df0ae224e44948451127a0aac431486f874e0ea434488988ae317ec3d189450dd6095c04f88df07120e9c1d4855903a614e443785710ff6200c405939b113117ee04f88df074a0e9c2fb85fb0bfe24f47f9892890df2f344924811813e237c05f88628f471e8c49c81d30dde0e9c1d4892d10224a344878849829e0d6c34489a0902324b43d18939075224d4845853903a61bbc26e922325c215c23d1c7630ecb24f4431809f22a11d8e23d8ba088a30e941d3860508f21142386c3a5075213e426946e9874e0ea4489928d12a515f61d383a9280d14b6296853b0a7225ea296c89d0a6a229a163c23305090ad608c84d284af0e941d486490c8e23ec690893082eb455c32888fb1262137408891d10add027e2be861510c610d4494828907460e9c1d489891272075c232809f085a02744928257117602e444882b512921ba429c87fd0e6a05d215acbcd074e0ea435082b50a5a247215ac46503ae03042b788010e62037c38682b50be21d9440842578afa262449c83a70746027c4318435125224945e6842d013a009c00c83a9049a02ec0b3900b126a0b1c4a4892d04ae14a40c487631fd240143b4c4a9227d1d8e126846503ae030401385a3003215bc400873101be09ac133825500e23ff41ba91750492404a163d00b126a027421a892908ca075c06086ef0a561a1c16385d1128a1c34135941d12591c361d183a522660f8488f46e9a5764dc443746a5a01624d20a6c6850a49027e04f857d0ba2154c4a489891272218c0eb8435125211942a4893526e21ff440d86870dde24b44a2941d0d4a0d1c0a6842304d622b445d414d87460e9c21480b904d622ea04fc527086a24a4431857d131224e423281d71122027c8db92db0dd225244648572813f149c43184230ed2034c2be8989127224945e6886303ae10d44948465112241543ff87a30a4e108c3b480a1013e3a9c1268615018221341448399074a0ea42e882b5128a1d8c37a83f1246a0f14498870d1a42053447d8387021a2122845cd4912614156293856f179b13a44964769924a3a9c44888630afa262449c824d086a24a423281d70c2a030414483a7075217444a286f52a7e15cc3fe8735056a1da440c8bcd0be205d60ba890f251a4c9c49a4bcd87460e945e64ea7912210d449488630afa262449c846503ae030401383a300320e941d383a9117602ec05189250ba2251437a953f0ae61ff439a925f121e4a3449a947904d62f36aa58f8893131c2494c483988f62f322bec863107215f449e83a3074e262421685430a9e153449a8891129224b40a886871cdb0db437689a18206563a4c4c83910c615f449e82b1117610d449480c1013a02e44c4894926e6243c4488925086a24a449e892d293e053c1c2855f074a0ea41a9810302de1ccc3da8719247e042c49884f709a5262649e8863056222ec05c8891107202742be83a707521bb44c4890f251a24d40a885330d0e0db42264989912224f449688b786b6053c34486ed0a76113241cc93d10c610d449484671272075c45b8891131220e44a492bb11931ff439a853907460e9c1d488c9085120e649e86f9086a24a423383a3074e109c21485270a8e027449a892d02a2040c41c4989886a11f248ed4071269232604e8175121e4a3449a836d28f122de0eb893d056222ec21a892908ce0e8c1d380b9116e149c21648b781721be41d183a70ae61ff440d842d0aa6))) (q (q (ReplayFast.packedGroup 6 0xfdc0fa87430e9e0874835805b0b6e081417682ef0f9642b21d8c3a907624f8c82943b1874e0ec49f1904c8763009c2818257874e0ea44bb857d2622402c28e8985035e1b2c2c2852c804f415c1d1911b008216c41d2912f0042009c2d18225043a07d486d906d0e86016c2db89790e9e0a24843820504960bbc857833307ea43ea086c3b1068e095c2d3802b0b460e8c2ce83a7021a222c2a8837506ee2dc42a982d1119e2334007845105ae3d84a83410d8b4e190412b83b10042169c015802707460e9c359863f085a4ccc1b982d124a23fd408643b184ae0e8c1d890e528a61e3c40983a721e20e8c87285a70c821a84a5b90fc8a1742d409a8fda8763095c1d882e105ce142ca29878f102615bc44545718cf651ba2b7c02b00320e9c35081091fee52dc801450b80420e8c284d0c1026a3f921fbc02107520fda228c3a7075242bc856850321510ec612b8021074e11441d882e105ce433c09a8ff688a300841d482e105ce0fde86b81351ffd0ec612b83b10b4e154c32043b1a016199c01082e105ce436c09a900084af095c1fb9035074e41341d190410b4e41642ec88470d4218f433d83b087ef40d41d19041004200fc7d1813507630fd48134257929a078e01583a300320ea49138e330212063482b419d80560064a5841758b5a4162085c3a7075244dc2548ff6810f00ec4fc402180420e8c00c911d010e093413391752081021e01083a3074a3cd4043859d223a174c30a83a7221a17640859041042e419c0ba91050b4e00ac0ce86a10be2203c3a780df05da0bbc16790a2833b021c43b410b806a042a0bac0870746008479a83a7221a167486085d3044218548208035223a1764133810b8b5e2eda043c3a30042021c33d90c0810f0e8c0108087208200ac00c83f521ca042c7c391b5061e0512085c3a300423cd401a83a5220a01641d3910d04ca034c04280a50e521c7403940878746008479a83a7221a006411082172182419c1fa90e522ea47d412682771f0e447483f803101a633cc99c4021801e05d4043802107ee22fc7fa819d2069008604383a50042042c2d88ff507620ab476c94e91f15042e0ba8087074a3bcc8248f5b00b2034caf490588043021c01086e9068e05d41d383a907ee22fc7fa80b91de641348298867112a142c0854021810e00ac01080270032078c44a8257017222f41fbc2ad10cd095e04381e3112a0c840ba80270b46095c293900b12a60f147fa83b1049a093c1248f62878b0e9c1d4904d0a06414a12bc08703c622540ba825720ae3e4c1d8c2651fe9095e1a385530a9e257c4ab86891961078e190817504ae3bcc0438ff5049a078a12bc14f068e021c085886683c705d4043802b0042009c2d18019117a0924808410b810e07440ba810b074e0ab415980db01a63fd44ad904d20b2413c23d85d9108e255c37791ce82eb021c00c917502ea06760ce800f11c2559c1b0834912be4b4c489419d810e219a0bac08710ce05d47958037074e43c400c9175049a021c06d80d321ea3df413c90fd20ee16b42ec8789108e1e2c05c84230f2e225487d85331b6d05d600c9175049a05d404383a723ea09dc0ce825701a63e3c7b18f950bb216b40f1878884af3cfc76c8eff1e8e176401e85ad076e078e3c5878f0eb2204c6e78148833b021c0ce8ed91dfe3d1c01e93c50b5a51120cec03700b201dc38f872b2bd23e549e2908882eb0e9479d8037010e44c400c9175049a0e941d391210b4e17649df8846810f021c1f083a50746095c11090cb07ea43ac10b9069033a0e9401b801922ea09348fa82771f1642040698d9e810f095c0ba83a507460e9c79d8f3f010e0ec401e8ed90442085c78e8ef901be1d4c3ae881303c60f148fa8f0505aa3caa0f1c3a50746006430a81e303390fd61c8800e810f095c10b83a71e7e0e9479d825702ea0e8c00c8ef901be1d4c40980870c2a06742d681e38bb217bc1269174810f0e9479d8ef901be1d4c3ae875500b6078c1d38f3f07523d141d183990032088478e9175078a3c1407482d50e2a3cac04382771dfd0f1600c9175049a0e9c79f85a700560b4419091f71dfe08cc8a9425782ea0e941d18eef0216095c1e283e11df2037c3a7874323de099c0ce43c584ae0f1433d8226878b0e941d3912107463bbc2d8810b0b3a174c30a819d04ce176473f91ee84af086c1d183a51dde16c408583a7078a0f8489090cb05ca0b5c1708fef214e43aca1e83330642095c84043c587460e9477785b102160e9c79f8f1d05ca0b5c1708ee51e0a3caca1e833306423bfc12bc24f23c607d20bac0210b3a0bb412b81750426086c04f83111e3905d62d382ed00560b3c0ba42578b4e0bb401582cf04ae05d69da817484af0e941f082ed00421674109821b2b96027a0bac3a502ea0f8485390cb05de41a20bac3a3074a3c1478e82ef1df104361d185a7005623fc16790a305be0aec7f2810d122505c63839296821b169c01580190c8228dc084410b806e010477941018b5a1e22071d1ab0771037e2db924e817f502c9f5945281430c5c0fe400f813e454c04f88df10c602fc12b8949071221341cc83a3074a0e9c1d486150e0217ec49684510a4e154c2a3854d112224d449c81cf02a2156c39e80e3085211dc4948925179a41543ff87fb1002200c3da87190e6210e421b810b0786) (ReplayFast.packedGroup 6 0x51f22a8c1e703d6094caf688cb11ae22cc46183078c960c1a296c9711326246444f898d130e1a1c1ad86ed029e073c4d0450b8dba56da228c589084616a401481e70b4a167c0f5854304a657b424d81212ad6214c45988c31182231c26f948a87ef093caf043f5a41a40e2197c1e703d61de20b7c16f115e2374156885682df079c0f582812bda0fdc47a809d07ea221c28488db029e0d1c46e81d1065e1e1439b850b02dd0cbe228832f068e23741fa888703a257fc2e888f087ef0fd435083f6898317446b943f791ea221c1be84c1004e239a1fac32f07ea4ab447443f587fe0fd41bb88f50a6a238a1fac3f511b60ffc1a3837711ea215c34488dd0de20754a0b83f68a17040c471450983da07ac1b98fa4898323740e883f70f02206c1fec36707f9114646e81e9062e0c44478826111b110d605c95ec87ff02e45b943fd8a66078a1fbc8dd06c207b40f487f9061e0c4492288d887eb07b40f5837101510cbe47688dd0566215a17cc32f05f1009e0b28026878b1bd4a1243a9898a4bd21d3c341067a1794a2c43a39e820e9c1d183e907be3ce21d3c3a31e620f8c79943a387ce0fbc1f69100833b14c429d8537193d00ae0e981d1039e284a013c1ed03d61a7c1a2402183a2073c4304019801e070406380cb028e32940a1400f80324cc400740198032009c33c819c801f0fdc010800f074606741d4890910fe352427e898f133e1aec1d3915280430f140ce400f8746169c01582cf033a0064010800f063e42521d3c43512d90e9613d9118874706742e883a3033a087413043a3833a494418e83a5075234842d3802b074e256c1d1897f251a0b421d1c00f07460e941d490c9217e0f8478d43958c9607fa1c9c1df0a9a3d62007c00f033a0e4c2e8819d0032130412684fd004d0e4e2288435072a0e4c1fa819d07520fdc9c983fd0a1225b46a48fe107fd0ff621a83f52726067400c83a910d621ec43f8d491fc2559443983fd10b913062608855055e21fa260c509055a2352228c19d0ba223ba1ffc0191212267c655898e87fb4b8c94543f78ba206721fac19d10ce14241e2c5d112b50f0e329830a858f02e416341a38982068c8f943af81b620da183c1ff0faa1ae20ffc4812aed06762d3863e82e3076c0c840a183b20282086c361062e121a04fc5ff2649006626d819d021a136c00c81ff02e225ec183809e87331c1c2c241ff83fe027a086c10d013d0c1e26f895684af0c449ce41ff83fe2574270894c83ff139c4c041f383b606440bac1b90285043627184dd1299027e086898b12e6253c2768991174211ec4c7887305660aac04f410d92e613a44a7401983e6006408688a112e6153c183410d803204342d3864102ea13742a9889c82eb154c453410d8a9e227426f8894813f027c472401980321534445401982ce07cc086802b00320ea41cc83af03fe05d412b84a102123f621d7c35f001d0e664b9830790a2253a12bc3a30752081625184af21c507fe1d183a50752438c25c90de83e7136c0ce41f183a205440b941e38d0e1bc4353419d874a0ea415a417592f6138c4a6410d8b4e377a052c0410b620432010c1750b4e029416d82df004207c40ce86b303c63f2a0f8c0a505be009c0f981f102ea07fc1d783a3074e0ea486090d7219e436c8af810c83ff0e8c1d383a91fca3fdc7ff90010a06129412b40218a160082086d207287d02960ba82b9014a0084813810d206a04d480e410d814a05d4813810d0b4e1acc0f1c67b0c79043605281e30752414c1d3904d074604348204175814a0e8c1d383a905aa0b6416b90351f464104826905303c60674086d057078a50fca1a90588217194c18340a982b20cf2013c027014b088c0104027821a009c10280a9014a042c0ba9199044a0082085c021074a0f74085417583fe0082052c0a9004202941129026814b02a401083a7014a089486740a5810a08140ba803d0b4e47bc3a1874b0e9e1cb405293b5004202a410e905f07ee502a0bac0a900420e94085c225219502a61fa810b015215bc2c7810b040a009c02081f50e961e4c44586a107fa1acc87e410b840a009c1d3904d21e216c402081f50e961e4c1dd819d021502a61fa820508a2222c1e180a90aa241640ba852c8153081401e839903c216c40fa87430e961e5c2cb872d0f2602a21e1c205004e04341ff85b100820f0a1ffc3a520923d6c1ee8423209d0f0e3508205004e04341e194b7233a0ff21e1c3a522620f741e143fd840a52dc1dd881927e615421e1d13d08463e52054c205004e149c08683a50752021405480a507fe0ff40e7846101a205441e185fd087244ac3db93d525ad15be1028027021a0e9482483dd209e05d42a884231eb614b482c455183c640d2296c03d077650443ca872f26721426159800e88a3176482c82050b1a01040fa874710260b9410280271116154c2b743f7854e003a1d8c55d0ab6122a102c3a32082008410282d705be14221d7c135004108161d190a30746009c1028fe52082169c01582cf075e51bc172831d21810ebe1d19041004e1acc17390e4840b169c015801929ae1902013c3a3074e0ea40138205221a4454820850304ae0ea41d191150042129c7f2813522be0ebc16b90a2875f4cec3e585d11fc2454a102c10d0042009c1d183a507520ec491384a509620eb41d7912b1ffe)) (q (ReplayFast.packedGroup 6 0x385a420c00f262520fe0078d1c9073003c6524837801e3092408c00f17c1203600793649017003c9964163801e058a116c00f045920260078d989003003c96847d5801e2e9a2e5c00f0b951936007864c8fa7003c7ab47cd801e4a423dbc00f22b51e8e00789b68eeb003c96a4765801e23423b0c00f25f51d7600793868ea7003c954473f801e471239ec00f24111ce600792ea8e6b003c9234731801e210238cc00f23c1066e007819a8e2b003c8e5470d801e45ea374c00f22d91b2e007916a8d73003c8b7402d801e00b22d5c00f0b550be63c1877f0ede1dcc17c46b7801e0e3ca5491d326651aa630c94108d4b09941338f888d1707b40f4924511f1199e29a86a68b131b342c440a9815210a2052c4a5014917f62cd94c48157077c05545fb8dfa29622fbc607058116ce0af8a7e8b4f4ea491743a5811a0e922d2c0511aa9168e0288e5e8b3b014466f458780a23aa22bec0511b8915be0288e088aa301446f3452d80a23652290c0511a2d143e0288eac8a170144745450580a23a7a25ec0511cf5118e0288ea48873003c144815324a510de0e9924a87ff14ccac840ab81561f4a1b7c3172c15027e271809e865f1bacaa44327870e4cda14fc6f526b508ae37b95ba815310bc2a48410804b07ac0f3802502a602a414f822b06dd0c960a98325054e0aac49d4325ac52054a054c1ed03d602a47d2815310be2a0c15188b4804b00941a4802503da07ac0548fa502a60a9c42f4025804a07b40f580a91f4a24341a883ff11710bce1538152804b2a0c01282f304a2093c19242f390a6054c150c2a711710096012829f82a62a0c19388b8804b09340f581e7004a005c05d8a8d065e079c0f58a8f202906b60a982a105462182054c1eb01520bcc0f381e9035a02a417981e703d60a7c1b7d5e120190a7e1458152815310dc179824d03da07ac1b2836f053e02a4447443785e6054c150894686970d241888cac85e72a0c1798153064f0a9c429432582a6079c0f481eb201a0a2c80342f382a60bcc2e8893b05562182190c1ed03d20c1e18d810a85e716a431e42f180a239020ffc03d1b6106b682d900704b6418a0b7c1191e9d054e0b781ad02a607fc231847c83ff05bc17981ff060e0c94232846310f907fe179816f03fe07b40f481eb271e46e414b86dd0bee1b5c43e80bd03762c4c1a286f910c20bc4157885285e321840ec885f10b6156419082f1064e221418891710a6a21b2193c377109e0c448b8853710d90bc61c381ed03d207ac84c907505e24182190c34707fe0d2a0ffc16f03fe4e3c36e8b1311f205bc9c781e903d646e40ff82f3127607b436b829703760d144868321064e0c3c18f89410f9a248a193c1eb03d20a5c0e0938f0dae1b8c36791b9035a0e3c0f38227299a248c26186bb1e9e24ba190c1ad124d07fe179816f064e0acc19081e703d60c942318437068e0a040ff44378182075c0d681e703d207ac9c782970dba17dc36b81bb03822c4c4838437061e0c5411389a3299a3d3c4ac86bb131910de37e8383090e45c4a8387850a4e136c3de8439086e0efc1f984d70a4626344cb864b02221412193c16f056607b40f481eb271e46e414b86d72bb2247a192c1ad03d207ac8dc896a85e7054c0b78463133a21e4159893685e30c9419382f105e646fa231c1e903d646e2228c4eb2ae10c1e0a9816f035a1144183887888a3054c0b781ad08de119c4b34359a036409416c8f9e8697218442f834d109d0c1e2318868853f22e44a38359121907fe469893b0696247a0d6c0cd0c220a7a0a9c49902de4e3c0f581e9052e06cc0dd86d70d9e4c3c2d48029004a16940a984110a8614842c284f92435054e0b7938f03d24c3c0f591b9052e02f40d986dd162607040dd86d70d9e16a4014801f02a6161429184db0936142c0d6886910fa216c4388c6d10c906b60b7938f0d9e07ac0f482970366054c2c3801f261e1b5c0dd94bf0b0a136c29180bd0dba2c4c0f683450bee06b42ae8307039e07fc4808961122a25941c3864b0222053c298868d0a1e46fa0ffc5a90052126c0ff8905120623f42988c0083ff522c3258951129624440ff8531070b1f544104307912e2224a458892835b05bc9c781e9261e07ac14b81530dae06ec00f81c10b5200a4291849b0a1605bc0f481eb23722634159892e82a705bc9c781e9261e07ac8dc8297017a06cc36e8b1303da06ec36b834503821b3c2fb85a90052007c0f38025002e149c22884db0aee49c42a1849b0a1615442b7852d013a02ec140834702a625c44c98919113e15f44c6415382de4e3c0f481eb23720a5c36e8b1303da06ec36b83450bee054c48d84bd1119054e2af816f271e07a40f591b9052e02f436e8b130bee0e140a988ab134a242c4cd81cf029e06b432581110d1a185c8df4153870a157c0b7938f0dba2c4c0f581e9052e02f42fb91b90d120c1c4ba897d1136240c0a986ed039e4c1a183c16f271e1b7458981e903d646e418388a3132e15f60e788b6860f208418381530fda222439c93888adf221442d885f10ea21b418388708aa325bc480896112c6245418389648a5b14b42a88889111a228c44d8307115515462a8891b097b23dc48b891f12420e1c32586ed299506b60e781ad13061adc4cd41ad829e0e140e7855f0d121bb4354883b106a1ef40d68741097a) (q (ReplayFast.packedGroup 6 0x2664277831d89ce31ca186c09f086a062412692c30a4e094ca1693a908590bae33c9248813f0c34175809f0a4e06dc0df8193016a02e442985c71ab612c48bb8e66861b027c17584350ac21b7c9b7830d06ee214c57f845d1c560c4418b8ae7063a2cb222ec5610aca2c8422e867b1659117627085fe861b4dbc175830d0a5e027c2d4845d1c5614242ffc1391d6914262b28561192e138433d8ca088bb158461186df06220c5c5df8ca1063b53542e88c1e861b027c17584350a4e15840db81bf0dbe158c59280b926460ddc0c98c19061a0c445dd94d5170e0a9c525430da6de190c186849f0cf638aa186c1c9038a06dc0df830d0cf238b2186c5630ac22f8c18e8139263e2eec15d8e10813f0bac21a85630a6a14a4186809f183a0ddc57e430d8aca158c6498377163d027e17584dd0a5210d41a3830d06ee158c2b38b0f013e44a4584409f8ac6159c58786fd03b21b7c1888ae529aa2b5c04f8b08861b0bac26e85290a6a10d41a385630a12541c18784d1061a0c445de430d8ac61b8c36f92f7054e2e2a175c4350a4e15842b281b70ac60bac63d8b1718e24c8c1bb8bd9180e32040ec9397061a2eba1c4c1d909ca191c428430d8ac2158c63d856518e2159c62b86df281a1bf40ec820716ee027c61b42eb886a0d1c29385610aca06dc36f82eb061a117458e8c7926462f7c607868d03b21bf41c48bb50bfe0c5c64694d510bf174415445ff981e159463c86fd0d1a07641c48bb5038a1b7c243877f0ee6470c15c885b061111762b0843505d60c341a381c90aca0dd41bb8aef162a2be434681d90dfa0e2457189c705660a9c58d85f715a50c3658c8377190d0bae21a83470a4e15842b281b7037e14ac58c8c7301724c8c0c98bdb181203fc22e8d0d17620bac10d85fe85d707142b086df061a0ae48e187770ed60bac1308c8490b719ec32145ff8aca1584639856718b2071436f830b03f630e41e0945a88bb158436f8311176253545bc82a7147910d629381b7037e158c0cb80b908ba10d42ff868b109f2c742958b168d1714d42948b288bff06fc29381b7032e065422e85ff086a507c345884f0a6a14a42b1835d1839213e0df8527036e065c0ca845d0bfe10d4a0f868b109e14ac1ae8c0e909f158c1b58c808d174dbc2b185671c8a390c21084171c6e38fc72984a50a0650d462b84891bf203bc3e58643063a30dca1883c11c7510d62ff81bf0a4e06dc0cb80b90ac2158c3458853109e390c21084171c6e10d471f48538ac215942b18b21164a120458c484f88ba1a2c1b585a88d1717fc22e8527036e06fc0ca936f032e02e42b08e451d42213c20b8ebd0d462cbc13892c31b3917fe22e8527036e06fc0ca936f032e02e42b085090bfe3914427868b16320dac643484f8ac2158c592836b193d1a2e2b085670a5e31bc6278a548bff117428485610aca158c2b385ff18ce512c63045ff88ba14242b085ff147a118461c45ff8a1216a42b085630ace14bc51745a98ac215942b18c97193e120464345098ace1424294852b18ba119452145098ac6159c268846528a9134651d8535149d117629386d90da21ad221ac503094a31ea1c4c64b06220aec3dd8396864b38fc702818905be354a190cd910a06367217ac26d0c3502966d18e6b1c223ad40528e9485e70a0c1298b18854316e4a2f83d6835b09ec0c3867e823b4cec13087ca8043134408e84d2803f0c9400f8025068e181417981ad0ba20084440845b10ca3a4443041ad8ba2054c15382f303ae007c30281e703d2008422d81ad044e0c3c15042f3803e0bcc0a9838910f10bce23c8026854325040fe81ed03d2248c4978ef11a4a192447c41ad844a1a2c430894112460c4c32481d71de102862998866804f1c248c140218b524c5c31e401f803e0084013892308c2249a013c2f30043008421a81ac8043213c01082a1110a21843788025068e028401388750d0e05444d0886c8543007c43482a110f2117443242a1a282007a050c37d0049007e0a9887f01420bd400f82a106420e26153893686430c84179890d004e14244999327128d0c860a982a7111d0a86150801e85eb028443f8153003e0a9c4478937029e007c1928153054e00941a385d112824934495401f814221fc012834702a6007c2cf884f10d221e40e988610dfa0f5c4328e91013e22040b78870835b06b442942a182a60a8c15040a1864a21fc0128153035a02841538927117224dc2af85ff06e20ddc48689470d121bbc17a88f90fd217444a042f582a60e240f681e91a4a0c84497894109ca191c8eb8d44814306b401281ed03d221e4430885306e20ddc42f88850d120bd442d8d25064221c4050888085eb00941a3815306220aec17a848690ff0c9493b887e89831304653487f8b521d8c31e487d837a06d47a9406b80d6524243dc739032521de04c85e7048d21ce0ed819490df076c91881908197032c016486b83ae5072433c15123e6464ca9c486388aa53fa42ec2671fe90e7e13280d3006a0e7c5ba48578c564ed2268c4d1263a195416747458b5e1d1217dc6f704560c5432482fa8d9f1b4436781fb00fe072c8a781170d9652a41094855a6fa1074946481f8b56207c2e9479f8f3e037a347c5bf03d219d48c390830bca16aa2e0c5c10d1d0e161c2839490a30c5ca89939c801f003c581484d801e) (ReplayFast.packedGroup 6 0x1d49a8456180ea1cfa284c07526a5141e03a87388a0701d4962405f80ea017a14ac0750529139603a904289c301d42e144dd80ea19ca25cc0750e31127603a918688cb01d48e0445d80ea464221ac0750ce10ed603a917e874301d438640eb80ea03aa190c0750dcd072e03a81ca861b076ca4b814285d718bcb00427186ce45c20e4d1af234d07162718c76835716dc2cb411d82a239c2073c3ed0769027e1398ff480eb047403a80e720f6027a08ec09f023a19ec0e281ab267651b409a8d3c823b027c0d5811d0392331a08ec1c5013e06ac33d811d267635da08ec321013e19ec2e381ab061a0e8407f933b023a382c70d827105d50e869d38321813e19ec0d5843526760b9c70881391a790c3604f867b035610d499d82e71bfe4ea469e42eb89420fb494e41e5806a33ea0e4c62d27690716110809e837f020c0f28057074106de06989ba813f07140db809f05d6050a04fc09f035637cc0e281b70dbe1f2c185933b0cf236fa0d5c09f038a06dc0df82dd05b606ac6bd822305d6051a0d5c67b2492088433d8d2f1b4604d465e85610aca06ac4cc83e71b1506fe15c809f038a06dc19080ff037e387ca36821f0cfa05020dfc32105be027c0e481c5036e06fc22e8d7b0b8e38ac1758e2d09460c3410b8db4861b027c1118ccd0b8e38ac0d58e2707ce0c3222ec321044a01d40738d5728c50c8604f807501ce0474190907b1a810e869768cd2864301d4a2380e6823b351c04f8e1f0272392c1108d81026a394c66885af04ce00d40fa874b04361c8c6dc805700f20f9c0d58e3a813f06dc18783a10446071409f830f0742088c03a80e70db207142b08565037e1b7c2b18217288e0c2c08e834108ba0b541c88cc7013e34040698a0d13da27f45088a13141e13741c2409f8446085c03a80e7023a331c961824d0ac2158c212818b277209e46ff8e1b0aaa00746ec80370bb61a842118321108e027c701445d842e01d4073811d03921b8c14e830f0dbe071418594470da2088c6dc8df905de11742118621110511766688d0b1106034c2e88a84886b01d407391f10c7e18b46fc43a185d60c3c36f81c507420c2c0db8dbe87430c3c0e281b70742050a1edc62d0c810f2e022810887430c3c03a80e70f96511ca2b8d7705aa36021cac223027d0c862b2856707a90c3625c80a51ba60e82179c287050608ec1be429f8ad6288a12dc49d0821027e04f8e6107c23382052c4b90795027e1ee83e519ad01d617585630ac20a7c04f8a95014a0a7c03a85d1036e1b8c0e481c5028e087414e82a8814b18fc03a829f04b607240e281b7037e18e4052831708ba38b2052c29f013e15842b18ab880eb0e5412d85270dc61b640e486d10cf6086c14e863f0b421ad405282eb00e90296293942d086a09ec2164075861e0884112821b0cf64cec31f85a10ac6158414f809f152a01d40e281b702821b6412d86d10a4e1ad42cd83950b8e15940df8567068a0de41268283016228e4a28914303aa007418683db0642029473385031cb902964fd8ff507be336a03ac6d904b61b4429386b5068e0e5414f85c70ac2339c7358dcd1b46029402b85b1285a514403a950705e510d6293942d28b210b21cac1c5036e169c9d4804702810c9611f8378861b158c2b38c570aca31c42b08c7b0c7e31fc2cd85a109ca07f434084111d0610cc74a429f8ac2159414f84a7093e0c3456393a91ac10c3614f84a5093e0bac735429f8b8e0a7c73384ab05d63ad214fc5c7053e4ea46ad429f8b8e169ca33425b813e0a7c12d8aba853f15842b1819d053e14a42978ac4853f158c2b0819d158214d455f425b813e15842b1825b15662ad212dc5610ac614e42998c7a813f0a7c2708527037e06dc18681930b8e027c25384b11d1e106c733409f8a4e06fc0db830d032610d42e384e1013e159c12d83250b520e5442982671d7a105c7578a0d08ca2fe21cac527037e06dc1868193086a47d4192829f1b22514420b85a11b2e18fc2b586791b450c9604f85610bfd096e29381bf036e0c340c9843523ea0a7c04f824d068e1a8411894511b223a7412d8de52a220c9214fc09f053e141c1ca85a88a0f138429381bf036e0c340c98435094e171c8fa8d9c872b0a7c1f98527037e06dc1868193086a171c8fa8320853f027c2b085630a0e0a7c29a852f14960ab460c429f89c2141c25684a7013e10d42b0829f10c2308c1a381c50ac2159436f856306ea2f2460c8c1305ca0b7c8e187770fae0e542848ba290c312b425381c50ac2159436f8563055a2954522837505ca280c92c89f50a130c6418491df1c550a7e2708507095a10d41a385610ac6159c294829f05ca28445179506853f14a404f85630ace0a7c1568bfc853f027c23282ad0a52138425385650ac60b94608829f18360c7c4304507813e16a428484e1013e10d42b085030a0e17fc42985650ace30145fc8a0d05ca0b7c0eb80c108ca0c9c0fe8b9d181a0c6c430c5c71c55214e1a382e505be121c3bf877323860ab452183751401142604f85610a1217fe51e82ad1811142604f85630a561422270c527037e06dc1868193013e10d427085c71ab647d469785ff1aa6140c2d445ffa85a34dc12d8d6c8b53158c284ca3b055a301a270c527037e06dc1868193016a15942b184e115f6356a270c4a522ee353222ec5610aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98c05f805f10c609ac775903107d60f9481580fb2059218e77a905107d60f94822904b01f7106c07d44718b5a11c43c4456184c602fc02f95150ac209ac775903107d60f9481588632059158677a905107d622da0cac1bb03660652219c0bf20b209ac81a42ff8bce104417f851b0bce484417f95bd06810fd605f887307e90ebe05f8fa704d63e6a1b2c08d0ac24bf217fc08d0bce484442a841084c702fca5e41e594520d9450440fb88aa440a05fc26704c6093c83c82651f02017c12680bf03ca0bfc8748421008e43dc07d8f2e85ff418c98782ff1e5e0f841f583ed21de43dc87e85bd07ae440c265934700224a7c23e867f0afe158a17fc289299a43bca0583dd07be1d5487b90fd0f26108c09b93ed21fe12c47ef41e5811a0e3c012828f05221adc79781e521d2108407d90f683cb16fc04683e107da43bc87e84cb09ca22f205fc26704c6093c83c82651f02017c144824d05fe4c3c83183af084243a405f8f2f15ea440c877940b0eaa1c8c0f243afa61e43dc1d790e9008e106c79790f301b62bd450d910308650ebe831930f051216c405f8f2f00ae0eba05fd4cd017e43ba17fc38f051e023417f8561117b3f7c172821b216d10ce21990ee9177108c1d348638836218a35bc04300c3018499981db0d6d158604684e5030601a42b042ff81764bf400a8fdf05ca0b7c85b82ff213922e65f582ad143922b60ed879885930b242d543a7808606cc21c81050329095632684b884a3010c99986cb0da10906146829c80bf095413583a700be52f41268251202a51641128ef5011a090c45695b1048222de52b9044848316641f083eb07da412c828824120b109561d3805f297a093481c8255201a51641128eeb011a090c45695b1116e295c81548b78b320f841f583ed205a40c481a82418c3e090423248ad874e017c12694bd116e094413590151b5622b245bc3a7297a017c1268d7d2072095480688adaa7a51642cc85e509ba174a341c5bd0d0521ce128826b20290fde817843320590e9e1328267049e098c02f824d20f2393c7c0953d28b202342cc85e5048613742e982251e5e56c42cc80fb21ee108430f90e908ca0fb41f090fd21de0906264847707a503ee1f58a5721d1017e12683f700be03ec11383a7297a023412194591dd65574ad882412062108430f902b08ca0fb41f0903510e640b2120c3eb07ca40ac120902c874f099c1328f811e5e0934046824328b25574ad883a721ee108430f90e908ca0fb41f090fd21de21ce26492f4874f0fac1f290e921de0906026806d048103ee12683f700be22dcaae95b111765164046859904864ccc0ac80fb0842108c23b902b298240b41ef9035026e21ca07dc24d07ee22ec0468243266605641d380432aba22e42e888b700be22b40129031061622f403d813703b600b47cd819501f62a142129033055a0a8c81584a916a922f6ad888b700be40d41f48047205522eea5e88b7849a0fdc02f88ad04ce5574ad888b728b2166445e842108ee43a4a6090ef07be43f409b88ba917b099c87b88bd21de011c1ee90e8917b0934046933304ce0094031875311770b947ef48b98086018412048b780be54b2120d459011a1664120824287ef017c1fa83f700bf098c128826b00be4052270c4e1042522d609d812b03950906012802d0426057416183a680bf093469a808d28b2090c45a826b04c636ac45688b72666010c0ac83a703b6093412181590722009402f8241005a03bc54281950546154ca6148b7849a34d4046824328b2166413582631b5622b40128227116e22e405d86cb02b248840328752917300440248a33042522de1268d35011a09ac1318dab036206cc27282e31f4d22d62e882a4915b22b4131826b205122ce40081ca915f03bc01648ada03e099c85b444d82a21a1c22643c3a84e0b3408d83c29157007c05d88a98d96468a453c9ef144e0c5450442418586090401648a385325572450c80d0a390c2e00f86e90616226c36686dd0c41227e08980fc913b2bb415589789137045c1e14899a29658242738b6887870f0c18585bb0ba5225e1418339050d1b6e36d8522912b099406b88938076502444748918d72134a447c03b26710486328812082f317640bc4093812e024c2cb488d8bc61042445c80d0a45222644482e505ae3ee2444cfc705be424a443c2df05ca4252442c16102ba00b2440c3eb10b921fe0188db290f73cac1f090ea90f311a42fd487583664a6a438c38d022e072a19fd4b9067d21b618d92b090d30c7c27e81df022e36fc13045fd87a617f4a154867a46610a2432c4ab09e1218638185450b09145e26685150a2e214e190806b297d211e381854d0b09207e29d920e8fa7077c08c8b6a80cb01a403281ca8f83169c0bd81ca812b02540e54777863e051239fc63b00ea189c314861d0e73187c19040759a4e18ea035c07500d51a3e03a868e8b8301d42e0471980ea21ea386c075103d18c603a86308d6f01d435b46e780ea3962371c0751ce51b7e03a87c08db301d475146d180ea3b0a007c075001d17d603a85f48d0301d476b467d80ea2b52307c0750c1d19ce03a8b388ce301d488444c380ea130a319c0750fa518be03a94a68bff01d431945c780ea420a2e1c075229916a603a91568b4f01d4a57459780ea463a2b3c0752959159603a91b08ac7) (ReplayFast.packedGroup 6 0x22d40238cee867f17a42d54339a30a2c441fa4181867e11ec19c8433067e10842e894e12b620274126828d005e22f42779011030201fc67781fb033f04e4113418189de187c22d85cd003e0d1c2708187031206044778875061e0c64a83819f0daa1f54470419f8dea13bc1908645127e3bc433589ed033e208c3b694ab05720aec1a289fc89c3187c2e6801f082e0dfc2f485c70b550dfe2e686d50faa11941bf4339867e11ec19f861f049a17441468cbf005e4edc19c837510e50ce62e895b1067e187c126828d197e00bc1d28321276e0ce421984210cfe461400894a5242e2364340822709c2112e32e84fe867f1744a7095b1049a0a3400f802f2696188436686d30e121c0445e84ef086623d480888eb0702063c0c48181015e02d447786cb10ea0c641bd833f237628d422588f091eb1744126828d0c421c04a2c85a10c7923c68bb842691df21c434088ed8b86089a475c1db070123a60c387b889871ab426144f7868a1a6427b48e790523b3a472c5371491238e8fa82268b8716fc2e148e188ca0dea46fc3a5011a277c2fa48dd871e482c30883a50be9236e148822691b33bbc1338f3691af1a6434e883691ab391c8cb46e38b7a448a232c38b0642119437148d39e86099ca8048d18bd2202a467c28d005e22ec31048cd87da0fbc85e48c78daa231a414c1fd07c220a40fe83e111d6099c7c6436586ca09b48628f2107c24332465d04107ba4122455d45d1155230e021812b027611dc46148c9ab62538427788bc917f179445f48c78bd20ac2462c69f2a35093e4629073049e40a2462c2671a25230ea8686e69183465c97a48bf8676091209ec13d0272064a45ed5af055a561245dc701070122de6ae918c90e7171c31e444b80d6072c22586e690d701ac1ec48638046033a414c2652a39152e324854a90130ac419041e5803607923aac333232d1c161268378804346ec01046e38d3216aa0f2c01103c9196665486590b551ade324831322911ad62fd94ef0ff60c543b989eb24fe27ca352ca09114e541c511468394a6293450b8a0724fe46842fd4561805e0d1c45c8561055a2fc45fb8bf517de1a1c4354561914e158232dc1d710d61afc41445638ac628322b0ca230ac2282232bcb8109fd158e520831513e115868e384d189a214a42958a4289ef1a742d540bf86260c5c05f44cba856151c21743f7831e37ea1d4c5c107ad0e9e7f88fe707c23b9a158c65b0cae16aa157c47d272622c2135c1630a4509462f1832080c35744157806083fb1a94a8f40fb83b61b8a05fc9ed05622e92030c2b11425017e19c8378805f017c1268053099600bc8b08223042e08848ba92c30022004c00a82470b32179403083a703fa02fc1f083f70752485c1ec844516c648c412840bfab6200be265824d00be014c1448061074e088c10b9175258607f498780fb002200bc90b805707520f84a0587550e46519403b80bf1e9509a65cc831317e90186265824d00be09ac13484f700c24b0c1718f4c89ef088402f44cb80be10ce126804a87ef017c11181fd25ca0fac54883a687eb02ec00d918507ad0ebe3ea86b4875343bc1368f78874f43a41368f7686cb3b4c7b683e11edd0d5e78890b307da42d217fca9b06ae2f2a131c1290266072a128d4b5048e0d042d082ce84830a7442081c1012249f412441fd9e5e09b476a40d981b23dea07dcf5f04da418a06cc0d701a63ca205fc26d01a63cba030c06104d609a47ba40619ed609b485b405f804a093402f80bf04c60fd4046806101f607f413580d904a23baa06cc24d00be02fc131806101f603640fe826b084240ac98783ed07c210cc81691030b7a0f4c23e934709ee09020fec05f01f60934131806107ea023405f802503fa3bd4128c2ff04a255d20fec24d00be02fc13183f5011a018421080fb01b2411498783ed07c210cc82591030b7a485c23e93470996004494f857f0ac602ea06cc05f01f64c3c126826300c20fd4210808d017e0a2457a918105fe440c06c826b200e40ac775902d0b5a502c9e1875481b30934030805f01f64c3c57a918104c60fd404682ff044e0c3c88185d10842116c05f82892012411477a803700ae412cab9940b0eaa1c8c03b82ad01b22fd40fe847b17e10bfe0dd88bb266503ee126826300c20fd4210808d017e017c1c78025051e0a441b283af05fe03ec81c902b007e1adc77583ed07c210cc81683a919d653fc819902f086212a43f5878b0f2e50cc81b42ff817e03ec126802500be098c1fa808d051e0a4435b8eeb2a2a018481c8421205616b41c78365075e00fc23b83b729fe1e54816872528c903ee13580bf049a017c13183f5051e0e3c1b283af04360b8c814406184c60fd4046805f049a218c07d804300c24c3c99984992726181c8c086211c5e20240dd81b3038253341d3818b1c2613fc248870483cb0074404406184c603ec02183f5011a017c012824d051e0a4403040fb90c6098c1fa808d017e017c1268561261e1a0c303934b0c4203ec88187010b9a079417f8eeb07ee036c50d4683817e093457a822710e609ac77583e507de1a0c8164873817e3bd41f283ef20961a0e341843290c702fc818826b20a115861fa80bf00be0a442b086211c5e1c0407d81e51dd640c406d8a271412081c10d89ef062a407a0f2c26b1dea414406d81e481f7)) (q (ReplayFast.packedGroup 6 0x9060b1851e847f06f436d41fd97fe33ba0e6c65508c906b62498eda833f0e2c0e5418f8092169a0c3c529158104f61f5847082771de45a7825d04de4052075c6cb005a03ac0a1412b91960f8c1f4903a818b411c81e40bf8b76197a05ec3eb2bd102ee1ae836906d62a7a030c2b1250d017e09b819e805f465c27f400f849a003c02f806115ea02f405d802f09f613f415780cd261e3e4410e934522ba104c473402f817a02ec007824d00c22bd402f9163005e4c3c10e877702763b3a017c0bd0176003c017824d055e077c4238499070102ee030831f049a19e405d40bd80c20c7c02f838f001e00bc12691f5017a237427e847d2726403c1d288df0bea089ca7d8293116902f6126802f00be018418f91f5001e2bd405e821d04121ddca2e808d2952295c905949511b102f611394f3008622aa030c05f071e003c01780610c861c0c26140bb84464b0c0a2406180be003c030822104364c3c1578a57049a017c146806104360a74064930f242e003c1128221049a11f49c988d315e9018605d805f001e018405f821d017902fe05d806126ba003c12689cf00be089c10380be817b4c3c1574061801e018412689cf01760a3402f801f013a0314038821d00860a74987829915ea3cf405e847d272655141208a851c1903160078f5501770934146805f0446085c96188750539017e00782a4809b48c451985c2801f04ac4c4812b009a09342e885cd043a08940079181036600bca7d930f00be02ec27f807d026e10e40c98b810aa618ea05dc12b009a17442e6821d261e46048dc801f00fa10e405d823f0cae16aa05dc705005d017e095804d044617442e6821d044a003c9ae930f23024d1c8b1805f038206cc112821d060a01f470980ef0871017e06281c10366093414681e5003e384c41c82b5150a0ab442c400f805e09348dc9181018a4464987934703820a340f28047071e007c6fd83f728ba010c007843900be109c30f8321049a00bc14681e5003e37ec00794fb08960934146838f003e13fc338880b098e08fc166889e80bf195c919404d82562624095824d0ba21734017804d0176017c110821b04a6460498794fb038203149a39119063204e426d838f049a0a3427f813d030e187c338863e830f0934146802f0c421c042b083810303152475f413d89fe094c1c7824d051a007c01788e7030e187c20f8321027a06020c3c24d051a04b6227862080bf02ec026812b00be21d42fb812c80bf04ac1c7801f005e093409481332586094c1138209051e18cc02f8262825b1744095804d017621d49189219049a0a3414e82171d9e04b430f838f003e00bc27f88ad06fe0c840c0c325101504b69ae88b101b62a1205dc04d025609342e8828d0b9a007c017812d2586094c05d821b23020314064875307020de4380823f0336119205dc04d049a04ac09692c322c63b3c2e8935d044e081c12692c3017604ee1f693a903f902ee45388b9055a2fd42758bf0809b04ac1c7824d0ba20a342e6802f2952517409680bb043646e41d2804d0c3e13fc654863e809b00bc8dc930f23024d1c126828d003e1884366870107020dec0c7823f0b564c3c126828d003e13fc51a8491091a2104a15804d084d02ee095824d005e174414694a928ba04b421985cd003e089c43a923103f6081c90c80bb0842013431081ad0d9d02ee017824d051a52a4a2e88e9005e0e94126828d2952517491884db071e007c1a3818708b6187c211841706720c844458645017622e435282ad17ea2a4c4188bf081770e3c126828d005e0e9430f83210c8a108c22d94a90176005411484db28ba027400f834709fe1ee436c880b039a08fc121868303023bc409d4243805e0d1c156824304ca2a646048c190aea14c413383a70ed2447a132c6f5153a30345f288e48487090c6108bc91832198c9ff927e84874db43ff88270cc62a746068be5081d06062b1868302761ad454b8844827727d417d8a12825b051410d918103660704709412b849a17441468ca7030204b4112821d0ba2011c12682231192458c129935d027604dc095802f04ca19f41999245054504b62668499099a076c126818106163b3cad885d1051a17344649163099204b409c826d04a600bc12691770026090c1238375046109b6017824d04a622fc41482650cfa0fd40ac886a84cb33bc132826d1b55133612685d1051a329c2e894e12b620934146802f117a1324187838106f21c042b286210c8a116c49f89432b3626aa264c181061617444649163049a3b3cad8828d0b9a089c27f824d04a6372401788bf07ea45dc008801304261d5412143f583fa20a41f584c90e7222c2185c181049a17441468221258648c40a2830b03b6064c1b2870922210d960ed87b8861709342e8828d194e0934029824d04424b0c2e8814509fe0934017822125862a242e8828d003e06040a2830b06fe0c8410b95b109922d8c1b282a3a9c22a1415682a32bc90c2e017824d1175093e2668320830f093446741818ba2060410e822529c20fd403d865d008e0934017812b29c20fd40c4818f030e56c4021950d044601c404e8cef118622d4317830b255e02f445e9545084e21dc542824e8cbb00bc0c48043044a007c05788a887eb56c4126802f00865434111809d266619fc04483f5202213bc45e84e18e12077caa943f5826e) (ReplayFast.packedGroup 6 0xe3c19048fd801e560a47dc8891f3e0b6480d464d8ab215742af8c608c1f2134326860e82bb008c0ae824a91f312847d048f79e5a034c7bf48f585ae42ca026c21d009918ee00f863a86a30d4457941ad815e499a0afc15f035920fe00f883e915f07b445748f389ce2b423e0c6eb0cc50f0e31683c284bb1b7412e44c38d62130a026ca8900991136299844c8a1b01243e041bf806206fa095c3870a19031609580c4863b13ac91c4187a826061c18e48f180da089a117cb05298e2cca041c0831b62480c117436b9002065a1a8c35d06a20dac5e748ef94be29b415989a691470b2445148eb93962cac1598afe81ef0b3c16680f7242923a61038b6284234cd410886dd07e9239e15589fc91cb075cad248e3859e0574166461b8de6186a470c04f0b4d0d8e1b182ca870b0e1460448df8566449222fca3f08be28aa46ec1df26fd218e942837c8f730824431476184121d82268c4d10f7122460788890825b058c09648d9846a22f2469c6730321234678288cfa1460f8485348cb91621722464c9f711e503367c880c9019a0f52463c565250a22f2461c0d5096522fe405931a917b10e414b486385221d823dcc7b91479074e0e983bc8f7329542978a4a8bff462c2d388630211093e2ff824e8247048c3dc48bb8012133212ac1eb04160a4412a48b9815a02cc01648b1a41653fc2b28c33052d22ae9c990f4914f10e414d426fa3fa1b8413740cb87da0f9c84f40c7818e032a292c349151514565dc8bc10c963262156c2ad09da137c64a4185830a05fc0e5424fa4521454127852490f728345218367136118d698f91670c6a4d3a406cab708da26c23b6c2cb0c620b341b184472b6514962ff921c89232f14607834917bd0d561aa836106922f9a182c1db060909be08c84d50d9a09ba1b2c15b0a3d0c76562852f157d09be36a86dd04dd0c160cc9213287507164cc81c50639073643d886e81b3174406c412d901a149206cc305255a0c1445380b901b2346414240d9825a229c182836501b213fc05c8107020a1db430e861f0b9a0734248842c8a07034c7f64491860a154c321436586ca0c16453822703ee22ac182946124890c16096861d194e22ac453812d044e07dc18280d922e6140c47184ff0b9a007c084849123e210b2281c28509fe04a430e801f08ee105c458825d09b103660968d9301b1124697385ab092210f45c04305917213fc09688b9044e229c13b88ab03ee173430e861f003e364c0fc8731060a140c8c0944d049522e60968227114e22ac0fb81090c7e11dc5c046db8dea532437a86628a07140c34086da9163462c90b48a7825a089c96188a6915704b4453ca8901b3187430f826681af036406b80db1da9227e0078ace825b35cc096488d8e020eba18acacd062a2b22158c2b11085222ea8585f090f702cc05688738d96488204ac09101291b6e28186da90cf0054a6f4769885e1da421440b5816a02bc36548598c5e4bf2420d1951ee50ebe00f83ae901320243104831874e20a678e882921811ba61ee8ee08c9f193c374482987c2432a404d18329311f3620b90ce8f7326e450c89aa8ef300f49f241cd803e4eec0e692328d0308ec2d540bda1a2036c05e43a78d020e9c789477590f643923b6c6070b651da620185548ebb43047fa90268eab1a0c24e473983d61a92272c1eb0092023465f86cb09c91cc60d991ea8e2f16f443547058ace16aa374c65107b11b6e95e85aa855f103415746cfa75210a235ac037007e3b722f2c5e10bca1272354c2b9232d1a9633a866f0972171c32046838c521aac320468187da0f7c78a467f96c60b3c8dd8d828cfb1b749974187833a14d40c346718ce22fdc1b68a928ce30d841af8aaa86ab2f241aa8c22870b2e8c60c8c13070a2f2209dca8d0275132e265842886d31b74463436381e60da217fc36305fe2a1a333ceab0505067eafc862d01ee03cc0cf82cc8ccb003c7fa465f85060a1c1b993ba84a3177c128465d911a52642d446598366116232bc38d101111c62cc84708cab018ca5f463b8e7a0a7231bc2b107e918ce0a487171b6d17f62cd85fc8bef14ecad04265801e1aa212cc6ef0ccd00660d98018810f0964043422d804a08b205dc0bb04c90bae31b82ea8b871bcc9c145b3a71e21022bac00f29b915b600f875c8acb007c39842b7801e0ada2b0c04126c514c600793f88a531a5c2d9450d8aba4c1a266c037173d13261b689a0892f03e424b44bb86aa15b2249c1ed0ee90b26007850c82bb0574164448d891a3f0425190be855f007c157448d894212bc7e444718b42219a232c7091cf10316062904e84db18b413643098612551c374444b8506092c219c28306660a1a207c7350b510fde37584ba87eb551c3e6426984d20c445d543a787ce42e21d2c64910a10d1611c834486ff0dcc12542c9804a0b241a1436981ee072a19fd3392596469a18ec31d19090ce680e8fdb206a0b7c84d43258dd61992185ceb917ea13ac5f542c984760b241a043058b42179405f832085f71ae426a42af8e6a0cfa156c5691332071627484ef03890a960b7811909f653340a342a38faa0c82147d4ff0b7a2d8c1e9428da1a2432c860902707ba3fd2137c6590641099613295c7160909b631580fc84cf171c31f426586c20d7c538425d8daa2342129c3e907c642e2121c52f1649))) (q (q (ReplayFast.packedGroup 6 0x24545fb48ab927a481432d8a0911562fc40eb82691732545c5f548ab89822da232dcb691156076449e92050cb624fc4888a28927f196c18b889f0cd626b418e8a1c8cb70c5c44f82a70cb62db43358a79063a2d9249ec5d116d124a618889ee922b1a843214911862e4e743c2880308a2287232dc2a7062e0d8432d8b6491571304aa1436b804a076c1b544d589aa134c2e283d690af2fc42378bf286ff0a1c1bf82828fb709cc9f144358e2a10d23abc43d298105e60428b7502f2176413984bf0a66245235cc05907ce1f6a348c4151ec915967b8816b1f8d119636b94a329310d66016806b0d72524c232402b80564b0a156c2b5023213541eb86dd251d051e5a18c8280570ab40158147043e0854156827904fa007c02489112416159414c88c729e6032431586910316109409c819b063e108c32183590b0214944cc88aa8d23489442d468b8c161a420a3c0b1028e0ab4015827903660d5e10b8296828f0ab41118049003e1b2c48c8146855b01248bb8522805700ac02480b928c100ae1568919044200ac10b93a906ae4ecc49782a886af4914477402b844202e448c82ad16d2494444188a504f209f400f81c7013a03fc11185cf03f213dc1ab93a900550d5e9669225097100ae60f88c902460d5c18884570c0614e42348bcb00564caa22bca9b11be26aa158c4170bd10ab60248425055a4ee4011801d0846246400f819b04460d645b4419b9a92066a02fc05f000d0ab607893b8838f1b9436981c7055a18842108522855b071c11fc221044624646c941c78dc2071c09c80070cf6215c57b91fd0559071e9ee813700f6007c9d4809d1a560e343e586e5038e1b4c0da86e10d16161411f82b1251e115c41c87568563001c37082b0847f06d436981370b0a001c20b823f12524e8423e94cd056a0ab2494c1370dca071c370823f08b24e843abd1fd0c191a2e9ee813727520274695838d0f96107421180070dca071c36986e11cf21d5c158d4cd26360ab49c98e0705ae38a2121c68b04862cba107c20f056118d602783c1a87a5184059933a868300f497740fb878238ca059c0fb03b619e433d814301663b140e0838b003e067c51b8ca305921a9211ec3c105ca0b5c7db84a11f7502ce0ed801f06e23a1c91b80b30d9503ee18f838b02b203ec2cb834103b619e40828107122602240498c4c81f703ec0ed838b02b219e41a088a522b218d41b881890ba224fc905847d125103ee0ed838b02b219e4082810712260d040468091047a08e443880fb127d244e00f85070f450d060ac818d127a244c3e58340927f4774476405d8e62024402e491387161b5c34c89128c6b056431a833c927b19e4130821d22b124ee0669344926f007c46b4929a75210ba0b1c1630935243e442921492074a0c40248f9836607040a148f3801e227c48184ef15b123be60a914a8fb7003c4194763801e036c3b147d987da33ea0e4c5af001e072429847a587d637423b1c3e510651c1639691ac8c7b034c4874315862a240a17dc6790d9a18f20cdd2e70c7e066c31582fa8dfb0214a5b92cb257d1a4634892928cd70ddc012866b0dfe173c38a93408cd719ac57b46d98c7220da366c6af0d56171c382466b8e020ddc2a983ae8a47088449444bf807634c436844819b624b2c9ed446589ae134c36686d50a461b621e0c3c1095e23e21e0d03f09463e721d2d1bb26fa4ca2115c5d12ab9068e532822b14d624f453681a30ec629ba0d1ca65045629ac49e8a6d14c21c241d284ed0346298c49d847b08ca49d427c854314ce29a432383c1090212fc3ec87a507e1068e532822b14d624f453681df270213e453386470e1211e493a852714c213b4a40927114d229c424086eb0cc620b43ed87a7034517ee10e930e874b23bc3358a65045629ac03883a514e21c242fd82c90cc21bf452e838d04cd1bf653389a7045629ac5308a5f054e296c47980cd14c611e49a245fb94ca08ac53581df09f2211a1d2c9a714be0754532822b14d629842fd92a5063e0c645378a5d09da0e922fdc5fb0cd7174453745fb94ca298453384df14be3fec4d3422b8ad224dc11584e914c108ae49e8a6d14be17ec3ff88270dfa269c1538a5b0ba229bc52f822b14ba535432283170cd524f630a88ee926f24dc535493b88c2269a49cc475174124de530846b134d12ee27484ba926b154c1bc486390c60e02499c2831ace08e41be4931a1824f8c813492fa2be430c86c84a121b5187630e849d04cd24b62de8a74849f187c30e824e925712949f644e186420c0431842ad8ba2071426d84e0838b071415689989253085c11180d88da300ec0fa424783d61b2c12342498d4617ca123c249048e10e436849278cf21cfa492cb0d138611bc58549239852119c50e405d80ba033a1c3c38707062e62490caa9135a0acc549491fa3f2077c035847903be4dfc1ea486384f6218a48ed4ed1601246e2a98196923319e457b448d891a2cd248bc4ed0a9524562d789af16e9244e32086ab093924262e083d88a4b24241af85249223085413c8296921f00c4039490d8d3e4be49be490b9016136207bc62d01ed2426b028a9291130f847f54359a7620e8a12dc88906b1025e07c80970a36096a483c38108660df2482c23b0501008698e80209207003c56e42c185920b04aae4901840e4c3a47fc2c92aba) (ReplayFast.packedGroup 6 0x37c7e88f4b047e011c76f423f83fa3e6c7ef8b750e961cb47ef823f1fae07f47cd8273235a002401d80d50e4601ca11fc0df1fa21f6406f8fd11fbe07f47cd817908263f520fec0df15223f4206fc1fd1dbe08740fe8edf044a3eac0fe8edf047e3e6c29887430e9e091418a8fd31f3614c43a1805b0b6e1d3ca0a8fb101be0a1c19140df9f7e3e6c29887430e9e037c1778fb505da003c19e91bb11550cf618e83dd07390c8e19e8fde862b07f476f8fab047e3e6c29887430e9e09147ef860d0b7a53345b18431062a0a2c7d88323067b15d443b81c91fa90c560fe8edf299a10c42de8fbf001e0c8c115831486473e6c298874710261d2c3c987430f2e010400781fd1dbe3f7c14082871ace36a40ae85d50bce3f540e494b70fd60fe430c852f10b1057601285ab04961a640ae42459f560a24987940b299a3f4a11fc1fd04463b7a0fec3ab00e207f47cd823f07c20fb47e98fdb0b7a088410b80d927b108fe7ef85ad0f121e54392803703fa3e6c10b8cfb1f55080602b95e883fb001c0fe800f13f63f6c7ef88811fae080416480251fea0f844938fd30b7a10d20fec0071fbe22047eb800f13f63f6c9fc8747102618540fe85f0840307bc7ef824d050e22047eb89fb1fb6001c9fc874710263f7c20b8fd5296e07f63508926838f0f84afa41c3924a55344e641bf85c20b541718f96827f01ec09f41bd8466231a0dac4c1093206d44068aa2836b06d422d937b037a322c2368c3e837b06d40e782a908b62e840de81c31912302c3758367072e548c48081be838706d42368c16837b06d415481bd038611b455e8922838706d463e9481037f316c2308c3a837b1e0440d87850f4e116c0a885330a220fcc22a81bd07fa302a0dec46d124506d622d81bd14764dec521849913620aa450e845f14160fcc93687ed0f0e290c4d8887b036906f651f948108be248a0daca0d03a2116c5d087f90ac6240422f8a1c804f26240138b6e832308ec11c8636828308cc19e81bb12050396211828480ff19eca0d4007871e0504aae80e5063e001c03f838b22ee295c79e801324f50506072831f000e011c0e186e50da606d43708621275245dc0a0847708f6004427f921727661362072d3a3000d01fe5488007800e01fc0728191037a02740e38cae837b0a1c291823e83230394142809d038e4ebc0df8cee81cb06446ee838f001e039437286d303fa55742ba8d710c4214c46f787470392204c6f185f1082a1a8c6f54191871e0e2c122822b25cd01fe0c8807f064608041108d6905c638c20c8c201000e393a03fc323040208a4003807f071606d40de838f19de003c04e819104fe068c1458acb159a0d347274323840208a400381c70646003c13f81c700fe0e2c0da81bd071e0a2c5658acd1c9e0d341a781a312362b7a191c1fd000e071c44442018452001c10081c7050a07f400382290402071c007828501ca01fc1c5838f05162b2c1bc93af1a0e0c8c67e437987160e3c03f828b15962b342d6803d01ce0de46be834f09010806114800701ca06d40de8201050233bc007809d0322068c1bcc07f07160e3c1458cd3159a2b2c3ac834d0e8614c46be42018442001c9d782011a86387416c8df4840301fc14582011a7e0b746f8420180fe0e341c7839105c62cdc1778d38800f001c1bc8200837f08846eb81bf1bb50de611081c3036a0e52100c20119de02740e1838b036a0e3c14193bb06f210b4359837b044a4e7c03a437b80fe07ec1138d5727790de62e88643071e0e2c1008cef013a0a0c9dd8cb2840333bc04e8201085a0e2c1bd838b12690af603d807d005908061c7955d0dca1b4c310838b082a21f41bc41fd871e148caae41bf80fe0e341c782ef0a46220a073c5b1007a07d43a388130e861d6447284b280bf0804a474007838e4f7c072839b00fe0e341c7800704424b0c11182770a46220c02f890501ce0bbc1888dd719860a2c06989d681cf01fc6f88ddb037e332202fc07f27e233f2003d3df038e039403f838b0dca0e3c22e81fd000e369429887430eb23b246698e991bd5001e07281fd007a003c0e3807f00be4f8c6ba82bd0272001c11280e719710af603f8d7905de35e400780e507160e341c788830c2a17445758dab050650449dd8d8c80bf039403f81fb0956017a0ffccd30ebe1d643968793101e07fc1dd853b0be506fe15e81be920b01fc9fd8e1883fb07f40e38cee91cb4694155948e91a713146c348ab9fba3f6425293e2913f1c7c39580a6911308a414246e98dd20fac44446e98dd23b8a42ccfdd073b108c7eb41ab873a06aa3ecc41f1fb91d4618882bb05d108063a882008a1b071c28647d5804a243a0bcc5af02f11ed62d691a68db700dc3ec445da7ea1b6a1a2c1c708b905860b083448f3f0764472419791a6065a12ac38f04a91d560e388588db71d548f846cd9ea23fd47b6465b851e4c7218ec65b06390ebe1c58373075e2414366431d863a136c49e920516d235cc5a88a09003e329c5f881d7113e2fdc3809317230a116c3ea8be91a8a1fec3da8b850db61914323864906421e7c03f489f927a245218ec93d16d20c742608bf0863b227c902891104d222ac5fb866b15260c745f5491196d2481450481d7122235cc00f838d063224545fb8701230a0a3c3ea931d064257ac32286da92232da46b9845b262e)) (q (ReplayFast.packedGroup 6 0xfb412e8cb480f302446888507098e33c4290855d0ab216f403c87e509e213d425086611a36093c2e940798122344412e8cb5006e1c9429084c719e201e402a8057297e33e422e82170436342467a82e11a09097629080911a22131c67881350caa088c682845d19ea0b8468440918a7a32d404887df0e1e1d8410e8cf88123131c678853d196a04d409780450a0e0f7c1df801f09b615742ac84f10942346c9e5862b01e2125c98d83f528061a64048825c8a7b141c1ef80370dd61e8439291b28763189407483b08a0f347c29086730d4234a4290855b0aba156428393f70c4618ac68d84830f9250d43f98d150a7a105469145079a524fdc290855b0aba188c315862d1a3633fc25280e91a46122c20a87c910a63452263c521098e348c28386730d4234a442c8d0f1522104c67a8d150b5e17b430a891890b3156c2ac84b1007e16b45a348538f5a49ca283cd1f0a0e343c01f84c71a4612b42908853108a34441ef878890a7347c2838d0f098e348c25680ff0aba156465a83ed1872237461a48458a422d0442c4507898e348c25685210aba15640238cb5108a344420991771a2a004469492730f5e16f490b87e308ee4f4c27944c78a42131c20f8d0e898f214c29084a9095e346c68f862b0aee19cc33c86ab0d5e1acc27f8245004a131c283485390a6343c01f8521082a216668a879f1a51214e20f8520908b15742ac83e7199e20362af855d243d1f669398e5a8bbb105c72d408d811e02342ee47a9806e00fc65b475b8abe15742ac83df09e21f7c3f1870f0f221d6a3cfd43724e51e6620e850a8f13157c2ac8c3908ea30a23bac55f0ab231623b6cb751b091d8e23a8c56828f482c0a347618abe15747d645038a063a5a2c8c55f0aba01641e685910dbd1cfe13987b08aff02142af855b247a1cfa04bc4c5087a0f5432680970afe01aa3aec4150062396c2af85028bbb37842ee8e5a8eb751ac1e4473f8ab6156493047398f2205ac9854719810a49948c4887e8e2f49943d494208e2b00c4281c00f0a051c36939875b0f691c2601e91e48deb35bc9a687b28dd7157c2ae805907c20f220fac00f03e91b9e3d492728d9b13e48fe931b03be1c1c452851717411ae602c87628c430c1436684c101a618848109023293640a2310cff5218a42e42d786b889833c4c7fa8ee888f3007c21c8235089903ee24680fb047a0b5c4438fbc86f3007c083812506f1118600f807d00f60de2226c6cb03950dbe0e7844c8547085405b402796aa009c3758b7a804f1744013410d9ae61882013c9dd004e2dbc5b2846116fa11e45bc86f503ae13bc1de88070f0e0aa45aa88fd1ae60a8c0868b7e85472d945bc84ef02a619ac1518a7d0c8a0dba23cc4c10551009e1548477004e2de45b289dd16fa11ac5aa8e9116aa181498b86e6804f1c245bd84790862009a384cb550dd70acc4ee46e786c22dfa372c79f10891b8638082668da71534381929714ae1b4c54889190a9a11ec4c4865f08551b7e2d7926903e91b4e38183930c7e0b2422a46a585920a6caae4359834607440e789c0800f001c1ac4699800e244a21ac0070869024e0038092812b001c04a42fb800e0bea127c007049d1a3e003891e8ce7001c4934631800e242230ec0070c39063e003818e8c5f001c47045ff800e23b21b1c00706c5065e0038196830b001c0c245f5800e17fa2f2c0070ed9099e00382668bab001c35245cd800e1c5a2e3c0070e71170600385e484a3001c12840eb800e03aa261c0070985169e003886a84c7001c1314597800e22d21d4c0070751137600384dc8ae3001c4564517800e145a032c00700c9159e00388528ac7001c39f406b800e01aa299c0070d1d144600385c08a13001c38c4507800e1c32270c0070c6112e600386e68967001c36f449d800e17d2249c0070ce5117e003862e88ab001c2e34411800e169a1fac0070f310ed60038596875f001c28443a1800e141a1cec00709710e6e003849c8643001c1da4293800e0e82148c0070641072e00381ca833b1c2423d854324e903f600382910d1d010e321819d008601241ce827b04f2023400381eb0bca19d441b85cf0b8e0424076815d11b60a4c2cb40438c860e6c0f5808d00861b2c32183db0cf219040a1862b035e03f403d802c833b02e41ce4187830e4d840ce8c810a7231ea1cec08d0c8608c4a3d80b325fe4ccc1cdc6790289057e01192e70c7e057c208439586a600d21c8c01328990e3e2e88fe12ab90cf6009833c871b0dc4119821505010e2e1b88140842b08540fb81bc86f7081c958823507e90de600381db11650cf601188d88647001c0a2807d01d50c563b085b286134eb412d42718a7209c2182c00f0eb90a8e003870105450b0e00a82c306110bbe00382210b9a007c2b8862d0e2a1c0439a83af09c109160038566841b4eec20b8284832307ac016823922e9017e11092c3217a017c13b90e1048a4b0c02781e70c5a50ec0c887ca80bf41f485e820d21c247d47c19113042e088c8328f3300ae0a2c02f82ed05de1f2c850424585aa4282106c63504890646249820d0321091685082d5217908fe182946083fb1dd406fc0df07ce0f7c79140dfa1be0fb4792403581be3f4411f84211fae3f7c0fe8f9b0b5e003c30c82451dbe00d40fa87471026106c8d38fd4848b037c0238fd0847f) (q (ReplayFast.packedGroup 6 0x383c9328133a2f20ec2094c55f0ab615740ef813302524e8462f8d4909f2211c321412983be04a4315921d09f2033c43086428253019409980ff0a864a3424c94070a3a04a436a84f923f904ce23a8028819f194436640658052019423a80ce82531b0c2af81a703421af42ae8c55155a319407a8bd4819f01940c2855f0ab6157409080cf270a28b462f819d03ce318a090c4992315033e4528a1507ad0196014823f08fa01942ad85590abe319c62c81dd00ee0eac36181a703421af40678c6f0c86328c26484fb02424d1c558851b0ae1033e67587010d2614441d493470eae462c06c815b064101960328559047e157c2ad8c670812077401480770756097409c813701b211f2032c1dd02de077411f85590abe156c633840b081209740148129026611f41498a350a32146c1318065019e113c14a42938ab615642af8c670812259c40581dc84bb157c2ac8967117d08fe11f8403274108fe014843d03ba0ad42018029087a07742028bad0ab615644ca880a83cf0acc5fd41dd8ab615742ac864d0806323a0c2c415005103d61ad958e81d350f43169461047e0dd40598642805301e401485a501ea143c07481dd0ade07b43e5862d0c6a194c0c281e683bb01dc1d5842901d2143c01485a501ea01dc03c94050a0a0ec4389879123f6128433c8462830b19d412886750c821a0c122884c81d303a499d856e81d301e428780f523e20bc413a80770b5a157c0c280e101d2141431585130a164efc3d8418580f2143c07a91f105e209d42ad855d0c8618fc35086230c56141424587c9102617c430a8d2681eb01dc1d5842e805301e403b803d0ab6156428780290b0e12c439c87ea80530614282807900ee143c2d6862b007a00a425784630cf233dc35086ab0d5e1acc122802505e216ac0b4827509021bf42a885e70a1500a60c2850500f201dc28785ad0c56157c2ad87170a16144c9e6802901ea47542028765101616ac17d85bd09ad061603c80770952490c389879123f6143a03bc077030a4ea403c8413083216942c3850f001e05ac12e829303ba174c2de85bf097a15f43b087a10e361cbca0582ab014d0a4e2ad855d0ab2198433c8463095a14fc27987e10fe10976209800f0a1e10642c386150ba207762ad855904ba14fc2a084a703b909ce67b850484bb1fbc3fa87c5102a114c2f881dd8a0a1a8467b418580ee01e40c28e9b27523544285841f1d2e05ac007804719ba034c053872d0e962dd45488d8e830b061420f93a9008e2a440ee84cf19d907762af855b0ab235bc0ee87af1a5a369c3fa816b0afe150425686a10ce636820f3c50b03ba14b203bc27300ee01e428183cf1b7a141c3fa8e6f0b46157c2ac8e7504ba38d42908cd501a613d46c281e708ee11ec51841e78b46079c72b83e7123239a20f3c1e7125a16f421e83d30022174c32891750cea09dc12888b1052513d673a8b750e861d2c387872309e9148600785a31682395c3b087a10e9a088cada8d848a0701e403b8273085a168c73a8ceb1cae003c10e821719aa361401883e70a0639a43a186790e1e158c35085908a0f1c843a4879d0f5e499472d84f51cea140e5ba82171b0913d62d18dbd0ec2395c4968b4100aa18f466a44cf801e1c62263c00f092d114e2539242879f10b4139ce7500f209cc66a8453079e11761118d8488a710542d143cf83ba396a139c75d0b4507762af86f4825b310423a8c2a80ef01dc1398d4b00f2077409684c71cdd04b6096855f0ab60f3c23a854318590f3e0ee855904e601dc6a58aa7020630e20eed2c7025a01dc2af855b079e07740c9815b099d0f3e03b855b0ab23afc6234273825a01dc2af855b0aba156422e82730a4e104c27a8c47185e31044aa845302b620443b28193079e196227ac45d03ba064c0ad855f0ab6133e23a8c2c84e701dc096841f08ba059c03c8d65007209cc6d38053049a104c24b8e9684e700e42098ecb1d2e09cc24bd265231236ba22ec0790abe104c20f845d0062133c24b816b0a063b2a267c41f0826157c6b28d6b1aa2125c3c48a910a7634b42d7873e88bb11740238cb688bb107c02384c719d104b603b80790b461694096845d0b0e131e0b584978abe156c2ac8aa1154e5204552445d8832142c0c2c50f24ca1ecc3a68184825b059c03c85a5258e161c09687f70e9a143c0c2ca9116ea14b2096c55b0ab2150429f86a1094e117203bc0772752168a03bc07900ee156c2ae85592752131c27a843d088a125c6c281e7009e141c6238c4107a20f3c09680f1099e061408445078af6126431744f58abe156c2ac8c2d0a8630ba24bc497049a01dc9d4843d1cb639d401d86c30abe069c0d086bd0b5e49cc3d887890f661cbc2648dae898f01e403b93a900f2157c216843d1436034c5a08cd4892f157c2ac800f161611d4583407780ee4ea472b445d9caa141212ec55b0ab205b4351854080ef4ea412787a10e9a01dc73a424f8ec220346de8091843a335203bd3a900ee3354111876c80ef00c402c880d0f421c94069807680f3131c67880792752343a03cc5070abe15742ac80791a4612ac0488d1107be1d6c432858b105e1f7a048c50700f2348c255855d0ab2093c43287e50fc61c943c8856119ea141c2558091042e32d436d8cf8849f141c25583ed196a02464228223008233d203cc50700f2) (ReplayFast.packedGroup 6 0x371c3b0879b0f5a49cc0b44155800a500403b802902aa05a620b8e8c82ab0014a00800b1cca3aec0a3c55f0aba16b493980030f2e0f243c59526812300a420b87d91ce901e620b8d8e80ef002c2d180790b3a00dc1f0807680f301e43cd87ad000a141400585a3005219e409b8cf70b4a1a84287885924e61e642c340798ec201e203bc6eb0e1e1e2c1db85ad0a1d002e52b8028800b00a452b800500ee002c6a5407780ee001492187c70e221d846de821b1c46085c1728d8480ef00142d18029001601dc253809081cb108c014400b8016001473485a308fe0efc014842301ca00a409c802b1c460b5c6c240e5805201242ad855d0ab237f43e5943d28c234849be8499191d002e00280290016127c251807702aa0ec407284210123108c737400b800a15742ac800b0f8e1c443f08761028e36f404884f0828f00a4210800b0f921eb401484250b0e157c20d81470a1d05563e487ad0f8e1c4400280290abe028c21084250a1e161c20d8147a866142a051c7611b7a093c048c3e70121002e00280290abe156c2ae9243090a120c006800b0b2a164c1e6879b0f5a100403b93a90bba168a03bc02900a3352c21085a4800b157c2ad855d00ee12841ef80a3090a120c00280508147157c2ae87c70e261c443c883c70792162ca354077805201dc25280a308c6038e2118ec0814701dc25284a901c60ec43e3871101450396014856f13a2161a071c02901c601240728423031651842b740e59c2a19e499d40e3805216942118d6480ef01dc3c5870f0f8a1bac3b0924301c501de2ad855d00ee121424180050b1e0eea03bc7c70e221bac3b0807701c70194051c7610146087409b8d3281471d843758cc1196e19e410b8139267632ec66582d7198901de3e387110ec21bac1d5806500ee330433c85bf0436174c2918ccb05ca32ea03cc21d0af901de01f87c70e221d8410e87eb1ba90196672821d1b950146005858f01c60f22014c0790052105402880650052157c23a847b17f228ac1598c5a80cb01dc03284b101463b0425494011d6d019603280771aca12946ac862b01464fdc6af40a380ca01dc041c4af0956359203cc08300a2150c03c80510052157c2ad876280f301e402880290abe156c23a854f155d01e602880290d86157c2ad81a703421af403c86b308ea13246344079805201442bb806500ee01e40518d511abe499425087971ab211d43c5862b093635ac5cb801d242e353a051c07700f205a42578e4880a3019403b80790abe156c2ac805101ca2afc6238147075a292c051815502e650a42aa86a1030a05a46a887b11ad506162af8e510f6238f20b9c08302ab03942ad855900ee311c0a38051157e157c633802900f2110421e841502aa05ac0c284af1d0a18ac24d8ec107c203e42cb8ce882ab051c072855b0ab201dc014841500ca0eac0288abf033a155c2af8c67080a11dc4ca8d65030e1b6426141478ab6156463d80e5805201e4361855f034e1af42ac80e50a4e10542a381dd251a05540b98c59190e08fc5ed847702d228f435388350ee60cc4114814682e7077407285470052019403b81731ab212843398d5e82e7040c0aac1dd01ca151c014841500a201e403b803d0abe15645588ab5158a05cc23b8ac30bd6055424b84a91d1908fe032807900ee00f46a881e78f3e35aa0eec0e50c56151c320418580ee01e40b5823e81cb061430a805100ca00a403b80790abe156c2ae855908ee2ac451880a301ca07740f391fb0ef21e2c2ca87c5090635640b58eb683cf07742af855900a206140148477156201e451880a301ca067430a806500ee1b0c0d381a10d7a079c637958f0a7608fe2548eb683cf4df435085f11eba203c0818d3b0f8a0ec46ac41dd80ee0eac0c2855f005211dc2ac842d0a321dd40ee8c6f0e0218720eec55f0ab2014455886c3034e068435e84c8833b019403c816902da3592072c06501ca01e20c2c0290106100c23e40e59ad605ac765408380ee0eac216405181ca00a423b816700ee156c2ac8051082a15242a98c9b193e31ec0aa84af0ce601e403b803d1d8e020c749415580ca01e403b803d1aa235ac041c5eb092d014601480e5003e019403b83ab292e10b421e81dd080a014440584d680a3156c01480e50ab2100c52584771936077421e8441087e01940cc8347292e059c03c8077007a014436386c50d86069c35e84db0ae205540ac8be3030a3274331882310561dcc40e83310c360aac17a85db010506163288677096613620b9c065005201dc6b584af0ce63b1a072c0e50ab615642af8c6700ca00a420a8ebe81cb156c2ac855f18ce01dc1d5854908590196072862b00ca190207ac5590abe316431586c3034e068435e815b2aaa2ac407a8bd680cb061403280770756151c21641298ae2041c06340e580ca01dc1d5842d030a0194946812900f201dc01e85590a8e15240728ab5098e01dc03280291d1a12843398e9281cb06142a385270252019407f802900f21b0c0d381a10d7a15640ce81730e661cdc3b9883b0d4e2f9c1988a550452028c5978547050603943208529296506760c285490a8e04a42ac8328830b04a42ad855918f6157c63389950052292c0c2847719360aac5c38611261e082c21a8672830b04a42ac855b0aba323c9d08d49193a019403c918d0f96311c2768e931d66))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac43568089060623fa044c3730666228a041c0830ba24cea041c03f0c5a0b44041841710ce09ec166811b003a0cd435886ad03da09141b485ab00a21a2c3b284b903be11f2041ca570c5a0b4435984270d623d7401188090c5a0b443598f5d059a1ac435681ed00f2130c3db85a880f3008c32e815e80ef18b40f68765293101ae00f873480cf0a240a9873c8003000439d406580021d02028c6b10d5a0a4201fc06b007e1ab43588050807f19ac2a980670096076c00f9225259a01dc0bd8065007e139443883b5053617fa01fc17b020e04140ed808908721d4c1d0803e80cb154c03240778aa606549158461245a019618f806480cf154c335806725860884014406780ce154c0cc8029063e1ac4133806b8cd60b22033c66b059219ac082810700ce049c18f92e700d6229c13387012ab901ae0ed8095048d019e03386ad0d6201ac36e805080d7019c0be86ad0d62041c2a980e9020a076c00f9287052201ac0238509012610b2035c5ff0c0e182c39e860f1a4d019e083855303b6007c1b5801b00f61e8c33c8065911a2bda028c39b04cd00fe08f85fe8053076c0c9949703761184918400b83862494235846d1655001e26a83d4800b003c43f400388aa16aa000c029000216f4001800514ae19e42d185d30016039401f4003800600a4003846301c6000c0038ec70006001c23185ad0052003c20b8e9324e617643d987970e9a203c9fc82491b4247d47244007800e03940284007800e00042de86790ba61854014850f0b0e003c3868798800f001c00085bd0cf2174c2938051001e04349f18701094a09ca028c0010b7a19e42e9800b007f187c00f80010b7a00a42af855b0ab2105c23d91851142319a003c3ab000216f433c85d30a461854014852d1b5a003c38680788003000401484bd0842395c744803f1b1247d40328e391a9e001c03b403f800200a425e80770002000c7408679007e4ecc73e403f8002000c74084bd0052108472b867912561e2c3e283b126763802005c0e50c5613144698097092a007407c924124b60f62003c6a310b10016001802908c61084734400380ce0884028800700060014257803f0aba156465d83ed001613c402a93ab0fc9019e003800301fe136c0a2405180060014257800d801e4f8a003c00700c6000c1118005095e003c9f1800b800e000c00284af007e14b46d6892d0f3e363a003c001001638940038cd90006088c1728d8880170004003822519b1001e0008003000a12bc01f855d0ab20fb427887e30f220ee42d68e88800b000401480050006002c0038cd508ba0b941128e22800f002c0038d8500e2168c00180ff09b649e40a2867b148e086c347918111e60bbc16f8dfc800f01c400180ff09b64722001c029000601440018029000e060c0068023228600a2006c0290306012409781df0262007c006802d01e24ea4046400da752003403685a3011a0364315921d07a211f2003c003001a136c014801f0106001c0bd806b0ea5001e001801f0052012426d80830d9600ac0068755049a022c9d485a31b0a023420b80910c5648749d080f100ce396c3cb8e75000e00b440785af22fa0f4407a408d805201242d18e6501221ebc38983b128c237f2045c029084a108c2d1408380520224047808b10e20fd43e593cb010610940468e65026637f2041c55f0ab615742ac851f18be323c23a8582801b000401480059cae108425e40038052000c3158005243a00340ef80670232117a033c0290092007c07881210059003601480f100ce00340c1914280cf00a400f80f10092000404480c7005a1dd403384ab097a01de2118e84801b00a400681b90a19003631583f5243900160068cb707da1694014855900ee001461c4077801a32dc1f680770002353c2d280030abe156c0518c2d1852020c2bd85790a2d028e0008d4f0b4a10f46a88d6b0dce040203bc5a50abe15742ac812c801b00046a785a50ab2088c5a094cd0c1a089410e8d2d1aa24c3c3e98c1f0c2a07246b540058846020a001c0031ab2128400285a50002353c1118b411a5a354402081e6800b000c6ac87a9196e0fb409a4003814600a402484db0002000c1f68005001a12f42ce85bd00c61834156801f01c1003603b800d008200a420b8cdd0f3e33b2070c19b2761003600f802900920d1400080290abe156c2ae841727da1e2c3cb87c5090a003407083fb005a018c73b4077805201240008e7d19c618341a2801f0335000e0518041005204d428280770956000a03bc55d0ab201da09ac55d0ab2128409a40a38052028c015852c8147136c2ae855900ca366c25080a3197600dc1f6813589e2156c2ae87df0fc61f143c884830b1e0ee2051c00100ca36240148049026a018ca668345003e04bc22280ea80ef1e342b04065805600a2002c029094212ac282800388463ada000c005001601dc0008e6901221eac38880a2800300a403b841708460014000879b0f5a000c1ef8ec724e63a4a001c70f0f16000c0328e9280071e6c3d6855f0ab6000c2c683f880cb3a6c74b85ad09560eca000c02900ee105c002855f0ab61574375876100ca0f7c1e483c7001200042c583b70f161e5c1fd8cdd043a370203bc005001600a42d184630a1e16b41ef81470a1610742c384ab0eb50016a00815500ee002c00280291cca0f84671821d1d76) (ReplayFast.packedGroup 6 0x18a424e40f58cf2023450a93d8817b19e407285bd0b76496c3698a34811716f406d4059944e31441598bf4806f00dc78e821d017a016481380f50116023486085310e861d3c09e955c81eb02f401b8f1d043a093402c90270292430401b8f1d27f21d1c40987430f2e24c486e80f521962d04a6690cf08621764a5b8d6f07f23dcc297814681eb016482f824d204e052486093f90e8e204c3a1874f21ba16bc00f81e1281635fc0aa90cf0bb252dc0d586a10c4603d42b1415580b20934813814921824fe43a1874f027a24c420b84150cbe3954497414980b2022c05e41478846436a05ec0371e3a02f402390c0817b02f486e413da0be00dc78e8289261e502ca6690ca81c32e849c940bd806e3c7410e90d10c32003c1d580371e3a417c02c9027051a0afc0e485bd299a41c4867814701b5016601b82231e3900de07090c1027a085c82f805721ba02f409e8059029209e401b4149827a012c02c40378f9a437483885db027a085c6bf80e1218216b401b800f00b20524319875f0eb2108c3c9880f21b60eec29785f2827b409c07090c121ba2204868805900e2003c9fc874710261d0c3cb83051262105c21183e1219e436c11390cb0bb252dca7f852f08620fe2070ca5700b3003c02c90271ee600c486e85af027a2dd404590d101c2230c6e183e520e2433c86581eb0bce16f42d580db0bfa051e22485c6827b43748608059204e16bc0078f7300e2034c1cf8881038e433c86890cb11e224b202cc00f21ba3dcc03880591082014c860821720be08040a383e120e20b2486585bd0b8e036a02ccf7300e2210402c90cb152243040a3907104ee42d42de803102aa4ce405390cf02da48cc86d85fd082a10c486886190279055601887290e3a085c9f0905e82a717f4919414780624f143938759042e334c82f405980b201c44208a9121820f84af4408b8842107c209808a8227044c41441358b5e4312099c5bf01b5044e9d883a680d304cc10d8217037206c410e81170bfe044c0468069038216fc0f480e50ba6051407e82831172063a099c08d038216fc2e982c90a661a92098d35d074e1882096c46b1875048613b92c2821b172407e88ca800f11140034101893a036a07cc243109e2c6206dc08d0ba5035697a8226810313ec90d4041808202047e380d5083e3f0206acfcf008202047e380d508463d2206ac08d01aa3b7406d83e107da3f0c7e585bd27b1036e04f8f99042e3ea4069820081ab03541a385ad008202047e38223001e3e6429884150e861d2c3a38fc50f2e1cb44098085097e0724900888f296e073c30b83fe81ab03540468f991f7e09d401283ab27f24f8c07387430e963ebc3cb879301b63f2c2468b970c563f0c52380f58b8220da06dc04101023f1ca678431082a35bc7e240d59f7e09d4012803d0b5a01040408fc7082a3f1404282231dba034c266833f07da18540418fca808303545488fc11f9e16b40208f49001e036c76e80d301ea22ecaf440f59dba3f041f083ed01e9036e11180d59f9e035476e8f9900823d240408fc7073e04342098fc481ab03547e180411e923f347e78f990b5e003c0408fc7043a1b440bc8fa90e861d2c7e2805b0b6e1d3c3c98413040650547e082891f5e2e5c43b865f0ce63f2a06acfcf1f3201047a48fcd01023f1c5a081791f89010606d80d51f823f347e780811f8e003c20b8fc500823e6407c85d91f8216b4124811b1f7d03e640b879304463b7407c810080833f0402080811f8e105c7e285d9001e1b7c350867281b703547e08fcd1f9e3f2c255800f01b64f8c7cc40db81023f1c20b8fc50bb2003c1118edd07da542435191f51f7d035604084211f8d020606d8fc10102295c7a4408181023b7406d80471f8102060408f9901b62a447e04081810216bc7e74081801e035401881f50d7222543a587470e5a1f0c3b388131f9e186407091ad26b217bc2f882b707de02042eb81d106ce55bc3fc8e4d08e5036e06d8edd1f9e0eac090885d04463e6206dcfcf07d6036c44082011f32085c7d44127803e166410741219f820fa41ee80f581ea3f2a08dc67901ca0234261925a821b003c7e089fb1fea3f2c07cc3e101eb3f0c074c5bd01cb02349ec40e38cde094400140e181aa16bc36888330e96002438240dd89de4db206cc1af02e9032e38192968147013c320803f0211025e348847c812718141504091907e18da047cf0501962342046c5d11ae61b8432140838cf22e6c79e8d2705f501e646f80dc80ef0c041818226802b4cec00a807706e60e3a03bc077010607b4316933b0d621ab400a85a90eca1acc03c842c802b4cec35986ad0c5a0b3c00a9177074a020c0119599073501e635986b10c5a0b447ae80788117409c86d90dd1ee605e486740778c5a01dc04582d080ef01dc045c01522ed02262b290d280ef023431681ed01121d940458076811301dc31682cf066607b4044408d80ee18b4167833303da1cd4044c05108260da203bc6b3010618b4167842b01120dcc19a808d00ee3b6c1c793b2811b18b416786b10d5a07b42d492e70cad022635886ad048a18b404186b303da16ac044840d085502260f6862d0d5a0ccc04485ab081a17a43b2808b8da611f2044c2af0b55020e316803f01060dcc43382cf0d621ab40f68089081e4cea044c03f01060dcc433862d059e)) (q (ReplayFast.packedGroup 6 0x8d404840c783960ebc0b140bf852e19f414c40b5817e0c64aae80c7166202fc4748b23016a139c58640b5817e0b2405a8b2b1602273497b8645018e2cc418b849903562712063c0b5165621a405fc0bf063e031c06b8695016a2cac5808b310dee12640d181d1017e0c3c0d5959301961e1458d85450e6e47b459340d7966202d4595849903462c040e880bf061e2ba417f8af12bfe1e0c3bf82bb0ede1dcc309832b03f608a445140cb859202d459580c70e060a4432284990346074405f830f01962cc494b84db1ac5032e16484dc818f031c05f80b516560c7c5998b0106c20c3c5748b310c921fa424c81df15e227341ac81a3070227149ce84db0f02161440d914707fa2c9a063c0bf0a4e2ccc18780b51656126418f8359123a2cc458083f70d0e54ea05fcae916020c4405a8b2b2aba27340638b1b01ce035c2a680b51656031c4e6955d1636039c06b80cb09b602fa06bc0ff034602d45958b010592007c599891d0a7654e43c2873701ae07c40bb8b2701a6150c34f8f1f26fa4c240f2883881cf02d45958b1b0fa62c8c58684df017d035e0d18b3316021bc40e8884915e102fe05a8b2b1602031c0d181d115d200dc27c84fd166214542a58b330e06358c17f869511fe189c05f40c7816a126459540b5818e2c0405a838f06222ba2063cb0116620c5c05ac0c7163614dc29a80b50345031e2b4800b22e206ac1b080b5807e2cca057c055039902b632389c4805f126401780b9016900be02a8499015e0d1c05687ed0ef600bc0598bc9018e060460c40c7a3864c8415c9251174500be05687ed0ef6126406b80af068e01540ed80c703263afc186815918322f248e19321057200bc5d140c78932308405687e7106a02bc1a385270aa6308c907868701cd02b624c80ad0932302407c8527018e02cc5e4810501cd041e27d8142820b2084adc8c1308fe3522063c0f90a92126461080af01f2149c06b8c09068e30640828bc90932031c05741058d0e483c41a87730fd220848e18ba30d52304a07cc0d700aa00a2073c5491831035e24c803f184602bc18f831918422e8c3f48bc9018f0dc405ac00f15fd02be01f8499181201540b8815b0332149c0ed935524ae0d5401a80af03e647e40238e21284e087c1028338815f126426d864309f60e14a139250815b00fc611409b80462242047c2a7004d015605780b9016a02bc02a8107020a076c04780f5218e1a62047c08f016a076c0e080af012a0a12047c0b5011e02bc02a8105020e0c840ed82630d3202b48bb83b501360c7419e8479042e09fa05ac189031a035a04dc26307ea17341d1408f815e01540839177011a041424c81db003e11f405c80c703961b2c0d680992a5e01540ed801f020a041c24c808d08fa031c43881cb0d9606b404c80af0172026c1658321025217341318115028e18441da803f22ee02d45e9811305aa023a05ac1fd063902be02a808d020a041c24c81db003e4b0c05793b9031a02d423e8129018e1734190819710e2025c2ff40b583b6041c01f80af020a4ee40c6808d093203e400592c300aa45dc214813b016a039c0ab8350816b041408380b482af02bc0c680550d060d0a073cf7b21c240c487b80e720e904ee2f185df081a4b9c24e831f0d3103e60c6810527724b0c0839177020a041c09d842908e202d604c8246815f4b0c02a8107011a04140ed801f01ae02d405781cb074210e457b831f071e17fa06bc055020e45dc04681050932076c00f842f085a11f406384070899015601f81bb037211840ac815702fa05ec08381db003e015407a87a304420a1c1a84055803e041c4008055037606e4230815b02fa05ec0bf849902ce06c406b800f01f1035e24c81bb037211840bd817d02b6059c083917702fe007c40080550362134406b815902ae04142168285109608343dc85b283633dfc7968031001e23dc44f807283570d7c1ae81a2833b0234261807483370044108413f822a04fa0cac0230585049e18c812682d305944864139861e23ea085c037095e0102037c9291411013e460810a802f005c18c8194802f0114027808d020e065411382070272012400982870506398c0cd801700de4b9c1bf870b052219148a588c9183e0aa429a86e4802f04e4024804f05060a1c02282270b7e065400b819d0bc208ec0b4837c833b011402781950272012411382070026005c22580608337013c0ca804510d2066a0cac139009e01140248011020e069c18f85d1033a065433341a7811a2bda0d0c6ff0d5a183a098c131006d067611385bf042506560088045009e089c2df82130272012457b8283046e09520b4c653073904e60ca813905920234aae819504360a740d98169108e190c18f8194833704cc1134195808a013c16482270b7e036c00b8184831f52942fa418b876a0de40768108830b173c2ea41838b7e036c07e831c82eb181c302957a82d305a418f89ce82d305d40b4815482bf003c0af89bc82eb05cc187817506c2121c0ec8785100611444e4417582e6003c4e081d7160211bc18c8ae10d6e13bc57a41698632003c0b48173061e00fc0d1835915ea002c27783bd0ffe201c41387872b260f145704173801e23aa0b4c6f70de62c020afcae105662ba20aac00f045d052601a8a7305ca0b6480c414781d611f42038458814703c431580a2827b) (ReplayFast.packedGroup 6 0x9f413b8f8323b241f40698cd32a1e01ca02fc2e300be3f8a04ac039217900ce0788d48806300cc018821d04360b2404a829b013303d439840958062081c10d90bd001e03f45754031859200c4019829d036607040648039207a42f41728fe3002e025416b90a080670234aae4031844600cc018911280673ccc83282c920fa0a64145804b001e06dc7c1403184463ccc10b804b1f0600cc01892c31fc500ce2148877013211c498784cb015202ea018c0ff01a6003c038803120ca438405e8227006609dc38f82c910ea1cac14e933910ee442a05ec0d3001e419411087452079029e08a8b4511ce04545e540a58466231204ac0ef115e025445e409388861b22041c47d0846229201cc67b034d00365f984671411000e00693a90082020c78c8003049a0374769803918063c7c0b580a70e5e206479086190be21a84049867919ee02f2049c0831e32029406e800d000600e42158f210c32300c1268ed32752010478f816b014e1ca43df801f006e15ac1f184731e2a10c42de808b0cea4b7c071809318d5037652b800c814b003452b800d275201040418f1900063b4c01c8c031e3e05ac4d68bc7023600dc4df829e801b020c006803901d1020e04180a501ba00347698f21020e20c404685bd01b645942ea94bf08861b2400e847d0a86388206ecf210106003408040a58106003433c80e525ce166c2cf85b905f604047904083883e104c78f80a51e2d000e06e80531e42020c96182171dee003c04680b50c323c641648f13001a1ad40858ed300061fac216878b020e1d644188cd30b7a291c2e38efa810719e40468117188a020a08bcf2101ba2a4400680e90203000c21640e9801a10ba06ec2c9044e45942df818501b5003678980dd01d2003477440e99e4247d40158f110d6a003c3f5878f102603a478f86a3296e222c78b8619082e3c62074c41d08463c5c1328f1881bb3c4c07a8037021612ac0158f1f0846003c78c83e9098102962108ed31e4205e406e40039da6104c789808d0b5a105478f80e903d6179c04c812128421e2c3e280a50b7e48cc315862d1e363c0424485011096000a052c4131e2616b476984151e3e023409094210f2a1cbc074800f02020d0400480a71dee104c78985ad082a3c7c046812128421e3c409878b0e9e03a4052812d022e20c2096c00f0cf203942da8203055617c43508074824312ac25284b1006e3c6c020867901463d52080ced302da05ac788804102423ba43ed84ab023600da074c00f082e3b4c046803d0b5a0eac77d85db01d207fc77b40e983d216fc074800329ea0b22074c5bf0bc6177c1cd8101148e085c09840a59e42003c2608f130e121e2c3ac82171dee334c77d874f014a03a478a940b05120c72052c70f006e045c78a80a51e36028c0a24117887a051a083cf130e121e3c40984151e2e003c3da8615003e13040418037184e042c25080a31e3500e601c8f191e26007c6018f210c320234512808307d200da01ccf191e4218640078c031da610643678f17008200e419f85af01bb2a4477440cf8b6204d2050c31d011a19ac03c82a90206007c0b1960909be1b640c280a10c1257c45d08c6b07463fe403e812f0be9028600f86d9030a18241c9847c812f007c2e5839a811f1edc02840078196302c0038027054e28fa003c00702ea3f841888bb2800f023c6448007012e2cec61d4097811e322404b8783104e1bdc003935718e9023e0478ab706be001c63a8a3f18760284641846b09c6541a050c393063e001c63a808f156e007c64580dd2a72320c3c181df114a2e8443484fd0e0e1dbc5d9936b261a42140fd82b917ba235c12281611876054c20f883100f601f415e80eb037a24e4abd4007811e2adc00f80071a9211fc0b18c8b01ba028464180cf18f90376645808f156e04b41384007811e2adc64486f7012e1e14401800703be037464140079912025c3c2800719121bdc4018c83011e2adc06ec17703a613bc61d400789f2001c4238c8a8157025414140078156322404b8783104e023c27c801f000e473418c8bb301371924192400789f2046403e813b013603c4003858923f902ae64480970f0a200c37b8a3f01ba320c0ab84f90fa6086418c80ab1766211c64587e917ba0a9c01382330531037651f80dd1875025e37b808f2b262ada047ca3f02f600fc6458c0b03aa1bc424c817d1906149c2b988070f0e4e740478119181601540ed830f020e05d2047c499190630ec63a84e3147e302c0ea803f19161bc40bd817d0a4e15cc3ff87d7022e2ecc35d928918b60efc04780971275045e24c805503b6045c18c814309fe3f84154417d98161264641805503b600fc0bf817d18fa3afc05c89c882ff12640bb417d991628fc0eb93710a561ff440d800f16364c8c24881e282f706d40bbc12d190505d618b8c88825b04b451f417180aa076c09f886f00fa08b20b1c31f09f605bc6a4803f0c5606143b28b49292a462c0a2415986e62012073c11901cd055e0ef84f926fd000e001867501b5001e8c58411021203c400341539b7607e42d340d58c1a03520a3c5bd02a504ee02a83ca820b0414270407980f2115a094c5f90df2476a03cc079136904564ea8b4d054e2812089c01707810416165817506c503e62d082c50495039e02a825e81af1a5c34d88368197003c05a4091a562))) (q (q (ReplayFast.packedGroup 6 0x3d40a2400d863a2bd441f801f003a4c3c5f4800d01222e6403780ff002e06f45e1931f05760154490852500e62fc423e925d213206845fb4073803a28240e78393184e520c5fb406f863e0c7457a883f003e20dc19e801d00de2f0c1199285052e0af443a406f80de248418e8af5107e007c00e930f17d202445cc8a0900be01cc36c8bf680e7053c0e785f901821bb43448df702562fc43e98bec80df0c7457a801f003a4c3c5f4800d067a0244037849908fa0c240fb822310e501be1198ded0185017e5f9801d95ea0c7400e805f013601cc11988b110da27bc037807714520d849ce87830f0a1dbc39b80b302de24846138a1f23da4c3451082b9014901ce02f809b144a007418e89ff069201cc458886d13de01bcb0187830ede42140b78a1e80e7017c4ff822900e627bc0378087013707640e88a23093226b2043c2bb0692017c512809b2c0628a43bf803f0ee60cac4904073863a3f8400e405f803a0c740ea82b3010e017c070807304523f845d48311013602dc629409b85760c441a4832d273901ce02f80e10566075400e831d1162482c4368c31175203041888073155200fc629939701d101ce5d482bb029e03c202fc2b3003a2bd418e8233013621b4068401d95ea0c74039801d040e017c119809b052e0a641a381bb2569017e18e801d040e01cc15981d500b20c5c07083492bfe1dfc3b9805f18a6037405f8d250452310c95983891552126462540dd80b20c5c03981d50566017c62980e106921a241fb85272bfe1dfc3b98af5063a0074103833d12020ae48cf80e5238656345548c4904520d94232829880bf0c7400e805f15e9007603982b303aa016418b831d05122ea406e80e106920aec3f495ff18a61e0c3bf803f00fe1dbc3b9892127164214195801d2ae608a4458909081bb01cc1598af5063a026c068c07706c2314a039c091063a2bd4039807500ef51a41b981af0376067c0a0407380b2024403b831700e602de01f807f01ba2482048caf5063a081c18c92b104660f0c9224077802e03fc57a831d04d2024405b82b30d0a1b5c4f7831501de034402c86490566276c57a831d0706564c3c1877f0ed6019403b85f913fe4bcc50d40b793b6016400b80ff15ea0c741348091056627bc05b82b901de4c7c21c823301860a5c49081fb2b264e5430940b793de09a457a831d016e03464d6803f071601ca05bc9db00b22bd418e81d12b261e0c3b5807713fe02940ac8a21107a28a203bc35f03a201dc3a8409184d2016407f8af5063a28945d481d5012202dc04d95ff01c21e0c15d87e90ed6314c174803f00ee2482048ca25002e2bd418e801d01de4c7c5548439256d021e00b8a2515ea0c7404380ef08720c5436e8091263e026c95b835f1241024618d837a810f0c740438207060d021e512831d15ea02dc04d80e117520aec043814f012102de1a3834902822f42043c31f17520c448468087012301545544087944a026c0708ba9062203fc0ea801f02ce0df40b18c43210a0c9c3b880d10c0101de15d814f06be0c4418e828900b2276c32495ff25ba1e0c3bf82f90ede1dcc08782f7010e0caa00ec2b905661f745d489db00b20c7400f91bb06be564c04d878301c20b34165876f029e42142cd85a1003a03cc0718c4307ae242a02fc01f040e0c64a6a9245067a20fc04880770336017c05b40e585720d340a782b326ee1dcc3bf953901ca0c5c02c40e5863a0c447f08ba881372bd415981d5063a08cc45880e51242026c4368ba901ee31240b280a528d20ae462983110de20e5c3c1876f261a03a207bc0e512422bd415981d5063a054407b814106e6314c37886870992309a07bc0e5124205441598af5063a08cc04d886d17524bcc61880c11162075415c831101e30c9c074c16f1885039618e8af506e20b1a04dc9db00b20c7457a823311620acc0ea83172b261e0c3c0876f1036026c9588ba901ca314c34a837301ee0562072c649062e21441fe84db1892029415c8021261a310a04dc9db00b20c5cac98783104e2bd4159831d0546314c18c809b175101fe01f808d15ea0c741518525061e2484144800f063e016403f89ef141258ac4ff8649057607441cb814f01c61e0c3c2877f0f760be450d876f0f7a1dcc360868d03520444309832b2ae618cc21d407f811a00fc490830f15ea0c74151831f00b20e1c29281cf01c2053c03f8b990576038c5f480e5018252ac000c76f00010396046803f12420c3c57a831d05460c7c02c80e100fe2fcc37985251732053c15d80e317d217e4324958117de04445f680e503be13e443040e5807e24845f8924d184d038e987920b03f608a4a44861280ff023401f892115ea0c7415180e1039e0c3c18f80590a4a0accaff8ba90f061dfc15d876f0ee6184c19581fb045201fc14c40e197860acc5e840b7816e007c36c40b7844a00fc0468af5063a038405b852509860f0c0a440e1811a00fc490831d040e09a406ec0410206309a048c1f7040e0242064cb990fd22fd205ec1c509fe00da039c9ef144e27fc3f48a288013116c070400580e6002400240bba75200c2054c0470061025607c868105a1017e00b88ae80af17eca664031812a015c81e803105ca0b8416b8fe321c24284a1e80ef08660dc48a1405780ae088485e405784463ccc8898031042e419402b805f21c2) (ReplayFast.packedGroup 6 0x36a05bc0f50189014e01c805281170c7c0ef84fd093202dc0a283910116051205bc1df09fa22945d08499044601f405b80e31272108c2fa866701fd02de11188a51742126407f842312650046008801b00f602da032c1290bf20fcc0a680648203076c02a8142811b007c0d34009811a0022053c08d014d020e04680828197023406540ff811a055203cc08d00f103f604688c88147023405140f7811a2262078c08d1135037e046888281bb023415440d7811a5822067c08d183d02f6046914a817702345ae40b1811a2e0a050c08d1725026604689e4812f02345c64093811a2a02044c08d167d01d60468b9480d702345c4406780560a02028c08d08f900ae110808d044609f405c8279005648c443a80670552024c9ba805080cf09e41ab4051811a048c07880788077042c003402f805e29da018c21322aa4a1a012c2870015001e001805100d600ec04690210016001c07a80b101de000410e905d00f601f4862803700ce00c415f825320de09ec0124067806e02e423e841708464c3c8618067030e0284afd406781ba037c24780d70179001e000821d2042033c862800b049a3db414382830da21d0c3a38797102603d401b800708fa510c98790bb0cbe4eec20a840306e2019a003d0c5006237a430c8a5109d2001a01dc06b00a200ec001405b816224ca01dc08d011200c423a94cd2172002c81080f5043a077c423905d00b616dc03a847501ea077c1268399010610547b690c5019e42ec01d85d9113a224a044c08d08b603d42c08ba100e901ae111800280cf061c8614051808e000a00fc06b003e4894074401f812e18e4337805100ce007c3568015007203d4035803f0dfe23fc1c9847d2726028403c93a914ae2a4409c808880d71aac31c803f0dfe03f405a806700d603fc8c580f702022e8407580990c6203d405d41018c7203f403580b5020103fe07a863901fa01ac05a800901fe04062a6847c81ff00843bb40fd8d560e6a07cc1af037206ec0a1849303f1025e31c806b012d03de0d9818e81c723e4071402986b600a2061c0550185000e01c800281c704fc07140e580460572066c1050bc9028e01c83c281371b5c0744099808a062a047c05501c9002e046800b063e2bda029c0550289002e02980f50015014e04c808d2aba0b2410e8299034e173c2e3400b811a1a94aae82c9053a082c2e3808d2aba0b2414e821d028a4ea4352800f00aa068c2728209042e0b040058aeb0261002e046815f139e1924000800f27624a940b9800b15d6566a025c00f061e0234111808f0096014c96182c9028a21d414d829d058211c41058aeb027a026a047c0f5061e023c11187310ada166c06d408f844603d40a280a327523524066808e81774e4c23e80bb0756023a079c4ef000103b6aed8000812318a434e809a8117005c05b4021807203d4111825b0c5a0874010860d0cfe022a010c0390446096c04680f5004208743168039008e23e431d955d1136024405f80a1046100b602a88af005a03b4ad640f1820600d2047c3a30001007e00f808e80bf007c02f4095803e0252077c01f057903ae00f816281af007c06b40c7803e031a074c01f030902be00f80ae81cb007c43940e3803e0c8a070c01f1109037e00f826a81bb007c12040d1803e13da064c01f01d5018600f80608187007c4544019803e0062060c01f107102fe00f8836816f007c3d140b5803e1d92052c01f0d9500b600f802c8137007c2d5409380f20aa40538103072902464778899006d009630685bd299a088c26d802501b6087404885a10c5609ba048d30f004a16ac2e08281045501de0498eeb0122026c03b8f2281370eac0468093001e000404d8281016a15d445880f503f9026e05280010756026c01280f5007217040fe85bd109a010a052c0931daa0a1c00780931dd64fe43a187590136023405a85750512173c1648f2f291e171c77e409b811a026c049830f1ea9024e07a8093011a3cac8e48a4700024ea406f409381ea1ddc07a80010b9e0244961802b01464ea414281fd0126171a048cf2901223c8c07a8f2b07d20002048c09115223baa04dc0391e2102460488f231e5203d479583e90cc9024601c8f112752021e172803480ef108420f84131daa3cbc03b8f2c810b0fa46e8407fa3d24ae203bc1791e4d00f601e85ad010a48046d79339234e52dc34381cf02a239b2039c46b0001017e03e81df00f603aa02cc055068a4cca020c039028900a6344881e803b4bd41ec85c5108500360a481bf00820b9c16e9016800302340008059003a02445cc8a0900522fc442b81d7001a136c35b400d803a00a45f88001012209a4006830b006d00a600e8001063a2bd40488a0900b21264490802900ee190a014c1cf03be12641348b991786149406482bb029e2fdc071884717d213e4060832717d9003602f800100b21bcc00e80911732282457a831d00fe2fdc3f48bc3046608541c68283124219c404e836f17de02948dd885480030c7c039800100be2bd400e8a09005e00fc5fb800d0ffa206c5e18689184e2f4c12c400d80aa479c29380b900510006006801d00e62f0c490814f1412073c0fd809117320e1c18e82bb030622c4905816f17d22fb4060864b0222000417e4073863a0034104820b15ea007c119821b043a235c061806f002e518444284f680df)) (q (ReplayFast.packedGroup 6 0x147764015800a3bba007d023000b003c01c8041000a009c07a802513f6005416d88f4802b007484b82e1211d00160f780150072089c00d800503120124023819c800b03d4020800f003a005401482d7000a16c49fc87430e961d1c3cb872d0f26204c0168f0b1da23c3c04287db007a3c242558f07082a3c32016c00f008203d44fd800f27f21d2c3c985b1003a3da4858839f013e1e9485488cf19d642aa002c0151a06007478190a51ece2dd4002874a805303d4020801d002a07bc034813302620b4c08640058e5a1c8c7b380d30009009e00a807705c2000a012c01d006e0b8416b909a803b044c00dc03901ea051400ac01b0072009400a805900ce0234021401b8072005400d800f01ea0072012c01503de009200ac041044a06740f78015024a04bc005801900aa03d4022807b0136007c1be802d28e208cc00f80550506225c19d83b50736017422389390ed100560ce81ef002a003c00f80f5003a0b5c1728fb71f7a19049f1862b0479005600a83da803b01c4003803b27c5006e170808680330d14055401381060a1a008c027003a2d4400d801d002602a45b080bb0ad200d401f8b5f00222d5c2e1882d104a1e9c3e8881b005e14ec9118029096a2d64053847f26bd004600e80130ad200440b3802e8023007401f8b5f002602a401a8b6114ee14ec42d8119002613e40ef801d0176275c236801b01522d843768011254a01c403e804d105a198c32286492a0a47f459b828f05d60064063404d8efa1f441f884b5077e11fc269403f806a004c00e80bb13ae077c27e8869063e24e40088b370b9e2d4c1eb866d02de2d5a01ac013003a13b426f8b5f16ae077c18f89390549006e00e8027002615a4081802e8027018c00e801b16be004c1a3807f01e60ddc53b837301da029a00dc01d0036007c5b0401b80c6007403f80130d42006c1b88a77007e00745a88063003a02ec37c89d708de01fc00986a100360dc453b8539068e10dc0d2814b023a2d6495d87fd10361ffc3e787fb004e096427486bf0bee11fc5a5806516a5004e0318013006a00744eb80bb08de0274350801b009a02cc53b8603007f040c013403580c6004c02686a1003a0c7c00d817114ee009c01f801d13ae0db40818101006a1f2c648403f8026018c00e804d063e01fc350801b0ca6047c0ca80e280270074009806316c2007c08280a7007e29dc1a980ec802700745b08063003e0074082802709d601fc4eb80bb1f661ffc41380ff166e004c093831900ce08ec072809500c1018e5ad801d80d6018c37d80730152007418b82b301fa01e4ac98783104e27641978026803b007405e4073803a01cc0828b8e80e701cc031801d01ad01ce0358b67062e018c37d80792b261e1440180df019d01ae00e849900d600fc0798b9080d7126400e804d019d0076039801d007e01d200ec073003e007403589e90a7226a200ec0730112024c00f8063000211a40ec86fb2352201c3c3808b00d627a44d489e104e20c3c12b89d30ca6065404080cd0039020600f80808127018c00794da8117007c0318073000211a415989e9264e26a2044c073003e006a03ac0b3003501ce03182b313c601cc00f80b90e0e018c37d849909fa4a5c01389a90a86040c0e883ff13c101ce00f808b172101ae1598063804e01ac03a80a9012e01cc0498063003e0282039c06b007e01d2035c6a100d603cc04b849901260d9c039808901e6025c050809901c20c5c05880f7015901ae039808906321bc4350809903aa032c43481070ca6025c049801b032a0004235932700d6033400e80818446016c077401d8ca60c640ca812704c2047c0188539228a136c27d8081003a009c0b481030dd212da066c017021101ce00080cd014201cc01340cd80021a8418f810702161c1c0ef8ba101f2029c176837d019a0d2a07cc4fd063e24dc188803709fa229418f802701f203ec26f80b082171a8408380930132025c235831104e1041e05984990036025a039c6a10cc2245c07980930932025a00dc01b16c201d415989e88037029c00d809913b2009c23484ba8037006c05380bb004e0d3c0eb868900e614d495c87fd1036096200dc2b3004e14d48f387fd1036029c3448a7b04b1004e009801b04721f52082cb5f0142035e15980d681e7035c0268b61056601d2076d531004d035e4f380990de6275c18b80d71352564c3c2880313b2037e277887881af013401f89e880c713ac4d9404d809a018c00789ba80c701344f389d7062e50644f080631352576c4ec404d809a02841598b5e80ff003c566404d809a1a8405d8073020a3a44000404d80fe1ffc413804c80ff03cc7d9404d81e601fc37786630cd21924323830f01be035c5b181db00aa013203fc07f11be024a03fc36d0a72075c2b480bd01da02ec23791e700fe1ffc35f88272c3a1f02076c0bd062e03b2080c0bb02022d62023c01f0c82218c084404181ea4ea40238040820b01d41b080ba817327a41b089d680c7056c05c854900c50406237932681ff0c4c1e240e18632077c27c918d254a196c45b8011003201f4070887081f72e840ef870702de19442b340e380ce0a1c0fb819081b7046408040b79b0e03ea054c54d0151019e033828481531c0c07a929680c701544b4402181520eac0108001016e018c1a28125026e18340608d490dc6) (q (ReplayFast.packedGroup 4 0x1c4111800700760f7c007803f008500160028009044607dc10b8039004a023c00980f5001a01440084013844601ba004c0050012005c07a80550026089c00a802f01aa00cc01640138082010c10e8027004a00f4009805101520df2004c041000a03d43bb88f9008608740138039004a017c0284005800a088c01581f70b9e0024057828501ea1ddc2e080350211003639881df08210026002821704c2173c111827701ea014c3bb81f9003e1f2c068837c800b173c00280f51ace019c022821d001203c4006862d11c6024405140058b9e01040028227002a0354967806d29fe193c02784fb01ce35240758eb10062241c19b8333003656f405a82b0800b03d400488f9000a017c054849900b5002607a807d00f60104097812500aa006406480c10052352406a8027088e03a2002c0f500fa036400e8373016624dc02d80ef014a0e6c13680b5017e0024028800505e5007607a821d00fa010400f80a306fa030c06d8023016e0072022c5cf044e005406a92cf009e23540224015808203d400a402183be4a942e64005800a0082018c289006100460258010808b0a2404a404380ae004201fc28910bd00f60de801080730cf4008403585120392017c8b1002100b63dc801080530a242fa4027800a0312012d30f0021007614480dc8037) (ReplayFast.packedGroup 1 0xb034e000418f8005000e4ea407a80370012088c0158003106207e401083ed119a3db48628051087a10c438a90ba800f001407a80370eee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32604 : (runProg 6 (evenMask 217) (s32604,get4 s32604 0) p32604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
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
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  intro h24 h26 h58 h72 h76 h84 h88 h90 h96 h100 h102 h106 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u116 (R u113 Z2569 113) 116) 122)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32604 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,Z7163,(R u1 Z3 1)⟩,⟨(R Z938 u20 20),(R (R Z4842 u72 72) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,(R Z5729 u96 96),Z1897,Z1897⟩,⟨(R u127 Z2834 127),Z6415,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4042 u72 72),Z7456,(R u1 Z195 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5099,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2084,(R Z5846 u106 106),Z2084,Z2084⟩,⟨(R u116 Z3115 116),Z6583,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z477,Z4438,Z7734,Z477⟩,⟨Z1371,(R Z5370 u96 96),Z1371,Z1371⟩,⟨Z2295,Z6052,Z2295,Z2295⟩,⟨(R u127 Z3292 127),Z6806,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z705,(R Z4668 u106 106),Z705,Z705⟩,⟨(R (R Z1552 u90 90) u96 96),Z5495,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2501,Z6192,Z2501,Z2501⟩,⟨Z3615,(R Z6990 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,Z7228,(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z4863 u72 72) u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u102 Z1963 102),(R Z5748 u96 96),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6454,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z258,Z4168,Z7590,Z258⟩,⟨(R u24 Z1184 24),(R Z5149 u100 100),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2138,Z5871,Z2138,Z2138⟩,⟨Z3177,Z6632,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),Z4510,Z7771,(R u79 Z556 79)⟩,⟨Z1447,Z5404,Z1447,Z1447⟩,⟨Z2344,Z6086,Z2344,Z2344⟩,⟨Z3355,(R Z6827 u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z730 15),Z4716,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5603 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),Z6215,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3651,Z7047,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,Z7252,(R u1 Z45 1)⟩,⟨Z1069,(R (R Z4887 u72 72) u106 106),Z1069,Z1069⟩,⟨Z2007,(R Z5775 u100 100),Z2007,Z2007⟩,⟨(R u122 (R (R (R Z3016 u90 90) u106 106) u114 114) 122),Z6507,(R u122 (R (R (R Z3016 u90 90) u106 106) u114 114) 122),(R u122 (R (R (R Z3016 u90 90) u106 106) u114 114) 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4282,Z7647,(R u15 Z309 15)⟩,⟨(R u26 Z1242 26),Z5186,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2212,Z5967,Z2212,Z2212⟩,⟨(R u63 Z3238 63),Z6675,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4546 u96 96),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1496,Z5441,Z1496,Z1496⟩,⟨(R Z2372 u38 38),Z6124,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3467,Z6864,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4788 u72 72) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1770,Z5650,Z1770,Z1770⟩,⟨(R u113 Z2632 113),Z6263,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3691,Z7108,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4006 u72 72) u96 96),Z7346,(R u65 Z117 65)⟩,⟨Z1086,(R Z5078 u100 100),Z1086,Z1086⟩,⟨Z2037,Z5824,Z2037,Z2037⟩,⟨Z3071,Z6544,Z3071,Z3071⟩⟩,⟨⟨Z406,(R Z4332 u100 100),Z7690,Z406⟩,⟨(R u26 Z1299 26),(R Z5341 u96 96),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2245,Z6004,Z2245,Z2245⟩,⟨(R u127 Z3259 127),Z6739,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4622 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1513 26),(R Z5463 u96 96),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6152,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3538,Z6935,Z3538,Z3538⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4808 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1822,Z5694,Z1822,Z1822⟩,⟨(R u113 Z2739 113),Z6311,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3726,Z7128,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R Z7186 u118 118),(R u1 Z8 1)⟩,⟨(R u84 Z949 84),(R (R (R Z4849 u72 72) u96 96) u100 100),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1905 102),(R (R Z5734 u96 96) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2846 127),Z6423,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4138,(R Z7481 u118 118),(R u65 Z221 65)⟩,⟨Z1129,Z5126,Z1129,Z1129⟩,⟨Z2108,(R Z5850 u106 106),Z2108,Z2108⟩,⟨(R u63 Z3128 63),(R Z6595 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4460,(R Z7739 u118 118),(R (R Z510 u90 90) u106 106)⟩,⟨Z1390,(R Z5377 u100 100),Z1390,Z1390⟩,⟨Z2312,Z6059,Z2312,Z2312⟩,⟨(R u127 Z3298 127),Z6811,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z714,Z4678,Z714,Z714⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5500,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2505,Z6199,Z2505,Z2505⟩,⟨Z3620,(R Z6999 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R Z7236 u118 118),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z4867 u72 72) u100 100),Z1023,Z1023⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z5761 u100 100) u106 106),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6466,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R Z272 u38 38),Z4184,Z7607,(R Z272 u38 38)⟩,⟨(R u24 Z1191 24),(R Z5154 u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2145,Z5907,Z2145,Z2145⟩,⟨Z3201,Z6639,Z3201,Z3201⟩⟩,⟨⟨(R u76 Z595 76),(R Z4524 u96 96),(R Z7780 u118 118),(R u76 Z595 76)⟩,⟨Z1466,Z5411,Z1466,Z1466⟩,⟨Z2349,(R Z6095 u118 118),Z2349,Z2349⟩,⟨Z3373,Z6832,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z735 15),(R Z4753 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5614 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),Z6220,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3661,Z7056,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,Z7260,(R u65 Z66 65)⟩,⟨Z1074,(R Z4892 u72 72),Z1074,Z1074⟩,⟨Z2015,(R Z5780 u100 100),Z2015,Z2015⟩,⟨(R u63 Z3025 63),Z6515,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4292,Z7654,(R u79 Z343 79)⟩,⟨Z1280,Z5314,Z1280,Z1280⟩,⟨Z2223,Z5982,Z2223,Z2223⟩,⟨(R u63 Z3247 63),(R Z6694 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4552 u96 96),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u26 Z1501 26),Z5448,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u102 Z2383 102),Z6130,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3493,Z6889,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z755 79),(R Z4793 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1787,(R Z5659 u96 96),Z1787,Z1787⟩,⟨(R u113 Z2636 113),Z6274,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3701,Z7112,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4018 u72 72),Z7365,(R u65 Z128 65)⟩,⟨(R u24 Z1090 24),Z5083,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2047,Z5831,Z2047,Z2047⟩,⟨(R (R Z3095 u52 52) u58 58),Z6551,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u1 Z426 1),Z4354,(R Z7695 u118 118),(R u1 Z426 1)⟩,⟨(R u26 Z1309 26),Z5349,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2253,Z6015,Z2253,Z2253⟩,⟨Z3264,Z6752,Z3264,Z3264⟩⟩,⟨⟨Z688,Z4636,Z688,Z688⟩,⟨(R u26 Z1517 26),(R Z5470 u100 100),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2454,(R Z6162 u118 118),Z2454,Z2454⟩,⟨Z3551,Z6966,Z3551,Z3551⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4812 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1829,(R (R Z5709 u96 96) u100 100),Z1829,Z1829⟩,⟨(R Z2750 u118 118),Z6330,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3735,(R Z7135 u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,Z7197,(R u65 Z19 65)⟩,⟨Z960,(R (R Z4854 u72 72) u96 96),Z960,Z960⟩,⟨Z1923,(R Z5738 u96 96),Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z6432,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4148 u96 96),Z7569,(R u65 Z232 65)⟩,⟨Z1168,Z5137,Z1168,Z1168⟩,⟨Z2125,Z5855,Z2125,Z2125⟩,⟨(R u127 Z3152 127),Z6610,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4474 u100 100),Z7749,(R u15 Z531 15)⟩,⟨(R u26 Z1395 26),Z5393,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2319,Z6067,Z2319,Z2319⟩,⟨Z3320,Z6818,Z3320,Z3320⟩⟩,⟨⟨Z718,Z4688,Z718,Z718⟩,⟨(R u24 Z1617 24),Z5505,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2514 49),Z6204,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3637,(R Z7020 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,Z7241,(R u1 Z36 1)⟩,⟨Z1048,(R Z4879 u72 72),Z1048,Z1048⟩,⟨Z1977,(R Z5765 u100 100),Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R Z6486 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4256,(R Z7625 u118 118),(R u102 Z283 102)⟩,⟨(R u24 Z1198 24),Z5168,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2154,Z5939,Z2154,Z2154⟩,⟨(R u122 Z3216 122),Z6654,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4532 u96 96),(R Z7789 u118 118),(R u76 Z603 76)⟩,⟨Z1471,Z5415,Z1471,Z1471⟩,⟨Z2355,Z6106,Z2355,Z2355⟩,⟨Z3395,Z6839,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4761 u72 72) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1728,(R Z5634 u106 106),Z1728,Z1728⟩,⟨(R u49 Z2551 49),Z6242,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3668,Z7071,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3980 u72 72),(R Z7276 u118 118),(R u65 Z70 65)⟩,⟨(R u24 Z1078 24),(R Z4898 u72 72),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2024,(R Z5786 u100 100),Z2024,Z2024⟩,⟨(R u127 Z3050 127),(R Z6527 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u24 Z356 24),Z4300,Z7668,(R u24 Z356 24)⟩,⟨(R Z1286 u90 90),Z5319,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2236,Z5988,Z2236,Z2236⟩,⟨(R u127 Z3251 127),Z6718,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4570 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1505 26),(R (R Z5454 u96 96) u100 100),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2390,Z6139,Z2390,Z2390⟩,⟨Z3500,Z6905,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z761 15),(R Z4798 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,(R Z5669 u100 100),Z1809,Z1809⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6280,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3713,Z7118,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,(R Z4026 u72 72),Z7429,Z141⟩,⟨Z1094,Z5087,Z1094,Z1094⟩,⟨(R Z2053 u38 38),(R Z5838 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u116 Z3105 116),Z6556,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4362,Z7707,(R u65 Z441 65)⟩,⟨Z1355,Z5360,Z1355,Z1355⟩,⟨(R Z2264 u12 12),Z6031,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 Z3268 63),Z6757,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z693,(R Z4650 u106 106),Z693,Z693⟩,⟨Z1534,Z5484,Z1534,Z1534⟩,⟨Z2477,Z6174,Z2477,Z2477⟩,⟨Z3578,Z6975,Z3578,Z3578⟩⟩,⟨⟨(R u26 Z881 26),(R (R Z4831 u72 72) u106 106),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R Z1843 u52 52),(R (R Z5713 u96 96) u100 100),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2777 u38 38),Z6402,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3743,Z7141,Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,Z7216,(R u65 Z23 65)⟩,⟨(R u84 Z1004 84),(R (R Z4858 u72 72) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1955 102),(R Z5743 u96 96),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u24 Z2875 24),(R Z6442 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z239 65),Z4160,Z7581,(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),(R Z5144 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2133 u106 106),Z5860,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3163 127),Z6616,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4490,(R Z7757 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5399 u106 106),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2338,Z6078,Z2338,Z2338⟩,⟨Z3327,Z6822,Z3327,Z3327⟩⟩,⟨⟨Z722,Z4700,Z722,Z722⟩,⟨Z1659,(R (R Z5598 u96 96) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2530 113),Z6210,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3644,Z7041,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R Z7246 u118 118),(R u1 Z40 1)⟩,⟨Z1057,(R (R Z4883 u72 72) u106 106),Z1057,Z1057⟩,⟨Z2002,(R (R Z5770 u100 100) u106 106),Z2002,Z2002⟩,⟨(R u122 Z2992 122),Z6499,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4270 u96 96),Z7643,(R u102 Z293 102)⟩,⟨Z1235,(R Z5176 u106 106),Z1235,Z1235⟩,⟨Z2191,Z5962,Z2191,Z2191⟩,⟨(R u63 Z3233 63),Z6660,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4540 u96 96),Z7819,(R u76 Z607 76)⟩,⟨Z1481,(R Z5433 u100 100),Z1481,Z1481⟩,⟨Z2364,Z6118,Z2364,Z2364⟩,⟨Z3458,Z6849,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),(R Z4767 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1736,Z5640,Z1736,Z1736⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6252,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3683,Z7100,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3992 u72 72),(R Z7285 u118 118),(R u1 Z92 1)⟩,⟨Z1082,(R Z4902 u72 72),Z1082,Z1082⟩,⟨Z2029,(R Z5819 u106 106),Z2029,Z2029⟩,⟨(R u127 Z3061 127),Z6538,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u24 Z370 24),Z4318,Z7674,(R u24 Z370 24)⟩,⟨(R u26 Z1291 26),Z5323,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2241,Z5995,Z2241,Z2241⟩,⟨(R u127 Z3255 127),Z6726,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4578 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1509,(R Z5459 u96 96),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6147,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3517,Z6910,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4803 u72 72) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1815 u100 100),(R Z5688 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),Z6300,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3721,Z7122,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4034 u72 72),(R Z7442 u118 118),(R (R Z165 u12 12) u20 20)⟩,⟨Z1108,(R Z5092 u100 100),Z1108,Z1108⟩,⟨Z2064,(R Z5842 u106 106),Z2064,Z2064⟩,⟨(R u122 (R u116 Z3111 116) 122),Z6574,(R u122 (R u116 Z3111 116) 122),(R u122 (R u116 Z3111 116) 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4426 u96 96),Z7719,(R u65 Z450 65)⟩,⟨Z1364,(R (R Z5366 u96 96) u106 106),Z1364,Z1364⟩,⟨(R u76 Z2275 76),Z6039,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3272 63),Z6774,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z697,(R Z4658 u106 106),Z697,Z697⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5490 u106 106),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2494,Z6186,Z2494,Z2494⟩,⟨Z3595,Z6983,Z3595,Z3595⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z4836 u72 72),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1892 u38 38),(R (R Z5725 u96 96) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2814 63),Z6408,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3756,Z7153,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R Z7165 u118 118),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),(R Z4845 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1899 102),(R Z5730 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2837 127),Z6416,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4044 u72 72),Z7457,(R u1 Z200 1)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5100,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2104,(R Z5847 u106 106),Z2104,Z2104⟩,⟨(R u116 Z3117 116),Z6584,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4442 u106 106),Z7735,(R u26 Z478 26)⟩,⟨Z1382,(R Z5371 u96 96),Z1382,Z1382⟩,⟨Z2300,Z6054,Z2300,Z2300⟩,⟨(R u127 Z3293 127),Z6808,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z708,(R Z4670 u106 106),Z708,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5496,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2502,Z6194,Z2502,Z2502⟩,⟨Z3616,Z6994,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,Z7229,(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z4864 u72 72) u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u102 Z1965 102),(R Z5749 u96 96),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2912,Z6455,Z2912,Z2912⟩⟩,⟨⟨Z261,Z4170,Z7592,Z261⟩,⟨(R u24 Z1185 24),(R (R Z5150 u100 100) u106 106),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2140,Z5883,Z2140,Z2140⟩,⟨Z3197,Z6634,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4514 u96 96) u100 100),Z7776,(R u79 Z557 79)⟩,⟨Z1452,Z5405,Z1452,Z1452⟩,⟨Z2345,Z6087,Z2345,Z2345⟩,⟨Z3357,Z6829,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z731 15),Z4722,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5604 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),Z6216,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3654,Z7048,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,Z7253,(R u65 Z62 65)⟩,⟨Z1070,(R (R Z4888 u72 72) u106 106),Z1070,Z1070⟩,⟨Z2009,(R Z5776 u100 100),Z2009,Z2009⟩,⟨(R u122 (R (R (R Z3017 u90 90) u106 106) u114 114) 122),Z6508,(R u122 (R (R (R Z3017 u90 90) u106 106) u114 114) 122),(R u122 (R (R (R Z3017 u90 90) u106 106) u114 114) 122)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4286 u106 106),Z7648,(R u15 Z320 15)⟩,⟨Z1273,Z5187,Z1273,Z1273⟩,⟨Z2214,Z5978,Z2214,Z2214⟩,⟨(R u63 Z3239 63),Z6676,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4547 u96 96),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1497,Z5442,Z1497,Z1497⟩,⟨(R u102 Z2376 102),Z6126,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3488,(R Z6867 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4789 u72 72) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1771,(R (R Z5653 u96 96) u100 100),Z1771,Z1771⟩,⟨(R u113 Z2633 113),Z6266,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3694,Z7109,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4008 u72 72) u96 96),(R Z7351 u118 118),(R u65 Z118 65)⟩,⟨(R u24 Z1087 24),Z5080,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2038,Z5825,Z2038,Z2038⟩,⟨(R (R Z3092 u52 52) u58 58),Z6546,(R (R Z3092 u52 52) u58 58),(R (R Z3092 u52 52) u58 58)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4342 u106 106),Z7691,(R u1 Z408 1)⟩,⟨(R u26 Z1300 26),(R Z5345 u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2247,Z6007,Z2247,Z2247⟩,⟨(R u127 Z3260 127),Z6741,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4626,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1514,(R Z5465 u100 100),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6154,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3545,Z6941,Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4809 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1823,Z5698,Z1823,Z1823⟩,⟨(R u113 Z2743 113),Z6318,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3729,Z7130,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3774,Z7190,(R u1 Z9 1)⟩,⟨(R u84 Z950 84),(R (R Z4851 u72 72) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1906 102),(R (R Z5735 u96 96) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2847 127),Z6428,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4140,(R Z7484 u118 118),(R u65 Z225 65)⟩,⟨(R u24 Z1130 24),(R Z5128 u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2109,(R Z5851 u106 106),Z2109,Z2109⟩,⟨(R u63 Z3136 63),Z6603,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z512,Z4466,Z7741,Z512⟩,⟨Z1392,(R Z5378 u100 100),Z1392,Z1392⟩,⟨Z2313,Z6060,Z2313,Z2313⟩,⟨(R Z3316 u96 96),Z6813,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z715,Z4680,Z715,Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5502,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),Z6200,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3632,Z7004,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,Z7238,(R u65 Z32 65)⟩,⟨Z1025,(R (R Z4876 u72 72) u106 106),Z1025,Z1025⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5762 u100 100),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6472,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R Z273 u38 38),Z4186,Z7613,(R Z273 u38 38)⟩,⟨(R u24 Z1192 24),(R Z5156 u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2147,Z5911,Z2147,Z2147⟩,⟨(R u122 Z3209 122),Z6640,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4526 u96 96) u106 106),Z7782,(R u76 Z600 76)⟩,⟨Z1468,Z5412,Z1468,Z1468⟩,⟨Z2351,Z6102,Z2351,Z2351⟩,⟨Z3375,Z6834,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4757 u72 72) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,(R Z5615 u100 100),Z1712,Z1712⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z6226 u118 118),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3663,Z7057,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R Z7263 u118 118),(R u65 Z67 65)⟩,⟨Z1075,(R Z4894 u72 72),Z1075,Z1075⟩,⟨Z2016,(R Z5783 u100 100),Z2016,Z2016⟩,⟨(R u63 Z3037 63),Z6516,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4294,Z7655,(R u79 Z344 79)⟩,⟨(R Z1282 u90 90),Z5315,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2224,Z5983,Z2224,Z2224⟩,⟨(R u127 Z3248 127),(R Z6695 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,(R (R Z4562 u100 100) u106 106),Z618,Z618⟩,⟨Z1502,Z5450,Z1502,Z1502⟩,⟨Z2384,Z6131,Z2384,Z2384⟩,⟨Z3495,Z6890,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z757 79),(R Z4795 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1789,(R Z5660 u96 96),Z1789,Z1789⟩,⟨(R u116 Z2678 116),Z6275,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3703,Z7113,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4020 u72 72),Z7383,(R u65 Z129 65)⟩,⟨(R u24 Z1091 24),Z5084,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2048,Z5832,Z2048,Z2048⟩,⟨(R Z3096 u52 52),Z6552,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u65 Z434 65),Z4356,Z7700,(R u65 Z434 65)⟩,⟨(R (R u26 Z1311 26) u58 58),Z5350,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2254,Z6016,Z2254,Z2254⟩,⟨(R u63 Z3265 63),Z6753,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z689,Z4638,Z689,Z689⟩,⟨(R u26 Z1518 26),(R Z5471 u100 100),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2465,(R Z6163 u118 118),Z2465,Z2465⟩,⟨Z3566,Z6971,Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4826 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1831,(R (R (R Z5710 u96 96) u100 100) u106 106),Z1831,Z1831⟩,⟨Z2768,Z6334,Z2768,Z2768⟩,⟨Z3739,Z7138,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,Z7198,(R u65 Z20 65)⟩,⟨Z969,(R (R Z4855 u72 72) u96 96),Z969,Z969⟩,⟨(R u102 Z1951 102),(R Z5739 u96 96),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2855,Z6434,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z233 65),(R Z4150 u100 100),Z7571,(R u65 Z233 65)⟩,⟨Z1171,(R (R Z5138 u96 96) u100 100),Z1171,Z1171⟩,⟨Z2128,Z5856,Z2128,Z2128⟩,⟨(R u127 Z3153 127),Z6611,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4476 u100 100),(R Z7752 u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1398 26),Z5394,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2326,Z6070,Z2326,Z2326⟩,⟨Z3324,Z6819,Z3324,Z3324⟩⟩,⟨⟨Z719,Z4690,Z719,Z719⟩,⟨(R u24 Z1623 24),Z5506,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2515 49),Z6206,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3639,Z7027,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,Z7242,(R u1 Z37 1)⟩,⟨Z1051,(R Z4880 u72 72),Z1051,Z1051⟩,⟨Z1978,(R Z5766 u100 100),Z1978,Z1978⟩,⟨(R u113 Z2955 113),Z6494,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z290,Z4262,Z7633,Z290⟩,⟨(R u24 Z1202 24),(R Z5173 u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2157 u58 58),Z5954,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u122 Z3222 122),Z6655,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4534 u96 96),(R Z7792 u118 118),(R u76 Z604 76)⟩,⟨Z1478,Z5416,Z1478,Z1478⟩,⟨Z2358,Z6107,Z2358,Z2358⟩,⟨Z3451,Z6841,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z744 79),(R Z4764 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1733 u38 38),(R Z5635 u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2567 u52 52) u58 58),Z6246,(R (R Z2567 u52 52) u58 58),(R (R Z2567 u52 52) u58 58)⟩,⟨Z3670,Z7073,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3986 u72 72),Z7278,(R u65 Z71 65)⟩,⟨(R u24 Z1079 24),(R Z4899 u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2025,(R Z5787 u100 100),Z2025,Z2025⟩,⟨(R u127 Z3051 127),(R Z6528 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4302,Z7669,(R u24 Z365 24)⟩,⟨Z1287,(R Z5320 u106 106),Z1287,Z1287⟩,⟨Z2237,Z5990,Z2237,Z2237⟩,⟨(R u127 Z3252 127),Z6719,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4572 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1506 26),(R Z5456 u96 96),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u102 Z2394 102),Z6140,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3501,Z6906,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z762 15),(R Z4800 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1812 u100 100),(R Z5671 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 (R (R Z2694 u100 100) u114 114) 116),(R Z6286 u118 118),(R u116 (R (R Z2694 u100 100) u114 114) 116),(R u116 (R (R Z2694 u100 100) u114 114) 116)⟩,⟨Z3716,Z7119,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4028 u72 72),(R Z7432 u118 118),(R (R Z162 u12 12) u20 20)⟩,⟨Z1095,Z5089,Z1095,Z1095⟩,⟨(R Z2054 u38 38),(R Z5839 u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u116 Z3106 116),(R Z6562 u118 118),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4364,(R Z7710 u118 118),(R u65 Z446 65)⟩,⟨Z1356,Z5362,Z1356,Z1356⟩,⟨(R Z2265 u12 12),Z6034,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u63 Z3269 63),Z6759,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,(R Z4652 u106 106),Z694,Z694⟩,⟨Z1535,Z5486,Z1535,Z1535⟩,⟨Z2478,Z6175,Z2478,Z2478⟩,⟨Z3589,Z6977,Z3589,Z3589⟩⟩,⟨⟨(R u26 Z882 26),(R Z4833 u72 72),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1871,(R (R Z5714 u96 96) u100 100),Z1871,Z1871⟩,⟨(R Z2778 u38 38),Z6404,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3745,(R Z7143 u118 118),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7220,(R u65 Z24 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z4860 u72 72) u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u102 Z1957 102),(R Z5745 u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2880 u52 52),(R Z6444 u118 118),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z244,(R Z4162 u106 106),Z7583,Z244⟩,⟨(R Z1179 u88 88),(R Z5145 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2134 u106 106),Z5863,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3164 127),(R Z6623 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4494,Z7759,(R u79 Z550 79)⟩,⟨(R u84 Z1429 84),(R Z5400 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2339,Z6079,Z2339,Z2339⟩,⟨Z3328,Z6823,Z3328,Z3328⟩⟩,⟨⟨Z723,Z4706,Z723,Z723⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5600 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),Z6211,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3645,Z7042,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,Z7248,(R u1 Z41 1)⟩,⟨Z1058,(R (R Z4884 u72 72) u106 106),Z1058,Z1058⟩,⟨Z2003,(R (R Z5771 u100 100) u106 106),Z2003,Z2003⟩,⟨(R u122 (R (R Z3012 u106 106) u114 114) 122),Z6500,(R u122 (R (R Z3012 u106 106) u114 114) 122),(R u122 (R (R Z3012 u106 106) u114 114) 122)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4272 u96 96),Z7644,(R Z294 u72 72)⟩,⟨(R u26 Z1236 26),(R Z5177 u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2205,Z5963,Z2205,Z2205⟩,⟨(R u63 Z3234 63),(R Z6667 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4542 u96 96),Z7823,(R u76 Z609 76)⟩,⟨Z1482,(R Z5436 u106 106),Z1482,Z1482⟩,⟨Z2367,Z6119,Z2367,Z2367⟩,⟨Z3460,Z6851,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z748 79),(R Z4784 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1737 u38 38),Z5643,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6254,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3684,Z7101,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3998 u72 72),Z7296,(R u1 Z104 1)⟩,⟨Z1083,Z5073,Z1083,Z1083⟩,⟨Z2030,(R Z5820 u106 106),Z2030,Z2030⟩,⟨(R u127 Z3062 127),Z6539,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4322,Z7678,(R u24 Z372 24)⟩,⟨(R u26 Z1293 26),Z5324,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2242,Z5996,Z2242,Z2242⟩,⟨(R u127 Z3256 127),(R Z6729 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4580 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,(R Z5460 u96 96),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6148,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3519,Z6912,Z3519,Z3519⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4805 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1817,(R Z5689 u106 106),Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6302,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3722,Z7123,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R Z4036 u72 72),Z7444,(R u84 (R u76 Z175 76) 84)⟩,⟨Z1110,Z5094,Z1110,Z1110⟩,⟨(R u102 Z2070 102),(R Z5843 u106 106),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u122 (R u116 Z3112 116) 122),Z6575,(R u122 (R u116 Z3112 116) 122),(R u122 (R u116 Z3112 116) 122)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4428 u96 96),Z7723,(R u65 Z452 65)⟩,⟨Z1366,(R Z5367 u96 96),Z1366,Z1366⟩,⟨(R u76 Z2278 76),Z6042,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3273 63),Z6781,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z702,(R Z4660 u106 106),Z702,Z702⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5491 u106 106),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2495,Z6188,Z2495,Z2495⟩,⟨Z3596,Z6985,Z3596,Z3596⟩⟩,⟨⟨Z917,(R Z4837 u72 72),Z917,Z917⟩,⟨(R Z1893 u38 38),(R Z5726 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2815 63),Z6410,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3758,Z7154,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R Z7168 u118 118),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),(R Z4846 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1900 102),(R (R Z5732 u96 96) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2840 127),Z6420,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4046 u72 72),(R Z7472 u118 118),(R u1 Z201 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5101,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2105,(R Z5848 u106 106),Z2105,Z2105⟩,⟨Z3124,Z6587,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z486 76),Z4450,Z7736,(R u76 Z486 76)⟩,⟨Z1388,(R Z5372 u96 96),Z1388,Z1388⟩,⟨Z2303,Z6055,Z2303,Z2303⟩,⟨(R u127 Z3295 127),Z6809,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z710,(R Z4672 u106 106),Z710,Z710⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5497,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2503,Z6195,Z2503,Z2503⟩,⟨Z3618,Z6995,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,Z7231,(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z4865 u72 72) u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u102 Z1968 102),(R Z5750 u96 96),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2932 49),Z6459,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z270 u38 38),Z4172,(R Z7595 u118 118),(R Z270 u38 38)⟩,⟨(R u24 Z1186 24),(R Z5152 u100 100),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2141,Z5895,Z2141,Z2141⟩,⟨(R Z3198 u58 58),Z6635,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4516 u96 96) u100 100),Z7777,(R u76 Z593 76)⟩,⟨Z1464,Z5408,Z1464,Z1464⟩,⟨Z2347,Z6088,Z2347,Z2347⟩,⟨Z3359,Z6830,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z733 15),Z4726,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5605 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),Z6218,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3656,Z7049,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R Z7255 u118 118),(R u65 Z63 65)⟩,⟨Z1071,(R Z4890 u72 72),Z1071,Z1071⟩,⟨Z2010,(R Z5777 u100 100),Z2010,Z2010⟩,⟨Z3018,Z6512,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),(R Z4288 u106 106),(R Z7650 u118 118),(R u79 Z340 79)⟩,⟨Z1274,Z5189,Z1274,Z1274⟩,⟨Z2217,Z5979,Z2217,Z2217⟩,⟨(R u63 Z3242 63),(R Z6682 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4548 u96 96),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1499,(R Z5443 u96 96),Z1499,Z1499⟩,⟨Z2377,Z6127,Z2377,Z2377⟩,⟨Z3489,Z6869,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z753 79),(R Z4791 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1772,(R (R Z5656 u96 96) u106 106),Z1772,Z1772⟩,⟨(R u113 Z2634 113),Z6267,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3697,Z7110,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4010 u72 72) u100 100),Z7355,(R u65 Z126 65)⟩,⟨(R u24 Z1088 24),(R Z5081 u106 106),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2039,Z5827,Z2039,Z2039⟩,⟨(R (R Z3093 u52 52) u58 58),Z6547,(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩⟩,⟨⟨(R u1 Z414 1),Z4348,Z7692,(R u1 Z414 1)⟩,⟨(R u26 Z1302 26),Z5347,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2248,Z6011,Z2248,Z2248⟩,⟨(R u127 Z3261 127),Z6743,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4630,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1515,(R (R Z5466 u100 100) u106 106),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6155,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3546,(R Z6944 u118 118),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4810 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1825,Z5700,Z1825,Z1825⟩,⟨(R u113 Z2744 113),Z6320,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3732,Z7132,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,Z7191,(R u1 Z12 1)⟩,⟨(R u84 Z951 84),(R (R (R Z4852 u72 72) u96 96) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1907 102),(R (R Z5736 u96 96) u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2849 127),Z6430,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4142,Z7567,(R u65 Z226 65)⟩,⟨Z1155,Z5134,Z1155,Z1155⟩,⟨Z2121,(R Z5852 u106 106),Z2121,Z2121⟩,⟨(R u63 Z3140 63),Z6607,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4470 u96 96),Z7743,(R u15 Z524 15)⟩,⟨Z1393,(R Z5379 u100 100),Z1393,Z1393⟩,⟨Z2315,Z6062,Z2315,Z2315⟩,⟨Z3317,Z6814,Z3317,Z3317⟩⟩,⟨⟨Z716,Z4682,Z716,Z716⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5503,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2510 49),Z6202,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3633,(R Z7007 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,Z7239,(R u65 Z34 65)⟩,⟨Z1045,(R Z4877 u72 72),Z1045,Z1045⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5763 u100 100),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6474,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z281,Z4188,Z7618,Z281⟩,⟨(R u24 Z1196 24),Z5166,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2149,Z5915,Z2149,Z2149⟩,⟨(R u122 Z3210 122),(R Z6647 u118 118),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4528 u96 96) u106 106),Z7783,(R u76 Z601 76)⟩,⟨Z1469,Z5413,Z1469,Z1469⟩,⟨Z2352,Z6103,Z2352,Z2352⟩,⟨Z3378,Z6835,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4758 u72 72) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1726,Z5628,Z1726,Z1726⟩,⟨(R u49 Z2547 49),(R Z6227 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3665,Z7061,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3930 u96 96),Z7267,(R u65 Z68 65)⟩,⟨Z1076,(R Z4896 u72 72),Z1076,Z1076⟩,⟨Z2019,(R Z5784 u100 100),Z2019,Z2019⟩,⟨(R u127 Z3045 127),Z6519,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4296,(R Z7658 u118 118),(R u79 Z346 79)⟩,⟨(R Z1283 u90 90),(R Z5316 u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2229,Z5984,Z2229,Z2229⟩,⟨(R u127 Z3249 127),(R Z6696 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4564 u100 100) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1503,Z5451,Z1503,Z1503⟩,⟨(R u102 Z2388 102),Z6132,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3496,(R Z6899 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z758,(R Z4796 u72 72),Z758,Z758⟩,⟨Z1791,(R Z5661 u96 96),Z1791,Z1791⟩,⟨(R u116 (R u84 Z2680 84) 116),Z6276,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3708,Z7114,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4022 u72 72) u106 106),Z7388,(R u65 Z130 65)⟩,⟨(R u24 Z1092 24),Z5085,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2049,Z5833,Z2049,Z2049⟩,⟨(R (R Z3097 u52 52) u58 58),Z6553,(R (R Z3097 u52 52) u58 58),(R (R Z3097 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z437 65),Z4358,Z7701,(R u65 Z437 65)⟩,⟨Z1341,(R Z5352 u96 96),Z1341,Z1341⟩,⟨Z2256,(R Z6023 u118 118),Z2256,Z2256⟩,⟨(R u63 Z3266 63),Z6754,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z691,Z4640,Z691,Z691⟩,⟨(R u26 Z1519 26),(R Z5472 u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2475,(R Z6164 u118 118),Z2475,Z2475⟩,⟨Z3572,Z6972,Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4827 u72 72) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1833,(R (R Z5711 u96 96) u100 100),Z1833,Z1833⟩,⟨(R Z2774 u38 38),Z6336,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3741,Z7139,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R Z7200 u118 118),(R u65 Z21 65)⟩,⟨(R u84 Z998 84),(R (R Z4856 u72 72) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1952 102),(R Z5740 u96 96),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2859,Z6435,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),(R Z4152 u100 100),Z7573,(R u65 Z237 65)⟩,⟨Z1174,(R (R Z5141 u96 96) u106 106),Z1174,Z1174⟩,⟨(R Z2130 u106 106),Z5858,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3154 127),Z6612,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4482,Z7754,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1401,(R Z5397 u106 106),Z1401,Z1401⟩,⟨Z2327,Z6071,Z2327,Z2327⟩,⟨Z3325,Z6820,Z3325,Z3325⟩⟩,⟨⟨Z720,Z4694,Z720,Z720⟩,⟨(R u24 Z1624 24),Z5507,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2518 49),Z6207,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3641,(R Z7029 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,Z7243,(R u1 Z38 1)⟩,⟨Z1052,(R Z4881 u72 72),Z1052,Z1052⟩,⟨Z1989,(R (R Z5768 u100 100) u106 106),Z1989,Z1989⟩,⟨(R u113 Z2956 113),Z6495,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4266,Z7638,(R u102 Z291 102)⟩,⟨(R u24 (R Z1204 u20 20) 24),(R Z5174 u106 106),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨(R Z2159 u58 58),Z5955,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3227 u118 118),Z6656,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4536 u96 96),Z7799,(R u76 Z605 76)⟩,⟨Z1479,Z5431,Z1479,Z1479⟩,⟨Z2360,Z6110,Z2360,Z2360⟩,⟨Z3452,Z6843,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z745 79),(R Z4765 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1734 u38 38),(R Z5637 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2594,Z6248,Z2594,Z2594⟩,⟨Z3680,Z7096,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z88,(R Z3988 u72 72),Z7279,Z88⟩,⟨(R u24 Z1080 24),(R Z4900 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2027,(R Z5817 u106 106),Z2027,Z2027⟩,⟨(R u127 Z3056 127),Z6534,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z366,Z4304,(R Z7671 u118 118),Z366⟩,⟨(R u26 Z1289 26),Z5321,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2238,Z5991,Z2238,Z2238⟩,⟨(R u127 Z3253 127),Z6720,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4574 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1507 26),(R (R Z5457 u96 96) u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2397 u106 106),Z6143,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3505,Z6907,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z766 15),(R Z4801 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1813 u100 100),Z5681,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,(R Z6287 u118 118),Z2700,Z2700⟩,⟨Z3718,Z7120,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4030 u72 72),Z7437,(R Z163 u12 12)⟩,⟨Z1096,Z5090,Z1096,Z1096⟩,⟨(R u102 Z2058 102),(R Z5840 u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u122 (R u116 Z3108 116) 122),(R Z6563 u118 118),(R u122 (R u116 Z3108 116) 122),(R u122 (R u116 Z3108 116) 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4366,Z7713,(R u65 Z447 65)⟩,⟨Z1362,(R (R Z5363 u96 96) u100 100),Z1362,Z1362⟩,⟨(R Z2267 u12 12),Z6035,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u63 Z3270 63),(R Z6762 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z695,(R Z4654 u106 106),Z695,Z695⟩,⟨Z1536,(R Z5488 u106 106),Z1536,Z1536⟩,⟨Z2479,Z6182,Z2479,Z2479⟩,⟨Z3591,(R Z6980 u118 118),Z3591,Z3591⟩⟩,⟨⟨(R Z887 u20 20),(R Z4834 u72 72),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,(R (R Z5715 u96 96) u100 100),Z1885,Z1885⟩,⟨(R Z2779 u38 38),Z6406,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3746,Z7145,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,Z7222,(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u102 Z1959 102),(R Z5746 u96 96),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u116 Z2891 116),Z6450,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z247,(R Z4164 u106 106),(R Z7586 u118 118),Z247⟩,⟨(R Z1180 u88 88),(R Z5146 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2135,Z5864,Z2135,Z2135⟩,⟨(R u127 Z3165 127),(R Z6624 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4500,(R Z7761 u118 118),(R u79 Z551 79)⟩,⟨(R u76 Z1430 76),(R Z5402 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2342,Z6082,Z2342,Z2342⟩,⟨Z3352,Z6824,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),Z4710,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5601 u96 96) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),Z6212,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3647,Z7043,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,Z7250,(R u1 Z42 1)⟩,⟨Z1063,(R (R Z4885 u72 72) u106 106),Z1063,Z1063⟩,⟨Z2004,(R (R Z5772 u100 100) u106 106),Z2004,Z2004⟩,⟨(R u122 (R (R Z3013 u90 90) u114 114) 122),Z6503,(R u122 (R (R Z3013 u90 90) u114 114) 122),(R u122 (R (R Z3013 u90 90) u114 114) 122)⟩⟩,⟨⟨Z300,(R Z4274 u100 100),Z7645,Z300⟩,⟨(R u26 Z1238 26),Z5179,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2209,Z5964,Z2209,Z2209⟩,⟨(R u63 Z3235 63),(R Z6668 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4544 u96 96),(R Z7825 u118 118),(R u76 Z610 76)⟩,⟨Z1494,Z5439,Z1494,Z1494⟩,⟨(R Z2369 u38 38),Z6120,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3463,(R Z6854 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z749 79),(R Z4786 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z5646,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6255,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3686,Z7102,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4000 u72 72),Z7333,(R u65 Z115 65)⟩,⟨Z1084,Z5075,Z1084,Z1084⟩,⟨Z2035,(R Z5822 u106 106),Z2035,Z2035⟩,⟨(R u127 Z3063 127),Z6540,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u24 Z373 24),(R Z4326 u96 96),(R Z7680 u118 118),(R u24 Z373 24)⟩,⟨(R u26 Z1294 26),Z5325,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2243,Z5999,Z2243,Z2243⟩,⟨(R u127 Z3257 127),Z6736,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4584 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1511 26),(R Z5461 u96 96),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6150,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3521,(R Z6915 u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4806 u72 72) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1819,(R Z5690 u106 106),Z1819,Z1819⟩,⟨(R u49 Z2719 49),Z6306,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3724,Z7124,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4038 u72 72),Z7446,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1119,(R Z5095 u106 106),Z1119,Z1119⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z5844 u106 106),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u122 Z3113 122),Z6579,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨Z455,(R Z4430 u100 100),(R Z7725 u118 118),Z455⟩,⟨Z1367,(R Z5368 u96 96),Z1367,Z1367⟩,⟨(R u76 Z2287 76),Z6050,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3274 63),Z6782,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z703,(R Z4662 u106 106),Z703,Z703⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5492 u106 106),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2497,Z6190,Z2497,Z2497⟩,⟨Z3613,Z6987,Z3613,Z3613⟩⟩,⟨⟨Z935,(R (R Z4838 u72 72) u96 96),Z935,Z935⟩,⟨(R Z1894 u38 38),(R Z5727 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2823 63),Z6411,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3759,(R Z7156 u118 118),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,Z7177,(R u1 Z6 1)⟩,⟨(R u84 Z948 84),(R Z4847 u72 72),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1901 102),(R (R Z5733 u96 96) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2841 127),Z6422,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4130,Z7479,(R u1 Z213 1)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5116 u96 96),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2107,(R Z5849 u106 106),Z2107,Z2107⟩,⟨(R u63 Z3127 63),Z6588,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4458,Z7737,(R u76 Z496 76)⟩,⟨Z1389,(R Z5374 u100 100),Z1389,Z1389⟩,⟨Z2304,Z6058,Z2304,Z2304⟩,⟨(R u127 Z3296 127),Z6810,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z711,Z4674,Z711,Z711⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5499,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2504,Z6198,Z2504,Z2504⟩,⟨Z3619,Z6996,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,Z7233,(R u65 Z30 65)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z4866 u72 72) u100 100),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5751 u96 96),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6460,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R Z271 u38 38),Z4176,Z7600,(R Z271 u38 38)⟩,⟨(R u24 Z1190 24),(R Z5153 u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2143,Z5903,Z2143,Z2143⟩,⟨(R Z3200 u58 58),Z6637,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4522 u96 96),Z7778,(R u76 Z594 76)⟩,⟨Z1465,Z5409,Z1465,Z1465⟩,⟨Z2348,(R Z6094 u118 118),Z2348,Z2348⟩,⟨Z3372,Z6831,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z734 15),(R Z4752 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5606 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),Z6219,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3658,(R Z7051 u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,Z7258,(R u65 Z65 65)⟩,⟨Z1072,(R Z4891 u72 72),Z1072,Z1072⟩,⟨Z2013,(R Z5779 u100 100),Z2013,Z2013⟩,⟨(R u63 Z3024 63),Z6514,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4290,Z7653,(R u79 Z341 79)⟩,⟨Z1277,Z5191,Z1277,Z1277⟩,⟨Z2218,Z5980,Z2218,Z2218⟩,⟨(R u63 Z3244 63),(R Z6683 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4550 u96 96),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1500,(R Z5447 u106 106),Z1500,Z1500⟩,⟨(R u102 Z2382 102),Z6128,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3491,(R Z6876 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4792 u72 72) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1786,(R Z5657 u96 96),Z1786,Z1786⟩,⟨(R u113 Z2635 113),Z6271,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3699,Z7111,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4012 u72 72) u100 100),Z7357,(R u65 Z127 65)⟩,⟨(R u24 Z1089 24),Z5082,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2040,Z5828,Z2040,Z2040⟩,⟨(R Z3094 u58 58),Z6548,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u1 Z415 1),Z4350,Z7693,(R u1 Z415 1)⟩,⟨(R u26 Z1305 26),Z5348,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2250,Z6012,Z2250,Z2250⟩,⟨(R u127 Z3263 127),Z6744,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,Z4634,Z671,Z671⟩,⟨Z1516,(R Z5469 u100 100),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6156,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3547,Z6961,Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4811 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1827,Z5704,Z1827,Z1827⟩,⟨(R u113 Z2745 113),Z6323,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3733,Z7133,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,Z7195,(R u1 Z18 1)⟩,⟨(R u84 Z952 84),(R (R Z4853 u72 72) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1911,(R (R Z5737 u96 96) u106 106),Z1911,Z1911⟩,⟨(R u127 Z2850 127),Z6431,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4146 u96 96),Z7568,(R u65 Z227 65)⟩,⟨Z1167,Z5135,Z1167,Z1167⟩,⟨Z2122,Z5853,Z2122,Z2122⟩,⟨(R u127 Z3151 127),Z6608,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4472 u96 96),Z7744,(R u15 Z529 15)⟩,⟨Z1394,Z5392,Z1394,Z1394⟩,⟨Z2318,Z6063,Z2318,Z2318⟩,⟨Z3318,(R Z6816 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z717,Z4684,Z717,Z717⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5504,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2511 49),Z6203,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3635,Z7011,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z7240,Z35⟩,⟨Z1046,(R Z4878 u72 72),Z1046,Z1046⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5764 u100 100),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u113 Z2952 113),Z6476,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4254,Z7623,(R u102 Z282 102)⟩,⟨(R u24 Z1197 24),Z5167,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2151,Z5931,Z2151,Z2151⟩,⟨(R u122 Z3215 122),(R Z6648 u118 118),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4530 u96 96),Z7787,(R u76 Z602 76)⟩,⟨Z1470,Z5414,Z1470,Z1470⟩,⟨Z2354,Z6104,Z2354,Z2354⟩,⟨Z3380,(R Z6837 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z742 79),(R Z4760 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1727,(R Z5633 u106 106),Z1727,Z1727⟩,⟨(R u49 Z2548 49),Z6234,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3666,Z7070,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3978 u72 72),Z7273,(R u65 Z69 65)⟩,⟨(R u24 Z1077 24),(R Z4897 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2022,(R Z5785 u100 100),Z2022,Z2022⟩,⟨(R u127 Z3049 127),(R Z6526 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z349 u72 72),Z4298,Z7662,(R Z349 u72 72)⟩,⟨(R Z1285 u90 90),(R Z5317 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2230,Z5987,Z2230,Z2230⟩,⟨(R u127 Z3250 127),Z6714,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4568 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,Z5452,Z1504,Z1504⟩,⟨(R u102 Z2389 102),Z6135,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3498,Z6902,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z760 15),(R Z4797 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R Z5662 u96 96),Z1808,Z1808⟩,⟨(R u116 (R u84 Z2682 84) 116),Z6278,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3710,(R Z7116 u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4024 u72 72) u106 106),Z7424,Z139⟩,⟨Z1093,Z5086,Z1093,Z1093⟩,⟨Z2050,Z5834,Z2050,Z2050⟩,⟨(R u122 (R u116 Z3099 116) 122),Z6555,(R u122 (R u116 Z3099 116) 122),(R u122 (R u116 Z3099 116) 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4360,(R Z7703 u118 118),(R u65 Z440 65)⟩,⟨Z1343,(R Z5356 u106 106),Z1343,Z1343⟩,⟨Z2259,Z6030,Z2259,Z2259⟩,⟨(R u63 Z3267 63),Z6755,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z692,Z4646,Z692,Z692⟩,⟨Z1520,(R Z5481 u106 106),Z1520,Z1520⟩,⟨Z2476,Z6170,Z2476,Z2476⟩,⟨Z3575,Z6973,Z3575,Z3575⟩⟩,⟨⟨Z864,(R (R Z4828 u72 72) u100 100),Z864,Z864⟩,⟨Z1836,(R (R Z5712 u96 96) u100 100),Z1836,Z1836⟩,⟨(R Z2776 u38 38),(R Z6342 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3742,Z7140,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,Z7215,(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4857 u72 72) u96 96),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 Z1954 102),(R Z5741 u96 96),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u24 Z2874 24),Z6436,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z238 65),Z4158,Z7578,(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),(R Z5143 u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2131 u106 106),Z5859,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3162 127),Z6615,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4486 u106 106),Z7755,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1407 26),(R Z5398 u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2328,Z6075,Z2328,Z2328⟩,⟨Z3326,Z6821,Z3326,Z3326⟩⟩,⟨⟨Z721,Z4698,Z721,Z721⟩,⟨Z1629,(R Z5587 u96 96),Z1629,Z1629⟩,⟨(R u49 Z2524 49),Z6208,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3642,Z7040,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,Z7244,(R u1 Z39 1)⟩,⟨Z1053,(R Z4882 u72 72),Z1053,Z1053⟩,⟨Z2001,(R (R Z5769 u100 100) u106 106),Z2001,Z2001⟩,⟨(R u113 Z2958 113),Z6496,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4268,(R Z7641 u118 118),(R u102 Z292 102)⟩,⟨(R u24 (R Z1208 u20 20) 24),(R Z5175 u106 106),(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨(R Z2162 u58 58),Z5959,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u63 Z3232 63),Z6659,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4538 u96 96),Z7803,(R u76 Z606 76)⟩,⟨Z1480,(R Z5432 u96 96),Z1480,Z1480⟩,⟨Z2361,Z6112,Z2361,Z2361⟩,⟨Z3456,(R Z6846 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z746 79),(R Z4766 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1735 u38 38),Z5639,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2610 49),Z6250,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3682,Z7097,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3990 u72 72),Z7283,(R u1 Z91 1)⟩,⟨Z1081,(R Z4901 u72 72),Z1081,Z1081⟩,⟨Z2028,(R Z5818 u106 106),Z2028,Z2028⟩,⟨(R u127 Z3057 127),Z6535,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4310,Z7673,(R u24 Z369 24)⟩,⟨(R u26 Z1290 26),Z5322,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2240,Z5992,Z2240,Z2240⟩,⟨(R u127 Z3254 127),Z6721,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4576 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1508,(R Z5458 u96 96),Z1508,Z1508⟩,⟨Z2401,Z6146,Z2401,Z2401⟩,⟨Z3506,Z6908,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4802 u72 72) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1814 u100 100),Z5683,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2701 49),Z6298,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3719,Z7121,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4032 u72 72),Z7439,(R Z164 u20 20)⟩,⟨Z1107,(R Z5091 u96 96),Z1107,Z1107⟩,⟨(R u102 Z2059 102),(R Z5841 u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u122 Z3109 122),Z6571,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4422,(R Z7716 u118 118),(R u65 Z449 65)⟩,⟨Z1363,(R Z5365 u96 96),Z1363,Z1363⟩,⟨Z2274,Z6038,Z2274,Z2274⟩,⟨(R u63 Z3271 63),Z6767,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z696,(R Z4656 u106 106),Z696,Z696⟩,⟨Z1546,(R Z5489 u106 106),Z1546,Z1546⟩,⟨Z2491,Z6184,Z2491,Z2491⟩,⟨Z3593,Z6982,Z3593,Z3593⟩⟩,⟨⟨(R u84 Z902 84),(R Z4835 u72 72),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1886,(R (R Z5716 u96 96) u100 100),Z1886,Z1886⟩,⟨Z2806,Z6407,Z2806,Z2806⟩,⟨Z3749,Z7147,Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,Z7227,(R u65 Z26 65)⟩,⟨(R u84 Z1010 84),(R (R Z4862 u72 72) u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1961 102),(R Z5747 u96 96),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u116 Z2902 116),Z6452,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z249,Z4166,Z7588,Z249⟩,⟨Z1181,(R Z5147 u96 96),Z1181,Z1181⟩,⟨Z2137,Z5865,Z2137,Z2137⟩,⟨(R u127 Z3166 127),Z6631,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4502,(R Z7764 u118 118),(R u79 Z555 79)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5403,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2343,Z6083,Z2343,Z2343⟩,⟨Z3353,Z6825,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z727 15),Z4712,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5602 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),Z6214,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3649,Z7046,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,Z7251,(R u1 Z44 1)⟩,⟨Z1064,(R (R Z4886 u72 72) u106 106),Z1064,Z1064⟩,⟨Z2006,(R (R Z5773 u100 100) u106 106),Z2006,Z2006⟩,⟨(R u122 (R (R (R Z3015 u90 90) u106 106) u114 114) 122),Z6504,(R u122 (R (R (R Z3015 u90 90) u106 106) u114 114) 122),(R u122 (R (R (R Z3015 u90 90) u106 106) u114 114) 122)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4276 u100 100),Z7646,(R u15 Z308 15)⟩,⟨(R u26 Z1241 26),Z5183,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2210,Z5966,Z2210,Z2210⟩,⟨(R u63 Z3237 63),Z6674,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4545 u96 96),(R Z7838 u118 118),(R u76 Z612 76)⟩,⟨Z1495,Z5440,Z1495,Z1495⟩,⟨(R Z2370 u38 38),Z6122,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3465,Z6858,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z750 79),(R Z4787 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,Z5649,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6262,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3690,Z7107,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4002 u72 72),Z7338,(R u65 Z116 65)⟩,⟨Z1085,(R Z5077 u96 96),Z1085,Z1085⟩,⟨Z2036,Z5823,Z2036,Z2036⟩,⟨Z3068,Z6543,Z3068,Z3068⟩⟩,⟨⟨Z375,(R Z4328 u96 96),Z7688,Z375⟩,⟨(R u26 Z1296 26),Z5326,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2244,Z6003,Z2244,Z2244⟩,⟨(R u127 Z3258 127),Z6737,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4588 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1512 26),(R Z5462 u96 96),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6151,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3524,Z6921,Z3524,Z3524⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4807 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1820,(R Z5692 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2738 113),Z6310,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3725,(R Z7126 u118 118),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z194,(R Z4040 u72 72),Z7448,Z194⟩,⟨(R Z1123 u88 88),Z5098,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2083,(R Z5845 u106 106),Z2083,Z2083⟩,⟨(R u116 Z3114 116),Z6582,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z459,(R Z4432 u100 100),(R Z7728 u118 118),Z459⟩,⟨Z1369,(R Z5369 u96 96),Z1369,Z1369⟩,⟨(R (R Z2289 u100 100) u106 106),Z6051,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3291 127),Z6788,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z704,(R Z4664 u106 106),Z704,Z704⟩,⟨(R Z1550 u96 96),(R Z5493 u106 106),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2498,Z6191,Z2498,Z2498⟩,⟨Z3614,Z6988,Z3614,Z3614⟩⟩,⟨⟨Z936,(R (R Z4839 u72 72) u100 100),Z936,Z936⟩,⟨(R Z1896 u38 38),(R Z5728 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),Z6412,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3760,Z7158,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32604 ok32604)
