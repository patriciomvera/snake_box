import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s36931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 909818389160394790) (lf 57349)) (node (lf 2214797329) (lf 1134992876326256668) (lf 990902975944425546) (lf 2214797329)) (node (lf 5033730061) (lf 74773770788872) (lf 5033730061) (lf 5033730061)) (node (lf 8255332403) (lf 134148204068959) (lf 8255332403) (lf 8255332403))) (node (node (lf 92918464454789) (lf 113262784528436) (lf 93465468239914) (lf 92918464454789)) (node (lf 1433647) (lf 136350717116456) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 990873288258060308) (lf 1744981) (lf 1744981)) (node (lf 140754200477880) (lf 7674674271766769500168) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 114908697059465) (lf 6862972500923845558288) (lf 1098993765584617520) (lf 114908697059465)) (node (lf 100617327796375) (lf 963883575726948404) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 120959097602096) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050873) (lf 7453313345080875483148) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269787) (lf 1134999473395925016) (lf 9002956965054864048184) (lf 1269787)) (node (lf 532543) (lf 116562057658446) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 111063492804676) (lf 16577781959) (lf 16577781959)) (node (lf 3227955) (lf 81370840170516) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1597575) (lf 3506545) (lf 936839987327369254) (lf 1597575)) (node (lf 56628540203047) (lf 9298113862040845713436) (lf 1098993765584830546) (lf 56628540203047)) (node (lf 43435743043599) (lf 801717705861644300) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528305913909) (lf 666607514862911496) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624369291) (lf 13826023502) (lf 97861098684464) (lf 13624369291)) (node (lf 62126769446959) (lf 7084387489496965791790) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433429) (lf 122606687060006) (lf 7852433429) (lf 7852433429)) (node (lf 2072701) (lf 74773770567688) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 100065222246416) (lf 97863783120946) (lf 5570453523)) (node (lf 66524279136297) (lf 7084387493895012302902) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766869) (lf 122607492431922) (lf 139103053766869) (lf 139103053766869)) (node (lf 3350935) (lf 945832893065232396) (lf 3350935) (lf 3350935))) (node (node (lf 33537319477269) (lf 864791188308672536) (lf 990902974870536252) (lf 33537319477269)) (node (lf 141300197695649) (lf 131955757547606) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181262891) (lf 134153237332036) (lf 7181262891) (lf 7181262891)) (node (lf 3178813) (lf 7748461254658811691028) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1155205) (lf 3506557) (lf 936839989206581286) (lf 1155205)) (node (lf 1035927981531652230) (lf 819747494782468136) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712209) (lf 1004418175020449804) (lf 1712209) (lf 1712209)) (node (lf 1135043461982863588) (lf 7748380183268449107976) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171471) (lf 702640708586242064) (lf 101162317971504) (lf 1171471)) (node (lf 133602945163411) (lf 8855401021365870575662) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426781003847) (lf 1098969576328912934) (lf 65426781003847) (lf 65426781003847)) (node (lf 140754468896988) (lf 7453151215494289850380) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 46732801155093) (lf 7896161305839299887120) (lf 9002956961756329164850) (lf 46732801155093)) (node (lf 1116998273120780456) (lf 105565599039546) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 843877) (lf 1004411580903374904) (lf 843877) (lf 843877)) (node (lf 3195157) (lf 936825695555420172) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489084564) (lf 14227767320) (lf 108858899480644) (lf 990879889489084564)) (node (lf 12027664488512300269574) (lf 12818677855) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194347) (lf 111057654505546) (lf 16175194347) (lf 16175194347)) (node (lf 3211591) (lf 990873288056537108) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 1597464) (lf 801734196724121642) (lf 13356032135)) (node (lf 101166412513416) (lf 7896071247040891846696) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020455122562727954) (lf 81370236190740) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 909801896485978120) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 7084252365015470014480) (lf 6979878960) (lf 1187857)) (node (lf 64325524299797) (lf 1116992771199516724) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549304248285167640) (lf 1098983323848310826) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2056431) (lf 765688909446594572) (lf 2056431) (lf 2056431))) (node (node (lf 3691192343) (lf 9298275985030361579536) (lf 990893079265837112) (lf 3691192343)) (node (lf 1126004372998078618) (lf 116561118134336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1089999768121016514) (lf 122608834625596) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227943) (lf 9002758786880050085908) (lf 3227943) (lf 3227943))) (node (node (lf 1564833) (lf 92369446043676) (lf 120953259130948) (lf 1564833)) (node (lf 1663051) (lf 828737104602660872) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991999184976) (lf 115455701016658) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3277139) (lf 945837292588253204) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 548869) (lf 3228009) (lf 1098969576328527910) (lf 548869)) (node (lf 12953329821) (lf 8855274910680699322396) (lf 8117513262709334491216) (lf 12953329821)) (node (lf 6241787973) (lf 1098983321566609416) (lf 6241787973) (lf 6241787973)) (node (lf 16443662547) (lf 5460866824533992112136) (lf 16443662547) (lf 16443662547))) (node (node (lf 756683911430455428) (lf 138546787147828) (lf 8117477213021594533930) (lf 756683911430455428)) (node (lf 91277957943850287122137102) (lf 9298275998224501112872) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5704933397) (lf 105013293449236) (lf 5704933397) (lf 5704933397)) (node (lf 8389615675) (lf 828737105475076104) (lf 8389615675) (lf 8389615675))) (node (node (lf 114909770817673) (lf 95667175669776) (lf 7248609328) (lf 114909770817673)) (node (lf 9076653869361651925142) (lf 14227767348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 7248273456) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018049) (lf 828739304229896204) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537361555) (lf 11677319192) (lf 101162318364728) (lf 10537361555)) (node (lf 1581247) (lf 136353267253326) (lf 1581247) (lf 1581247)) (node (lf 66527500754985) (lf 114355585286212) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391797) (lf 801722101559345172) (lf 3391797) (lf 3391797)))) (node (node (node (lf 873778601320824964) (lf 3277173) (lf 909818389160558630) (lf 873778601320824964)) (node (lf 88859811120682653817520134) (lf 131951865233436) (lf 134148204101736) (lf 88859811120682653817520134)) (node (lf 131405666967755) (lf 76972189777932) (lf 131405666967755) (lf 131405666967755)) (node (lf 112434676557187077582389300) (lf 666607516205088776) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1140957195) (lf 14228676692) (lf 990889780730806320) (lf 1140957195)) (node (lf 62125695639569) (lf 9297996778346138517550) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135043605) (lf 1004411579695415334) (lf 64327135043605) (lf 64327135043605)) (node (lf 68726792364093) (lf 909801898767892488) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161191059) (lf 7822257235954015617040) (lf 936846584397201458) (lf 14161191059)) (node (lf 66524816023605) (lf 9298023804341949300790) (lf 66524816023605) (lf 66524816023605)) (node (lf 138553297944788) (lf 1004423675128807474) (lf 138553297944788) (lf 138553297944788)) (node (lf 3260681) (lf 1098955282677530636) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736280084) (lf 864793387331960856) (lf 114356189265980) (lf 85837127663781805736280084)) (node (lf 140750441922720) (lf 131956025983066) (lf 140750441922720) (lf 140750441922720)) (node (lf 16846250155) (lf 1004418178912763974) (lf 16846250155) (lf 16846250155)) (node (lf 3440961) (lf 9002839851673342902292) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543577607) (lf 3408255) (lf 91266713714726) (lf 1543577607)) (node (lf 57727649128487) (lf 11274715176) (lf 57727649128487) (lf 57727649128487)) (node (lf 7583965201) (lf 76972794044428) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982748884) (lf 9002758780282980319240) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5301739535) (lf 819734300642705424) (lf 111055640952880) (lf 5301739535)) (node (lf 133053122240658) (lf 131953073193006) (lf 133053122240658) (lf 133053122240658)) (node (lf 118211661586583) (lf 860288695306485802) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007727) (lf 666609717644263436) (lf 1007727) (lf 1007727))) (node (node (lf 83418980840614172431630340) (lf 9298113855443775946768) (lf 1098976173398786098) (lf 83418980840614172431630340)) (node (lf 136352328261800) (lf 116560715481146) (lf 136352328261800) (lf 136352328261800)) (node (lf 942187) (lf 1004418177973239864) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 990868890815528972) (lf 3424537) (lf 3424537))) (node (node (lf 270363) (lf 1080981565829988376) (lf 111057654333508) (lf 270363)) (node (lf 14430101703) (lf 666607518017028104) (lf 14430101703) (lf 14430101703)) (node (lf 16040943823) (lf 122609103372362) (lf 16040943823) (lf 16040943823)) (node (lf 3342663) (lf 9002902902068126203924) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13745036271621) (lf 878307490923020316) (lf 7453313361573549899818) (lf 13745036271621)) (node (lf 12550791339) (lf 9298023796645367906344) (lf 12550791339) (lf 12550791339)) (node (lf 118211795902611) (lf 860288693830090772) (lf 118211795902611) (lf 118211795902611)) (node (lf 2039929) (lf 74773770403848) (lf 2039929) (lf 2039929))) (node (node (lf 26939175837705) (lf 9297861653864642740240) (lf 990900775847247920) (lf 26939175837705)) (node (lf 1499191) (lf 12482723892) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 105015708942384) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023647) (lf 909804095509233676) (lf 2023647) (lf 2023647))) (node (node (lf 12282159251) (lf 837755296490422296) (lf 891813888537444408) (lf 12282159251)) (node (lf 35738222026781) (lf 117660629778496) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 122609640030268) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 7453250299084138692628) (lf 3162411) (lf 3162411))) (node (node (lf 1564827) (lf 7084333436405832597532) (lf 134148204068932) (lf 1564827)) (node (lf 129206509461643) (lf 105012487815176) (lf 129206509461643) (lf 129206509461643)) (node (lf 111225898279995991730552880) (lf 1098993765584724050) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3277145) (lf 990873289130475540) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286739) (lf 3178861) (lf 828753595465138214) (lf 286739)) (node (lf 352291) (lf 105563585773596) (lf 990906274479308880) (lf 352291)) (node (lf 6241787917) (lf 1004384090159480844) (lf 6241787917) (lf 6241787917)) (node (lf 16846315731) (lf 630578718649188360) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033517067) (lf 963877534855512118) (lf 8117504234619358806058) (lf 5033517067)) (node (lf 1071961176664260774) (lf 954858784151732270) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158341) (lf 1099000914557960212) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599003) (lf 990866690986704904) (lf 16980599003) (lf 16980599003))) (node (node (lf 936836693155233928) (lf 837748699420852240) (lf 828760192534904882) (lf 936836693155233928)) (node (lf 35737953558581) (lf 14362001460) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369947) (lf 134148203995184) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 909804095509331980) (lf 3187075) (lf 3187075))) (node (node (lf 12550627475) (lf 100059182432280) (lf 114354578554940) (lf 12550627475)) (node (lf 1581121) (lf 119860995244116) (lf 1581121) (lf 1581121)) (node (lf 108807751488355205487820840) (lf 122610311200836) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408183) (lf 8117369114535909539860) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 91266713419814) (lf 4630585349)) (node (lf 100616656707719) (lf 9298275991627431346204) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967695) (lf 122604942295052) (lf 131405666967695) (lf 131405666967695)) (node (lf 112434676557187076642734132) (lf 666607518889443336) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 86321394720907) (lf 1117010363385823267) (lf 101159096746032) (lf 86321394720907)) (node (lf 1466419) (lf 8855301942174068244526) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 990896932522786854) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672121417788) (lf 990866692060708872) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161240211) (lf 7896071233846752313360) (lf 97863783186482) (lf 14161240211)) (node (lf 66524816023593) (lf 8855401025763917086774) (lf 66524816023593) (lf 66524816023593)) (node (lf 138553297895580) (lf 122607492759602) (lf 138553297895580) (lf 138553297895580)) (node (lf 3260685) (lf 7748542315054057996300) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 954868679756480536) (lf 120953259130940) (lf 86322065875085)) (node (lf 614467) (lf 136355548954736) (lf 614467) (lf 614467)) (node (lf 8389533805) (lf 122608834936902) (lf 8389533805) (lf 8389533805)) (node (lf 3547567) (lf 936830091722719252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 1116999919636250640) (lf 93462515286058) (lf 9597689991)) (node (lf 57728186064937) (lf 100066832859176) (lf 57728186064937) (lf 57728186064937)) (node (lf 16174948497) (lf 122604942622732) (lf 16174948497) (lf 16174948497)) (node (lf 7986896951) (lf 7453250292487068925960) (lf 7986896951) (lf 7986896951))) (node (node (lf 11745239183) (lf 963849490866044944) (lf 6979813424) (lf 11745239183)) (node (lf 31339638579221) (lf 9298239972726016966702) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553853078) (lf 93464864260138) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 909407) (lf 6789149493632830849036) (lf 909407) (lf 909407))) (node (node (lf 117108525670533) (lf 119856431841296) (lf 990893079265771576) (lf 117108525670533)) (node (lf 94902964506261946789871642) (lf 119859250413626) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990885) (lf 101162049855544) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 1098955282677858316) (lf 3490077) (lf 3490077))) (node (node (lf 221199) (lf 16912449560) (lf 990906273405468740) (lf 221199)) (node (lf 14430036103) (lf 1004393985495842824) (lf 14430036103) (lf 14430036103)) (node (lf 16040714415) (lf 990906280049344592) (lf 16040714415) (lf 16040714415)) (node (lf 3342667) (lf 909808495837659156) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9739988966106397196292) (lf 11274838056) (lf 93463052255274) (lf 9739988966106397196292)) (node (lf 15772115115) (lf 116559507521576) (lf 15772115115) (lf 15772115115)) (node (lf 120410953375891) (lf 81370236354580) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121032761) (lf 801715505026449416) (lf 8121032761) (lf 8121032761))) (node (node (lf 44533509398537) (lf 7084306408210998558736) (lf 111057654333488) (lf 44533509398537)) (node (lf 93696104730989123407855638) (lf 954868679756480564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825607806998102042) (lf 6375899184) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445859000902036996286) (lf 76973062094860) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429905047) (lf 1116978477548142616) (lf 909828287046959160) (lf 14429905047)) (node (lf 68723570860061) (lf 8855419045659984740416) (lf 68723570860061) (lf 68723570860061)) (node (lf 2007269) (lf 12818677820) (lf 2007269) (lf 2007269)) (node (lf 3326251) (lf 828743699055116308) (lf 3326251) (lf 3326251))) (node (node (lf 1826967) (lf 9150368772665060474908) (lf 108858899759174) (lf 1826967)) (node (lf 1053955576127045770) (lf 1004411577682149384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175186128) (lf 120953527591004) (lf 16175186128) (lf 16175186128)) (node (lf 3391835) (lf 1098959680724369428) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 828753598149492774) (lf 1204357)) (node (lf 1876101) (lf 113260167282716) (lf 1098992666073202768) (lf 1876101)) (node (lf 7315431437) (lf 765688908842614796) (lf 7315431437) (lf 7315431437)) (node (lf 2007157) (lf 8117197971152999383048) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 13087752250) (lf 93465736970282) (lf 13624254603)) (node (lf 35737416622121) (lf 7084369475098456277038) (lf 35737416622121) (lf 35737416622121)) (node (lf 7852499029) (lf 1004400584578973734) (lf 7852499029) (lf 7852499029)) (node (lf 16846250203) (lf 909801896486141960) (lf 16846250203) (lf 16846250203))) (node (node (lf 1812111379) (lf 1080943082922737680) (lf 97861098766386) (lf 1812111379)) (node (lf 35737953558569) (lf 16107044916) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820701) (lf 105015306321970) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 76973062193164) (lf 3285391) (lf 3285391))) (node (node (lf 14698373275) (lf 426008) (lf 134148203774012) (lf 14698373275)) (node (lf 96718788228421268288241712) (lf 138552693194836) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13282196226605860028456) (lf 14966128708) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359035) (lf 828743699860488212) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 909818391173873702) (lf 9463472261)) (node (lf 819750800968704134) (lf 95668786282536) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8191291231262545068174) (lf 909804096918732812) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028069) (lf 6789149491433807593480) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731940485) (lf 16644595832) (lf 936849882931986480) (lf 9731940485)) (node (lf 92487031301390908245950482) (lf 8855364992568851546158) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269653364884) (lf 122606687420454) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140754468946164) (lf 666609713886167052) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 15944596496403) (lf 9298023783451228373008) (lf 9002920932959310135346) (lf 15944596496403)) (node (lf 136902151184567) (lf 138550679928886) (lf 136902151184567) (lf 136902151184567)) (node (lf 778319) (lf 122607895019576) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 9002920912068589207564) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682645) (lf 1116998268757737496) (lf 134148204068924) (lf 121506840682645)) (node (lf 1728707) (lf 122604942254092) (lf 1728707) (lf 1728707)) (node (lf 7584211047) (lf 1004418179181199434) (lf 7584211047) (lf 7584211047)) (node (lf 3260741) (lf 1098959680723976212) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 107214866432024) (lf 936842186350526506) (lf 11208351879)) (node (lf 12416524455) (lf 102265856147496) (lf 12416524455) (lf 12416524455)) (node (lf 63227757764691) (lf 747678908379611156) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130775) (lf 828737101985349640) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 6198808649475800924176) (lf 111055641018416) (lf 11745222791)) (node (lf 64324987412501) (lf 963870381587218484) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120885273) (lf 1004423674591936554) (lf 8120885273) (lf 8120885273)) (node (lf 2105583) (lf 747674511205515276) (lf 2105583) (lf 2105583))) (node (node (lf 116558232961156) (lf 136349106503696) (lf 891813885987291192) (lf 116558232961156)) (node (lf 102816351084699) (lf 9298239979323086733370) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 1099000916973879352) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 747678906567671828) (lf 3473695) (lf 3473695))) (node (node (lf 86441664369572614215221262) (lf 756690502795198492) (lf 990907372917112900) (lf 86441664369572614215221262)) (node (lf 1704134) (lf 74773166424072) (lf 1704134) (lf 1704134)) (node (lf 62129722695761) (lf 114356189388880) (lf 62129722695761) (lf 62129722695761)) (node (lf 3490127) (lf 936830093333495828) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9740061028098951421956) (lf 1116999921649516590) (lf 93465736609834) (lf 9740061028098951421956)) (node (lf 129205167022219) (lf 117659019165736) (lf 129205167022219) (lf 129205167022219)) (node (lf 8043744303020015894674) (lf 909808494965243924) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754200477940) (lf 9002812823478508863496) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 82209907429036952849072136) (lf 9150341744470226436112) (lf 114356189265968) (lf 82209907429036952849072136)) (node (lf 135802102669491) (lf 1080969471201902644) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 114355585286192) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067521) (lf 9002812825677532119052) (lf 8658067521) (lf 8658067521))) (node (node (lf 1677893641) (lf 864783491727163416) (lf 936849884811231288) (lf 1677893641)) (node (lf 68723570810909) (lf 138551351017536) (lf 68723570810909) (lf 68723570810909)) (node (lf 7986798631) (lf 134155384815676) (lf 7986798631) (lf 7986798631)) (node (lf 3178801) (lf 909808493555744788) (lf 3178801) (lf 3178801))) (node (node (lf 1318945) (lf 864776894657495068) (lf 936859780415881290) (lf 1318945)) (node (lf 7315529803) (lf 1004418174752014344) (lf 7315529803) (lf 7315529803)) (node (lf 1990771) (lf 12818677864) (lf 1990771) (lf 1990771)) (node (lf 3514795) (lf 801731996492890150) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 936839987327270950) (lf 90117)) (node (lf 4362346521) (lf 100066027552796) (lf 111057923014730) (lf 4362346521)) (node (lf 7315628107) (lf 105012488142856) (lf 7315628107) (lf 7315628107)) (node (lf 7718199347) (lf 134153237332076) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731907717) (lf 116561319460916) (lf 93465736675370) (lf 9731907717)) (node (lf 26941189349415) (lf 138549740404776) (lf 26941189349415) (lf 26941189349415)) (node (lf 6241820755) (lf 1004423673115541524) (lf 6241820755) (lf 6241820755)) (node (lf 140754200461496) (lf 7748461248061741924360) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 88520417976457) (lf 7084333429808762830864) (lf 120953259130928) (lf 88520417976457)) (node (lf 135801968418983) (lf 981897974504865844) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 122610311200816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050865) (lf 7674674273965792755724) (lf 17249050865) (lf 17249050865))) (node (node (lf 3959660571) (lf 95661001654296) (lf 990893080071340088) (lf 3959660571)) (node (lf 516155) (lf 117661569302606) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 111057050353732) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 81371108605972) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1204363) (lf 3539313) (lf 990883183661121574) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 117658213859356) (lf 120953527664732) (lf 88858040197222780681601030)) (node (lf 100949364644900102929465358) (lf 1004400582834143244) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329300533) (lf 6567707497755597504520) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13624500363) (lf 1135020368882270286) (lf 909824986230177840) (lf 13624500363)) (node (lf 62125695688721) (lf 7822257252446690033710) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327672045637) (lf 105014501081126) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329366109) (lf 74774039003144) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10134659219) (lf 8855256889685120040976) (lf 1098976173398392882) (lf 10134659219)) (node (lf 66524279136281) (lf 105565330604086) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733455517) (lf 1004411580500721714) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178761) (lf 990868890010025996) (lf 3178761) (lf 3178761))) (node (node (lf 33537050976269) (lf 12214255640) (lf 111057654333500) (lf 33537050976269)) (node (lf 106115624272032) (lf 136353804124246) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040943819) (lf 134148203995204) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 8117396136133673811988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1220741) (lf 3539325) (lf 9002947947960004640806) (lf 1220741)) (node (lf 1384489) (lf 837761893560385576) (lf 1384489) (lf 1384489)) (node (lf 7583965263) (lf 990868890211549196) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982863572) (lf 8117315064743311228936) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1140973579) (lf 756683904919994384) (lf 1098979471933243440) (lf 1140973579)) (node (lf 133603213598867) (lf 119858445107246) (lf 133603213598867) (lf 133603213598867)) (node (lf 47834326425623) (lf 1099000915765919782) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056879) (lf 7674512144379207122956) (lf 1056879) (lf 1056879))) (node (node (lf 46732801187861) (lf 116557896908816) (lf 9003001997752602951730) (lf 46732801187861)) (node (lf 136352328261814) (lf 8855301948771138011194) (lf 136352328261814) (lf 136352328261814)) (node (lf 942181) (lf 1004413779926663224) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 9002947933666353479692) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489084556) (lf 1117009263874179096) (lf 936859778536783940) (lf 990879889489084556)) (node (lf 12027736546106338197510) (lf 860264503768612872) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194343) (lf 122609103339594) (lf 16175194343) (lf 16175194343)) (node (lf 3227975) (lf 81370840334356) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7305658333200028598407) (lf 136352529055768) (lf 7453286339975785627690) (lf 7305658333200028598407)) (node (lf 1400875) (lf 105564391079976) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222074355730) (lf 860285395295158292) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 936823494652854280) (lf 16577781943) (lf 16577781943))) (node (node (lf 26939175854093) (lf 7822122127965194256400) (lf 7248314416) (lf 26939175854093)) (node (lf 11363464596172608782356) (lf 1135007169977434164) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 189124053745688) (lf 1099000916034355242) (lf 189124053745688) (lf 189124053745688)) (node (lf 2056415) (lf 765688909715030028) (lf 2056415) (lf 2056415))) (node (node (lf 5838675991) (lf 756690501989793816) (lf 101162049634360) (lf 5838675991)) (node (lf 1126004372998013082) (lf 8855392024062220468288) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 122609103093820) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 6789167512429386874900) (lf 3309863) (lf 3309863))) (node (node (lf 1826977) (lf 8855193845887406506012) (lf 120953527566404) (lf 1826977)) (node (lf 6107553867) (lf 1004403881100640264) (lf 6107553867) (lf 6107553867)) (node (lf 111225898279995991999184944) (lf 115455969452114) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3424599) (lf 945837292856688660) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 90119) (lf 3260777) (lf 801731997700866086) (lf 90119)) (node (lf 12953329809) (lf 9150422815860589019164) (lf 945870277937086544) (lf 12953329809)) (node (lf 7315529797) (lf 1098953083654496264) (lf 7315529797) (lf 7315529797)) (node (lf 16443662515) (lf 6124949611188743929864) (lf 16443662515) (lf 16443662515))) (node (node (lf 1138699) (lf 138551552344116) (lf 909820590197129258) (lf 1138699)) (node (lf 96218744414351) (lf 819750793317351470) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995625029) (lf 81371108990996) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255135803) (lf 9002839845076273135624) (lf 8255135803) (lf 8255135803))) (node (node (lf 720655664502898824) (lf 8855220860888101011472) (lf 134148204068912) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 1080980466318344244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 12818677808) (lf 1810525) (lf 1810525)) (node (lf 17248952513) (lf 828739304498331660) (lf 17248952513) (lf 17248952513))) (node (node (lf 10537361547) (lf 1080959575597105176) (lf 1098979471933636664) (lf 10537361547)) (node (lf 1564859) (lf 138552290541646) (lf 1564859) (lf 1564859)) (node (lf 66528037642341) (lf 115455096930372) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 801722102096216084) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1089541) (lf 3309941) (lf 936839987327434790) (lf 1089541)) (node (lf 100617059377319) (lf 136349911810076) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300559) (lf 122604942229516) (lf 114912858300559) (lf 114912858300559)) (node (lf 112434676557187077582258228) (lf 7748299118475156291592) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1140957189) (lf 1117009268907638868) (lf 97863514603568) (lf 1140957189)) (node (lf 62126769446929) (lf 7822284274044454305838) (lf 62126769446929) (lf 62126769446929)) (node (lf 134705007206611) (lf 1004413778718703654) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792889672658419804) (lf 936823496263729160) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013723795) (lf 102264245534736) (lf 945853783786160178) (lf 12013723795)) (node (lf 31339638497305) (lf 113261912113206) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510666338460) (lf 105015306682418) (lf 121510666338460) (lf 121510666338460)) (node (lf 3293449) (lf 7453376395475658784780) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736280076) (lf 12482723864) (lf 114356457701436) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 136354072559706) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772246187) (lf 990900776048754758) (lf 15772246187) (lf 15772246187)) (node (lf 3473729) (lf 81368424349716) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 1098969576328986662) (lf 2617319431)) (node (lf 57728185999399) (lf 1080956277062271016) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513271052884099088) (lf 122604942589964) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2023543) (lf 765686706665242632) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 864770297587499024) (lf 114354578489392) (lf 5301985295)) (node (lf 133053390676114) (lf 136351119769646) (lf 133053390676114) (lf 133053390676114)) (node (lf 1108007568553951430) (lf 105014769451050) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007711) (lf 666609717912698892) (lf 1007711) (lf 1007711))) (node (node (lf 83418980840616371454885892) (lf 117657408552976) (lf 101159633649720) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 9298113878533520130106) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 990896933730746424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 990868891083964428) (lf 3375389) (lf 3375389))) (node (node (lf 270351) (lf 14630469656) (lf 111057922768964) (lf 270351)) (node (lf 15503843527) (lf 1004384089891045384) (lf 15503843527) (lf 15503843527)) (node (lf 16040943791) (lf 1098989367538212938) (lf 16040943791) (lf 16040943791)) (node (lf 3195211) (lf 7674755343157132083220) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541129293829) (lf 13087506460) (lf 7674674290458467172394) (lf 22541129293829)) (node (lf 11745452171) (lf 113260972589096) (lf 11745452171) (lf 11745452171)) (node (lf 133605361361107) (lf 828743701672427540) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121131113) (lf 74774038839304) (lf 8121131113) (lf 8121131113))) (node (node (lf 44531361882121) (lf 6420223621556246741008) (lf 108858899480624) (lf 44531361882121)) (node (lf 31339772796967) (lf 1080966172666970164) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 12818284592) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023615) (lf 936825693676109836) (lf 2023615) (lf 2023615))) (node (node (lf 14429642899) (lf 864776894657298456) (lf 7674755362948341383224) (lf 14429642899)) (node (lf 68723839311931) (lf 8855401031261475225664) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 122610311200828) (lf 7852630117) (lf 7852630117)) (node (lf 3195179) (lf 7674611227969055965204) (lf 3195179) (lf 3195179))) (node (node (lf 1826971) (lf 7822203199355556839452) (lf 134148204101700) (lf 1826971)) (node (lf 129207314768011) (lf 74773166587912) (lf 129207314768011) (lf 129207314768011)) (node (lf 111225898279994892218925104) (lf 1099000918718709842) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3293529) (lf 9003001981259928535060) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 7305739406784581795878) (lf 77978150488493595035746308)) (node (lf 417827) (lf 8855301932278463594524) (lf 9003002014245277368400) (lf 417827)) (node (lf 7315529741) (lf 860278797688422412) (lf 7315529741) (lf 7315529741)) (node (lf 16846315699) (lf 630578719186059272) (lf 16846315699) (lf 16846315699))) (node (node (lf 9597722763) (lf 13087719478) (lf 936842187961401386) (lf 9597722763)) (node (lf 1071961176664260750) (lf 11677368366) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 46734814781461) (lf 105014500917286) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 74773770502152) (lf 16980598971) (lf 16980598971))) (node (node (lf 936836693155217544) (lf 864770297587728400) (lf 828760194950823986) (lf 936836693155217544)) (node (lf 31339772813353) (lf 1080981565829988404) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241869853) (lf 134155384815664) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 936825693676208140) (lf 3195139) (lf 3195139))) (node (node (lf 14698111123) (lf 102258474123288) (lf 120952453627964) (lf 14698111123)) (node (lf 35738222010417) (lf 9298140914424935563348) (lf 35738222010417) (lf 35738222010417)) (node (lf 13282160193960349040680) (lf 6979878975) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424567) (lf 801722104512135188) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1098969576328691750) (lf 1409392645)) (node (lf 127005875314855) (lf 783718697629237288) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717255) (lf 891789698409218060) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028083) (lf 9002677715489687502856) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731940491) (lf 14631329882) (lf 101159633616944) (lf 9731940491)) (node (lf 32439284441139) (lf 9150449847353957941294) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184283858) (lf 1004423674323501094) (lf 134155184283858) (lf 134155184283858)) (node (lf 139105067245789) (lf 74774039298056) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161436819) (lf 105562780467216) (lf 1098976173398458418) (lf 14161436819)) (node (lf 66524816023577) (lf 119858981978166) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 1098983324385181746) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 8117477196528920117260) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230805) (lf 963875879145439256) (lf 120953527566396) (lf 121506572230805)) (node (lf 680003) (lf 138554572243056) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 1098987168514957382) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178821) (lf 990873288056471572) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 107214061027352) (lf 93463052156970) (lf 10134560903)) (node (lf 57727649128457) (lf 9150404808059149271080) (lf 57727649128457) (lf 57727649128457)) (node (lf 131955422773392) (lf 1098955282677751820) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986667575) (lf 765686710423339016) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892722831) (lf 9663873040) (lf 7248248880) (lf 13892722831)) (node (lf 64325255864371) (lf 837769590141796404) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 122606955561002) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138689183988937637950) (lf 747674508521160716) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85771907383428) (lf 8855419019271705673744) (lf 101162049568824) (lf 85771907383428)) (node (lf 94905178124558541550665770) (lf 131953878499386) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876163) (lf 105015709368376) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 747678905225494548) (lf 3522845) (lf 3522845))) (node (node (lf 778267) (lf 1117024657037197336) (lf 114356189265988) (lf 778267)) (node (lf 15503777927) (lf 765686709819359240) (lf 15503777927) (lf 15503777927)) (node (lf 8855513644349823500462) (lf 990906273606893648) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359055) (lf 9002920916466635718676) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740061023700435124228) (lf 13087604776) (lf 909820588183748650) (lf 9740061023700435124228)) (node (lf 15771984011) (lf 8855392010868080934952) (lf 15771984011) (lf 15771984011)) (node (lf 133605092909203) (lf 122605479165972) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445950943288) (lf 7453286321284087955464) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 82209907356971112272592904) (lf 7822176171160722800656) (lf 111057922768944) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 963875879145439284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 14965833776) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 1098955282677366796) (lf 2105473) (lf 2105473))) (node (node (lf 963870385950048390) (lf 783718697226534936) (lf 9002920936257845018680) (lf 963870385950048390)) (node (lf 35738221977629) (lf 9298140903429819285568) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 7248535612) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 81367887380500) (lf 3359023) (lf 3359023))) (node (node (lf 1564815) (lf 9297942725255005323292) (lf 1098987168515063878) (lf 1564815)) (node (lf 1053962173196812426) (lf 1004413776705437704) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541456) (lf 122610311331932) (lf 140753663541456) (lf 140753663541456)) (node (lf 3490139) (lf 765703199339659302) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 91264028999718) (lf 1597573)) (node (lf 15302197380) (lf 116558702215196) (lf 9003002015344788996178) (lf 15302197380)) (node (lf 7315628045) (lf 1004396184787566604) (lf 7315628045) (lf 7315628045)) (node (lf 68727329415221) (lf 630578721601978376) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11476787339) (lf 1135014320964337722) (lf 1098971775352274986) (lf 11476787339)) (node (lf 26941189333009) (lf 100067235512366) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241820693) (lf 860288695038050342) (lf 6241820693) (lf 6241820693)) (node (lf 16846250171) (lf 936823494653018120) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422724115) (lf 1134986279256490000) (lf 936846584397135922) (lf 3422724115)) (node (lf 35737953558553) (lf 16643981364) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556701) (lf 122607492366386) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293443) (lf 891789696731480076) (lf 3293443) (lf 3293443))) (node (node (lf 8043618171440365453450) (lf 131948911951896) (lf 108858631045180) (lf 8043618171440365453450)) (node (lf 96718788228421268288241696) (lf 9298239993616737894484) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 12818677828) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 7305739396888977145876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 909818391442309158) (lf 10000343173)) (node (lf 1035927981531660455) (lf 8855220874082240544808) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781650092566125297806) (lf 1004413776973873164) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104933028053) (lf 747672308961034248) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537279629) (lf 16913031292) (lf 945857082320945200) (lf 10537279629)) (node (lf 92487031319405306755432466) (lf 116559910174766) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134155184283796) (lf 105014501408806) (lf 134155184283796) (lf 134155184283796)) (node (lf 1153060609606975708) (lf 6789068428839538032652) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 29138736029715) (lf 7822347307946563190800) (lf 936846586007912498) (lf 29138736029715)) (node (lf 136901614297257) (lf 9150666024534118629430) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827035) (lf 101161445654584) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 7748569336651822268428) (lf 3490065) (lf 3490065))) (node (node (lf 121506840682637) (lf 1135012667535654936) (lf 134148204101692) (lf 121506840682637)) (node (lf 11953940565910645915652) (lf 105013293342740) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211023) (lf 990902975072010314) (lf 7584211023) (lf 7584211023)) (node (lf 3293509) (lf 909808493555908628) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 107215269134360) (lf 990885382684278826) (lf 13355835527)) (node (lf 11342766217) (lf 8855274917277769089064) (lf 11342766217) (lf 11342766217)) (node (lf 102158438020456222141603906) (lf 1004393986301149204) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130743) (lf 74770817613832) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 6420169578360718196752) (lf 114354578554928) (lf 13892706439)) (node (lf 33538930286613) (lf 981884780365135924) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120868889) (lf 105014769811498) (lf 8120868889) (lf 8120868889)) (node (lf 2105567) (lf 6789167508031340363788) (lf 2105567) (lf 2105567))) (node (node (lf 954848892909928580) (lf 138548129792016) (lf 909828284765208632) (lf 954848892909928580)) (node (lf 138001260109979) (lf 9298276008120105762874) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 12818350140) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 7674593213570546450452) (lf 3490079) (lf 3490079))) (node (node (lf 1319067) (lf 7084306414808068325404) (lf 115455700910148) (lf 1319067)) (node (lf 1622152) (lf 122604673695752) (lf 1622152) (lf 1622152)) (node (lf 62129722695729) (lf 114356457824336) (lf 62129722695729) (lf 62129722695729)) (node (lf 3211601) (lf 936830093601931284) (lf 3211601) (lf 3211601)))) (node (node (node (lf 92918464454791) (lf 107214597963828) (lf 909820588183814186) (lf 92918464454791)) (node (lf 1053944579064422538) (lf 8855401018067335692328) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8929188018558074372242) (lf 1004413777510744084) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153058410315284664) (lf 828737102253850632) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 82209907429036952849055752) (lf 9297915697060171284496) (lf 114356457701424) (lf 82209907429036952849055752)) (node (lf 101717107859607) (lf 1116998268757737524) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 122609505796144) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034801) (lf 828739301277106188) (lf 8658034801) (lf 8658034801))) (node (node (lf 3825410069) (lf 11274616856) (lf 9002947957855609290808) (lf 3825410069)) (node (lf 11658900736126696767540) (lf 9150666030031676768320) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 6912794663) (lf 108864469516356) (lf 6912794663) (lf 6912794663)) (node (lf 3211569) (lf 936830091722620948) (lf 3211569) (lf 3211569))) (node (node (lf 2214830105) (lf 954848888547082268) (lf 945866979402203210) (lf 2214830105)) (node (lf 5436432397) (lf 990896930509520904) (lf 5436432397) (lf 5436432397)) (node (lf 7852679251) (lf 7248609375) (lf 7852679251) (lf 7852679251)) (node (lf 3162467) (lf 828753594659766310) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 990883183661023270) (lf 155653)) (node (lf 4362346513) (lf 7084387479601361141788) (lf 1098989367538286666) (lf 4362346513)) (node (lf 6241738765) (lf 74774039224328) (lf 6241738765) (lf 6241738765)) (node (lf 16577896691) (lf 134148204101727) (lf 16577896691) (lf 16577896691))) (node (node (lf 11342520453) (lf 548916) (lf 7674755355251759988778) (lf 11342520453)) (node (lf 61026049810471) (lf 9150666016837537234984) (lf 61026049810471) (lf 61026049810471)) (node (lf 5704933445) (lf 105013293416468) (lf 5704933445) (lf 5704933445)) (node (lf 2056315) (lf 8117396129536604045320) (lf 2056315) (lf 2056315))) (node (node (lf 114908697043081) (lf 7822203192758487072784) (lf 120953527566384) (lf 114908697043081)) (node (lf 7010591510958326464662) (lf 13825065012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 12818645040) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050817) (lf 7748461250260765179916) (lf 17249050817) (lf 17249050817))) (node (node (lf 6107144219) (lf 819750793317302296) (lf 990893080339775544) (lf 6107144219)) (node (lf 516151) (lf 119860592590926) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 122609103093828) (lf 15503777959) (lf 15503777959)) (node (lf 3326259) (lf 1098959680723877908) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597579) (lf 3178869) (lf 91266444918822) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 8855401011470265925660) (lf 1098999263142936668) (lf 88859811120685952419553314)) (node (lf 100949364644900102929432590) (lf 860288693293219852) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329169461) (lf 6789068426640514777096) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7453250302387237781643) (lf 14227767331) (lf 936846584397054000) (lf 7453250302387237781643)) (node (lf 35737416572945) (lf 102266258800686) (lf 35737416572945) (lf 35737416572945)) (node (lf 51132995510293) (lf 91265841004582) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366077) (lf 7674755336560062316552) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10403094675) (lf 9150404794865009737744) (lf 891810587452407858) (lf 10403094675)) (node (lf 35737953542185) (lf 8855301946572114755638) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103053766813) (lf 936846585403932722) (lf 139103053766813) (lf 139103053766813)) (node (lf 3211529) (lf 76972793823244) (lf 3211529) (lf 3211529))) (node (node (lf 85835946946058649289785356) (lf 1080963973643681816) (lf 111057922768956) (lf 85835946946058649289785356)) (node (lf 140750441922744) (lf 138552827412566) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040943787) (lf 134155384815684) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 828743702276407316) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3359103) (lf 9002956955159259398182) (lf 1105927)) (node (lf 31339370061863) (lf 864783491727261736) (lf 31339370061863) (lf 31339370061863)) (node (lf 5436465169) (lf 1004423672578670604) (lf 5436465169) (lf 5436465169)) (node (lf 1117027414004498644) (lf 747672311913824264) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1140973575) (lf 783705503086870544) (lf 4563894320) (lf 1140973575)) (node (lf 102266796662930) (lf 8855419035764380090414) (lf 102266796662930) (lf 102266796662930)) (node (lf 103367511432038389123694614) (lf 105014769352746) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1056863) (lf 7748299120674179547148) (lf 1056863) (lf 1056863))) (node (node (lf 83418980732527781374738436) (lf 8855391997673941401616) (lf 97863783481394) (lf 83418980732527781374738436)) (node (lf 136351858475176) (lf 9150449853951027707962) (lf 136351858475176) (lf 136351858475176)) (node (lf 876647) (lf 936849883938816056) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 945832894541742092) (lf 3293461) (lf 3293461))) (node (node (lf 990878240020267148) (lf 1135023662652096536) (lf 945866977925742660) (lf 990878240020267148)) (node (lf 12027736550504384708614) (lf 630578720997998600) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194319) (lf 111063493083210) (lf 16175194319) (lf 16175194319)) (node (lf 3260743) (lf 81371108769812) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 138551552344088) (lf 9002812842170206535722) (lf 1122313)) (node (lf 10994736874783047434250) (lf 8855301938875533361192) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410953392339) (lf 801722103908155412) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577650871) (lf 945830694041813000) (lf 16577650871) (lf 16577650871))) (node (node (lf 26939175854089) (lf 85771570872336) (lf 134148203774000) (lf 26939175854089)) (node (lf 11363716799950966136882) (lf 864793387331960884) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 189124053729304) (lf 105015306240048) (lf 189124053729304) (lf 189124053729304)) (node (lf 2056383) (lf 828739301008605196) (lf 2056383) (lf 2056383))) (node (node (lf 3691175955) (lf 783712100156669976) (lf 101162318069816) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 9150539929242110165056) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 114355585286204) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 765693304540315668) (lf 3326247) (lf 3326247))) (node (node (lf 1269911) (lf 9297915703657241051164) (lf 1098999263142838340) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 105012487749640) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111225344864161882050265136) (lf 122609640243282) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3178841) (lf 9002956945263654748180) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155655) (lf 3309929) (lf 801732000116785190) (lf 155655)) (node (lf 105563922071696) (lf 9297996768450533867548) (lf 945870278205522000) (lf 105563922071696)) (node (lf 5436383245) (lf 1099000913752653832) (lf 5436383245) (lf 5436383245)) (node (lf 16577880275) (lf 630578717843881992) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 878304194132918326) (lf 909820590465564714) (lf 2885787659)) (node (lf 131403384971431) (lf 837765192095268910) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045651) (lf 122605479493652) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599027) (lf 74771354583048) (lf 16980599027) (lf 16980599027))) (node (node (lf 936828446616682632) (lf 9150368766067990708240) (lf 134148204101680) (lf 936828446616682632)) (node (lf 9076653868811560468630) (lf 1135023662652096564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 14966161456) (lf 6241869909) (lf 6241869909)) (node (lf 1157563659344281792) (lf 9002839847275296391180) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 12550643867) (lf 1116988373152940056) (lf 1098979471933669432) (lf 12550643867)) (node (lf 1564855) (lf 117661971955796) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 122609640030276) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506485) (lf 7674647256766074994708) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3252619) (lf 945847186716393510) (lf 872488965)) (node (lf 96218610196615) (lf 138548935098396) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967751) (lf 105012756250636) (lf 131405666967751) (lf 131405666967751)) (node (lf 112434528969722038816768052) (lf 8117233999950018412552) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1946296333) (lf 1135023667417153620) (lf 97863783039024) (lf 1946296333)) (node (lf 11216124835161333678120) (lf 7896071250339426730030) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 121510330785941) (lf 1004417077253636134) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672658419772) (lf 936823496532164616) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161207443) (lf 8855274904083629555728) (lf 990889780730953778) (lf 14161207443)) (node (lf 66524279119897) (lf 116560447045686) (lf 66524279119897) (lf 66524279119897)) (node (lf 1135028616763703452) (lf 105015306715186) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326217) (lf 891789699281633292) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663780156267462668) (lf 1080966172666970136) (lf 1098992666072973372) (lf 85837127663780156267462668)) (node (lf 565315) (lf 138553095848026) (lf 565315) (lf 565315)) (node (lf 1126030764498567338) (lf 1004423676470984774) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506497) (lf 891794094777925652) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764803079) (lf 3539327) (lf 1098969576329019430) (lf 4764803079)) (node (lf 57727112241161) (lf 1134999473396023336) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948559) (lf 105012756578316) (lf 16174948559) (lf 16174948559)) (node (lf 8121147479) (lf 6789167505832317108232) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 927820693310210064) (lf 115454224334896) (lf 9731956875)) (node (lf 1089973376620322962) (lf 138550143057966) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 999917328870719638) (lf 122606955495466) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974959) (lf 9002677717688710758412) (lf 974959) (lf 974959))) (node (node (lf 83418980840616371656237060) (lf 8855401004873196158992) (lf 909828284765143096) (lf 83418980840616371656237060)) (node (lf 33539064487979) (lf 117660227125306) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1004423675531460664) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 76973062553612) (lf 3440925) (lf 3440925))) (node (node (lf 778273) (lf 16107044888) (lf 1098989367538040900) (lf 778273)) (node (lf 13893165191) (lf 860278797419986952) (lf 13893165191) (lf 13893165191)) (node (lf 16040911055) (lf 1099000918181838922) (lf 16040911055) (lf 16040911055)) (node (lf 3244363) (lf 8117477200926966628372) (lf 3244363) (lf 3244363)))) (node (node (node (lf 22541666230281) (lf 1135014318951071772) (lf 828755796904312874) (lf 22541666230281)) (node (lf 15772016811) (lf 9150512894450206359592) (lf 15772016811) (lf 15772016811)) (node (lf 120410819158163) (lf 105013293056020) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528306077753) (lf 1098953083654111240) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 44533509398541) (lf 756683905725431824) (lf 936859778536783920) (lf 44533509398541)) (node (lf 65424633258023) (lf 1135009369000722484) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033349713947) (lf 14965768240) (lf 50033349713947) (lf 50033349713947)) (node (lf 1958111) (lf 990868890009862156) (lf 1958111) (lf 1958111))) (node (node (lf 12282159239) (lf 10469212184) (lf 8117477220718175928376) (lf 12282159239)) (node (lf 33539064504349) (lf 9150548936441364922432) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693637) (lf 12818645052) (lf 7315693637) (lf 7315693637)) (node (lf 3244331) (lf 9002776801278559600660) (lf 3244331) (lf 3244331))) (node (node (lf 1237135) (lf 95667980976156) (lf 909835983359918150) (lf 1237135)) (node (lf 1053962173398212802) (lf 122604673859592) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 140753663541456) (lf 120959097700444) (lf 140753663541456) (lf 140753663541456)) (node (lf 3342681) (lf 81371109064724) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 7674674288259443916838) (lf 1106053)) (node (lf 1384581) (lf 9150449837458353291292) (lf 114356457898064) (lf 1384581)) (node (lf 7315628101) (lf 1004393985764278284) (lf 7315628101) (lf 7315628101)) (node (lf 16309182643) (lf 7453115184498247565320) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403029131) (lf 1116999922186387510) (lf 936842188229836842) (lf 10403029131)) (node (lf 1071961176664227982) (lf 1080959575597154350) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 122606686961702) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315739) (lf 74774038937608) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 954842291477315600) (lf 828760195219259442) (lf 1204243)) (node (lf 31339772813337) (lf 14630469684) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605853) (lf 860288695843356722) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 990868890009960460) (lf 3219847) (lf 3219847))) (node (node (lf 12550627467) (lf 105557411659800) (lf 6979878972) (lf 12550627467)) (node (lf 35738221944865) (lf 131955623329876) (lf 35738221944865) (lf 35738221944865)) (node (lf 13282196222757368004648) (lf 12818645060) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506487) (lf 9002812830075578630164) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 9002902911963730853926) (lf 4630618117)) (node (lf 100617059360903) (lf 7084333443002902364200) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 1004411577950584844) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641320661) (lf 6272640657369000624136) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537246859) (lf 1135026965952036954) (lf 891813885987192880) (lf 10537246859)) (node (lf 30240126951443) (lf 9298023799943902789678) (lf 30240126951443) (lf 30240126951443)) (node (lf 120960574963860) (lf 105014501376038) (lf 120960574963860) (lf 120960574963860)) (node (lf 141304224719069) (lf 1098953083654569992) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7748434236364146507923) (lf 8855301925681393827856) (lf 8117477217419641045042) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 131953610063926) (lf 66524279021593) (lf 66524279021593)) (node (lf 778331) (lf 1099000916571226162) (lf 778331) (lf 778331)) (node (lf 3375377) (lf 909804097522712588) (lf 3375377) (lf 3375377))) (node (node (lf 121506572230797) (lf 12885426200) (lf 1098999263142838332) (lf 121506572230797)) (node (lf 1630403) (lf 138555109113976) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 1099000917913403462) (lf 1957999) (lf 1957999)) (node (lf 3195205) (lf 81370840268820) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 13086654488) (lf 891806189405732906) (lf 11208302727)) (node (lf 57728185999369) (lf 7084387486198430908456) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 1099000914021089292) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 765686710691774472) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 1080943082922508304) (lf 134148203708464) (lf 11745222795)) (node (lf 33538661834773) (lf 864791188308672564) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120885333) (lf 945860936517435434) (lf 8120885333) (lf 8120885333)) (node (lf 2105595) (lf 7674593209172499939340) (lf 2105595) (lf 2105595))) (node (node (lf 954848892909928580) (lf 9150566924451595370512) (lf 101162318004280) (lf 954848892909928580)) (node (lf 94905178124558541550665754) (lf 136351925076026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 122607895412792) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 6789149498030877360148) (lf 3359007) (lf 3359007))) (node (node (lf 188431) (lf 1135039055815114776) (lf 114356457701444) (lf 188431)) (node (lf 8486466157489704943750) (lf 1004396184519131144) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 1004423677142073424) (lf 1974385) (lf 1974385)) (node (lf 3408207) (lf 7748569341049868779540) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9740061028098481635332) (lf 11677491246) (lf 990885382684377130) (lf 9740061028098481635332)) (node (lf 102816082649227) (lf 9150539916047970631720) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361344659) (lf 891794096455729172) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775554745) (lf 801715507442368520) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 82209907429028706310520840) (lf 92368640737296) (lf 1098989367538040880) (lf 82209907429028706310520840)) (node (lf 101717107957927) (lf 981890277923356724) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 122608834625584) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067577) (lf 6789203536828359393292) (lf 8658067577) (lf 8658067577))) (node (node (lf 1677910025) (lf 92362466721816) (lf 8117504242315940200504) (lf 1677910025)) (node (lf 68723839311925) (lf 131954281152576) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274567) (lf 14966161468) (lf 7047274567) (lf 7047274567)) (node (lf 3440943) (lf 81368424251412) (lf 3440943) (lf 3440943))) (node (node (lf 1826959) (lf 819740897712701468) (lf 8117504252211544850506) (lf 1826959)) (node (lf 8634058124478159274122) (lf 936823495659749384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541456) (lf 1098999263142862940) (lf 140753663541456) (lf 140753663541456)) (node (lf 3178845) (lf 7453250308979743342630) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 891803990382575654) (lf 1138823)) (node (lf 1368103) (lf 8855392004271011168284) (lf 115455969525842) (lf 1368103)) (node (lf 1695823) (lf 105012756086796) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 630578721870413832) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624270987) (lf 13087801408) (lf 828760191729549360) (lf 13624270987)) (node (lf 62125695688745) (lf 8855256906177794457646) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852433477) (lf 1004403883113906214) (lf 7852433477) (lf 7852433477)) (node (lf 16846119099) (lf 945830694041976840) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570207763) (lf 7084369458605781860368) (lf 945853783786094642) (lf 5570207763)) (node (lf 66524816023607) (lf 16912449588) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369885) (lf 105015306387506) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 909804095509397516) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 136347495333912) (lf 108858899480636) (lf 1286173)) (node (lf 96718788228421268288176160) (lf 9298276022413756923988) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315742795) (lf 7248535620) (lf 7315742795) (lf 7315742795)) (node (lf 3440955) (lf 7453313349478921994260) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122437) (lf 3416479) (lf 8117504232420335550502) (lf 1122437)) (node (lf 1035923583082487942) (lf 9150368779262130241576) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781650092566125265038) (lf 936825694683004940) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641205973) (lf 747672309497905160) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537246853) (lf 1135039060579942512) (lf 990893079265738800) (lf 10537246853)) (node (lf 102816619585683) (lf 8855392014166615818286) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 122606687453222) (lf 1761367) (lf 1761367)) (node (lf 140754468946140) (lf 666609714691473420) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 29139004497941) (lf 113259361976336) (lf 936846586276347954) (lf 29139004497941)) (node (lf 136902151184553) (lf 9298276005921082507318) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827031) (lf 122607895085112) (lf 1827031) (lf 1827031)) (node (lf 3522833) (lf 8117504218126684389388) (lf 3522833) (lf 3522833))) (node (node (lf 121506572181645) (lf 13825064984) (lf 909835981346619460) (lf 121506572181645)) (node (lf 1630279) (lf 12818571312) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 1004423676739420234) (lf 7584210991) (lf 7584210991)) (node (lf 3342661) (lf 936830091722784788) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 113262784528408) (lf 93465468076074) (lf 11208417415)) (node (lf 101716168335497) (lf 9297996775047603634216) (lf 101716168335497) (lf 101716168335497)) (node (lf 102157552558725185994768402) (lf 860280997248581652) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880279) (lf 74771354484744) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 702640710196887568) (lf 115454224400432) (lf 13892968591)) (node (lf 64325524332597) (lf 12214255668) (lf 64325524332597) (lf 64325524332597)) (node (lf 189124053745748) (lf 105014769844266) (lf 189124053745748) (lf 189124053745748)) (node (lf 2105535) (lf 765688907030675468) (lf 2105535) (lf 2105535))) (node (node (lf 116558702747780) (lf 9150666003643397701648) (lf 936849882932084792) (lf 116558702747780)) (node (lf 855786745484361882) (lf 113262583201856) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925315) (lf 6375899196) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 747678908983590932) (lf 3162407) (lf 3162407))) (node (node (lf 1319063) (lf 7600815248872875294748) (lf 115455969345604) (lf 1319063)) (node (lf 13960265864) (lf 860285394489851912) (lf 13960265864) (lf 13960265864)) (node (lf 62129722499121) (lf 1098992666073096272) (lf 62129722499121) (lf 62129722499121)) (node (lf 3162451) (lf 9002947938064399990804) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9731907719) (lf 107214866432052) (lf 936842186350690346) (lf 9731907719)) (node (lf 1400973) (lf 119858042454056) (lf 1400973) (lf 1400973)) (node (lf 8929206032956583854226) (lf 936830092729516052) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153058410315284664) (lf 828737102790721544) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 79724190736521) (lf 783705503489703952) (lf 1098992666072973360) (lf 79724190736521)) (node (lf 135802102669479) (lf 1135012667535654964) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 115461539381296) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034753) (lf 828739301813977100) (lf 8658034753) (lf 8658034753))) (node (node (lf 3825410057) (lf 1080956277062172696) (lf 945857083797553208) (lf 3825410057)) (node (lf 11658900734477227950108) (lf 9298239982621621616704) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16040911047) (lf 108858027065412) (lf 16040911047) (lf 16040911047)) (node (lf 3244337) (lf 945837291111579668) (lf 3244337) (lf 3244337))) (node (node (lf 2214830097) (lf 10469408796) (lf 945866979670638666) (lf 2214830097)) (node (lf 6241738821) (lf 990866691188293640) (lf 6241738821) (lf 6241738821)) (node (lf 7852679219) (lf 14966161512) (lf 7852679219) (lf 7852679219)) (node (lf 3195235) (lf 91263492030502) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 286725) (lf 3211625) (lf 91266713255974) (lf 286725)) (node (lf 10805813393) (lf 102265050841116) (lf 1098989367538319434) (lf 10805813393)) (node (lf 7315480589) (lf 122604674187272) (lf 7315480589) (lf 7315480589)) (node (lf 16846332147) (lf 134155384815724) (lf 16846332147) (lf 16846332147))) (node (node (lf 11342585993) (lf 1597492) (lf 7748542331546732412970) (lf 11342585993)) (node (lf 91277957943850287122169870) (lf 9298239969427482083368) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852433491) (lf 81370840555540) (lf 7852433491) (lf 7852433491)) (node (lf 8389615707) (lf 828737105206640648) (lf 8389615707) (lf 8389615707))) (node (node (lf 114909770817677) (lf 7895990169053459496976) (lf 1098999263142838320) (lf 114909770817677)) (node (lf 9076653869361651925158) (lf 981901273039798324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 6980100144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018097) (lf 8117396131735627300876) (lf 17249018097) (lf 17249018097))) (node (node (lf 6107389979) (lf 864786790262095896) (lf 9003002001051137835064) (lf 6107389979)) (node (lf 516143) (lf 131955220676686) (lf 516143) (lf 516143)) (node (lf 1108016365720617126) (lf 114362027737156) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375413) (lf 6789203541226405904404) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3195253) (lf 91266713354278) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 119857237147676) (lf 1098999263142969436) (lf 88859811084653856798556166)) (node (lf 114912858300615) (lf 1004403881369075724) (lf 114912858300615) (lf 114912858300615)) (node (lf 112434676557187077582389332) (lf 666607515668217864) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1155085) (lf 14227767363) (lf 945853783786012720) (lf 1155085)) (node (lf 62126769446953) (lf 8855274920576303972398) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045589) (lf 122606687125542) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329235005) (lf 909801898499457032) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013707411) (lf 7084387473004291375120) (lf 909824986230325298) (lf 12013707411)) (node (lf 35737953542169) (lf 9150449851752004452406) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103053717661) (lf 1004418177570586674) (lf 139103053717661) (lf 139103053717661)) (node (lf 3227913) (lf 76973062258700) (lf 3227913) (lf 3227913))) (node (node (lf 85837127537679366701088780) (lf 1116992771199516696) (lf 1098989367538040892) (lf 85837127537679366701088780)) (node (lf 1153027620231119008) (lf 9150666042126304673878) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250187) (lf 1004417079401119814) (lf 16846250187) (lf 16846250187)) (node (lf 3408193) (lf 828743702544842772) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 990883184466690086) (lf 1006706695)) (node (lf 26940786663433) (lf 954855485616848936) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434513) (lf 105012756545548) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135041812513980628) (lf 747672312182259720) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3154255887) (lf 79168327057424) (lf 108856349261872) (lf 3154255887)) (node (lf 133053390700723) (lf 9298140893534214635566) (lf 133053390700723) (lf 133053390700723)) (node (lf 135804116164807) (lf 860285396771553322) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007735) (lf 8117234002149041668108) (lf 1007735) (lf 1007735))) (node (node (lf 83418980840616371656237074) (lf 9150539902853831098384) (lf 1098976173398753330) (lf 83418980840616371656237074)) (node (lf 1116998273120780456) (lf 113262180548666) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942183) (lf 1004417078461595704) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 945832894810177548) (lf 3326229) (lf 3326229))) (node (node (lf 990879889489035404) (lf 14362001432) (lf 990902974870536260) (lf 990879889489035404)) (node (lf 98531217821735768159698950) (lf 1004379691844468744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194287) (lf 111057922941002) (lf 16175194287) (lf 16175194287)) (node (lf 3293511) (lf 1098959680724041748) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13745036271623) (lf 878297595318222876) (lf 828755794488393770) (lf 13745036271623)) (node (lf 10994736881380117200906) (lf 9150449844055423057960) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605092925651) (lf 1004400583371014164) (lf 133605092925651) (lf 133605092925651)) (node (lf 9150697582724241866934) (lf 990866690986606600) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 44531361898505) (lf 8855139796094808195088) (lf 945864778902454320) (lf 44531361898505)) (node (lf 93091568025198314593337364) (lf 954865381221548084) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 122607492284464) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 76970377740300) (lf 2023663) (lf 2023663))) (node (node (lf 5838921751) (lf 85765396856856) (lf 1098979471933341752) (lf 5838921751)) (node (lf 35738222026805) (lf 9298113881832055013440) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852597349) (lf 115461539381308) (lf 7852597349) (lf 7852597349)) (node (lf 3424553) (lf 765693305077186580) (lf 3424553) (lf 3424553))) (node (node (lf 1269903) (lf 783712100559470620) (lf 7248609348) (lf 1269903)) (node (lf 129207314800843) (lf 122604673794056) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991998988336) (lf 1098993770618060882) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3211609) (lf 990873288862040084) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 155659) (lf 3342697) (lf 9002812839971183280166) (lf 155659)) (node (lf 319523) (lf 7822284264148849655836) (lf 9002956978249003581520) (lf 319523)) (node (lf 7315628113) (lf 666609717040283660) (lf 7315628113) (lf 7315628113)) (node (lf 16577880243) (lf 6789032397843495747592) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033271307) (lf 927848737836482614) (lf 9002920928561263624234) (lf 5033271307)) (node (lf 855780147877691534) (lf 864786790262145070) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995624981) (lf 1098983322371915796) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599019) (lf 909801896486076424) (lf 16980599019) (lf 16980599019))) (node (node (lf 936836693155233932) (lf 819734300642934800) (lf 828760191998033970) (lf 936836693155233932)) (node (lf 1515577) (lf 981902372551442484) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 134153237332016) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162371) (lf 76970377838604) (lf 3162371) (lf 3162371))) (node (node (lf 14698127515) (lf 1135002771930857496) (lf 111055641018428) (lf 14698127515)) (node (lf 1564847) (lf 9150548947436481200212) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044900) (lf 120952655151172) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359031) (lf 7748434233061047418900) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 91266444984358) (lf 1409359877)) (node (lf 127005338443943) (lf 9298239962830412316700) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858267791) (lf 76972189843468) (lf 114912858267791) (lf 114912858267791)) (node (lf 112434676543674628493180980) (lf 666607518621007880) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9887580933094851559428) (lf 14362894422) (lf 1098976173398310960) (lf 9887580933094851559428)) (node (lf 11216124826914795094032) (lf 105564793733166) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134704470319253) (lf 1004418176765280294) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792889672658288700) (lf 990866691792273416) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013756563) (lf 7822284257551779889168) (lf 97863514751026) (lf 12013756563)) (node (lf 35737953443865) (lf 117659958689846) (lf 35737953443865) (lf 35737953443865)) (node (lf 138553297944732) (lf 97863783407666) (lf 138553297944732) (lf 138553297944732)) (node (lf 3244301) (lf 7674755338759085572108) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736230924) (lf 1135009369000722456) (lf 115455700910140) (lf 85837127663781805736230924)) (node (lf 581699) (lf 9298239996915272777818) (lf 581699) (lf 581699)) (node (lf 68727060930667) (lf 108858899685446) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522881) (lf 909808493555843092) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 828755793683021866) (lf 4765048839)) (node (lf 31339370061833) (lf 7084369471799921393704) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027448465) (lf 76973062479884) (lf 14027448465) (lf 14027448465)) (node (lf 8121147447) (lf 765686707470549000) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 954842291477086224) (lf 120952453562416) (lf 9731956871)) (node (lf 33538930286643) (lf 9150666020136072118318) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553951382) (lf 105014769516586) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974943) (lf 747674507178983436) (lf 974943) (lf 974943))) (node (node (lf 117108525670547) (lf 9150548910053085855760) (lf 936849882932019256) (lf 117108525670547)) (node (lf 67624059232307) (lf 8855401027962940342330) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925349) (lf 105015709335608) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 1098955282677825548) (lf 3473693) (lf 3473693))) (node (node (lf 221207) (lf 16643981336) (lf 945870276460675140) (lf 221207)) (node (lf 15503909063) (lf 747672311309844488) (lf 15503909063) (lf 15503909063)) (node (lf 16040911023) (lf 945870277333106768) (lf 16040911023) (lf 16040911023)) (node (lf 3260747) (lf 909808495569223700) (lf 3260747) (lf 3260747)))) (node (node (node (lf 79790579942186610048679940) (lf 11274616867) (lf 828755797172748330) (lf 79790579942186610048679940)) (node (lf 12550758539) (lf 9298086847040151207976) (lf 12550758539) (lf 12550758539)) (node (lf 133605361377491) (lf 122605479100436) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131065) (lf 801715504489578504) (lf 8121131065) (lf 8121131065))) (node (node (lf 26940249612297) (lf 6862945479326081286160) (lf 990902974870536240) (lf 26940249612297)) (node (lf 93694038668630720082395158) (lf 927847081589604404) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357895706) (lf 12818350128) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 76972793659404) (lf 1958079) (lf 1958079))) (node (node (lf 14429642887) (lf 1080949679992307736) (lf 909828286778523704) (lf 14429642887)) (node (lf 68723570860085) (lf 119859653066816) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 6980100156) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 801722100888240148) (lf 3309867) (lf 3309867))) (node (node (lf 1564823) (lf 8855220867485170778140) (lf 909835983628353606) (lf 1564823)) (node (lf 981897982089117834) (lf 891787499385962504) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17181843694) (lf 120953259155548) (lf 17181843694) (lf 17181843694)) (node (lf 3359067) (lf 1098959680724336660) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3260781) (lf 828753597881057318) (lf 1138821)) (node (lf 1876137) (lf 9298023790048298139676) (lf 1098992666073170000) (lf 1876137)) (node (lf 6241689613) (lf 860280996711710732) (lf 6241689613) (lf 6241689613)) (node (lf 9224480056519836713138) (lf 7674476113383164837896) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476770955) (lf 1135014320695902262) (lf 9002947950159027896362) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 1135002771930906670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241820741) (lf 860285396503117862) (lf 6241820741) (lf 6241820741)) (node (lf 16846315707) (lf 1098953083654209544) (lf 16846315707) (lf 16846315707))) (node (node (lf 1543675923) (lf 9664102416) (lf 9002839868166017318962) (lf 1543675923)) (node (lf 66524279136309) (lf 1080983764853276724) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369941) (lf 1004403883919212594) (lf 8389369941) (lf 8389369941)) (node (lf 3252619) (lf 76972793757708) (lf 3252619) (lf 3252619))) (node (node (lf 14698111115) (lf 116553870114840) (lf 7248314428) (lf 14698111115)) (node (lf 70922862567473) (lf 136353669906516) (lf 70922862567473) (lf 70922862567473)) (node (lf 13282196226605860044840) (lf 6980100164) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3522871) (lf 828743699323617300) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 7674755353052736733222) (lf 4630683653)) (node (lf 127005875364007) (lf 7822203205952626606120) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125297862) (lf 909832137485139980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664576213) (lf 747672308155727880) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86321394720901) (lf 16107724912) (lf 909828284765110320) (lf 86321394720901)) (node (lf 32439150206995) (lf 113261375242286) (lf 32439150206995) (lf 32439150206995)) (node (lf 134154714497172) (lf 91266445205542) (lf 134154714497172) (lf 134154714497172)) (node (lf 1153060609606975708) (lf 1098953083654602760) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1220629) (lf 9150449830861283524624) (lf 909824988243640370) (lf 1220629)) (node (lf 106115288719529) (lf 136351656640566) (lf 106115288719529) (lf 106115288719529)) (node (lf 778327) (lf 105015708975160) (lf 778327) (lf 778327)) (node (lf 3440913) (lf 909804097791148044) (lf 3440913) (lf 3440913))) (node (node (lf 88521223348365) (lf 1080969471201902616) (lf 7248609340) (lf 88521223348365)) (node (lf 1663171) (lf 9298276037806919712880) (lf 1663171) (lf 1663171)) (node (lf 7584211051) (lf 936859779543466058) (lf 7584211051) (lf 7584211051)) (node (lf 3227973) (lf 81371108704276) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 107214597963800) (lf 909820588183650346) (lf 13355786375)) (node (lf 10920940896786378440712) (lf 7822257249148155150376) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 50033618231379) (lf 860278798225293332) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 801715503818473480) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706443) (lf 1116971880478343184) (lf 108856349327408) (lf 13892706443)) (node (lf 64325524299827) (lf 954863182198259764) (lf 64325524299827) (lf 64325524299827)) (node (lf 5839167513) (lf 990896932791222314) (lf 5839167513) (lf 5839167513)) (node (lf 2105591) (lf 747674510937079820) (lf 2105591) (lf 2105591))) (node (node (lf 116558702747794) (lf 131951059927056) (lf 1098979471933276216) (lf 116558702747794)) (node (lf 94905178124558541550600218) (lf 138550948364346) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 1098983324787834936) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 747678906030800916) (lf 3440927) (lf 3440927))) (node (node (lf 778263) (lf 6420223628153316507676) (lf 1098992666072973380) (lf 778263)) (node (lf 14027382921) (lf 105012487651336) (lf 14027382921) (lf 14027382921)) (node (lf 70926084186217) (lf 114362027933776) (lf 70926084186217) (lf 70926084186217)) (node (lf 3440975) (lf 8117504222524730900500) (lf 3440975) (lf 3440975)))) (node (node (node (lf 9740061028098951421958) (lf 13087653934) (lf 93465468174378) (lf 9740061028098951421958)) (node (lf 129204361715851) (lf 9298113868637915480104) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206034056162730178) (lf 1004411578487455764) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141303956283577) (lf 801715507710803976) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 82209907429036952849072140) (lf 8855193839290336739344) (lf 990906273405468720) (lf 82209907429036952849072140)) (node (lf 101717107957911) (lf 12885426228) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 122609103093808) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067569) (lf 801717706734059532) (lf 8658067569) (lf 8658067569))) (node (node (lf 31337759285257) (lf 819747494782369816) (lf 936849884542795832) (lf 31337759285257)) (node (lf 68723839311901) (lf 136352327729216) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 134153237332028) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 891794094777827348) (lf 3506479) (lf 3506479))) (node (node (lf 8191210140627507527822) (lf 837755296490618908) (lf 936859780147445834) (lf 8191210140627507527822)) (node (lf 5436432453) (lf 945830694914506760) (lf 5436432453) (lf 5436432453)) (node (lf 17181843664) (lf 1099000919389798492) (lf 17181843664) (lf 17181843664)) (node (lf 3318163) (lf 765703203097755686) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 909818389160493094) (lf 1204359)) (node (lf 30239724216359) (lf 9150539909450900865052) (lf 1098993765584797778) (lf 30239724216359)) (node (lf 61028197556295) (lf 122604942131212) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867061) (lf 6124985639985762959368) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476885643) (lf 1116999922857476160) (lf 97860561813552) (lf 11476885643)) (node (lf 35737416622097) (lf 9150404811357684154414) (lf 35737416622097) (lf 35737416622097)) (node (lf 5704818709) (lf 105014501015590) (lf 5704818709) (lf 5704818709)) (node (lf 9298289549712696230074) (lf 990866690986770440) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3422773267) (lf 7822239221555506102288) (lf 97863514685490) (lf 3422773267)) (node (lf 31339772715033) (lf 1135039055815114804) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492372788973043740) (lf 97862910771250) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3326211) (lf 936825693676273676) (lf 3326211) (lf 3326211))) (node (node (lf 33537051025429) (lf 138546787024920) (lf 936859778536783932) (lf 33537051025429)) (node (lf 96718788228421268019740704) (lf 119861129461846) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315742763) (lf 14966161476) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 7674674278363839266836) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 936839988938145830) (lf 10000375941)) (node (lf 1035927981128999046) (lf 9297942731852075089960) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8781650092016033906830) (lf 945832893937762316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664461525) (lf 7453232278088559411208) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 702640716170477700) (lf 1135043458626453624) (lf 101162049536048) (lf 702640716170477700)) (node (lf 133603213631667) (lf 117659421818926) (lf 133603213631667) (lf 133603213631667)) (node (lf 5839151175) (lf 1098983323579875366) (lf 5839151175) (lf 5839151175)) (node (lf 139105000128732) (lf 666609715228344332) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 46731190542357) (lf 9150512881256066826256) (lf 9002947954557074407474) (lf 46731190542357)) (node (lf 105565532897448) (lf 7822284280641524072506) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827023) (lf 891813887665029176) (lf 1827023) (lf 1827023)) (node (lf 3178773) (lf 936825695286984716) (lf 3178773) (lf 3178773))) (node (node (lf 720662262378037388) (lf 1080977167783411736) (lf 108858631045188) (lf 720662262378037388)) (node (lf 12027736550504854511682) (lf 12818571332) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449731119) (lf 111063493050442) (lf 7449731119) (lf 7449731119)) (node (lf 3162439) (lf 945837291111743508) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 117660831105048) (lf 1098971775351783466) (lf 13355901063)) (node (lf 12416524425) (lf 7822284270745919422504) (lf 12416524425) (lf 12416524425)) (node (lf 102158438002440724053245970) (lf 105013292957716) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 891787497708060680) (lf 16577880247) (lf 16577880247))) (node (node (lf 7600842263877932630150) (lf 6862891436130552741904) (lf 120952453627952) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 1080963973643681844) (lf 64325255864341) (lf 64325255864341)) (node (lf 189121772027928) (lf 122606955888682) (lf 189121772027928) (lf 189121772027928)) (node (lf 2056439) (lf 7674611223571009454092) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 9298239956233342550032) (lf 945857082321043512) (lf 1237015)) (node (lf 1126004372998078634) (lf 7896161332227578953792) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990851) (lf 14965833788) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 747678909252026388) (lf 3211559) (lf 3211559))) (node (node (lf 1319055) (lf 7822176177757792567324) (lf 1098993765584617540) (lf 1319055)) (node (lf 1704072) (lf 1004400582565707784) (lf 1704072) (lf 1704072)) (node (lf 62129454063665) (lf 1004423677276291154) (lf 62129454063665) (lf 62129454063665)) (node (lf 3195219) (lf 8117513229723985657876) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11342520455) (lf 107215269134388) (lf 990885382684442666) (lf 11342520455)) (node (lf 1392780) (lf 131952670539816) (lf 1392780) (lf 1392780)) (node (lf 8929206034056095482002) (lf 945837291984273428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905708437688) (lf 7453313342881852227592) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 114908697059469) (lf 6715398548333900709904) (lf 115455969345584) (lf 114908697059469)) (node (lf 135802102669463) (lf 954876376337989684) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 122609640030256) (lf 120410684874907) (lf 120410684874907)) (node (lf 8657969217) (lf 7305739392490930634764) (lf 8657969217) (lf 8657969217))) (node (node (lf 84626873552489231146975240) (lf 1116985074618007576) (lf 945857084065988664) (lf 84626873552489231146975240)) (node (lf 1564735) (lf 9298276011418640646208) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 122608834625604) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 990873288056373268) (lf 3162419) (lf 3162419))) (node (node (lf 4362346525) (lf 1080949679992504348) (lf 990902975675990090) (lf 4362346525)) (node (lf 7315480645) (lf 1004423672310235144) (lf 7315480645) (lf 7315480645)) (node (lf 7986896947) (lf 134153237332072) (lf 7986896947) (lf 7986896947)) (node (lf 3260771) (lf 91264028901414) (lf 3260771) (lf 3260771)))))))
set_option maxRecDepth 524288 in
private def p36931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12248ef53239fd64794249921a964f0eb401b8149259a0eea23dc61508f5269e59389a6a643062c05a81bea63f1c0c35c531d8a7a19841e784d0a63732446f584931b4911ee099847aa63329d44e1806d128d4c5e28c8a2aa62b0f6c1ef842707a94c4e1db85ab0ac10d861c58360a62300f402a8088a61f167c046854b04ca200c3b8c7a30ee12c9e593832f0636294a593ca67063e2c9a4d3c9a712fe0c644dc530d825211f2010c01b00420222985d30126094c2601d8155260f007c044530580aa08fa981c53b0a7a11da980c5830afe1bc297fc26906bd0ae610982b8a5fb0a8c55952fb877204a423d52f98d260d82946c70325190e9e38283a6a5ef0ee423d472b901a17fe3fb872a8513031c14442ed8af217fc176854b04521c84401436387160d8a97ac38b0d260d8a979c6f50c3e1aba978c2070176043a14ac38f05294bbe1c4820907454bb62b48594a5d70a44974c5cf0b961582973c211011a099a972c3df07b610b41ea4afb82fa05e475d4ae195c22bec79183ff1e952bee5708afb07fa3c9a971c56907753cce12c830904812bee2018ae19e6e3ccc20a8f1c933b493c4ce8afb15aa0ccc5704afb86360c8c57d499da49e26744c8831d13294b860218152a5bf1b7c36a8680a5bb094c1238ed69c8f391c73582491d654b6e37b86aea5b33ffc12690e0a5af101420091e2a5ab0e2c303860b06bd4b4e108809104cd1eee3fb87baa5a315c432047458fee1d12967c3350c594b363de87478f461d1a92ac415082e387234fc5550aae1a7a89ac58524a9422689a834d21114b2e38286bc850f16f41c382a3018e0a1a964c6f70d0e16c428886b10bce206e41d883d10354b1e068810ea58b1c141d452c38df20e6a960c20b07511b0605d80b50d82016401452bf8d1a1c0437852bd876a14fc29e83d4a57705e425081488eff02441324113906a1dfa086c11303be043295cc0430435240e14e82a712054ade099847e85e30e1417852b58e4a1ed2959c031005a3c7a958c3b500b603741ea52af85ea4952956c02924b60b0418452ab81320fba3b9c8470ee51a36347868d0ac14aa62d185d2a54f02641f850eda1f60ffc87643ab87121c2419c83aaa53b4a9c8ea929d23854a9e953840107fe3d02953d1f908323cba752ce9b1d5a0ffc75252a587120eaa951c1d101ed4a8634885250d794a7e0c284eea53b101c1ff8f1e887714fc06e843aa53702641f952998d2a11ac28252978a4a1afa94ad29523aa105c7a05295882a106c78f5293a082106476a4f3d9e7a484420c91d0a523082c088528f87161a6c946c5c10de14a2e30a813305914a2606892878416042a0e3c6050ac2195c32241c5838a076c0e3528585b212a4941c11b02954a062bd804f07891c9641b8724a4ff00fc0a94683820a02fa33fc6830dae19fa93ec7110f6520564168814a4f71a9431752798cca05c41845275892a04740a5526f8cca05c4267474390321d0a2f9c5c50be548c60ef81dd052a1b9c18548278b8e0a520aec6910a09055e0ae801902ad1c761db871c8bef1efc0a945f18be21b642fb471d8b56028c1f847158ace1c9439587150e3a209c406862d0a8e1652409c69b06bd1c5e2ed85650d4a0abc3bd877d0e2a1c5c40988090b6615142c947bf824a048c0fb400381ca000c01890e28ebb1dfc41a882481cf1654035d26f0eb9000e07280c701ce01ac06480e10182000c3df443b8ba210ea537c38f05251f0629f85d1087d1b060d881b7016a07dc09187c08d7f1afc36a86c08f8302fc01481b1036e48c23afc05f0051000e0019274801320142ca4003806200bc7ba8031005609f46778cf320a6000c3b587150ebe1f0400380091ffe29bc86b81b1036e02d41da806103ee048c01452778a7e10ea93ac03121c11d962b891e88e431c843b252678ec61f1e3fb87c68f7f039493347118e221efa003c007000215dc11352738f7e49be41a88048ed320d43b44003800e000c2cf826494df00c4017802b000e000c86d8f751ffe09f487190530b3e09943b4876b0e221c5441287c10012435c537926f21ca02fc01580230132056c86c84b124e3100c86f526fa1c6159486286a5017e008c10d825902b642cc240866d05ba18c2537c58500c243148718cef042e15c411e90e505261a9436c86e1085a1ae453747e18b3e167483d47198e321f82004c009000215d41e1526d8b2a201e38a8806a4d716542a38626a4d31c543e05267806200b47735265906e1d7a147c38f051d498e3af88370ed5498641a875c8f031e043b6c82d0ed9497e2bb85948e73207c39c525d82d605bc014525b82da05a401443a987120ea292cc691031e141292bc0c7053e03e292ac061047d494e10483a8873b0e041ce5251824e0b22040c07b010200a2324c6dd0db209ac14946438c921544321524fa49e49441968317134149469278b27062a26e2927c32906220c9c4d3524d8bbe17748c4524b824e492630582c8a48f07740f281c2a48b49148b8841922b54916203840122c9490e20c918ea4831b7436d81b3037207da91fc1df03ce070a91ec2f5068548ee36e86d504de0d8a91cc6dd0daa06341b05237854224061558900a46b48d42ee85d921a148d686985df236d218e193832910c548ce02c923180ba07da917c2a105562432916c03f02b548ae24284971fbd) (ReplayFast.packedGroup 6 0x9829d8c37127614f9610592c4a7c7063c0e147578e721d5a9f0c18d25e94f7e0c4814f03814f7636b86df0d794f6e7768ee707fa3ba29ecc7030bdd4f5e20090e2a7ab197437853d387c64f462df8422a79f1a5c1b093cd8c1e1bc29e5c20927931c2c1d453c78db20a529e2d3c5082e101486c53c5a1be100487753c38b5209ea9e0c69b06c54efe2d892e3818e16f497153bd86ee1be41ce53bb8e064d5a9dcc26d0ac14ede063829f01ed4ed613486d50db20d8c0f39390a7674e443708362a7631a241ab53af8df20e7435893ad90521e9a9d5d3ab0dae4d5a9d5c22b061607b441353a981ee0a1c39ac7730e6913be34583e309dd4e9e13685aca74b496c18553a38d3a14229d0c0b9016600a29cfd25b06094e76284850708ca14c29cdc29f018e4e5a9ccc03f017d4e5e1ce937d01ed4e5634b819105860d929c9c0d1272309a453748438d621d4e3a98842a71f021c086538d888217c2935d26b03554e2e0c384eea7130344978538780aa08f2951d2a303554e160c785068d87066434e85068bd704fc0d445e58bd61b0c2f2538383fe4e0637f839ca6ff1ac436485e6a6fb1cec3d6537b81a229ba9bcc03d04354dde0648422a6eb102c77348238f5e208a9aac5c714dd4d462e88a6ea667397424e8e6c8e7b03e439e85e8a6571c643dc47598f761d62992c7710eb54c5686090b308323b92987c05100a607da97fc71b0eb14bae0ec8800a5c703dc2f3873d8e7a208a96bc01d01114b0e2b79350a5770f2426852ad819203e294fc4510be14a562e38290a51b04cc30a82caa50b005400f815aa4d7029c08646c1807e1b0292bc3b7262948c6108930e9e673ccc11e4f3d871a4ab24d3c56724d50bb610782ec92070e3c975484da67a4c92425c02f2575212694a8f3c908f0e2c9aa48458a764cca41ec40725ad20ee01892e2906f1a3c9464289870e0a2241ac38f25fd20ce99589a6905b0aa4481481f87024b0a3bfc5a10efd1fe629a929e8fef078491847f3806e4a121cfc381073d099e108826684cb084413243e587620f923d8c20524ad0efe1d783be878b0ebc1e242f3870a0bca114c20f045108961078224844f083c1134223841e088a177c38505dd0d4e1c183528577084c15d439b87020e6a1ccc3810731117e1d9845e87830ebc1e043c3875e0f0a1e3c3af078d116e1d9845a88c70ecc231445d87661172277c53509dd108e29c84228f5f1ec43d747978f621e5a39ec7b10e7907663fc81d88ea31fe43a847d98ff21f623d1c7f90fe51cee3fc873a80271e8c009472d8f461cb23c2c7a30f091c6e3fb871a8fd71fdc3f547338fee1cca40ec81f10391e2e419878a8fc720cc3f14829907a20ea3f8c83d0fe11e6e41e879a8f1320f43c447ff908e1ffa38fc8470e3d1fbe42387ee8fa7211c3e94799908e1e623c7c8470f1d206640c88288fd320643f447cd905a1f323bec82d0ef91cbe416872e8fcf20dc3f347db906e1f6a3bdc8370ef51fee41a87fa8e1f20d438747dd906a1f72369c84d0da5200e42486d29003212c36947ff908a1b4a2a5c7ff0a951ff63fe854a8ff71fec2a5475b9006152a3acc8010a9507663ad81d88eaf1d640ec47558eae076238fc75503b1004e38f80128e371c6c00947138e26004a387c70f00250d461c1835086ab0e0c1aa435787060d5a278c53509e1131629b84c4884b14e4212446187661182915c49f24554cc61c5933082bb14ec0ae531184b64c421d3c389074d4be61c592f8a61b0ee498652af8b0a4aba969c5a125a54b1e10592c6a5570edc95552b78c2a4ada94dc3b725354a9e1db92a6a5030ebc94052998a764a62413c38f104d204e1c58812a4b3149492c4291871e0a4214bc38f052d10fe29f843e8a0314ec28043f5876e0fd21f7c3b707dd0fb61db83ec887314fc21c44378a7e10da21ec53f08790c1e1c6830686170e34185430d871a0c3223bc3b908ed0d961c5836486bf0e2c1af435d87160d7223fc3b908fd11e61dc847889a714f426944d18a7a1342267c53d099d0c161c6830486130e34184464981aa1922929c38b24a50f561da83d487e30edc1f843f3876e0fca23ec3b908f9132e29e84ca899b14f426643a587120e921d1c3890745142629d85088a0b14ec28245038a76140a283c53b0a0d4d061da9340a6070ee498153738ae24ae29b8c209258949be29e926ea4f30e3493c536f80764c1c0a9536d8222016411e474990661d229b5c1d103490a4e11c823f0afe0a4a9b4d13507b54d9e094815aa6cb0a3c06c80d101114d8e01b83baa6c3052c9afd2cd07754d762ab86408ecf20cc3b3479390661e4a9adc05903ed4d668a5915508323bea3aec75d05714d5e2e385eea6ab09a41ae5353831a06fa9a8c62d269f0eec3dd882aa69b046c593534b84120ea29a4c74510554d1e02c933f04794d162c1867aa687015403083daa68301842c283d4a67f036406a802887770eb41dd523b832a48ea99ec487094212747df447b877211ea99dc4a1093a3d6299cc1ff06d2060c0d45337892a476299ac4a9092a476a999c197019a07da3a9c7b10ea54cc6349835ea65f136c26a89c6a65b170c2e08560906320cc418532ba6564cb44bc831d12ed4cb61998323149d4cae19a832106622682994cb6316d6115c5b8532780aa00ec0444f3987fe106479c53259f8e)) (q (ReplayFast.packedGroup 6 0x4c962d0932525a5547e3968074a9e70e2c1c68919125a0acc49154e5a9e653923aac7930ea95476090870ea9870aac1518aaa9483530c520534d89524d32a8dc04d00e954663368b1aaa2f03a403954e5a9ca0f6aa8ac55b0c81544e3048129095e4bdaa88c4bf0789543e00a801f02b154361c683890681542e00f82409b430e2c1c68da119623472a84c09704f5541e1c5838f2a0b16ac051827aaa07176c2c9541da83a1652a80c59f0ff553fe3a2814aa9fb096495c54fb82360b64a73884ba692212aa7cc38b071a32c2a73c56705b2539aa7bc45f29eb1c643e254f384b652b2a78c4d912955356a6a8594a9df1a044ce54ed8a72032c0ec54eb91920c7446554e982f201d2a73c5fd194553961c6838f29c716140308240a96b0fb41f78555003a0902967c01d017d32fe213871c997715d41df4cb589e64a6a651c66b094218b264fc38b071a325e09986150599324e5bd83231649315e0bb8978979b0c7418d8bcc8f0717f408d8c5705721e0c0898745104a4b3c0a44c57863e0c845e6c149269218b2500c38b0dde1b741c48ca318ae32ec64f8c9719262f3465a85ef1402176c57c8aeb01760da44ff4a019926328c62b8c9f192e32ec37786dd071e0e2465a85ef1401326e1c981771329304e57c829f15292f365e68c9b192632ec37786dd071a0e2465a85ef0bb62b7c57c831b13352f366098c93197652d437781f30dba078412f8bcd021632d42f780e90bb6246264bc38b071a0b8416a8cbf192e32c630582c699470e341c5943d192e328c65854e1869a2bb2658ccbf0dca1bbc36e838f0712324c65d86b9193e0b5c3528afd152e0a842f78b1e994732ec6518419082a304c65894df896206f40ab54dd80460562973c59f25cd536e0de922c9403176c57c8a95053e24624fbc9f913ee0dac50054d98cf2535e3358b1aa9ab19a41a154d38aea534602683c4a99f1b743758680a99b15d497654cb8cde2c6aa63c6030242117aa5fc03b297712bca5cc12902b152de36e86eb0cf952d6a5d838d071e0e24a5a94af192e328ca6594bb071a0e2465f94b918ae531c01b84a9297e2b542fe82b90f06044c3a28825029218b419994b6a97f52bc16c8c96a97332fc1c5838d071250f4a5f8c9705a6326c1a0d4bd068152d6a5c8ad5148252d454554cb996a15a465154bb871a0e2419f94baa99317f431654c787160e3408a811b058a325aa62c609261952eea5d83891936530ea618319063e2652a61c97506362912a60c38d07120cfaa5fccbf071a0e2465a94bd16360d043368c9aa97b1b743758678a9771b741c686eb071252bc64b94b9197e0b4c64d8679068152e6a578c97071a0e249b98c5705a252de19f8c9aa96b0a6464954b3807a52c62b8821aa95f0e2c1c682c7058a154400c821aa95b0e341c794ab80aa08e2a21c5bd288552a61c186890ffd194e1b581670ca60acc18882f1103e529e3c787a48f5f1bfc10282ab272d1b4e3d786d2a94b11cc26954a38e0e17ba9e6c6132799507e014933f283d528605681fd0355527e31b863f25d15276537829504da08bc2b053d181964f42a4dc45307bd526636b86e70bdd525e22685f08ebf07dc096875ea92b066434e8504a9271c0431d867ca92303340678028a91f4df41cf548d8306522e3448354a913198c18654878ca6059c17954858416520619e94808f3b1e4c3ce54838a3a210aa40c7092549210e1b88842a8ff094c74a547da4ba1342a3dc64f064619caa3cc32302c251de32782f2a8eb51d48c4866f245151d63358671231951ce26c84db1719517e0c183710d12517aa38c17109a551be0c481bea8db2b8441e91c708324802096c131025a07daa35c46d0a5d4b6e23284ca8a1f1a1c28792daa8d3080c1ba86f9064e0e6aa33c959088a2e22a32c38b031a07daa31c18d06c551865d88959088e2e22a18c1672861517e3cc8356a7171a2c9c5545d831a4be2a2dc60b0c89516610282870dfe1dcc3d2839ea8af07f437b80ad277d4a8e0fe873b0ea24a8aa2ac26906c5514e0b3865303b251463ca82f0a89f036411a82948eaf1d5c07b544b88ca133a071c183070607f4a2581a501c603a43aa944d8e9205faa25c74d0e961d2438f80e502fd51260258228a8671744a19544783da0c32a22c1cf02fd1ac634386b0a8870a8c2f35425a84a06a2a20c51d145550fe0b483048f2f059c3cb543d824e0b12a1dc17109a11e5e29b83830ca60acc17887970da550e614a822d046a0d12a1bd33f052950d61dc83b70a0550ce06e8294a863194c178542f803e054aa16c62502863faaa15cf3d0ac150a60c981f6a84f0cdc95286d70db2506aa12c7510f3d508e2de821d0511210e0c18689108606aa97fc04b0aee4bfaa10c7530d5d507e1358a6ea83b201c3fe541984560a4414786e72831506e1158295283307b4185541788ca49baa0ac26926a303749a854138e361dbaa08c8070f69503e37286bca79f0e2c9e7540d80764c3c014540ba61e0222a04c1e70221501e0938158a80b06641b050eda1da436aa01c54f2803156c32253ed84de4fb29ffd25b06894ff61e483d8a7f706ac9fcc7510f594fde96a93f58ae219129f9d3b504d20ea40ed81df27654e463709390a7e3077c1d453ef846a4fb615e8028a7d706240c58080a763060c9d853e98312062c01453e7843a) (q (ReplayFast.packedGroup 6 0x320cad78c4b0dda1b8c0fa86db03d62b1c5d78de504fa17bc537836316b22dcc2b8959d29fa353465e8d0d1aea337c6988283069a2a926a6c1eb0dc60d8c0fa86ed14de35346818d291ad6336465993258bb60d341418aa69a9b07d43768a6f0d5233b46508d4d199937966228c510d5230aa6a6c2830bb62b225d7c6db03c62ebc2b892a52b1a37946aa8d4d0d5234e26f2c1f10dd219043059582975f2d645b9ce071bee1aa46bc4b5996b21a8c3538d7496b337cc3528d6a958f320cad78c4b0dda1b8c36d81e303d617bcae38ac71bca31146f9827d0bb60ea46b5836316fa2d641b38b1e958f1bb40fa86db03c614ec5d785db18a209f41d48a6f158e2dca6f2d5c70a7a14ec5d985db18a256dc13e95971aea337c6e48de504220ec41dc92b72ade34c46cf85f9069a15a499255c78a7614fc60f8d0d1a06100c9558cf69bcb37242748de49907320c64695af182214ec29f92ab080631eaae2c4ab2605570e2d7858eab83038422955bfa8224bb2adec6a30c4d2e6e3108b9aab5f56bc6e195bb814e09fa3bec2830ef956e6011815aab6f14f429f85770aea36c2adac02302a556ce2038d0cab63049c0a949538a7a14ec4a955afab5e37242008d9eab5f101c20c8d84ab5b00ec9838158ab5715dc025824d044d254e4a2895308ae25326d8cdb1268232f263bc4ad08f1316e29e853f0aee15d462d934118ed56a63ec8422aa9f15242a2954eab4f14f429f85770aea35fe65393411afd56961219378ab474d041ed55a18a7a14fc66193411b6955be29e853b2add2ffe29e853f268232cc1eb804b17fd567e1a692d2ab3b182cacdc1270595566612f9378ab2f14ec29f92aaab2b1c443ee845f08ba151c1f183be9bfb14f4a3943c3809e15ec1e14d9980860562625cd99189637f293ac5fb269249d2ac9c057257956462ad847eab1f1a843204ac785422b1aac6c6db0dd21a026e1c53b0a7e130e05185ab07e9130630582ca88430114387441f89861304210841f25d5312e62583ff1b85562e9d686acab1314f429d9568ab0f0c341a15349a69218baac2c9d11332187c4e7524fa54a493aac1c309133956069668144aaff137cabec7e70f69312e29d853f2556312c20c8dfcaaf71cbc39343998dfe0e62abcd3ad0d5d55de1418226aaeb097c9b9557384864dcaab8c53d0a7617e42fd8c412adf04a423f556d89b22c4223cc53d0a7611e2ab5c12725c14c0e304930288f304a423c4d578bfa046c1dd87b30f7a1ee408987471aad55a61dc92b6aacf0ba415c4c6d8b2631b40395565986a4d0460a55638ad214f429f94cd186a4d0492f8c14a7b71a740cc8362a78b4f149ed55619d723de42008f74aabf1c1c340555d8ad2556e338824b0b2955661299502aaaf53c44ac5555809e089aaa9c8030f371e6c1aa47318e861cc239fc14b08c21f7439f55518dce17b2aa7c45f2a9b00341e2554b8cd61372aa4c6910a01551e31385b10b1d5516335858eaa87155411e55418b560fcaa9fc529031e14c2a9ec5290a6254ee0c78508aa1315d402683c2a9ff0bd411f54ed8d261ae2a38c577289137fe2ba85948e2749943894de785ea0b226d0c66528e135de1ea805707bd359e137819506b91df611382af0efa1d826adc4f32619355e40c82bb0fe60dc43174c4d87fe313266ac2eb1aa5327e090860308c12006a7688009913003c15d4c6d8546089a3c2c2bb0f0a1d6a604c1130f412f3604c89f589e60fba444c38b071a0e245698ad506d227d2390c7210f790886a9d8c9f1402083c1c5838d071e54cca7c8c89058a0b1ca5780230bf2156c13d82211b42323c6f38ce1075a124c2cf8d771a1e0a0c3148d5704be3024a848dfe8c530e3c1c482db2a790886a9994f919120e341c582c70ab60e3c162802304f6359c63685f9022a54ec64f86e50dba1ae41108ccf19aa53fc665422185be28042cf82210d4a356c314828319d518a6254803705be0e341c7838915162f3454742219402083c1c6838f07122a5c57e8ae31112088418e87fb104a18a2636ca010dca1b741c78c5d0d7231b462f82dd2a7d359e1c5838d058a0b1c2ad838f004609ec64494f92a66280437286ef0dba359c62e86b918da317c64285ef0d4a0a0c2ed8ad09acf0e2c1c682c5058e156c1c7802304f617e408a94af191253e4a9d8c9f14021b9436e8d67199e1ae46ad954119dd54fe3528283152d359e50086e50dba0e3c35c953f19fa359c66a954185060b843528a96aa7f12a41d68a01041e1b9436e86b929fe34dc665825f0b3e2f946b69509907615dc3ac54ff895200dc1c5838905c21a9493d8aed15fa20ac1b494fe991353e470195331b36322462684a92a82354c16f8a0107160e341c78389058e156ca848cdd1ae254fc6855541875a28041c5838d058e52bc2ad824304be54246018df91a163374025883b0aee0a0c3d99261044d54fe141953d87262a3aa9dd53b0ade15ac6cd553b87160e346d0856d1962380aa9cc019004602faa9bc5f9058d54d602594e4a4f712542fd927a9b430ac46d0553387160e34a1e42ad85060ab2a84c38b071e5422a98c0730e56164aa97c17b029154b6a968031005a30b2a96cbe9006a2f0aa95c5750b2554a615182ab130d549e30492f6aa4b18242b0552381c202faa90d2b50775539601883bb256a01ca500d4e51401) (ReplayFast.packedGroup 6 0x4ade2328fe6a343008c00c8107037602fa7f3c18f0a0937f62d183f49bcb016c0fb4db184620c2a6bfc207019e07da6a6c4a309523f9a698c577044d348e9b9950c9a1b4f341654cf58a7e034c0fb485f90be158265ec1ff040a080c4604caf995e1054659c3ff234132be8c98403231d32b629b8ba2943f25c40a08a1e936332b46578af1027a26c2657c143027e2652656c96b13f205045074cab84022562654c36706d227f2653c9cf09ae2e8a651c2b305cd32862d580a30a4a0fca64ec5c90ac1326606484470b76109264ac0a109f60fca641c7010cf131ee29d942898b708249524c23ab7e0eea60dc60908fd305615480f897e309741de83db158e22c25e8c60b0c812e3e09e8a4895b715c412c821a916314f429d8bd11956329c2b48adb090222c41dc92b719322e3c1dd87b910320e54a738cc32b8a2fc2608c001077522c6657825d097e2b6c2408ca70ad22f44655841f11621ecc1dd8b8f806e0e5256dcca717a232ac5c78c1515b62fc61fe8cb295b7329c2b4825d077a0f6c1ec841f0a7614fc08284530a5617540ce8395057200dc1dd87bd0f6a1d1c403858f15b637f4ae28145023a32ba5c7cb8f19792f4665e9597182a2e3e20c8ca68ebb046c2fe875d29cd2b6e3358cc295b3110c53542b98572127c2508da4857312242409303093e363212ec25d0aca2b6a12ecadb0a7e14f45e8934115b20eb415c848104ba2e3c41d87b5100e107caac8c9497a309741ed42b9872a0ae412e8b8f164f05e44e04adb8a7a14fc6d84ad98a7a14fc6bf42b9890212842448ada84bb0ae429e853f26820f5c656825d0bbe325212ec53f0a7a4d046538395093e15a401b83bb0f6a201c12e854d083e56942c942b9995209742a6825b26f1097636d86e92b2632a415c8b2704ba2b641ca8ac72b4219ec5dcc2df2a311a0e01c80970d051c9608e84892a5d0ae6ac98ca900aa07c437482b105720c2412d823e8573564c6548ac5072a2b1cad082d919522b1cad08567195217f415c8113104a328a20fc5730aee15d43928b8f2b26107c1ca425dab26097220fc5770aea1c945c7841f19522b1cad082e11ac12b1e12d94b28e4b15d42a0857318f61c9412182530b120e5401781792b4e0eec3de872d158e4af467a4ac7872a04dc01786db0a7a1ba429d8015008a007c10d80710aa215c4070847f0cf212dc98c4725883e15d42bb8725164e2b1c1ca82d519412b1e29f853d26821d0603283da8e4b15d42bb86db0dd21c9456c868102fa3042392d58918f615d42bb86db0dd20e5409b81790e4a568433c866b096e270a392c1e3072a15dc2ba958917a204740bc8c7b083e15cc37686e30db607ac5f885710e4a010410d95b704fa096464a83a90bde0d8c2ed89b706ce26b2392c02f026e078c0f58ac7037e068c4b1814504b21d04654872517712fc62bb85750a7a14fc6b0934119412c9e29e853f18452b6ead0930317a10ae617482f51a46046c15c425d9952097402a94fe883f15dc2ba841f15b6568220fcc7b183615d42bb85410a8e15cc29e853b19062f441dc92b7083e182462d95a708fe00dc08a801f07762c9c95e87b302f232a45f88d230226559c5624c8398f615042a395a7190632742588c5b023a00dc59383bb0f661ef43ee874708be052c26c819d0a762c6c31d852e993b320c22a84b5191b04dc1ca4c83961231ee2ba8577090230ecad0930317a21214ad34c3b89420e5260dcc1b0729308e69193411931306e2ba857715b205ec37486db0d02304633889ce97a314f429f8caf268236a25dcd2bd008a01d25c7c53d0a7e2fc49a08bd095b7186436d86e929b12b6629e853f1a824d0464e4ac78a7a14fcab24ac584ba4c1255cd2610e45254e10882830efd22c6aca87112a9913b639687c889d714f423cd56d1331107e2578478872f0bd41634395872e0e546468c730a7614fc95583ff18f50e5e5638395037a14ec2958ac7072a12c40de86e30db614ec35c852e872b2b1cad78c4b0db61ba46088c510aca2b6c61a839518aa55c41cb86790cd622c42ed8c1e872f0e5462a8c4b15b630d463b8c410db614f437486790cd612fc2438b8e872b2b6c61a8ad918a231dc6208bb918961bb40fa86db0a7a078c299853b0a7e15c49b984b129fa097c61583a9183e17bc14a810b04fe176c99489531b860e541cb829f18762ae45608ac509da13ac20f4adb95b2314463b8c4118961bb40fa86db0a7a078c29d853f2682305460d8adb18aa4dcc12f83a9183e17bc14a810b0bb64ca44a9829f15822af422b8ac495b714fc29e9341182a159463b8c41076655c42438adb104a308c335862698471a946154c1b8aee159463b8c41076612042588c550cd655c456d8805175f2094aa34adb8aee083c2b28ada95b3312c628856518ee31041d981f10dd2309c5d7830b182a083c2bb824b15b2315433695711862558c4028adb8ff62dcc2ce8c1b1b8630ea56ccc77188214f429d84b1249630ac61182cf05d62b6c56c845715ad22c62ba8c7718820ecc29e8481097e163c45888050e221f74aa787fa975f14fc29e9341186a309c6288c4b0dda1b6c3748c1f04a217bc2ed8baf04b64dcc33d8c550cda2a125d7cc1f0aea159463b8c41178e0134aac88050e2254425b9c2110aca5402563c6e30db61af45634b598aee0a0c1758224958f)))) (q (q (ReplayFast.packedGroup 6 0x26744318db1285521feb2f947c89df1934277486390fe218c58d833310a921fe43f889f065a216a506c36706e60dd450656c199522d5c503837915d15afe4da81fb14215af61a196bb84b20c32b49c60b2d255ae637086d90a421af2b52d6a5157d4b96972857d07b55ade1b9967b27f34fe40d756b584fe0d8413d56ad824e5ab2b58d6b114515ace2a785d2ad630a844f656adad5a5242adfc3752b7d5abe0ff83732cf64fe40d253fb83fe0dcc9fd967aad432e7c5d285112d415ab62af82c8ad57279c1bb8a96941328244ff836915d528261b98367141159a62ac9668945f28bc15089f386e60dd44f94a2f86e60dd4517569d8dde1b8437686d92d395aa62d183f0ad4f2ec45bb82a115955a6e1508a92acd75a6cb3556a597420a845b456a38c164b42b50cb69173e2e0c5978b4d0dfa193c277569f812a024c0fb569da6020902b4dc57f04c15a661ea83dcad2f25b40a18998a813076ca045695896a12ec3048640ad27509c25b56038772580ab48c13d0ea559ce0ee9672ad1f1b8436c86b92792182c0ed92f8ad1b0ef426955cf81a6021cae747538d0e14540c28752ad170c8c545568986860982b43c4db16c15a160298172ad0704fc523568189b229e27f3c5231fcd35de6bb83d8acff51a49e9967d8fb21eb2b3dc1ff06e60e6a177c16119460acc17787869007155c2ad85d289df14e4277868b100559e6284871d06c91d4e0d4875325e559de0ee84ce981306a40d28411080a4f421becc0906f94ce628e9338aceb0c24183816d047959ce0f6810eace30db4071566f88ce133ab36c1db075159ae1208260acd315742e956678792132ab32c08704c152a6946926e907352a4344837110721aba401c7f11005598ea46837103065092adec3c92ca532762e68c9ca8f74694ade91969fc73f8c2428fc49fcf11ac7f3482f905e51eab30c22b06760982b2fc3b9076a132aa13c3b90c2a15823fbc337284e08ac3fb565d862a2c6ab2dc609099d59661ea805f0619595e1ea83daacab1824322565388ce132ab28c5612c9f119c937564d81be07dab25c6210c3e29dab24c3e31f95591e1938b1aac8b14240f284d293bf05044ef5643828204fc4f349978c3a187c4cb56418c4a2c6ab1fc61f0c3a291ab1ed2b716dd58ee1f08508a6db4e1c9b65639a51a12dab1bc57123d50bbe3c7879905de0a0c1a9563582e20c3250ed635143a27fab1ac13d027e2c2a50ec141143958ce19c867aac63080447a44ed89da01cab17c08f0e2558b679f866d1e85578eaf19554ac5704f450f4b3b86660c6c59d5629840e33d2b13c7d3084a0ef4a1d562582c25402417c829105d588eaea952aac4304bc0fb561f8e3a3c069228f0b1dfa0ffc780561d8d521a948c3561b87fe383c9538e7e8eff0a0caaa92630efd0f1e2bd83c6ac3306640c8847cac2f20149309554ac2b05c418555558af65552b09d2031e9a10048f341c982f225d20d6c1ad039206bab08c61f027a3ee2b07d34125620a3a487c19101012326b07890f118e0c5c464490f86460cb4487560f924a2c6c18a88d6ac1b2a141968a4aac17582458d8adf0646266ab04d609065a0c5c4d2560996760c544e9524da49a45e42ed9176ac0f0cd44db501780ba08fa71cd0171d0e092471c501784a6091c80b5605a51a0c32b01c46900515806afd8bb0abff06641b255fd80c208f2af0c05d2bc1577606a95dc80d715dcad5806b0b25529e37e8203294d57ee4e684db17292e6e30f8b9aabf32c645148b95285a2eca3cbc6890f2d57d62ed91d4abe757d4af955f79f8635347f755f58bbe17747f655f39fb6176c7ec55f1828218847f785db1fe157be36c86e70d0157b61eb84d0abd7193c0b092eaabd30154029830cabcf4d0c11f55e5a4c6089aaf1c7630f8e4a02af0c2fb047d577e2038422a94f51e4a53839aabbb025c14755db8aee164aaecc7690efd575e0f6810aabab1cac03955d384164a92ae8c5d108a5573e2278110ab9b1b6437386789c8f094c72355cb8cf20d22825c4290e393ad682582471d695726068828eab8f571cae48329064e274aae4cb1b0666266aae3cb7b15f20cb44db55bf8c3e0ca48ab4f119e220ffc78755bd88023c62adbc2e129ad569e0ed81e70215481e8f5920708023d4255cc031009656ac55c8072ab4b081c0df55a188524a9aacac5fd258556362fe811b0575560e103810a98db012c3d987bd0f6a4984396880718d955c62a8854d05ea53fc00f82cca4eb125493a478385be1e0aa4ed2e92939514e29b9452a8730364a1c52e385464b8a9cbc205272d3cf62af8f3caa1b1974a864b5984922d62ab7c56b2b7949ee170927aaab31594aac54578892515a9cdc205273550b628d942ca61752b4985556d893a5462653d32f194d559e2b493628ebb0b643ae555d8aee5572a2cc2ab28b14f4e06593d289df061c27753b7840a4edaa62c70b254936c60b68db0a8e30934a3854a58cba5292a46c37129194ef60ff93bc90770eb441d477f84221dfa92cc4af298932e629d9258916322c465c5565a1260a0c81f556383b6079c087554f888a0324102881f26fa03caaa6c08d2a8f167c132552f893e0eeaa8cc56f0775544627983f2aa1b157c92e802907a213420adc7bf02b550ee332943aa56f148c95b55018c9e0bc2a14c26927b54ca604b809314dd) (ReplayFast.packedGroup 6 0x1454b298b928a2b2e7c28a8ba4ad2304f40fd86e109b25a449ce852f1fd23f341ff8fc0ad232cbc5a69691174959b60ee83a8a7f31b64b9486d9163a1bd437085b515ba05844008cab84fa59b41b141af9d565914b9c8b1b145632ac09e86d92e523aac05396450b8a519cb4e8a2b16362ed41bc81af15962e243a587d327a62eacb9e96fe90b759149fc85f11d56216ab5bc13d2d6d4fe69fc89b527f228449fc97330a3a2de2b99d6450b8a5ccca9493f90402170495380a70dc22de457b8379027a51f40d784d90ea22da4420939d25e606643448b40a7f35ccc75580a7040a0a7c9fc573d84fa4f6a9fcca932e2626244f693f915992e4e28e85130a322e4ab99ceab2e665914b9cc85b0be15cce75580a72e6559ae1a1966aae6724ccb8988d311ca245c4ad8cbd27f351a409e851d27f1237e1b5837711bd591675586d92e865914ba086d92e723aacb9986e72a7249fcb8a97270752077426c973d17424aecba3c445170d5d06b9c8eab2e815d168b9916707fe4632b59c8032d661912b22ceab0db25914ba1d34b1581591675586d92e665ce41d481dd2c8a5d02b24c2a315755916b9397150dce54e493f973d14525ba4afd813d28964aec98e964508a62e1c9549648ae7b1b9c151970b13da04f4b9e57418db20ea40ee97150dce245c4ab88e5027a54e493f89312e7b13441e484532be5530ea61973d16c55cfe10181fb11c12b4648e829f15a15cf614f8abcae7704f4b485735ae6a24bab9cceab15815cde1ff8fc6ae6b25141508904ae6748bc4ac573195fa0c5c594572f831e148c283535b8dde1b84376818f0a0e06ec0fb4879816a02f437086d90dce1af4b7d81b503764d6a42dc21510b621e2b95c3ff23ed5c661b78b42ae235c64155971090f31704ad086e10db2085410b931f0d7a02fc99680952e55214643c8850a6b750ac37786ed2dba4d6c120572d8dde1bb41a1925b03ee037c02d930f07b55caeb6286090a1214aab94c337074927c650a829f13e15c9e54982a316315c9619688c4ae4754e493f57218542236ab8fc3c928753d8e1418f62ae3b04cc23e571bae365c7449b832d11955c76193832911ad5c6e58d89130666231ab8cd719164953ae5098ab5854627a248ecb7d05462ad21e3c04f078d23fe48e88ff1245249649294eb06660c8c48e4925926e235c18d8924ae330a8c54c48e98c3e18844a4489f913e0dd41bb88dc913f23a41b9891a90f3227c14f887890b7009405f485390b60a7c4295711853e2a7247fc2a111fd23f6b8888fc9827304c15582a3151d5c4648c82a1122548be56582a317612ab637086d90d710bbe30f82ee9263555cb8a4907955a24c44834ac195825c42556caad05460a7c5b54ac1a45e0aacb8c4aad955a0aac5605711ae22255a498c93105422532b8bc9b52e1f0a7c4c4552995960a7c5bb52fd93720a7c4c6522f96ea0a7c5644acfaa5248bc5bd829f159d48be91792fcaa535c3c4ae48c5ae2e54a446582a111895c661518aaeae2f26dc46a829f13155c564c489cd0546234ab89d713053e27cc5495713922e0dcc472571192120a84499570fa45e24daadec6e72b7a3272b86c4650a5d5c2e26c8abeae1304a4259570786861b9cb6c925b057e5af2b82d2a52e07077418552cf802a4b3ab80c60925a159164a88ba905462b0aac2c6e10dce591241cc96d134626f4ac289d11356193c29c86f510715bfe59b8bb52d3a2d54b48c2b32cc5280e5018add16725a4459956fd8dea2de25a2c36d16890bbe09e868905dd3aae0438eaa900327f45498b1d160a2b744008ae8ad2307ecb4856fb8dc21b6435e86b90a4e1912b7cc26f01495bde8c48f090832458a487c195121d5bd68aa85db22a5517ea2f87a4ade71bfc1cd56f184be096c1855639898258e2b77c09f2db120060fd838703061a24327853910015bb637e839aadd71b9cb2f84cf265a11cca8656d794222d041b88b78ad3b51045da4eab9d560f7ab34c2a115753aae36c929f0dce113cb348eab2ba65a94b6b95d709a20854b4e8260adaf1bbc37686e7017202cc07f810724ba21fc0fb84cf07a204c49d04eab889e1b6410a825925823aaab66cbb12dd22732755d29f2cd2200c37396a5068650ec93781710afa0f44b6692a91d564a3409996d7274200a4ad380a49073147441c56e989b22e82b52d6a72d861364b5256e78afa0f52b72d1ab0bb646a2b71c4011f895ae637086d90d725ae432256d385422b32756d6e30a113aae9f696d32db1287e50f85df0bb63ab250fceab0bba3aca21cc0d3087128265048af916860db450949c5938a287ab71c50708da14c2b70c0cf00c55a76030969d0afa0ed42e992a926821694937927902664a349d094910052065405256df8aea5562649c9a5063a26da59dcb3b19255b7602e969cad932824b6456db8266133ab6cc5a504f55b5eb668215057a5242b58d6b114215b5610380bb02155b4e01182caada34a3425a55d783ba575ab59c54d2d655b3e00e80150462496c03156cdab0e0982b65c2d5222d5b265be8a1306e22d0ab63d1571f2e0b648874fdb9fb62652b15c99512d60de44dd49c5ac56050c4e149978c42265c4e24fdb93360a844c14fcb9f963f6c1ff8fbcad8b1b8436c86370d715b0e4e689b505422622a3ecaf716f228444da969116dd50ae6d88f3c90c7)) (q (ReplayFast.packedGroup 6 0x2d046558b5d03060db43cd8539015a038c49281a502c61d2cb138b688dfb04f4196829f0dfa2a940c180ad2d5d1f5e3ca893105de1b8436c8217263e1af428596910fae216c996880110a2227242dc6d90dc21af4b62860b280a14aa428c32d04021bf405696b68faf03cc49882ef04fe09bc10a82170b86170475586e710a21e342b088632d8a1f5a3cac9310b8a3aacb8d973f10721e5448b88e5126604f437e83732cf61eb4484893d12561d443ec818318111e5675588e51d56213c17789311d5603ccb8d885b0b8a09fc38e82170b8617043c685612d8a055c3ca485b9d56245a400c869053e219a3ebc15713e22c6c4e280ad1d751e5e4c1829f13291e5609e92451d751e3649885c30b8203cc13f8215042e09bcb8385608ea702b4421442592720de448942ef9262171475586d90fae0bbc4e788d312da26f44e88989195607f41d2938d061e0e1c29c899906f21bd437086d90b6a0e941d4833703b607744d1864f084a271c3a9928b06c226ac0c186890566554a3a9c6e7099d10964d189990dc216d421283610f2e26aa212c9a30dc216d4158928b2862514c3ca81850fb2272cb1d842285df24c42e282ef084a1d4c2228a188ea724c421282ef0fae216c2e28cab1672111465e442581e624c43eb82ef0b8a32ac42d8b39084a1b642e285c10dce136c26c8a1b144659b4a2583ed144e14bc288946c884b1f5c36c8b550fae1b64b9489310fae0bbc42d85c519562ce41008cbd100204f430f84d906f21b6437086e70752076c0ee842506c21d4c5018b2f2896055c3218fb88ea7080409e83790ea6136426d879b16922d34a258b50884b16d437382b125160b9c3c687870fb21e3c2129625077a134c59748018dea1b64b948a93070e14e437086d90b6a2b740b088010752076c1b082b1251658943ca87d903b2108c0c283e10a122c5265ecb05040204f41bc8753170a13645c186d90dce136c5c0966d28952ce62e28a2b171232f42228b38997b1b645aac30f07492ce636c8b1b06f25ca42e28b890a722c6c09e86e10db22cdc0b0967116aa0ea40ed81dd06c20ac49458b390f0e0b8a59cc5b50dce1e3c3e99431084a5a345d1485b8b8a2ed45168b8b0a72216c58e813d065a1b8436c86e716720584b388b570752076c0ee8361251613642678ba485df1f5c49885c51d561b844ac895b122e2394196813d06f207ec3a984d912a2252c42d892105de06649ed871d2739216e36c97288faf24c42e28eab0dc232f4b8b86e11d5624c42e28cbd142e5a44a9493f910b62d742228eab126217143708cbd2a524fe4b488a1710b608041968a11027a13645b4837928fa2d7465586e72d0e4b6c23294172896017c98e815f2cd61f5c032944c90b70cb41008cab053e5c4c42d946913da2adc3d487ad09b604f43a487d915761d4c5618465263a03b407894452d5d4c762da842508460ef41f09584a45f013c1144cbdae3624cc4ac88d312b6245c4728cbd113e5bb430f84d9027a136c3d487ad12961d4c4a1878b0ea22544173846505624ce449581992cf1285e5bc829f1599263e1ba97188bd7146c2f548df91be23841b889268f3704f40b083230566060cb3896250d961e6c3c842ef92b624ac472890905de245a498c98f1262085c0798eab15825c5436c83a903ba09fc2d28a17116e5b34afd931d2b7a174a50bc6e7054621dc26d8abb2e161344ade857d0ba5263e9178931842a03cc75586d90dce285c5609715109e0ea40ed81dd03be136c4a18931099e1344234857d07920f444c7802925521694052514d8792134a50bceab01e61b6456783a903ba09fc2d2898f8dce24c44c7931d0ba5263e95d893091ff5c4447f495586da0dbc50b493f931e0a7c4dd490d963624dc49f890d12c259fc4aa41afa29645541ff914c81e71b640d7934b1d5603cc277c9b52e1e234a079ceab2c8a17140d780bd016a1b649a5935b01e61b8437384ef0d721af40dd8527036a085c322972d285513be75586d9035e4d2c9ad80f3016a02f437096450b8a170495388390be2110439b925b0b6a1b9c10b827d265a518ca1596bd251a0b04a9d802909de0f4426944efa7f2216c5ae8aaf16f22dbc5b48b41070e1444277485b853e5c2a39bc933121224f44ad891728d2136c3d689430fb24f4cb97895081e7216c0328eab0db206bc9a588392c8a171405a80bd014e1b8437385f108820f5c4ce827d10fe518ca788201124a32acb4880f30e6e1e4cb1284d905662d329adc84f10ee0a7c44e48798e8e203a42dc6d9035e4d2cb4496450b86216c1a1821710f1216e75596450b8a06bc36c934b1072170495380b5017a1b842da885b124a0e141a1966b04c2085c13e80592dba518c9ad84d92dd65a82b48caf7053e2a4a9fcc6fd2df932ae06480c7156d2496591829f1535216e499895b124224941a1891704c20dd410e94a6907354a44ac41af90b61b64b9481af139e1b6442d96450b8a3aac37085b52e7232ac41c4515807202fa0d7d64510b606bc28a86d910d61b9c10b84db07524cb426c8a1b03ba59bc51145158db2216c755953924fe0e9419b96451d5617142e092a72e7206bc9fc813d0dc21b640fd92cf0b861b9c10a821704fa0ea405f81db03ba00941b1932d0a2a0f54b37939d09b62e645c88b9386f21d4a28ac4d92d221b84373850b0a0e) (q (ReplayFast.packedGroup 6 0x4e1ab3fc4471609573e10595ceacf318cc31c8c9caa830e3432d86f0a84b028caa05233a46609029d8c66109a122b69e682c69157060ca1293b09107220c45688bf0c42222a441c61d1156187c44156419fd23f141fe8fd08c3b1874b20566f8c2218343785273a4e654aab36c0d514dd59ae30386050de12c0e2b8864695ff4a6c34d85ab06c5115e29e853b0a7e2c04581845715fd594e32b86550ac1523e102948eab0b1994ac2564b8cb219e295dc3c9257607b421e5645840a01b4152948fa91e03e215ac2b505e158f6155885aac771c24ae956278c76320ab12c63319054d2632c84d080f311d4284407780f2000403b4a658ade1fcc2fe934891d723ac51d88f7053e2992b11d107092e4392a61d4c32e692a262c086f0946b592c54448fd982623f2475ca3505560a844754a35946a0a8c478561580524cfc02a829495132c6c53a86251511581653388f905562a1260dc4bb183612d2afec36f06ea2cfaafdc205073956fea4780f688ef182423b5173a2e647a2756cead21be441c2548f7eaaf3111c3d7546986ea1be4abc9468ab7b169c1f655a98c76568629386beab2b52a493c558582e250ec937938d2c0955b685990bd082a4302aa9c6d50dbe19e2a97d235219554a637086d50bdd53c65f88c4a829b1c1c2fa4147829a00140a354eb809a176c2b282532c45275e4eb89e30542276aa52c11d023644aaa3ec25104924042a39d53f2b4a14c278ec3b51e3951b619783191345515e4ed8a6906e2295258ad6c12dad27c61468b14927f27c449f5453a1c23bbc20090f0a89b00bca97527b8ad649eaa22c2a328ad28be0de8a2ea8831974b375405864658929fcc65d2ca54f4e018956c9fcf1a547f353bf8cca58529c6c5852bf94d6e2d195a0a69f05aca52475f876a1d7a3c2c2130f094b9622493bea53b20e49724f1d8afa15821fdd29d07f6102c20983f91e394cf699e934f0816104c77e534f9e0610648ae533da2f245942068f0aa6730fe48ad532f89e616d298ec10507b14c5e337867122154bf6264847e95a32b4424e849f1f094aa67c19109215a1d748864f378b460fb21fdcf3707f610348e54f379e4e0fdc79b52218cd640ea8c0ca8114f213644bd484d909a4cf424f84851fc92c5602a8b149547079428244ff814213fc0cd49eb95462aac1b489eaa2e7487c2498feea07715bc01b84a9269e18c27efc0352b292b6656c8a7e9d5b3ab47c284a31ee93ab625384a521c92af614c82a715793aae19889ce9d170344085457f8afe08ea2f1c5e310b527c64f88299054e2b22429c85316ed24fe49f8a62997b25f44bc82a112e5179e2f3885a9047135c53c45d39cb242fc1268ffa885b15f421685d28bc7208c2f14caba702179e41185e698130a0c55c4b9d946e297c1508a7296ab3e647d484911f412d3675283f708163aa259cc3f720752c562bf823c9573093455c4ae195c212a4249918095c3459c24a915e95a343942508f74945f00fc2569366942f17ec3174a03853a261a4f8cb75053a2aba49fca7f054228e2498ca6313c20da452c443388664aa2492c92523d6121c8ee4925890a1274910491d806e12a4961490d8c2a5c72434c3f908164362400c8012d7d219e5bb96871369218e7ef84911f81216e37f839e90a72da426c89b48bcf1bfc2f345e38dfe178a428c1791f2d1b1e3638356907b51cc99789c090730ed41ed4801840607fc4b647d7826612da3eac26928c51e6e1dc801b004e054c25a47978252185a3cad44b0a5d1e36a20931717391cde0c98eac8dfb14bc25d46b788d614c2357ce8b01d23c322dac5a308520fb21aac5b5145e0de4a7541cfaa02073c1aa45b595a20aac48e40f38a421ada071cae128da20f420d84172395032e36c80e3269624c407986e10dce032c10b931f0d7a09fcb7d852719420854305945d2dde5b640118159037e0774b5e830905df267478040cb81c61b649a58eab09de24c49c680e301961bf436c934b2d22285c30f93f912620bbc2e286e10b6a1cdc5a08aaf06de1a2426c8b690f1a1f5441486af0a2e1444b1e8b608f1b171436c934b16ba1b849e98b6f256e5a1a39bc61f19560a7ca348375154a2adc3d687a70d121f6441492f30d5a100c21146fd8db2038c9a58eab1071032e07186d9269624c42e28eab10724e3449989170dc216d44ad8909127a1cdca3480cb07c256a43d642ef81c603cc36c934b126217142e185c11d561b84373818d28c609bc1b082170e3a2f4410a82ef11a624fc97e88530f2e187c3c688631e1a45cc203918c85df1b8475589310b8a038c36c934b28c61c7417788390b82170c10b818d06c2509ca9d8bd10dfa0cb43ca935b16ba2dbc5bc878d07c6187c8b947958dfa038c10b818d0dc20d845e886d926963aac14f8acd2b7e4d6c3c646fd81c61b649a5969085df24c49c68eab1262171436c80e326961b84a31871d0b82170c10b818d06c2509ca9d873728ce2432071c93105de038c079827f042e1b8496585c50b86170438e86fd2db21e6c012852b2d8a158237ec6d90752076c1d283372d1e1bf497c80270591038e75580e309dd1bf62e185c10dc2085c98f885b0ac1038e49885f108823aac2e287950fae20e4b4880e30dfa28423cdc0f30dc2085c98f827f2d725bbc30485088dfb0a7c4f640e3865a08042da813d0dfa) (ReplayFast.packedGroup 6 0xac30c86cb0a66074c0e686c50ac226f409f81571776321c0eb8b8b106e2e1c2ec8c8a83af146c1b88b4704e24f6a0aac5370a72178c5c1926b0056075c0aa81e50c8a182430284ce82ab49ac2f185390a6a2e14450853717065ca41e7880b0bda14240aa801703ae00aca0083f08bdb00ac0eb926b2ca9055629c85e303ae2e0429a8b850a6e2e0c5df8a190bda11c44de81552d6d17b601585e30a7214d45c28537170622849359729079e202c0eb8b81177e141428485310d6a17b404c8cac8bdb14e42f18535170a1104b5485ed27462e1a0ebc5e30a72075c4de46cf832e5a820ebc5370a72178c5c18535170a1194b9483d1177e286445081cd0d8a11041ef81d7032e06640c98b47005200ec0418039096a24f4285852117161b3c3a941d78a6e14e42f18b830a6a2e140eb944108ca49ac4509729079e202c01585050a4219020ebc5390bc614dc5c18535170a11949378b2b171249ac4509729079e202c1e88bbf143200ac30c86cb039a075c362844103ca05ac28285090a1614841ef8b8b00ca5c4436786ab107e1d240bf813d16095c4601c971097130c3c191831b17122d74b7fc6592a471c243404bbf977e155ca914bbfadfe14e42f18535170a2efc2918b8124d62284015880b0ac21824a9d92a70d9e5ce2b7fc5e30a7214d45c28bbf0a4a148c935802b2b9f156c32355238a72178c0158535170a2efc292926b0a46191a367c4130d9d4ff60bc8c04a5771c441df526bae66153c2f192a7195b548c62786cf881630ba2f1c5e325761b3c0158537177e32b425885231622544c511813d138d32b629b85e300561b3c5df86b5174a5ccc5c697390b622e843838ca698b749e4486926e95e7082c1d146cf8d9e14d429b8b9e8d9f4aec2f1d3fd0bc62efa2f9c33918b517ae0ef94c48bc7178c22085f28bc714dc5798b8d0a6a2e7c2918a230a422e94015850b115e186436586c508822e842d884490d56252c41f884110621d44b9983e724d629e42f18cad0c6a18f4b298c9d0bd5178e36786c50a6e163433985e3061e574c5b4526b83a6073429b95cf010e2da41bb926aad6f04fca895523882610346ce53a3adfe5ce2579d3a315e619a4240864300554e8e29b93fd0a6a2e7c24093a30a4a288c588814302ae544e645840b18e14e8e29a8537173e1a4435e4d7383321a741b04af3a7fa14dc57989c6965f378c2498d9c95e74ff465685350a6e2e7c0158af314462c440a08d73174a32e4a898bbb165d35ce29b93fd005632b45888af3144635cc1ba8b6904124f2496093a3174135ce9fe85370882548c5d096ff1ae52bce29b8b110a6e2bcc5b48389027e067424086190d96074c0e686c502ae2cbc5d2957d86f2146a597c537115e14d45cf85330d2259e4aa086f1165e19d418a8c6a95e704fc0ce8537115e14d45cf84810d9614cc0e981cd0d8a0e445798ba50d2259e45888157064e2eec63586750de1508619396b695e7186428d837906ee2bca9fec44127f92efeb968bbe978323d42248a7e8bd714ccb9685eb0de213e45dfd57d1b1d17ae5df840b1781146e28d94210bd55cb6204972cae73367424284971bc613cc6f856ff88165bfab99d7331b8e0fdc6ce493b889224ea2f1c6d1039a0cc42f1573387f2102c6c152bb88821b6436b92baae5311041ec571d8942321ab50c1930051178e15385e2ab6b005cada402b80565ccc6cb55b983ce14229d1c4491295356e0cc93a290171a5434c85608fb715bcb944435802e56e2015d6a1086a102c01585371b1619ac24387db09b900ae21a85d907f25a84335840b0ace00ac20784131b06363c6178cb50ab6356c3f4880b0b32090cb7dc04104355bbe24c8d8ea61b079426747e78a7214dc5c1444b99765bbc22547dbadf65c6221acd9d081a3674b508c4f086a1244b8c87df0fce1f6a21ac43507ee371a21ac40907c2378c2b38df12e3a13cc2ad930d191600dc21a571789225c643ef87e70895168629c8535012216841f2570f8a7214d429b8b9f07922e12aa5c28129c5003e00780aeaa4714e429b8b83195a17140a647db8896126424384a11be2378c5178c8a889714dcaa5402b8056365cb50802b2e7236742098c2f0a9e0fe46c18cb51b160264b8787dd104a5c5c3ef87db0a72176422580412a45356e29b866b09ba1204250848718e2356c6c557398056363cb96c40f1b3900ae01584092afb102c6f844358a6e1274335957d077500ae20697332d42154c2a785630a665ce4b9f84912e525c640158031006e1f7c9348cbb08160fdc6458daf178230146e381bd2e5a02649538029024610d2b9fc50b0a9e102c1fb971caafb55f426e57398816313ab9ac7b90fd25b72b99c40b1bf54c36256930cae5f12b46ad572d8a7214dc0228057078236bab94c49107764cacb8c571d9be2313c6e38cb51bc55c6629a85370bf6116a21ac039253610d404c84fb03ee040c05f5717837a31c4b89d27b1ab95c3e2fd85350a6e5c3ab88c09900515c3e243845aae0f025c01456ff8bba33c2b50d6a11b455bf629b81790912137cb5e96fb8fba1f92b77c7e90f895bae049809924ed5b760bc84de997714e429b8cbaad7f1fa426f56bd8a6a14dc08e845cad7304a401456af809a0f02b50c40b1c095a763388598ad1f1c141d2568d805a01cab44c6a50ad616cab43d3790a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c888825914491c3e20c870f214120262bb955a8e1f1064004880f048644bc2b285db2d39114620c912f08320024121872d08a239c485080e913ea01dc805817d14f511460048419225e096c40440098832104c89480091ce20f5c892912f08a244ac387900b0aca00445639132944b402c387c4190e1e44ba228c419225e104c89480091ce20f5c892857508a22a74690841b225a101c89384f3078a04b43bd91330cd628940508c9507de156c20e847d08fe120425e83bf0f8a340e3f484dc944b10642039127083644b46908a9d08a2104c89484f3001239c49878a2507e60fb400b844f0111289620c8a9d08a200247388d21080e449c2099129083644b427983c5025a0f5c89785550ab611fca1d93051013402c387c9f5214100262288419082644a454e8d21083644b4203912700ca002489584f3078a04b41ed842707de0fb4050855b25fa07da004c419225e55f420c800922660ecc22a802d225e104c8948407224e32fc2139061129a0844046900b049a012c512870f294a2022512c72300ea05e4404d3731f1500261d98455083244bc2b284132252101c89385fb1012449465f842720c219ac4a6900b0aee09345b98008929b340c9a04809883255e4897445188324284209912903be101c893912f13ea402c4048451089a1c749aa894d144a4d04a71825924f125369a1938d047a0f6c2aa95c307e1202620c90a1225e27d480585db0aca106c8968413225207e42039127129a090c51283d7197e39c483080e910125a7453dc259222120262cf808d005a201440688090ed217fc399881525ce01dc05785b302f2598a512c25b07b527d620c85db0aca104c894841b225a101c89382490aee164c40287690e22281483080a3197e27d4892494da14207749a1932f07ae042489295cf09e644ac26684bf129a29ec05682a5144a08245b555cfaa5a570e00b8088a65f44bc8508e7107b64da40748253197e109c9a0938d11ee49bc997937a93eb4a041e184bf083a27d4895477b8956544a157c76b0ef60abaabed1252af332b485055558e561652aa1c283147554b61f98baf2a8532b60168cac89f3169c27c83f2975f50949a883ee88bf5afc3e243c5813a10ac1f74011897e15d41d7866b090e17ec22f8011001a0f143e2871124d2206440287fd2b86189a22fc5fb0aea15ac25f866b08be1f7c3ee8807175d545e3889508aa271824279847ca80308ac14a51b5a36a12a48c9537da6fa03d23aac1610eaa5012971c1fd015a4b8a9eac36927054e8e18d82a10bcd29a60c18371035528362a795ce92730aac48a48fb927223ec1558a6892730a9c1548938940b0a0caa649f7834625564fb8a0d12aa2812981c2832b5549c62799258a4d70acc88751418a7a4f527f1c48102ae3ab21a8c18306a13e3e25d9511096d3d2e827909d069a42c239fcb3b13a5072e2a1873e81f700ecb5c40f581ea072c07d4df7939a110c4de4df3819255e26eac65f1b7b0d241854dad87fe49c26cdc4c707b5365606380f69b231c2c1d24d878ad2539252ec70926951cd62a685570c8d073e1b781ce8be71c242f9421f8552087c06385bd05121cd407c4a3f950e29a44f282a106d228fc1348a5c96ab0ce432d868095c32b845aa4d81ac7e29326bdcd7b1ea23ca42058f42882310442078f269af735ec2068419243135ee8f5841323ad35ae6b5840d083248526b5d1e70826474a694c40b188934762b685690ade48a2198c3312c0d340e937913499df50ec9c693be99b31c1c19d8680999f0e340b49621185b196c1844be9a65a17ba389c713044d2a765f482211a3a33bc6168cd91b360e2c37786dd071a0e3c6ca85ef0bb62a9c54e82b315292fa66778a011a5230b46678d9b19de3364aa6876f0bfe029c5008d0317d254b402595169a0730b46678d9b19de3364aa6876b24ca2804aaa8d7b0ef636542ed8d03055d30b66cd838b071e54146c0827d080e30b2694c2491b29340e07683d71b0d33665008283199d3116424840d08123d2a5ffc7bf007605625c4cfe3093e12248ee4b878406081446945f5970e312c68185df0dda1b6c22085f5191a1b8c0f181eb171209f46b58363075207045044b899be62e1c2098c44970f37545ff8d91072a00dc625841f0ad20eb41dd87b3170e53c46fb8b891a5236f46e18cd916e637ca5c3cd910a7614fc5c3808b07de36f4694c3ff1be52ffe1ca8d91090212742498d291bed2e1e6c88395006e2e1c1d6820f0e1e2ffc0278dac9bbf0c5447f4d29a606377a656c0e929d52efe29f810508a52eee25f94d2970f047408d8b86971317f42fd8b879a5256246ef4b47823a1254230c5fb08c12cae5958f9509223e3a595c4a9092645024f1c193026920feaf282648ea71da413245ed92fa278c09e8a4a839f0c5c15986890c3e073c3c382e48bc71c2c2f741cf8f1e1e640e74533807e501a28dc0c70ead13160ee92a483af196426541d38c7a18d42b041cd840e02ec0e1415589ba13940b184c4805749ac2f185390a6a2e14450853717065ca41e7880b177e286401581550cb20734232944b160a07944de813d0a0a12c4a8941cd8a6e14e42f18b8302aa19645df8a190056186436581d3039a1b145c081d72c4a2e2c582957d1379075e29c85e3170214dc5c181550cb25ca41e78bbf143249ac4508535170a) (ReplayFast.packedGroup 6 0x19c4335924d162e4862485c54907ae13c4820857701da15a422a8593101a1eec4858a058ad23d0401a8401077647e46228481090a127490695132431242e2a4845507ae13c4820857701da15a42c988050ed20ed402b803d0052163eb88809723f2254c84a44f1876a015c07684f1081a3b64b888b3889e315242ef83b500ae00f401480ed07ae17c422a840d09e25c4404b85df0ad215dc2c9880d0f76201493083f7081242349008283000e0eec242849f23fa28bc7e844f18ad215dc2c9880d0f76201493083fb188a028c04e8ee3051e0a0c51d800704be0eec7858481090a2d647a3870f1ded03b61eb8057076a13c40769083124600f46ef802881db13c481882830a920f5c8ea85df0be2115402b83b5007a00a45028f2701da163c51d8087121528161da8057007a00a4818857707ae17c4b8895dd239628ec12f91650ce2165caec88049247015c1da80392e0d1f86141859f1a62002c13244f18a9211542ed856509e215dc2c988050ed20f5c02b83b5007a00a40458a052e22025c3f08c1307f235ac4914c13a386254c83e4a058bb615942bb8593100a1da46098f1f140a377c83e4c138116304c6efc0a307f5304e2ed85650aee164c40287691826104c76e8d6b85060992609c59f08263b72278c3d700ae0ed481583f920525c442784b1784be52ca491c03900ae0ed4b888029012e41ea3b2cf4d0bba3cfa316ced705063b822a4c057076a00f4014858f07ae0ed402b803d005218b41eb8549076a015c01e80290be21d9404394912742043c105893e8ecb00f404485f104be4934b8a817b2be64b8405a827e8c5b028c04b83fa8b1f4cfc135828e8a93163c1da8057007a00a41eb85f108aa18b43b289231ad6152479f4923812e577404c8a3b11ee55923b2c3d708aa0ed402b803d0052163c316825f0eca026447b972b23a523de2058b168ecb1d94a5291628ecb17c43b288f71336248c58d960b09b24efc5894923876a1fc4af7941f182523de2f88217076a00a447b87f112464efcaf7941f1baf377c4624923a5be248c34086491581248e1da86e70b02594c1ea827307d216b247bd60b277e5b323f8c70907491d9646a8919062a0cb4193892312ba24d432d95228c5b17c490a876504be46243169049012e02d4aee927f236e42647f6828305b62a523b2d04911ee03b47a680972bba550c84c458f876a015c1eb858f274218b66b58f4c8b1f0ed401e808700ae00a41eb85f108aa4e841fd80a326ca28ecab285499ad6102c79244618bb6410222ad02d07ae17c412193790ac615c422a846104a2092450085492082410c80a85db243e19ac7ad803707761ed43db8807102a163c2a296892041152623082491402094422a824326f215c42b1902d07ae17c42ef85492032413490f866b1ebe00dc1dd87b90f6a2064403858f0a8e18b417090268a93102c22a446188aa0f5c2309049081640fa230c3d708c2375c122917704864de42b89217242a11542a885630a9a40b401e805701121d947ec803707761ee43db8819102a46a4352927b05c240ec905862f0cd215242fe83492d1244ec9f292c1053a04cc16593b5152d1d961da876488c3091422a84610816090c9bc854d007a0f5c02b83b5288637e40448765a06604a40928123024e41141a28349101e082c67a83d488c3115412193790ae2153c2b1902d00ae0ed42058fed245200dc1dd87b30fba10341fb84091e9a480c91180992e2254441f98115243a139c230445584864de42b8854f205a0f5c2f88a9d0eca1154122824922c6474c8f385dd243e3f0c3f88023232a0b845858f8f162f0fe48e447f184860f5c2f88a9d08aa0924122916323ce474c2ee921f26f21d942a8803d00ae0ed4014808b0fe20b2c1a5826f2102167c133876910225a248ca47f19f86479c8e985dd0be244bc16c8d6b1e4a09f4aee908105062a5222ac24326f21d9454e8571205a00f41eb85f100ae0ed4815902f20621774a3e921f08aa00a41fc84132052026476944559eb209442ee8455096e2c2c170901a89e3104c7694455822a1154099900b29ce1d742fe82d9104a2c2c089846908da0aec1fc8b13162e521c0c3868b09e21fc43c8521fa6f2153401e83d700ae0ed40449033025204940918127208a0d1440796cca08b29ec1ea8cf504160cfc32d830ca0674b84a4892f0a05b00f4121848126f215c4822876520664cec24394b9205940ce2408249090e12848ed94b91f851d962b88765049240ca822c481093a487c242849f208a52e47b0521f89020924b1f848502b204a490f563f893e3fbab1ac4f30a5d2af61da829126a20a3c22886e72dce11cc99f4aab957a2aac14e8b62ac0f581c14d8299125d581e55582a512095796298852f2b9f13cc25b546ba8d614c239bc7370a5d55f62228b5c88a3156c2285579876a0f3cb28482d905a55f4abc55c383be0a52abec29b053224d2abcc90b054a2ac2aadc44514d5554606980cd07e111ce1da83cf02d6133c2398560a94b45dc2068f08a88746241249018a6bf1b5cb3b4435816a10d2997c5c701954bf6140938ca5cf1b5caa84c89869a3224133512b8b8a5b9a893c7010d72449636f8c82a0c343f424e90da9ce3034414a4a7b8cb2133a512c449288527d69af8146901f1994b1a470f89e62432228c26d1205002622880090832)) (q (ReplayFast.packedGroup 6 0x22d26bdc3b701c51f0606e87c09ad748e49a54d3189824a34097815c87570ce432d830903ba0eaa623c54d0aae2fa2622c2ab14c513f637884fd17611e563ca85309827082c1d54bb1acde11f25a7cb4f14fd2df60ca96f896d73f74249920e96c737e420c8c4696b310642008dc496ab19e458b8680946728cc5224a4f962e57ba525c327062a293a519ca4b054228ca5a7c8f5054628e259cc3b5079e549453d4b35ad3e59324aad5c30751232e59a895488ab115415482a71195255657c89551231291e52382a912292cd659a89130552291259ac2a7055623b24afc95f054a2df2497c2a7125d25be50e896f0286266a3b3c76712f9185e36a86169663196c589c7010d012b7e4bd8a8109b629c221dc43b12992576a1996a912b92af62a7951484ef09dc2e5937a947f239c14f89ee93e304cc93749bb83be1b6453749ad87fe45aa4aec71d0521242e4858b3106360c5457c492381324e123b3c8d5054a26da22ac8c312f20aac4be430182d629ea12bc6810e02191a0ffc6330c721582087c10f0bbe57d2087d1d30bba479a076c70916a9001e087800715e6248c003810f07ae17c418089b701da0a6422a898b271225bc0ff821d00ca266c563832506e619fc4e994752dda1ea43b382570cd6459c205917a8603248c0038087021e0f5c2f8895d0602115453f4301810e4de42b8867f07ae17c489a830124f25b32180c08707ae4e3489a8301147e4cf24aec08726f215c433f960d065e0cac57b4923800e021c08783d7249a248c33f895d16362bcc4d6832b064e299a4d6c9b9054e25fa491c007010e52ca003c10f007a0f5c02b89ad04b6001c4f88adf249a248c4dd8b1313ee0e4c59149bb807a043c1eb8adf249a27c44d6805704b6001c491899d0cfe15c42f883b5118a2af422882692ca627dc34083930e022bdc4d4c9bb06de26a2491d24d004617c41da93bf12464e9409385812be60f540bd943311892b7e4d683d70be22b7c4f8825b000e0ed4b6683cf166a1b9c32e8b390522085c9dc4b3993e20f5c2f88ac0966b05ac2678469166a0ed410b845108e52cd656788c509b6530a56fc9f1135a096c003810f007a0f5c02b867f15be05ac53d86590c1211a4340870116052cc64cd8311136d2c4e18a831b15ed2b7e2f8867f0ae20ed45609433157a1144af783d504d2594c2ab868128361c041638b3116d62724589832715bd2cc658c8b75170e2cd45d9865316a52b7e5b58b3116262d3c1598367221d27c608787f107ae043c4d6825b13e217c4b6689ad04b6043c1eb800713e217c40b5960108d2133c54fc6d7074928ee58c8bb1166a2ecc0e78b5293e31fc492685f1042e5a3c1d183a503ba077c36b86d906160a5446489f105462574321864128825c2cb8a49f196362324151898d13ab0c5454f49ad807a28ea4aed24d0ce251d433785dd242d25561528a4a926f58144aa82a9054e24da4aac95d054a2dea4a2d1350529043e02b803d04be043c0444765928a1d9453948ab91563eac24e8fb89157127c2509198908f50cc38e4765854a2d8a3aec2a90556297a087cadf162e097c1eb8b39226a0bf44aa810f26f61b64ae5410f807a2b7c02b8b3904be27c41da941f255e0f5c2c295e1147e558c423826301a2043c10381f9226a25543b282e905fa2c5c5ac8129061e17c41a48c830cf21d743798a09145222ac4cd89d5135a26dca2f967a91572c645d9813d11563edc3518fb896b3098c58b825f0be204d409b834902ae320c259850b16b228245148bb3115722ac5a94b59854e5b5c4fb4a3f80ae161495e80d1071e00f41da81032d3e07dc0148131129a09f49a84955a58e4b0413e86d926f51d9612f8b39226a0bf456f8b1707ae17c41a49389190619e436c937b272625544fb876492ab28fc4aa837728ad27de91a96e48ecb097c1eb85f114fd1d76af9875d0eca27dc91a91a88ebb177c2ed92190eba44f259ccadf01a22c5c12f82950dce1b6433c92c106912b7e12f8adf26f12c9623484b695bf097c01e80570112097c1eb85f1127e082c1c480570a9a4af412f938d000e008c01e83b515be4b0436b870927fe0d1413f830d01fa588256fc25f26f2153c2a6800700460f5c02b827d15be59ccab192c1258e082c08780d30dae1b541ea96db2d692b7e00380191477015c0444a058dc20a424d2c70529d9248e0118019273d242e56f89a5064e2c922c7cfc709323f02278c49f093a3fc2076c08712f9001e27880ed0816001a2a4c5810cb20f52003c54907ae163c00386710cd6405458b9042800f163c2a484f10bb60ed402b803d005203b42b483d708aa15dc2c98805000e1da493087e10ce219ac24f890b1ed6425caba906a92170f5c4918dde8b1f152427885db08aa03b42b48599000e120440292610ed20ed402b803d00520f5c242849f092e163c4858097140a1f847b594db212128167ad94db2079242e1fd841910921dec79d458f81da152427885db08aa15a42cc8007093a2014930876907ae410c3f09097124635ea003c80d0f76201493084f1076a015c01e80290a9203b42b4845507ae10641dd83ff0b1e4a4c797800701460a0c76f458f876a015c01e80292e22025c81b90850506001a278c3b500ae00f4014854901da15a422a83d709e241042bb890b14761654402880d0ed21eec2c78a049477) (q (ReplayFast.packedGroup 6 0x4d44b0748b7850641e2459c0d324ed16be2d787fa915f00ac6b248a9867a1fc2451c20927c5228636c93f0913b0dacafd4899865e5912262c307060a1b5c262417f840201b40bf489386ba076c76c835e9123224424284891f3122467d0849f22bd223e3ac867f111b196c19f4887908e57222e8c5d12d511e0e01b856f0f0521ee31d912490ef06f4439c0992731218601b886090d700dc08e8861ab020eea42cc49d090e476242ac499092e120c8ef482d905a23aa427c5090a061a4429847678ece0dd41b98a208ecf2c341bb89fa8ecb3ba486c841921e51d763b2875d125e23ca22ac4550ecd210e224844311991e6e00d86350c7a52723c8c33d2d1d1e2638393568eb31c1c33c473d8e0e19ea2f9c65b0615157e8828dad21dd154e9778af3017d10e69038f39239a101c79443b9995e46948cb83fd23650ede2b495670aea1d621dac5270969061e3ee8825142d057e38295d2804f081c05d8e8a804b0cac19a8b1a80430344a00401b876a0ee401284cd0042057c6fc8da1004e006c43088b91126136c19188a9096612d430c81372496061c45d8153110e517444c82b32a021e443c48ca306ce4dc444e418780420ee401288611bf222e426d88a90966157c2a9958e82cf48ac7e0848923b1009601288ae81bb120c7df4025804200943cd888c804b223c44681670042377c1dc84b30c3218ec43088b3110e22ec343885928d1008643988af111a008443d80250036218445b84d910ee061c21c884f088202fc22985270a4617cc06e88bb11661cf4964418790e622bc43084d91172008445b888d10f6009c00d83b9030e228405d83b70b62215445d43b790c221cc457887b017621ac0fd888d014e142c1db83b91122356c290889911761bdc421489190e622bc45983e31121008643988af111e21cc457888d10f6029c012801b076a19a41ed83d900ca041422680bf004206ec2939481113a213c43085f3114222ec44383272a9d226e85990b707fe43023c0c6030f01220e273852e90f721cc44188ae90e7226c1da83b707723684b2f84cd1bf221ec36b86df0dce07940ee81ed117221841918509087e22cc450887307c622ec293886b10c2009c00d83b7110e054c1d4813d06863e72439c6a1076a597c37383b7077213340f6843f11421b7c0f28509116637e445c8da10abe009c2a983e310e6221c16486410c3e44e244dc8a9111a22bc6fc88b909b62182447c88f1171225e37c948e90ef16ec2de88a101ba21da441c3b50772226c44b8883080e228c790489b876a0ee444d889108023d1c25f8f2c914712fc78d4883876a0edc1dc8882912f10641ff889691370ed41dc91dd097e470244bc3b5076e0ee479584bf1e6121ce1da83b9099a0794b2f86df10f60ac444382b306c222622f9c8b91176221c1ba816782ce227443b85f310ae0824a4093c9112621844278873116e0804224889580da087a448c3b5076e0ee48fe84bf23dd223e26c8860911b22a426b88609107471425f91bc91031124971487d815a069a42ac63b10a921ee1da83b91b42224a436c8290f2121960f586f090bf196c183478182420aee1a682bb0f024b4a42ec18d06b9118e29b853508c5216645d85111165215e38492c090ab054c25b479f8cb633623a6d27d07751cf615188768e3f1b7c36a867c8abb15ec91745598dbe1ae20c3c3b5076e061a21cc3b507b1061e227843882cf059c0c38559113a009c00d8153110e21ac10583a90abe154c384864127e6157445d88b92c2221822aec37906da226a2acc16727ca22720d4c22b0435061e0b3889d0aa6006c3a6855901a24b04b6a92ef0db22b1414a4167913a059c0d4855d10d6221c174884f01ba0edc1dc93f326e24d2c36a87092a76061c45c81cf11311a2e977934b0e120d122aed3cb10d5134e100806d18290e0e37d8382835306a444e43838192111c2dd82a90b1a1cf20d6c209290106a62a9889300361d320b3c89d0d16213c28580dd076a0ee40fe888327e6059c0d6879f0aba223c43d888d0a7203241b7813d0706060c34481a90e961d4438f884102be058c9798891112a1964269483989b22c6a3cfc5530036225c3a6c7f7043506b60b393f3109e0374013855f05d20b340ce81ad1146226c29c886c835b05840fe850b0f3e21f41bc813d062a1d3405681ac8e9b1d343a4817f00ca20e23cfc161070a07f4285818306e25cec440853901921c7c3a594a082cf213c06e8167019221720b3c84f02ce215c2aec7f70aa6006c10d416781ba15749f98167030621622aec53910b9059e9f9838503fa219442c816703b21e7ca4682b310a9059e2af85530aba15641da83b902be059c266885e916b1b9c1484883913a1c149ab819d004a006c05f80dd076e114c1fd468b909e22746bd9371116a0824a40868b110522d69e580dd10e6114c45d88b705523b5c2d890fa8d17157c2a983b90c8212ca1d3c209074d061e45e889b114622d445f8865112e16ec37d8383030e14e4064868b040257aa441cddf004e006c1dc934b11524dc43848ed302b2220c6e293229dbb0ffc8fa4d7b804a006c05f8d7a9db31b541d44ed7888a2282445c70b26ad21b644582b310da009c00d886502a6058409e83152ce23dba06ec5d1076a0edc06e843e9da7157c2a986469bf31964b2f4ddf831e50d26e2c5170a1a) (ReplayFast.packedGroup 6 0x2fb46188c4b00261bb40fa86db03c6042c67985ef1b3e03a448c4787802e0fba371c5fb16e512566258395191a1b8c2b48bcb057212541dd46e39896004c36d853d0dd22fb423c8179163625d433c824d29e11256a08853d0a7e1254ad188b0892b004c2758c4b083e481c97642978aae19120f8c5db0ef907ae62591f5083e14f41ca8a89107a5552009d20f1b0a17d400981eb2b8a562469a41eb802607c490781eb1a6a349c58b8bdf189653c414b8d2085cb176c5044297849a107c646920f18ce00bc2b48493107631b467341eb85ca56ec00981f10a7e07ac12f8b1726f231542a78e07254e482a0f5c6e303d60b941b180131896107c0f88c8d052e37ac62a8ce3181a369498d83b3008220ec7af8e070f66330c9308b73049a51242fc82e9058d0a5e1ca81f10dda07d436d853d0c1615c4a7884c1072e0b1c00c82970436090c19b833b092a4b1a172c2e5002607c464686db03c607ac13e81bf18960e5420f87870c162c5c2b894f10f1e090c1d488db183e2f1c620802f186215a42498c6d1075236e0fa81f103c62c5c13e810b1b86236c5f9840117d9236ea78821d03ea1bb414a8dc311b656cc67b48db872a068c37686db01d2236c47082a10bde239a3c7c20f043a0e546258dc30dda07d436d81e304362f2c00c82c90bde0ea4085829505d220b45ed8cff183e33dc8fa947107660474b1747879b864832172cc8d1ad231bc1d9811d184e09f46158dc31ac6023c0f88c8d18de004c6bc8b1717ce00bc907924f05ca1e1c3c786ed03ea1b6c29e81e3189653c420f91f5049a083c389871b05021d8ca2494310bde33b41d4810b120d309e0098d790ae2182c0f886ed0dc607d436d853d03d60d8c2608397058e006414b821b066e0cec67684958bde5a92009c39505c2346c615827d199a084429d853d191a309cab4839505c2346c6158d69023a17ec1d98c4b0ace107c68b875b092a2f9c01791f500260244acb8d62892b14ec29e81f1191a309cab4839505c235a424a85fb0766312c12f93791abe15341db95931ac1346e1ca82e11abe10646ba4d178b3e35d2613d20f1a360b8463341f1a49e07c46ac8d3905c20e52185c3ed1e0107c6927920f1a2e182c37481f129e2087418582c70dc607ac1b18dc304fa350c6aa8407184d483e90782d50729483e9278d850bea0e5416c8d391af2571458b8d6917ce00bc62594f1049a012c907848900ea1cb43de883b1abd4b2620f8c6d28994b1e6258bdb19e6012c2b4944d256b4ad454448c5918a0504a6152bf8506176c15752bd802a50ba957c0430962501a927c39505be0b6c92794f11af1493e18786e903e2087418586db03c61a049274c7385b24d325e5cc73006e00c45e54c7398e600bc5f652a3897e487ca7a94c696470c5459152938076054a92ec015047d496e20f9544a45f0bd41a249f5806e27d26cfcd9f0bb633ca90fc4bf2501299616c8a64a417482c6d2520f82f22f9a906cda51c0e482e1ff8dcca40f09241268bdaa40356bc62051fd854232aa8e6d1fd0ec536168e68d8507fa100c6cf51fd8bfe2a226c2cd851b9147d6025804d04b947be541861f1501361620a84031b09473629d853f255647346cf841b1861473620a841718a146f637394a2a2ef3b647ad516b802e4b5a892c039281543be14f82a5147132269c6943a822717f42b586a50b3e18bc41287690226322280ad01502d613324d3c7b90f6a206440389a6a16f4a2c6ad50978836438a512c6f70b622892848d261100e51c417494d4829b1714226814ca10b063c60d50798a460fca835c4650999411626c951aa08711b40a784b4a07b20f46538b969bcb017c6f246ad815a4a8a1ccc6f70c3e0ca435693ad073140ce1f985a70d79036e06d8028a05b02f405a8dd8a0531824b0c92f8a02b132ca1d865d0591402e000800d02910abe157954c9fb31a4435c4fa1a54e356a358c6f70b621ac27b5c6e70db219ea7afc2592ae2086a3e4c4ad25f506a6305857109820b1c00c81a88b3300c4a69804d0f921c44396880500ea136ca6645978b3215042cb4a89805e53a20ffc57d1511006e00d81fe988f006c6234f5b803650da228c01b08a103ee00d80fa83a7006c0e94f4780365c42405c01b10152fa600d8be88d9f006c3674f3d8036585279cc01b27d13cde00d96529e5f006c9d24f2d803659e2795c01b27d9243e00d890e9e53006c9f54f1b80365b3a64ec01b19393bde00d949e9dd3006ca0f4ee380365242770c01b29393b6600d92e89daf006c9f74ed380365032745c01b274137e600d93469bbf006c99649038036240a360c01b0d81377600d92be838f006c0e3468d80361a326edc01b24b5376600d925c8103006c0404029803600a22b0c01b0ac1374e38e8baf1e6e59b26e7c479163513d630884f508fd34a632c955e90cb07a4432492f8aa224ba475c6f711d5227637c889c90b3126442c42b5888234a2079c69101e505960b282b49b8b0814b1e419384b65a1a03cc19300f136de32a962498fb00ac63e4cf9805633e26c4c02b1b112fd60158bf49af700ac6ec4d658056374a692c02b1a4935160158d44987b00ac61e4cd98056376a657c02b1b6d328e0158dce982b00ac6ee4a1780364cfa497c5572d2523ae15192e4919b080ca1048bf8cbe50aa45ec65f1e7922ee18d94a69173)))) (q (q (ReplayFast.packedGroup 6 0xa4453780591b1931be00e8c6e9b6b1cdc0144da98e021ba26d3c66523013696145830c9b3f001c1ec4d8d89d608fa6c2c1fd11e935fe94590149a37346c9134d79894a12326bac48d09524c8a591caf7164626d26b4c6970ac131be00a8c6e9ac7450433085609ac324a45b04b7fae622dfa6afc3cf0b0d24a64da84d716d1247e4a48915128e247c0e789289ab30f6c1ef844d268135561c781ff25613526074807695f72bec0bd8e089a8f04b497b4d4395f6383a6a0d6e31fa134f675f8ecb07fe3b02331c49f0942126c8f2465f8cc6197c2b04d39aaae234a2e7c5cf0b9634d60e995cc9a4f169c0fb4d218cea19dc0fb4d1b8952129c8f14d179e1219ac7864d13826a285a686c8e91229287650e896f138133360be8ccc99ff1b7437785ee99f73474a72490f921e0d8a67bd62d1e0533ce1d183a503be4f1a676d5ef2945339e12f83de99c7569cad24cdf8e3a0fea669cf6b2945333ea51899c999b05ec713485190a239ea661d4e307b5329e427852a9927087450081f51bb61bb2648c7bd02fa1cb403b4c8d8e021ae263bc23f1e7231ce6ed81f498df007c79e4c6d83ce077c0e04c67837606d40fa4c5588e214b220fc49f02f2513443087bd001a107a628c17303e92fc69e9866b17e21ed2161c2c30ac125563828954989710fc22949a78cd612744d393d298831bc42b04c3b80321b0261ac04b0aee54c23cfc70725be1e7c618c4eb048130ae093802891bb1a8c35490d4918330ac46e88c70286230246ec13f02822372615c8cf122a04f44714c2796365a2c4c14279857a09e40144c238d9e141260fc0a50051303613885ac8a03202c2804b3b8aaa09ea39fcb3b19261cfa603c909053224ca5ffc3af0766439a360c6c105912fe640585068d874a34361956897e706540c8802897e3201c2cb4869a1da21a487983f721c52fb619d941897cf0c549354be387ce1a64adc843e84eb09d40ca93b297bf109c9a04bdb80ba01640fa4bd5826618546f34477895611da5e5c56724bd2f1ea44816908fd2efe2b793629763094c2bb8c6c8fe712a43f992cd2a312e8e0d881f4966b12c4a6d4b0f899e05ac0ac486380760ae2246c863091a3f942518fbe891b122c2468fc690c7218c7f54b07a71a538c19d92789603027c0fa49198cb658ca483c20926a5236e1f883ef0b4e1412458c1f51e720ae2009c0131bc922b6009940a90f3004c89241ff802607fa41ec013115920e60098b3489fb004c27e483780262ec2411c01317fd1efe0098cce8f1f004c686475f80265a7a38ac0132cdd1bc6009966a8ddb004c91946e9802655020adc01302b51b6e0098d7e8d83004c9e6467d80261d7a2fbc01328c904b6009812c8beb004c769453f80264f3a29ec013261d14ee009883689d7004c980449580264c2a23cc0130d81115e0098ddc872b004c94742b9802617da12ec0130f7d07de00986f083eb004c0fb41e392f6208c5384149802606c42fb401388f2004c20583f71b9211e4009840d0816565c6284013989607d424a84bf08f2078c6c285f5072a0ae4ab387bd0f6a1d1c40380132b8a53c458b955d1a91004e23c8395057200dc62580130db61ba433c825d1bd6562469a811b1072052212ec01329ad07d623c81e3189615a412e845709d6369c0fa8c35177e0e542ea803707761ed4403955d24b6350458b8db489d7078c1eb800719f5115e625825d08f215a40f180a7006a13ac1dd87b5100e557422b959307ae1534acc8d4688af312c12e84790ad200d405384eb07761ed4403955d1a82078c00986db0dd22c5c33c94d71b6907d623c8d850bea07d42428456892b14ec24a853d0db61ba4625853f2b2e13ac33e8679174619acad78c548cfb312c23c94f125020e5438887b32acd14fe62584791b0a17d429f95c529e236e494087110f661214ab383948a7f312c36d853d0dd219e46e6866b174514ee009853d0a7e2c02275c4791b0a17d40fa84852b8a480224ac0130a7a14ec1f18b0e8023159c008447988f21b6c374867908f2369400994d7189511e60f18b1700261b6c37484eb0d022c6a22bd5c51b5107ae0bc81ea83eb36142fa82b918763694648848518ee37aa0f5c56f18e5078e0f1853d002611e20f1c6e903c61b6c0f5867d00262c6a0f5cc4b03c60e540f58d3d03c60e540f581f51b0a17d4ae28d8d17e209341ca817723ea00bc03a87290e86004c39241f583c60e545f681eb97e236142fa95c508ae07d42b4824d03d5115e5f88d850bea571424081f523ea20ec12692b4883f1cb454441f5806e004c5f18bf92aba21e439241e3802614f424a824318960e5420f878f006e15a40f1848108f2308a0f1cd850bea078cae2849504860e5412c88b10f1e4b1c62581f50dda0a54009853b0e2a2fe42498457160e2a441418bd51b860f8c5f947158ad200dc96441e383c612541ca82431a26312c5ed91f500261b6c29e86e90cf2329c33587151511078e37686db0bde236c41e849503ea1bb412c829500261b6c0f1827d02160ea447e48db892a07d43768259052a22c462580130db60a0c46d85ef180e176c54a48db892a0964458828318960e5412191f5239a56aa41ec3951896004c37686db17aa17bc66f85db02f2266a3c7c49519e607d43768259052a22c462580130db61e3c2f78d9f152a0a0c13e8cd28f1f) (q (ReplayFast.packedGroup 6 0x2e7204fc18d013d297e52f9504aa0350946b9950493df27bc5094a77a8d63b8a52fcd7309851406235850094af295c52f836b14ed53b63e084529fbf53b4b114ee59dca430c8598fdf21393cf68b593071e7a20b2a7ac2a7126553c61378028a9db127424c90dea62f4c5c85f866b2185241614e82a9120953a614d8ac8a9cf0aa4b66443d993a10f2a6dced9052900ce77380331ee9513ea278ee893df275c14c89ee93d3275c14e89e8a95747a425391e0852752b402a94ab01a20a4aa6bc2370ac1535632f8f2ea98f5ba4aab82a923014c1e00c9306a94f1b9c18654a5a71a161445c4b55a53e45ac2f883d7089a09fc38e949916aa1c2c9ab934b2792364401e8b1703ba022443f8679257a10e4a1b8d39294a0a6c90554a5aac2514cadb9322a637120498d4b558be25264226827f0e3a0f5ca47870716a9523e1a48f0110663aaca4754a1a1ca43d42008ef2a93f526479753a386725c12821c1dd037d044e16b811290d7124c435502984064e8a69ac5c31a693efe0f78fbe8fe700dc3f94d79895640a2358c5110d612f8e29190428f0712a43c144518a9e1142532c4a914c924be2ad892e8d2b010c6bc42758b922f8a06ac0d504e901e634a8078a90f021403f802889d708742754b3996724d22389c20f0e251d561c28754a74716f49d1496f890225baa33c2552d3901ae126806a945728ac51184d912d92e0e2229467137a13645c151f5a802286a809c577202545e606f81f4935b45e420589aca2f345c41fb9178858706441614663892e47d22c7c6630b1d50d605a8028a2eb45d4a1a51f5893a47d24c3d1811a720a9414d898691e7581c4794a37896e12ec291847e91e7297c479829f146d04d63058134972707ec5c9547dabd24c2a1bbd47d290e0dd41bb89fca93b5274193832512f552764cc832f1491524620a90f6a3bf376c1844ab39d5652324c3c9872e162aca6bcd59b0aa2086a247c48f1af2477a9bad4911de24dd47755491a922436c20c90faa923104c20690e2a8af515c85c5175a2ea10242079164a91f50ec8c0548d94c62a04199897aa90f2bdc1bc8a10a8fb28b45bc8373163951a65b38379141d3826298852f09ee12da5fcce0916f12e9626c8ba48f9314243e48bf8a8cb0cb45b2545f86520c9c4e15175a2f2457420a9174a8af430420590b2a4bf26644e789ab24be2742a23c26f06c92c8e591944713320c444d1544786360c9c56e5443a80228b428b8a1aa2db0ffc8b6514fa2aa453c205914a85870b0c1b15437a3022b7c43f84cf07a2580aa1ad18522c2102c8ba5041825e07d281bd037208150c69d085aca85f342c20c8c1ca85b06446e1542b92c6276419389daa843182c581541f9d0a42f41299182987730ec10d540da2a642c41298e7a8efb012c2bb877c9c7339f420c8e888ba738e42e9540ba9321a02654d40b19522bdc1b68b40995332a41b98ae8a81728446548a06a803146428e8b98a7ff0a0c15753f192da27444cc942d13814fbe5cc8b4906d62d829f6c6f92b16207a7ecc6bf1fb214aa9f5cacd15362b2c54981cf154919ce37a861f0ce52d165a28b1aa79f18fc6ef42c384e20b0c1b053cd9bb2133a99bc27d25aa2c0a940cddf241d38763818c47988e17bc2e092809c2b4cdc70a83ff1c394cde20c84011d514c8e9e793cc813f027c13d4d75a64635d499b848ca7d312d40968c1aa51f4a3c25d53e3ad82515a9ebc27f2096038a9e7c76507fe43129e6c765278f4f5c77853b98cb22c4a669c70319fe52646238cd30a76006a9dac3332c8d4ece084810103e9358e6b181f6a75b1c1c62353a58e061af209ac60902694e8605083eea73f2f6c11e40b7816202dc014538987f23a629b1c69103ed4d3e37086bc873b562c1ce4f13a3563c4c20c91909e1f102c2098f0ea69b087411d84eb940213aa9a3c80f271a3682644cc89101d4cfe2b38c34a677070c0e2803b1e714cb63678502a63711ec426530f86c60644360835ea6170e346ed802903ea04bc1865301911a19e2628c53d18a14bce53e851313c14bc628e89e09d570094755520d82d64832974c5611abf19846af52e5871607d2971c01b0d714b5e2528d1aa59b097409684b6a59315541ea4c35849a30d2921c3d1005140de81583ff206d3aae75589b49e233c442039242a58f3f6429852b5a1a2396c1268ffca51f13d425b528180365732935d3b10481497e0e789a2a4b715a42b290e2a49f3b8cac152078206481a919c20111c9350e32f830895f72bec6a150e7a88e209a7e8cfd11631309e32f830c966f0c5459b432386460cb456e49d5841253124c6cc27131a0cb44ea498da1ce2632907c5ad0ac1483623484cc88e75434239934e8d6f1adc297520b93125c2c565520781fa09740404965ac8625940a18982a4034aac2d651f58cc63faa8a0c099087d449655d90ed9312136c5654d698de21c5425b49f193e249e21cac38b03ee0e546b450158dbe40523cfd55f0dd61e7a873c317130940562d6865e9fa3273409e8a289f7f04ac3604f5f8d3a57fa769c5710cfd3b2e2c385609a6b170469a4b93827a2e4a760d3430481382657b861f16ed37766ee86c083c307840f9810a9c0f56549a04deb8de24b4248cc709123137966e1875f0335377618182f904c1373646d80e29b93010cb564dc3820e03fc0fa4db9871e) (ReplayFast.packedGroup 6 0x38a27ad56103160c9408481010142001c1c6943b26f252cc2a884b7097604b423f84f315e6523a192c34907120d14ab08b550316042408080a1000e50ec01e9379162e4f942a884b7097604b427a847f09ee13cc51b93b30a7a141c6ed826b068a50ec10fd1812d9a0a74905418b864a3b4c0c583250142001c5aa8a4b1896087c525968f25de2e84464960b05522b7a5d0ca4b278e2b7cb0093f329560aa47d48f99093a247a525c455126e136c3ae418b864a3b4ca59818a920b0fc4780418b864a02845aa8905031612ec25b84652d1e550a482c0a116aa062c0508b5522d6001c01e8f3d0dce21fa422c32b14951e0e69e8d41080e10647dd4325908a1e0c192930701422d5401e9379162e02242a895cd18de4bdc4824a7597422e52422c32522d602840038659007a21fa3c1d4b32ac212dc19284bb2b9a5304983916b0142001c5aa87830e12592c6b4847f2482114c27b843f03be00f44564783aac24c1c8b580a1000e2d54416833f28764904a76432596aa0d140508007043f50ec0c5cd3929ce4602050c21f0046005c0c581592b22087c050916b0cfe2bcc192418b814255841eb818b108a52cc568867f14ea35fc3c1484583160284ab083d7287652cc3c1c67f2079062e10f818b2966211410f80232ac20f5c9fc82c9090202848b593170cfe12dc25d878308ca2acc0afc15f2a852116ab0821f07ae50ec0c5d4b3004612dc25d93790aa211fc27987648143087c8b595610142008c00b81592526113c9bc854f0eca3b9c29183ec814352cc7728389043e45acab08109019a008ca3683450e1219e432a86592d0a314442280a1031611fc25b93c4a8db558410f8ee522d60f5ca1d8c1326f24f942a8903d2876008c25d8a3728d93b96a598ee4ab170c340ca84c0a78b14ac9e254a19a4e0fb2772c349067e196cab0821f07ae50ec174916b00462d5464193790aa23b94a50865b190612eca36d5e50ec93b965689353146e0b2c95489a1972a16c45cc421f934200ecab0821f0212040403e83d72b165624ac7946d07123b92a36cab30cfe56440ac8123269251b2ac8c4b11dcd563eab0821f020204244d0807d2b16562401d8ce91dc95626ac48344ab17087cab0807d134200ec0848101071a3b9612e8028934352cc4d09561043e0424080808300fa113c33f8ee52b130cfcac0c709075152862988ee69dcb554cae6838d0cb636a43b28ee707e257942aa8c7726151e0e3c18ee4a8a70b2c1ac827ea48312dc25d8f8f09e656420c4c38d1bb631ec0fa81890a5d26864d09561043e0f5c920864325ca0d140af8324a5cb50ec81e5241aac20f5c4d08ad1207a50ec6bf8a74934352cc4d05097a492182c776c12f02564b9416349a193420d14ab0821f02120404041807d096e4c5c9458b1b0f062acc014838902593ae627b847e93430e34ab0821f0212040425b812d134136d6a50866b28a52686041807d0051087e98389a10712087c01d93272b5a4a4c044820900a601442fa85f703664bbc1d486d70e120d1418684c1251a12ca10fd4b3043d312eb478642983714bc60d4a539a4e0fca012c025062a294a53ac345262e2c6c53a95250f073dc486182d92139087eab08ad11dda26841eb930708822d540328c4b13821d9401e9379262202242a8895d00a60b243c1870926924d2c0f18b95143607ec10f813d15af3dd475c84191f05087e56b8915043e2a423c1c34515be1e0c98a4c4b9dda2684ab083d7260e2d5401e93790112153c0288f8f1b6a57346254db5896e12ec1a2968f25de5c346da4eeda96655841eb943b134203b481e956107ae50ec9838b551b6b114c6da87649343560401d808900a2014c4d0930725263b4c58b833f2b9a554c37492411dcf3bb4773909721bd3bb67768415082e3bc2776d10508323bb2ac0c9a11da6268419f956107ae50ec187930716aa00f458b80892b9a2b440288c6f08a610fc6da8d61172a09fc4a18abb04c651626dacf8f096e156c1f3847e8ecb36d43b249a186920c96559931486270cac1928313134155d6541837514c555c624b849f1efd559624f84851ef952ae46082a914392a5654a82a7053a2a3a33dc7010cf53536afb8d4d29553b4e7699378aac742cc24f8f70a6c71c149b14905909a2412ab0cd9f26e9555eae784baaaab5c7c81e554f8c8e553640186f09a4f168c693490583c624145ca554585c2442a160c2c1061900ce0198037006a3ae2aa1d2ef0a5d291e5238b0aaa832c64b3f8916a6a7081c9a94a9595f20a6454a553b9b520cfaa98c30f0cfd4e8e3748d8c8faf049c3eb4b1189ae2c423a4c7090cb64e8a35bc6b7096d05fe3a4817e8b5316a42d28d2093d327a47ba552586562702a91cc250832354a6a6d5f71a9a129491253af8d924ebaa8dd60110ce0a9c56f54c792ba54029e3cadf2c020aa414e89089b6b531c9e345078d9e141c0528db4a98f0ffca6349efad520fc41f786991a4127a624490dc93af27bc4f482a713ad5456b5484f903ed531e2038ee68f07531c870910b1f021e0c85554d784da535aa89c0a304fd272626a89c8a98f092c7fc8fff1ea61e0c8044b9d800e45ac22a893710fe531a494c9291739543686090b90bb242faa36cd6128da078a494c4811252078c1538ba1939a135c5d054f5855253d25cecb9516c20a9c0f14aab9556))) (q (ReplayFast.packedGroup 6 0x11a4233878707da1584780821928691e1e2a785c11066086c3c38f00a16b15c455e821b07da41660208f00a08733fca4c87030a7617bc8208aac920b13242b88abd0436005c0208904a08318dc31f8560906709f490044c9896e13244194eabaabe174c6c88eaaa02f02f405a8f2ea02b4584201915a8ebf1d7c05f4f3da2ca458420d8efc92e7217c0af48c392e6230a791c5f302bd3c862e3944e9dcb3ae405f4ed3a29610548aa497984e215824b9c979053e25ca75cc09904e616b2189c14f1dd1057e189815e9bab09cc0144d75aab623d26b4c6a524e9357e58d84db133126b64d69165267245720cdc01f0335290623284c72941057e0af8a409a830ff48794d3d89d64e7a681c3d100c521164228f990942459a318c6311ab133be9e08560906712dc25d84c70f2917ae9df88270bd620ca65ec1f703fe199a0cdc01d03362f6a5d2c65f060d2b5620e95c0934700c403849918ad215b48c4497f806200dc71249778cfe3ab498b93191cb1211624e849f1f510e0e0368201070518c61ed9279226918ae3dc866b1a050c8619089a2863f2e945da43198c62150c31543178406216a012d181149233bc012897f062e25da012c32d0049057e422815e86270c4c18f89950632264218fc32f063e2b52266d26f226a132c2668583202d08ee6778239271a08ec0b793b098df04bc1b14c51930e0b2a625c2c925160c02609d495251635ca5d3c449122d2d6e1b6837916b52e2e50d8b6106d22d225c1cae906d62c72424c40d232d1d9e3b3946915e1198e24491c5080e3c820b3c375173103769158167093603722c7c6630b1d10465a0836f16f10ad642482b508212db622497469283250446784d9128d2d96abe893288272e0c69c44118822478c2098f229277110c49d48ad9766256c2238b8a807700ec0dc81b311592d7e5a4938b172126e626b8ba6936726cc4dc84d509b227024dcc9b909ae2d924d9cb6d1366136c5af4ba188862c125cec0232b1607d24c5c3c9286255e225ac1e520850a4e25d8eb9096d020e367850880fb020c25a898b0206560403e8ed3096901f625a833f0cb6262c04180fd020601f4149803901664c2a525c5d91f05262e04180390112262c25a870926964b3a4c5c4b51da6020c8b58039017e022425a8053260e0a4c58b827d2aa6518c19f865b14960c3221dd0cb21fa429482c811321f50a4e25a80830072015404481032b02020c01c80550112040c07e8e8b096a10ec3df829288770cfc02a80830072022474594ad020603f409680b3020a0bec63d952d07b210ec9c6429384fa0a4a2fbc6e7202912d62fb8345096a2bcc4c54b558a9a4d724c5c4b5010604146cf8ab3010612d408285f7068a515a25ac5f7068a020c01c916b096a218e97780be896b218c4c58083007212d479e95d1105912d6041803910c6262c044805100aa014c41394990969262e04180390112015402885f1105a22ce13e828e90c72acc0418039011217dc1a290bf21624b3c85980830072022402a8ffb00ae42d4674819d10c63dc4ab180372ace1ecc3de87110e8e487c85d928b213a0b5494145f7810622cc003931d0bed22ce1c68083007217dc082807d020603f4059898b25823a2c6ed86d70db204b463d930b2a5a22cc4a683d893170d2455994568bef262c0418039011245ac6ed93070bee4b3a54acf7321aa0b6484f45f780a208249a585f70dae57a4525c2cb0aa24de24c5c0830072022402a916b1bb64c1c1a48dd5060a3cbc16586df259e020c13e9462853300dc9b0418b997a062c4c58299136d28ce014898782564102494cd5f0d19218e01c81b1036e22b225ad5ed130d123e10288ea81433dcc86290d50fe6427a041c0830141042612e815881075584247870901da020c08495892c75020e2478083260e4d2c94940a1aac2123c1c48083096a0404084886325de5584041848f071212d403e81090202097401d80a1000e2d54ac4943b125200a4525821e94070dbc52c492985f622c225ac48f010600ec8b59307264e0224949805300a20824977934b0bee0d1436b869528f9123e041803b0142001c5aa84b5091e056409193491251123e25a9561091e0424080808300fa280c33f84b1299e4cec4314a03891e01f4ab084b5021204045aa80a1010600eca60833f11620bec49f84f58b9e39c225ac0a116aa546c2478b550142020c0039561089e4de42a784b517424834949948f07da4b6c36f92b6896b4de42a68ab3069202840038b55260a50ecb669181054e5bdc2c68b76891f2d540508083007656b44168f3d0dce173c5ce448d9aea1234253848e892b196c33c418b854e280a041d4b309ea12d404195610316042408080a116aa19fcaa995cd067e0e243848679092a195432c8e711a8e21340f18a75053a2aea27ac4b50106062c050800716aa304ca1d8928896b12d41a2818b16aa02840418af32a3512d604180a1000e4b92041d4b30105057e4bb831112f1020e0af867f010655840c581092b02057a192ca95146506262d481d28107028419f815f0cb62d54ab0818b02120404041807d2c4e062449f85cf1dd106261c68023025a062425a415f864a55840c580a1000e2d5422784f526f252cc2a6854f096e12ec982815f15e62e86b528887291d057e050800708ca0fb40af948e949709ac9b245078e3a) (q (ReplayFast.packedGroup 6 0x55f47c282db21a955f616e82df1ee52b3eb928ace93f327e41998966aaf742c486182e11ee14ca64c382c492b314744ac4899aa72054a0bfc6ff073e22643d481d502fd10de1e585cd086d46b648d8b1f05562bf287bd32914de31b405f4ab585562ad2543c24d1ea51f068d4866b235908e689a87c10471204e87e86a721ed018e9e0881303b6079c0ca82f900c64c2a4afd23b005123ee47d895f150d3e361168f8caac708b477455619dd20902aadc4511581550e8638ffd219a4a8c84f54ffa1a219ac86a4341871a0d029e2c0191bce155ca7f44a7894e4f12a96d3352a81546e22983d8a9db04f450d54e987160b12367c6cf2455539e042948729bb09ac88d531d8dae4c72a67d20b1a720a8cb664823904606faa63c25f00f952b6a9c8f46a85b127454e4087810e01f29cac38b2859260ea148b14918f266c46382a3130511fe259948f08fd411e481939522351a5e44983630d2e0b22757ceaf048e411a49dc93b172926e678d930a91a3136c4dc44d589aa2342318c1b70c61228614788a1052125662898bac924324844ac54ab940e373a85bd0b7058d037e02d80dea9434b346f2548fae1212ea423c8472a0951f64ac8921122d446e50b828e9f1b0a347744b5ba00643e41268e6294633e347d891ad05b2446a505cb5b14620dbc505546182c22b72724c24904a639227c8d4611efd24ae7c882d71fd524864ad8921039e24aa51bd2cd146d51b600b821aa8d30aa4a7454619c5a03a47635457976220eaa1bc4bb0966109609492e086ab23f41aa8424978f155cab48bc6a49f569c92795a496172bdc1558b18862705441894939961624e457854359c1212eaa18c0b5017a00a2a14c03f24fe56c4092835c967f49fc507d723024604946e149eb93d60a845788b3f06da283a9f1d6d3176545e65ed82fb22f1237eb6493e311f60aa446f541f931201b451c5401808653f43cb53ff8086501a7c6d3ff1f1a0b8489f53ff85aa0b5c7ee53c78ece2c54308848ca78b128c7d54fb99f7212948cc53b18a4e0712390c72128e14e2eab592e102460c329b2c241067608f2613cabd184e0d0a689c28f03ce07b468948b583ce077c0df42c1916a0b02892c8672c020a84892536187be10bc1ed524f829e05449275075a71a0f6a811d0cf20463a448c99075181246c23cbc29112060a3c37386e1142e049c3cb45cf8b9e4d7650b8a6ea3b3476481e5349a38e05646ed812706190b06481828f03da0b0450b533ba7b6359c1f949a98dae561a21fc9a906ce0dd44d74239a71a08e42bf8059087d4ce689a957926812db65b6893d0886255a99ac8ad0c3e518206dc95b08922eca06bc0d701b54c9e15f9330a2db1b642c348958402225264acc9522d94c7694984ce80f301e41625319837206cc0fa51d9901e4bdc93751c7802e537260fc3cd085e109c60f507fa87a4944309946286b707d41ad8c509707376c18649298dc224a25abc01f29fd2796896907f23b21e048e348598a32145c4f2485590aa21625a5d5fd16ce0d9c5a54411970610441ba836716ad486e5b0931d06ce4f845a452138dae4c620b3c16716c14796937903c97072e0c57b4611a7b62434308485990b24794242921a8c230d7c1ae86112c3146d68da8fb2a4134824909849123a14c765b0837314354c6636f86e71ac54bde97b890ca60b5c7c22952f7a7b64a3227fc13109fd146e1c3851aa5cb2434a14928c90070b1c401883c940f4b945035267878640922aed2670ab9281e516836f140d4b961bc836d16ad111e51488e5088e2862949c6df0dce1bac6b14eed9dda0b224ffc9ff163e0dc45754ba7974e2c62941c4010832480a2d3c5a7254d49560dd81b510713cc624983ff08323cc2920d2551d46106c7095173948627641b48a449fc345cc99a8fe109223f0a915c80b0a11360651a8d8116354836abd8076a31f102c1fc918e9e9f19bc3388f4e9da73b4c8a85201a15e43d482f9101059e1e027c4d53924593bee8588e7b01d23bea4bcc97905be0b4c7c449799f720b44891453f8a7e25e467751c5806e00c4713519f8d1a1ae204dc01303ea026c0144b0181362c02677c53f19dd1e3e093878ea30b541413f5171a53617aa8b6c42b03e9456e24092f715c14506b0e918d0d4e46121cec6f9073943ce6b98528a197435486986a3219d42d6693929aa0b346448cf83ff23553a7e20c8e9ea087024c8a050158146531a7c3c28300d53cf61ff8e7e913f06f49cc4425913e10944704e0f9c72383a482c0e927fd20ce4828f3d106626d279ec32d064e2dda783cf3d1d573aac20b841923093aae78584151e0d35a6a3193db2b7934a697a93db274125de16b82e11f0d241658d8af706662662419c329139d1e1e1708d688bd717ac80a841522d918c60a781b1002600a22f5d165230a0ff48b8430b83fa234a012c261004a0f6c6ac938d1a524d5c3858ab3004a0f7c1ed844d271a44d42e393431ab227c477493570e061c2ca9486311a524a7c00b83db226a4d0c1858adf282e54b482c430b87b644d41818171271a010cb518e070faa13243ca8867283e25dc152940111c90096a4c955f1d560c2c8c085eb00490c2ea4c85f1089a0f6c755955f2a522b7c8c083d1079e410c3c392b90086153c41992e100524adc05a830a9067008c09194368f0f241495b90b5096e) (ReplayFast.packedGroup 6 0x9fa23dc47b04fe554c646810d089e141ea39850688f7043413f847b089e141a23dc27f042a0d0c08695d72b4e096422783db258e14ac38e86d7109e0c3430a847b02660b2c1e88f2aaa5f349caa84667898e16043068666a58f4b1c2954595abaa1652879d45d21e5467e21c8f1105c21e0a4fbc9f72a5d0d061c48b170681095e12b867ea2c3203ca4483d4967735cc59d922aa25b4be459d919e9c2b012c4d14e139c2a384a4f2d161232644b416789e4916709644594239a84a08e2affc69319192a1e7c08a871c4154ce82e910b215643848848f810952044aa90d66916c1540686790c507fa4322432c6b50d662192a72c06100514c2eb70930a852f153414b4d1b9a363fa2398c731028944ee16c91b89caf395c7354d1d9a3a44ec8f4856b23cd44ee2b2952083e3540489d81f129ca361c2b691b683e338ec7498e4f1d2a15dc0f8513ba276465aa90c56723d539d60898e74aa2f396c7fe804b2a013d667ac877d1f85485e90b8fc4aa03431472d8d8721a1523e8848eb3048e4122a07c6dd281d485e17091eaa2774654746901b0efa41c24d1c9a30062548223fc55b08fd424e90b9093242a44ec08991a8a74313ec9d05283a506101c8e4547b962a3c428ccc52f08fd439eb13905b8dae1b7c9ee84b10d713fe6a8b883a9e233c44a3d4f499ebe3c947a684151e913d7e7af91e7082e488a7afc41b08324782787d1b71fda0b849144ecb83d2079c4c3924897f32a5c58f82a115f92e865d08b18978f3a2caeb4bb58dc23b2a491cb871e1e0804499488f94fe16c4541478fa1ca414c850811321c51b0e7fc90072012044c7f9430b83f60c2a24ad0cf220e4414854811320b50f3e70483ce872b0e543c743cf8be22ed44479529092a12cc491928b251a523c226825f286e0f6c6b483cf0d85248eb008bb50686223c24a844d17f254a4a4c84b304be50dc12c8043101e0c345e392471246376a5dac495291e2fe4385934b25c112565fc84ad176a1f5c7af888f21ce1c1cae684950d81439e1a182f722f254cc13f821504be55ac1ed81b30372026a5dacbf9095a4664b00834324de223ca4c917904b209fc8739501176946665fc84ad1ebd45e60de97229ebf1c2c1c4844d27964f24a9494990a5e56d40ed95150a11223e447834897f317c45fc8e098e062ab42f74dd5a332446416c8faa97f35804aff844d2a52526467f8bf91baa02d405e8e09069212dcb0683429c1312ec0dd81b50a4612dc1a18ddb1c124954ab48013287538266ed9179061937565fc95ff096e12ec297946b08ca3754b008e0906924b3c2978cff089a0d0c1068d39241620e417b825f014e110494e85ef04fa1bcc7af8b152736214a6ead2cf0b8e01047744bf989762fe429194992a525804aff84b7089a0d0c1a496072c1e50ec59283cf87a20f3cb278217042a4a046ea9578ac1f113412f8bc6ac1b1f54115928d21cd581e38e827e97f35804aff84b7097614bcaf2946b08ca2fe2b02c24d22152fe61a183491a721d9421c932f042a2fe4a2795eaabff57fcb01caad0bc557feb0093cb096e12ec29784652c064f2c96795ff0bc6086494e82170111580e44584b7279612ec29784652bca34e490587650536460410b95fe9e1f2e1c4da44098812438a424cf0f10912f1e1ed95691ab22f1cb2c5601a9321d629c4d3891d4521264248f189caf392c72d8e6d0226395a6dec16d1b7957fe9e585e30d6e377a7e6d083011a3c9a757cfcd2329390e75782530492390a75cceb904e609fa7e6d1e9225e420408991e69d3310541ff8fcc9c273a8c74c84071c2557f60118469279935fea1d8d7ea9d308aca1946c1a9d21b026aac8db0a0532f66aa82948e2b1c5465e55f79c1a093476755f5a1b6127c7bd55eb853e482a4adc8e50a3a256aaf4c03f02b12ca618a8b28abc3570cb9155d986de0dd45a055d380460b0c13d473f8bbe1cfa8b6c6d722d91bd637a86aaab9f16141ed54578ad2515aae5c375159955d6aba8a48ab930a6c55752f1a5e22a0aae2ce93048e40924acc959145a144451346b78d6e14c26dad3172af62c6a5dacdcf1a72482c5da829f10a52ed66da932316ee0dd45da55c3829e11e24fcc9f91635570654b829f15f956e60bd89c0ab23471ca5c93cca95f2c2428b8b1c9f1306f47c4443d9e6e1a0204ec09d087929165218a4d06d629124afc2bd12bd1436286851717592c8621f836f06ea0c54590477d848e1df20a4c1e90291515e01894568fc309243f0424b84965642a56d2cf295935a638e8d689a531c74694536387124d8a9a9c0bb26a54fc60ab93f09bbb1b5c6ee47c990161f226f2c1071bc911ce2a88472987752bc61d477d8bb61df20a4c1db029140ce04c903287330dd41cc43b7875e0eda971c70125c556de2db85b90ff5568ead18260a5d3119c97449bb874a26ec1d155b38266185450b55af9e72070aad6c151029e00a2637c2c918de0b1a4c6c98d2c160a8c464559785920b1c09792f485270f44149559384564efa6afcd5f161156463368bca942f285cac7ced914dd562e151892688f308745008478847f2f6c11f5517aa2e1eca949c6d72525216642c91f4ab13538c130557da4f2373a98ed3cd1bb24c72abdd57d2af525e64bc96c6a30f0b2416182c6a307461c335918282b7010c0ad5587a162430c16b909caafb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x445c85791490bb61cf46c883a30fe20e940ee86d70612582a39ecb2b1df217b488b912304fa010452b94992a524c7c39e835f162a02d48ef899c94af42bc8a485db0bda445c1c98af905b6295c7ca4b2b801245222f6d133229217b452bcd330012102c20a8ef9227e44b48a145eda246451c8998ff91f2a531c73c91491a66295c94f8737017642bc12985db0bd9295e8a4856d1ff2531c73c8a5704b2403c85785db00d609f4141906494af0104b7d827d0a9e42bc12985db082a0ffc8a19139013232d499d929b017e2cac2918cb90376295c9e48a729ff345240048ef89d6b13cca1249f582f2127c4fa4149a57a014400a8149036e14f2724c25f0e6d16762cf859d211d357e7248eb498b7167c2ce9086906f294c011883696bf09641a44b31a21239ac7fc90ea8f47440c7338ff921d111de65c83f2874f316c5988d5f017a02d41d393b908ee149c35a94030f461b9c3758c408f474ee4a01847327e911de9ee887f279a490c2388469280645c21d3cd5f0176316c59883a7252e1b5c37393dd2542142c29381b5037a11dc81e8d61112218e432b853f269e4b9c4d68a7507c21bfc926839f0f5a1e8c5af534fa52e4f74293903d1abe02ec9a78cd308a54d3e94b86d70dce316c9ee8527207a18e46af86df1e6e2cc49508477037a224405d80a7074e4fc42208d61089a50d453a8065269e250a94bcd5f016a02ec0538b31074e2c4c81e8d390a4e503c2f5917508824a5c22694352d9a0194429934f85564df46e2529788a614ec1f84d5f96623c1c598934e98b72cc4ad086bf252e156433d903d1abe316c9a780bd016a06f49e6928b12f225de4bb96cb1f51316e62d903ca86b0f6c21383de96630e9c5988b22a7e309f42d653a78d1e4e9a598cb31074e20ca9c7c9c1271e517ca32538f96360ccc578534f9e023286650827e8f431da43d053479db25b62993c0872da94c065c18342a59b248c07b52c990fe2e1eafe9242873f2e1c1cf48c5918a23f22acc6d70ab13f063198be898830a5c2b88c409f771afc35e82970ae21a3274cd6411d323f042018fba9e370d0c78d8348a58f078439b524fa49e1cdc9808348a49f0e34a5e834296af15442a68b571bcd1b8e1d986e2879f4a7c1e7480fa952203a2f3c5e70f5a1cec3ec95df01ed04369c7807d021902c6021820b0712493c12e815901620ae2927c0430416033406780d11dc630ac09483a90e120d149a39180822301f408851d981fe0f7a896c1bd167d31ce07f81491b8502c603e820b016256041a241c38712521432181c28163053c0a8820b07123b8c0858149016231ca626c3070c16158261bc59f04cd25ce4b98ab296b32d646268c36907f15ec41f5107a3aa470c20191d09dbb105476e50f38db24d3a873d29f11e9375e6eb88fca19b04b43bd4ef383ee0be441e4e4785b2563243ec1fd10f9132626483da9b9354cc8684cfb87fe43d4851811320ad2d06723948e9677571412982491c75087e94f821e8e6f1cdc1ef4a3780e61cac6ff47378e6e070c19d81f101765b5401395a72bae03340698b41042e09fc0e6871d00863724a5c90f3167609ec294868f191926a623289588e6f07c40e18b3f04b209fcab5901525c2055caa990e70e6e50da30bc6d70c2d1bf6ad6903c83871bf408686fd2bae569c0f8825904fe010c10b8a3702ae471ca5c9407040e070c0139015167614a49f289a9225928de92792e12ad633ec9f2905b146d33ee13f924f257a575c67d901504160ea436a873701c533ee1a19489101e548267ad10d1de610648724b418db65b5406695ac946f4e2c1a149b98bee0c3237ecce703e202ec59f457d954a0a845a043dda9c60f72149c3d1052510ce2be843288f7017c0b9437185ea3bb2149cdd92dc107c623d825906e20a4c10594810082090c13e83df27ca07c405980bb0dfa50d46e18dd929550a4e14983de9257033c06992c92aa11e3625d8c671bb228da149c47b04fa02ec14983710f1a2c5437ed3db01761bf23c6c47b04fa0dc412c824303e3041c07f848101c24b34745804503e10a4e23d80b306e20104149878d224e0d0a149c47b04fa02cc1b88aad020e03fc020825925ea1a4c9988191191a3774745834313724c9c149478d8d7e149c290810701fe376ca50437188f6096412190cd041652049f280e1017609f4298878d06e23ab488190df1cce401492d953486e303849f280bb0a621e34811820b07521b5449589c106e20d8c0c88e8b008a346c67a8cfb1c59346ea768b0886e3281c4fd8ae706e22c32495d29f1a9a123468d861125ee176c50e892b13fd1e36298929f0f1a47d4a5793f12bf257c47f150cd88f6433435f825901c202ec13e93c7204622ac8fa50cd88f6433405d8530a19b11ec13e80bb04b24b1c38091d906853f6e35388dd221929de88286a5220d1ade86690d3218e434400890d488f711ec25d86b708f609fc7ed87648d6f11ec12c8217042a09fc7ed84b7249e1adc9f28a77250d3f6eaab94248d6f12dc927960d0d6e51ac8bb8fdaac1b2ab47388fdba53e467caea8fda8347068c79355d59c2605e43c153e3a7c62de241fc283009e20faad2c56b0aca442aa90c44f2cad3d9e33296a499eb33d47144f598aee08a267acf671eb23f1223dd5a72b4a11ea283d521172911eeaeb95a708f6082c9f28cf50a0e) (ReplayFast.packedGroup 6 0x240c2ab86090dd60fd423c81491027114c43446f3847e09f4a0c935108f200fc12d940702ae57a4a5c8435037a06c41d3812311b65404379899d0c86143486146f3a6a20f6c53d93408b97172c9d346eb9016142443b850488f308fc13e8149158250649a8803f08f25c8c0de81b1016a3be41d391ad0d2a52e40f788db07720e4c594843e8d2b06dc0de803f2b864f7c88d41ef816a06dc0d881bd03d200fc0f7447982922b0434a9723007e52ec13e9351037a06c405a88db0bd608fc13e9419133a11e498895ef052111e611f8261047e09f4a0c899d007e52ec9a884790602568a34ac6a1047e09f40a48ac128324d4410b803f0f2e08b434a8983037a06c405a907f1df2570c7fc94b916420e4c46d932d15de24e45728af50a2e0f8c8444695a8324d44b9181bd1ff2242c22989f68a1b413c860909d216642ec2488112847f4dcc0a4827d2df6154411f92512e4606f477c86bf0d160cfc0af8ff911f610eeac38f4b15d908fe11f843b2e4609f401f80b52696376c36b86d5061a518c34a443b84fa5bec2a6823f087603b49b9814903d200fc9179723037a06c40db80b52b864d2c9b88bdb273e52e436a8c2326a22ebc5b6850d0dd60ee2286c4531732143490446eb88a6224c03e88130dd6145c90446eb88a6424c5238ea504a6280a21dd2ef074a26ecab586d72ce908fe21d86eb156608fc0f4803f2e4606f40d881b7016a570c0f7c109297207ba11fc6eb156610ec03e9373029209f405385d30de61b9c1488ac1047e396486190c1217e42cc35289a68de7405c9c546eb88761ade9b9867e887710ecaf0843b0692196c03e81e9007e4e2c05a863107b510ee1a4865b2df615349b9814904fa07a401f940702ae57a4a5c950f269206f40918f3326a2215449d84530eba10ea1cad0ab22124174089910a85c7561c16782dd0bd908fe72d90b121a2435412a866d150a299c47c92350dfe4e6c6f98a3d26a229b20a4d723016a06dc0d8839505c607a401f949923be052403e96fb004a153411f414985c600fc1ca9723016a52648ef86b7036e06c40de8d9104fa07a44ce814908f204a40f7825c829317c40f4929504c205242fa8123089a20e235bcced072b5264171803f2e4602d49e583952b862e0c1a184319a6a528a1cad3cb036e06c4a4c95290be207a401f95e90212543c09183950e0e1e240fb843110710e561a1834904b24d22171c3952a52049c13e81e9007e4b84a0381bd016a41fc31893cb28c63c84171959d251a54a49d284110d6d0e56093827d007e4b8405a907f08f2527a171d4992a520c3c09382b104fa07a401f813725c2501c0de80b520fe18c4a3193a51afe0b2c34a85570aa20cec06583950de6373c20882e30f161ea4491839b10a5115e9ee90f308ad1aee5098ab511c11aa69708343024626e20f7c5eb22ea10ac46d41e98d5233fc0f481ef0dd60e3c1c486bb145e133ca5e96a48e7f0bac44446bb83d2343ca1680a7044209f435d8ce519d633140898d0a8d7707a468746a9814e088467f81e9071e0e2413e86a915821b7437286bb0716343c6728aa91a011aa613e80a7044233fc0f4838d0712038439f86a9061e52dc4ce46a98dba1b9435d838b0d52343c6728aa9998a33ac16b86a729c11aa654e8a010d5234ac68a8cc71812348c12f8bdc8d532a7437286dd0d762fe455486a70d52380a5fcca01199635b469b8c091a46097c5f24aa9871e0e245548ce105ae2fe2554ca0107160e3c141834d15511cfe54e8cff03d21cfa5fdc34d15191cfe5008d0104fa335c14180e1071a0e246f68ab917f601f4082825f1ba2352ca5b873e83d31bbc36e85ef03d22c5c13e8087071a492c500838b071e33f48118d151a9e354c664932519d1408e36e838d0dd60e24a774cfd871a0e3c1c48d371bae33aa0f4c27d1402087437281e9071200fc67e80e1017652eca6f940f0a0a260c4ac902299fb280410e937304c2090c13e838d2496083c1c4803f201e34146728cc51a1615dc2b2859f29760d0c67e86690766180ca0e500f94020e2c1c6838f071223fc47e900f050633746638cdb0bb60acc5a1829f29e5403e1c68389071e23fc500890105662f746968d2b0aca176c035490187160e3c1c48aa712022a827fcd14122ae4544351915481cf093407394709feb2e0c18680b92bad3e5658c929f122d0c7658d8ae3063a2bf20adc38b03b6079c0c6815a9ed31074953411181a20442789c51115053be60c6907f06b939e639b83488347068c7e24a33aa0e028c5194e5197e64bd24efce5113be2762728c13d2d0521264248f129a671b5c17c86c0992308240a895ad016a56ba41ad3911069315ea068251049e3a4a52bd213099518be52b908b0c5e3fd4070905720f600c42b48c350bb642325dfc4a9177d18be62b8f6920f618bc845856904b241a4121803101c234cc2408c91077534ce0ab80bb04fd315e317905704b241a40bb907315e62ee61c982db132918be839827f0c5e010483d80bb2962423c0ab8f6909522ee2317c48120f642342b680bb17723da49b9956b211e418c35285fd05ae18bc41587bb27a52ee6846804118ae2ee48318b572df5315e82b906915e6093c1c98c569773046c16a907b0ada2b6c84786a50bfa212c3174b2b8cfe2ee252bc0871ca11cf66ff904529a517b68a391330bda)) (q (ReplayFast.packedGroup 6 0x15b46df819d036a06ec8d1849f008209f4845859f1236481417086a5022627d493a91371d4e47ec09988790a7a096c014824307ae40e404590f1107e47b248dd1a3127247ec255891a9273127c08e89231d4e2c5c8b782db0531248e0bc886a9237127c48d8b271d4d246e58b95b922dd18be8e488f723ee10548ff88dd1f9e127c47b91f7020a3a9c8e4841523fe23747e780e10ada51340bc87b30f7a38544d187690e5a40e40058045009a01dc8f682430b0a08f4140827d2a8e18ba489d28d226d23e60f4920688e7156c239411182224db2286c3b30a1923760f4912c91b715a4a95489388163b720f9c1f32a5d1b9600c95fc8a03155c280435b8dca0d6a444c6e71a6521f619d807c832b0654a23487383b63b2a42ac1b703d22e8a426cbd1184d05fe153817e8ff30e345ce47efa7ae0ad23e9c6e71bb918c601f863082cf486c0b3474b87164c3a097c12f28a514062a8850086b7184c1ad455d83d22cfa1e1c55d0785108e79495a687c703240c283e310fa1d2c3e987ef08461b243fc409d87e602741f647fb8e6e0cfa3cbc0d129b51bce0688ee08d9f18f433f45f9a5be57bc2d645f596ae4de222ccfc71fe2116420c8ecc88b317e47f88f851fde176c3678fc70ada1164647806504a617d420583ff082a3f747e98feb0de60eeca2b87b51ec2201c12c952b14e63f24a1a95571ba64e32379c481109a11f665a84f30ab60f1423e91a102591b3e7e380310bf11aa601885db29d62b5434a45f98bf238ca2facfef08b23ea433f867102fa274a22ccff10bea11647e997371fe111667f8929f0be209f47b6859f0422010404c80bf1fde15942fc8e331f0a094ca4c85d5191e3f1c1d68031082a3fac0da81bb0d523f24a9586950aea2014406841d0ff61c443dd83ef29a60eec27984591fc91aa604c842700260fbc95384f30aaa4f3492b46958ad2094c93995088bf33e1403e824304b63d847f88fef0aee15942ed8593100a1da493087e11eda09f42facecd08323f1a03cd28b216e356c03c405dab82246a02cc21d14024b3c02c805d18cd16762b385970b2654ac33690128a67005c04c86ce8a1b084ca8e448fa6820c1a245c3a326be0e9223cd4e324d510ee8658fdb14ed0fd620a8d40875f097c977436986462cda199c8a10637096497742d3a13e435416990b0829345e401f814903d25c8c0d881b7016a4f7c31885f507b5056e19b92ef2b6a55ac19b8a9f23bd052611f806304fa07a40ab95e92a1e06c40db92ef0246097412c825f1142052206cd6491729018e11f81e902b6097c03180d902ae57a4a8781b1036e048c12e8149a6c220e206cc063047e056c12c8217029209f445993512802240c14895dd03da03643048557113e43cc3218a7b07aa546a031c23f02b6096410b814904fa00fc0318ac111664d44a0082c112060a44aee869503ce12c49258635253237f43544063847e056c12f82590486018c7359109200e12042bb925b21c620ec0f7c7b321221ed2031c1ef047e056c12c827d00c60c6c1b481bd22061054870431b82b609f418d81ee80c707bc11f815b04fa018c18dc3432e463be4ad4841080c7097c12c8217048609f40f4803f05d20cec1b481bd016a56b4318804500c6083c2bb8229075e49947338e5f082a0c6c19940639bb6120480283f500c62e0c361905b184d0fd62ad8fe707e6100c80043af83d209f41b480b5007e18c417485650902083c2bb94710ec649943dd883b0666018c2fc861517fe0c6c3fe859f20a90da69c5905b13050cce240827d03d200fc05a8b830dae1b9c82d8deb0f1d0c6e1d783bd04fa00fc2b2956b016a018c2fc855b0c2a3f9c30587fd07e6316c008859c80c70bdc17c959b00c62ed4a3141ef847e056c12f825904fa3ff472d81ef2ad60c6c174907e86374344240831a83df08fc0ad825f1cb6096484f81ef068643447fe848105d20c6ea3887630f7620ec86241efa1a208fc12c8ffd0aee434c13e90510cd207bc86a85fd2e4612040f4803f037a02d431890cf218e55bc1d78b73104907bea6f836882b75c8c0f78533016a056c1fa8479029209f401f80a7074e10ecace833306362a345758911091e2bb218dc31b1e950cce57e8a8f15f2244c4ca820111d50c6e1b5899f06660c6c58d8ae31bb630b221dc53302b609f421d41ef847e056c29980b5036e06c40de847903d214341d3803f297606f4a0381ef266e0b3c5a590a92142122c853443b90ba10ec99b4533837a11e48698369a19e1054862415b87ea11e40a480a702b642c486990d506d2427c1699723037a1afc86788dd12362c7c57e8a9708921bfc9cd4369847e085c13e803f0a660da4093823f007e50f416588bf0dd702d4ada415b807e056ca03815b08765684ab5443b824e08fc01f843b287a0b2c58a80b5117d10ee11f821704fa00fc1b4d56b036202d483f95c3278253520adc27d02b62174a14415b84fa08fc23c815b03d20da421d8b15037a06c40db80b50a1b570c9ef85f504c110ee171905b2b421afc4398a2f2926532c900436988f20b8c21d8ae715e20dac1b48b0d13f606f435f443b88f210ec58a81bd1fbd10ee7c486be82b7413c86090c3213a1a94089848102b610ec35f8a2f0a19056e0ad835c87eb09f41fa86952e450fd6379827d007e08fc10b87972bba11449a8911b024a) (q (ReplayFast.packedGroup 6 0x189a08cd4f729a102be35986b509d5023e99785e280e7191478e8d2080e3012c544866b00e1002e8f3919700e6002c05781190346518c36a9353011e010487194b124a654a490b88ca811f21748418f271f9a241c03e833f1d460ba417a808f2061046608c81a3834602bc7e28073232e0b5490b9131039352c400c84c083470aec751807323ce438c1298a48823301cc03e80af1f8a002c039919723ce3a8c0e481a30696259c4b182d5242e093489894b125aa0464818434b815e3f140bc8ea2839302bc7e28ea3232e01cc8f3804121c652c4129921703910516b7d827e815f002c8418073232e479c95c93730a9a153cb1b8145015e55ac898834d06960d7c36f86d529b10d2e8cb91e7148619ac58d955325c62c5442b899326de24440368ea2815f051403992b92c6e4dcc0059083232e02bc898885d069a0d2c0de827e8697465c8f186bf0d4e2bb2057c073001602ba0a2c073257258dc005919705ae44c4057c00f04fd023e0ce834b005a51c43b187610f8e1ccc3b680af25a603ac8e58d6923aa107421395092381003e11f80bb2ad5002e039919723ce09f479382bb1d46002c95c963721c6094c07490e7001e0b5c8988b57028a40c2007c8ed01620c94134802722e5002e039827d232e068c7e28f2705763a8c016808f2396479c0bc90e304a603a4007800b05aa485c24d8b892262478c099877a857701cc03e408f80e6023c03e8ea2811f01cc13e90e31e4e023c8cb91e700ca00b412980e90a1a4ae49b985632c6e0514335903105762d5c8e09131271a1c6c16b828b04d20bf44768b1b250e320c522450d9e4e00b47e281a302f2483405740738e52420c395825f1d461434017813704b240c40258243232e09f479381a300e61c9c39780af011e472c398d4350e391ca612f8ea30a1a479c12c90310096438c12187288e5714348f382592062097c751804b21c6090c0748f2704fa420c394d1cd2605143612f8ea321c63f1428680e101d20524793450d9f8a010c39494bb23ba097c12c903104861434793814901761574673450d9d46479c2bb804b014e5a3413f87230a1a498492582e92891143689891e71d46012cb46872324c256ac140802d0a1a023c8e5943514bd1ca67e2825f1d46096481890e304862a748f391eb1c92052479380e9028b012c335968d00e31cac3c7400f93b2338c476400b801e01c4005800d0e6202ba007c7290e4e1d0c397800f0289212e26694a4906f12a42b78d5686fb1a941be47a181d202ba3c7c24d17951e369a892a68f03109c953437d869a0df23b7c3cf08a51dae0dd809909e632d423e83c50ab61e32392c6a524410df61be8e468e37096489a47138aee1c4a2fac209037d15e6089813b239510863c790c48113021c04443b19d2e3a343f98e6e86f74ad4a8b42bb809a28da133c6a71fd1089e27985b5106d039e7808e1302ee1e0a019c52f0a5621ec31d8c8c80233dd42a7849d1f06039c41587bb27a654641ff8e21006610542058f791efe3dec65a83d71efa00447bb40e7844e3dd424e85631f0619ac30c8f730d4a0c64313957b0a8e17ec07342279eea12742b1866b1ede532416b8f7281cf3df49458bd505d23d4c07394c71c41088e03e8e208423096c03e41398d1a1af208cc0191bcd045e33b870c81df06f45078b3481cb039461b406f80de099c20183ff23c101be133840707f20ffc79291d300de23747e1406f84ce0ffc2038f2507f2474c8ca813904fa4204037916305b603bc2b881170d420464897878123b607c630484ab0c8d04662b880410c165a8c10d92df0bf257bc3f88f372abe4384637941b11f9045e8b1827d210201048708393022e0d2c1a6912f0982008ca9c8863074e2bf208bd2d30f420dea077c26707fe101c79283f923a6465409c806f22c60b6c8f491630cfe532a072c34b251901be8ca827d2102010454e806f1d422c5c12f91e922d604ec28a912f036a06ec2fa853d21c240bc01483d712a604cc8df876f23b61f1c90f406f861e09f48408091042201046cb8d93076200bc0bc81f115b652c48178243009643844a982830ede1dac2ff871b24ca01bc08b81190236089c11180e501de07642bc945083e3465413e908123d204ec89790e10e4a476c5ea928b205e0ba4025824712a60a0c931822282770b8408d85fd057504e61ff84071e4a0fe48e980410762038408280ff1d424384017827d016602ec8408211012207c42108adb296240bc14782430096254c141876f0bfe1c6c03781390276279a210d0e1232a458c5798177177107c687081051d4200bc07f8107232a01048f486a505c210840f8916315e6326a0f8c04101fe041c54e812d005246548f482e1020a3a8409b81f1094205e4757821b25ee2d5c444899f25164f94b138dbc884347a48408211026e465454e8fe123b63abc08e927b130e209421080288e4b0474170884b24f5099e13392831e6918be35a853084cf23dc8fb91c9082a47fc3178879239223747e780370ada127c1dd87b30f7a1ee43b487471032244c8fd8267234649ec49c920484cf010413e80bf2116468c878808b0b3e49ec1328267240a0a0c1b690390e4a2b6c8b74913a39215b47e78037093e0eec3d98769008209f405f908b2346022c2cf826706960d3448948798c5e472447b91f7082a47fc46e8fcf006e) (ReplayFast.packedGroup 6 0x91c02090252092086ca58827d0a9e15446af8ff702264034205903f00de1054953929b0bfe390a1c4c1e104860edc96c84e9071217ec777827d00825bec88492b52962153c2a8839500de105420592a72536440c5ad85ff88564f6c62891a1059517ee1c49109076e106496c4389876e4b6412690070bfe090c1c48a8726e60edc12692d909d209f400786c325690e261db92d909d220ec3db8815049a189c1c485fb1d9e09f480392b51fe61a94170859f20761634b4445fb876e4b6412685fa8c4f0edc12192d9049a15c4b7d95f70bf7106480344e989d2127c54344e984864dcc24e8388876f39ac7348243076e39b4a5880410c4e57da1dbce691cba18642748a87076e0104afb84191cd50ede1218e371cd23974254820f0436153c73586291c1a09f4725859f08160ffc20a8e631cc2399c65a87811cca397c2fd83b68c5339ac313c4191cb913a61218e691cba4ccc73584e90bff1064afb44e984fa003c72b43899cda581480442e584b22d5c10d415ba9c649bc9a04127a1b6043c8c89373008615c4172915d0bfe0e4c305959b2496049c957815b23a20e2483e8a1727b649648e785f103c22ac45b88283205613a418182330462470c2b0895f1a4d0e267958231071117fe894915d07260b3c2f8804315f2056c454960a8baf049c59a43fd912647e41fe92108acf078401f8149022205640ab81b704b912fea6d882c80ab3eac25f8e270bae01547db825b0bfe3af41ff85670a1a3eba2ffc4191f6d175e7b98fb71f6a176c7ab82490ada159c7b28595abb6164640285898ed249843f045679f6e106413e8ebc897f3edc2b6807b1ee63ed420c85db1d7a10541ff827d1f663ebc7b284bf1f0e3d5c02c82590a1912fe7db8f7308323af41ff8faf01320104032807b0aa6159c13084be8acf078403d8f731f6e3ed420c8ebd082a3ecc1ff8faf08163ec4020935b0132154c7cb80bf036a06ec13e85db00b214342b385890466376c649842b24a916267b98fb71f6a01ec20a8fb308323af402c83ff1f5e176ca7182411f5a15547b486948acf08ac667890a8a1b5bec2a6854f0f1a08f225fc95d004a20b2112c4a308b101ee7d58fb700f611647da8f730bb60894713825317e108960f08fb51f6e3dcc2ed807b08b23eac2b6929f007a01f412182171c92096c7cb8af31eae19b4485857705d21644402876924c21f8411283ff1eca0a047d783892a0901ee7da81e11f5603847db807b1c4e471425f8ebd017202cc13e8f731eca53ac3be83ff08163eb47ab8faf1f6253945ef8427255603fc0838dd918f501ee03d929f1f6e2c5c7cb8af31ee6176cae3407ba53e3edc33488570a1a08547b98fb50bb6159c7138b17158e01ec7cb890b0cb63cbc42f85f3004602cc06684c103ba09fc5198b7c8acf3dcc7db85db04863eac070834b1eae165c12c880d1f2e17fc0be80768a1b15c4b7d8ebd097f3edc20c8faa87bb585c46d43ad81a209a41478ed7045602e403e95a6871f03441348a6f0dc206421c6c269208d0e2e15593bc871309c413794d483cf09a41ae81e71069064613480d506c6064410a802906ff08b488d42ed867a4b1496842e381fa4762088c1e100823b8c09380fd01fe03340ef82e305da1cdc10d854d02220d0419f8e790cb63fd21a0c85725820d1436b8ff485db0b8c07f82e599ce4dca171c0d100823b8c09380cf01fa034c07f80cd03be0e8c1718261043625cc2a7955113590b8e17191df07b90b8e0f086d70dbe160c61892792d310b4e17182d2857707847248260850b171cae8422193be27040f4c963028625d208cc4bf02310786500838b071a07841428ce90576088460e8ce503d209f41758c5f198a0b44675834d15a50aee0f08a9d014e50ba142c1e10ace2a74500838d07120a140708341068653045eb866904860d2a142c28503c250bc54e4285861e07845de8a010ace15dc54e8569075a0e2c37786dd06fe0e3c1c480a703d209f41108c5f198a33941a0811b17ae342c2f78ceb009609342cf834d05aa0bb45728785151a24445758601050a08142eb86d310b5078637786dd03c2029c13e822105760d042f7900f03c21bbc36e8567057617bc1a08a0104922a741c5838d0712038405d83430cd20d2c60182e517c90aee15d81e1014e07a4110827d0dde1b741c6838f071217bc47f88fd0b12143462e82db199116265008d3705d6346215dc1e1014e07a4110827d0ace4a7c05d8589071a0e2469b8d710bb6242a0f0c38f07160784a828b59153907862ca929f03c2159c1c683890c4e242c4ce85db296e53e4500838d071e0e2466e82bb05062a6454583271309189e2ca80e103c2159c50082491992309495f8d528b2b078467f8389153a0e341c78dd72a45078654e81e1182e106466e41e183c20d0612f834083c31bbc36e85670bde28041418577153a15a41d6838b071a0e3c1c481e111fa240447f82b30b2a2f0c6018bdd2a6e48c22cac6ef0dba159c2f78a9d14022ae40748221201d159e54e8b631a0a35b4500838b071e029c0f4827d0442321466d8d2b0506159a2c4ca010a1a31746638cc905aa1cfa286ca0105060e2c1c7850d18d234542b3c2d517f51436500838d071e0e241c9862915320bac631434b809600c42b485770b290aee5008cd51a59068e40b88191022159c2fd86e30b12)))) (q (q (ReplayFast.packedGroup 6 0x28dc6518081033a06ec0da853d115e1a945328d2502663d1c1ff8cae81030ffc6578099295a03f4081807d025a020251bd7190fba209493d88ae8fcf00ec61e80410e2e06f40a4811102060ae238bccd91aca10546c4403b8076336420c8d88893314e43f3846517010f1e29c8537078d00ee01d8d9d006a01345018dfa807700ec20c8d968077013401d8035140500ee026856b0a6e1c5c5f583d7010e35f465d866b0f8a1c443f4880509ba37fc24084a10932090c01d47178e2e28dc6be4717809a28f429b866b0e2e34ec0be84e30fda1cb46a48cf08e2f19ac51e85370e2e32940388bcb18e2203402187eb09ba120424394b91b151c5e51e858500c2096411e828119e235740748716947b094c6784a37995a33c2519c537190e5c74b6e403b98e2363c01d9308941f12740264a03893a18aa500ccd10b42360a4fdcc11078118ae29b862a8a8f15bca8c92c30f6a151c93649ef890e362a4f2d519124749f465d462b8c5654622bdd0ef2b92298a026ce05009a30542bd83d7181515ee6d1857b0832314a2bdc57b1b96248c6d1457b87fe368a026cdb313ca1c44402804d198215ec7008d1113cf15940899502809b01341088c0a93cb32ec700404d8a7214dc02683c10e22201470085752ab234424c1c5390a6e5aba491cc151a2210546fa80410ada026449180bf01c2041c4c18db3084e1e049d085550f1e004c6ec83d4930700c4a758e00924730540ce81bd08b21dac4918de886b71b7c1ad8308910f057c6168ab2904701bcb09475d80de4852353cdc52cfa326233dc2052b7d01ee555875d050201ea313c30f25dd0a3e0b58e8a80f70a3c03e862701a25b544e0815714362c2409e837300f5195668d89c08847081c794810510450a3e55d8627051e0e441c78b8b01a2081c01380bb0846208a147cabb0d4e021c4c18abb01a2085c7708655051e0964443867b1ed614c48fa937b04fa46cc8c984191e29221e4c18abb01a2085c770855b051e096410a8157045a1b4c303860b0c1214c48fa8c23110e09f494d89e5196646ca443c0d1042e3b8410a95d72b4e04d47c6827e851f260c55d80d1051e279c0ab8087110e0aec13e86d328e5221e068808704c2221c45980e293cf1a9c55d49838c4e2aec4c1822b043a279a4c1c62715760e44738866d0dce27bc4c1834293df2aec068828f0c4e0e449c7827d26b1260e10b82151306516c5c149e793822cb445d8b968c4f2aec5b0820b2b02189a4ecc6f72905189e5b0808715e6082c068810b27ca070c1a286271d1604b48f244edaa1201342764139a7ba161c09c49a79dea3c1477f92a31da108de11b9488844f04f402a41e183c2089a077c1e101dd11f60f0847c8ff707843fd407383c201ca3b5c1e10ed5268e0f08a0e932b0784b14410983c204224c9c1e11cf1115e0f08456930f0784580498583c231024c1c1e11c9125d60f08c7292c7078452b473783c21cda4a9c1e11de524ee0f090cc831307840c4493983c24ca238ac1e10e29200e0f088028ebf07843af482383c2208a318c1e10c61246e0f093189227078464a491183c242d2480c1e118cd026e0f0809a91ef078469e48ed83c2290246dc1e118a100ee0f0803a833707840cd48b183c2294a449c1e1130d16a60f085a8911307846a3487b83c2349a43cc1e12a29216e0f0954c907b07844f7483983c24e8a41ac1e127d1205e0f093b28fc307846b147d383c237923e3c1e11bd51e6e0f087d28f1f07846e1478d83c236323c2c1e11a411df60f08c768edb0784458401383c2004a0ffc1e103fd1d8e0f0883c8ec3078441c44fd83c213f2378c1e10de11bb60f086ec8db7078436d467d83c219f2096c1e1025914f60f0853c8a77078429d42b983c20ae212ec1e104b907de0f081f683eb07840fa4743a896119455144a581762bcc03e80b119c5089625282248e7f050c31084588e5f0db402a472b83c22c0413d4729ab2e4cc22f3c205055616ec06485e71b891c9e76c937a8ddf0b5416b84588dc75a447ca46c7802e008c314466d802e19b2179c7a90f4a1e4c3cc86c705e51b7612c8217042a0e32369c6390c661bca361c1e1010e1fea353c0d1264d1a563cd867e8cdb008ca6e4629aac63d6a313c20b28721b641d445ff8cb2512a2fdc701249d174e19b968e89d31b9462a84ce876f006415e91de872b0784aa7438989d609821a0d6ab151d0b4e0f38b14802300447c042498be22db2123c2d3163508fe13f95050ec9004600884588347127424f84588227090c03e83890226003c20c8b40801f044c1c48243001e068c1238249047e382c25480412962357a123c1a30226003c24083890486386c02094b11abe159c2548e2e8347044c00784810712090c96e8253048e0104a588d5f0ace12a47ae41138712044c1298247205d044e1c48ea1049238f2007c3890486044c59d81a3047e386c71793731682357c13e800f1cea394a11fc3891676090c12882490ba6382c70f823f001e09f45a0929f016602ec1a085db285228220d1c1130712090c1ca82491c16010413e96fb168252c471a854f0bb60ffc20a8d5f0b3e5a2471f8e430d4a068c04c95111c810e5608983890486391470d8041168252c403784151abe09f4b7d80991c861a941708e530a9e2574141929b152e1484548411383c20e2412192dd04a6) (q (ReplayFast.packedGroup 6 0x31c41dfc03f297501466c48d9719761f0c3e6802b0e2e00146c581050a2a0efc638805101f50efe6cb8cbb0f8a1fa401d85370936137c0bd8b171a7509760158c7908fa3202077c02b08fa28bc2564005800a00ac01d825d090612246388463080610040778d8e84bb001412e87df24d20efa231c7df24d200141dfccbb1b2d097600285350a6e5af4201845d022a09741df8c70878351c462c43bf8076347c925851f2b39097601595e918e1001629c85350a6e12141df845d08b6001412e43bf8a7214dc3ef871924d21ee41df83c10a823042200c02b007634942eb8d6484bb00342a1874d0781075e27983c51275039624f8497190100ae29a802b03ae289c29c8b8509460394227846283af03942f080ad04ba10642bc802b0b4614dc31581d70802252a315c0e504ba10642d185390c5626f404393fd191518ae22784a28bc3039412e802b083214e450c8537144615e42d184018d460f242798c8b1b5e2cbc1e38dfa83af14e450c80ad127900ae2bc85a304ba039429a802b2e1e10646458daf03ae149c24f8b9083af5c3c29a8537173e142c01d86190d961b142948bad090212ac93781d70d560f1c5998bab105e272a015c6a30a4a148c20084a3089a142c072825d084e13cc20c85a304ba00ec30c802b0da21b2c3628c8b1b5e2cbc1e38b951732178440d86aa8803168c12e80e50a7214d45c28401083215e4279852317022cbc64544018a6a14e45c285a304ba0394200870f18f2148c24f8b808b47097407285a30c551c3e12e80e50802105c6dd46a384ba0394315c4010832371a2d1c5790b4600ec938825d01ca1064072825d006a378c6978dfb0806121499581028b47128c12e80e5007614dc925959d0a3e15e49389407002e168c2138da1171a10642428de28b474e841f8871d278115e612e80e50832105c6f8451f807614d429b84b1095e52549378b9e8947039412e841919b1118e0568950805b00b43d044078936014a12ecd890372039412e8d83080e367212eccbf04fd06e66be83db1b3a365c65d8711100a15d46cb803b158e279c67840fd9976260c60040e5985e15e407e8463186603946078c3d007614e4258804302ae05640dc825d085e2e02243c043297503f60728c0f01fa00ea231c0e5181e00ec23180fd892e12146218c3f0c125cbc07e8c3888c7118c38887b30f8a1c640728c0f007614d429b8043297630fc22d845d0a8600141dd44639976312222fc54125761f92201c6030242118a081c56907750396617849f185e03945e28103186631241e3c9232acd040e1eb8c3c81cb30bc29b817909be1fa43dc944d0ada313a029c53702f2117c4c1404d945e36aa01dc04d01ca00ecb778a0f0077040c072803b0b460524072803b00a60134243808199021054645403b8206039401d804d0a6a30bc6ce8d8f0d46100c6c1809901021fd428f819d030f010405f4081807630bc08181490e2202046ce80e51b1e100c6c180530a72260c6be842709762e02029c10301ca020401d804d0a6a014c6178d9d1b1e2fac35181870806360c1eb94ad1afa067428f87f50e220f1c9888ca4830f014c072862a80a7013424e818680a3014c0288854830f061c08180e509462ff4387814919011c3e0728081009a00dc1eb8dab13ca37ba251c4a3082a37ec02680371405128e0818187082a052464542a18292321a0c3c0e50b45040e07282a10206128c0c38080894700ec0438bc485430a840728081007601942518c2f18e2041c07f803f2daa0ae2315d6ef0099128e251804d093a00c4026862b082a37ba251c031009a37c4251862b1bf5061e08281868b4700ec2bccc4f082a310a150c13701ca020429c858f0976113c5c0418797fa10546024103810200ec617810517d50396040804d0a6a14dc08182a10b461c3c63884a101ca04145f581791382272c23289c681cb0134150870f18e212842d181871b3a040c020827d017e33446ae808b01321c5c2bc87d11a3e1dc407247178132025c500470f8b4628bc08145a382060a842d18c7111ba02022d1c04d054227bc6c597190fba2094b898d9c830f0a840268d9d0ad6040c29a81bd18e2357425086a505c2168c6c58187168d168e150804d020635740de8c711b3a0b840ce827d19a20df468f80bd016a02ec0da81bb01021dac0998d830052168402c80130f9632946be9269078d12b664583ff18f10a86150810301022374256853d806200dc5e444ad809a127431595190f721fa45198bc9009a127401b862b1801112e29c853709be1f943f487110f7227ea150c081020600e415081bd1346054a150c2a1009a127404083d718ea112c64342a1809a12740408103020a00e409b80370fb618ac6fd8de107fe37043b594ac820700ec0268c2f0206303c01b84a90541121e25485372e6a4f4a150c62b1891040e01d8103187e00ec02697171891040e01d82a1020630e2150c03b185212b429a84f31d6a1c3c60c861118420d345a84103807603f61ff8c4e8103013404084a118fa00ec61e80810e2e01342438a2f194502066c48717007630f466c804d01022fd401880fd0fb6328a07ecbf501fa010429a83ff04fa32bc04c84f3196a02fc95585a3253e034c9bd8ac3175233e494882a116dd03f62b5819d037a31f445782e113e9020601d8c3d0e2e013466c87e718fa) (ReplayFast.packedGroup 6 0x1e3c13f42e38c16014c17190971126236c1b882f905ee1a4c0fa87f903020d640cc84032b4e029c93f80412df64c2c19d8645081221944c588348813182c19d864527ca014c94f830f21e6142c255926f2d9a214c6e786ff27f628aa201c90f00f90b8e17180cf0c164f9413f959908061a4c138856108121c043c281ff1afe4a72204c34306920854795440384fe03343058403268e4f0ca828953080f1ad407144038f2e03441b844018c8a196c19d8256878f021c1ef43c392e225ac1948966878313ac11e42799e36161c13c8560877f2c444cc425d8226078a002c0050a35092600292ea83df00143aa41d9800a1d5a0dec00503b104e600287fe81af0f5c82140af88820922031d28d23c9014e1d3813901ae014c9b880630d6a1acc2b88b17015e09640de8be903de093e0ff83da83df556c2b041bd815e085412c813900c6035c35a93710c0a18cc37880cb0cda0972057c0d70ae2018c359813900a64dc495c96fb04fe22d405781bd069102be35a8557015e2fa425f41bd8b524b8a031c0d700c615c412c94fd2df60712031c1bd00c5014691f805118d906f68798291052a09f491f40638272093c87993d901ae014c9b88571037a09fc03181ef0e0218ec22b92a1118a15541f98e9883df4dc402980d727ba04e412790f327b220b410a825d0ae20d0c0f7864484bb182c3199300837b4dc402990f327b204e4416821501ae06f4127c0b52a26038a0f7c0d726e2014c9ee8b83037a09fc9f080632da106f613e80e3038a16aca5d8476827304e41d380d726e206f40f780bd016a09f456d93e1049e43cc9ee825d0d2234c43c2930084bb15c4b7d8243162e4a6c1f79033083a1c041a1940305d2120412e8427076b0a8487d840922090a8615090db081e437a150c40b2921097612e8b31082a1e8a12ecfff0786435a127c5250a4e1ad494d88b10cea500a0f7c139194207120dec0d70272014c0218149297609fc65c94248273014c09c81490ec904e60de80b5017a0e9c06b93710ae209f456d93e102720d0c6ed89b9251a0ed4a2d4139837a02f41d380d715b615c402987010cea311c40981391e5a1acc0fb41398e0243cc09c83cb08ad06f61d380d726e2071413f84b5276215c458b86b3037a18cc039c5a900e60f6a0dec34928b6500c1a18259038e0c320dccf751ef20ffc7c141119856477a086d3511ba5035e06b83a682034d0465e40d79c12449c029937101ae568422995550685035e67380d681fb15dc0f740ef88a6337a072c28b0ef9035e9b883a7224e0d22029c0bb00a5020622792a680a7020406b852700a6560c06880cd074e09fc021940728ba09ec2a7821b258e16a4a01405381ae149c029807d0202108a06bc087247e560a040c08719c5014e05d810c80a304440a4404d894e3ee201dcf3f0bb63d02015c7070c723f02002c02b007614dc0268051006e127c0028053010230040bc804115b6044c26f8cb70fda012ca8f408180a600140268051093e14dc6008d511a0e05e412784df1ade1fb416d87470e5a402c5444053800a0134028849f006e040c02987b302f205ec5f0802b0076010456d827d179e2f645e9858918090016026803b000a35ec58b805302f63512029c04d00a2127c01b85372afe040a002c3d7000a02045f7804d00a2127c01b803b0a6e2c5c69f817b00a50206002804d00a2127c01b853702f2014e26f87e90f720eec2b68dae80a300146be803b0ae201346c483d717d65bf46c5802b00a601446c18427255613cc6c7849b0931014e01d804d2dfa362c30481790a6e1f3c3f484df09c6120402940518b42014466840538cd21912028c27d005501360268c71009a014401581b700a50146026802b0dd60144029cd890aba00aa028c1b9005600fc01d8539037a18c4a5d81091b1636246c7842f09062e02026c05100a600ac01d84af0252013404081b724590136015803b0252496401f80050126035c014849900b6125c0264081805600ec257860925f6020401f80e5012a06c405f40e5805600ec257860925f600fc0fa84351bb10206094803f26ce06c40db80b71dc605bc0fa405398fa014401d8c8b0102142c25583ff04b90146002805118fa31d41eb8051190e01445e4853d18fe121402980e502fa31aa072c03b0a6a14dc41d87b324c21f7422e8403022a319492482e905ea0f02029c537090a137c29a85370fca1fa43ee87b908b6150c1dd405180a200ac01d814926e602cc47c40518056052405d855d07bd001601d8537000a014415080fd0e221ecc0728bf71bc2014c41d85992ae631fa072c2a101fa1c443d98051005600ec0728d7b17ea014c41d8c7d092e04a459a8d6481cb014c1df840701ca03bc02840538542014424f8053078e3002072c2a100a214f407e87110f6610042b480e5077510061508400880f0a84028853d01fa1c443d9803b090212ac1dd85690803321c60084071bdd0efe01d83bf00550a86015844b080235ec08282a088971004002803b0896328ca5f8c7c889700ac082805119761c4440285750802112c22f8c6b0ce24bb41288c6088bf0524015444b962e00ea200c051007614e429b849f078e2c5c6a8817b09be117c2254051800a00ac01d8d8b1b12365c65d87c30f9a0144255847d1b06168413e8cd080a300ec0028d8b0056363c0288beb080e))) (q (ReplayFast.packedGroup 6 0x179e3388a8086d70b847b7432f8dde2a5216bc32908b2015416b8f9286530ca488f82e10bd90ca616a913a863b2be41b58aea86230c745bf831106522cf20bfc32f02fd111634d8c0c8887110c2f3416f82de340a1a5c24d06950dfe00a837e87c711141f145fd894e25da239c65d08e514e634d853881e718ec07943b780460eda2f0c85b0ac10d76a31818d0c260d722ebd37b21ed144e043952085270054149417f840605fa1f1c51307c514ce00e85328b9b0c3c4b9403f807e25d211cd351047250ca2d1d3af19550ade5568637279d000e9cb80f503a20314061800306ae522c13282b7282516862d889d88b33021ca564581893e0412263c569098d15ee4728a29144a27b22bcc971064e2852271c4e31dcd159e34f824e89c74dd427187648a9323bc52a82ab14b515160f68da48a872e541558b608a83113c0ad83da8a7b4bbc0ab44f189e23f1425091ea8a7309c41af45378e0e114a29ad5cd0b9217340e94525a26a513c9c6451f8cb63cba28dc5a90035145e39b867e8a2b384c129882289c71c742d5891284970f7c1258f7b21b600dcafa84e321fa43e42b485712b3242e42638ac72005138e1258f7b0942436c01b83df007a43e4335810305b21ed4852880709c60b9480181131795092e1ef90f9298e42e412593730486096c80190db2aba2014930851500023d6417482eb2496429228ad4c72172092c9b9825b200643e486d955d101a1eec87d841902063bac24085668497531c87c824b21f913ae6e994b4849742e430c90db0ad2138c7bd9061010e0524775803507761ed4403824b0422400a271d0b90c322caa26fc7211075131e4049411020513060ab89b1020912fe0ab8104895b190c30e8458894f0b7416d845889472bcc3f88cf31319126e00783da893323044d882ab1439125e0378fec892b2c540d7448f933a0d0c78392ab0bd512264ce8343020903ce38080f289070f0408944799e2629f223bca830a2e29c2107c20f25fd11c6029815688d754ec1a4416982d22f1a231d341098e056a22fc1791d85117642996cd055634e222dc843137e111446a426780aa1a94133444b933616c44cf4435930216c44be43dd8bb601ba082cf991f4e0f74082897f1c4a3e9421a87b5100e117422d8f9f08323aec2b68f7117625b7c1ff8f551f3609f47ce8427179a212a1eec4191d760f7404c844a87bb112c20c8ebb00820414121897f1c4a3e9421a87b7102a1ed4403845b1f3e15b47b882610bb65b7caac85971f361514334842717be53942d992ab1bb21a845f8847113c65a8c22c410588323aec22d8f9f020a4c441ee445d9f463e6420a8fa688b73e642058fa688af19b44ae444da84e350a1eecfa71f320f5c7cd84191d763d547d28f710226176c1ee827d1ec5112e1ff8f9c886b15b41dd84811f3210641ff841508163aec7ce8fa31f3e11f444843ab8c4a116216cc5fd05b224720d4c24300fa044c21781a912324da20d4c07d27e606a41d59368885f01f483a4407861e2754203883288470c3c10a825b1e5e2672204d27907aa16042474407861e33b2201c1d328410ff635986b503ed0b8e144821d0e910a3e8718dad21b108ee2bd8c0711e906de0db8489093e3a720dbce29090a38aa08cc575023101c61268070836339f47448e392c3502f6aeb816f051d015e67680bd04be015c1ed40bd80ae018e03e83da80c355c424d8f74801f4a7c0318061089a0f5c02b80a704fa010405f809326aa025c00780bd29620f3c56f40bda53e09f4a948041017e02541b18099293254e410b80bd03622c5438593c9066e023ca558be903ba133c9ce87950c1225647f182c5092906c694f8217008202fc04c809529324f6455690f30a76170c6ef86092082329a05ec0bd0213434c86283ff219102f6a94929f265e0ee49ec85310a5e1dbc284846b25a1025e12c938c80c7018402b93cb016a02f413e834306925264029952904b22e0cb519463079e018a030c44d07ae0094ae793410212005c0498097013202d4a9482e326aa49e4937823b0c2a0182084d29f030e11341eb80252686573c9a09431205a02f44f894992a52133c23c913508e611c46e9827d00c3085c9404057a53e015c01f8899089a1c1c02b803f036e06c4009806103da10c40844061a53e4d5c3b040578862015c00f8707237a528c33c85c1225615c40b58b3880af015ca18844d00ae15243ac802b0e6a0f54aaf870706b20f5c9ab80a7266e1304583800f0a62018419e8b1507710186298897b14923a640a08a7080af4a7c383805f00b6015c03092cf2796240401283d12c02549c33a835900564cdc06e93ef07710dc62b88be886b321ec3c042f988a2535217bc3fd220d0b8e94f92cf0482171ca9c9560857b2ad4b9040738ae2182c17181db03ba01cc34982cb072e008c3cb93c305ee01cc3058693058e4a349f28053253e072419d926f2d9a32a44fb4279827a0dcc02a4073810e0f7c17181dd03b64f9494f860b102e0d641b8827900e60d0c91e82f90f2e07dc2d2842d07b501ce1ac82e303b6077440b860b0c7601ca13cd3e50e021b6436b82e303b6077440b81df04f24f943808215069109e61a182bd247a182ca78827904e20f4c2b0437186b20b8c0ed81dd0f1e182c16582c7072e008c17c8797268e541420381f686b30b8c0ed81dd05ef) (q (ReplayFast.packedGroup 6 0x15e68338edb083241ba2afced120321064808454b82820eaa278c4810a7a163c240968f25de14c226ac1a323ae12847de44d39006034c49c445b9baa1bbc2f682e11f1508860ab822087875a3c5e8432d872658aa149c9f907860cb42bc40b789aa235a02fc631016e0a4c02f80131202421218acbd1157a0c52223c4d709b6253a1dbc6d72e0504feb4b813f028227f21cfd01f204e0ffc80d439d8c822c543038360870f010c15c4357972a23444e489ce86a7550422388ad08f2116a18acba513390c2e279877b00460fba17bc0530a550b8e0a692ab1091099674d81771f79089e2de86fb0bd1088e255847c834b114c9d0878e82cf114c17b4163803e1204942915a82ab3a945a693888007000c02981668007270458480d916c2250c2a1816316922e649f788a5114e19a45ca889d0f5620743d388290f4a1e643d6873b0f521f8c34486ff040a112435885b1144a17941ce8cab0c46186c36685b70b7256dc001854b0ffa1d6c39187e5100a02ac054871924d21dc4132835706a6074464f80f909a61cf40aa4167972a250c06c81631692286c5c58543015a2c245b093d50f5a1d440c18943040a069409e89c082c703645848b9512862d8437f854313820c9c1cf87a50ee6058c55d828704c6059c1118a1b02ae089a111cb95128603645b086ff0a8627045848327073e1e943b9816315760a1c13187ab103a4f845128b9882c72e5406c8b61128627045848327282a110c5c040d994ba2704185894309e2055c4e08b9514362c2409e8223020a549418a8a71165a1fdc55d80d90b7a0b8c58481571436270409e8223020a54945388315165a1fdc55d80c7070e196c5c681630eee06f40c1818516922e441db89192a4e5254b47853089e329740ab89431382286c584813d04460414a92850514e1088e09e833d14e213c403682228a33055c50e81048a0b0cf4b7f44f1835201ea256c0c7112d08866c0822108b1126e35084ac88f30de4113430b861648ca23bc15711820412233c28f254e3b9a21ec49b07bd106e384843c80c355c403090de882f15c4b7d42f796da0bda06ec15701b9103e15181c087eb566443e854d15890a3e2af83f5051d03ae075840f044103ae53f840f00fa105c42c929f0c2a14c47eb88f51c5a03ac763441790b24a7c02b85311f2223d2207d3cb14fd10360cc906b0d3a4f6c9ce83c90e39101626d8a80876719645c342f9943e03a401d4235802a007411a8f2e857b1aec15e8a3e85d748dc553829f1259084e34687050d7103eea3e93eb054628ea027c07d01f609f4043825f04b60ebc454968f074633cc1d281db03ba1b5c36a96f106c6013c17595ed299e52ac86a404f81f6097c1d181dd074a1b5cb78825b010e09f4109804e85d745ec251824a8427084c205916684271b6438482912c16263417c40fb80fa101401e804f04be01fc12d867f25de5a3c20795b52b6203ec2f6840d0426442c86193172b4a4024880960b101215dc17583b30c0620142d78b3c881f013c202825f0cfe096c22c840d21864c5c0bd89ce881b1034b058f0d0832459a206c5db0946462a202c07d04be10140ee8a9f0cb9101603e825f07450c962bb857520690be62ec910a84a3506413582f8809f47ac20294c7231a443404381491ea200d49148251081a48641eb9475064a47cca66825b0aea20148269261098e013c21c84172aee24949138eb5213510362028087029210347a844058422413422c91eb09e200dc03e825f231a131c9144325a8ea19fc540418ba53e062c4eb813d06490fde666885083d3277c0f443e18b7a47f21cdd293263a1b94233917685cb0b9400a93c48733147435642859c5e03a476442258bfa25e20fdc2251fd107360fe80ad0b4107064b28aba832f0a14065415da65e4f620a6d059231e46941fb919681e703cc029847701e60534285818f08f1053628580f302ba2a0c23c819714c61be4aba81c10d0a1b249c292b707c246040e6814d1ae9073653188f5073257ec3d687d9029a4ddc53541c1950655d40ae819714c61be41c088f5040a0e6c0e6840f073257ec3d687a50e761f6409c864b03f60e7420d8a39276e10149e881c08837186438385c72aa607da0fdc6f903f5103e541815d08f20734aba8a630df20e0447a82051502523440f87a50272193c3268a51282e29e21cdd5751492298c0ae88f5040a35d4207814d23de52349f641cd950603cc0ae8479032e0734a9492b7230107ee20d939b03f50e663c4823a839b07340fdc789147107362df81c1829a29aa0cbca630df223d4102887110de2f044478a7f05562924aba95fb19561eac36485b70b7220741cc839d0bca186c311941c831f08240c788a30c3a07020aec47901e6142c0c781cc81e74bc428589e10a324bcc538819714c607ec4bd8a6301e623d40568d85073629fc5e087af05564e0c0e887ad0ea205721cdc691274907ee1b98a48832f142c9798691259503ce9f280f282bb2e3c0d240f392f607ec0798a81156614140cb869b02b9065e535929f15b229fc53186ff12f606640cb893107361eb43ec869b2a920f8438e96a927a24dec51c4505810e03cc540897b0d22113c34d94090a091a6e23296808cbb5bc403e462b9e462aca309d2410c250c764c7831c8c3b02ec0a445f78bee2e0a30ac0570be1184e70c8e9f1d61) (ReplayFast.packedGroup 6 0x78c31f8215004202cc13e85f727ba113c0d24021826e021c01f8021006601ccad392f9047d042e0098137017a0d2437380dd84b204dc05e8013068600fc03980870215008609b80bd00260d241a1803f00e6021c01040bd826e00fc00986390c66070c09b803f0cea1c0404380bd10f6006c06e86bd0d221a4c488918481bb1acc12740bd807e014c31d81570066017c0dc4033807e04dc0398013010e4a7c029816d0e0218ec319867502ae087c1ed803303ca07740f695d7017a4be41ac8889194e04c41dc4033826e00fc0b68087043e0f6c94f80dd085a16a413f821f253e004c09b803f02da021c1ed80dd086610b4029863b02ae01cc3c790f30a7200cc27b813100be0152098ca0913d60f745c440dd826e004c13b833f007e05b4043821f042a330c029863b0cea18e4380929f0f0a0ff434786910d2616dc3e9891101661e3c098931d077203744f58a7484ef04dc01f816d010e087c1ed867500e60cec9c6810b82160c3210fc03f02da18cc31c81370026070e36987271db20f1c19f416d807e04dc0398013010e0d0c1a4816d00430084115810b294d05b601f816d002604dc1a4834300e6021c06581e30386575cb5d41e3a8061b5c4c241c3816600fc09b8073010e09647fa416d802604dc1a48343007e01cc043816d02165aea0b6c013026e0d2401f863f0c6e1bcc1a1929f1ecd04ee009929f2d62200422080e11fa2176c09e83e0826f04dc09d816d03861b9c36f86d703c6082e227808707b6040410f41e38276004c09b81c30dce4a7c33286612bce39c449f41378276004c0b68ab32ada0e9c0b6813b00262acc05885211136113c09b41c38276004c0b68ab3074e00fc0e181e307fa3bdc05841e38276004c0b68ab32ada04ec009816d15660e9c01f81e30c7e5bec78341e994fe24c4b7a41e380264a7c0ab8519098201ec08282a703d1070e09d801302da2acc1d3803f03860ff40f1818b041612fa0f1c13b002605b4559956c838705b409d83a7007e070c0f1820b80262acc0c58105095e56d402193cd043d078e09d801302da2acc44d813b02da004c559935b2629070e94f844f2d65070631d865b02be02c20b6c03f0c7604ec589865b0cb2195c0f195e7022504ee0b68b1302da00fc2b881c1017a04ecb2d864482770704043816d042a00fc2b88261089e18dc1ed92c90de604ec06680b31a522df20e0c0870363113cad1416d807e18140b685710de505b6043816984c2113c231808707b500fe01f8013106654c401f413787da0fbc2a7946c807f00fc00980870bf6264a085c16d02d100fe556844f007e07040298013010e06bc6549393088a06c444d801302f216ba01fc1c1026e042caab81c100a6004c04385b503861cdc01f846a8387070c22792aa83874a7c7e88013089e0fb41f78277262a16bcb5885bf027a5a6a0e0c10b00a6070408295b50aba3c047838521089e0fba0e0c0530026021c4c995ff19521afc646805511ba56d427c8f108217014c00980870162264c3808fd88163055c082805f827e195201fc44f2b79004e57993e510ae082c043803f0e6e070c5aa83db25a2096410a80b10a26007400f80cf021622cc02f8857157a113c5aa8513003a0fc400f92d100264af42808c1a8027082c043885716aa144c067810b04fa2af4227801d07e20f6c009852f0332070442b929f2d9a52ac18f920b073e16c445b41c1a9560422058d44108e602ccaeb403f90ae0d14058885727ca190c01f918102e2510496840b1807e129405893e510ae021c11084c9230104ee70394e2807f215c043929f0486044c0e08481089e2bcc1a282f505f617f401f80b9048609f410d94b10a9e4a9c30a800b0c3604eca3f91b68277125c7188e551d6e3aa409d8e76892f094c0189229092e451478788368c37042472b81b9221a42b401782d5106d18560378615021233ec210461584a6176c58c845b07fe3a3c3778e7283832bcc0e085fd8226090c043928920e9119e29593630a61070605d81130486215c1a282fb007e113c105929f27ca14c4b7d827d0752153c36c92a708ce4dec74c81c1053a287205ec08701790c7e18f89d08b2b4a7c49f43d99352510a1e3d4d71ce10ede3df8e8a8727567c89e42dd8b0a0c049589364855b202c61141278bb629fa087c5db0aca1652035c0431855001e2f8824b021e049c8e9800723a615948ea4007800e0a04035915d049646441c982dd15f21fdc3f8960a800f0f64125800714fe094c74d406b84be096474d806b2055064e30e9398824f092c08791d50bfa090c8e983c7024e0e440c9825f04b23a6c815826520fa09f478f80e912ad099615685890ef1064e1e3824b22ba18540c98e9b01d23c7c0a4919104ca0b744634193a2ba0f1c125819311520e941d183b7131918561e38956824f46442fe824b078e23f48e991d50aca043c16e915d04be096474d902b024e3ef4017861504fa41f42c4859f0506204455883750b65185674d91d323aa15940878f1f01d230d2093ce9b0496043c8e983c70292049c78f92b323ae03a499f42dd85ba0b6c8eb81271f7917f61ec824b271a044c0878a7e8bd34934a8645e5962a0e341aa43e195ee3e541f08a928b7f284409e8af68b731bc458145b78d661a4c071884704fd16be94f96c28b43010ca5c42eb85d62a84ac582eb1685))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c040873707120aec05980b901a2041406e916722c64444a7d8e7c81c3021c01f86df0dae020439b83890576085c30783030f361bcca8540dd810e00fc36f86d701021cdc1c482170dce008400980dd162a14fc1af827d2b4d037601f8081010e0aec36f86d70e6e0e2405980b901a204148ab8e7b03d6443a068c03f042a085c040808705761b7c36b8737071202cc05c80210026054c09281230f1e0b0c58a93588173004c4ce86650462144a059c0870a2e020610b8033007e0084043860501ba1bcc2a08260808b196c6d340338066011405d803f0c1a1b9c36f86d7004209f49688081017a1d2cb9e835f0cca55a2040c03f0dce011413e937b0c1a020407f8107025a02cc05d80b90dbe1b5c04383890f36098410b835f1926158427f85ac810300cc01f86e70dae008400980870f8e264a019c03f0dae004c04380330cea493a019c03f0dce011405c80ff020e04b404086290cb6021c0198260810300fc022810701fe1b5c32d866901760e1c36f8013010e038419f815f020a02049a6818b1ff642cc72c834b217d020602280ff007e1b9c13e8a6e808b00fc30686e70dbe1b5c0108013010e038404080d1004e4e4c5378e71162a09b42c185610ae2085c05e865b0cb220e43fd815f02c601148a98e7b229650346c340bd8026008458a8087253e264c55980bc810300fc0438d9b022e004c0b48ab30102021c4c9803f0dce1b7c36b820b262905a604080870026045c4c98169007d045e040810b810e00fc009865b0ff619fa040c0870026008401f860d160612ac07180dd0102042c0af865b1565042e36f86d7071215c4989827e81bb19d49684081804200fc3068b0300bf12ac783403f8042017c0b6857103e2021c01f95d700be05b4ad380dd2daa033401385710102133c4ca852307de045c009854102163c02040c0210a521cd4506880b010214220b6c1170042004c94f816d0cfe1c320b6c117010e0374b6a803f2bae004c0f9816d030206644438f008333045cb324181810e00fcaeb811702da0c2406e96d503e6009c10395a700261bb49a282ee82db021c06e96d5019a00fcad395d70db6081c03581be822f05b40438013022e493a0b6c0870026045c39b86c301ba5b54066803f2b4e575c36d8995004e017c01086d507b64e348b0806b26a64a34ac284b7125654f208bc08701ba5b54066803f2b4e575c36d899500be0084009929f0ae2045c043802700424a7c1ca95ad0a4612ac1ed9353099e159c1ea413b962a0152098c9f30681037601f81310eca04c401f805f004214c400980dd010e12ac2978465089e0f6c9a081130576460427a8594826300fc227960682170c3cad1862a81bb14bc6ad947a80bf00fc071803f04fe017c0518080817b42c4a0681e88103113c1f8405f807e038c2d5827e807f03fc05d8107070e0084009803f017a017c040810b0a5e4a6c1478e9901ba17ac0bd832c81bb02ec010810b00262c5405c94b1017203745f986770176008429780ff020e0e1c043929f071e0f6c1e8842d106a16e206ec0bb004214bc07f8107070e02cc05c878f1bb220d499b40818176008402f8081021614ba040c0bd0042190c07f80bb020e0e1c2b8969480bf00fc02f80810211017e01080bb007e04dc07f8107070e015405e8013100202cc05c80a7010e4a7c098830f00be113c96483db254e4d041dc850b09563e847e880dd2de61eb43a8813b09ea15f4b588a6927c504ee07f8013253e0d2445996a4826300fc0438c57026202041dc413181fe02ec0838387017a008405980b9010e14c425583f7279a06c44bd40bd807e03fc05d8107070e02cc01080bd0262015409b813b02da017c7c781ae82db021c62b83f700aa041c07f8021253e266411282df04fa224c8dd93db1d1610d46d88938827701540108087253e55ec72d90d3216205dc22541378a5e4a6c1dc4131817600840098376821702ec00980212e7a2c5205ec0ff0176041c1c380b30172008400980870e6e1fec6ed878f017a2c540cc852f25360a3c74c818b075a079a05ec0b90166004c04387fb1bb61e3c07f80bb020e0e1c010805500be02f428589590972066427f83b8817b03fc05d8107070e015405c80b30026021c3fd8ddb0f1e060439b830f017a03762df89b4817b03fc05d8107070e01540098801014e008494f8fd12de61eb43a881ab145a27842d882a721a500fe07f80bb020e0e1c0108013010e4a7c2a7855b007e14c4a21864701ba433c8da80bd0e6e01ea06ec54f0ab6191c9e38271162902f604380551d2246d48a88177138100fe2a796fb004202f455e855b0a9e03fc01f94db0902004c05d8107070e021c07080dd06763bb429c8b1500aa0dec085817902763a4a085c0130b5d037601f9664817b156c2a780ff007e536c05e854f01fe02ec08383870042004c0a285ab04e22c5402a818b021102f601f8087057501ce2d683b90d3214ba01fc0730ab6153c2aa80ff0176041c1c380b3017200840098087253e5bec39b8ee11926079401f870d017a032c6da40bd90f615540fb84450d320d6c0cd8240807f03fc2a7855b2df63b840438737020e00fa039c55b0a9e02e408380ff00422af4b7d8adb1dc200fe0198231076d00ce0438cc28043004c09b80bd0692037401f8137017a042c0098349068601cc94f82fd05fe) (ReplayFast.packedGroup 6 0x65a07dc02101f5112e010930481df008407744478042152221ac0210af5104e010853687f70084a4d43ef8042126211dc021047502be01080ae87db00843b743e18042231202cc02100b10f1e01084ee876f008447d41498042052202ec02100b90eb601092cc873f00846eb43958042256a1c7c021159d0e26010875e870f0084490437b8042533a1bbc021169d036e01080da86bf00845d3435b80424cd21acc02111bd0d5601083548697008477243418042230a05bc021016d0cb60108a46864b00845b6431f804253d2181c021260d0bfe0108bc085e300845b242ef804223ca172c0211a710b7e0108d0c857b008448f42bb8042230215ac02110ed0a66010895684ef008449b425180421152122c0211195090601088fe847f008447e423180425c6a114c021259d088e0108ac0843f0084474420d804258c2105c0211191081e0109538817f008405f41f3804208320f8c02111a907ae010891483d3008448b41e7804223620f1c02111e1072e010892c8387008449341bf804224220d8c02111c506ae0108948834b00844a3419b804224d20ccc02111e90656010894283270084469418f8042235a0c5c02112c1061e01088e083030084473416d804223920b4c0211265059e010816682c7148c0c74139827a2882096c0b304aa004a05bc941088e02dc467411d8e0e2fa208bc2bd29860bac0a1872e821f334c0ae410b8d7e55ec21d8b0c81ff01547fe90d12162431424f8037098d03861f980e280273a340098e1108323a52009ce9500263a3c1ff8e8c8027038473d8041021602cc1ef80130132396c43180bf0bb6101cae340e181c209f472740e181c238ec07f8e950166043c72d40e187be004c12c827d1d1a038472740ff81fe044a085ce9507be015c0098e8d07fe3a3ca1a8452820f004c22940ff8486008474a8e8d01c2393c13e84191c21038674a826304fe105474883ff00b2143474740ddab9e0092068d68f2c06033c44593cb2792076ca9493d904fe4b2c2e285c30b820adc2b8851b0ac2516c3048a5f194d033e70480d10be24f649ad85c3293214ec029929f259e54a438180cf208214ac10b821517d2182404140d3aa52120a068c27d27b22ab42b88144819f43cc9ec40cd82c2194409c860105e102ce8db80cd01663c5a066c419232902ce8ca80b3236e46a42059194817b05e402a40b3802646dc20a91b100de02642b680a7016646e40c38053017a015c3218abd20f102f600991b10132227c02a80a7016646e411191af092615c402080bf033a09f401b886b0776114c3d9841d084e051405e87112336096493340bd80aa05ec8a940b39e2e46dc868801304fa41dc0a480550952010430c806f082a02648d880bf037613e4a3180b305be0ca48a980b908ae40941418abb0a460fcc1e2855b11b502ce0098099017e067402a84a90ade02cc21589011bb61fcc14c911f023a325c8d740b3833a015401b92ab09ce13cc05991ae816333b42039497074e4f2c94f806500fa01fc04280b11b9e214c81e831f01760dd42e38ee926ae19245f18baf035d02ee4298d3924160a7c05d40b180fa526404282430be2101c1eb94970baa50ec43f84cb09a2022c05a81dd03da3c04b7b8f07262a24ec05184f31a3a15e427583ed0abe02c42cd82830ea6201205dcd3910a60c7c20984ad24150226170918a81032dac24884a91fa9000600083de8077500c4c240019e7e022412d8ed50aee097c781803d0486092c78f867125da20142f880011e8200ec2c480811dbd0006044825f1e06096c12580010be200ecae3960b13a65a3c26296a319ed02261258f3f0112094c6cf8e1680033cfc00084db0cd619c47a18f03162e02ec70b937308bd02ee78f825f04b2385c79f824b28ae3b52044c24b0be200ec53f4017802e007404440b984b20b92000c0011e8602e47818b1707bd02e60008f431e3e05ec76184871e76092c24285f1056a00ec2588b94800302e4781817d1c2e3c7c24e861904223b5412582451e7e19fc2bb955d098e201400092612cba08a205cc0b9298e385a05cc06507bd02ce249811d03960a62058c5930b3a0c92043c86d0de9020613e83fb1e061fc4051851f1215011604c8192807f09a450287d480675a3c962827f03be29bc0208adb1559009e10a821704560942010c08707be004e01f86e70dbe020401380130042011405e8033272606540218153257204940919395016501160858021810200fc37386d700421f1c2b886590cae086c00a85128027020401f86e70dae008400987c70ae2196c61d4013804e55ac040803f0dce1b5c00980870066196c3fd815f0ec61b047df810527264e540c593148067009c0408033007e1b9c010801306922acc05e81052726062c05890c3216642ec25c8bbf0f661f744418b46804f020401f86df0dae021c94f820701765b5401395a7019a033c47b811301a202e40359353008a134a068c03f0dce1b5c01087c70cae034205cc081007e004c04380b9111a264a068c0872daa033c01f86e70dae00843e386590a2502e61038081010e009c01f86d70dbe02ecad388f70026173494f96d5019a00cc05c804315c24c5425b807a8173086c059c54f2d69020601f86df0dae021c040873705760e24059820701765b5401395a701a61bb433295a281670384043803f0dbe)) (q (ReplayFast.packedGroup 6 0x86e20a8e84824f3a1c72c811304c2049a0fbc5db1d0d012e024804b28ed079e2e485ac83c7005433f41c1842a18a20bfcebf0f0612142798ec482db02645d7411d842a48ec05f40d1808202fa015ce6d05c2388200cd127002b18e408e821b0f2200ac00a80d10e0209e487986bd25be2b6c00c81e304fa0a4208ec043002a03440308215003500661118060802b18cc31c811d002a293c3198639002a32741fd4015802a1acc38086e90c7207dc32b86591e6e05b400c8ec1045a495c2e540198d661e140b68261002b095c35987850c721c040fb8f370cb2005431d80530a560f9c00c884f03b64a940e04019aa4e00640bf416d8c721acc38081f71e6e19640b680150c76014c1eb81e704ae14ac13a83032a4d095e083816c83cf1acc042810702ff14ac1a583e71e2105b600a80d10c76014c0ab805513ee25ba09fc1071f9500563198639063e377c76c8c9d01a218ec0298015077e2e840b681e9027e2c645828a9303ce29240bf889515ee03b456e41e783d214142008af71646110a0b6c999002b18ec0b6837304ba358402986330c720c7c35987011952005453184010e52312c2d28d791e3a258a0b6c25d00a618ec3198639063e377c76c8c9d0d661c0400a81e7145225b45088ca902da27b4193840128b2098c39441e794fe276ca1589dd0886079a00aced904861b9c12b81130782005456d425d8c6618e418f86e70c76014c12b833d04ba27843198639063e03b476c86e70c76095c19e857f022509761b6831f01da18cc31c8ed90dce18ec12b833d0afe0974625832b02262962195cd79261a4be212ec31f01da18cc31c8ed90dce18ec12b833d0afe097218fc6b30f0a0c7c38083a4863f1acc380831d0c72036218ec053195109e631d847081b31ba40fb874b04e23cda068c63b161218ec068805304f1034606880d884f32d8450d815704f22702186c36706e60c9c4b442ef961607a2169d41f037d0afe096940c853b1e243cf429b863e0bba13bc4810935007e00f837e849b006c13b40cb8196034a07ec24d01f90396072823c82d705ac27442998ad61e1a142c2e106f9091e32f8c4c84770c942354235847e4f8c30f96a684330fbc02a404d809a46d20e1c67f262e091a0d4cf4f1a2d06968c186710cde48920c7c6070e3d05eeaf984831f01056605980130bb603a478c4145a7e622841cb89ba82233b5c15f82192b1d034e088823b27960514069815901a2006cb5180d1079e08820a2c11102b208ec2f185c1279207740ed870b2796006c1a294992a520c340a283c081a704440ac823b0bc617049e481db0e164f2c00d83452a52044c06982f50289057e1e892c9279a3154014411182220ddc14e829b05310566088815905360a8c53f8d91047505660ac90e706ed05662178112822304440df4145803a08a4b5a4111822208ec06893cb00fa507c56689ed00260de45494111947251a40df4063831e1a840ab86430a96069200dc01b00c624fc0d4837680c7006c0ac815f00a60edc11a8063038605ec0ce95cd050a09fc0a282910c3a2d5c1fa805502220ec2142c01b00c605640af8053076e08d40e184a906820fd4089423582f6057caa987d482f7018c00d815902be014c1db8417162e15c40bd81c3068209fa0e1c245063a0dbc1ba84470552070a0bdc2690289057e0ac80630036057c0bd81e30ae205141348b1706b1078e33a8db70c723b6413f878507fa09ac136869101c105ee0af827f04d2006c0ac9553191a01f41ac415f82b2018c0af841704fa5becaa995cd191a0a445ab82d282bf105c0ac801b02be22ac03d827d0082081c2e7415f884a01f49b983db02b2006cae6817b02022534380815f052105eeae6955307b6056400d943326a244d41348da906b1056603e83db07be018c19c913528660562080c6792aa6573432c810082bf09a41ac41598036041a088c17904a1018e96f867f00c618f4088870901da12aa088c67f00c618d431e8ed900fa006c128824502b20cac0af832714fe196c11a81e302225bec57d80e902f60a142ed8e3082b3006c128867f00c618f403e86b7020a05e4b7d8e0e80c7018c33f801b095a0944122807b028212e408280432976501c0ab950f02b2014c0918735185a44d4a198a7b07a912e600d84ad048a0944195832714c512b60318709254a077caf780ed128912aeaf786811b7209b479b40eb81d629fa1acc3590683129425442ef988a0662075c1e70556276a00dc7070bde57349b982ef275a1c1c2f785c10036074c3c484ad0baa03ac1a042ef8e0e17bc2e093ad03a6006ca10870728164eb438385ef0b82006c0e984ad09561e242ea80eb067e0bbc64484d714c112b63c48113271a4eb49c383da89571e241c8823a895329fc13e89f70166176c8cb8f19006a01f400980e91e2232fc38e919d083a13b2252c01304a602ca24cc3cb22d9125eb7580be89232fcc1b0411180863ba401181108907292c125447782860152145c28b1dc111ce2a181948043008411f41cf85d64f8c11f96a7039e0902235c1070495118e9a883fa88bf07b4267445d820e065c1e49042822f4d4408340218042045a022c021008902ee01080ba85d7008417544578042117222ac0210bc90d4e010835281bf008406f40038042000a229c02108ed036601080d8889f0084a9641978042) (q (ReplayFast.packedGroup 6 0xae2006c00d1cd60844803800d1cd6011c0a48ef121c600d4a6390c10062438c0238485093a43fc243910c808f011c0068e6a808f3e0c871849f1f0600dc03e94c72182096c8038031898e4422006d0e3001a05249ba87651dce00c488693d30f661c4402390ff1d6a09fa023d109001e2eec0234031801e00c493892af21fe42b4090860322120464023d0eb084e041a018c49d090a443493890fe801b3e0c0bc800d00ba064a006c07708823e0c0bc90e3093e00c405883bb00ae1ef4875872d2212003403a82430226095489a90c105d20bd495490ad082e046c77880ad10c10036871849f02f234240068047009221840ce80ad03fa3bc40ec804103ee067c0844077801e3e0c0bc90e3093e00c40f880b107761ef43dc872d0fd201dc884858d09c902c692d910880bb003c12584491399015e1de874080731bc401d80191605003e058805d001e1d94069801b111600e4058805700ba3c0202bcced001e015c05d82550bcd02ee058805d1045015e02e80b100ae384a058d4970161005eacc854f002e0fc2058c71d00ba09fa047c5810229022e06280f880bb10f402bc00f00f90116205901a8073003c1a440238c421bbc2f6400f801e0524022805d004617c40078057019e097c12d8217290e364407f80b11b6a2f4404a839c8047003c02280390046097c05880be80bb01142f8800f00ae4cbc2f7808f019e097c058811d0b3220cc24a4045887a003e00780450f121b74445949904b24a5441383430a8a4a348f2800f008a1e2412c882711164eec10b81ed109a0f3a022c00f0f12222c9d5899d008a009402e800f0502090c2ea8f01292e1c742bc808b22ca3bf407482ae811702ec02ec00f292e1d9438e929504b24c5400794970eca1c7494a822b0f12222c4ce4045801e171c02e400f801e525cb03400f801e1d92016c4032d45003e02285f107b600b4047932f01ba003c13094e30466085caca817124de11340be8444801f00b404780dd01160f3c0a58045005a023c06e808b068649bc99793d9001e168408787832baa10e4250866b1385052e022802d011e0374045834324de0f6c2f880e3084e052c43385a10b1e2aec14f819482970fb42f8408b811e0d0c937932f27b25c02016c5d5008a5264a94800f048619a438394a3275a557cae68e1d0b8a170419e837103a618242cb880d0e661fac3f785310a5254f40ce883d011600748e3929d097a052c1e384dd036e0504016817e829717543714045808a017206ec8532bd60b9202ed4a30bc6019412f805d106602ec08a405da946178c4199314808b52642f886d90b8617142e083d704be096c10b955f0162377c997804500ba57b44b193f903ba11bca62852b091d01762e185c104be00f410b85f12932557c058932f00fe54a481e827f20963644ae99323056e53c458a4045a9324e2c18393bf2e0a091c98d892f271e4c52007c2430baa0174a4b85f12932003c383878900ae10c4022825f02963d2441188790e3a07848e3815d01ba479c84c90491fda4874141815a82bb3c94764862d1e8a056e2498aba81bb10648178ea1120a4202022c33b275a1e24760400f8be201740ad800f008a09f4121825901b9056ea4b96071045043ea4b84f306160f3c2944045a92e1c74087808f02ba017495592a7008a02cc9ed8abd079e4fbc6a684f31fc1043e087814b9dde442420c90e0821f17c402e800f04be0f6a037c78515790176676821b034a017420c806f02960854a4c85f1292e09848708f5f07b64d0c6ac810f032e58d40ad816b1dd1086e02e80a7080e5bda02ed497034a01bc38e814b042a085c2f8821b033a27541d382311d0e42fc784906d00ae0524953810501662af4017918b05321a9414282e122fa444cad9805c8463101c10dd497034a01bc38e821504fe07de04c80be834b17c48c49109021e06947a68057032e023c05984070bde047458a41a5a212043c0a58eb3231203a48848407072a488c2988431011e08c20a5d4990be202c412183d72abe052c0ae808f034a07dc2cc8f4904b6085c21183152b6a57920fbc8230d06084406e41a5adee46242cc806e82974424870806f0832166477740dd80de44248f8909924061dfc82440bba92e17c4a4c955f011e4cbc7808eab27b21c7405d826107b603746ac814b1d8213ac53784f308bd02ee2f894970e3a5264aaf806501620f5c10885310a5e4a5496d80ba82fb0f5c9c6814b884e052c5ef926f268610244f88665020e10f414e817d11da13f49978ee682fb109c08385d517be49bc0b889f1097a161438196a31a3a3c1c20383d9034a184c7a48215042e519c0be94e5089a20341f587eb121a1204270414b884e2f7c93784f30e3a4aac13f412780fa009208ac025022a367c8594115804a045413e916522c60f5c8ac857520ce42cc10890110b22279a08ac02522ca0f5c8ac8efd0422045410883d722b2458c859901122ca15d44f38f011e0e201475a8711243e457a08ad0670b3e023480890b3022620fa012c0251cf901669a880d2804b3a2410d8e0f004a0ad479e40259c1e04141ff8415081639fc7428e81004a1204249847d1d05009601283ff1cfe39640fb80990082105474280590052045427c827d017e518c0ce8553002639342cf897f020a15b41dd87bd0f6e1d1c40a814b2bb216ca012c025024d) (ReplayFast.packedGroup 6 0x107c7304059801e00340108041049621a40fb840b0542431429181b501b60d7c57f85b106de01d2028c00f13a216c44e64049801e08ea015c00f2e4e07a200bc00f0445004600880d3082e008413e8041002e5bec2a6802b029212da015c133251a4a2c88d8df901aa044200bc00f005609f400880d326a2105c0a48017048a013c1fd4017801e17b422c845b044a0ca416a91bb0bb60ffc53f91a7002e1292015c011082e008413e802b0092003c0a480d326a2006c1ad81071461012600780d326a2006c58d844f26a21204023866b2125011e007810680570044015800f01a609f4b7d82450aa20512015c00f0022034c13e96fb0aa20514126861f076d00460078417004209f40208149001a0044023957b0172044c53f80510496531c015804905c23dd40dc8415009a3dfa024c05501663ff4038801280570524abd94c702924394abd80b92012442c86a96fb0aa2158c0108481005620ec26f80fd05d21a2c10382c8808f0044006802104fa01040a480471eea06e420a840b00b23dfa023c41700220034010827d0092011c872804107fe102c87a8059809a092a023c0410022003420b80470d4a01dc02c827d0042018405a8099009201742974061817e067403040778172044c5264061890242cc337831910561d140a3817700fa397202ec00f20a64364048800d0b3e139c9ed8869020e10741f287cf103249ec94690dc80b3010413e80210022105c0238049001a102c125804d07fe1c94878404d813213e40fb94630a4606ec1e2929b112624042ad8ddb059901260a484ba808f02cca7f90d5029201540108481218a00dc2a3811301722cac8584011801a105c010848104fa0524b7d84210a9e372401984b70976004465a803702061ecc3b4804721aa53fc16c909e808f1c9482f85ed2b3e43d2019ca95065e0dac2f640239bb60c12010c27d008205240118033004202d4a58800f00a6508442e8b030c86182452e8047117e012403b8d128093003c9f182eb0a0e08fc120836f0566015488c84932239011e0078b030c12508456d8d1327c60bac1f0823f06de0152010c033004615c413e8041029202fc0fb8095009a011c00c80490c8a18243038ca7001e1af496586490041011e00794211ace2c54298804700b2059a026c04103ee008c2b8827d029a01741dc4033804600cc00c80530ae2010432282970c1201342958060809b014c29980be8067008c13e804100c200cc026852d27b62c54a5888a90c850136026802300c206d4294857116061cd4304922a806700cc0a48055093e4312030c03302920182026c0330292018429484f3009901d60078b52809b55944f44033809a00cc006404d809a010402981f6809b01d4026800c80eb21a4011857104fa0104147805d801e14c4295862f0d66041c10382290106079ca938609193a1f82026c0530065012600c93f68067003c4d04023801e008c006804900a600cc4d0404984fa008c0198049009a10ec5cc404d84fa008c01985310093010435f8aad0ab207dc1148e510212119c5c5403382922b44011c00f04fa01040a4804900660174040802311520fbc057813b003e1b745f9871f06c5008e0078081029209f4024803300ba0104011801f00ae01d41f786e102762fcca2a4023801e4494278800f029214c4246804d1a9a184497b80b10bb62c640118a0a8163002c96b81fa8103003c0a4827d009200cc35f8aad0032156403a8467224901d6007805705220fbc12c822b133a041202ec05d0032003c02e8aad00ea015c14883ef271e09640824075801e2e5455d82a30329017600789c1172a017402b8abb054606c40d5847903d5017600783ef0ece015202bc8a104b226ea019c00f009209f40a480d3003601f4b7d805d0aa222849f98145006608842528057172a0cb41548a0b0dde0b7c2f640578292015c26a800f04fa045c069405d801e093403d82450c4211640a1805d001e01d450982a5030101d615482a7030d017600780ea8093003c02e801b035a014c0a480490a0e0f849f183ab047d012602e801b035a012410b805704fa05249a8801f286201d4209867f04be04041ed4075801e006c0d68053000e14a403a808108ea240c03bc25b08c501d60078472807f0d7401f93c1045e158202ec00f04fa017410b80d300fa118a02ec00f016a09f4020805d020e4d4406980cb224a0ebc977934b04120c6c19b86d50932518c36a83db286a4d841e685ad12723ce42b0867d0c2d01760078057000e05241ef81a3298e2e54977938f2499015e220805d00ae01d467392ee80eb003c02b805d115209f40a4807501962ab49a8835280eb003c2208041029201d424b835280eb015c35f855908cd015e0078057029201dc029801900ea08fcb58873f2d4d02be007823f06aa11dcb584077801e015c13e8149015e4d449f1823f0a965b0a03ac27d0082014c556820726b90176007827d01a64d4419240578292003c5ca85df0bba3c3c5844051801a11042ec92352a8a05ea024c00f0d7e0524053804900a23ab4085843b172a0c3c5b381ab0dfe19ec06080c711662aea028c00f0d7e09f4020814900ae02d4028805d07c2175c4598f6a80bb003c35f8e9908b2099c9f185d10bad015e00793c704310126024800f088211cc1da40498292163a023c8a90c861c147dd403183e6)))) (q (q (ReplayFast.packedGroup 6 0x48c092803716aa0cf40f9876d26c2373201bc487005e007c0ab804302a6048c02292bd298e00dc01f876c808b510418092d0807f4d841ea4037890e007c0ab84b100864af42b882ad2b6a00bc9b98037157a038201bc33d03e500be9b985710086007c01784b10c6e00dc77095b52ad6054c15c812525f200fc34692cb03e500fe2aa827b04fd00de0178637002a4dcc0218adb298e007c0ef81ed00b60bb4ab5834326c24582017c157003f003c9b98571003e054456d814f096218740298021005e059c1e68ce707963ce46488c1f0312491c426402f804215c400f815115b6187401786770cea18d443d85612a260f4cad6402f801e12c402992d1157a3f9c1f9801d0cda3244219870d0f8d0086a6383da803f014c32186750cee543ca638b0300224a7437840118086121c587400b800e0b8456b400799ea00160058041000a52c413e805304523944103802f000e08a410381492df615342a8823d0596044c0198a48800b002c0298005040e00ba002c00f008209f4010800b000e085c02981f7017e024c0848005003e092c192801124ed007e0a4804100a607dc10381b904523944b1c89fd05aa01748504005814e0524020827d0016001c02981f7040e08a47288109001a00147bc83ff1ee9001600f800520ae014c6548ae92d1e0cdc1a682c52145007e09e836d135500161fc819f0342014c65481e913322a4cb47833728c20012008d6c51939001e0078007001600640298207005e032c02080bf020e410c1e4837a800f003c0058053040e00bc06982170032032c020827d0452394405f809303ee0084003801f002249dc31b8213064a1f04b53402f8016008413e804126ba3bdc556401f8032014c10b801f142e5b14314401f801e032c0088637042608fcb58836d05d5001e005804104fa014c1148e51040e07dc01081490a9a155c2b98437142e034c12182cb029a003c2408325000e1d7409f80370ad20eec3d987b50ed2201c2c983dd212a0e4c8fc40118d1a483a005c059002200842408041029200fc02a80570882053404c801f0016453c2a988328017096412f80b3246a004c0058045005e03c42b28c34803f015c2208011003e339c0264057801e016400880571152088c00fc03f0022085c010827d00824d4400f8061040e285c9ae86352b9901860078021008202d4a188f39020e01dc171404d801e05240108011115200fc02a805904fa010411f96c3027a0184b588241073e02d40d7914f1da613e4026946317ce0baa030c00f002222a402c827d17da08fc32d814900aa04f4b58901704b60fda02bc03f00b2004410b802104fa01040a4805700c2009c04a800f047e08d41c781af0122455c55e929a80c3003c02a825904be0cdc160801302f25b0a02bc059002209f403980610686003c9ed805701f50186007806100b20084240803f002201cc12c825f002602cc00585b1048609f41a18391010201d4810901b07fe1aa480f8427203901d6a2b826520e101ce0078061007e016413e804100ea01cc03c85b12c1606bc769809903ee2ebc27c9463039d01e64ce915480eb003c030803f00420104048960b0b6246ac03a92ef133901d600780410042016401f80910292015413e81f700f2011c890935105a201d411f4061807e0084020808300c202441888095a5de01d2048c1af1da6148c0fb4061807e016400880210902096412f80b300c2004a041c011012209640414091801e00fc02c807327c60c440b681ae80e700fc02c801104fa010402b855325de032c04c8073026d020e01f805900220104048825f010502460078091035e128c1884091801e02644ae855327c5020e01f801300b2008424080b300c3002c2ed800f1765002e0059457204d00fe00780590022008413e804100c202d401f833311524d2c36b92c906f502060078325020e4aac0038b4d0eba515c81b403f807e104203bc52308da355201fc061016a01640088217004209f49ed885d06ba518c0c6803f27822bfc2b086e10dbe01dc04094c725bd020600783df07b60f2c0834077801e08fc0208149046a5a8c253974504b2161c1e984bb0796037c01481bb112501860078059008202fc0308b1501aa0d52030c0590022008413e88a900c201d60078041017e016413e801100ae22a406583a50daa3ae408e86d7074607740fb82170042052403a825b2de2128c4d680d7020d01d6103826107be003c08390432c72350ca714061801e015c0658041017e0254114820704b2097c19b869700c20e841c4817308ba0f7a030c00f008207dc05f8207090205243e3806106a6011c503800702aa1d744ff945708c1018600796eb2086117425b928f0e2901660078059001a0084240827d0082052403090c50212105404c81f7219e06740838523036a06ec02693510856109c94d81f50aaa376c05086ed03ae550a030c059001a004410b802104fa01040a4807503ee06e4147852f00e24f6c0308379027a0db44d7407580b200340088217004209f40ce806100e3003c58e85b1163101860078149020e01747ba82d505b60b8485090b321ca5a8c305825f0a6a0f6c19d8677058e0f2c4398cee80bb003c083800d008205242b6841500ba01847bf82db2179018603081b9020a01341678f6e80c30b5416d909d009a226a02ec00d07fe090c12f94350372) (q (ReplayFast.packedGroup 6 0x27f457481cd1639000e01e8009004a07a44cc806d1492000c57b81ad2902055c0ef8694807b002401281e9133201b4524805f15ee019401e80ed2b11019603280571636017c57b81e9152616f4015899905121dd43c9947915ba4bbcab5957c80cb07a40048025133201b49f38a4880bf26641c88003004d00d6082802502f22662001c999001207a402b8dc50f5a1f6401a8037007a0efc0bc867f077a000c0828c9909622c14a1a85ea807b00241ed403587b6015c0f483bd079200f2013caf71b9e00d41a18026806b015c0f4971f287601cc5824027963613646e781e900ae2bdc6e287a50ee6030401a802702ea017c56e9593277e508c549405f83d201a402b80c101762bdc6e287ab103a1eb43ec873b0f521e4c3d286ff070208044429479280a017c2de80c7044e40a4a2c93b7019a06f42c5859f011a047c107405f843a090c02b81e91526578ca19803d99322c12013caf7006a015c0f4803710662c8c01e87390e761eac410802700322c74b308a251525009e32d8db115ee015c0f480850d02078c58e802707162ba44fe895f247100f657b8035006e2c8c06081e9040202ec3d892ad152653a458240378012009201ac1e9149252740368126805f11942ff81e50a05009e0f48af701822272011c481006d00463c18b891e62198a004c065005e2c5c2b880770012008c240808f2806071c008903c804700d4011802f158e009c58b807700ca04540028419021a269a01ac02f162e01dc2b88009000a00d2011c02f162e01dc2b88009000a008c8bf80358c12017c322402380ca00bc58b8077022a0014785803523122b1c80c8027222a2644a598243090a4a8c1dd91690f6a0f5c40385e92bb500260178027162e00f4a59807f25be124401e802f162e15c403b8065022a008c013801529662b1c03f8009000a211c7804009800a4c5400492df014657bc148806b012200aa035d5ef05220014035810281230014159809100d74bbc20d85f9267a3aac035852e80133bd4004911481472fcc1b24027805e2c5c06b802319622b1c01e8571071a01dc00280172629008e0178b1700ee00142b8803d0046182ca598ac7080201fc01393bf014602fc98a40a3800a02d413f4023805e2c5c93c80050ae200f4108802281030cd41904077810201dc3348005005e15c458b803d29662b1c03f80a3133a5a3c9688607092219a4191925e81474efc011c305174a008c0f281ed0aaa156c13980a30149020603b8669005e2c5cb51968f106501de002802f162e00f404094b3158e01fc06b80b32d462c6c03b899d074e09fcab582931e5603fc1868b44816700bc58b94b301ae01fc563860b000a15c401e81e32bde4b7ca10827f016a32c48c3819101b245b424c80d107ae02cc12540b58be63cac095959b2c7102ce05980b5064e0bc206bc5710fe20f0a040c02f007a0204a5840a38ac20fa40238d768103020412d802f0146005441940a3805e15c458b831510be2c8a040c25b005e2c5c26287f116360da44e7407780ee009c4ce406b87ce011a027c58d05ad00be002827f010201ac027821100fa531c679867f25de13c41d183a5157636d407c81dd0dae0a8cb78802e810301ac027807d298e19fc6da80d704d2009c244899d01aa21141d380f9057a0aac433406b8422013c9ff803d298e01f42d091c7042e19fc29e81c301ae114498e903c809f001401e808b009e531c33f807d00fe0204ad8806b25de028c4198f008103022c0278211298e19fc0e18081025250fc0848cf3091602fa084c211000a267400b94332c3d020603e821700fe0844a63803d290e53c497094e704e60e9c9778ba50211013e045810f096e001410894c70cfe08940e18b1b0352013c592943f08da02fc6799433133a130c922404fa98e070c112807d00fe084401e94e729e20204b47810b009d043e045803d0fae01f403f94f12c7104361eb933c82174c5c334810b098a03ba045c00504fd012e025808a81b70f240234073877a1a9a022c0432b2100de06d845904ee01140398036813b103c15d40398b620032017c20b08a50086029802f0b3200841ef402f802a1ad4359802f0a42544ca0184fb0ae200e4322860b0ba25ad2017d425002a0274a018527005e09fa04ec09d0c7e0bda04ec0210d661ad417b8637208207fc04e4099a84a0432017c099005d003e00783408217003c11a4109801e073a083c00f06ad040e00782ea8203003c22b40fd801e115207dc00f06a503e60078b948007003c00140f1801e29fa077c00f01f503ae00785e0809f003c02740e1801e112a06fc00f01dd0376007843481b7003c50e40d7801e449206ac00f07dd0346007839e819f003c44740c5801e4f8a060c00f05dd02fe007837a8177003c1af40b5801e37da059c00f174101ee007807a8163003c17f40af801e0cc2050c00f0499025600782508127003c2164091801e0902041c00f0a0d0206007823e80f3003cb664077801e5a9a03ac00f2c1101ce0078b9a80c3003c0e5405d801e273202dc00f033501660078b7a80af003c58c404d801e2dd2022c00f163d01060078ac8807f003c4db4037801e2eda010c053006e008413f4037808207da010c0210d6a50942908038805f034413f4021801e10a4083401f829200840179373090e010ca63801f02ae4af4ada81530962) (ReplayFast.packedGroup 6 0xd60438046804b00d4012409981320092024c049004900f601e8024813b0a0404e40d38502034a068c28b0049033e0e08024819b0a0407740cb850203aa064c39b0049025e1408096818f3b6401240c585024f0a061c6c70049030636e8024817f0a0439540bd8cda009204fc281013d02ee14095d2816f0a0476040b59a260092059c281018902c614080be815f4b9401240ad92ba0092055c451004902a6a19802481270a0404940a78502032a041c2810105029614083c6802f0a0400b40a38fee0092048c8b90049023e7748024811b3b840124087a6a20092042c29500490206958802480ff08b40124077845e0092039c26d004901ae135802480d30a340124067850209ea032c0390209017e32280190c8d01769b0804680b719fc03584af24de495a028d435008d01364d980b70556041a009c00907bd0036089800180a201344f08a5d009a01444f0805b000225ec540840514e201740068a5900be4bbc03e934b0db2000ca1c836f062602f4009405f89b2561453c405d809a014434589e0801b4fcc069800c80b700045414059a7e60092028c001150603c437b85b1009a06644408025039a4fcc52c404d816225ec01f8203000203c407980cf150655d414d85a2800325ec001800100a600fc07886ff01e6278446680ad033100060298003016225ec1068019000a27848c08adf027a009c079819914fa02b40c283e30002069c53580e10e9e08e439c802501a63652025c95500490036067800c8083064c0638041258a014c04581f904c6017422482a3050e1ddc39d80f7015a25b2020c05d03260a8c028800c807305e401b402580822aec0128aaf007228e445490ec808300945578059008200e451c898911522b2c001804b066e2a6c02692c5159a187c02d8d6b02c60ac456185b1280a1a1c288808680b700945578059007228e402683a90dae4b1456680031152022c137898913da11e495e804324161b94014404d804a2abc02c804b011609c41d0804d134a1a4c02f404d804a2abc10489ed03ba00e451c805911522b2c4c48003159a2e4c561840d2415012e0128aaf00b22624001808b04de4bbcb4783a3074a27b456681db0daa11e41b08043257a30aa012c0250722005a012c0251312010456581bf00b627b49da83170f5a1cec3d487930406112403380ab015201340348a9b00960192034c025131206fc02093b5088601cc55b404d80060dd40264067804a26240df8041276a110c55b844900b627b41c883170f5a1cec3d4800301ea0eb40348067018601cc1a18065074e572a039c02513122b2cb8f970a80cb0e44012898910ea2b2c4188793276a000c01c834315360e9c327816511762b34389867280b700944c493b500820c5c3d6873b0ea2080c001839106e604f40df8449015a4dac1d6404d80a62b32012c019159a00940018041037e0aac102837527021e9c41486b11585009601c8a3900b6000c0df820500320104026852313122b34012832706ea16c455f915506762a6c60986531549013602081bf0556081400c839102624e043d5881d159a013406e405b93122aec02081bf003200e451c8003064e050426b8dc50f521e9c3c58829159a2afc1ba862505ce143c1588ac31ae62a9402d82b31535016e19d959480b3262402c8acd00b2016c552803914722b2c2e98a9b00a6000c04582b313da098ca02836d0f3a0d4202dc03914721e4456640598d4200e451c805904124bbca40805a80b301644f6405b807228e419b93ea80b32a9402081cd037d00e602c8019159a090c069803900810166565805904860b4a02cc66904860164905971f01020d1401b4059808226240df8383156d013637b84490b621474032403f807e00645bc8073009900fe01f8a6316ee01640b489b507062d7202ccb7714c605a455989b500da136401b8b692e3e0d1a01fc05900b6298c057803f00da0d2401b4073803600e2038c225000501ae2fc81d280cb0e64410884126fd017e8208b17049d015e0048260809341040e48236807b18fc31b8ee0805700ac045403584d2022a017c8a9003500ae10a94f0804f1a4429092ca804b1964a2584650e8600bc92396670b4d000e001830f004e0094b478b1c804b009c01289fd00ae07a4a2281cd15264fcc57440278006009c00c8832804f0304038800c804b189c001c003004e029c0048057017607a402382f90495000e0138025000607a405689fd00a60964038943300560032013c057017600f4013808b006a011c38e83dd049500d6045826303d2266410080570176012401a8a93018e4ea201ac025006a000a024c003004a00d4015402793fa000c0128027066e2b7419e8b1b1332015c05d81e9001a00ac9f98ae90306012401a8b04809305841c2864f0df6080420e85bb0192011c12481ef069e46aa01ec003004a266402b81e9040202ec0298b1d11d62a4c01a8047000a000201ac2592865009e0128057017607a457b80c10dfe37140138035152600f433d81d103aa0324582943326a25054a74821d04c62ba456e82f3063a01c201ec02703d201c4056805313f900d60f4805715ee37143d6873b017651649db82632b75009e060800c804b001402b81e914920aa40048025160a50d43b2402583d2015c154841d0091000e00480351332000c0138057007a07a497793f32d1e))) (q (ReplayFast.packedGroup 6 0xd1495c811305f615349a1898701c90016004800f000a22a40018005001e1adc0768709003e0cf4aa98001257a1e3408940058006003c005800700ae5a3c02182172ad64b8495e81572b6a049400283db0b0a552c2049279117a50d496887c923310016001800b001e001c97081292b6a055c95e956b042e0014021968f00ae01dc1ef800d157a12c498e925701c5003610b803501a2185c1d2400b8006003c00f800702ae56d40058705002e269400886b88017001c12c82170006010c0a98129024a55ac0ab801f0116339c25983db202a0fb429783cb2455001e00180430002054c0898129099a001400983db17be01e417282a90ec9000e0048007001a001c007968f0016085c10a800301161fc41d183a516aa2af4b5192d103b6077436a86d91a860d8409a80cf2ac200740334003801e002c0018015008200642538ccc8033003c00a8041000e019200ac003000e55ec00787f1000a028c00a84a70416056403a4015801e028c02c8003000e55ec3f880052d1e04141c38efb05c21aba005c007001e5a3c00587f107460e945aa8abd03ba1b5c016830924ba52c2005c003000e55ec00082bf001600dc08282530111002e253812c800f0054007800700a600142fa953f0389001e00a800f0016000c00380d3067a029c12c82170032190c382803a8033034c19e80190e0a1ae4494903c8033034c19e8019013a0a8c01140078006002c00a800f00420cdc19e8005042e001ca0181c70c860a5c02f8705258a032c30481dd229a40f2003c01b000d0086005800100fa044c97e83da80170054007800b0006022c017802504b2085c0138705258a3eec02581db155a031c0108609194d009e00780150016000c045802504b202a419b802f000a002402c864301f600641c3804705f10096017800900b200041a28113094a0bd403480250e0a00ec37782d70bda094c1708e22804b190c505804f0031008e22c821f00c6062a00cc02301f1002e007801500320cdc19e80030012096410b8215017a002c962801b03b607740ef805f026a00a40b7903c801700640078015067a000c0028643000f001c00580e100a900660078009003200c41ed4019801e005400180190e0a00041a2808b1f76044c17a82fd00d20ff40194019802a000c3218007146a044c05c8032802b003c0018005002a4d2c0298a5d120e08242fa86d70daa1b6404584b52642006405f855b00de04bc01980d3042a4b240584019801e00540458163284a0014104946f096a4d2c36c8009019e000428a84e2802b0014004800f002a009c045801900825094aea401b8e0a26945568763006500660078015258a0774045802700320014001805900e6005c1a280490132467a00bc259002d00560028009001e0f6c018801b012e044c0008337042e00545aa8abd0c82181c04580bb004a02c41e8802b01990056007800907b600c4001801b012e044c00082172d2a085419b84b72516199c045803301620054139815e80630cf419c80010e36044a00dc00f00120f6c00280030036096419b8217042a02f405480ab019200c45aa80df012100c605e80ab0192003c02c8009000a12dc9468033070e01e4a5581588037003c004805907b6001400083450226006c55e8571267255e4a1a94ab1e21006e00780090002044c001834505ea016401982d7094a282c377866b0bd9005e96281df007a2ab40254015814e4ba40584011818a022a007c00f0022010c00a800d03c619fc96f93432976005c6cc87350602002400292572a7a038a00bc00f0022005433f86350d9e00349a195ef00860024a5883db0b0a074c00b8039016e56b4139805a802f030c04683b30101005600881490036005c00a808719cd006e00a800901b900560078011003e5734021800100fa006c19f811307b60bec9a1852502520b74018891b02923b9a008c00500ba005c01f800f0006013400a80510ae22c0c304818f00ba006c10a8009001a01fc39a95ef07be023c023808b058650d40084051800a00fc007800907be017400d804d0c6a1b3c0239361286a023407380a4809b003c33f803f8006003c028805d003600240028259042a00fc33b8015284228345818ce707b618243788093018202f405a80ad0023035c0088b4a807f003c02e801b04b20144001801b042a085c00295cd003200fc026405d8012001401240518026003c00483db00a2022c0c483cb008d0146007805100360964002833b000612dc945808b202a467a028c00500120142026c0d501fa015201fc8b5010a020c052854b016500e61ef805d0061003e419800e804b01441ef400f81b2005c01c804301b2003c01282172972471c0458073263a0132012c0a1012a136c03d400f81de002401b80d90006009400780ef001a022c034806b0072010c06c821701d6033a006c057001900e607780d9020a00fc01c80a4807f0364077810501d203541d3864300e202bc0328ae11381003e000803f012a003c153806d06ce0182074c08b01de03640018005004a01cc004803700ca064c04a89cf1df603a402b8077087e41040d440ef81b2005c06c834916be0d0c060880f020103ae00b810100e611a498e40e1938a187c4cb86210271036606c800500120d2406ec05119cd0366002931481af1cc4788405180a21d92043c2590152011a007c00f0115) (q (ReplayFast.packedGroup 1 0x1b5c02291c72a1e1bf2000c00f000600141048a5d0086022c000833726961b6400f814f02c6033c67383db01b6053c23d809b036611fc04f40018002) (ReplayFast.packedGroup 0 0x9001e00149778003000a003c0008a5d2696)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36931 : (runProg 6 (evenMask 217) (s36931,get4 s36931 0) p36931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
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
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h48 h76 h82 h86 h88 h90 h94 h98 h100 h102 h108 h112 h116 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s36931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R Z7312 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R Z5114 u90 90),(R Z7813 u118 118),(R u15 Z763 15)⟩,⟨(R u38 Z1931 38),(R Z6019 u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2930 49),(R Z6707 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z179,(R Z4392 u90 90),(R (R Z7450 u98 98) u116 116),Z179⟩,⟨Z1129,(R (R Z5308 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2136,Z6155,Z2136,Z2136⟩,⟨(R (R Z3122 u108 108) u116 116),Z6822,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z386,Z4801,(R Z7556 u88 88),Z386⟩,⟨Z1381,(R Z5560 u90 90),Z1381,Z1381⟩,⟨Z2342,(R Z6386 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3291 127),Z6974,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z618,(R Z4936 u76 76),Z7677,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5819 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6538 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3557,(R (R Z7092 u88 88) u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3831,(R Z7346 u94 94),(R u65 Z27 65)⟩,⟨Z935,Z5177,(R Z7842 u118 118),Z935⟩,⟨Z1990,Z6051,Z1990,Z1990⟩,⟨Z2981,(R Z6734 u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4636 u48 48) u112 112),(R (R Z7491 u88 88) u98 98),(R u65 Z238 65)⟩,⟨Z1191,Z5443,Z1191,Z1191⟩,⟨(R u44 Z2152 44),(R Z6252 u94 94),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3177,(R (R Z6845 u98 98) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4834 u48 48) u112 112),(R (R Z7586 u94 94) u118 118),(R u1 Z426 1)⟩,⟨Z1403,Z5587,Z1403,Z1403⟩,⟨Z2380,(R Z6412 u98 98),Z2380,Z2380⟩,⟨Z3328,(R Z6995 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z683,(R Z4980 u76 76),(R Z7708 u94 94),Z683⟩,⟨Z1651,(R (R Z5857 u48 48) u112 112),Z1651,Z1651⟩,⟨(R u49 Z2719 49),(R Z6566 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3598,Z7112,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3878,(R Z7381 u118 118),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z969 u81 81),(R Z5222 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2030,Z6080,Z2030,Z2030⟩,⟨(R Z3013 u90 90),Z6773,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z300,(R Z4733 u76 76),(R (R Z7510 u88 88) u118 118),Z300⟩,⟨Z1277,Z5496,Z1277,Z1277⟩,⟨Z2203,Z6291,Z2203,Z2203⟩,⟨(R (R Z3229 u94 94) u118 118),Z6893,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z475,Z4883,Z7622,Z475⟩,⟨(R Z1442 u90 90),(R (R Z5659 u48 48) u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2509 49),Z6460,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3413,(R Z7020 u118 118),Z3413,Z3413⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5038 u48 48) u76 76) u112 112),(R (R Z7739 u98 98) u118 118),(R Z720 u94 94)⟩,⟨(R Z1787 u36 36),(R Z5947 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2834 127),(R Z6619 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3644,(R Z7133 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4108 u48 48) u76 76) u112 112),(R Z7413 u98 98),(R u65 Z130 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5262,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2108,(R Z6115 u88 88),Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R Z6798 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z353,Z4757,(R (R (R Z7528 u88 88) u98 98) u116 116),Z353⟩,⟨Z1307,(R Z5519 u90 90),Z1307,Z1307⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6346,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3254 127),(R Z6943 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4903,(R Z7648 u98 98),(R u15 Z518 15)⟩,⟨(R Z1496 u94 94),(R (R Z5734 u48 48) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6500 u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3501,Z7067,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5069 u48 48) u112 112),(R (R Z7763 u98 98) u116 116),(R u79 Z745 79)⟩,⟨Z1871,Z5983,Z1871,Z1871⟩,⟨Z2880,(R Z6663 u116 116),Z2880,Z2880⟩,⟨Z3703,(R Z7160 u116 116),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3795,(R Z7319 u88 88),(R u1 Z7 1)⟩,⟨(R u79 Z787 79),Z5135,Z7819,(R u79 Z787 79)⟩,⟨(R u38 Z1935 38),Z6026,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2946 113),Z6713,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4419 u90 90),Z7464,(R Z188 u76 76)⟩,⟨Z1154,Z5312,Z1154,Z1154⟩,⟨(R u44 Z2140 44),(R Z6162 u118 118),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3128 63),(R Z6827 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z397,(R (R Z4809 u48 48) u112 112),(R (R (R Z7564 u88 88) u116 116) u118 118),Z397⟩,⟨Z1390,(R (R (R Z5568 u48 48) u90 90) u112 112),Z1390,Z1390⟩,⟨Z2347,(R (R Z6393 u88 88) u118 118),Z2347,Z2347⟩,⟨(R u127 Z3297 127),(R Z6979 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4962 u48 48) u76 76) u112 112),(R (R Z7685 u116 116) u118 118),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5833 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2656,(R Z6543 u98 98),Z2656,Z2656⟩,⟨Z3564,(R Z7096 u94 94),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3847,(R Z7354 u98 98),(R (R u65 Z34 65) u81 81)⟩,⟨Z941,(R (R Z5187 u48 48) u112 112),(R (R Z7852 u116 116) u118 118),Z941⟩,⟨Z2006,(R Z6059 u94 94),Z2006,Z2006⟩,⟨Z2987,(R Z6738 u98 98),Z2987,Z2987⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4660 u48 48) u112 112),(R Z7497 u88 88),(R u38 Z251 38)⟩,⟨Z1201,Z5453,Z1201,Z1201⟩,⟨Z2156,Z6260,Z2156,Z2156⟩,⟨Z3197,(R Z6861 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z441 65),Z4842,(R Z7590 u98 98),(R u65 Z441 65)⟩,⟨Z1407,Z5607,Z1407,Z1407⟩,⟨(R (R Z2395 u102 102) u112 112),Z6436,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3355,(R Z7000 u98 98),Z3355,Z3355⟩⟩,⟨⟨Z694,(R Z4991 u76 76),(R (R Z7715 u94 94) u116 116),Z694⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5863 u48 48) u112 112),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2744 113),Z6580,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3616,Z7117,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R (R Z7395 u116 116) u118 118),(R u1 Z90 1)⟩,⟨Z977,(R (R (R Z5231 u48 48) u90 90) u112 112),Z977,Z977⟩,⟨(R u38 Z2046 38),(R Z6091 u116 116),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z3017 u90 90),Z6778,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4738 u76 76),(R (R Z7514 u88 88) u94 94),(R u15 Z309 15)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5503 u48 48) u112 112),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2230,Z6302,Z2230,Z2230⟩,⟨(R u63 Z3238 63),(R Z6898 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z483,Z4888,(R Z7632 u118 118),Z483⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5689 u48 48) u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2518 49),Z6472,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3434,(R Z7031 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z726 15),(R Z5044 u76 76),(R (R Z7745 u98 98) u116 116),(R u15 Z726 15)⟩,⟨(R u100 Z1796 100),Z5959,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2846 127),(R Z6624 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3651,Z7144,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z152,Z4148,Z7426,Z152⟩,⟨(R u86 Z1051 86),Z5267,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2113,Z6122,Z2113,Z2113⟩,⟨Z3071,(R (R Z6803 u88 88) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z365,Z4767,(R Z7535 u88 88),Z365⟩,⟨Z1341,(R (R (R Z5528 u48 48) u90 90) u112 112),Z1341,Z1341⟩,⟨Z2300,(R Z6354 u88 88),Z2300,Z2300⟩,⟨(R u127 Z3258 127),(R Z6951 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4909 u76 76),(R Z7658 u118 118),(R u79 Z550 79)⟩,⟨Z1503,(R (R Z5739 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2544 49),(R Z6512 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,Z7074,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z749 79),Z5091,(R (R Z7767 u98 98) u116 116),(R u79 Z749 79)⟩,⟨Z1913,(R Z5990 u98 98),Z1913,Z1913⟩,⟨Z2884,Z6671,Z2884,Z2884⟩,⟨Z3729,(R Z7168 u118 118),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3810,(R Z7333 u98 98),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5144 u48 48) u112 112),(R Z7828 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1939 38),Z6032,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2955 113),(R Z6720 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4448,Z7470,(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),(R Z5424 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2144,Z6168,Z2144,Z2144⟩,⟨(R u127 Z3153 127),(R Z6835 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4814 u90 90),(R Z7568 u98 98),(R Z404 u88 88)⟩,⟨Z1395,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1395,Z1395⟩,⟨(R u38 Z2356 38),(R Z6399 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3318,(R Z6984 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4966 u76 76) u90 90),(R (R Z7690 u94 94) u98 98),(R u79 Z656 79)⟩,⟨Z1606,(R (R Z5843 u48 48) u112 112),Z1606,Z1606⟩,⟨Z2669,(R Z6556 u98 98),Z2669,Z2669⟩,⟨Z3574,Z7103,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R (R Z7360 u98 98) u118 118),(R u1 Z39 1)⟩,⟨Z951,Z5192,Z951,Z951⟩,⟨Z2013,(R Z6064 u98 98),Z2013,Z2013⟩,⟨Z2991,(R Z6746 u118 118),Z2991,Z2991⟩⟩,⟨⟨Z275,Z4685,(R (R Z7501 u88 88) u94 94),Z275⟩,⟨Z1235,Z5461,Z1235,Z1235⟩,⟨Z2181,Z6278,Z2181,Z2181⟩,⟨Z3201,(R Z6879 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z450 65),Z4853,(R (R Z7595 u98 98) u118 118),(R u65 Z450 65)⟩,⟨Z1412,Z5640,Z1412,Z1412⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6444 u118 118),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3376,Z7010,Z3376,Z3376⟩⟩,⟨⟨Z702,(R Z5005 u76 76),(R (R Z7727 u94 94) u116 116),Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5869 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2767 38),(R Z6596 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3620,(R Z7121 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4044,(R (R Z7400 u88 88) u94 94),(R u65 Z115 65)⟩,⟨Z988,(R (R Z5243 u48 48) u112 112),Z988,Z988⟩,⟨(R u100 Z2075 100),(R Z6096 u118 118),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u63 Z3031 63),Z6785,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4745 u76 76),(R (R (R Z7519 u88 88) u94 94) u116 116),(R u79 Z334 79)⟩,⟨Z1291,Z5507,Z1291,Z1291⟩,⟨(R Z2240 u108 108),(R Z6311 u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3244 63),Z6920,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z503,(R (R Z4894 u48 48) u112 112),(R Z7639 u94 94),Z503⟩,⟨Z1468,(R (R Z5698 u48 48) u112 112),Z1468,Z1468⟩,⟨(R u113 Z2527 113),(R Z6483 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,(R Z7036 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5053 u48 48) u76 76) u112 112),(R Z7750 u98 98),(R u15 Z732 15)⟩,⟨(R u100 Z1800 100),Z5968,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2852 127),Z6638,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3670,(R Z7150 u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4239 u48 48) u112 112),(R (R Z7434 u94 94) u98 98),(R Z163 u36 36)⟩,⟨(R u86 Z1058 86),(R (R Z5294 u48 48) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2122,(R Z6131 u98 98),Z2122,Z2122⟩,⟨(R u44 Z3091 44),(R Z6808 u98 98),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z372,Z4773,(R (R Z7543 u88 88) u116 116),Z372⟩,⟨Z1364,(R Z5535 u90 90),Z1364,Z1364⟩,⟨Z2321,(R (R Z6363 u88 88) u98 98),Z2321,Z2321⟩,⟨(R u127 Z3263 127),(R (R Z6957 u88 88) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4919 u76 76),(R Z7665 u118 118),(R u79 Z557 79)⟩,⟨Z1510,Z5744,Z1510,Z1510⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6526 u94 94) u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3525,(R Z7083 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z753 79),Z5100,(R (R Z7794 u116 116) u118 118),(R u79 Z753 79)⟩,⟨(R Z1920 u102 102),Z5996,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6695 u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3735,(R Z7172 u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7341 u118 118),(R u65 Z21 65)⟩,⟨(R u86 (R u82 Z909 82) 86),(R (R Z5168 u48 48) u112 112),(R Z7832 u118 118),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u38 Z1943 38),Z6043,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2965,Z6727,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4500 u48 48) u112 112),(R (R Z7486 u116 116) u118 118),(R u65 Z227 65)⟩,⟨Z1187,Z5432,Z1187,Z1187⟩,⟨(R u44 Z2148 44),Z6244,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3164 127),(R Z6840 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4823 u90 90),(R (R Z7578 u94 94) u98 98),(R u1 Z411 1)⟩,⟨Z1399,(R (R (R Z5581 u48 48) u90 90) u112 112),Z1399,Z1399⟩,⟨(R u38 Z2366 38),(R Z6406 u94 94),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3324,(R (R Z6990 u94 94) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),(R (R Z7696 u94 94) u98 98),(R u79 Z660 79)⟩,⟨Z1628,(R (R Z5849 u48 48) u112 112),Z1628,Z1628⟩,⟨(R Z2673 u36 36),(R (R Z6560 u98 98) u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3589,(R Z7108 u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R Z7374 u116 116),(R u65 Z62 65)⟩,⟨(R Z964 u81 81),(R (R Z5218 u48 48) u112 112),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2025,Z6071,Z2025,Z2025⟩,⟨Z3002,Z6767,Z3002,Z3002⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4716 u48 48) u112 112),(R Z7505 u88 88),(R u86 Z285 86)⟩,⟨Z1259,Z5485,Z1259,Z1259⟩,⟨(R Z2187 u98 98),(R Z6284 u116 116),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6887 u88 88),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z460,Z4858,Z7611,Z460⟩,⟨Z1427,(R (R Z5649 u48 48) u112 112),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6452 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,Z7015,Z3395,Z3395⟩⟩,⟨⟨Z710,(R Z5010 u76 76),(R (R Z7731 u94 94) u116 116),Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5878,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2811 63),Z6608,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3637,(R Z7127 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4076 u76 76),(R Z7404 u88 88),(R u65 Z126 65)⟩,⟨(R u82 Z998 82),(R (R Z5254 u48 48) u112 112),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2086,Z6107,Z2086,Z2086⟩,⟨(R u127 Z3050 127),(R Z6794 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4751,(R (R Z7523 u88 88) u98 98),(R u79 Z343 79)⟩,⟨Z1298,(R Z5515 u90 90),Z1298,Z1298⟩,⟨(R u44 Z2252 44),Z6336,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3250 127),(R Z6930 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4899 u48 48) u112 112),(R Z7643 u98 98),(R (R Z509 u76 76) u90 90)⟩,⟨Z1490,Z5706,Z1490,Z1490⟩,⟨(R u113 Z2532 113),Z6492,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3464,(R Z7058 u98 98),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z741 15),(R Z5059 u90 90),(R Z7755 u98 98),(R u15 Z741 15)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116),(R Z5975 u88 88),(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116)⟩,⟨Z2871,(R Z6643 u116 116),Z2871,Z2871⟩,⟨Z3686,(R Z7155 u116 116),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4364,(R (R Z7442 u94 94) u118 118),(R Z167 u36 36)⟩,⟨Z1069,(R (R Z5299 u48 48) u112 112),Z1069,Z1069⟩,⟨Z2131,Z6139,Z2131,Z2131⟩,⟨(R (R Z3118 u108 108) u116 116),Z6817,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z378,Z4782,(R (R Z7549 u88 88) u116 116),Z378⟩,⟨Z1371,(R Z5539 u90 90),Z1371,Z1371⟩,⟨Z2329,(R Z6375 u88 88),Z2329,Z2329⟩,⟨(R u63 Z3268 63),Z6970,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4926 u76 76),(R Z7671 u118 118),(R u44 Z580 44)⟩,⟨Z1519,(R (R Z5749 u48 48) u112 112),Z1519,Z1519⟩,⟨(R u49 Z2609 49),(R Z6532 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3545,(R Z7087 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z758,(R Z5104 u90 90),(R Z7801 u118 118),Z758⟩,⟨(R u38 Z1927 38),Z6008,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2912,(R (R Z6702 u116 116) u118 118),Z2912,Z2912⟩,⟨Z3763,(R Z7307 u88 88),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R Z7313 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),(R (R Z5123 u48 48) u112 112),(R (R Z7815 u116 116) u118 118),(R u15 Z764 15)⟩,⟨(R u38 Z1932 38),(R Z6022 u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2932 49),(R Z6710 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4396 u90 90),(R (R Z7451 u98 98) u118 118),(R u100 Z180 100)⟩,⟨Z1130,(R (R Z5309 u48 48) u112 112),Z1130,Z1130⟩,⟨(R u44 Z2137 44),Z6156,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6823,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z390,Z4802,(R (R Z7561 u88 88) u116 116),Z390⟩,⟨Z1382,(R Z5561 u90 90),Z1382,Z1382⟩,⟨Z2343,(R Z6388 u88 88),Z2343,Z2343⟩,⟨(R u127 Z3292 127),Z6975,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4952 u76 76) u90 90),(R Z7682 u116 116),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5824 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6539 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3560,(R (R Z7093 u88 88) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,(R Z7349 u94 94),(R u65 Z28 65)⟩,⟨Z938,(R (R Z5179 u48 48) u112 112),(R (R Z7849 u116 116) u118 118),Z938⟩,⟨Z2001,Z6052,Z2001,Z2001⟩,⟨Z2983,Z6735,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z239 65),Z4648,(R Z7493 u88 88),(R u65 Z239 65)⟩,⟨Z1192,Z5447,Z1192,Z1192⟩,⟨Z2153,(R Z6254 u98 98),Z2153,Z2153⟩,⟨Z3194,(R (R Z6846 u98 98) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z434 65),Z4835,(R Z7587 u94 94),(R u65 Z434 65)⟩,⟨Z1404,(R (R Z5604 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2381,Z6416,Z2381,Z2381⟩,⟨Z3351,(R Z6997 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z688,(R (R (R Z4987 u48 48) u76 76) u112 112),(R (R Z7709 u94 94) u116 116),Z688⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5858 u48 48) u112 112),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2738 113),(R Z6567 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,Z7114,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3879,Z7382,(R u82 (R u65 Z69 65) 82)⟩,⟨Z970,(R Z5223 u90 90),Z970,Z970⟩,⟨(R u38 Z2033 38),Z6087,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z3014 u90 90),Z6775,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4734 u76 76),(R Z7511 u88 88),(R u15 Z302 15)⟩,⟨Z1280,(R (R Z5499 u48 48) u112 112),Z1280,Z1280⟩,⟨Z2204,Z6292,Z2204,Z2204⟩,⟨(R u63 Z3234 63),Z6894,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z478,(R (R Z4885 u48 48) u112 112),Z7629,Z478⟩,⟨(R (R Z1443 u76 76) u90 90),Z5660,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2511 49),Z6464,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3417,Z7021,Z3417,Z3417⟩⟩,⟨⟨(R Z721 u94 94),(R Z5040 u76 76),(R Z7741 u98 98),(R Z721 u94 94)⟩,⟨(R Z1788 u36 36),Z5954,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2837 127),(R Z6620 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3645,(R (R Z7134 u98 98) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z139,(R Z4116 u76 76),Z7415,Z139⟩,⟨Z1023,(R (R Z5264 u48 48) u112 112),Z1023,Z1023⟩,⟨Z2109,Z6118,Z2109,Z2109⟩,⟨(R u127 Z3062 127),(R Z6799 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z356,Z4761,(R (R (R Z7529 u88 88) u98 98) u118 118),Z356⟩,⟨(R Z1309 u18 18),(R Z5520 u90 90),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z6348,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨(R u127 Z3255 127),(R Z6944 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4904 u76 76),(R (R Z7649 u98 98) u116 116),(R u15 Z519 15)⟩,⟨(R Z1497 u94 94),Z5735,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2541,(R Z6504 u94 94),Z2541,Z2541⟩,⟨Z3505,Z7070,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z746 79),Z5070,(R (R Z7764 u98 98) u118 118),(R u79 Z746 79)⟩,⟨(R u38 Z1873 38),Z5984,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2881,(R Z6667 u118 118),Z2881,Z2881⟩,⟨Z3719,(R Z7161 u118 118),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3797,(R Z7322 u98 98),(R u1 Z8 1)⟩,⟨(R u79 Z792 79),Z5136,(R Z7820 u116 116),(R u79 Z792 79)⟩,⟨(R u38 Z1936 38),Z6027,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2947 113),Z6715,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z194,(R Z4420 u90 90),(R Z7465 u116 116),Z194⟩,⟨Z1167,(R Z5418 u90 90),Z1167,Z1167⟩,⟨Z2141,(R Z6163 u118 118),Z2141,Z2141⟩,⟨(R u63 Z3140 63),Z6828,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4810,(R (R Z7565 u88 88) u116 116),(R Z400 u88 88)⟩,⟨Z1392,(R Z5569 u90 90),Z1392,Z1392⟩,⟨Z2348,(R (R Z6394 u88 88) u118 118),Z2348,Z2348⟩,⟨(R u127 Z3299 127),(R Z6980 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4963 u76 76),(R Z7686 u116 116),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5834 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2658,(R Z6547 u98 98),Z2658,Z2658⟩,⟨Z3566,(R Z7097 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z35,Z3848,(R Z7355 u98 98),Z35⟩,⟨Z948,(R (R Z5188 u48 48) u112 112),Z948,Z948⟩,⟨Z2007,(R Z6060 u94 94),Z2007,Z2007⟩,⟨Z2988,Z6742,Z2988,Z2988⟩⟩,⟨⟨(R u38 Z260 38),Z4668,(R (R Z7498 u88 88) u116 116),(R u38 Z260 38)⟩,⟨Z1202,Z5457,Z1202,Z1202⟩,⟨Z2168,Z6264,Z2168,Z2168⟩,⟨Z3198,(R Z6866 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4845 u48 48) u112 112),(R Z7591 u98 98),(R u65 Z446 65)⟩,⟨Z1408,(R (R Z5628 u48 48) u112 112),Z1408,Z1408⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6438 u116 116),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3357,Z7001,Z3357,Z3357⟩⟩,⟨⟨Z695,(R (R (R Z4998 u48 48) u76 76) u112 112),(R (R Z7716 u94 94) u118 118),Z695⟩,⟨(R Z1657 u88 88),(R (R Z5864 u48 48) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2745 113),Z6587,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3617,(R (R Z7118 u94 94) u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R Z7396 u116 116),(R u1 Z91 1)⟩,⟨Z979,(R Z5232 u90 90),Z979,Z979⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z6092 u116 116),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z3018,(R Z6779 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),(R Z4740 u76 76),(R (R Z7515 u88 88) u94 94),(R u15 Z320 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5504 u48 48) u112 112),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2236 u108 108),(R Z6306 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3239 63),(R Z6899 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z484,(R (R Z4890 u48 48) u112 112),(R (R Z7633 u94 94) u98 98),Z484⟩,⟨Z1447,Z5692,Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z6478,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R Z7032 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5047 u48 48) u76 76) u112 112),(R (R Z7746 u98 98) u118 118),(R u15 Z728 15)⟩,⟨(R u100 Z1797 100),Z5960,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2847 127),Z6627,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3663,Z7145,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z153,(R (R Z4176 u48 48) u112 112),Z7427,Z153⟩,⟨(R u86 Z1052 86),(R (R Z5288 u48 48) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2115,Z6123,Z2115,Z2115⟩,⟨(R u44 Z3085 44),(R (R Z6804 u88 88) u118 118),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z366,Z4769,(R (R Z7537 u88 88) u118 118),Z366⟩,⟨Z1343,(R Z5529 u90 90),Z1343,Z1343⟩,⟨Z2312,(R (R Z6358 u88 88) u94 94),Z2312,Z2312⟩,⟨(R u127 Z3259 127),(R Z6952 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4910 u76 76),Z7660,(R u79 Z551 79)⟩,⟨Z1504,Z5740,Z1504,Z1504⟩,⟨(R u49 Z2546 49),(R Z6520 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3519,Z7075,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z750 79),Z5095,(R (R Z7768 u98 98) u118 118),(R u79 Z750 79)⟩,⟨Z1917,(R Z5991 u98 98),Z1917,Z1917⟩,⟨Z2885,Z6672,Z2885,Z2885⟩,⟨Z3730,Z7169,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,Z7334,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5145,Z7829,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1940 38),Z6038,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2956 113),(R Z6721 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4456 u48 48) u112 112),(R Z7471 u116 116),(R u65 Z221 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z5427 u48 48) u90 90) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2145,(R Z6238 u88 88),Z2145,Z2145⟩,⟨(R u127 Z3154 127),(R (R Z6836 u94 94) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4815 u90 90),(R Z7575 u116 116),(R Z405 u88 88)⟩,⟨Z1396,(R Z5574 u90 90),Z1396,Z1396⟩,⟨(R u38 Z2357 38),(R Z6400 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3319,(R Z6985 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4967 u76 76) u90 90),(R (R Z7693 u94 94) u98 98),(R u79 Z657 79)⟩,⟨Z1617,Z5846,Z1617,Z1617⟩,⟨(R Z2670 u36 36),(R (R Z6557 u98 98) u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3575,(R Z7104 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R Z7361 u98 98),(R u1 Z40 1)⟩,⟨Z952,(R Z5208 u90 90),Z952,Z952⟩,⟨Z2015,Z6067,Z2015,Z2015⟩,⟨Z2992,Z6747,Z2992,Z2992⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4696 u48 48) u112 112),(R (R Z7502 u88 88) u98 98),(R u86 Z276 86)⟩,⟨Z1236,Z5462,Z1236,Z1236⟩,⟨(R (R Z2183 u98 98) u108 108),Z6280,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3209,(R (R Z6881 u116 116) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4855 u48 48) u112 112),(R Z7596 u98 98),(R u65 Z452 65)⟩,⟨Z1413,(R (R Z5643 u48 48) u112 112),Z1413,Z1413⟩,⟨Z2401,Z6446,Z2401,Z2401⟩,⟨Z3378,Z7012,Z3378,Z3378⟩⟩,⟨⟨Z704,(R Z5006 u76 76),(R (R Z7728 u94 94) u118 118),Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5870 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2775 u22 22),Z6599,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3632,(R Z7124 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4064 u76 76),(R (R Z7401 u88 88) u98 98),(R u65 Z116 65)⟩,⟨Z989,Z5245,Z989,Z989⟩,⟨(R (R Z2080 u102 102) u112 112),Z6099,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u63 Z3037 63),(R Z6790 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4747 u48 48) u76 76) u112 112),(R (R (R Z7520 u88 88) u94 94) u118 118),(R u79 Z335 79)⟩,⟨Z1292,(R Z5509 u90 90),Z1292,Z1292⟩,⟨Z2241,(R Z6312 u98 98),Z2241,Z2241⟩,⟨(R u63 Z3247 63),(R Z6922 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4895,(R (R Z7640 u94 94) u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨Z1469,(R (R Z5702 u48 48) u112 112),Z1469,Z1469⟩,⟨(R u113 Z2528 113),(R Z6486 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,(R Z7054 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z734 15),(R Z5054 u76 76),(R (R Z7751 u98 98) u116 116),(R u15 Z734 15)⟩,⟨(R u100 Z1801 100),Z5971,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2855,Z6639,Z2855,Z2855⟩,⟨Z3680,Z7151,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4240 u48 48) u112 112),(R Z7436 u94 94),(R Z164 u36 36)⟩,⟨(R u86 Z1059 86),Z5295,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2125,(R Z6132 u98 98),Z2125,Z2125⟩,⟨Z3093,Z6810,Z3093,Z3093⟩⟩,⟨⟨Z375,Z4777,(R (R Z7544 u88 88) u118 118),Z375⟩,⟨Z1366,(R Z5536 u90 90),Z1366,Z1366⟩,⟨Z2326,(R (R Z6364 u88 88) u98 98),Z2326,Z2326⟩,⟨Z3264,(R Z6958 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R Z562 u76 76),(R Z4922 u76 76),Z7666,(R Z562 u76 76)⟩,⟨Z1512,Z5746,Z1512,Z1512⟩,⟨Z2594,(R (R Z6527 u94 94) u118 118),Z2594,Z2594⟩,⟨Z3536,(R (R Z7084 u88 88) u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z754 79),Z5101,(R Z7796 u118 118),(R u79 Z754 79)⟩,⟨(R Z1922 u102 102),Z6000,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6696 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3739,(R Z7293 u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R (R Z7343 u94 94) u98 98),(R u65 Z23 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5174 u48 48) u112 112),Z7839,(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u38 Z1944 38),Z6044,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2972,(R Z6728 u116 116),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z232 65),Z4512,(R Z7488 u118 118),(R u65 Z232 65)⟩,⟨Z1188,(R (R Z5439 u48 48) u112 112),Z1188,Z1188⟩,⟨(R u44 Z2149 44),Z6246,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3165 127),(R Z6841 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4825 u90 90),(R Z7581 u94 94),(R u1 Z414 1)⟩,⟨Z1400,(R (R (R Z5582 u48 48) u90 90) u112 112),Z1400,Z1400⟩,⟨Z2367,(R Z6408 u94 94),Z2367,Z2367⟩,⟨Z3325,(R Z6992 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z669,(R (R Z4976 u76 76) u90 90),(R (R Z7702 u94 94) u116 116),Z669⟩,⟨Z1629,Z5851,Z1629,Z1629⟩,⟨Z2700,(R (R Z6562 u98 98) u118 118),Z2700,Z2700⟩,⟨Z3591,Z7109,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R Z7375 u118 118),(R u65 Z63 65)⟩,⟨(R Z965 u81 81),Z5219,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2027,Z6072,Z2027,Z2027⟩,⟨Z3003,(R Z6768 u94 94),Z3003,Z3003⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4720 u48 48) u112 112),(R Z7506 u88 88),(R u86 Z287 86)⟩,⟨Z1260,(R (R Z5490 u48 48) u112 112),Z1260,Z1260⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6286 u118 118),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R Z3226 u94 94),Z6889,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z462,Z4876,(R Z7615 u116 116),Z462⟩,⟨Z1429,Z5650,Z1429,Z1429⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6455 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,Z7016,Z3397,Z3397⟩⟩,⟨⟨Z712,(R Z5011 u76 76),(R (R Z7732 u94 94) u118 118),Z712⟩,⟨(R Z1736 u36 36),Z5883,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2814 63),Z6615,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3639,(R Z7129 u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4080 u76 76),(R Z7407 u88 88),(R u65 Z127 65)⟩,⟨(R u82 Z999 82),Z5255,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2104,Z6108,Z2104,Z2104⟩,⟨(R u127 Z3051 127),(R (R Z6795 u88 88) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4753,(R (R Z7524 u88 88) u98 98),(R u79 Z344 79)⟩,⟨Z1300,(R Z5516 u90 90),Z1300,Z1300⟩,⟨(R u44 Z2258 44),(R Z6338 u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3251 127),Z6934,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4900 u48 48) u112 112),(R Z7644 u98 98),(R Z510 u90 90)⟩,⟨Z1492,Z5707,Z1492,Z1492⟩,⟨(R u113 Z2534 113),(R (R Z6494 u94 94) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,Z7061,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z742 79),Z5062,(R (R Z7756 u98 98) u116 116),(R u79 Z742 79)⟩,⟨(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R Z5976 u88 88),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116)⟩,⟨Z2872,(R Z6647 u118 118),Z2872,Z2872⟩,⟨Z3690,(R Z7156 u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z173,(R Z4372 u90 90),(R Z7445 u98 98),Z173⟩,⟨(R Z1075 u81 81),Z5300,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2133,Z6140,Z2133,Z2133⟩,⟨(R Z3119 u116 116),(R Z6818 u94 94),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z379,Z4783,(R (R Z7550 u88 88) u118 118),Z379⟩,⟨Z1375,(R Z5540 u90 90),Z1375,Z1375⟩,⟨Z2330,(R Z6376 u88 88),Z2330,Z2330⟩,⟨(R u63 Z3269 63),(R Z6971 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R Z4933 u48 48) u76 76) u112 112),Z7672,(R u44 Z581 44)⟩,⟨(R Z1522 u22 22),Z5750,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2610 49),(R Z6534 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3546,(R Z7088 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z759 15),(R Z5108 u90 90),(R Z7805 u116 116),(R u15 Z759 15)⟩,⟨(R u38 Z1928 38),Z6014,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2920 49),(R (R Z6703 u116 116) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3765,(R Z7308 u88 88),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R Z7316 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),Z5127,(R Z7816 u116 116),(R u15 Z766 15)⟩,⟨(R u38 Z1933 38),(R Z6023 u118 118),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2940 113),(R Z6711 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z4407 u48 48) u90 90) u112 112),Z7461,(R u100 Z183 100)⟩,⟨Z1142,Z5310,Z1142,Z1142⟩,⟨(R u44 Z2138 44),(R Z6158 u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3124,Z6825,Z3124,Z3124⟩⟩,⟨⟨Z392,Z4806,(R (R Z7562 u88 88) u118 118),Z392⟩,⟨Z1388,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1388,Z1388⟩,⟨Z2344,(R (R Z6390 u88 88) u116 116),Z2344,Z2344⟩,⟨(R u127 Z3294 127),Z6976,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4953 u76 76),(R Z7683 u118 118),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5828 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6540 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3561,(R Z7094 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3842,(R (R Z7350 u94 94) u116 116),(R u65 Z30 65)⟩,⟨Z939,Z5180,(R Z7850 u116 116),Z939⟩,⟨Z2002,Z6054,Z2002,Z2002⟩,⟨Z2984,Z6736,Z2984,Z2984⟩⟩,⟨⟨Z244,(R (R Z4657 u48 48) u112 112),(R Z7494 u88 88),Z244⟩,⟨Z1199,(R (R Z5450 u48 48) u112 112),Z1199,Z1199⟩,⟨Z2154,(R Z6255 u98 98),Z2154,Z2154⟩,⟨Z3195,Z6856,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z437 65),Z4836,(R Z7588 u98 98),(R u65 Z437 65)⟩,⟨Z1405,Z5605,Z1405,Z1405⟩,⟨Z2384,Z6423,Z2384,Z2384⟩,⟨Z3352,(R (R Z6998 u98 98) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z692,(R Z4988 u76 76),(R (R Z7710 u94 94) u118 118),Z692⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5859 u48 48) u112 112),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2739 113),(R Z6568 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3614,(R Z7115 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z7387,Z88⟩,⟨Z975,(R Z5224 u90 90),Z975,Z975⟩,⟨(R u38 Z2034 38),Z6088,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z3015 u90 90),(R Z6776 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4736 u76 76),(R (R (R Z7512 u88 88) u94 94) u98 98),(R u15 Z305 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5500,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2215,(R Z6294 u88 88),Z2215,Z2215⟩,⟨(R u63 Z3235 63),Z6895,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z481,Z4886,(R (R Z7630 u116 116) u118 118),Z481⟩,⟨(R (R Z1444 u76 76) u90 90),Z5661,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),Z6467,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,(R Z7024 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R Z722 u94 94),(R Z5041 u76 76),(R Z7742 u98 98),(R Z722 u94 94)⟩,⟨(R Z1789 u36 36),Z5955,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2840 127),(R Z6622 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3647,(R (R Z7135 u98 98) u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,(R Z4120 u76 76),Z7422,Z141⟩,⟨(R Z1046 u22 22),Z5265,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2110,Z6119,Z2110,Z2110⟩,⟨(R u127 Z3063 127),(R Z6800 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z359,(R (R Z4764 u48 48) u112 112),(R (R Z7530 u88 88) u98 98),Z359⟩,⟨(R Z1310 u18 18),(R Z5521 u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),(R Z6350 u88 88),(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨(R u127 Z3256 127),(R Z6947 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4906 u76 76),(R (R Z7650 u98 98) u118 118),(R u15 Z524 15)⟩,⟨Z1499,Z5736,Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R Z6507 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3506,(R Z7071 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z747 79),Z5072,(R Z7765 u98 98),(R u79 Z747 79)⟩,⟨Z1897,(R Z5986 u94 94),Z1897,Z1897⟩,⟨Z2882,(R Z6668 u118 118),Z2882,Z2882⟩,⟨Z3725,Z7162,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R Z7329 u116 116),(R u1 Z9 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z5137,(R Z7821 u118 118),(R (R Z810 u76 76) u112 112)⟩,⟨(R u38 Z1937 38),Z6028,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2952 113),(R Z6717 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4424,(R Z7466 u118 118),(R u1 Z200 1)⟩,⟨Z1168,(R Z5419 u90 90),Z1168,Z1168⟩,⟨Z2142,(R Z6164 u118 118),Z2142,Z2142⟩,⟨(R u127 Z3151 127),(R (R Z6829 u94 94) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4811,(R (R Z7566 u88 88) u118 118),(R Z402 u88 88)⟩,⟨Z1393,(R Z5571 u90 90),Z1393,Z1393⟩,⟨(R u38 Z2353 38),(R (R Z6396 u88 88) u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3316 u112 112),Z6981,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4964 u76 76),(R Z7687 u118 118),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5839 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,(R Z6548 u98 98),Z2665,Z2665⟩,⟨Z3569,Z7100,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R Z7356 u98 98),(R u1 Z36 1)⟩,⟨Z949,(R (R Z5189 u48 48) u112 112),Z949,Z949⟩,⟨Z2009,(R Z6062 u98 98),Z2009,Z2009⟩,⟨Z2989,Z6744,Z2989,Z2989⟩⟩,⟨⟨(R u38 Z262 38),Z4672,(R (R Z7499 u88 88) u118 118),(R u38 Z262 38)⟩,⟨(R Z1204 u22 22),Z5458,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2169,Z6268,Z2169,Z2169⟩,⟨Z3199,(R Z6867 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z447 65),Z4846,(R Z7593 u98 98),(R u65 Z447 65)⟩,⟨Z1410,(R (R Z5634 u48 48) u112 112),Z1410,Z1410⟩,⟨(R Z2397 u112 112),(R Z6442 u118 118),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3359,(R Z7007 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z696,(R Z4999 u76 76),(R Z7717 u94 94),Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5865 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2750 u118 118),Z6588,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3618,(R Z7119 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R Z7397 u118 118),(R u1 Z92 1)⟩,⟨Z980,(R Z5234 u90 90),Z980,Z980⟩,⟨(R u100 Z2062 100),(R Z6094 u118 118),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z3024 63),Z6781,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4743 u76 76),(R (R Z7516 u88 88) u94 94),(R u79 Z328 79)⟩,⟨(R Z1287 u81 81),(R (R Z5505 u48 48) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2237 u108 108),(R Z6308 u94 94),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3241 63),Z6900,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z485,Z4891,(R Z7635 u94 94),Z485⟩,⟨Z1452,(R (R Z5694 u48 48) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2525 113),Z6480,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3454,(R (R Z7034 u116 116) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5051 u48 48) u76 76) u112 112),(R Z7747 u98 98),(R u15 Z730 15)⟩,⟨(R u100 Z1798 100),Z5966,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2849 127),Z6628,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3665,Z7148,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z158,Z4188,(R Z7431 u116 116),Z158⟩,⟨(R u86 Z1053 86),Z5290,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2116,(R Z6126 u94 94),Z2116,Z2116⟩,⟨Z3086,(R Z6805 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z369,(R Z4770 u90 90),(R Z7539 u88 88),Z369⟩,⟨Z1356,(R Z5531 u90 90),Z1356,Z1356⟩,⟨Z2313,(R (R Z6360 u88 88) u94 94),Z2313,Z2313⟩,⟨(R u127 Z3260 127),(R Z6955 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4917 u48 48) u76 76) u112 112),Z7663,(R u79 Z555 79)⟩,⟨Z1506,Z5741,Z1506,Z1506⟩,⟨(R u49 Z2547 49),(R (R Z6522 u94 94) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3521,Z7081,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5098 u48 48) u112 112),(R Z7773 u116 116),(R u79 Z751 79)⟩,⟨(R Z1918 u102 102),(R Z5992 u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6690 u116 116),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3732,(R (R Z7170 u116 116) u118 118),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,Z7336,(R u65 Z19 65)⟩,⟨(R u86 (R u82 Z902 82) 86),Z5146,(R (R Z7830 u116 116) u118 118),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u38 Z1941 38),Z6040,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2958 113),Z6723,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4464,(R Z7472 u118 118),(R u65 Z225 65)⟩,⟨(R Z1180 u88 88),(R Z5428 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2146,(R Z6240 u88 88),Z2146,Z2146⟩,⟨(R u127 Z3162 127),(R (R Z6837 u94 94) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,(R Z4819 u90 90),(R Z7576 u118 118),Z406⟩,⟨Z1397,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1397,Z1397⟩,⟨Z2358,Z6402,Z2358,Z2358⟩,⟨Z3320,(R Z6988 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4968 u76 76) u90 90),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u79 Z658 79)⟩,⟨Z1620,(R (R Z5847 u48 48) u112 112),Z1620,Z1620⟩,⟨(R Z2671 u36 36),(R (R Z6558 u98 98) u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3578,Z7106,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,Z7369,(R u1 Z42 1)⟩,⟨Z960,Z5211,Z960,Z960⟩,⟨Z2016,Z6068,Z2016,Z2016⟩,⟨Z2994,Z6764,Z2994,Z2994⟩⟩,⟨⟨(R u86 Z281 86),Z4708,(R Z7503 u88 88),(R u86 Z281 86)⟩,⟨Z1238,Z5463,Z1238,Z1238⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z6282 u116 116),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3215,(R Z6882 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z455,Z4856,Z7608,Z455⟩,⟨Z1414,(R (R Z5647 u48 48) u112 112),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6448,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3392,(R Z7013 u116 116),Z3392,Z3392⟩⟩,⟨⟨Z706,(R (R (R Z5008 u48 48) u76 76) u112 112),(R Z7729 u94 94),Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5871 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,Z6600,Z2806,Z2806⟩,⟨Z3633,(R (R Z7125 u94 94) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4068 u76 76) u90 90),(R Z7402 u88 88),(R u65 Z117 65)⟩,⟨Z990,Z5247,Z990,Z990⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R Z6791 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4748 u76 76),(R (R Z7521 u88 88) u94 94),(R u79 Z340 79)⟩,⟨Z1294,(R Z5510 u90 90),Z1294,Z1294⟩,⟨(R u44 Z2245 44),Z6326,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3248 127),Z6925,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4896,(R (R Z7641 u94 94) u118 118),(R Z507 u76 76)⟩,⟨Z1470,(R (R Z5703 u48 48) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2530 113),(R Z6488 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,Z7056,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z735 15),(R Z5055 u76 76),(R (R Z7752 u98 98) u118 118),(R u15 Z735 15)⟩,⟨Z1817,Z5972,Z1817,Z1817⟩,⟨Z2859,Z6640,Z2859,Z2859⟩,⟨Z3682,Z7152,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4355 u48 48) u112 112),(R Z7440 u94 94),(R Z165 u36 36)⟩,⟨Z1063,Z5296,Z1063,Z1063⟩,⟨Z2128,Z6135,Z2128,Z2128⟩,⟨Z3101,(R Z6815 u116 116),Z3101,Z3101⟩⟩,⟨⟨Z376,(R (R Z4780 u48 48) u112 112),(R Z7545 u88 88),Z376⟩,⟨Z1369,(R Z5537 u90 90),Z1369,Z1369⟩,⟨Z2327,(R Z6368 u88 88),Z2327,Z2327⟩,⟨(R u63 Z3265 63),Z6959,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4923 u76 76) u90 90),Z7669,(R u44 Z574 44)⟩,⟨Z1513,(R (R Z5747 u48 48) u112 112),Z1513,Z1513⟩,⟨(R u49 Z2597 49),(R (R Z6528 u94 94) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3539,(R (R Z7085 u88 88) u98 98),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z755 79),(R Z5102 u90 90),Z7799,(R u79 Z755 79)⟩,⟨Z1923,Z6003,Z1923,Z1923⟩,⟨(R (R Z2910 u88 88) u116 116),Z6699,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3742,Z7299,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R Z7344 u94 94),(R u65 Z24 65)⟩,⟨Z917,Z5175,(R (R Z7840 u116 116) u118 118),Z917⟩,⟨Z1977,(R Z6046 u88 88),Z1977,Z1977⟩,⟨Z2977,(R Z6729 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4540 u48 48) u112 112),(R Z7489 u88 88),(R u65 Z233 65)⟩,⟨Z1189,Z5440,Z1189,Z1189⟩,⟨(R u44 Z2150 44),Z6248,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3166 127),(R Z6842 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4827,(R Z7582 u94 94),(R u1 Z415 1)⟩,⟨Z1401,(R (R (R Z5583 u48 48) u90 90) u112 112),Z1401,Z1401⟩,⟨(R u38 Z2368 38),(R Z6410 u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3326,(R Z6993 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z671,(R (R Z4977 u76 76) u90 90),(R (R Z7703 u94 94) u118 118),Z671⟩,⟨Z1630,Z5852,Z1630,Z1630⟩,⟨(R u49 Z2706 49),(R (R Z6563 u98 98) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3593,Z7110,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3875,Z7379,(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z966 u81 81),Z5220,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2028,Z6075,Z2028,Z2028⟩,⟨Z3005,(R Z6769 u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u86 Z290 86),Z4728,(R Z7508 u88 88),(R u86 Z290 86)⟩,⟨Z1273,Z5491,Z1273,Z1273⟩,⟨Z2189,(R Z6288 u118 118),Z2189,Z2189⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6890 u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z471,(R (R Z4879 u48 48) u112 112),(R Z7616 u118 118),Z471⟩,⟨Z1438,Z5652,Z1438,Z1438⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6456 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3399,Z7018,Z3399,Z3399⟩⟩,⟨⟨Z715,(R (R (R Z5032 u48 48) u76 76) u112 112),(R Z7733 u98 98),Z715⟩,⟨Z1765,(R Z5899 u88 88),Z1765,Z1765⟩,⟨(R u63 Z2815 63),Z6616,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3641,(R Z7130 u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4092 u76 76),(R (R Z7408 u88 88) u116 116),(R u65 Z128 65)⟩,⟨Z1004,Z5257,Z1004,Z1004⟩,⟨Z2105,Z6110,Z2105,Z2105⟩,⟨(R u127 Z3056 127),(R (R Z6796 u88 88) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4754 u90 90),(R (R Z7525 u88 88) u98 98),(R u79 Z346 79)⟩,⟨Z1301,(R (R (R Z5517 u48 48) u90 90) u112 112),Z1301,Z1301⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z6342 u118 118),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 Z3252 127),(R Z6936 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4901,(R Z7645 u98 98),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1494 u94 94),(R (R Z5728 u48 48) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2535 113),(R (R Z6495 u94 94) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R Z7065 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z743 79),Z5065,(R (R Z7757 u98 98) u118 118),(R u79 Z743 79)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z5978,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨Z2875,Z6651,Z2875,Z2875⟩,⟨Z3697,Z7157,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4376 u90 90),(R Z7446 u98 98),(R u100 Z174 100)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z5303 u48 48) u112 112),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2134,Z6143,Z2134,Z2134⟩,⟨(R Z3120 u108 108),(R Z6819 u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z380,(R Z4799 u90 90),(R Z7551 u88 88),Z380⟩,⟨Z1376,(R Z5541 u90 90),Z1376,Z1376⟩,⟨Z2338,(R Z6378 u88 88),Z2338,Z2338⟩,⟨(R u63 Z3271 63),(R Z6972 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4934 u76 76),(R Z7675 u116 116),(R u44 Z585 44)⟩,⟨(R Z1525 u22 22),Z5751,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2632 113),(R Z6535 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3547,(R Z7089 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5111 u48 48) u90 90) u112 112),(R Z7806 u118 118),(R u15 Z760 15)⟩,⟨(R u38 Z1929 38),Z6015,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2921 49),(R (R Z6704 u116 116) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3767,(R (R Z7309 u88 88) u94 94),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3794,(R (R Z7318 u88 88) u118 118),(R u1 Z6 1)⟩,⟨(R u79 Z786 79),(R (R Z5134 u48 48) u112 112),(R Z7817 u118 118),(R u79 Z786 79)⟩,⟨(R u38 Z1934 38),(R Z6024 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2943 113),(R Z6712 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z4408 u48 48) u90 90) u112 112),Z7462,(R u100 Z186 100)⟩,⟨Z1153,Z5311,Z1153,Z1153⟩,⟨(R u44 Z2139 44),(R Z6159 u116 116),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3127 63),(R Z6826 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z394,Z4807,(R Z7563 u88 88),Z394⟩,⟨Z1389,(R Z5567 u90 90),Z1389,Z1389⟩,⟨Z2345,(R (R Z6391 u88 88) u116 116),Z2345,Z2345⟩,⟨(R u127 Z3295 127),Z6978,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4955 u76 76),Z7684,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5832 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2645 u116 116),(R Z6542 u98 98),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3563,Z7095,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,(R (R Z7351 u94 94) u118 118),(R u65 Z32 65)⟩,⟨Z940,(R (R Z5183 u48 48) u112 112),(R Z7851 u118 118),Z940⟩,⟨Z2004,Z6056,Z2004,Z2004⟩,⟨Z2986,(R Z6737 u94 94),Z2986,Z2986⟩⟩,⟨⟨Z247,(R (R Z4659 u48 48) u112 112),(R Z7495 u88 88),Z247⟩,⟨Z1200,Z5451,Z1200,Z1200⟩,⟨Z2155,(R Z6256 u98 98),Z2155,Z2155⟩,⟨Z3196,(R Z6860 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z440 65),Z4838,(R Z7589 u98 98),(R u65 Z440 65)⟩,⟨Z1406,Z5606,Z1406,Z1406⟩,⟨Z2393,Z6428,Z2393,Z2393⟩,⟨Z3353,(R (R Z6999 u98 98) u118 118),Z3353,Z3353⟩⟩,⟨⟨Z693,(R Z4989 u76 76),(R Z7711 u94 94),Z693⟩,⟨(R Z1655 u94 94),Z5860,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2743 113),Z6576,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3615,(R Z7116 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R Z7392 u116 116),(R u1 Z89 1)⟩,⟨Z976,(R Z5228 u90 90),Z976,Z976⟩,⟨Z2040,(R Z6090 u116 116),Z2040,Z2040⟩,⟨(R Z3016 u90 90),(R Z6777 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4737 u76 76) u90 90),(R (R Z7513 u88 88) u94 94),(R u15 Z308 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5502,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2229,Z6298,Z2229,Z2229⟩,⟨(R u63 Z3237 63),Z6897,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z482,Z4887,(R Z7631 u116 116),Z482⟩,⟨(R Z1445 u76 76),(R (R Z5683 u48 48) u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2515 49),Z6468,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,(R Z7025 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R Z723 u94 94),(R (R (R Z5043 u48 48) u76 76) u112 112),(R Z7744 u98 98),(R Z723 u94 94)⟩,⟨Z1791,Z5956,Z1791,Z1791⟩,⟨(R u127 Z2841 127),(R Z6623 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3649,(R Z7136 u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z146,Z4132,(R Z7424 u98 98),Z146⟩,⟨(R Z1048 u22 22),Z5266,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2112,Z6120,Z2112,Z2112⟩,⟨Z3068,(R Z6802 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z360,Z4765,(R Z7533 u88 88),Z360⟩,⟨Z1311,(R Z5525 u90 90),Z1311,Z1311⟩,⟨Z2295,(R Z6352 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R (R Z6949 u88 88) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4907 u76 76) u90 90),(R Z7651 u98 98),(R u15 Z531 15)⟩,⟨Z1501,Z5737,Z1501,Z1501⟩,⟨(R u49 Z2543 49),(R Z6510 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3510,(R Z7072 u98 98),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z748 79),(R Z5088 u90 90),(R (R (R Z7766 u98 98) u116 116) u118 118),(R u79 Z748 79)⟩,⟨Z1911,(R Z5988 u94 94),Z1911,Z1911⟩,⟨Z2883,Z6670,Z2883,Z2883⟩,⟨Z3726,(R Z7167 u116 116),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,Z7331,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5141,Z7822,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1938 38),Z6031,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2953 113),Z6719,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4440,Z7467,(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),(R Z5420 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2143,Z6166,Z2143,Z2143⟩,⟨(R u127 Z3152 127),(R Z6831 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4813 u90 90),(R Z7567 u94 94),(R Z403 u88 88)⟩,⟨Z1394,(R Z5572 u90 90),Z1394,Z1394⟩,⟨Z2354,(R Z6398 u88 88),Z2354,Z2354⟩,⟨Z3317,(R (R Z6982 u94 94) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z648 79),(R Z4965 u76 76),(R (R Z7689 u94 94) u98 98),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5841,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2668 u36 36),(R Z6555 u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3572,Z7101,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R (R Z7359 u98 98) u116 116),(R u1 Z37 1)⟩,⟨Z950,Z5191,Z950,Z950⟩,⟨Z2010,(R Z6063 u98 98),Z2010,Z2010⟩,⟨Z2990,(R Z6745 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4680 u48 48) u112 112),(R Z7500 u88 88),(R Z268 u22 22)⟩,⟨(R Z1205 u22 22),(R (R Z5460 u48 48) u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2172,Z6272,Z2172,Z2172⟩,⟨Z3200,(R Z6878 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z449 65),Z4852,(R (R Z7594 u98 98) u116 116),(R u65 Z449 65)⟩,⟨Z1411,(R (R Z5639 u48 48) u112 112),Z1411,Z1411⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6443 u118 118),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3375,Z7009,Z3375,Z3375⟩⟩,⟨⟨Z697,(R Z5001 u76 76),(R (R Z7720 u94 94) u116 116),Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5867,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2755,(R Z6595 u118 118),Z2755,Z2755⟩,⟨Z3619,(R Z7120 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4036 u48 48) u112 112),(R Z7399 u88 88),(R u1 Z104 1)⟩,⟨Z987,Z5236,Z987,Z987⟩,⟨(R u100 Z2063 100),(R Z6095 u118 118),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3025 63),(R Z6782 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4744 u76 76),(R (R Z7518 u88 88) u94 94),(R u79 Z331 79)⟩,⟨Z1289,Z5506,Z1289,Z1289⟩,⟨(R Z2238 u108 108),(R Z6310 u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3242 63),(R Z6918 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z492,Z4892,(R Z7636 u94 94),Z492⟩,⟨Z1454,Z5695,Z1454,Z1454⟩,⟨(R u113 Z2526 113),(R Z6482 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3455,(R Z7035 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5052 u48 48) u76 76) u112 112),(R Z7748 u98 98),(R u15 Z731 15)⟩,⟨(R u100 Z1799 100),Z5967,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2850 127),Z6631,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3666,(R Z7149 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4237 u48 48) u112 112),(R Z7432 u118 118),Z162⟩,⟨(R u86 Z1057 86),Z5291,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2121,(R Z6128 u94 94),Z2121,Z2121⟩,⟨(R u44 Z3087 44),(R Z6807 u94 94),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z370,Z4772,(R Z7542 u88 88),Z370⟩,⟨Z1362,(R Z5534 u90 90),Z1362,Z1362⟩,⟨Z2319,(R (R Z6362 u88 88) u98 98),Z2319,Z2319⟩,⟨(R u127 Z3261 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4918 u76 76),(R Z7664 u116 116),(R u79 Z556 79)⟩,⟨Z1507,(R (R Z5743 u48 48) u112 112),Z1507,Z1507⟩,⟨(R u49 Z2549 49),(R (R Z6523 u94 94) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3524,(R Z7082 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z752 79),Z5099,(R Z7774 u118 118),(R u79 Z752 79)⟩,⟨(R Z1919 u102 102),Z5995,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6691 u116 116),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3733,(R Z7171 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3814,(R Z7340 u116 116),(R u65 Z20 65)⟩,⟨(R u86 (R u82 Z903 82) 86),Z5147,(R Z7831 u116 116),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u38 Z1942 38),Z6042,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2961,Z6724,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z226 65),Z4468,Z7473,(R u65 Z226 65)⟩,⟨Z1181,(R Z5430 u90 90),Z1181,Z1181⟩,⟨(R u44 Z2147 44),Z6242,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3163 127),(R Z6838 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4822 u48 48) u90 90) u112 112),Z7577,(R u1 Z408 1)⟩,⟨Z1398,(R Z5578 u90 90),Z1398,Z1398⟩,⟨(R u38 Z2365 38),Z6404,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3322,(R (R Z6989 u94 94) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4972 u76 76) u90 90),(R (R (R Z7695 u94 94) u98 98) u118 118),(R u79 Z659 79)⟩,⟨Z1621,(R (R Z5848 u48 48) u112 112),Z1621,Z1621⟩,⟨(R Z2672 u36 36),(R (R Z6559 u98 98) u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3579,(R Z7107 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,Z7370,(R u1 Z44 1)⟩,⟨Z961,Z5215,Z961,Z961⟩,⟨Z2024,Z6070,Z2024,Z2024⟩,⟨Z2997,(R Z6765 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z284,(R (R Z4712 u48 48) u112 112),(R Z7504 u88 88),Z284⟩,⟨Z1241,(R (R Z5484 u48 48) u112 112),Z1241,Z1241⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z6283 u116 116),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R Z3224 u118 118),(R Z6883 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z459,Z4857,(R Z7609 u116 116),Z459⟩,⟨Z1425,(R (R Z5648 u48 48) u112 112),Z1425,Z1425⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6450 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3394,(R Z7014 u118 118),Z3394,Z3394⟩⟩,⟨⟨Z708,(R Z5009 u76 76),(R (R (R Z7730 u94 94) u116 116) u118 118),Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5872,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2808 63),Z6603,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3635,(R (R Z7126 u94 94) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4072 u76 76),(R Z7403 u88 88),(R u65 Z118 65)⟩,⟨(R Z994 u18 18),Z5251,(R Z994 u18 18),(R Z994 u18 18)⟩,⟨Z2084,Z6106,Z2084,Z2084⟩,⟨(R u127 Z3049 127),(R Z6793 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4749 u76 76),(R (R Z7522 u88 88) u98 98),(R u79 Z341 79)⟩,⟨Z1295,(R Z5514 u90 90),Z1295,Z1295⟩,⟨(R u44 Z2246 44),Z6334,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3249 127),(R Z6929 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4898 u48 48) u112 112),(R Z7642 u94 94),(R (R Z508 u76 76) u90 90)⟩,⟨Z1471,(R (R Z5704 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2531 113),Z6490,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,(R Z7057 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z737 15),Z5058,(R Z7753 u98 98),(R u15 Z737 15)⟩,⟨(R u100 Z1851 100),(R Z5974 u88 88),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2870,(R Z6642 u116 116),Z2870,Z2870⟩,⟨Z3683,Z7154,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4356 u48 48) u112 112),(R (R Z7441 u94 94) u116 116),(R Z166 u36 36)⟩,⟨Z1065,Z5297,Z1065,Z1065⟩,⟨Z2130,Z6136,Z2130,Z2130⟩,⟨Z3110,(R Z6816 u118 118),Z3110,Z3110⟩⟩,⟨⟨Z377,Z4781,(R Z7548 u88 88),Z377⟩,⟨Z1370,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1370,Z1370⟩,⟨Z2328,(R Z6372 u88 88),Z2328,Z2328⟩,⟨(R u63 Z3266 63),(R Z6969 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z579,(R Z4924 u76 76),(R Z7670 u116 116),Z579⟩,⟨Z1516,(R (R Z5748 u48 48) u112 112),Z1516,Z1516⟩,⟨(R u49 Z2598 49),(R Z6530 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,(R Z7086 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z757 79),(R Z5103 u90 90),(R Z7800 u116 116),(R u79 Z757 79)⟩,⟨(R u38 Z1925 38),Z6007,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6700,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,⟨Z3756,(R Z7304 u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R Z7345 u94 94),(R u65 Z25 65)⟩,⟨Z922,Z5176,(R Z7841 u116 116),Z922⟩,⟨Z1989,(R Z6048 u88 88),Z1989,Z1989⟩,⟨Z2978,Z6732,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z237 65),Z4548,(R (R Z7490 u88 88) u94 94),(R u65 Z237 65)⟩,⟨Z1190,Z5441,Z1190,Z1190⟩,⟨(R u44 Z2151 44),(R Z6250 u94 94),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3175,(R Z6844 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z423 1),Z4831,(R (R Z7585 u94 94) u116 116),(R u1 Z423 1)⟩,⟨Z1402,(R Z5585 u90 90),Z1402,Z1402⟩,⟨(R Z2371 u48 48),(R Z6411 u98 98),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3327,(R Z6994 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z677,(R (R Z4978 u76 76) u90 90),(R Z7705 u94 94),Z677⟩,⟨Z1631,(R (R Z5853 u48 48) u112 112),Z1631,Z1631⟩,⟨(R u49 Z2707 49),(R (R Z6564 u98 98) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,Z7111,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R Z7380 u116 116),(R u65 Z66 65)⟩,⟨(R Z967 u81 81),Z5221,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2029,Z6079,Z2029,Z2029⟩,⟨Z3008,Z6771,Z3008,Z3008⟩⟩,⟨⟨(R Z295 u102 102),Z4732,(R (R Z7509 u88 88) u116 116),(R Z295 u102 102)⟩,⟨Z1274,(R (R Z5495 u48 48) u112 112),Z1274,Z1274⟩,⟨(R u44 Z2191 44),Z6290,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6891 u98 98),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z472,Z4881,Z7617,Z472⟩,⟨(R (R Z1441 u76 76) u90 90),Z5656,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6459,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3412,(R Z7019 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z718 u94 94),(R Z5033 u76 76),(R (R Z7738 u98 98) u116 116),(R Z718 u94 94)⟩,⟨(R Z1786 u36 36),(R Z5915 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2826 63),(R Z6618 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3642,(R Z7131 u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4100 u76 76),(R Z7410 u88 88),(R u65 Z129 65)⟩,⟨(R u82 Z1010 82),Z5261,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2107,(R Z6114 u88 88),Z2107,Z2107⟩,⟨(R u127 Z3057 127),(R Z6797 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z349,Z4756,(R (R Z7527 u88 88) u98 98),Z349⟩,⟨Z1304,(R Z5518 u90 90),Z1304,Z1304⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z6344 u118 118),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 Z3253 127),Z6939,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z512,Z4902,(R Z7646 u98 98),Z512⟩,⟨(R Z1495 u94 94),Z5732,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2537 113),(R (R Z6496 u94 94) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,(R Z7066 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z744 79),Z5066,(R Z7758 u98 98),(R u79 Z744 79)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116),Z5980,(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116)⟩,⟨Z2878,Z6660,Z2878,Z2878⟩,⟨Z3699,Z7159,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4380 u90 90),(R Z7449 u98 98),(R u100 Z177 100)⟩,⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R Z5307 u48 48) u112 112),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118)⟩,⟨Z2135,Z6147,Z2135,Z2135⟩,⟨(R (R Z3121 u108 108) u116 116),Z6821,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z383,Z4800,(R (R Z7555 u88 88) u118 118),Z383⟩,⟨Z1377,(R Z5559 u90 90),Z1377,Z1377⟩,⟨Z2339,(R Z6380 u88 88),Z2339,Z2339⟩,⟨(R u63 Z3273 63),Z6973,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z586,(R Z4935 u76 76),(R Z7676 u118 118),Z586⟩,⟨Z1553,Z5752,Z1553,Z1553⟩,⟨(R u113 Z2633 113),(R Z6536 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,(R Z7091 u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z761 15),(R Z5112 u90 90),(R Z7812 u116 116),(R u15 Z761 15)⟩,⟨(R u38 Z1930 38),Z6016,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2927 49),(R Z6706 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3771,(R (R Z7310 u88 88) u98 98),Z3771,Z3771⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36931 ok36931)
