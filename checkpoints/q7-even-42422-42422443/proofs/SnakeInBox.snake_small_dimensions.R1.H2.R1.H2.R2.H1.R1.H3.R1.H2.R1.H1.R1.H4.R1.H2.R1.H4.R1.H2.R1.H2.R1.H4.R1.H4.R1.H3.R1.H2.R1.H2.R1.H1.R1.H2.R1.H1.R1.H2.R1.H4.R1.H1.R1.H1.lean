import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s28914 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309941) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 963875879145439276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832722061) (lf 1098983324787834936) (lf 14832722061) (lf 14832722061)) (node (lf 1974385) (lf 936852081955274788) (lf 1974385) (lf 1974385))) (node (node (lf 5033271307) (lf 963877533915988008) (lf 5033271307) (lf 5033271307)) (node (lf 3959873587) (lf 1004379691844468744) (lf 3959873587) (lf 3959873587)) (node (lf 8929206032956583854226) (lf 7231754255613330292744) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1777849) (lf 114361826410556) (lf 1777849) (lf 1777849))) (node (node (lf 10134659219) (lf 954842291477086224) (lf 10134659219) (lf 10134659219)) (node (lf 12953526441) (lf 1004411578487455764) (lf 12953526441) (lf 12953526441)) (node (lf 138003542139083) (lf 9395535884) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023615) (lf 972886383511781432) (lf 2023615) (lf 2023615))) (node (node (lf 86322065875085) (lf 7822176177757792567324) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 882798991828877354) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876165) (lf 134150351650836) (lf 1876165) (lf 1876165)) (lf 3424567))) (node (node (node (lf 1597579) (lf 89619861536784) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 105564793733166) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970471896088716) (lf 1098986074036666436) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577896691) (lf 6936741474914936373286) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887580933094851559428) (lf 138549404860460) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094058517) (lf 945830694914506760) (lf 4094058517) (lf 4094058517)) (node (lf 119311307530389) (lf 9127100424) (lf 119311307530389) (lf 119311307530389)) (node (lf 2072701) (lf 129755660517446) (lf 2072701) (lf 2072701))) (node (node (lf 117108525670547) (lf 102264245534736) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260044443) (lf 122606686879780) (lf 138001260044443) (lf 138001260044443)) (node (lf 1567320846287716436) (lf 7231889365801174908940) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3260675) (lf 972888582803505212) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939724) (lf 105563585773596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 13557555274) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 8117450179329202356244) (lf 15503777959) (lf 15503777959)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 1135014318145765392) (lf 10000343173) (lf 10000343173)) (node (lf 129205167055019) (lf 8043735281518988918842) (lf 129205167055019) (lf 129205167055019)) (node (lf 8191291231262545068174) (lf 118760812568650) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664576213) (lf 114360618450986) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301985295) (lf 1135014320695902262) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 1004396184787566604) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 107761266884616) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224719037) (lf 129757136912476) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429905047) (lf 954855485616750616) (lf 14429905047) (lf 14429905047)) (node (lf 4362575917) (lf 108858027065380) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 9002839847275296391180) (lf 778327) (lf 778327)) (node (lf 3490073) (lf 972891882009526342) (lf 3490073) (lf 3490073))) (node (node (lf 1319055) (lf 963862685005742120) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 860288695843356722) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 11408850980) (lf 16040943787) (lf 16040943787)) (lf 3162451))) (node (node (node (lf 1122313) (lf 107212853051420) (lf 1122313) (lf 1122313)) (node (lf 59927477723149) (lf 119860995244116) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020456222141603906) (lf 122610043732050) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 107764085456946) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035389081661512712200) (lf 981902379597906006) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 9076653869361651826838) (lf 1062972117002059788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 9002839845076273135624) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007727) (lf 9002902918560800620594) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 12482723864) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898730652) (lf 129749620613156) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 1098959680723779604) (lf 1990891) (lf 1990891)) (lf 3326245)) (node (node (lf 4362346525) (lf 119858042454056) (lf 4362346525) (lf 4362346525)) (node (lf 14698537163) (lf 1099000916571226162) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 16375513124) (lf 16980484325) (lf 16980484325)) (lf 3260771)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 1135012667535654956) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027366541) (lf 990895278490615868) (lf 14027366541) (lf 14027366541)) (node (lf 1657395039200723024) (lf 118760409694244) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 11476770955) (lf 1080971124227833896) (lf 11476770955) (lf 11476770955)) (node (lf 133603213631667) (lf 122604673597448) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045651) (lf 6272559592575707807752) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 134153036005436) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013723795) (lf 85771570872336) (lf 12013723795) (lf 12013723795)) (node (lf 67623924949035) (lf 1004417076045676564) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855771) (lf 891789696731217932) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445859000902036996286) (lf 9002947957855609290808) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88521223348365) (lf 954848888547016732) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197728441) (lf 1062942977796333610) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 972875385979420692) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 1089541) (lf 89619861700624) (lf 1089541) (lf 1089541)) (node (lf 1333096278779002888) (lf 131953073193006) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 100949364644900102929465358) (lf 1004418178912763974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 114360350015526) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652997286160605188) (lf 13087653934) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7852154901) (lf 122610043125768) (lf 7852154901) (lf 7852154901)) (node (lf 134704470319301) (lf 118756382900232) (lf 134704470319301) (lf 134704470319301)) (node (lf 68726792364093) (lf 120959835799626) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 116558702747794) (lf 119856431841296) (lf 116558702747794) (lf 116558702747794)) (node (lf 9224227824150619963546) (lf 778276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766869) (lf 101164465455116) (lf 139103053766869) (lf 139103053766869)) (node (lf 3350935) (lf 1062968271932588092) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 113260167282716) (lf 270359) (lf 270359)) (node (lf 15369674949) (lf 14093639762) (lf 15369674949) (lf 15369674949)) (node (lf 1876137) (lf 9002902902068126203924) (lf 1876137) (lf 1876137)) (lf 3539273))) (node (node (node (lf 13221666949) (lf 107213658325016) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981793255562) (lf 116561118134336) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1712209) (lf 1062972121162809418) (lf 1712209) (lf 1712209)) (node (lf 139104664461525) (lf 134151828045866) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892722831) (lf 1080966176089964602) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 1004403881369075724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9002984002601856041108) (lf 14496628744) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664527069) (lf 7231952437086679138354) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330428900450345598996) (lf 105557411594264) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723839311917) (lf 122609103093796) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827023) (lf 8707754992490189996044) (lf 1827023) (lf 1827023)) (node (lf 3473693) (lf 1098997070428012626) (lf 3473693) (lf 3473693))) (node (node (lf 1269903) (lf 95668786282536) (lf 1269903) (lf 1269903)) (node (lf 5436383241) (lf 882803389875388466) (lf 5436383241) (lf 5436383241)) (node (lf 9224444023324234301610) (lf 118758664650788) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424599))) (node (node (node (lf 2751602697) (lf 10940022812) (lf 2751602697) (lf 2751602697)) (node (lf 11142328850567594852366) (lf 9298140915524447191126) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410953392339) (lf 1099000918718709842) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023641) (lf 103366441533496) (lf 2023641) (lf 2023641))) (node (node (lf 88520417976457) (lf 1135024766928781398) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825655849) (lf 122605478903828) (lf 3825655849) (lf 3825655849)) (node (lf 8191327264458147414166) (lf 972880882732335112) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138689183988937637950) (lf 7231970454783723536440) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 13825064984) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 14966636582) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 6789167512429386874900) (lf 1990819) (lf 1990819)) (lf 3522857)) (node (node (lf 10805813393) (lf 954858784151683116) (lf 10805813393) (lf 10805813393)) (node (lf 14698504331) (lf 1004410481391730744) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 891810587452260388) (lf 7584210991) (lf 7584210991)) (lf 3260781)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 1135023662652096556) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611397) (lf 1004411581708681284) (lf 15906611397) (lf 15906611397)) (node (lf 16175194321) (lf 1062958370958917668) (lf 16175194321) (lf 16175194321))) (node (node (lf 11476885643) (lf 107214597963820) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177395601554) (lf 1004400582565707784) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135158293) (lf 7231790284410349322248) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 115461874925636) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 7084306408210998558736) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648939) (lf 122610043224084) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 118756651335692) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969217) (lf 7305793462074738245692) (lf 8657969217) (lf 8657969217))) (node (node (lf 121508719763613) (lf 7822203199355556839452) (lf 121508719763613) (lf 121508719763613)) (node (lf 1153027620231151776) (lf 12819300408) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1958119) (lf 7748461254658811691028) (lf 1958119) (lf 1958119)) (lf 3473729))) (node (node (node (lf 4630585349) (lf 864780748316999696) (lf 4630585349) (lf 4630585349)) (node (lf 12416524425) (lf 8855301946572114755638) (lf 12416524425) (lf 12416524425)) (node (lf 131405666967751) (lf 990900776048754758) (lf 131405666967751) (lf 131405666967751)) (node (lf 16309182643) (lf 6936777503711955402790) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720901) (lf 927848737836482614) (lf 86321394720901) (lf 86321394720901)) (node (lf 3825508373) (lf 1098983321566609416) (lf 3825508373) (lf 3825508373)) (node (lf 134705007239381) (lf 6936723444023752441864) (lf 134705007239381) (lf 134705007239381)) (node (lf 139105067245805) (lf 129756331606096) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1237015) (lf 85764859985944) (lf 1237015) (lf 1237015)) (node (lf 35738222026797) (lf 105015708942372) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766813) (lf 14496661516) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326221) (lf 972892981386952772) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 117658213859356) (lf 221199) (lf 221199)) (node (lf 5839118407) (lf 14765514844) (lf 5839118407) (lf 5839118407)) (node (lf 7315742795) (lf 8117513229723985657876) (lf 7315742795) (lf 7315742795)) (lf 3293515))) (node (node (node (lf 10134560903) (lf 107214597963800) (lf 10134560903) (lf 10134560903)) (node (lf 24741897609229) (lf 138551351017536) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965201) (lf 118761215221840) (lf 7583965201) (lf 7583965201)) (node (lf 2023667) (lf 972878685990748202) (lf 2023667) (lf 2023667))) (node (node (lf 13892706439) (lf 12886237248) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 1004413776973873164) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 6789203534629336137736) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872513900345131228) (lf 9002839868166017318962) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269787) (lf 360472) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 115455096930340) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 801722100888141844) (lf 1925349) (lf 1925349)) (lf 3408159)) (node (node (lf 1564823) (lf 102265856147496) (lf 1564823) (lf 1564823)) (node (lf 180325276237832) (lf 936853737799548978) (lf 180325276237832) (lf 180325276237832)) (node (lf 13429734148749317144620) (lf 13153894436) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391835))) (node (node (node (lf 756683911430455428) (lf 92369915838504) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971407) (lf 138553095848026) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410819158163) (lf 134154915668084) (lf 120410819158163) (lf 120410819158163)) (node (lf 17248985305) (lf 114361557975096) (lf 17248985305) (lf 17248985305))) (node (node (lf 720655664502898824) (lf 16107462768) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772715033) (lf 12819005460) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564384981) (lf 972891877848776712) (lf 14564384981) (lf 14564384981)) (node (lf 2105567) (lf 8707709980683172020280) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 1135023662652096536) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581247) (lf 122610043371558) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 107762072190996) (lf 7852630117) (lf 7852630117)) (lf 3375405)) (node (node (lf 1335331) (lf 12214255660) (lf 1335331) (lf 1335331)) (node (lf 14027415749) (lf 1004417078461595704) (lf 14027415749) (lf 14027415749)) (node (lf 16175194319) (lf 846777889042399268) (lf 16175194319) (lf 16175194319)) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 7822239238048180518958) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062970472298791108) (lf 118760409915460) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1990771) (lf 120960775323684) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 119857706909740) (lf 1155085) (lf 1155085)) (node (lf 3825623077) (lf 1004411577682149384) (lf 3825623077) (lf 3825623077)) (node (lf 64327135043605) (lf 972858892499451912) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 134153572876356) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946361877) (lf 927820693310373904) (lf 1946361877) (lf 1946361877)) (node (lf 138001394393259) (lf 1098983322371915796) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605909) (lf 91268860657676) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105585) (lf 9002893916859104002108) (lf 2105585) (lf 2105585))) (node (node (lf 121508719730829) (lf 102265050841116) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 13154902084) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 972880883537641492) (lf 16040911047) (lf 16040911047)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 10939924496) (lf 2483200005) (lf 2483200005)) (node (lf 32438747488267) (lf 131953610063926) (lf 32438747488267) (lf 32438747488267)) (node (lf 113813078204559) (lf 936859779543466058) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566549) (lf 101166478721066) (lf 8389566549) (lf 8389566549))) (node (node (lf 702640716170477700) (lf 12215148598) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852236837) (lf 105012755988492) (lf 7852236837) (lf 7852236837)) (node (lf 134704738771093) (lf 8707628889501600137224) (lf 134704738771093) (lf 134704738771093)) (node (lf 139105067180221) (lf 134154512400466) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282159251) (lf 10469212184) (lf 12282159251) (lf 12282159251)) (node (lf 8389107771) (lf 107764957872164) (lf 8389107771) (lf 8389107771)) (node (lf 16980353181) (lf 6936804511016068513804) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 1062968272469459012) (lf 3457297) (lf 3457297))) (node (node (lf 778255) (lf 138548935098396) (lf 778255) (lf 778255)) (node (lf 1035945575865442498) (lf 15838576735) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846266603) (lf 9003001981259928535060) (lf 16846266603) (lf 16846266603)) (lf 3440975))) (node (node (node (lf 13355835527) (lf 131952334995480) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964941) (lf 9298140911126400680014) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948497) (lf 1062972121565462608) (lf 16174948497) (lf 16174948497)) (node (lf 16577880279) (lf 8707755008982864412714) (lf 16577880279) (lf 16577880279))) (node (node (lf 44531361882121) (lf 13825761358) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 1004418175020449804) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415315) (lf 7305739390291907379208) (lf 135804250415315) (lf 135804250415315)) (node (lf 9335178535360133824700) (lf 9002857882564526833714) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6107389979) (lf 864791188308672536) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021021) (lf 14967046180) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 891794094777729044) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 8191210140627507527822) (lf 9298023796645367906344) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175256455500754599946) (lf 122610043469874) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484331) (lf 14093533220) (lf 16980484331) (lf 16980484331)) (lf 3318163))) (node (node (node (lf 92368641532038) (lf 837761900606865448) (lf 92368641532038) (lf 92368641532038)) (node (lf 1071961176664260750) (lf 115461539487826) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361344659) (lf 5460866824533992112136) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443449529) (lf 129754720993336) (lf 16443449529) (lf 16443449529))) (node (node (lf 936836693155233928) (lf 702640708586242064) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953443865) (lf 828743701672427540) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608357357895706) (lf 81373255860236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056415) (lf 7748515317645549535288) (lf 2056415) (lf 2056415))) (node (node (lf 85835946946058649289785356) (lf 16107044888) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581121) (lf 12819185706) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 115458653700116) (lf 7852564517) (lf 7852564517)) (lf 3440943)) (node (node (lf 1368227) (lf 12482723884) (lf 1368227) (lf 1368227)) (node (lf 14832722117) (lf 118760075100216) (lf 14832722117) (lf 14832722117)) (node (lf 16040911055) (lf 936849882931986468) (lf 16040911055) (lf 16040911055)) (lf 3506545))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 981890277923356716) (lf 1368103) (lf 1368103)) (node (lf 15906463885) (lf 1099000916973879352) (lf 15906463885) (lf 15906463885)) (node (lf 1657395039200723052) (lf 118759872757796) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5033517067) (lf 981877088682983464) (lf 5033517067) (lf 5033517067)) (node (lf 3959840787) (lf 666607518017028104) (lf 3959840787) (lf 3959840787)) (node (lf 8929206034056095482002) (lf 8707493781512778776584) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153056760913395896) (lf 14497054780) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10403094675) (lf 9663873040) (lf 10403094675) (lf 10403094675)) (node (lf 105565532897448) (lf 909808494965243924) (lf 105565532897448) (lf 105565532897448)) (node (lf 138003542139035) (lf 828739301008506892) (lf 138003542139035) (lf 138003542139035)) (node (lf 1958111) (lf 9002902921859335503928) (lf 1958111) (lf 1958111))) (node (node (lf 103914386186389) (lf 92369446043676) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664705601568) (lf 118758665084970) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443613413) (lf 6936777493816350752788) (lf 16443613413) (lf 16443613413)) (lf 3359035))) (node (node (node (lf 1335443) (lf 107212047581200) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 113261375242286) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472298741900) (lf 1099000917779185732) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16846332147) (lf 97867675353126) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887652990688889487364) (lf 138551552344108) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7852236851) (lf 1004418174752014344) (lf 7852236851) (lf 7852236851)) (node (lf 121510330785989) (lf 801715503818375176) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329366109) (lf 134153707094086) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 117108525670533) (lf 105562780467216) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010609527555859234970) (lf 105014769303588) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1567303803656110108) (lf 7305676342096147333132) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3285391) (lf 972891881338437692) (lf 3285391) (lf 3285391))) (node (node (lf 8117414155484147122316) (lf 8855301932278463594524) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 13556768842) (lf 1728707) (lf 1728707)) (node (lf 1974503) (lf 9002893894868871446548) (lf 1974503) (lf 1974503)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 89620666875928) (lf 13221568645) (lf 13221568645)) (node (lf 129205167022219) (lf 116560715481146) (lf 129205167022219) (lf 129205167022219)) (node (lf 8781650092566125297806) (lf 122610043666506) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980549861) (lf 14496907306) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956875) (lf 864793393975787578) (lf 9731956875) (lf 9731956875)) (node (lf 30239992635415) (lf 12818939916) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406084) (lf 108860778528776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141304224653533) (lf 134155183489116) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963870385950048390) (lf 11274616856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 122608834625572) (lf 4362575901) (lf 4362575901)) (node (lf 778319) (lf 972880883000770572) (lf 778319) (lf 778319)) (node (lf 3522841) (lf 1062968272603676742) (lf 3522841) (lf 3522841))) (node (node (lf 1564833) (lf 11274649640) (lf 1564833) (lf 1564833)) (node (lf 5436399685) (lf 1004403883919212594) (lf 5436399685) (lf 5436399685)) (node (lf 16846250187) (lf 846770192460890148) (lf 16846250187) (lf 16846250187)) (lf 3227987))) (node (node (node (lf 13745036271621) (lf 878301993364799516) (lf 13745036271621) (lf 13745036271621)) (node (lf 11068532865973856059404) (lf 131955623329876) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102158438002440724053245970) (lf 990907373118521426) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023669) (lf 114361155321906) (lf 2023669) (lf 2023669))) (node (node (lf 79724190736521) (lf 14362632278) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 1099000914021089292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 7231970428395444469768) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007711) (lf 972891880667349042) (lf 1007711) (lf 1007711))) (node (node (lf 12550627475) (lf 954868679756480536) (lf 12550627475) (lf 12550627475)) (node (lf 1135012671898730652) (lf 129757338239012) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925315) (lf 91269397528596) (lf 1925315) (lf 1925315)) (lf 3162407)) (node (node (lf 2214797329) (lf 131952670539816) (lf 2214797329) (lf 2214797329)) (node (lf 15772278987) (lf 860290895269298232) (lf 15772278987) (lf 15772278987)) (node (lf 1135039063399416036) (lf 828760191729549348) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342691)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 13825065004) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611409) (lf 1062952873400983612) (lf 15906611409) (lf 15906611409)) (node (lf 1657395039200706640) (lf 1062957271447273508) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 13624254603) (lf 1134999476013858856) (lf 13624254603) (lf 13624254603)) (node (lf 133603213598867) (lf 1004396184519131144) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995624981) (lf 81372987424776) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 108864805060676) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 8855139796094808195088) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 945837291984273428) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407790235) (lf 909804095509135372) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105473) (lf 9002956965054864048184) (lf 2105473) (lf 2105473))) (node (node (lf 103914654638229) (lf 10469343260) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194305118368) (lf 1062972119015325738) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986798663) (lf 9002812830075578630164) (lf 7986798663) (lf 7986798663)) (lf 3375425))) (node (node (node (lf 872488965) (lf 819744752043212816) (lf 872488965) (lf 872488965)) (node (lf 101716168335497) (lf 102266795671606) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929432590) (lf 118760544919622) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 14496874534) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720907) (lf 1135014320159031342) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094107685) (lf 990866691188293640) (lf 4094107685) (lf 4094107685)) (node (lf 117112149942421) (lf 1062924286098178056) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672658419772) (lf 134153975529546) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 116558232961156) (lf 131951059927056) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227823600260169882) (lf 1826852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733455517) (lf 103363488743436) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178765) (lf 1098997068951617596) (lf 3178765) (lf 3178765))) (node (node (lf 270351) (lf 9298086840443081441308) (lf 270351) (lf 270351)) (node (lf 14295801989) (lf 1769663) (lf 14295801989) (lf 14295801989)) (node (lf 1974441) (lf 972891878654083092) (lf 1974441) (lf 1974441)) (lf 3162443))) (node (node (node (lf 2617434119) (lf 10939105304) (lf 2617434119) (lf 2617434119)) (node (lf 1053944578863022218) (lf 117660629778496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583965263) (lf 1099000918181838922) (lf 7583965263) (lf 7583965263)) (node (lf 1135041812513980628) (lf 6936777505910978658346) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11745222795) (lf 1135009371618508858) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 846753702135431180) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 120955406614536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664527037) (lf 7305739413381651562546) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10330428896601853558792) (lf 113254932512792) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311901) (lf 114355585286180) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 990910674673303564) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 9003002015344788996178) (lf 3490077) (lf 3490077))) (node (node (lf 1564827) (lf 7084369471799921393704) (lf 1564827) (lf 1564827)) (node (lf 180325276237892) (lf 1004410480989077554) (lf 180325276237892) (lf 180325276237892)) (node (lf 1941613) (lf 11945787428) (lf 1941613) (lf 1941613)) (lf 3473751))) (node (node (node (lf 2751668233) (lf 13087506460) (lf 2751668233) (lf 2751668233)) (node (lf 11142328850567594819598) (lf 131955757547606) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605092925651) (lf 120960775348316) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023609) (lf 107764488110136) (lf 2023609) (lf 2023609))) (node (node (lf 114908697043081) (lf 14631067738) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655833) (lf 860278798225293332) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 8707709954294892953608) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105595) (lf 7305757431078695960632) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 1135020364117164056) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 860285396503117862) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 97866467393556) (lf 1597603) (lf 1597603)) (lf 3162411)) (node (node (lf 12953329821) (lf 11677319212) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 1004411580903374904) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 936846584397053988) (lf 7449731119) (lf 7449731119)) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 14630469676) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832672909) (lf 909834883244310596) (lf 14832672909) (lf 14832672909)) (node (lf 17248952557) (lf 1098987168514752548) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624369291) (lf 102265520603180) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376418857106) (lf 860288693024784392) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327672045637) (lf 7305577260705321746440) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 14497120324) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 7822176171160722800656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 990873288258060308) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 990868890009763852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105597) (lf 7674728343549600366652) (lf 2105597) (lf 2105597))) (node (node (lf 103914386137229) (lf 95667980976156) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231119008) (lf 14966784056) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2023655) (lf 8707691946493453205524) (lf 2023655) (lf 2023655)) (lf 3506497))) (node (node (node (lf 1409392645) (lf 963877532305375248) (lf 1409392645) (lf 1409392645)) (node (lf 101166412513416) (lf 116560447045686) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858267791) (lf 1062958370959122502) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056519836713138) (lf 6936804525309719674918) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731940485) (lf 954870335600754742) (lf 9731940485) (lf 9731940485)) (node (lf 7852204069) (lf 1099000913752653832) (lf 7852204069) (lf 7852204069)) (node (lf 121510599237781) (lf 972868788104249352) (lf 121510599237781) (lf 121510599237781)) (node (lf 139105067245789) (lf 134154378182736) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3691192343) (lf 819740897712504856) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 122607894986788) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353237) (lf 120955675049996) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 8117513256112264724548) (lf 3375377) (lf 3375377))) (node (node (lf 778267) (lf 9298122869240100470812) (lf 778267) (lf 778267)) (node (lf 98531217821735768159698950) (lf 14764728412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 9002956945263654748180) (lf 7315742763) (lf 7315742763)) (lf 3342667))) (node (node (node (lf 11208302727) (lf 105564055535640) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 116562057658446) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174948559) (lf 122610043715664) (lf 16174948559) (lf 16174948559)) (node (lf 2023655) (lf 9002839863767970807850) (lf 2023655) (lf 2023655))) (node (node (lf 13892968591) (lf 13087801408) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 936825694683004940) (lf 135802102669479) (lf 135802102669479)) (node (lf 12617996332616565440534) (lf 9002812823478508863496) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9445872513900345131196) (lf 7231970451485188653106) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1946378259) (lf 138546786959384) (lf 1946378259) (lf 1946378259)) (node (lf 68723570745373) (lf 122609640030244) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 828743699055018004) (lf 1990885) (lf 1990885)) (lf 3473695)) (node (node (lf 1826967) (lf 7822284270745919422504) (lf 1826967) (lf 1826967)) (node (lf 180325276221448) (lf 936846585403932722) (lf 180325276221448) (lf 180325276221448)) (node (lf 13429788191944845590572) (lf 13288128548) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178845))) (node (node (node (lf 79174032212100) (lf 107213658357800) (lf 79174032212100) (lf 79174032212100)) (node (lf 131403384938639) (lf 138554572243056) (lf 131403384938639) (lf 131403384938639)) (node (lf 133604958691475) (lf 134155385634932) (lf 133604958691475) (lf 133604958691475)) (node (lf 17248985273) (lf 115461069619256) (lf 17248985273) (lf 17248985273))) (node (node (lf 7674566190327676371080) (lf 16107724912) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4362543145) (lf 860285395295158292) (lf 4362543145) (lf 4362543145)) (node (lf 14564376788) (lf 1062968268442927112) (lf 14564376788) (lf 14564376788)) (node (lf 2105535) (lf 9002857885863061717048) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 14362001432) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 1062940778773078054) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 108861583835156) (lf 7315693637) (lf 7315693637)) (lf 3457325)) (node (node (lf 303139) (lf 1135007169977434156) (lf 303139) (lf 303139)) (node (lf 14832771275) (lf 945860937456959544) (lf 14832771275) (lf 14832771275)) (node (lf 16175194287) (lf 882806686598234148) (lf 16175194287) (lf 16175194287)) (lf 3441009)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 100067235512366) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 990906280788394124) (lf 122610043617348) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7852679251) (lf 129756868476964) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944059559947) (lf 119859854393388) (lf 15944059559947) (lf 15944059559947)) (node (lf 3825623061) (lf 909801897895477256) (lf 3825623061) (lf 3825623061)) (node (lf 121510599237843) (lf 8117233999950018412552) (lf 121510599237843) (lf 121510599237843)) (node (lf 16846250171) (lf 114362497499206) (lf 16846250171) (lf 16846250171))) (node (node (lf 46731190542357) (lf 9664036880) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393243) (lf 1099000914557960212) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398294557) (lf 93467883945996) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105537) (lf 7674737350748855124028) (lf 2105537) (lf 2105537))) (node (node (lf 6936696433977169445004) (lf 8855274910680699322396) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 13154115652) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 9002857866071852417044) (lf 16040911015) (lf 16040911015)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 13087408144) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 105565599039546) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532717199) (lf 1004417079669555274) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936101522781798484) (lf 103365502009386) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1171471) (lf 13087719478) (lf 1171471) (lf 1171471)) (node (lf 7852236821) (lf 76972189581324) (lf 7852236821) (lf 7852236821)) (node (lf 134705007206597) (lf 97865662087176) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067049149) (lf 14765719644) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429642899) (lf 1080949679992307736) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 107758515421220) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135028616763703452) (lf 7231952416195958210572) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3490065) (lf 1098997069488488516) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614215221262) (lf 819747494782402600) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 963883583311200390) (lf 16376127604) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726091) (lf 11140382756) (lf 15906726091) (lf 15906726091)) (lf 3457359))) (node (node (node (lf 11208417415) (lf 138549404860440) (lf 11208417415) (lf 11208417415)) (node (lf 33538124849165) (lf 131955220676686) (lf 33538124849165) (lf 33538124849165)) (node (lf 131955422773392) (lf 1098992671106433104) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880247) (lf 1062968270724628522) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389073414974177288) (lf 13826023502) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7010591510958326464662) (lf 118756651819020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 7674674271766769500168) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872510601273245884) (lf 972885283597484082) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537361555) (lf 954863182198259736) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472861) (lf 120959097602084) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990887) (lf 936830091722522644) (lf 1990887) (lf 1990887)) (lf 3227941)) (node (node (lf 1318945) (lf 113260972589096) (lf 1318945) (lf 1318945)) (node (lf 12175328513094792527882) (lf 990889780932476978) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091621) (lf 1769508) (lf 139104396091621) (lf 139104396091621)) (lf 3514795))) (node (node (node (lf 92368641532036) (lf 878304193193394216) (lf 92368641532036) (lf 92368641532036)) (node (lf 1071961176664227982) (lf 14497079391) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056162730178) (lf 630578717038575624) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2105561) (lf 134152767569976) (lf 2105561) (lf 2105561))) (node (node (lf 936836693155217544) (lf 756683904919994384) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 106115288719529) (lf 1004403881905946644) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510733439179) (lf 6789068428839538032652) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056383) (lf 972885284000137272) (lf 2056383) (lf 2056383))) (node (node (lf 85837127537679366701088780) (lf 16912449560) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 70922862534689) (lf 1004400584847409194) (lf 70922862534689) (lf 70922862534689)) (node (lf 6778560549) (lf 14496727060) (lf 6778560549) (lf 6778560549)) (lf 3457327)) (node (node (lf 1400995) (lf 1080966172666970156) (lf 1400995) (lf 1400995)) (node (lf 15906463941) (lf 122610043519032) (lf 15906463941) (lf 15906463941)) (node (lf 16040911023) (lf 118759604289572) (lf 16040911023) (lf 16040911023)) (lf 3539313))))) (node (node (node (node (node (lf 286725) (lf 3309943) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 12885426220) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832771269) (lf 882808887433527356) (lf 14832771269) (lf 14832771269)) (node (lf 1657386792662171728) (lf 1062952873400696868) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9597722763) (lf 11275624488) (lf 9597722763) (lf 9597722763)) (node (lf 7718002739) (lf 105012487553032) (lf 7718002739) (lf 7718002739)) (node (lf 1744981) (lf 666607514057605128) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 120958896275516) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 1134986279256260624) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 1004413777510744084) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 846753699786424332) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958079) (lf 972888582535069752) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 9297915703657241051164) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 122610043404330) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906676933) (lf 7231925398996240449556) (lf 15906676933) (lf 15906676933)) (lf 3391803))) (node (node (node (lf 1597587) (lf 756694357259911184) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 8043735274921919152174) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 909835982755938374) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 101166210285606) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887652997286160605194) (lf 878301994572759086) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3422855189) (lf 118760074706952) (lf 3422855189) (lf 3422855189)) (node (lf 134705007206611) (lf 828737101985251336) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329366077) (lf 114362765934666) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85771907383428) (lf 113259361976336) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029098) (lf 122606955348004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1567320846287716380) (lf 972870987395973132) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3293443) (lf 9002947960054632546364) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615890572) (lf 9298023790048298139676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 13960208464) (lf 1613893) (lf 1613893)) (node (lf 1892521) (lf 972886381095862292) (lf 1892521) (lf 1892521)) (lf 3375433))) (node (node (node (lf 10000375941) (lf 107212852920344) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 131953878499386) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092566125265038) (lf 990902975072010314) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980549845) (lf 120957688315946) (lf 16980549845) (lf 16980549845))) (node (node (lf 9731956871) (lf 12483584058) (lf 9731956871) (lf 9731956871)) (node (lf 65424633258023) (lf 9396019212) (lf 65424633258023) (lf 65424633258023)) (node (lf 8117540287063797563540) (lf 114358336749576) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141304224653501) (lf 134156257230956) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 31337759285257) (lf 95660598984728) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389140541) (lf 111063492804644) (lf 8389140541) (lf 8389140541)) (node (lf 1827035) (lf 8707709956493916209164) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 1098997070293794896) (lf 3375389) (lf 3375389))) (node (node (lf 1826977) (lf 1134999473395957800) (lf 1826977) (lf 1826977)) (node (lf 4765294601) (lf 1004406082942500914) (lf 4765294601) (lf 4765294601)) (node (lf 16846250155) (lf 882798990016725028) (lf 16846250155) (lf 16846250155)) (lf 3277139))) (node (node (node (lf 22541666230281) (lf 837759151358033948) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 1062964968028889170) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896665) (lf 14496972850) (lf 16577896665) (lf 16577896665))) (node (node (lf 114908697059469) (lf 14362894422) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515577) (lf 105013292859412) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 7305757404690416893960) (lf 118211661586583) (lf 118211661586583)) (node (lf 974959) (lf 9002947954557074407474) (lf 974959) (lf 974959))) (node (node (lf 14698111123) (lf 12885426200) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198940) (lf 134153237332004) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925283) (lf 6936723450620822208532) (lf 1925283) (lf 1925283)) (lf 3326247)) (node (node (lf 4362346521) (lf 138549740404776) (lf 4362346521) (lf 4362346521)) (node (lf 13893197963) (lf 1004406083345154104) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 846774590507466788) (lf 1957999) (lf 1957999)) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 100616656707719) (lf 981901273039798316) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832771213) (lf 1099000917242314812) (lf 14832771213) (lf 14832771213)) (node (lf 16175194349) (lf 1098986069003108388) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476787339) (lf 1135014319756378152) (lf 11476787339) (lf 11476787339)) (node (lf 837769598262853778) (lf 12818907144) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135158341) (lf 6567707497755597504520) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 111063828348996) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 756683905188560912) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 1004418175557320724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 936825693676011532) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067569) (lf 1098997068683182136) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506840682645) (lf 1080949679992438812) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231151800) (lf 1099000916034355242) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798631) (lf 7231952420594004721684) (lf 7986798631) (lf 7986798631)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 878301992559493136) (lf 1409359877) (lf 1409359877)) (node (lf 12416524455) (lf 7822284278442500816950) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300615) (lf 118760544133190) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315731) (lf 120957419880486) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940491) (lf 878304194132918326) (lf 9731940491) (lf 9731940491)) (node (lf 4094107669) (lf 1062924286098661384) (lf 4094107669) (lf 4094107669)) (node (lf 134704470319253) (lf 1098953083654012936) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792889672658288700) (lf 14497218640) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 954848892909928580) (lf 138548129792016) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548349) (lf 105015306240036) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 107761535320076) (lf 16980353243) (lf 16980353243)) (node (lf 3244301) (lf 972886384317087812) (lf 3244301) (lf 3244301))) (node (node (lf 778273) (lf 116558702215196) (lf 778273) (lf 778273)) (node (lf 1026937276495052932) (lf 1769567) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131956832239784) (lf 9002947938064399990804) (lf 131956832239784) (lf 131956832239784)) (lf 3244363))) (node (node (node (lf 4765048839) (lf 13086588952) (lf 4765048839) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 119859653066816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465169) (lf 945870277333106768) (lf 5436465169) (lf 5436465169)) (node (lf 7986667575) (lf 6936804527508742930474) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 927847087293972544) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 882782499154460684) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834291348) (lf 129751499767816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664395965) (lf 7674674294856513683506) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10330428900450345598984) (lf 116553870049304) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094009373) (lf 122609505796132) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 1062968268711362572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 1098999269853921372) (lf 3522845) (lf 3522845))) (node (node (lf 1826971) (lf 7822239234749645635624) (lf 1826971) (lf 1826971)) (node (lf 1477224662940811272) (lf 1004411580500721714) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 68727060930605) (lf 12348489764) (lf 68727060930605) (lf 68727060930605)) (lf 3539287))) (node (node (node (lf 92918464454791) (lf 1134996726765027356) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218744414351) (lf 138552827412566) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211795902611) (lf 129756868477023) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577667257) (lf 108863999754296) (lf 16577667257) (lf 16577667257))) (node (node (lf 114909770817677) (lf 14631329882) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953558569) (lf 1004393986301149204) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061472918) (lf 972885280778911752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105591) (lf 7674692312553558081592) (lf 2105591) (lf 2105591))) (node (node (lf 8043618171440365453450) (lf 14227767320) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 1004400584578973734) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 101165002326036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309867)) (node (node (lf 12953329809) (lf 864791188308672556) (lf 12953329809) (lf 12953329809)) (node (lf 129206509461643) (lf 909832140437930040) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194347) (lf 118759201587236) (lf 16175194347) (lf 16175194347)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 6715398561535624495238) (lf 16107044908) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906414733) (lf 936856481008582724) (lf 15906414733) (lf 15906414733)) (node (lf 16175177937) (lf 118761215098916) (lf 16175177937) (lf 16175177937))) (node (node (lf 13624500363) (lf 105564055535660) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 882780300131205128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995510293) (lf 7453151213295266594824) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 120959433146436) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 92368640737296) (lf 1220629) (lf 1220629)) (node (lf 138001394393267) (lf 1062930883168428052) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 1062926485121433612) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050865) (lf 972885284268572732) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572181645) (lf 7084369465202851627036) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 12819333180) (lf 565315) (lf 565315)) (node (lf 1892551) (lf 9002839851673342902292) (lf 1892551) (lf 1892551)) (lf 3522881))) (node (node (node (lf 2483134469) (lf 981874338628845584) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 117659958689846) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 1098987173548294214) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 972878685722312742) (lf 2007157) (lf 2007157))) (node (node (lf 10537279629) (lf 963877534855512118) (lf 10537279629) (lf 10537279629)) (node (lf 7852204053) (lf 666609717040283660) (lf 7852204053) (lf 7852204053)) (node (lf 134704738771141) (lf 8707610875103090622472) (lf 134704738771141) (lf 134704738771141)) (node (lf 139105067245757) (lf 14497235026) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838675991) (lf 864776894657298456) (lf 5838675991) (lf 5838675991)) (node (lf 4094124077) (lf 105015977410596) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 129751768203276) (lf 14832803997) (lf 14832803997)) (node (lf 3408145) (lf 9002956971651933814852) (lf 3408145) (lf 3408145))) (node (node (lf 188431) (lf 119857237147676) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 14967079004) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 990910675210174484) (lf 7181262891) (lf 7181262891)) (lf 3359055))) (node (node (node (lf 13355786375) (lf 1335320) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898317) (lf 117661569302606) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448465) (lf 990906273606893648) (lf 14027448465) (lf 14027448465)) (node (lf 2023639) (lf 8707709972986590625834) (lf 2023639) (lf 2023639))) (node (node (lf 7600842263877932630150) (lf 1135012670153392192) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 1004417075508805644) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856248573974) (lf 6936804508817045258248) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445872513900345000124) (lf 7674692309255023198258) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3959660571) (lf 927837185984806936) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187741) (lf 14497079332) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 846758097832935444) (lf 1876163) (lf 1876163)) (lf 3490079)) (node (node (lf 1564815) (lf 105564391079976) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 1004417078058942514) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 13556596772) (lf 139104396091627) (lf 139104396091627)) (lf 3244381))) (node (node (node (lf 756683911430455428) (lf 819747502097350696) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 855780147877691534) (lf 105013293342740) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361377491) (lf 1062970465587028060) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007257) (lf 14497022008) (lf 2007257) (lf 2007257))) (node (node (lf 936828446616682632) (lf 16912769148) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362543129) (lf 1004400583371014164) (lf 4362543129) (lf 4362543129)) (node (lf 51133398278219) (lf 1098997065461956616) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 7305793459875714990136) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 1135024762163740696) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 1098983323579875366) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 111060607123476) (lf 7315693605) (lf 7315693605)) (lf 3359023)) (node (node (lf 319523) (lf 864793387331960876) (lf 319523) (lf 319523)) (node (lf 15906513099) (lf 945857083193573432) (lf 15906513099) (lf 15906513099)) (node (lf 16040943823) (lf 891813885987192868) (lf 16040943823) (lf 16040943823)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 10939293740) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 7822257252446690033710) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062963874826322060) (lf 990899676537126980) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7852679219) (lf 134154915053604) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559941) (lf 1335340) (lf 15944059559941) (lf 15944059559941)) (node (lf 7852204083) (lf 1004413776705437704) (lf 7852204083) (lf 7852204083)) (node (lf 119311307530437) (lf 9002677715489687502856) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846119099) (lf 14497136710) (lf 16846119099) (lf 16846119099))) (node (node (lf 5704458261) (lf 1134986279256424464) (lf 5704458261) (lf 5704458261)) (node (lf 138001260109995) (lf 105014500835364) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605853) (lf 6789167508031340363788) (lf 68725718605853) (lf 68725718605853)) (node (lf 17248952513) (lf 972886383780216892) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117288054694580748428) (lf 9297996768450533867548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 13289119814) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 7748515297854340235284) (lf 16577781959) (lf 16577781959)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 1080953530431176720) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 8855301948771138011194) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532684431) (lf 945866978798223434) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549875) (lf 107763548586026) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154255887) (lf 1080971125167358006) (lf 3154255887) (lf 3154255887)) (node (lf 7852040213) (lf 122604942032908) (lf 7852040213) (lf 7852040213)) (node (lf 121510330671253) (lf 101164197019656) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304224719085) (lf 15839461484) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159239) (lf 92361929850904) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860077) (lf 122608700391460) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 972878683977482252) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 9003002007648207601732) (lf 3522833) (lf 3522833))) (node (node (lf 1319067) (lf 864783491727196200) (lf 1319067) (lf 1319067)) (node (lf 1035941177349128326) (lf 16375513183) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726059) (lf 118758396182564) (lf 15906726059) (lf 15906726059)) (lf 3490127))) (node (node (node (lf 13355901063) (lf 878294296783290396) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723173) (lf 138552290541646) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728595) (lf 1099000918584492112) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 101167015591986) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035389081661512728588) (lf 14228414548) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925158) (lf 990868890211549196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 972878683709046792) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056879) (lf 9002893911361545863218) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 12214255640) (lf 10537361547) (lf 10537361547)) (node (lf 105565801365660) (lf 120952655151140) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892547) (lf 118757188206612) (lf 1892547) (lf 1892547)) (lf 3260709)) (node (node (lf 2214830105) (lf 116559507521576) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519691862294538) (lf 1062972119552196658) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177957) (lf 14764703780) (lf 16175177957) (lf 16175177957)) (lf 3162467))) (node (node (node (lf 1138699) (lf 864783498371137576) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 120959097626716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8043744303020015894674) (lf 6272523563778688778248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105529) (lf 107764756545596) (lf 2105529) (lf 2105529))) (node (node (lf 5570207763) (lf 79167790186512) (lf 5570207763) (lf 5570207763)) (node (lf 12953526455) (lf 882786897200971796) (lf 12953526455) (lf 12953526455)) (node (lf 138003542139091) (lf 7231790286609372577804) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023663) (lf 9002893914660080746552) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 756690502258327580) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 860288695306485802) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1941733) (lf 120956211920916) (lf 1941733) (lf 1941733)) (lf 3506479)) (node (node (lf 1466531) (lf 1135009369000722476) (lf 1466531) (lf 1466531)) (node (lf 13624713357) (lf 990893079467360312) (lf 13624713357) (lf 13624713357)) (node (lf 16040714415) (lf 1062950674377408548) (lf 16040714415) (lf 16040714415)) (lf 3178869))))) (node (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1080969471201902636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906513093) (lf 122610043551804) (lf 15906513093) (lf 15906513093)) (node (lf 13577380161132323242064) (lf 1098981670956531748) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10403029131) (lf 13087604776) (lf 10403029131) (lf 10403029131)) (node (lf 102816619585683) (lf 74773166325768) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 6124985639985762959368) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 129754989428796) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161191059) (lf 7822122127965194256400) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 936830092729516052) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 882782497342259212) (lf 120410684874907) (lf 120410684874907)) (node (lf 1827007) (lf 7748569360841078079544) (lf 1827007) (lf 1827007))) (node (node (lf 103914386186381) (lf 864776894657429532) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171361) (lf 990885382885965866) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547845) (lf 7305712375291212873748) (lf 16443547845) (lf 16443547845)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 878294295977984016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 116559910174766) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535523139655) (lf 945864779774967878) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 103365233573926) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887652997285959254020) (lf 11678277678) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7852154917) (lf 118756383383560) (lf 7852154917) (lf 7852154917)) (node (lf 121510330785941) (lf 846751500763168776) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329235005) (lf 14497169482) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 954848892909928580) (lf 116557896908816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029082) (lf 1564708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853205) (lf 97865930522636) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 990910677894529084) (lf 3318163) (lf 3318163))) (node (node (lf 270363) (lf 8043708243428550230044) (lf 270363) (lf 270363)) (node (lf 11953940565910645915652) (lf 13959422032) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1974501) (lf 8117459186528457113620) (lf 1974501) (lf 1974501)) (lf 3424585))) (node (node (node (lf 13221601413) (lf 92369915805720) (lf 13221601413) (lf 13221601413)) (node (lf 1053944579064422562) (lf 113262583201856) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8781650092016033906830) (lf 1062960569982378058) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443547861) (lf 129753781469226) (lf 16443547861) (lf 16443547861))) (node (node (lf 11745239183) (lf 13087752250) (lf 11745239183) (lf 11745239183)) (node (lf 65424633159703) (lf 801717705861644300) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406036) (lf 115457848393736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304224522429) (lf 6936804531906789441586) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10330320810210796666888) (lf 100059182366744) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738221912093) (lf 111057050353700) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827031) (lf 8707745985290935238668) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 990910679370924114) (lf 3391773) (lf 3391773))) (node (node (lf 1269911) (lf 7822203205952626606120) (lf 1269911) (lf 1269911)) (node (lf 5436399625) (lf 882810542271004722) (lf 5436399625) (lf 5436399625)) (node (lf 15772246187) (lf 891806189405683748) (lf 15772246187) (lf 15772246187)) (lf 3359063))) (node (node (node (lf 1677860873) (lf 864780749122306076) (lf 1677860873) (lf 1677860873)) (node (lf 25841409253391) (lf 119861129461846) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222074355730) (lf 1062972121699680338) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577896633) (lf 134152364916786) (lf 16577896633) (lf 16577896633))) (node (node (lf 114908697059465) (lf 1080981571400237142) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362543159) (lf 81370236092436) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 7674692286165279014920) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 909407) (lf 1098997068280528946) (lf 909407) (lf 909407))) (node (node (lf 12550627467) (lf 1080969471201902616) (lf 12550627467) (lf 12550627467)) (node (lf 138551351550108) (lf 134155384815652) (lf 138551351550108) (lf 138551351550108)) (node (lf 1990851) (lf 93468420816916) (lf 1990851) (lf 1990851)) (lf 3424553)) (node (node (lf 4362346513) (lf 864786790262095916) (lf 4362346513) (lf 4362346513)) (node (lf 15772377291) (lf 882810542673657912) (lf 15772377291) (lf 15772377291)) (node (lf 7584211023) (lf 882803388063301668) (lf 7584211023) (lf 7584211023)) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 14227767340) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906513037) (lf 891820484734795844) (lf 15906513037) (lf 15906513037)) (node (lf 132507192107217) (lf 118760543928356) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13624270987) (lf 100066497314860) (lf 13624270987) (lf 13624270987)) (node (lf 1089973376620322978) (lf 9127583752) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 46734814781461) (lf 6789068426640514777096) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 114362363281476) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 6715371526736136437776) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 118757188689940) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 945832893064970252) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067521) (lf 9003074058645175894072) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638221) (lf 1134992876326191132) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595545760) (lf 12819251250) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6912794663) (lf 7674674278363839266836) (lf 6912794663) (lf 6912794663)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 837759150552727568) (lf 2483101701) (lf 2483101701)) (node (lf 11342766217) (lf 105565330604086) (lf 11342766217) (lf 11342766217)) (node (lf 131405666967755) (lf 122610043633734) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315699) (lf 134151559610406) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246859) (lf 864791194952532022) (lf 10537246859) (lf 10537246859)) (node (lf 7852236857) (lf 1062972116733624328) (lf 7852236857) (lf 7852236857)) (node (lf 121510599237829) (lf 91268592222216) (lf 121510599237829) (lf 121510599237829)) (node (lf 114852675792889672121417788) (lf 120960238452816) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 116558702747780) (lf 756690501989793816) (lf 116558702747780) (lf 116558702747780)) (node (lf 4362575931) (lf 122607492284452) (lf 4362575931) (lf 4362575931)) (node (lf 14832853149) (lf 114358605185036) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 972891881875308612) (lf 3293453) (lf 3293453))) (node (node (lf 221207) (lf 8855392004271011168284) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 1827032) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 972892978165727252) (lf 1925227) (lf 1925227)) (lf 3260747))) (node (node (node (lf 9597689991) (lf 100066497314840) (lf 9597689991) (lf 9597689991)) (node (lf 33538124898341) (lf 131954281152576) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434513) (lf 1004418179583852624) (lf 62127843434513) (lf 62127843434513)) (node (lf 13798700558169410289718) (lf 7231952432688632627242) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 11745222791) (lf 981890282822516800) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 909804096918732812) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 134149546344456) (lf 1761367) (lf 1761367)) (node (lf 139104127525053) (lf 972878686527619122) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10330428900450345582600) (lf 117653515894808) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8389107757) (lf 115461539381284) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 9932406804) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 1099008065946943596) (lf 3359007) (lf 3359007))) (node (node (lf 1237135) (lf 100066832859176) (lf 1237135) (lf 1237135)) (node (lf 180324605132808) (lf 1004413779524010034) (lf 180324605132808) (lf 180324605132808)) (node (lf 13429788193594314408036) (lf 12616957988) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359067))) (node (node (node (lf 92918464454789) (lf 1135014318951071772) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971431) (lf 131956025983066) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361361107) (lf 129757339123820) (lf 133605361361107) (lf 133605361361107)) (node (lf 2105589) (lf 111063023042616) (lf 2105589) (lf 2105589))) (node (node (lf 114909770817673) (lf 1135026963804553306) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953558553) (lf 1004396185324437524) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 972886380290555912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105583) (lf 972880885953560632) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 1080980466318344216) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 860288695038050342) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 103364025614356) (lf 1876069) (lf 1876069)) (lf 3326251)) (node (node (lf 105563922071696) (lf 963870381587218476) (lf 105563922071696) (lf 105563922071696)) (node (lf 8634058124478159274122) (lf 1004413779926663224) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 1098976173398310948) (lf 16175194343) (lf 16175194343)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447522) (lf 16912449580) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906611341) (lf 945863680263340100) (lf 15906611341) (lf 15906611341)) (node (lf 1153054011731837136) (lf 1098992666072973348) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7453250302387237781643) (lf 113260637044780) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094107699) (lf 891787499385962504) (lf 4094107699) (lf 4094107699)) (node (lf 64327672045589) (lf 7748299118475156291592) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315707) (lf 129755526299716) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946329107) (lf 864770297587662864) (lf 1946329107) (lf 1946329107)) (node (lf 103916399583387) (lf 1062972117538930708) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 1098955282677268492) (lf 1810525) (lf 1810525)) (node (lf 17249050817) (lf 8707746011679214305340) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719730837) (lf 7084387479601361141788) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 12617244732) (lf 581699) (lf 581699)) (node (lf 1892519) (lf 7674692292762348781588) (lf 1892519) (lf 1892519)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 981891930814890000) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 119858981978166) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717255) (lf 1099000917913403462) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389566579) (lf 8707691956389057855526) (lf 8389566579) (lf 8389566579))) (node (node (lf 10537246853) (lf 981891933365026870) (lf 10537246853) (lf 10537246853)) (node (lf 4093943829) (lf 1004384090159480844) (lf 4093943829) (lf 4093943829)) (node (lf 119311307415701) (lf 93467615510536) (lf 119311307415701) (lf 119311307415701)) (node (lf 139105067180253) (lf 120960372670546) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5838921751) (lf 981870486713761816) (lf 5838921751) (lf 5838921751)) (node (lf 4094124061) (lf 122608163455012) (lf 4094124061) (lf 4094124061)) (node (lf 139103053717661) (lf 134149814779916) (lf 139103053717661) (lf 139103053717661)) (node (lf 3440913) (lf 990910678431400004) (lf 3440913) (lf 3440913))) (node (node (lf 778263) (lf 131951865233436) (lf 778263) (lf 778263)) (node (lf 118211393151111) (lf 15839256684) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040960235) (lf 1098997066267262996) (lf 16040960235) (lf 16040960235)) (lf 3408207))) (node (node (node (lf 11208351879) (lf 1597464) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 119860592590926) (lf 59927477723179) (lf 59927477723179)) (node (lf 132505178595473) (lf 1062963868517261392) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023607) (lf 8707746001783609655338) (lf 2023607) (lf 2023607))) (node (node (lf 1187857) (lf 963883583041880142) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 945832893937762316) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748167) (lf 7231952413996934955016) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513899808129212) (lf 972880885550907442) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6107144219) (lf 11677319192) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472891) (lf 14496292900) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 882786895388770324) (lf 1876131) (lf 1876131)) (lf 3522847)) (node (node (lf 1826959) (lf 8855301938875533361192) (lf 1826959) (lf 1826959)) (node (lf 12175328519692063694914) (lf 118759201955890) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177963) (lf 13959299108) (lf 16175177963) (lf 16175177963)) (lf 3277149))) (node (node (node (lf 92368171745412) (lf 878301994170105896) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664260774) (lf 107764958093380) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092909203) (lf 1099008066416705644) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007225) (lf 120958627840056) (lf 2007225) (lf 2007225))) (node (node (lf 936836693155233932) (lf 16913031292) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3825541145) (lf 860288693830090772) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357961242) (lf 666609713080860684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 7674728341350577111096) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 14630469656) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 1099000915765919782) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 114359142055956) (lf 7852564549) (lf 7852564549)) (lf 3408175)) (node (node (lf 352291) (lf 954865381221548076) (lf 352291) (lf 352291)) (node (lf 14027415693) (lf 1004418177973239864) (lf 14027415693) (lf 14027415693)) (node (lf 16040943791) (lf 909828284765110308) (lf 16040943791) (lf 16040943791)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 107214597963811) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 102266258800686) (lf 1384489) (lf 1384489)) (node (lf 1062970472298791052) (lf 1062957271447494724) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7986896979) (lf 1099008059235991588) (lf 7986896979) (lf 7986896979))) (node (node (lf 24740957921293) (lf 1597484) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094058533) (lf 1004417075240370184) (lf 4094058533) (lf 4094058533)) (node (lf 134704738771155) (lf 765686706262540296) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298289549712696230074) (lf 120959567364166) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5704491029) (lf 95667175669776) (lf 5704491029) (lf 5704491029)) (node (lf 138001260109979) (lf 91265840758820) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718556701) (lf 6936741460621285212172) (lf 68725718556701) (lf 68725718556701)) (node (lf 3187075) (lf 8707755018878469062716) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939732) (lf 7822284264148849655836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 14966898758) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 972885281584218132) (lf 16577781927) (lf 16577781927)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 1134996725959720976) (lf 9463472261) (lf 9463472261)) (node (lf 102816082649227) (lf 9298023806540972556346) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125297862) (lf 1004418179181199434) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662549) (lf 108863060230186) (lf 16443662549) (lf 16443662549))) (node (node (lf 5301739535) (lf 1135007172595253302) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 765688908842614796) (lf 1499191) (lf 1499191)) (node (lf 134705007206549) (lf 103363220307976) (lf 134705007206549) (lf 134705007206549)) (node (lf 141304224719069) (lf 16376332404) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642887) (lf 864783491727163416) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 108864469516324) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 8707691942095406694412) (lf 778331) (lf 778331)) (node (lf 3424537) (lf 9003074065242245660740) (lf 3424537) (lf 3424537))) (node (node (lf 1319063) (lf 927833887449907240) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 16376389748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 1062940778772611108) (lf 16040943819) (lf 16040943819)) (lf 3539279))) (node (node (node (lf 13356032135) (lf 89620667007004) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 117661971955796) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618231379) (lf 118761349439570) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 103366038880306) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389081661512728584) (lf 14228676692) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651925142) (lf 1062926485121916940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 8707691939896383438856) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056863) (lf 972886383109128242) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 1080963973643681816) (lf 12550643867) (lf 12550643867)) (node (lf 138551351550138) (lf 122610311200804) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892515) (lf 1062930883167944724) (lf 1892515) (lf 1892515)) (lf 3309861)) (node (node (lf 2214830097) (lf 117659019165736) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 1098983324385181746) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980517101) (lf 15838576676) (lf 16980517101) (lf 16980517101)) (lf 3228003))) (node (node (node (lf 2885787659) (lf 927848736896958504) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 630578720997998600) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 76974940848136) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248755897) (lf 108864268189756) (lf 17248755897) (lf 17248755897))) (node (node (lf 5570453523) (lf 864770297587499024) (lf 5570453523) (lf 5570453523)) (node (lf 12416639145) (lf 891794096455729172) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439131) (lf 972858892767887372) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023647) (lf 7674737348549831868472) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280076) (lf 7084306414808068325404) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 1004403883382341674) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 2007269) (lf 129752305074196) (lf 2007269) (lf 2007269)) (lf 3522863)) (node (node (lf 3020234789) (lf 954868679756480556) (lf 3020234789) (lf 3020234789)) (node (lf 15906611403) (lf 1062972119954849848) (lf 15906611403) (lf 15906611403)) (node (lf 8855513644349823500462) (lf 1098979471933243428) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p28914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22186c36b06190c3e1b5830e89ef14fc27b44d38a82134a26ac54109a910ae2a1842a87b30e641ec43dd87320f721ebc39907ad11961cd8464a0530dcc81443ad873a0eb2806c3712019405e0fc9016a04307ec810500f86e6403a7ffc0b51ffd406e1d1901a9fdb16d47f64fe183da3f827e9c6311fa53e6e1ca8f9a9f2f07f47cb4fc586d63f127e4c5451f9104be1bb812ea03f16047bb4f6d8a623db213bc37704ed09f61bb827c888f1524223424583f60912124c1fb0491091e0fd82468a1b151428643ef87420fba7b2c1fd1ec911062a48440887f152421f44458a92111216ec37505b90b861ba82e085c70dd4171447b874611ea195c37306550c961b9832486470dcc191421b83f2086a10bc1f9042d08760fc821c849707ec125428d83fa0a32148c1fd0521120e1d1848288fb0e8c23e421583f208521dfc39f077d13be2a384ee89db151c27644eb8a8e13aa16dc37505b50b7e1ba82de9ecf0dcc7b3429583fa0a52147c1fd051d0a4e0fe8292849b07ec12643bd873e0ef21dcc39f07710eee1cf83ba89030e8c24044e78a8e139a274c54709d10e361b8838c871f0dc41c7438b86e20e2a28ac5450a2914462a285108a1f151428745138a8a144a1e0c39f07813fe60fd8ff88ad715ac80f4fdf83d63f7a7cac5471f293ef60fe8fbc9f4b0dd47d24f8983f23e2281ec0b51fc11cfe403873e84f3085410d859b04f140ee083812ca073075c38447518ea206ea3b3c8070ecd40de02481248f03201c3c0503583d60e421e0c05f0b420f02819c0cf0196009a818c55d00360862817cd7d1d0a05c46994daf9b5e12442468d9e9b5f36bc24c8f3088ff0e8c23f502d86ee031c097502b82aa05f2799c4911e651d363cb874ca0531a4c19243ad80860eb2813c5ef0bda15b27a5c04100e13cf66dc8f3d091e3d2a812c6ed0dea1b4223fc63108fd408e74c8d81091e3ae223fc11108fd40861d085c70ad9407e2ae801b04350c9e1b98326a03b014c038476f8f121dba80dc10709014066009801b00e1405e029821aa02b167c2cd8708a027098468050118746041c23f500f8d260c9a7e0c7151f81403638b838ea0170e8c23f5009808201da803c2e1027a01da802c39f0b2a0ef2801c1f90b2e085a800c0bd04d53ffe0f483590a723fea194c37306513ff61b9869306513fee0af81a09ff3171c04a824a84f70ddc13d4ff786e207ac1c542579a3634ac12b8d349feb09dc7f9c5fb0bee15b27f8c1f700fe08f23b5c2590ed51c9e1cc85b50e4e3fb27f7c0371fd53fb60fb808304793fae2b983a68ed715cc2d9839503ee01fc01b823d0ed60e9a3cfc7d90f3d3fa62ac855b0d3d3da62d08f689fcf15f42cb8fd09fcb1fdc3fa86089fc717a41b780bd04d11fc6406880f0fe13f8606380f69fbf0d6c7eec71707213f6e2f485cd0c0d3f660f683909f6301fc7d84f7b8ae23dea7ebcfd10e261c2207dc66b0cfa1c2207ac0fb038203d27eac0c901e53cfe7ea85790aea3cfa7eace0b0ae238327e9c11109051dd640b87748e8f203c3a34fd18d1e1a342b64fcf83da031c07c4fcd8b7e17fa10cc1f904313da60fc8f6887270dc438d82fd07253f2e1b8839289f3055c27c44438a92034c2214fc98d2a11bc2884fc783da03e27e2c68b02b20c327e1c3730d363f062f687089f7f191436a4fbd8c62044414841a5818e07b407841a3834606f40d24faf8a9a3ebc2e94fbb8be6185a7dcc045032604927dbc7150da13ed63f3875a9f671a8c2e94fb1805603640514faf8fca20243ee4fad8b6609642e84fab817206040c481d89f530c5c0ec4fa78f361f9e40187e69f47063c07480b88ed73e8c3b54f0d9bf60a9c7864fa58cc2050416f47ab8f563e8e40487989f43005400680729f3f1eac40487589f3b005400680eb00e53e6e2bb803b09320e9a7ccc6130c1a1c227cbc62f0d3a0a4a7cac661028213aa395c7ab10121caa7c9c6630cde1c227c8c4531f1f17c430b4f8d838206fc13d86fd05c104be2f9827a825304bc007812880f7022405c407980f6002c03c4f8b8cd219ec3844f898b2e08b4168805b04353e1e7c081249f0b16c42e94f838ada17fc31187089f03040c08081d8888717f42214f7f86ee09e236dc5490bfa111a36cc6d90dd61b6a7adc1fd1eb51d962a484428e531ca43b247a390121eaa38fc71f0f453df6404876a9ef71a942e947c58172007409247238e461f127bcc7ad10061f0a393c3db0e4e1db23d8c5d30f5620243f2427586ee09d2393c7270f613dde25b8f748ec720243b14f75873a0eb27b9c107094204b239cc7f70e713dc609d813f004d3dbe09e8139004d0e461b883909edb1a440b085109ed715f430b4f6980be086a7b3c35503d60e421c1c36907053d9608282909ec701b403780269ec3346c12f8e469ebf34046ef82591b813d7612f8d369eb7041431382909de707040e481a0840307cc1004ed183f2156c144821c852f0a5c7798f5b1c0e0a6476c42979da20abc14b82ab1bdd3d5e7ab82af055637827adc29d056637927accdcf054e397a779cef31da33b4415182b91bc53b466ff829f1da13d5e6e682b91cf53bce6f88ec7054e3bca7aac05700b6076263cc045025900b60168c79005600bc67b4c79805a321401a8c78805b00b4019803918f53d4e13082571a353d4612b825d1b81) (ReplayFast.packedGroup 6 0x1c4c3228682a28f030c0628026a28b414c1c2430d82aa1a2418651438cbe0b8a164c64d026e0b228a0c1ed227f0c0489ec71b1f95127e24f84ee8e931fd43a4513b8a3a146c53251399a52097c6e64cff82ea05dc67f51379bb63af412f8d30a26b050427749ef826604d44f7410b821e042c0ec5133808601da898c46909cd3fee0d08ffb02ba092a897c00d002a01da896c37302be0762895c15f065144a60b083e70a25449e37586970d363dac2b651258a6a02dc0ad8026a18309242fa90c0a24702d407a51218bfa034c222511f84a22c9a88ec15d20bf033482f511b9b9e34ac1288e3aa2330cc4836c23720d9445e0c58f80a22b43e414b5113861e0e0c3c2878ca2230224856c5bd04911dc61ac90ac8dbb08dc19882630ee21dcc3ba879104d21b741c1472182be403a142c1e71fc61c443ba878b07090846067821104f50a0e14282830e421c8c232510f83be04640338737029d443623484eaa1db17f4876510b84ea073c171510980ce0532883c5c50495441631c8ec4a20704640ee817ca2031a1c35750ff854e333a87ec2931f2e18c428850fb808201ca0adc15b0242067287cc105051943de0a084eca1eb120c26550f3999a0f1475046e58f6a1f1c372842aa1e340cc13d43e987d211a437a8510a1df0e8c1d0850ea1db034c13d50eb846e3f8a1f4c4690a1e13ac1f48f70a1d3110c7fc903ea1cf010403990e5802e0492870c3e121c13f0638681df0b9a027c7e05089a1121ee2871c16503b1410e82180dea1c31bac37790df8a2643760e48764a1b70bec7e586ed0dde434a3a6c74d02fd4366022807a8d5b1d3435650d7808a02e227bc15709ed43560e48512a1a3082413b82750dfa4342869c20904f643460e782e0a19f168402f83bea19b08141748e24a07f034c81f41538e621e8208bc11702a5432e1e48ee8a17b15fc85e50c9816a3f52850c3732141431e0208fdb004d43160e480f8a1871cfc3c78384a183171c3b250bf8b3a0efa830c69120c142f62608f74a1770414095417b823605ea85cc38302fe1d2c3c950b784220a1c01350b58e3a3f62859c15b02ba009a7eec1ed1fb91b9637284d4a1631f443db50af80d21cf239bc73701bd42b60af8ffca157056c090819ea1531bb437a86d6a14f1cc43f550a5846e38ea851c6590e1110a62f58428a1431a5c193862b8c561c2284fc1eb0e3a0e4284ec5eb04d1426e01b80a6a133015403950978d360ca21e8c7a707a1425605e80dca12716f412350918b0e3dd2847c70f211b0e0c35787ed0f19422e10482e1039e04ba844c7c909a9421e03380dea10b058483040b7816e048c0ce5081813e420282bc71120ad420e13a827b0bee092a39bc73f0e6d420605e823701ba3f8c399c7750e6541fe1c08741029941f67b782e0a0f7030421550798d3a14520a9c15302f941de1d8864d026e135283ac0bd20e70e0c82980dc85171a5c1455071818a03e2145c16305160caa837c5e920af415c825860690271d1c3a8474d8e9a204a836c1590d160c3a692cd2504be396a39cc17f0e720372835c597043141a62ca843ea0cf058428950658bce10a2831c1c901e541861f085129f6b3ed42e9505f87ca025a823c689101a17a411b87ef0eea1e0c8238268a0bb0f8482dc16b0d3a144a82cc11b02f9182e37e84ec8c0b182c36e8604a0af078482ac7110705414e39d8792a0a3031c7bf46498bc21924368504f818e4102826c5e7076210aa825c7950ff51d063a08792a0930ec41e8504783620c3a822cfdb00e9410e3da8732a08317cc7bf503f8bfa3dfa809c5eb04d51da63b487fa8e7b037c39e86088e731ce43a450078e461e72800c68709ed3fd63f886ae8edf02d40ce47558ede1d527f5c4b302513f9e0f58fca9fb7013c02881d88fc306ec3f04fc181ba181c39ec73d0ff53efe2f884449f6700540384fb19ba215dc6f04fab891a35c27d1c5f304ed3e3608886310525206e00580170259206635685710d5d205e0228faa84f307e413c481586ea401a407c3771fe920363868fda901315c47d948078d1e3f02393c0830e4d201612e901290070dbc80047ff83f23f9a3fbc3951fd51f6e12c8fb089f314fc27c47d983863e323dec03f1f451e5e3898fbe870b0da41c2426986de09a211ec1f7047908ee0fb823a87bf0e641ef42c986da0b22103c1f5040d09ae1b7826a87b70e641ed430b86d60c2a1c0c36907010dfe1b4837e86fb0da41be43a7872a0e9a231c39b08c50ece1cb83b288c30e6c23044678736119a214c54308511d3e3cb874e8f2b1e5c3ca477f8f2e1dfa3b4c7970ed11d0e3cb87428e7b1e5c39e41bb8fb606ea3a5c7db0e951e263ed87bc8e771f6c39d47418fb61d023b0c7890ec11cc63c4873080131f64004472f8fb21cba3fac7f70fe91eee3fb87ba8ef71fdc3bd47738fee1dca3e4c8070f911e9e40387a68fdb203c40647d1901e1f423c2c80f0f091f7e40b87de8e4b205c39247cf902e1f3a3e3c8170f8d1ed640b87b48f07205c3c147e38fda1ffa3ebc7ed0fad1f5640187d48f5b200c3d6472d90061cb23abc8090ead1f0640487c08dd3206437447e190361ba23efc8150dd1193e402864e8a9b1f842a647dd8fbe15323abc7dd0a991d563f1854c83771d540dd47538ea606ea3a7c75703751c963a781ba80131c9400447218e42)) (q (ReplayFast.packedGroup 6 0x18cc8134ced99da0f241e38f2c99db33bc1e18ceca45f071c0df819ca2b3005c09d9158924b2494226845114b52496492844b125548b62df83eea45716dc2be856ca45308c403c52278a6a14bc24052258b320ef2911c05903b1083610682e0a4431134523521f9d5a332406c8d309dc33b846c4829f1ab93b8615b82a11bd936a60f480c503b1361e6c382a7054a36a26c3cd87057a3b82546caa504462a3290ec1cd0396486e3158292a433152406481d8a42f07940a4499f8faa1f0a4b1c99f023e04644b1499f926a04744cf52158bce3f92909c5f50ad9484637b8764a41f17343868606a41b02fc22785e70855478e1ed85b1084a478c2e8520b8112092a904c6ef0dee1b42871c54521c543260f490c8a40f07ac1c7520583ae071458e4b8d989647245c65203857a0aa45974a2581fa2892900c19321b147fe312848296bf2af40b98b5e973f103c5a64b6986223dfa1e0c5470a922e7c1e08b68a3fb0d6436a51fb820a04b28fcc19321ad47de3228366a3eb121427951f3811209228f8c05322652b460cb812895832b048e48ad0a3df0bd48f6c1490e820e02624cc4909ea319a8f5c25502ee029a8f4c01d02592e2e12f8251171546162a29184a3cf041409251c5832e151425f91c4a3cb16f412551e38c02116a8f0c5470a922dc41e08c2ea3bf010411591aca3bb151c2a29198a3b70a9c5ec51d98092475e2c28f74a3ab16f42f151d38c4e474608282929783189c5e0415384b22dbc0a987f6934f15142a4842709ea269a8e7c7ab0fed47362d887c30e461eb43ce83dd00021fda8e5c55b0521464e25591929013096440451c98a8a15248e3c0950b8e0fba8e2c6cd0a75470e3138292a383005405c51bf8a8e13ca8dec31106bd46ee2a385451fa546e6188835c978f00f45e351b7809212dc09551b5927225dc28e897aa13b030484e51b38bbe116a8d8cfe507090dfe388837e9fcb3f943c851af81ae116a8d6c05300ed46660838482a327151c2a2918b820e11f27e9c3a31fa5461636781970a7545fe02a83baa2eb1a740b58328a11b1c3c343908ca26b12a41d65063837a418a103c04d040d42e62cb8b5a9947094465c4c8599460a9c1548c849947323415e8ca2a03f02042d891929fe30c447fc4fed8d4618ea640c31105960a32638c6910a1930d604080a29857058428a4bdf8caa13ca5e0c31105250f6e04085b107b52d962d982591fe12d6e165821a969f1a4c3694b4585960a4259cc66122691ec604085b10f620f6a59ac035005e3202591d007074d2c6601e857b074d2bce593870715e52bde0f090b895e72c6457b8af3057a2f7a58ccaf7054e0a9458c4af796462bcc14c867715ed2c8e15282b10cee2f02572c5830c95174e2d985d29573160c8ba4a418fc61fa2512c4f508c91ca639487a08e0f30ac55c918506e60dd41bb8371051a43e4147801d0ac2189c1268b23166a0d7c5a78b3915ca123c37d83730e0e1bcc1bb837106ba06647b68b5b09961b442018b4509ea2904512823714192cd65b28ae505762cd2615cbf315e20af46158c210d0231c2615c37306ea0ac46154bc7978e0802615cb75180130861b9837516e92fce1b9837521f12f9e2468bf2978f462c3af4b5584be0802404c5b310112cb68bf820095d7014c87d476d8eda1cbc5b74727884e1c9a552caeb06ea0ddc801822d154a2d545988b2d15c92d565528aeb06ea0ddc801822d234e2d5457b82a517812d5615891ac967f15fc25a8f74954b2a9459f837515d60ddc801822d05662e4259fcaeb06ea0ddc2cb821d0016400c1179199167e3fb459c901f16a92a961ba8aeb06ee165c10e800b154a407c638801700162ac6260812a954b2a94575837506ee400c1168b3917ce30847ad8299178d2a96575837506ee165c10e80170016400c1178c2b156204ac25c8aa49857466461583c5186930ae1ba83770b2e087400b800b23320f1461584b9025546b614c91a715e53fb61e28a84965b0a6c8d38b2c8eab16d43aa8fec847b3df411e519586e60dd41bb8247232a09128d5c0eb21f512b63128107095a402a8d4c00b002e04aa8d3c37306ea0ddc8d2c28f051a156c8d1c0170439468603f80a2a33f0dcc1bb919d8b8e0254126519b8b6a0f6a8ccc37506ee465e2d0805f043946562ac80150439464e3ac875f0eb61e8c39787e707b6028c22785d0a31302048c4519180aa0efa8c7c081014d463626b84f2a3171e7c1d351898ebe1cbc0535187882a06728c2c37306ea460e088863105294606024901ea2ff1cb4051517d8fde18228b9c37306ee45ca8bdc37306ee424a58ec45901ed2bae5758b1c96eb189c1474b6f80fe029a5b5c01d02552bae5758b6b05320a9c5b7867716e91cb6396875aa2c30dcc1b89161025142f602490bca2f316047ba5177808245aa63cc19518f145d631286c90c9545ce0448244a2e3135c808516f89ae45b62ca83bea2d7041c09551698b0e12d41d64aeb86e60dd414790f90c4e2bac15e8b74a2cf1a840b78360a2cb01247ba51638b020eb28b0c64506c1457e1ba837722bb014c10a4fbf88ae3efa8adc71120e7079c83951598ab60ef48aa515783f607e413b515588ee13ba315c62f0c55454e34486aea2a3363c78482bd1bf1453e2f484510c1110a60608428a29b02d40f481a0a29705ac34e8510a293) (ReplayFast.packedGroup 6 0x4cbe08884c8a65b37ec1528ecea65714a436853299f1a2ce282cc51f20b14c9e19b83391349288e05f80bd14454c9615b8daca6474a7c0135321820a4b1298fc11109014c766fc82b91e114c6e97b84ee876701341d95319807e01ca98bc52709061322910d22112454c5665483c71c1d4c4e08384c2a6233f2c0df82e0a61f113446c530da5ae0b8a4c0c6f70dfa26023fdc44b12d11d0e3a187faa53f1c143818109253d4a360b3928c9dcb3b9414f8e169dab380476a82a71e494c2e0948112a613189c1484f4181921102236c46d09d53cbe2e0824c99db33b46788f2f078a3d02983c51b14994c162cc83b8a4d306fc93452ff8a9e4bfa955d2b325554c0e1978343068a267296cc1bf25b14c064b281dd13414bbe31392eea5ff15442ff52fd8dee1bf42b3863308e6009a043c087010a0762938c7050e0609bc13892709f531c1438192e925523ea297dc10d25f30c4c14652f780b20ef297ac5c104914bce04881d89e9f3d3c1598e1aa5e3047c49c50c5837a4312977d0db09914bb6293850ca5af06fc96b52eb802a0ef2974c5c1048d4b9e0288142a57b3f7c422510b8dee1bbc36984170da914ae29592bc8f9307ec0fc81fd22150f3622681e300ce0f323dcc6cb0c95134e2c8924c879b0ec409a907b0f721cfc3d387c9028e0f3424784d2a5cb16442d652e380320ef2970c1f904650e062ad85610bfd052608c834303ba0e043c787930e7e1d2c0a452dfa5be14dc0f48459016a177c9308423248613040ce52df88b202d429c85df0846458c07a52dd85be0b7409e8218a5b7059c12446418c82498637b86ef24c14b660e780f882b702d429a80f501ee490c0ad819d0082451a96bc1cf01ed49862ef9260a59b1bdc37e8289259a0b8a96ac45901e94b4e23584eaa5a306f41c852cf8bbe1b42966c1c706554b2e0f480c9016a115407b52c988de0f8428652c78892448a962c04502494b0e2db85e2a58314d40d152bf83f207f416e417d8b8247ca0a4c17d0291484e2fc92129b4b13cc3414d9f9b3e36941e28c9893e70bbc4f951ed85ea47b24c3c351130d4af62379230a3db07948f652bb85fe08ca95ac4f125694ae631f8682a56f082417f9296a3db04641a191eca56b11ac09fc4eb09ce04fc1de52b387460e7c27350db83fa0e8c318856c8fb30bec86d82090fb14ac6425884d0ad9227e44e889f0ad94abe01f8076a55b0aec70e494d8c621322498c1fb03f2495a054c0a9129a047c49852ab9ee213b23e5c4ed0f96139a954c08d0491260628a81c709dd193608e89808857030409b842a86171a24185442b8762193421545318a62419a936c311048d42260a082e2995b49b484149af823204744d740a9823202a2642cc8519591f3602a84408857422421547cb8276120226ac1330762193426a87cb0f9a1eec3a1904d03560532953c1c705c5361e3a092169ab3361c6ac5271a4e20762952c03d074d4a8e2258a46a54302cc7b7529f821a076294dc0c925354a762258a0aa537021c0459219250211021d9c58f07654a660b5816309014a5e0a082e0a52b10ac3da87a4a52712cc5685291a46a49fe00b8072a3433f2c0f58364a2031bdc37783590dad081e2c782069233114422589189e733bdc66d83c51dfd334e086927e8e5b00d439691a0814b00d4052872d8e5a08023a6c1570e9a440264eccf31e720f147a14c85990a32741528cd29f3f4a0c28941af9f3e0f720a7c0390401052e0a781a9029505f60d7817ca51f0ef40678274a4974a1402f924aa51b058c7b1528b9c2e0ad46ad507f80b6086a709c681226d37a60f2907e9ab3384c6ac82a91bd149e60439278a513014427752878a5a1b42942c05f043149b6065926c995b32146565271839249c413a528382d605841b2528180ba137c1df527f86260a4a93ec05300a20b8a8e0c00b238149ee17a89bc938337cc4e08ca4a4f3061c05c5265808a49921e8c3d10f7149de6548e09078a383a93ac7c70f4949ce2188df580be40124e0c3c51be926fe4e089bea4e30c5c0489082a4df0c5c12549c187622702936c08904e949ae0c98128a4d3073c078526783da3f2a932c1930f89498e00e80b8a4c314cc368525f8216120a92ec20905c102a608e8988814b02a400080a4a4b70154802525983d202d40785257818e09d292ac26f0bfd27f692a8345065e27f292ac9f506722822929c1bd039203c2928c1090521493e0f4819aa49b01541de524b8bfa4892924c431244925fe4ec835312fd27160f480f092fb27144be834b1379485622892148eab0e643aa51278dee449a85bc1fd216d47ae03f91ea9fdb15c47f6506f8e2241ba823c33d208d41d60f39074a4571644915521d821a48725aac03516a928962458a24a48f00dc1d34f858ae63e1205bc535016d19262998648a48b079c84a504d8896413211dc25904752ae62528ab8a2e31c747e5420d827a0832864c455219144d62c39134966b00f459a51558cb24552186c33f061944a62509170a10b14bc89450618a5a41827f7c52f21090e561ca8fee9f7f03247df4f6d8a8a3db2921c1bd039203da920c1fd03f648fe1af923d86ce057c195423b80fe16cc11d523ba106091291ccf81025948de1f280cd088148d6020812aa1ef198487b52338b22164c384523182c21442796c929089a295a677c6fd0dee))) (q (q (ReplayFast.packedGroup 6 0x14fc5d444618a7e150430d8460805300a45cd499f8a7e150430d848914f6267c2304a7b8a7e1a8c24485208adf022c01340298aae15542a9856f0a9e14f41e483c3278600a45538c2d14f62d5c92d8055007a309c62f938922ee0e9c7cd848509262c3c80d8c6b0082041c27f8027019a07640c6903aa2ef01542ab85550f321e8c1eb8c41057a2c3c020810707ca009a014c5530a9e14fc0148a87152e00f46138aa12252135c54183bf09323e6c00b879d20161f5c24d8ba91555309e29f8541239900a629f854100522d0401e9177184e4736246861b27821fda8bbc2bd15fe12848bb4ba98d461482014d25b0052153c8c884d7175100a602a85570aaa15bc29f853d0a82123430d84610e4647343ce83a71f360e54014803d15ce2aec5938b47011610e4039802701d23e029e1c57d0ade153c29f854118662d845568c6d232200f426b8c65091a186c1d393c1a00e11829dfc08501161d921ebc5430a7e16c41eb53bd81020f629ddc1730a454ee63d187d2a76f041c01353b58e2e0e329d9c5b107b94ec631e864324254ebe1ba86570e114eb627292189eab169c2d1856c9bcf3d5410e4d859bce0af41538d84a757197427653a98632441a6f3cd570552379a9cec5f3025e4e7413b53a78c560a3a9d2c0150196086c09753a380ca32129d0c3b114b126ae1d889aa8c5318b43148708a73f1964384862d09dd4e76065824aa737165c10d53998c461884384539783be0d4c04f817ea5931a5496453958d260caa9c9c1e706920e0a9c8c121024640ca809c7191f752fee060901297f32fec5fc81d8a71f17ac10288028ca7194c328856c836b0e140da878f0e7e44228a2c1e722891cf60f380bf0e22179c227873c8e5730d439583daa28b451406f538d8e36499a884c1e322111d063a0933aa7171c4c368524f83d2493c367819c9e1b3c34767538989ca01741df53878caa13b29c2c04722f14e0e2dd83eea7031674384537f878a3a629bed0cf04f617f4982537ba2ae009c819805304f509f60fc827ca6f3004400c8074a6ef079c9af51ff87420e7421044c5899a47fc262537583ce0e0a90ac1e70e2248541c140dda28a03729b9c3a1073a158c2aa85e308314d5e9ab8e92a5c7157c97153718ab64bda6b8cd711d2a3b0c24c8d7c834f1a240d3536f8a9e15642f1536d80ea013c02a8444a6d70ee41df80590ec94da62dc85e2a6cf14dc36c51138a661b620d8c5a70b463f420d3c331046e1c442f481a704d206ac0d89112834f1ddc3ba87850f160c3c0d390548efb427421487890ef94d562ca85aca68f16e407d534182e605dc6b74dc5873e3712969c2f905da257295bc9e50a3a260a65ac5c119694a5e0ca9354a513172c9a052858cb24b4a925c657256d41ee2f5907aa2b319648ac4b558aea2d52295c6950a5514c63488530a2ab198494b50af8b424a12842c13b22a91c8634c908487370d64390428387360a0a1f4d0ef07d13d8622890ae9ebf0154944459b8b36492a4dfc221137d3d4e30693469b8b16642b64c9f801e005c03b499b993e266a690cf5f1b863d841288d349a3f16442c085ac9a0b341412f82591b89341669082531a0d327e7a98c9f1a0a094c68f4c9f84be327a9b2c011003201da3b4c76904514d4e2c885fea4ab3fe420d50238b3210dc9264fab80a64d6a72dc5210f371f543cd4e37a6a63eac8114d719c6e36042498d709c6f125c24a8e989a4b349472d4dc98c2203d26dfc0c701e1337e2cd82168c0f181c99d4cb58b364952655ccb51bfa36fc6554cb599be36fc1108cb499bf337c1118e369b7f089c1128dbe9b873d7c1298f60993f09641308dc298f7327c63d4d259a4a372412c8d10993f096412f8c9e9cb7396c6a682511c354d8e2cc84310bfd35164fc8d44a6c327544c1834713854d7e3039054a33727540f089829b2b278c22589da8c0f412c3034d918106466a503c98d140d36366c68d95091a3642657c227195d4d7620986d0a6b7166c10c4fb19f6215e42bd8e989e17139428a4ef99df212642478f0a9df33bf42488ef8a6b3390c1298ebca6af3afc24c8d7aa6ab0114253903aa6a7408c24884991d214d466668e9b9942094c65b4e8b9d363a3c7458cc09d373a6c74583c319853a6e74d8cc49d170f1c1e48e8aa69f389465e82231b994d366648e2b0446376a9a5ce9d1d260f146645343a6863ab29a4ceb104a639029a3c591194715f42d649fba5b2431407c921925ed0cce19989fa98fb27544c1833313a131ee63e825318f5320e6418ca3195534961298d24a68b09bc97a534399920f24749532383fa4c8a7dac25f1f694c7e318931ea68315cc79f4d459a8a268274dc3c51d354cc67358e6d078a32f2879d0f31d2d391e6eb825f1a5d38167238e049ea338f41298dd09c7f374c1298e3e9c8f3d44723824f1bbd4c0612a8f531c8d395699893009c0b38ec74382531b9d351651d833b140927ee0aa8af69337351472a82511c0926364fd898d0662266a99fc6fd0b3204fc982533d83ca21526d8cdb1091a3682951d2a3149d4cee38883848c0f1c443034fab9f5635e24fcc9f913320cc44c55339882e03ca301c7110c054cde3888603266b412c82a49fb868e0ccc4fd49f9868e0ccc4fc52a1815a4a82396c2510e594b6e81492db201d4cce0df81cf01e54cc60f281e11271) (ReplayFast.packedGroup 6 0x156c2af83b514f12c2e0b2802695ff197423ac10f08ea15b41f3850c954330b41e38aa688eb11d432c813e94f3484c21f844507d6073c9d5856c949b30641e18c2c94871bbc2f892e504621a0a26fcc1907922a9a26ec1c7039e484428a44d987c21d92186c1c9087214520dbc4e909ce073c37e8444805300a45d6409387c615b2014c5430a7e1504224809309b2299c52b802909ae10fc7a085f11252114453740298892024c2a1853f09b2295c475854114ce23b41868029177a14f452984dd076a06dc3b281c903820754064892908a229bc26f8b511fa22bfa26fc5430a7e295c24284df14863dd4023819d08221c647c84a439486305c24c8b0a9487123461544df8a7e24a48c0897700ce16ac03c8aa1091a2a520dbc4d90a7e1124049854114ce150c52b8a5309be137447588ed00521bdc38285f1242610f4537863308a224a45fa9219253e06dc4da815d148643220dbc53f09b2150c52b85f1005206dc36f897723da29e45264bf58a7e06dc36f81e903da26d452691ed12ed2d4629f89b5090a29c429d851f16a1294e21f84410dfa073c27744d989b2024c014854117ea294c1d18c0f18e229b447a8bfc98e31364049844918e214b44c04c7194a60c34242918c981f15042248765087e072426b906114d9294e5fa84d9012600a42248c0f14ee0e7c529876514fa072447a86910a29294e04986f70a2a112426c8bf5181e29dc2f883b7101600a463884510a5a24b447a8a5298e3024c26c85f117ea1124405852d14e530ae2488afc981f112440585410a5a29b25fac30d150718e45de4a5382ca05a40de839f004e02cc7ea8a439ec64d524c0c43f08821bdc86a480b8a1a143c37b90dc89b3150c5de830d09b24f5a294c16b20f11366049852d0d22143428981cb0a82150c52a847509b21a4446d88d90a7a19ec368922b0e110c3604985430a820c34405898114aa294c52e84690a5231c24c0c5411506202c1868093005213c422488dd11be299453e8691242611d4296850c901714fc2a0880b14cd0c3629f8bf5061a202e2788a60861b2fd42a1830d09e2294a186c4490052024c5fa830d0eca10fc0e4839f09ae29f428786af8a4e2372186c09317ea1bdc186846925d90c362f886f70dfa1124014809317ea1b8c36f88dd11be298c909845108ea249c4c0850d1856145431980c9076e145c4d681bd02d205ac13f932314860c34059833f0f063f5440583ad0d5e172c20e4bfd88ea484a5fac5411507297c2a084490126150c52a802915061d9421f80d122d92a0e2a088e30a86295429f8a6711ca1bdc909846f25d929f621f876509ae0ed40e4810f0a2929de4c0843e821f1a5434c856c8127150c2a0810f07c2295408783e107ce024c0148bbd0a8614f446c84f10cf6294c53b8a7d15062d46631848d092230748c08b1295070e845a84a778a86043c1f084f114a619ec46c83e7074200a45de853d0926122424b8a8314ee305c5a8c50508ea4f5257fc7150e1128de0648444821f024c54b83a100522ef42a1853f0a7a13c44bb88eb14ae29841f186810cf6043c526837114f217c42d58f5513c218a43158fa5146e0bc45fa848917f929e629f854314ae11245378451125203248a085ad25ca29e2087cbbd01262a5c278853f14c21a042a18a5707ca23ac4bb83a116a224a406493cd021e0bd45fe410f80522ef422484930912125c5418c1715fa135c0838445021e303a541c3ad23022a0c58583c709ae2bfa9e6c53f09e2298447593cd0c7229c25a8c0930a7e23ac4bb83a1177a06dc36f80d708a2019c5378b51279a29c43538de905f216ac4f053cd8e32177c0d886d096a32aac2d58078952f14fc2a08a66812714fc2a0809314ce150c2a083e114a9024e1fc8093173529e62ca8444821f14fc9728a6f08a20f1c4948f631529024e1e493d9279a2d4453c809307de07241d0844927b6135c08784450be214fc53788eb00520f0c54b53dba7b24f345a88a7901260fbc0e481c7074200a45de844927b6111426e83b509e214fc47581cb0a7a29849ee8499091a06145854b51a7b20e840148bbd0a8614fc29e8449037e07040e188eb14ae2d449ed844509ba0ed42788a6109321234585818d27bb3f5c29d53db8dfa10dc2774b5180524f642a1853f14ae070422484d7088a17c447583a124264214537923707860f2454bc451152e24a47b192e494f34f642a1853f14ae29e426b844916a20754382844496a34f6453c849b09b6135c1d08bbd0a7e14f40ec808f11d6298424c853d07860f2457f8a97020e431a53ccb5127b24f341d08029177a150c29f853d089210049ed848d14f22b5c4758a5727a20f949ee84ef1ee201049998aa101b224a29eec4df087207629edc4b30a7e29825a8cbbd0aee10045a8848d08c21c8c3ce8f9b074e00dc55a4b51977a2c2c15e8b50a7b32ef42a1852d07c2149c52993d78c7229729ead2330ad94f4e0088023024d47a600691e8a7a3164c32c856ca79b0f9c9e653cf8e2a185a9e6c5430a7e0f8c52b53cb808642629e4c04909563dd29e3c49318d54f160b987af27871f5c29153c1857a2d821efc0471ee9020e2a1853f010616d41ef40298b0200a29dcc3d7277229ea9dec25d1ef54c8631c87b0a39b064c990402980522ef28bbc5430a7e4ef25d4c19521ad2d5e253901a94f7)) (q (ReplayFast.packedGroup 6 0xcb49808256900b20146ef825b1a6923f66a3890d00d623f26a3c06900ce24f2682c661211132be73382a51b0118863108e0c98e313ec98f476d8eda2d9262fc42d1be930b62d386529857086c80180571efd303e02091ac97fb014c117807697eb0a9c15c82bd1b051b8637082a5056e3b62370cd9b053e362a22fc20904f50fae22f86e107d52f5e82980da8e9b14743a64b97a6523e925c1c37306e205bc1ae4b5182e22c769819327132d2c3e24992469617151c851464f83d202d458e450f8c560a52238c485025235c2004c0090c9d05960b284710a1d2bfe7c0812a81c301049db40db81b606ac0704af98e1e055c28e8af6954f079c05f904324192a860ff8ca0952f1c741c64a7d8552378253cc0c724ae3dfc0ec85fb20fd28d638d8a3494ef091404692f28e6702f42f488030e66037a529c221044632f2526ccaf1c4926060ef908092ef3be46c648ed8ab2158414992dc90174c7c59c46e38296079486146bf8b4a16a42b646af88364e0c211469984c2340a310cd851dba0a946d1427d83f609f22b7c65705bd14f66828e571c1609446a340a7806605c405344ff803a003409244f78e32185a26fcf812469137618f921c885717ac2154175a68233e40ba8d2a8963151c2a48168893f1c0c378861688eb08bc8f844698c361192233c067028d0fae28d84f687d306fc7e543b58caa139a1d6c6470c7e15b20dbc3770bf61c220b4c595077103fe0b48b0a812700fc2b740298052119c07f4029812606dc5fa80291eea002c80240298126150c5fa88db11b2150452a853f14ae00a425a84bb08d20eac23a83e90cba071c88641b797ea150c04988db11b2150452a853f14ae00a423380ff15420eb489a84bb15fe44c207fc09309be496c526409397ea112407f8093036e00a487086bf0a4e192a1c5c9b708a22422186c1ed0715024e07f8a97036e1bbc29f844911da23ac38c8a6f17ea114449480c909fe024c3b241b7836e00a431285690ace154c07f86f30dde1bb429f85410892299c18684eb038e06fc0e7813b12ee1d941f283b50c7e14fc29e8a6118be2a9c1d690c71832123c58743b58a7e1124030806709be24a41fe9332861b03fc3388028836f00a431280ff0dde1bac22483e1087e0c343b240ff8052112407f86e3036e189431083eb076a137433a84ea876b00a429f83b487d700a40db80ff0a7e0f841dac63f14c106de24f86e301fe00a422481b707d60ed425888dd17ea484c1f08a7c876b2fd422486e3036e0fac24f80ff0a7a1abc1da43eb87460e841cf8a76876b484c5a88a79021e15b41f5876503aa2f5c38441b7893e1b8c07f80290a7e14f422488ed14c223ac25284b1036e0ed45fa92130ada195427581cf03a21d942e18708893f00a4371849f076a202c29f869911d603fc530863f11da0f8c2bf856c893f14fc07f869914c200a431f86e30d3214fc07f8a6117ea202c47588ed005211249098445039e0f8c2b6865d093e4eaa405c53f0d3223ac47686e3005211244c0880b14a610fc312921290171a6429f80ff14c200a431f8699130214fc47588ed2426202a4c0c0290892161c5c1480b8d3214fc37183b511d623b401484490eca0324494845114de15fc2b685d71f211a6637180ff005211241f0880b13020e8c3128469076a237457c90df0d32043c5cb8b838b06106257cc0290bea2e0a53ac3e121bd1b8e37180ff0a82297c47188e50a7e299c014844914ea4b241f0880b095210642c1921321ba26c253ac53f0a82299c1f0853f0a82299c2248595130128d617e92069363043c2b683eb0a251b8e2a080ff14be14fc2938a668d5b0f8420c44ad8c46189491841b382d614a423f869d064d03fe07f854112e603fc29f854114ce00a40d989b1023a1ab45368f6d095a29d451a46ad8d42150407f8029036626c429f8a67090a2fd432586231fdd06ce2a08bfd14960dc408d816f090a18d437181b3035a1b7c0948a350d5a29b251ac54111c6239429f8a670a7a1a449d893af0e1228d433382eb15f12ff608d816f0a82238c472853f14ce1214371853d036606b436f8bfd14da1a449d8812905ea29d457c86670e112ff631a86ad86a21ab2276c595232103fe24280ff039e075406484ed005214fc29e892908a229bc2f893990cea195401484eb0902003c84885f10892137c2d5936c97af1bd4271830c89db13b422483e1087e0ed41cf80ff03aa14f4014939901a203240e784850caa1c2434c8b970cea13ac27e841b2632137a276c0ff039e00a437e843d0cea13b2356c51f0d5a41625cbc5871eea00442b64b838afe371227fc5f9076a111226cc185024d03fe07f84678cea00a207fc0290a7e150422484d9172e17d42fe84ff0c32189c31281b7086e310462f8bd701fe119c3e187ad010645dc5c191f315b513fe37e92b3005213fc2bf9212972f1364014853d08921d942228b97076a13fc2bf83a1012513fe29f88ea89b3112427f84d8972f4e64312862103a213aa27fcbf5005211245cb86250dfa4acc2fa85f909fe15b25fac57f00512e5e37e81b709d610dc26e44ff8dee112427f81c707c23c2c22044ff802217c42fa87050dee1bf42428029089213b427584371eea3fbc478886908a220e45fa921909fe05ac20c88c5113a178c19d86cb172d2fd62b48485005206f4830864a96a3) (ReplayFast.packedGroup 6 0x7a481e411b85ea0b94469871b02360e32294c65705c1046e17288d30e3618e443583a3074214a41cf817b11a60b949a0871b0c72046c2b58b3911c2004c0108025024a0cb40ee8119271a02e441b815710ba213445588a310820dbc05e809f0e4a1d140bc4837906e226c04f8cf890bb07740ab851d22061d148a990388ad70cb442e82eb03ba15ac46088b3116e229428e93010a7e055c17b88b5220621dc09a874522821c9405e882c90bb0bac431463986aa481a08dc2e526820e8c1cf811b167200942428013024e13cc42e411b85d6159c012829105ca4d0424285550c96004c09388c110c618e408d8d8b053235829acc2eb05ee21da9a0c8d306ae4ed2994c7991f354af637a86d4a567019c416520f8a6e132a81cc86b207220ec0ab8dc30e49441638b9266a1df0d5455050b19c7237341288d2888bf031c22f48e18a8214fc4704dc3817e02f46e1502b867e40aa419c39f074620ca426c39f074604d4099884ca0730da41b7817b115140661d8907a9fb31c443044f4d8bce17a46e1c8db25da22a2437c5350a6621ba2dac6570d0508f604080350af609442da83a7047a1e626d7cdaf1bb536de9ac8dda9b5f390c1288d309a6b07343844c8f84be380a642cddb044238aa5fac65705b92f1e3d583da9543057c1914a358af62f1a474cf4d111921762b38555090a192c42e48c785720adc6db489f8e363f62440c71b071921fe44083b110fd22361ce839f269522262bd820090e71bd437586828e531ca4103485d873a0e8c428cdaf1e7636dc2478f48909b230459c88e8908b02643f8c5cb1b851c7604f90948ad70db41b788a482f705ec46981ed227e006c063856b04f61574851821a8ad707b437783910ad649c40f686ef24ce1bf4012801b07261a0495981428ad7031c1bb801b04ea15ac85182788ad71bbc116926686d7103c07c42bf89e62f7c277417b91a640e40bd836b0ad621ac15f81eb0e3a44fc439471d8a7215540f585670ac6178c29a87f10c961c723f8d13f11111c760f5871d227e223238ec5cd220a237a370cbf50dc10afe15f8567004a0a4441d85390a6a159c2aa864b0026087c012901910ae04ac9d1456b857e1fc42b585ab10b915ae38e856303d63d9c8b8939d045a15aa3f8c71d0036158c2ae821f043642c400d855d043e086c09781c122e2004c2b38025052220ec4229019024a019433b8c8486d705ec469903906d61fc4422884d05fa214243dc1eb10c31c6c1c8484d83d615542b191710bc600842b18ff703320d541258d2110991fc695e836b90760dac3f8901910f60bf4430487b80260094806812510ba019417b8c8f194a0adc15e8cd50d9a3382430cfdf10c50dae41d87f120320dac45188c1111a07fc03282f705fa32923f8c7d9262e218a1b5c83b0a2e4bb480c836b00ca21fc42e887310ee0bf451a81eb069e45c41aa888910f6113c38685e70fe243ba1b5c5550042158c430885d10e621dc0f582fd146a45c40cc83550bc60dac444486185ee2a842b3802510c2224417e8a35194a065c1aa8c8f05260a94668436b84961734641417b82f6204c41d836b013e05bc01080130172006c03a8c7f00d2019c424436b8b5620ec04f816f0042004c05c85550ac6178c4798d350b9a23da0bdc8d3207220ec0b78021002602e41b5881302f60bf438b8567004a006c01085630aba0a4410d90652106092c0e08d210d9e0e420bdc09f0a2e4bb42b380250fb20a44832853302f5204e2ae85630aaa159c44f436b82de008400980b90e2e159c2aa80210ac615741c683570d9e092c690889e82f7077c46d88c710ae237c2a180bf06d605548a9881302f5454e1cf83a3026604d445d8b3911c91fc63f8920ea1df17348a94833905a2ce441950b19ece4e7281cc8d321623f7c98b913d21de0ddc2b3801b0042158c2ae93290be61c747b3824b0d3e4e747bf821b05a640e2994d2ed08b64dca980c4f1260144f60f5913ca01b07ac1ad900ca62f07ac89f50b18042004c05c90b0a5e7116c20c52d18aaa15742d651ff8b5622f2858c3a1073a106c8ff861507420e74979841aa0cb1c5c1ab92d1201d13e683290b109f14c0632a92b2a5e7116c976c5fd073e0e8406984469e9b006c00980729e8f0e7c1d085f1088d3cde7a38f37091a3d32941c5f1087d48c62458487192143be0b090ee8db7034c36d4ded857237b290ec2fd0719484617e865705be06fc1c951f18cae0b742cb92dca21b18b423d50e19e12385c1558f249bdf37bc15c86e09bdf37bc6b082a31aa137be15082bb1bdd437629984caa1ab1c242829090a1871b0c35b8708a14707b41c950918c521202330d28306363fa22cec2e10b3a19848c843d187a241ea844d36f08aa4932840c59d0caa464283cc055226541661b082969b0b141426546219b0a18824e5c2f505d6272a829c5b70b721c22821c2b305563caa7f7cff30ada16f47bf493b935e047c49d4fd58cae45224b3c5b70b7a41424afc95f05d6259a785c13b1c1911b632a846c87db03341f64ef98c7a190c2b6496785ce259a76ec3e30b912d3e1a88a3e94631c5c5a7495f92be0bd45184ed98a66133272bc65705c5383632a84ea9c1712fc5684d8d8b7a36326cdd317099936368f28247011a09ea1f6c3ed0ec9360e063827a88af03242f884570ec9351e2de920a84af)))) (q (q (q (ReplayFast.packedGroup 6 0xc94342826715ee0b142e58e04858b423c0f2884285870b1446842c184ce0c3c44e42678376227416281fd03f60d241a986e51542219a0ddc89d058a07f40fd88d503760cc41a388cb154221b20ddc89d017607ec0dd888b05ba081445f87c9214a232a0ddc89d017607f40fd81bb119608dc72582810f0d06ee0fd8e3b05820b9416288d503fa07ec191815f10da07841be8793029a23bc29f87c9117e054416288d510da078405d836f004607e4008885b024a04cc08c81bb04ce3592160c89d01760b1446a81fd03f60b0411b88cb029a0c8c3e4815f11de054445f886d0a7e078417382c30f260df2160c1fd03f207ec7108e4b1c9a0b043c3c781117d0b0e05d836f03fa07e40fd82e71d8e38cc72682c304ce06ea3c0c1fd03f20bfc5fa4773a67a2342214c7930f1210a22afc03716dd0ce628e88ea858b02ec0fe802303f207ec008878706721e0443888a1040a0b14877885f0abe0d4408c81251ac90b163c080bb06721e1c438820503fa07e444982c5050238c219cc5570aca0ce485a85e305b61dca3c0c5570aca0ce485a85e30f011f260fe81f903f60c9419186f5254d1e1e8a083388f0307ec702477383f63814447433986720c04440455f8ad2155c2b2855f2561113e2ab855f0b590ce647a844f03fa07ec19c8351118a43bc434444f907200640fc80110ee6113c0388cb0889f20e43b980190022113c0388ca68ee72214301c06510a9113e44280bb003200441028221044622e403882fd19a90c261118cbe8177229c0fc81fb24ae02ea183c30711260d344324307866a0cdc42f42c5858a0ce41a78892858b228419a88ca84fb1bbc0e08fca8177229c13e80bb0ee6116a05dc8a704fa236430188850ee623c42f3854303fa07e40fd893122ae09d441c844f0dfa1bdc05d81c903821f2419588b9118a0b1489f88d0858b0db40fe81f903f61c440f38e631c8238a4183830905860b143f0477383f207ec7d14603914e07e40fd8fa30c051d069ca835c8e7b1c3c9c946038aae157c10f85ac889f20e4453827d089e23621bfc60320960dfa28dc8eb10d2146c46e473780d201ac41046e5912a235419e88c284fb034c2fe827c8d3b155c0fc855f0b5a1a04119468b846216b2338cd2f04a2375a332c14d06c50fa61528178861f07ec88d42dd83f2389a16dc2fd03fa07e416e82db0dda0fa20b5c2811b9505360b5814c84c70ec4372415982b21a2c18782630ee61e1a31cc597045e405a193c327064617148f9455d89e24e1a2aac6650ce21c2226ad1ab01d63e74028804f102d0e8e021807487433d64744439f80261a5c34d8f54873b146c28f8a7082eb05d481742c983c2077c491414d83fa07ec34e832a8237051466440258e2246c2010c1e50e82485a009c01310ad006e38d868124cd004e00980250036234c0098555029a18042ae82c90e6e45042d6401b8236204c0a6839d07461c441a081e51e9a454c8f7935f23da045408e85cd11be23dc43786450995004e409814d00422234030885700261c441a091531bd1004e474888d0026006c469914100ed046e08d814c85930534164811b88a2046c41d42c9a60223940a680210036004c1cf83a10e7a18e403b80731e82236c1d884d505923bfa39ec021073a1a0439e83c51ded1cde8a98449004220ec6e1806703c61cdc88447258d024cc2164c2ff11750536392814c82f70f0c6ac4025802600940958021073a0e8c42b88df1c6e047433c8d6c829b4b44443817b0036207c00988271046006c2ae821b073e3efc81688bb115208144548021073e0e8c46d8bfb0ef21cfc3c082c911ca19542778857026207940a6482791a6006c00988230e32006c009882d24cd208e03a888d0d02008465e4639911a00841ce839f0d02335c31c8cd882f705ec41192d1104e116439e482780420e741e283c708b23bda411c061104d05ee0bd88231091207e40f82ff0026006c416c077104f1a04446417b80d605ea411c0691045207e392801b002601dc1cf839d00424cc239ec021073a0e7c77a83c91dfd1c962d588f28c730f0c66d4567845e16b2010c02110ad158e223845a81bf3f941c1402180420b949c680de82370e7c1d0844908963d0446d404d94a62932010c0210236013446982f902f7019c413404d8036004c039888d0cf60084026903105ca05ea08dc0210aaa15742d68021009a40c417287190236234c0bdcfcb037e14a49ac411b80420134818801b002601cc172839f07460bbc17c887719862ce4294887f039e3d1a026c2f502f5008608d82e50ace0094010817b05de158c02692b28ac70e7c1d18563106618e459c88ba8c7305ec97688b511ae195c845873d11cd158e0bd92ed0ac622c4416844d07622a9c8ff45638ace0094026c20900990a5665d829d199d08e663d8c82804308e401042838dee1b5211cc11b0ace0094149921101bf0bd4469404d85262fd2010c11b05ca18e446982eb0036157410e80250ace0a540108563049a004c03988ad256620b4452872501be1cd43a3886302aa078c40f8025073a004c1cf83a10746049419b81191912440c6438c95192e324c6468179047248c427a804d013a0a0a392c5550ac640340f588c122e222442f188bd046e173465c40df817a078c012839d00260e7c43181250232324464983c301bd18e617788ba8ad7) (ReplayFast.packedGroup 6 0x1d433b814d17ea05fc457414d8cee05ea004c009058a209443e863503760cb4163888b0e321c3c9ba878d0fda3e442e586ab0d0e1a24441814d10f10b1e0dd86cb0d823e42162c26b089d0b0e0fc81f685030064008830100e64b82135c01903f2004403981f78cee08ca0f8c8f108a220e20bfc0bb03f243320bdc1f9009a0bcc6e64151994243fc65d41179c4636ec1538e2e813b05ec310400980124c3c41c400981760a042f481bb065a20e404e800911a223d49bb85cd1139002604e8009050206ec05d88f510d20d54628889c813b00240dd809d06b621a204ec0bb107202f414085e903760cb40fd809d119a4ddc8ad8845112d027641c8281001206ec196809d242a219a04ec6a1050206ec19692151185002641c82810012227405d89811189026e0fe8119009736046b582a71a9d00261408009009606ec196809b112e22841ab92151129026e14080090096077c05d814d03760cb404f90950e6a1d1c04d88ef02ae05e408c885a8137007c0b78011017206ec19681fd03f64e540a883e8809705bc0dd832d0176007c0fd8011107e0d5c05c882910621fc4837400985021c340a68305017617a40dd832d013a02f40ef8fc1112e2074185854302ae1a1c28e873909f2026c004920d1096012c881409d8e1a06ec19680bb106a20a4343851d0b9a3fd4406404b8e1a02ec2f481bb065a0dbc3a2874b0eea1f3c3ef88111fc640042c588190c3e07da004c157017602f40dd832d06de07c43db87bf0f761d1c3e8877f0e9e1ba408b817f200209ac025858d058e027430f84d100110a0641c82c5050223c416180bb017a06ec196889d118a21a4468809f029a077c5fd909511d61c2c387873502ae23d43a3869302fe177c28b851b0c8a1b42161c839058a0a040dd80bb113a2314434809f029a0d5c0ef909511d623d439a815705861d1c9cb430b9126053444c42c590720a0447881bb060a0d9400f80110172008c00c82c510be16ac4388125109601c408c806519150a060dd853106b623d40dd853106aa02ec19688d9113a231411b909d0eee1e14185828105b622e2298c8f1107206ec05d8885118623d446c8359118a227411b877d213a0f543bb85310f0a446447548c383760cb405d88cd11aa0d644618895046e1df484e83d50eee14c43c2906d119d221644281bb065a02ec0fe81f911a2236445c870f1a0a4dd447187930f124062442c1bb065a02ec46888d90e1e4dd43c58775271e16ac44243e99a020fa46934c51a08e23123dcc5830f711dbe29781610edd31362bf864a9873237c616c57d0bc5305602e922297f7027c8394bd3916a06725d3c1e9016a14d4473819c969702542e382488edf07a43b74b0f9c0e0aa46f24b0781a2009a57cc5450a5a3e4c812870895ef1b343129299201d2b4e85784431be90e8e02a83a28cb3139c87b86590521286e83b83b120f6286a553cb971bea4552550c4a720212a3608e82f5026a361c1be4a7d8b2e07e42bf866f1f264e642e2856c8acf165c2b34a718b324e02009c0131fdd294e0098ef8949b004c8784a41802630b2070c01301c11afe00986be875b004c1d640938026024a4d8c0131361043e009810e91ef004c9e840ff802603fa479c01326f523a6009939091cf004c85941b1802606c2329c0130ca52396009907c91c3004c9d848df80263d5246ec0132645236e00992a091af004c94648d38026484a0adc01302b5232e0098cee9193004c91548c18026451a45fc013224922f60098ff29177004c89348b7802642da45ac013218d22ce0099026901f004c40747ff80261ffa458c0131fad22b60098fd09157004c7c148a980263dba453c0131ee122960098f62804f004c013456d802615b2451c0131f2617141d6489b94fa372a448c80914823fb21e8c3b107a1223e17482f7109d223616188f491134eb4802430f861e087c9b24887839634d243fc1fd03f2395a3aac5530ea921de2f48fd890df0cb46f7486d86962be2435c69126551b9693886e48d0b19443424865a48206ea431c03d111111b6278846c90bb1c6c90e4857951a2c9a426c577161d21260f3933a9087149c964484181124ea21f6c5f507d900a60148b06907700a45d3483780523052419c02918a920be0148bd2905b00a45a5482780522b4a411c02918ad207e0148c38902700a462647e1805231423e4c01304ca02ec81947878ad24bf23aac55b25dd1b962e08fa88d0b156c95a414985ea05220fbc1f70ea919c61979326861f4b1c05a830e8b9f01346dd8dcd044a3282191d3491bad0c3e44e81fb08b20b763388e40858b07ec2ef8d2084cf15cc2e741bb817607ec16281bb214a22720ddc2c503fa07ec0dd90290176099c41788930646232416e88c3061e1c4404c845120e90c8e0fe81fb037640a4191889284cf07f40fd81bb2052224c13380b5058a0c3a19cc0c90ec90c8e2ef8e04860f346c1278d00858b099c0dd8fdf05890b760dd8fdf04cd0b1616281fd03f606ec81482dd0682224a16ec32f058b07f40fd81bb2052230c19a889485831e044574267913a099c0fe81fb037640a405d82371189099e0fe81fb037640a418381fb1c7506ee05d889d037608dc0fd82671c7506ee46281fd03f60c8c0af814d03760b04161c33910d10b060fe81fb0646057c44e82c101320b0c0dd870f02a2)) (q (ReplayFast.packedGroup 6 0xaf461b8c4b134e317231dc2bd15c518761e08659072e12dc25a81f318ee2c5c15a8bfe891f0e5c247861d0d4618ec20a8b628c771874351848f078219641cb84b70962145c0e281cd033a18ec5a48b63080e2d0c34389a7169918ee1cb83fb16c5187624783c10cb20e5c25a8b66891f123c1e08659072e12dc20a858b0d460af458b458b872e0ff420483c10cb212d425885450a9230dc62e8c4b09ea109c52b448f878219641cb8061096a07cc38181d703a61bfc2a4848f045e16ac170827b0b16116c4928bf1056631722c5c659072e0f0425b81c5096a0e940f981d701ee112420383f107a61e943da87c70b16300c1588b1a8b170f0432c8397093a151c2a285490d4631245338a1b14ad123e32c8397075607cc0e986ff00f2327c8d682e1091e0f0432c8397096e12d414884d0891f19641cb83a90ab648142d643978782196424784b9072e308c0f98be905662cf21cbc48f0efe01045fe877d091e1a243bf87850c3a15dc020858b03e6196424281d703a61bfc1708b21072e18ec7f6829d0d422d8c597857d020a479c14885610bc616ac3278078872f163c0fa861d0aee0e5c3fe88010eae1e7c3a2884d16c62af41e18b9e8f0b0f0432c84b916cd1dfe3be858b078a2a223bec6890782196424784b90eef0acc5df468983e62e4a247c6590a2e1a2426591bb091e07cc8dd8afb16360a7457a474f828a2aca385c2530ba51a2633a83c08b1712c45a183c1096207cc5f5865905622c0415984b9186d118e2a3854907750f061e086ff03e61bc434181d305c2118c298cb590e163d6c14c8bd8893f0bac517446383e607340eb81d3038a2fe21e0c1f30cb21bc437f820308c608bc2c5868322920f02231c597040607e423181f30cb21bc437f85ad0d0645241d6849f08b214c480e83c1878207cc0e286590a2e07342a28739098210240ce91b503ae074c0e281cd0d111ce655483c5183514c60f986590a2e1c0c0eb81d30a8e1bfc2a2800b001e0eac10d8219098a0b7c7bf824123a5127e2cb84630b5a07e4298830b093d1c2e1588b1088c715fc231458b8406162c8f0453183e6196437886ff2571146e020812488bb1174606829f17c107ce38581f3045a1a0433b870303ae14c416590f920062da428d44638cb2145c2a9858108c51c2e33b870a8e6f145c37c86f1259d1c2e32c85170d021ce426346e995661a8c55746ab8b2e16b2345c5470a9226ac4d945b38d022d620f9c67703e511a60b98936875f16f436585e283e707cc23485b3075e15f432c85170d02130c23181070ab61a2c02280b502491a2e0eb81c5240a1a2c078445d854e0ae45e243af875e11a432c85170a92116c4928681245231745a684c323761aaa1d7c46908ba0ebc0f986150d0248a467646ab854e2f2c5ea83c9152116ce23485170cb21a04266446988d207cc203845d0d02162e55483c718a511a60f98407082a075c0e280f7245111762588681185d07ce2a3854903e611740b48c3688bb07cc39b865908ba162c2588b01096e30ba003d3b3000e11a22c5c5470a9205a4608445d965619641d281f30a2e0a9c22e8681098511762a38549237605a45e641f396561cdc280858b0d020e5c32c85170986118c22e91bb0c3207cc2c782a716d907ce2bc8659090a07cc95282a7179507ce2bc81f30f321d5c15386e90b6216cc38591c916f5162e39b8b2b0a020e5c0f98659090a145c5bb8c771846163c94492a50f321a0423186190eae16c42d98b8c8a0319642808b17096e31ba280c659072e07cc37886f90a2e1b442a385450a9215d428084b7093a2c6c5768b0d0d46163c30d858b274229a22c5cb0d09ea2c148e483fd0b162bba280c6f10df2145c3688c73072e15142a486a316e22c442c7919318c2186c35593a10a0247241fe8b850b17162c2d98fae8d57151c536461d8c3618743558b528e8b16c42d98b4923922c9239bc1150e6e1ce68dd84d08e6f045432c85170d02131a385c5470a8a2f3c7e98c3e8dd3151c2a28bdd1fa6319a355d1bb165d1a265fc8aa9028a2c42096c04902591a1e5af8ae88cb346fc5d7461f85ea2542301c2f512f514c63408b590cee14c22c6ca5d089a24b22c5c58d0b1647245c58b6304b22c922c5cc4904be162a2c6cae1157a2b6412984f51581162e5a484f516a514c68ed8c728a37301c5ac82b918e5140662184f518c113e65ec82a516b113462478b1b15d20a9c57a448fa4062f841528b6688c713348ee84c287d314046c2430b8bae17742b642db8bb217843294281801a3eca07ec0fd091e118a038c659027613a2004c07126f2002439b882500ce211a004c009050101c62d5807085830bac17a82c084d71a4494341f190a60b9c42741178caa1a0a038c26b001207f40fc882100e22fd441582eb02fd01c61358009003200440f8882500e20a0408b82230d02376a0f8c2e504d6208405d883d0bd20c0441881e503e20092163ce631d660a9c6eb42c59a02349c1538d36822f07f40fc811684d709ac0048019002201cc05d81f90502180c0338859108e214c2f4823303ce0b942288024850307f40a8426b8502113a0bfc1fd02f739ec0a6cdcd054e3972004c26b00120534412801900220b6c43a8071108e0bac33b80671979053600c81f9002201d416d8677009a223c6e6400983fa00640fc80110012) (ReplayFast.packedGroup 6 0x3ce46080f2864b48f4192483d819a030c22d483983d21be2370c6e1161e355241ac44b04c645f2418ca3726d920ae4f1844b122a28dc4ed48298afa4d52412c3111f19208602d805703b104460888631168903f630d80fc903b06040ec48198082151240bc817103236cc2498d9c9033121c2448da2902f36c46dc48118d260d5c36a480d8be2114c3b284432551201e2cb86390c2622ec2b6865b0a01200604881d8891f03a4071848f03b11ffe2be87ff26d104b60968c148ffb04b453e47ed825a29c23efc12d17a5135609684d48fb704b44514555825a15523e7c12d274d1f1e09690528f7f04b486a47bb825a42423dbc12d21851ed60968afe8f1b04b453b450f825a143a3c2c12d14f106de09681b689bf04b426f477f825a4e7a3bec12d2435021e09680868c5304b43144777825a4e623abc12d1bcd1d3e09690448e8b04b49a34739825a4eba39bc12d24711c260968da88e0704b4919462b825a18aa37fc12d222d1be6096912c821704b408546f1825a22d2374c12d21411a2e0968fda8d1304b440b4687825a201a32cc12d202903ee09680fa8c7704b4458461d825a3e4a2d9c12d1f31162e0968fc28a9304b47c54547825a22aa2a2c12d1f0d14c60968f808a0304b438441d9825a07620adc1e902b513e6096862924bd13463298682891f04b40c08f8688d3110c8604463825a30541de445d825a170445141f3806a00cc6a941d78ab6154c2d641cd8bae185a096c1d7025a2c440e681f3176a065c22e8ad1096212f42318739185d11760e6845d03e62ed40968bd9162204141cbc1970a3504b60968c73057a2d6211ec583075d07360e6812d8cee04b20e6c1cd18e6075e340812c839b04b40e68681180d073615c85b30259071611690b8825b0e5c0e68c03025a2f9415c8b32825b0e5c0e68c0308ba2f0c0f98bb516660af457d8105032e07145f484bd025907161cb823d17fe1bc40e28fcb08d22dfc0f98bb5039a300c59982bd15f6065c2a2854708ba2f0c7e98bf7091a075c564876b060a0d720ebc3971666123c22e8bc3039a300c15e8afb020a07cc0eb8bb4891f0e5c59986f1038a3f2c0f98bb5039a300c15e8afb032e0d9a11ec6f1038a3f2c1cb846916fe07cc5da81cd18062ccc15e8afb032e1b3c1ff91850822123c1b08bef090a2fa45648305047911a61cb81cd18062ccc15e8afb08ba2f0c18881f3176a065c37881c51f960d720ebc53318f1074e00e824a839b0e5c0e681d703a6071433a8bf888bb0e5c22e82a3053e2d9c33b8b3288bb117415283971666117408a827f09a219e427c445d84fe0e5c22e846915f6134433c8b108963002c872446983e62ed40cb91c508d20a9c7f58c72891f07cc20b8bb488d307cc5da819703e62ed47f58b5888bb11a422e8b3688d30e5c5f28679180d0f062599234872f07cc5da84690782123c5b382af166e065c7f58469072d123e3bb84698cea11a45ac82ab05ca1bfc0e9853105be07cc5da848f0d9a301a247c62703e62ed462684bf162111a61588b5887830f045b382b515d10f061588688872f2d641598c7283e7196428b81d7038a07342a2854907820e5c25a84b7091e14042c5841507f6101c0ce80f30c7612c40f991b50e6e249461d8ad509ea11a2258c63b0a2e07341e08659072e12dc0e2858b082a067420383fb0a02123c2588a99153a2a0430e8a9e8c770f0432c8397096e162c20383fb0a022c143a28b0883e7145c0e683c10cb20e5c25b81c50b1610540ce840707f6140425881f3028a2fac5f78ac917e218760b989a68b17123c1e08659072e12dc0f9858b0c761874557463b8a0207cc1e08659072e12d425b848f0b161a1c30d863b090a1a2c7f688010e5e1be43748b0523920ff41f88aef156e1f6c58446f98a02186c32c8397091e121454e91c907fa2a2c4488a808dd307cc0a28bef23920ff41f88b7f15921f6c5f8468798061d3c58d463b8b16123c1e08659072e12dc25a81f30dd218743518c03028a2c6a30ecb17028a2ffa2c5c3c10cb20e5c25a86f10df2145c3688501038a12dc24e81cd0a8a15248da819d016a10241fe897b0b161a8c6248f2d18b114061e08659072e12dc0f9848f093a12d425885170df21bc42a3854918522c345fb8aa3028a140430e86d112d60ec44ba461d878219641cb84b7093a2c340f98bf7091e2a8c0a281c50a2e075c0e68415080e067456c80f3189e05cc06c88f88a030f0432c8397096e127458681f317ee123c5518145096a31a40e28517039a151435086a3236a461c633448f878219641cb849d0a022d4c280848f0c3a1a2c31d45018cb20f041cb84b7096a12c40f986870eae19641e0839707562ff424e84b7096a2c3438185008eaf0f0432c8397096a07cc15e82b118051a2e1e08659072e12d437886f90a2e172c36884b7096207cc2a385450a9213d452c8a6907621a1e5f58c37056a2c0231dc3c10cb20e5c25a86f10df2145c30e85cb0da2123c1e08659072e12dc2588517038a07345a18b4907fa0674343868a8c3b0e5c30e83fb0c762d2431d8745072e101c5a6474589ea0e5c0e28415080e075c2a2854901ee3cb2381c63b072e0f0432c84b715d118ee1cb83c10cb212dc25a81f30c762bec344c2b3163518ee28b81cd078219641cb84b7038a10540ce840707f612d4258863b02e6))) (q (q (ReplayFast.packedGroup 6 0x1aa608280268c831a8c3548e8888eb233c44d446f809e1f32160c2c1023a047c47c42c192020464483416783d2057c0ce40198086458c320811508ea11bc00c882b00da4504160884f167e12ec322816703462e9c0f4819d06be0c6c43241678c7e19148a082e5022a0d9c45181671173470c14781390a51228e2d281bb075a0dcc46b869b08ba0ca2449c713111f22b4368484f88de13bc32042c18c82006441580ad016a10248a085ab08de0b9423a9163008613bc33191f7037623944af82c111b120ae00c88a30b5611bc320845b11b1144608788148857251c4a2894b0856253a121c2870486009a287cde11eba3b12226c44d123514167238eb089df0ac415a8de0896b229c27743cf81fe144218fc1c303aa03da00cc46f05ca11d492d91630b0201841d29133063e006400b804f00a20f3c20a8f5300f2035c0ad938d01ee070c41584b50cd219ec29485050bbe19841b1850f052d14162e588eb0a0920ae17291631186164c8a485a326dd0f3e8b1882b093a12bc25a884f08de0b9403c938d063e44cc00c815b01ae160400a8475009e223c434925b00a2224c00b867b0a5223ac2d1861711721c14465841f0a1a03a4345816d06260f3c1798e0505ee2522475d2e511d520ae427846f05ca01e489980d724b6006418f8475118616442d18c851055213e18f8ead063e213a475d2a325a620aa286c10f0a19238e15882b51c3923661588dd6909f11bc427864091ab04240a148af8a520144039484fa2c612d4393c2b1056a385a282c3d30f4e1fcc302895e89f33afc6ed82a71cc9128e74182bb1d7d11be457823108de01e2226c44d141511be45786810b0211d4457823122660144027831f09f203dc0f686770386458c00c815b111e0054434925b1126005c320846f0822213c251852707f2348433e85050b5a1c0c7f483051d3a390c75387271d59141633e8581046244cc33b831f003219042d181cd0c2e15b4465830306ce0a246988b511d0511be2c08115098e19ac33e85050b5a07342b6846f0c5a0fbc2d9841e8a0b156c2d18703090614143489369083d13e645782312266496c0288893002e190408a91630b02104c1fe80e90d0223542d68d1f0cee19ac33e855b098e13e4241868b0df6144a46ad163082622bc118831f0d02160432081150b461c6433b81cd098e436c6ed88cf857a32ba466ce3f1d4123166ee8e4504a63b02461d1630b0216b438c81cd10cd22be4578641057a373245cd133003200541fc83fb07e20ff48b185810b5a1c6430b922d11663f249218078916b44e473c48b1a03e2d52457c0431cf62cfc73a48ab815a2292451c5ab124922861598dac8583228495141f1858207c2450c2f50ff522662de926c912300d461a46418c8208c48b180431122226425b8ebf1cea0acc6ed48999122353c3798d6c91232cfc2608d7a8e03353c379c2b31b01163e38086f30d05162632a813e83eb39b47128e7903ea163c2c44867875a13422c4ce7b0b1239da0d7c5b1035d190603c913300320c7c8b1815b096219022a6ce9d1c56163c2a646419af6190407483fd08261054899801922c60c7c0ad80d724b601444498891009e014c4478581096a460424e88991a3e19ec340882b24ce14a44338d6c9133014c00b8019002a496c434867b0d02185c37b870511961434345816d0626358c6b98d4f1ada38144df41cd8bda0732434d0ad04924bd42ac84f70b591906899801922c60c7c0ad84b1009e03dc0f680d724b622443208d1f10d2225e6b686811af51906899801922c60c7c0ad84b1009e03dc0f681c30b02168c38c86410c2e10442ef85d706160d9c1d686290c56131c34082968c8322cc31f86411a9e36041b382b91add22567e483ee912715748b14891863e458c03c88911ab636ac25a86811b5a0acc6c74891a26600648b1831f02b612c2447c12f1a3e09ea445c2bd1b2d221615e8f2a910718ac148444b889626a2433d2d3254520c641888671a92094472c486784a6097c69148158b860fba27cc1cb22660144027925b22c64e1c26384f90a13142444347dd821e144a18fc31f00f11eb6348816c8cc30dcc1cf85008b1339bc0038e72863f0fc40218407080a44cc029801722c612142c084590b5a156c2c48593063e12d48c0849d0d02205414887ad195e0a9c15e8d6a8a9b3af475a8ea71c563aec2a68ebe863f44cc02184591a3e16042d6916300a203bc203804f063e19dc322938d10ce0d7c37c8366863f005c00a831f06e24e3438d868b01f60e4418d866106b609ac0b6431f8032014c00b8a4d0ab2005412485930ab60c7c37587130cfa2054148832506be0a5a18fc593063e1a0a3d6cde11baa377c6dd8ddd1bb215360fa8006863f156c0298051002e0c0c1ba91430e721a2c18f829287333e3482d8fd2800f15c42d8839909ea186c3ee854d0f5a1c8c003487d84ba21e612d8d4c90eb0adc15c8d8090d320ac17992a290cf39d474182ab1bb5216e15282b11d9d20c66848e1104b2371a0b3c35d1dc23b5c70182991ddd058e0b38163004d01d62c08859008620c41f88455088e034403a48598be24b921e7c9df008616045fe83a500c219a4340881500f2273c1e789db1f7e4b9422a8830879f0ec483b9275079d214e48a844d13b5213e2999162908f33a41e28f1c908b3e4441fc40308ad) (ReplayFast.packedGroup 6 0x2c263848b0893a7272c4a149cd93a60bbc4e648e58d1623925e1c8db26651dfe3bf93ab0ad92e7e01d8cf6928b17cc7d548bf9a6e37841288e48908b0cf430a857d0c26183445f80f5082a02d42ef85d7108a0d9457092e31d1522fe19e860d0c2615f42d588bf128a02d42eb836526ca2b863298660917f0cf4309861525ae22fc7f0926703da2b843408dae917f0cf42eb8615063e4b5c92185a30c1a184c2be85ab225e4d94329830b14f22c848f281e925961c2445f84630efe13cc6d74b8d9ba23a641538e6096370dcc0ec49a59a5a37441288e3c928b177c19e487d8376294c36946859a2221f46a14457928a3dd219ec459173e169c809833d134a115c2f685f102fa489498284d325c6377c191800b26a237143428f7507923d424d2cfbf067a11648098b9f08ae05f46e98323078e0f0c6508019133913de98a8e14867b2e7c4d28b8d16360cf41fe8457204633341e48e9688af116427b433d88b2404c5c68457067a401400592e30b460ee492d8b1b134a169c27b85ed1b8a333434283c91eea267219ed005002a1c6497a833c971b269458d8b8d1d420f1c6664b8d9f7e006475083c31d2d2c6e4d284591d61269622c9013173e16ac4d28b8d0e323e3c58d4b8d88b2404c5e18b9f01162e325e1c9a508b2404c5cf85ab08ae2f0c58dd005002a002c97185a30772496c12985a70e32185c58d8cb70bda37143428f75079238f25e1d005002a11648098b9f171b16ac58d8322934b094c4d28719173e116430b901302fa233465b83c7064526967df8719173e116400c8617202605f44668323078626722e1c5c30d3d265e80283b9001613c47ba434780923dd425e841e867b07ec2d18b8d077219543304331868e0cc44cb833d13492efe1ba856d0cbe18ac96e4bb58b8a140243ccf2910f2386a5d7c25b1a7d2e9e12e825f1a712e7e22c85ab01ea34842d39013225e21a25c9ce691b9a097473c499b95862edc12f8b2684af095c4cd499d9ea23a5a1a9c8cd21e63d441e28e9a86934e94123433186620d244ce4347868e0d4c19d8a3e971b091c122855925d52e2e1e48e80970b32841e48dd096ff3af412e8dda96f732846e983c51ba1093e5bc824f164d2dde6eb824f1c812dc61e18e7e860f0d041a6834f1349095688d830704b609546e04b639b9e3a2415e8d6e8bb745ec5b145d58baa176c4568a9e96db20146e78d2b04be3a1a5b4cead1d260f0c74e4b679cd639c41e18e6c96c72de488f8ac2962f38e473c82591a5122860748b168e4f4a2c39388a096bf078c48442a98552378a5acd1e923f12d4e2dd876496a318ac46f4b4d827e073c3b24b0d8b4e1c642d1866b16192d26048926e968b092c9ce859727492c3631d8b0c81970ddc13d82770a92032c9d44b4386220a3c2b0920a967f0904188865f05c529a63bb8a68967b07ac8b844e389c6140259bc5c90ad92cce3ab8232965f15f41b8938d0e3619ac3e385e30d721c0c2d64b2b8afa2b52592c6811b6d2c862d186610c760d8a58dd1f30aa221a258bc0e30a622292588c5770af64a2470f4a6786561a5c5334b0fa20a0d923abc5970ead2c3653c835e875f16f48ea83af0ca61b143414b0b84de08ca584c0c3117d2c166c18b018dfa1bbc3414aff816a44da57dc0e115e6042a57ac6970d361afa577d2090c752bb62ca93aa94f30dcc280858b8b1629e2574cf43078e33ca571ce090786383a4c0c9810f192b8685689a322f6030c0ec40fd9b1e3c1c7848ef71f36401c07e4ad98d96160c56ac7c70bc50c662e2831895931f1c34f490f953a1ce22b2c5e10bb2197a2abc5650aae178a47dc90f05d623ea560c85305b926ae00a89aa935f3e9486743198632091a4b7c3e50ec924ee4d7893b12dd2af609683be956f208410a4ab3a3960ef2557c1e903392aa68d182908d8f1aec3634aa3a32a070495485590ead2a7e32f8500953b1bd418a82de9533015c10d48b7802a22da548c7130e712a2e0248f769513196410d40719f7a01c2540c495102d29f640b84991e79127e24f896494f31a5c2b648b7801622da32ecb0b0cba15b253bc561049529c620584cc94db18cc085846b028529a631484ca94cf1a6c2b64a5d8216402a363c6c70a012966299842094af1fb41de4a4d9b4e36841e28c9a8cbf197c32d856c81ff043c07f8512947b170c2804a2f8cce19cc2804a1b8bc2269a4dfcd8d04ed26ce2de856c935700740a149a98d9e0d9a4d3c26501760ddc2de826f11f1268e18b8985812247924c0c31703b125fe35c86c50a0119b6336867f0a0125d6317869e9187230c4ba8ce50786338a4bac3c707923c424b5c13323d923d647a8ce892bf335477483c51dd5253e77690cb19a9252e0e181d501f12516257841e926f22944608096920f268c19d8a3c864f0224193824491f322ec2f148f5828a3662479c145236923be38986d2916f005c479419f839207040cf46e98376031c00985f3209e43143748d468163031c1bb80b102be0e6c37c88b71042229c46a48eb92fe0d1c1a48984919f15f42de88ce91cb050c0ec48078afa16f430a822f100e44bc12548cf8bc6232e1bb826f0b2e22ea445c88b1e49230e78d8ce7078a3c4a45dc6530c7520fe0dd883e9147114c1dc489b83da03da432c3811191213e89790ac907f22ec194482b907e496a3e6c0552631)) (q (ReplayFast.packedGroup 6 0x1c2428d4bfda3be2ff41714c3795220c0a614cc2318522da2617c63b12fe06ea614cbcd18524d525fec04117fa479a614c57d0839308e83c8074983704149974aa38e36195c5514c159bae35dc15e8eb28eff0bdc4b6433186ea195c3e3404b8662012a305c60b0efd0c8601e832098231c4c36a4a9f86ea2a7a415cd4b02e236d2285d357099a05d40d189888a07140444a8fe90a16140c21042f185e220aa5f5c03d17d515462ac85510b5925364a68d9a950b4e3403c42f1950a27b41788948973f00dc5cf4321806a00e467e424d849a0dcc28083211129303602a92489137230444d4c078dfa300e37b863311a52ffe5a58d2092b7121c7a442ed92b60bb451682f112d92ff60f486f08897112c4db4bfb9d7e3a4c2498eba97f3176c4bf825497ef154c2f14bf191a611125f7c8bd04f52fae01b8d00840b08146dd417782ee39da13ccfe90cb1014e8af805322ba031c13c4be988aa0ce212dcddb1a62096c7414bcd813601e257bc48517992a8e17e9310910f06fc0cd46618e321982121c1fb04850f362f583cc802724c40094307860e221a136c26d1545219630688648e1715d4385484b894a2bda0a9c03702a51d562b08754901f24c4407422184422e42408c62f109501d603a801888db1c5c408430b97ca0c2a09dc13b08d92f9604d8008926324c40044659840619623c2c3770f09290e0f291ee8edb1bf4521425984b21db23a2c5b70e892f866a78d6704a233e25bfcb7f1d052f766e88e9704be34b25eccd4f1afe097c67c4ac981360024564476b9d7a3a4c721876b1a612f56393915097a7149c211470f8d020b820a4c70f02912f160aa910297172e2c4b282f713a92e2e17a82f312852dc616f92bf11512a062458a811e692d4638c81fd0c1a2d425a7c213025d2d164598738966f18c494c8f8c965b00d45964aa18a2a2a843ee4b219df633741e28f0092bb18a4275449f893e0bd4173895c85df0bbc5194ae394a61a0a4e6c10d03b1256e4e6894085f30be470a82991dc50be657182991dbe0f0c76d4221954a088459342ed85f20bb44ad447588ea35b2570c28d22b20a3a048c8d7012119c63388b4e95a7229c2754ac991662cda048c09104992a4e6658e2d0446377253ecf3d14fa3ccc40b498782161eea4b3cdf50b2a45541dc494ba00a496c838489581de039c0ec465d8cba1402445c1b101f50cc608a8474813716ac198809b1385221e4a58987141121f694f828c8613373c1848e2690bf17cc66f484b862a0a3a374c82104311a1e2cd8e8a88b322542b6430f911638020bec3150ef9026e1878375043e1c6432b90a30b4e168c22c86870dd2026c37b85f30c1a18446e4887d218a4b640be887f14a622cc7db819906ba0a249ca409b861e195c1ba84590d0e168c2d38a91117606ec35a809a8dd3195c1ba86870b46169c8518719225e4d9442588bb036222cc43e85f31f564bd496692df06b9116622c8719043e0c3c37485a32146195c30b8fbb0bda221c07a92d910fe237c42f906b016a02cc00b836712ce4b7431391e713e33d5c73484ef1add259e34082cb024a3b84741485f843e0c3c37487190c2e17b444392d910fe237c7dd80f502fa217a443c21f061e1ba438c86170bda3eec89793651f564bd446f885fa59a217c1878657110e0b8446d92d6910f1a0433b8ebf1bb60ae4741485fa1460d7a374c5a30b4e428c32b871906ea185430687c7109603d496c8415080602d443f8b2111be1ba43158bbf05c61a045698cec90971c6432b83750f8e183430a85a30b4e44bc9b288df15c218ac8f2927d209e0864957930c90730584443464f86ce20e41af430f88b21c6410f833112ce0c3c1b890b524ce07b43408677113a087c7158ddb1d7e088c15382bd199239946bd912f193e4be4378430f843e259c816864f066225244f389ed05e2081471286811c55026e01183310022212c187885f024a026a327c459043e259c1988a8506f2193c1818e750cea19a42d385a313e22e449a78dcd1cf61a1c9b288bb0c1a48247f58a8d857a35b24f8c21f0c9e0cc45428379061e06c41818b911cea4b7c2a4464f93e20cc4542864f12960de44fac3671cd1259e38c81f92006413c2f9901312ce3dac5708b4493e3087c1bc83028c9f11644f8832d03d2087c32780b5039203145e280f493e327d4198895113e2285c50781e502661c3c08e91ee950b0be4176894693eb0c3c22c815a867f0cfc4fa4a138cea27ee5d5861c931f1bdc36b48878396221c0af8ac892970d141a1898e91cf3c8c67483c71e391d063a08366907f2a9441f822504422a12422cbc305c120fe5528a9304462cc2415c9bd127a0bbc4dd4807844e08846594659954a19622e1c16706bd0fa628087bf0c520fa42e145dd83ca2a3219ec51914250cc619e85df0bba0cf430a8807082a3a2c19e85dd108a201c3749111105618544a590c5216a16544fd883f03d20cc2374c6130afa185481685970dd120ae4228807197e177419e84151cfa18545c54807867a1834309857d0bba211485a81bb100e175c05a8ae10661201e2ee833d082a18544228e7d1d022dc419e882b0bbb4b5419e884504aa16f42ed81bb0bba184c306880715c236320d0c1bb0342068c02088e6979f071c04b88a8979b11fc4284bcb86ea22a401381d9021a0b8a5e2d0090335) (ReplayFast.packedGroup 6 0x275c4ec8bf50b9a0d3c45c83151e51221e67a82b3195116ce2d98e7490df16049aa45b38b1e2c044398839112a0024443886f0e3216cc30a81cd1481221e439938b112a2c0444388391e9e23940ff82f71952387470c86a300d22412472c8731602221c472871b0e72250c17589ce91cb0d7c3df92651136143c15988d9853a372a44ac8731602221c2c78839013621bc9c58878910f1ee438d873905d3221c17b82e9128d221e49e82eb137521e6580858f013621bc9c68aff06cd21be2a8857d0bc616b42c9897e90c3031c95448399cea205e8218e03055e38723efc2b31b9d0a4e17682928f73236461f47859eae39a23b5cd391be2097c77844d9896613623aac8d3087d1cae2b08bf68dc314cc21146858ff60464225466d90f219b4342467385724c92247c64f06be123c5e7466d84c2323a189c2cd062607622a6c86f0dc1123e11f88a88787071c443401b891e006c957805500f203ac5d28b9d078601d45cc448f80364abc0288079007e123c00d854d255e015403a454d8a9a191e34085678cea1efa2a6c01b00f203ac957805516d1146e0dd819327a5142e32b8bca830f063c0c381d88a1347544bf900e8a070a4c1c0877c89bb310c6a744d38e0e0bb608489cc849b26344838a06847b29f440b8497150101de17b89ca80a7160c3e386b10bc5006e897807900a601049b28c9f00ee46b40958051047a134c17684b90a52006c110c22113a62e4200dc01b193e146c07380ef008201dc02886f90499134e28d830d032e1caa176c053008201dc02a8c9f0256146c9b2807900362f3403a855105da191c31f86450cde0eb433192e51756039c07780510df21a2c41c850285db006c0298041235a327c03b823d0a360144294807901ce03bc37c858f049b1a2c0c19114847b1a040298c9f0a36006c03c80ef008201dc11e83710d16060c430423d80a6327c28d801b00f2039c077804100ee014437c812b090a01548d693650606195c93e8bfd23a63e340c284c3080e0fc42a64053984608f433a80790036115411e8053049a2f342bf92e50b5a156c62689fb0d661a4440a8420847b1efc12680790036115411e84d3193e03bc5e6867f06060dc41c8804b05220a3444192fb07020c443c2423d89a64d5c11e938d05da39d211ec4d3193e006c07780e706060dc438d8391047a239497d804a89a7006c1ba895909e6050444a84d322aa3e946fa8b371671134e1ba801b12b213cc0a088950cae19fc0258375166e3d7c59c924909ba295a11ed25b00e2012a029c4d30cea134c12680790036327c20584550a124c24029938d047a12567498d7b092a3aea11ec2ed07d1014e00d80ef179a19cc181837107221ee411e87df00a6495a284c24d09a60dd47a9861d0cde1ddc3588ae489a7006c5e6850b193e134c20587bf0cfe0c0c1b8804b05220a34441855308da4b0a269c01b0a16093403c84550f7e0dd400d84f30282225428484d316722cdc02545098cfe0dd400d8141112a195c64f80ef01ce19b42848b391bea159c68286930ef9142628489868acf006c5e690888a172f3464f857d0b5a156c28582910095142e1ba87bf00f2006c5e6857d0b5a156c7a985671b064d942a88653081603ec61c90ad0d722fe4285424d849a19d412683ef8d021efa126c48500f2006c5e69365193e29c42a887550cee15fc33786630c8a0eb49c6856726aa4b946c1845507de1dac98492e7049a348417883e88ed72a7c5fa8f971fd20c143b543efa75607441f74755993e01e400d84550096496c3aa894d21ee0a42538c01b179a15f42a88a710c8a178a542d3090c4e28f6086810916360a3a4accd7b1d7e252615e8dda87df0ed489884a5084216fc1f74709856e1c220a9c1531c71236617b82f31291226e690831116d91c261528e5e884f0bdc17982e912b1006e00d842700f24b5c9218ba50e122362213c01b00f24b5c7389243084e006c6eb8ba50cf23acc38482bd1aed109e756801b9846109c03c831f24864b5c384867500361efe2778a8c8e570dc428d81eb0f7e3fda213c01b150a01e418f92d72486109c90c81e9193e146c00d8bcd1cea2da49aa857f09dd167695182f50ff5109e03c92d700362f342138b690e5637d42ce4427803639d21f4cdcd1ada0a9472e401b87d2006c51e807907d24d9464f889b00860dc496b924303da4864213871b16d242046144a3d87d2006c03c83e926ca327c44d837125ae490c0f69219225e1bc45e687fb016e112c08c8d7a8fbf0e043bb45bf8b7e28f23dfc1830fbd0fa634083e900ea2da21f4c079179a109c3408677225e0c0c32b9365193e490c96b8bfd0cfa0dd483c84ed26aa408c9ab8e0d0afa14043df84230a660fa4182804b0ed70c743b54c2980aa48948bf87bf1c191fee3fd897897fb0dd45fe470183fe353a213cc29084e006e00d807889df13bc380427d888209f421f4c499baa0af46ba4c438576378261fd27b12791c2664f870900f130ee15182b91bd5109e2138c230839109e6148427179a01e496b8c9f0d0215f47a993550b5a0ce403a855b0b2e14a4148841b07821cac6bb8dd7054a398a395d2a305e6274a213cc2900f2035c3408e711b9a34a47378035187622d473c872b084a109c92d8e6c987730a43408bcd0afa4d5403a8b6691b323646bb4a8d9b9a2a3473d4709a012))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2be2444c88922d9265e2ca89968bab1c542ea4b3f83f62cfa003c489000d05f637b817c8a3314644d64c398eca2462534d09308da47522a9ca690aa6404248cc919142930ae14192c2947f09ec4df81c9201d0d3e04b8122866b0d0419a834f147d048e0918121004d30a62dd8c2c97fb2ff41a6834314092ff64c5834113412fe62de92db21252dde5bb8e80821b0a44147810d1ff909c613892a897ef16f495442a38546372a5e7c20922a9196e2ad865b25b92f3645e8f7e89d313a487082af05663802274d0e109d237e2271c4a709c5231e176828c910b221446392ad1ab905760ea87050ec9025e0ae8096910b36644428e0297971d9422085f9077d2ed66458baf857a32825d3c0cd11a61d925ceccd303392e4675183c7199d124675b8d7d09223b0a534d18b02c229a24f9cccf19961224663465f8cbe27ca5b5c2310035068620581a096af062c0c1868a966f003c93f4b1d819a111258dcddd146a3a52583ce8f146a375a57fc37305192bb67898a351c0125be01380cd12dd25264a48d7a8d5f1bb435790be8b3316648c84ae5819a024c2204ad19d464dfc6674abd8d024d2a407c80f232d2a5e3409342951b130c3e78482901f40fc40743bba6fa033c06983ba901f203c6fa854f251d036606c872c927b37847178223199d21f60c4893c80b3016406a47cfa6261332139d1a50f9e09cc43e4a81901e42ba271c62909c529f631286270c7e4c2a53ace911d32122474a42a185421c246e54a71a19e3e548cb4a69a022462c2ad87dc901f40fc6fa880f26e209d2520c1c90382066a4f9c4fd025622a408282e28ce32c749818670819b033458342bb857647444f942838dde0a0a51ec6ed257927ce4f98ed4830b06340c281d889fb00345b544e396ae13f4271895a941322b436a4a078d22443213cc2790431256e3149010861f3cdc4ad8493061d256e4ad8f3a937323b499d49b58dda1aba28cc9b90a3226d22b1c3f50ac51abe37a86fd0cb910de20d84370d5d23b6825860488f711ec1c088ec93f70a3c1c087ce93e730ec77249d993b227cc1518dec93e73b9c14f8e1c93b33cac76b82a71c0519ce51e8290861f122479842bb861e19cc70b82bb1ab51eb610b86590d26080c5528217042a2adc32c8015002e1eb24ebc9ad013e249a28ac10f0a29274e00a91e4939f147c4c1498799d60f1478f494f915a1b4a4a1c4b3084523ee09681d908c603340134801811a20023bec00f24c51a7e9548980863b021c86b4237820a1df20acc23702b1099e24986a304cd0a564a989f31411053618e869e8273168c0a6837517ea14a432b9155038e06fc09c8abd0442184474542218e32026c00486610ef905362d5814d06e208820a6c5ab052a109c0a64295852a18540a687191f9607ac4e785a326863a2c2778129096213c41df42958b56014c0a687191f9607ac4a789cf0136261c30885491022173c4a188fb00ce0a524c3c7190c2e3e3c745922509621efa0a6c94f139e16ac0298e7b12b218442a488110299253e2d58a97084e261c2d58a97084e273c38c809b0012014c334894f0c2219843e78296929f16ac38c809b1f1e253c2e788532639273e2d589cd8cea014a4e5ce891d0e1a8c74242259c4e089465f4251994232dc1288c7e937713c453490f4931b332c74f83c51d29099e13387f6930f18544ac495da2e62ed490549599cd632f41e48e70929b073c5e749478d260d7249ec121030204b4013490783be240a133cfa704cd24165fa842691ef2bb42b688f712b923b6314847a91c73b246f982a71df922567c78852908f211c78a48878b024592213c42713a51a7e2e2869e8dd31964374487985da0a423efc40b2671117622e8ecc8fb707ec3ed47859eae1e143ef8e888fb71f6c03b483f8a021c0c2ff411b9cea046c6bd4817888a034483548078b2e30aa3fac4c9099a149c7e94347868e1072108c211004d1e462c086aa8ed74b748014699999a328412f8c7e8c9717042e2861c875f07ec1d746238c461dac5d78dfc8c471dac5d386988b67149c53a459f8f221fd445c44f783ca4cea274c2b91dd9117678482a71bf10e36835801711d901de33786630c761ddc626405380ee13dc22e8e750f720ba438d86570d06014c47e8ca905620e347058c9888bb01dc73a87b908ba0ba438d85b480ef13a44a1859f1cea13a44438b0110e6019c03b871b0e724e3447d40778b3e39d4274888700ce0bd440b8b0110e601dc4888a9110f113a62cf8e7509ee07fc40b88e3110e35741128ad1094e12f46de84e924ed167e2cf8e7500a622522cfc45d1ce913a68678f951ed2139c274859f20fd13de73a85b30c96117648288e5100e1c64004883f0afe198c2d184f70c4606c42b68c4d0f8e11746db44f78b46198c2bf883f0c3a22cc2f984f70c4e013496e8cde89ef15fc45988590c22189499f84f6920b026c403c907120a201a483cca9044a36f4482c57f0d55239647e8cc88c97192c44ac895128522e62e68604912b332403389148c9716cc029c09b175615fc337866325ca140432580531285192e2bf809b0b5a165c0eb87b905d20c345fa83151171014e5d586630cde026c2bf92e50a02014c0eb88950c961ad45bf48959756198c337809b0afe4b9428080530c8a4e3417a857f0b5a165c5d586630cde4b9428081d700ee) (ReplayFast.packedGroup 6 0x244064806d00de4b2c07b8401179613c409387be81ef007c195801b22820244037806d0462169407480f7004e1dcc11e816d07ca10620b6d2cb037603dc06483e108060c9451b85492502076418d816c864b06ec0fd86f706ba4824192432b803608c48a085a5003e024411e806f00da03a407b8027037615a4064821f160221cc51b833909da4204341871306564e244448401030e141c2018481090a22340fd88c516350cae0fd84eb038e0cac05a8363037508f6074809903fa1c1c45280f7a77e4a6c5804091803e03a404c80c909a6006c064806d003e03a400e809915f601bc2d4802301ee28dc2768f0b114e04ec8408339016a19ec00d806f00da16a406480e9003a008c04c8afb01ee08bc87685a501221bec3198a7c8123006c03680e9003a026457d802322820764450863b21c616fc46b80910a760d84201823d1c0a21b207bc6fd11ba300a00fc0c9003616a48a085a500da01bc118924325ae0c7c07b81e9003e007401188f10ac2234c58084370f0e11cc35484cb0a66076a21bc02311a61bf400e80c901ee07a4921801b00da01bc279908508ee408c60185150d5210dc20e853b0d9e27c22b0c01b24864b5c18f80c901ee07a400f8023146e13b409d8b090ac211dc785867b0252263a584c33914fb0f8c35f48f1804616a4331866f11e20ce43bb85bf0d7d23c60118a7d11a5076e1b389f0803f006c036806f003e009c0fd81db1a4222720edc01b00de01b400f8027019203dc0ed914107cb172c46883e511e107c60f8817e957307c473a43e583760cb405d85e9266d007e06480f703d24b5c921801b0b5201b40378231003e0fb491b83e520be25bc32984ed083a106c55c867509e2049c1dd89f095731bbc3418ab909d5290e7358a351b9927be51a85791c9e1cb469d49a39cd6373473b8e7b092628d24c7c023022618ac35f49479d3228d46f049318dde263a27ac4f513b9241e308861c910b01e402948318afa22ea406c03504011abe2fe880d13464ba444c835706b220c41ddc80d0d960eec2fe889900950eee8bd880d03f619744bf83bb0b7a07ec85692a9002a1abc22343bb87761b6a406c5bd101a47523c6c7990f421e8c39883db186a10948d7442b890a28d21c0c1c9120d0b4e93480f1018e1e320b3c2d317dd004e0b383810d02004c07a80b5082e105496287cf0251004e1c0866b0cfa1f1c34085a90b4a059c04d84550d2e101c9348c2d1802031c00989c5025212c4942887887030bfc0b3809b118e10ac44281e9219236fc340867d126227641c081051105239e29c86d8910b10ac8a081670252444c231c681060e3a0a215c8c705fe45040b3811511ce07a486481831b7e1694340866b0cfa49a407a8463270e11241968c511a4210ac4f7888491cf45040b38a550251231e8a08167008a02d434b8125025212c409d8a5522260c1c340916d11cd20c627f8830910b026c4a88a4314291a5e02280b50d2d20ae934925303d22c244e2476f896612dc210469781ca03b42a246858b8a0922339c2cb0e81059e0b38681110911ee23d8cff105511ee6cc8d4302e63c9a0b3d141045a026c2d285a90d0219ac33e816708f61f1c33980f524a6493c22a835d1802495c188804a8ce7103c20a934288f71a0423d80f524a619cc29c84050a660d7402593571136283a339caaf128e4e2a23dc67d0d0202d41ae869318a64e2c206934282cf026c1b3835f15aa07a405a876f2192059c0af8dbf01ea49a423184050a6a31449c38d2108f62144507432981361a12193c8c70ce6057c34b83270651314e20a935c8cbb1b1435c865c98a30c643728500948728143888a4287870f0c37c48d580e22352420c6f710824142627c4c7080a132252ec29305c5136e26d8a5c8c831a9c3208ec498973b043528ec2829b18ac0a685008da71bbc37b86d298870c444634a118aea3ed45aa498596da261412a49898fda0efa405c80b1f490c9e8f983270ac219ca436ca1113fe2834436898896232c4479f405f83f2017c0134c018bfe30ba5f3cbe7180130fe97f92e498771b444a386d8915b06ec4568c1097f34c1c4d0453d85da14f25f7ccb50a012ebe322911290f345b49a54831a15a1d0229ec8790702220a11cc2390a7a0f144184b0fa4a61d0257fcb0f06b92ade1b89253034a2ada52ac36706ba14cc349938a920f073c08980cc83bb07744834a318dca3482038d0f700e127f65fc8254849f093c5ca429f853e35aa4e7c20921d9266e645894d975e333a498c9d91eca221232ec5d90cb91c266b787091b9d220e57f88828c37124c2438eb88bb7410454c827681ab021406a45d59dfa0a9c764454b8a82150c52a44f5939e279226cc5f326b506de5298653036d04ae022812a869f3bcc1a744c19d6e12347614465929a14a21eec3750ba90cd688a89f08207040c26c427192622fba0bec6eb02f909b619a89fc805f02bc88e402d86ae28c2003c5db133500160e4826c800717041384001805e00ac0188d0700c200b468688870982345c2558d0f0c36121400183f11a1612f468984f508ca1c8c0008005080e3454003854b0f5e0f72354c1fd0d5126ce0fd89b291e3002404d88f094db073c5364b2f9ea622ea57dc02315f52a868a08b2e906b179c41a48cb821e2a82058c1f9119502ae05580b0926f01bc49b4af98e26)) (q (ReplayFast.packedGroup 6 0x51e00d80f881ff12848b540f38d02006c07f912301e60dc434b40f381e6101c07f9137028e21c40a440ff81e603dc0f6837102fe101c2a280e501fd05fe07b81251f9e051c079801d01ea10541d488691b6e270a079c01b028e03dc0f683710136113c2a8871b072205b40798545024a270c06380c9255204ec0b4835281e7006c07b81ed024205240c980f282db026c0adc01b10524d2a0a4c01b01ee07b41b8812111821a5c0784147938607b41b8809b113e0e24094801b1ece064c1698aa11a4103de020804503da450417e8ab701ce01148a080f70d0203fe89b89c281ef026c0f6871b15420e42073c6812699037e690889b03a60a3204ec28d051e007453b40958b7e20fa049c745185901f61908b9e803f006c118806f00da08bc8a0801f0032458c22a92cb01264b5c294807c8127115406483fd015a2f2c19c84f102762c0401391f7037501f600d914100de16a400f801925961154064916300da08c496b8093157201f2049c01922c612bc33a84f1096e13b45e5844507f648240ed407d80fa13b42228bf10c7e2c0203ec13b250a234c4b7401f813a024c03e801f01ce03ac00d85a922821694117806f0462234422a80df1b06495c45e809507e628145b6849f091e2fd4144853906b9037e00d914108aa291c2248061144203fc1e88a4a813b03dc049801f01d6112400d822f0136051c4bc809d01be25420a3c2f500f904c699a8876812b01b40378421012a40848e388a50a2211e41e740df8e22201406f40f780fa007c224801b228208bc118809b0356115407b81e506f625e44b4809d0c121fe43c4904d01fe25ca07bc01f0036450422a844900c2291c07b8131149503de0d481ab01ed04c603e801b228208bc11880ffa2aa127a07bc2630f4a4122049c01b003e45040498455035206ac2e5807d089208bc118809b093e455407b8a4f148e292c30282630fdd03de0d481ab013607941bd897912d220d44b940e18e260b6c2ec8ae2813b17942f485e71b0611544aa40938b9601f400f8449003616a48a085a5045e08c4030809b01260dd43c0915517ea14a4098809d0cea19ec27983310d7e436c31585e50816132c08a8c2b065a038452789650c0a1d0c0a340e181364cdc052c2f512f1027600d822f046245545fa878100fa007c07585a90b4a01b4037840b07ea03fc2328fd3136616f431384c30cbe13ba049c07d0036450424f407d803e115400d8231045e16942d4801f012603ac10f80d724b601f433a809d1bf619d478086750b52169410f8efb0cea026c06b88630eb21d7c3b1872f1a7a2eac71a820711221f6c1328fcd1e0902766fd8e51029215ec735407d803e006c118822f0b4a16a404980eb043e035c04e80a500fa373407b8149165a3472052c0d70036087c07580e101de039c6e680f702922df468e8e530a6202944f788a502de12149e941498e5a34a2070cdcd01c203dc396814881ef15e42bd8efc81c3394c15e8d68813b007c00d8231045e16942d4809301de039c036806f043e035c0fd809d01ee056c285802701c205fc0b68b311bfe354c62182a882db07ec0708863146a1d7c4bb872f02d905fe5cc8c430c4105b60858afb233e22445f640e18a6203845cc8b3117ce28d20adc0eb00fa007404a8421072e2c4404d80d702b60c84100875f0e5e1e7c0518d3b1a823e6c67d415b9bfa340c6ff8df31bee354c0f9878d1f3505266a082bd19f503de04e81fb003e006c118822f01ce03ac03780f711ae27c414b91e7217614d48a640f79ff248ec210801d13e20f0441c409d8036087c118822f0b4a16a400f80930816268a049c0eb0036087c04d90b1116a001c8ea8e6b1c4a34a40fd89b30b7a0b6c31e88bb08aa102c6008e7b181a39dc1328e6d0e52213200fc01f24b603dc00d8231045e007c049815b0292496c8a0806f02fe2f540b6916b09fa42ec04e82f882ff026c3fd92a305ea2d9a0b6cbd5217611720add2d70a5245040b681f08293006c118822f01264b5c294914102fe07c400d8231045e007c92d809302fe052496b855d063e490c2d4809b02b608f420d853323aa024c00d822f003e490c18f92d724b61574118817f0292056c11e841b0a6616a48a085a524ae24dc432831b1836299c82c431b8cd219ec259849b0f8e263a11ec5a90b4a026c2dd83ff0d7e3f2422c91c7003a13fc92b84c509963f3433d8628829312148a0821f0136056c20e84230dc22f4c28b91c71a42285c1b3830715da1fec9518149089505fe18f85a50cc619bc0b683ad0b7e1f1c20e416d8cea4b5c29491411571024e0498675003e496c5b4415d8cca06ea049c0b5003e496c00d82310125027604884f2812703a4071801b2282026c049815d0ff64a8c05682f506ba05fc1b988a511420bb404e415d812603a40718bd5239a20645938c5b054e2f42049c0ad0376006c8a0809b09d21fec951844b05ea0d0c4f88be31141024632a84b4803f006c036806f0192007c04c80e9012219d43318093003a008c57d8ad309da03de33a8b688127007c00d88ab003e02d400d801f012206ec049866f0cc619d48a080f702ba026c56c83670d9a10620aed02316d103de0dd861d0d6a0d9a049c09915e6064c8b04091803e026400d806d0462024407b870502ba2bcc2c78a370126146c27884ec81ef0cac00d8231003e) (ReplayFast.packedGroup 6 0x28ac4e881ff0232353c07b84b1018e08541028a1e8ec70d344cc474f890a463471b4745843e1d146118c8a8e8b353c1138896864b006c64541af8aea06ba0eac1d506491d0e0248ab08ac307242b046978c3a1a5a232c1fb08c91bee2c0899689ab187426a45158dfa145203ec3a500f905f637d817c80db026c03647298436156c0fc854f179a085205cc04501721c1e0c4861d10391c164dd84cc8df3074453640778afe01da1c6c38d20051bb62be8b2e8dc3026c550469f803e22ba305c03f15c9160e022887c84e7469c13942a1865a0a822b5c59526d502de0e080b70199147617f8fd4891f294c9c543e78ada0f9c56442878c8a4e2a12dc96721ed084602484ab207502c638180e080db007c03685bd10c2084412d917b03f60dac0df864f0bc21ae436280b12222092407a801508aa101c52b860b10f102c610885bd10c2096c1b581bf0c9e17840f4835d01620a1c1378b3e816301b42de886104b6160c8bd850900a608442de886104b60dac0df80b10c9d096e0f6836a8423123c7ee848f04b616f4430821122f601b42c185090162014a284c0130605096e84991110b06123c07a869308163042108c48f0bc201b42c185bd06d606f40f4821101ea102c6158287049213fc12d828e850f09ec10989a6842307ec2b285e122f6160c8888d47011202cc8858509050e08421b5c36b01e101b600f848f0a3a02c4036451d8a3a01b40fd88ce8a3b01b47a98d8281630ddc2c185bd002608cc2be80b087ff351c92a43c39d66375c1598e7080db16f40368c2c8157007c07a40919da215b4107829080db424c3498b4b0b7a45ec036858303f61c4c608857d0a9219a43818c0108aa1474304406d8a6616f412486cf00da160c8f484b480db01b40488fff21250246036858301220f0c0f481fb1a8e02ac1ac82831b050f0e0f4801f1b7d024629c806d8b7a1a7c0368b490122102c2b54091818e02d44e280c706ee02d455786ff03d207ec34586f1201208fc89f835e80db1a7c0f485bd0e564dbc05a8ffb016a031c0f481fb0a6a1f7c20583ff00da110c8978c9f09e649348f29227012201041e1469f8b7a444400f92a9138906862de917b0d3d01b6036856b03d206822c1c5830d7a1ac42de81fb22f61c0c52945838b06475234ac5b70bfd1a2694e8a148b3b026c2ce452b8bf241a20cfc19f082e290228ec43d088622642348c07002a45ba0d7c08116aa06bc2d8825f06561474508450d8d0201d225cc54901f6014a1e0c21f00350c9e14c8e668637068c18d431d8c8a26ea15dcb37078109e60d1898a83eb073c16f8a98810b01143e281f5097212cc004861d008a064c0c490ab015e21f404293672216177c58e89250f2e1a3434982ba810b18740c48181001202bc09188210966064c85586f1096e18b430e85b503ea12dc25984190c3a062400480af0246011443e8193215612e4250827922422c740428b4b0dee1a24895813d0d020cd213cc92504f2452c29582ba84f348b440a854883eb0fdc30e84d5097212dc25984a1090a002402286810cf619a4207827908b6021418e8015238247e443e8689030206247fb86db027a016c1938b33120a07d218ec009008a1434080831d004d143630e80450d12007418ec0af02490216004861d0382073c04280d1063909e630e840f001216ac2d186110b4e04e453c888f0a1a257413c81c1039e021402b831d82460c7213cc61d1efe09e400a805b0d111a162d5867b0b4a28242da46419396190462544879d26121c75a465f832a1b62310d0a9126218ea30ec0990cbe1c1c30e8b270c422eea332c21f0036215a32fd18117551936552820300364604316c681027118861538b8e8c3b19d45d5461b9bba34cc12f8ec0867b0cf450b46138e0a1bbc37e860d1655051e0638146864b02341924003811a000c34280fa8c1310fc00184408b6b19ec3348b2a8b1f44fc4ee4561838e072c4c0436d8e2e0db21c7cce1054e33421b6c1ed071d0da61b6836913d9151608c864c8a6f191429b84c68a3726ac40045158dda0b3c44144e78e360bf42da40758b5601d2185c9b509cd01d604d807900ea185428a8cec80eb026c03a80530a2a185420a8bab0c26183400485a30cee03ec1cf830b07f618ac94185450a360bf413189d88a8b487c9a68d8d1582243228dd39b13a6201a28acbab0afa014c33586150c26183404d800901f61f1c46f862d0a360fec28a451b8b2a4dac5a688f68a2b18549a14507845a1e42275c049096e42ea274c0190eda42640048041166e2c7226ec01f279511f6083912909ae11f434a816908621522269c0411ee50e8e117801a80eb0e8c03a44c58456006a260cf8d16722b8225acb6310ea1372257c8212735123e2de8c2c88f32f5c424447781023e14853909a88cb22f4797445d83761c4c2d285a9129d116631e86be886f01e409c43e5973a068a1e8c03f01d61d3a1e7c6d1072f1a3c34686be86f71e6c1d3437594ea186c26041539cf234a40a98e6a86c3259c59c432b806a46244064325a752000c280431f96de429c2e9431b84aa05d44c540f786e203dc2a242f980824a42154c365167a0d7a147c1a308f6262a131c09b00122c3211ec6f914b9081e912934a83e71e641d341f18d222be20e9c1b10e7106d600d8052835706d48a2417f825235ea0a4c01b01e9))) (q (q (ReplayFast.packedGroup 6 0x3be4b6810926761e3c3b38a0f00d608a2037c109144e01bc07783178cee05ae33a8e7481df0b940a3820902d501be513810900de02ac0848a27003e01bc077820900260c5c6fa81471ce232f41e38e6c862f051c22183fd12b103be009816a80df0c5c063837906a6004c03784c501d603bc13a863b00da283c5b6835d1136012a1a9c09b06a626b44b68a631cea1c44279924b12d628ca1a9c147179e08242798b04862f031c00f925885df004c119427986860d044c5416b818e360c13c8274828f0bbc4b64109828e29248a089c70e3607b418b89e903fe0e4c1c88f67143204240b58a1c862f29248a0814712da264408c8129138e1c044f44147949225b405d81ed018e450400d80f10e360e44420814707264e3440a80b5081a0fdc1b58353062e360c2fd839c862f031c00d80f1108220543ad86590e5a0e748288749062e4e2c1b2439d8bee123c6be8f9f07390d4e0f691410036031c38d839301e20e44420836b015a051c1fb8409081a02d49c680a90a8a20747b4881906a520766568a9306ae416c1ce4819a68a03ea40bc72d0eb520563268041008a03c2114c1ff04510cde19b8bc4851f2db4147480d9bb63af46988ebb035e3a9a402cd21015235ea248c23300a5122e248848b1af212246c047fd953e220a152c2a51ccd077e4c581e103be245a284c7fd2751122e248848b092e3ae2126c24d1995001e00385088163001c0584109800e0422001c00700050c76003831c8a37001c28d45b5800e16d2310c0070c411a16003868488fb001c23e4801800e2d5a3fec00710010f4600383d0847b001c11e4093800e024a185c0070615098e0038262895f001c2574095800e025232ec0070cb9004e00380128ff7001c46347ed800e20c23f3c00713110c4e003831285a7001c1694167800e059a3efc00710551f6e00389068a7b001c29e44db800e136a0a6c00702991f1e0038c008f8b001c57747bb800e2cca2c1c0070b051ede003895a89c7001c2714185800e0612110c007044108de00382368e0b001c38247b5800e23ea374c0070dd101de00380768527001c149464b800e192a176c00705d91e960038ad48a07001c2814187800e061a2dfc0070b7d1e6e0038c2e8f2f001c5a8478d800e222a3c4c00712fd1bb600386ec8d8f001c3634757800e1d5a3bbc00714ad1d6e0038a888e93001c5174737800e22ea397c00711f11cb6003882083e3001c0f8412d800e04b2381c0070ff91bfe00387ec8aab001c2aa46f1800e1f1a345c0070f75199600387b68c9b001c3da4549800e152226fc00709bd021e00380868c53001c314463b800e1cda315c0070e051876003862a8c13001c37f410b800e042a2e9c0070de116be003868a81f7001c07d458b800e18ea2a3c0070a8d14c600385308a03001c28041d9800e07620b0c3e10a5e058420d841f23b2067217bc09b0e323e3c91085ab00360bdc2d5858b127e019c662458b80d2331217bc09b0b56244400d88ff00d633c434082f719b515ee00389cd03f6192c33786bf0eee2c2c8f94519800e09bc3fe439d8a3244ec1ce8a608abf073c98d44b9a41216dc9a9437783c6421a1b9c91508a2278a086c10d2051090e121909686e3001c33d809486974d54676433f999a05146bf4323800e12e218fc6f50b1509e600f8b0a84c316a4433424f89e2202a0bacb6d02ea09e2126c517199e27cc24b84931992322c660804901fd091624d931e8477001c2be866f0cc616943e38a5315a907468908b4b0c11072e2f89121102d017e867813b00bd070e02491e6834334847588d2f1bae39040cdc0350aea0c7a002c0070136066c43080c701c615440e1809b033621842a881cf000a08b42b780c7033621840618005048a03140d041c3800608ca0d0c0b30485066e071935101ca0c8c06481c112960f1c466417187e2111a03fc2311845001e0d08b2717e62e3c00390bd054e2eea003c07f000e2e641b98377172a2de48ce8ba1212645cc1238bb7158616bc2b9826106e60dc43328b27065628441a5833e80ff01fc11a80070386072c579824f02e101fe0cd8235000e2e641b983710c3a19941278b95164e2fac5618bb70ba615ec431872d00fe1d7c39791eb21362ec40b7824d081611445d2419b8336187408a86650b96001c11a825717322c9c11d8ac28337172c11a80070386072c5798e0502e302640cd898b02e22bc2003c00703432bc40d08c2117760af459341a1971e0a94593400786ee070c0e8864d176e06845bc861d15862e64593857b0cca00dc00382010ebe1cbc5c1855e8c9b2e64593857b0cca18745618037000e08043ad87e7022a0dcc1bb837104762de48ce8ba10656459c7c2423b8af600dc100875f0f3e0e543ad87e70e5e1d647be872d0476157a2e9c5ab0c9a01d2093c04109662cdc093451f813610da11dc1df1f5a08ec5b2855f0ba6147c386902b0e92453a3b5c5970ed5196e0fc88b30be6196c42f478786ea283a3b9c01f00e51db69298aae8ec7033422040a784c216c40408f7b214e029a10ac4230842114c8e3420590523a2a0b8c1711729042604d828d25f627ec084921881ef03dc57f896101ee1d8c1868a3b05ea39a207bc961133203dc51d82e50136291410289d105fe28ac09981190041081607b835d0ec607fc6e740f7933225840f682fd2282) (ReplayFast.packedGroup 6 0x4f020f9c211007600c45de857703e50dee1bc8bbd162606b458a4211820600a401b8379177a2b3460f837b183900ee0818029006e0de45de803b159a307c60e821106f74ee41fb8c12842300ec54a8103183a00dc56680eb177a125c2448c1915fa0dec60b403b81d6040c5de82110076124c246839d278e2aac631837ba1f6134c028804f0e0d00ee108810300520de401d8c7516ba00f40b983d8807708441bc8bbd06f600ec0d68aad06f22ef401d81ad07462dcc01f849918660ecc38f9328893303ac84c437b81d608441bd8379177a2d845738a8714f643ec57587d300aa2c7c38f83b316810dee0148379177a00f40d68b1509aa2ab2108cbbd020600dc56e8493037200f455d40eb842203ac01b801f14fd03ae01480eb151d08460818b9b006e2ef4108837b0932124c246839d15ba318c02280fe893300c40148bbd037205cc0d683d987ee31120d6c57703590dee0188029177a4f1c0dc817307ee3102108c379177106365de8577074e1e743eb802902e629ec6318c451862063463541b9977a15dc01b837915be2b740d6c37b14f505ce8e783d6820700a401b8379177a10341f98adf159a2b3c2d883d70f461e643f28f9b156a00dc56d8abb006e0de456f8bbd277a4a4c5654029806e2ef4413810302e606b440981b9106e126494b8028837300dc4138413020506b624681ac82e7040c01b882702e606b6209883682e7040c5de8379104615c401b8827105a00f41d387990f460f5c200881e82072ef41bc88231066040c0b9883714f61f5c3ce84c482e700dc413883302060de44118bbd07fa4ee440f4103977a124c24b88370fc24604014403786f22ef40818823006e20cc4168173057a00a20b9c6a30cb220dc8c087e0806f040c5de8379104600dc40987e1093620b40b98837035a207c63882a7105d06b62b8854309f618ea0b9c3f9103e150c1ed87b30e6200dc409803504be0af48c78211005100de01b883702e6207c4cf83f9106505ce2a183db0f5e1c8c23084fb105900de01b8c2682072ef4081857102e606b401b8c27074e18ec3ce87d714f606e461e83f318c506e60b981ad177a040c2b8863b0a7e15040dc83d907e62c0c2538c4114c2297c29784d709a6148a1ecc0370ae20e9c3ce87d714f61e647be8b5d05720a9c6048bdb1f1a20941828b65170d06e65de810302e606b401b8571074e0af43ce87d714f606e41f98b5c837315c415e863b168d06b65de81ad03720fc41ec81150ad10f660d681b9080a0fc4622854b160612ac1ec4569968e0af4581454b837206b40b98103177a152c61e84610f861f5453d84051889152e1f881b9835a304c0b98103177a2cec0dc8c17133e15a20dcc3f3183a29ec3eb87e9057220241538c05170220945e441ad82e62ef408185710dce150c0d681b90dbe16c41ed87b30f461cc43b087e50a962cec12f889116aa3d842e8454b880a150c1ed87af0fae29ec391846118c62d742a183db0f661cc401a825f057a463c589821182de084227dc57104be4c821d9c5430a820eca0b9ca8309f6040c1f98bbd0ae205ca291ca9b078a30920b9c543174605cc59444fb976612145de8493092e0f660818bbd0d4615c45cd83f10a86221c5738b0302e7097c3d8410386f22ef40818c1f02e612142028c75092e221c58a417386f2040c60f83f1188e160404083790206307c5de85430a7e0f643d787230fae118463293c9162a1d9c2028c7482070de46368bbd0aee0de40818c3302e6319426b818d188e47d431d418d89ae10b42a5417386f22ef42bb848d0c761184623872307e61e744268c74820700dc5de857706f2040c632848d16461182081c379078a2ab400f8bbd0aee05cc63a849b09f6126458a84d321f60104081818d0b5d13ee29f863b14c213ec623417386f22ef429f884d09261e743eb852302de05cc2698b148ad30fcc60e43798e7a0de45cd4553803e43ea1bcc5fb0b3e1c045de857706f218ec242848d09261eac1ce8c63020e2064618912909ae156c2b483bf0aa6206a40cc3c5246a2aaa3d5c40b10750de61bc8ac48bf7167c39e8379177a17ec60c8577278e18ec56d45fb88161f822cfc59f0e7a1c041bc8bbd159e207c6098b030bf6102c62245fb8a7e213424987990f3a1f043eb84610a4630f40b787ab184a0f1454d84d30bf51eae32c8493109a1e643e08461187a1a8440f8c412252135c2ad88a30e55167e5de83790e021cf42cf47678a7e4eea2cfc767103a1eac5668acf0afa18542058f9b15ba1e643ce87a30fae020c2cf8abf0d4247523d5c81d0a7e2064609840b1f3631143d5879c903b126424b840b1839206640c85770c75206629f840b22ee4f1460e47ab82e64f0a3b3c827103e20dc2bb84990c751cf63808379177a101c2c28827103e1cf420888328e7b14fc8bb87af0e461f5c39e8029092e4eea39ed1650956121423088128e030fd441d46598a7e21342498e5a8c7745dc3d592468bf715dc01b83a70f321e8c8bb8c408b3f14fc29044c5963220b21cec49309322c4a1bcc40f10750cee10f81ae83c715bc21341558a6a14bc40584f281bb079c06e41458b3e1cf206dc1e3013e055419d80db028a05e21a9c12d200908a607385ce81df25b408c89ac80df01bc07789dc8213001407c40ef8136298c084822905e603ba114c1e512d9)) (q (ReplayFast.packedGroup 6 0x12a09ed1d7001e0b4a096c04b051a3e3400b8f0b10f1023602681ad001216a42d2866b0a721f12013c04d035a0024013808c812f24640d0408d88ba16a42d2866b032e1f12028c05121f5009e29c80270bc201342d288ac804f025c2f085d9004e06b4046804d06b2062c0c186b903b204f409685af157904f600486bf05fe194c87c86f8812f17842ec8027035a02340268009012e0d640c581830d72182426f81d923521afc17f86530d0243e40a1863309ca4d2a04bc539035a02340048283012e0fd48d980d182a2111a04bc08d012e01140c4864c812f14e401385e1035a0134004809704aa283c3428bfa812f14e41ff86931821009e8ec808d080e0fec2ef8411035a12dc01382830eca24947918e1505723d12013c4ab011a12dc20885df082a0fec20380270bb2161402681ad00120d640c581830d8a1ae48f2909303b2005487487770616146c10482cd0aca18cc13840278092013410f81ad001205bc04b813d01a2062c0c18609004e2494096876281a30a0c12a8c38811b023420881ad0bbe105477983590d8a034209ec2dd1d66375c6978ea50af20caa068c4070092072400491d7024223a405b89250a060b1a046c5df035a0024068808d0326100c0cc840f2216351c5bb81531249023606885e10bb2177c29c81ad00123bcc1ac808d030a106c16e8925087604f20c2c5e10bb206b400491b3086a04f6329878881a317842ef8539035a013410f8009030a3bcc362813d236620f40688435024619743db8786827b106c09e891901a210e487d8e8a830b177c29c804d043e06b400481930806103c885813d1232054e21f81518bb216543f6413d9d1e3acc7578493160d0136026801b027a10542ef840f040904f6026813d031a14e41bd8ef2827b063409e804d031e06b47ef83030cae05440a9878903a90546181801b030a0b340a841d580363044346869323a205420a9c1530505063609e8fdf0f7206b409e801b11fa32f209ec04d031e3f7c09e818d03aa0d640c9818b03061b1435c8789046e078c00d81d900a613840f991e51b1a0b6428d41f3a1623dfc374890483c707541ac818d031e01343628237032604f47ef81cf011a078c858408d811a47920eac13d0f090666022839b0ee204143e49110832306040af8984831b01342db86f70dde06b4004862b0dd905f622d83c2827b04f40a9c37b009904f609e8539050504f6026818f035a00247ef83030cae1c4c54887890cca1a4c11b813d07ba03ac7798b4f13f904f67ef8713031e0c0c5488693046e013432b8789027a06fc0c482e304aa27f41098a1a827b3f7c389818f06062a443498237009a195c3c481ad00121ffc51f82e313fa073c09e8045015e142a026c18f1fbe063402688e70316065c90481531a420c0c54887130a120b4413f4153831e239c0cb9209009a006c0d68fdf02a604841818a9102fa054647e815082a7283c0c7801b11ce065c12681ad11f90136473871303223f7c3dc81ad031e06341ac8197204a064490482370da206640c1818b02de409400d805302a6073c16f9181003637344d184af0099054e00d80530a6246dc0a98e7b1cee124c7354199832e062c7fc81d5275214c400a8f4b00a646dc2104191831e065c8128359031a34847fc87130d064604210418f8f7e3f7c181837903e612d40cc8191031e0dec38992090da209fc69041998d0212d4335839d0e2607cc1d381990a1236da0ccc6d10a02066451843a786f612d21cec4b506f607cc34084b506b2073c6db923b011214e4917437b8d723d4c07d437980960b2c3df42d3851a012a13fc6f50632075413d42118e5a086a0f9c04b096a0d647c68211096a0d647c681ad1fbe07cc4ff89bd241e23f43a2801b129907ce0d684b5065a0d647c6891b03ce09fc3c5878303e60fbc29b427f86fa0bcc4e142118a72122a0f9c35913ee0cb413f8f8d1f8a3db450641b98bbe24920d6c0b50a7206b40f4801f138a494c06280c3033a06e409188868373007c4e280c5018607a4929819d035a01243548023236e1d0c27c41ad8a7205cc22481e901363f7c00f89c50192031c0628ef306b20b4c0d686c50d7217643bb934b0c561a7443287ec835b0cb404d842107aa34844f58951142a281450581e5085241520c6c1930cbd05ce05a80aa820710cc0ec40eb8e32026c00485ab0b4601d430684150d0219a433086f11a8e1e5c28f81f51efe1daa041c91d00ce254a02ec5950b1205a2014c029175900ee0228017024a017400b8045030206243da4031919215fc018856c806f18ac2b640298cea00a2018c5b9142500a601b8029006200ec041840515b9020e01b803b01062ad41bc8adf006200a45de849727720fc45674083807600dc0418ad706f22b7c0188029177a10144cf8adc810700dc01d8abb006e00ec0188029095601241bc8adf177a14fc1f88405159e2b741eb86a30f5e1f5c1538525158e05bc8fd403b806210240144031806e2ef40818031090a00ec5668c1d092e2bf459d82b924d6301201dc031090a040c01b8bbd09260e7456e8b5d057249ac60440318206084401d8031037203ac0c6802906f20fdc0418c7502e63112041cbbd0aee0e9c3ce87d70f321e8c1bc853f035a148462386a70106302c9008b88831b040c108803b00620de45de837b03e60f143e08461031a) (ReplayFast.packedGroup 6 0xae040802b03420b0c00f8455081e103405a80ad0d2e11c403787fb046501be07280ed07ee0684161809b03ae30fc132908300de416c26684cb09e2042c241408180560684161801f013649cc207808108aa103405a869708e2028461f826500de1c9426640a18ff61efa040c1a100561a5c277402b88aa0b0c16c8081084200ac37782750d02499c0d0849f12ce05540508feb0da6076a050d29309dd020601584550dde09d4340926701361bdc37e8371093e00ac16c84550dde09d43409267003e49a416186fd05c249744b3826f047100ae16c84550dde09d4340926703420b0c2c886f70dfa007c04d831b1cf634a465e8e6b005602041f983711cee0994249806f09e2067c99840819cd634a473d80d7084239bc04092931fd6188c734816f0d4a11da040cd29010239ec6b680a71f3639a43d087310146028458b816f237211d218dc2d904ea0c2e3408e7885b3115437782750d02499c04d81a105861644651806d08161a5410f90d1093e42c44d142758136007c0d08b01002615442c8926905861bf422a85ff034a001c16c827506f20b8a13ac0c716020b2c13a830b0b12209425a430b84ca1fd457b806e85b3068400f85910136004c2a884550bfe0694063925925ca0b0c37b86ef05b212c43249249060e0c2a16ec0b50fbd068604d86770cea007c16186f70dde0b740d0430b86ce211a16ec23324e64d2a16cc12903d22052161c5910dde1bf400f809b1a3e10242c0914124a60b6433b8405058642f4557845505ba151c2b6862716161d0418d42dd81360b6433b8675003e347c16185910812494c2c083f1080a1f7485e8aaf0dfa046c16e8f75229246d475d42dd8b820b6433a801f080e10249298405217a2abc1d5880485b3101c37e86ef0136007c68f80130d0610142049141230248249298aaf0026076a169c3b1252a0f2a168ca05026227aa11cc2390f7109c6170813fa45e4a040aa412f876a18943e5411f8a8a24bc08f894080771034204803b0e32026c00485ab0c220b4c168813f1f4604bc0e481c107a204e4191866b073e257209fc0eb0e32026c00485a70b46223c2d5801b06461bd41cf810f027e25740e0805715320e4c138805303ea093c7e984f3010a132a138c5a70b4616ac38c868116b609c4136884685a316ac204803b05a21a0400d934a85a3184420485ab0b4e168c38c809b00120b5c2a48669073e0b4428f42d781362212169c6750cee2212168c217059f0e345df42c78b56006a06ac05701a904fe38c809b001217cc7bf866112b900ee1638681058e00ec20484531bea04fa163c4531bea102404d87cd027100ee229840d08121c6404d8009007504fe33b925b027100ee2d185a70c2240140b480fb0cd604fc08780170d1600ec382424b8692092a150c70315010a7e0278446850f3e8402890fb009e02e20a0c141226d09fe407823284f734842264271813600241af831f247d099e2c68c1484bb010487d88010249093615886f280031a645ee861b0a1e0f2400085050566377c5bd826718be16c46ea4213916a290a105c4b1043907f646591988283050486c8db683e73d7c98c412d807e3e8493c87bd0259078e5c28dd683ab4c7c42541b782320d0c6b741ad9f4e1c2a0bfc2cf05ae08ca04ac6b50d961b043668675050e190c04a8739035a36dc013817e835b189c1888bc1003a11920bfc0a902fd025632180270d9a1ad436582870cea189c3608f5b24a22dd41488fbd1c1a0c4400780170fce3dd40d68095166e34940548d9e835b36dc054801f1b3d05f61f18754812b189c013877d05221b0435a81fd012a190c5a240958afe05f431380270efa0a4436686c10d6a07f432b873911c222f404a92f282fb19140be41a18afe18ac2d6419f88620ee205dc09b001222ca026c265017622f2013c04d0036067c0298675004d067e33b80268333353c6bf825d1add0136013804d035a00242ef823a805300a43a8418f80521d4a0c6c6c10d6a1402026c027035a0134004868f08b10136013804d1425054669081931c0905065bf8193226d025e3968232809b06b40a0804d0c22116a026c1510a7244040a08027035a05bc2d5857f0dee1bbc00486a1012e01320a8c0270c8a14e40a08591004e15fc37b86ef0dfa06b400480af02a205f420c85bf245a12b42b6417d8afe0f7a0a8c7db08b5050601381ad00122382096c5af2631025e2fb81b6805f1c24150829f1a9d009e29c802f004e1efa026c41f1ff22ffc04b402f809a00bc0d68009027903463548b70805f0634068817d025a009c02681ad001205440c581832126002437e8b01005e063c09190fb09e61eec0a08b97087a07620c7c18b0306200410687ba831b009c3c240d182fa04b40d680090ee20d648888b4b05063bcc068417d835a0634013817d035a24920c6c5ab009904b629c8027009a04b43779209030a0634868820923ca003434f8232831b04b401385fd0be606b47ef815388b6249424f8e70825b054c09641858d2647f20a9c539004e01348698209204a28f41ac89be825b04b429c804d035a002409e815185b61e2209ec713079d04b629c804d0db204b42ad820b147e09ec7b2819e825b14e402685a91159023648d84511429009e026808d035a0bfc0138009046216a42d286810cd6162c29c828306b204b409e85372306)))) (q (q (q (ReplayFast.packedGroup 6 0x9a625e9164848f1604024801f09d1086e10d86751d65086e6eb82b30d0239c20c7c18f0ef609a201bc6bd0d6217842ec80090c7a00da0e3c563088903f62f085d90d6e1b3c0dd86c3038e2a7c7a985e10bb21adc36781bb0d86071c54f840b082e14cc29685df02a603f4364828d054e202c7d28dc50512091c10d42a78d921b3c07e81530bbe105c20581c7037617842ec86b70d862a7c1468565041a1f9c153821b8436095404642a783a24d4a146c9cf124a086e74082af1d65071e36793b5093e03f20a9c417081602aa093c12912c635b207ec40b0d9e1b240a98b0101fa007c013812713e103f60a9860d0d921b3c58085330822105c29c81291ada071c6b684f301fa24ec22882c081fb133c79c84d701f9071e2f285cb00da0db4831896312763ff44fc837e82a71adc2a48e74828701d430680b082570c1c4fa40e3914a038c176411385d628b2080c2c70d5503c607887bf0c7219d413a8b2081e31efc02d857f002e4e6c2cb821d001e07e47ba866f0cc618fc28c84a9075a0ba437885bf117a07242e4811315ea2dd202dc21b02023e240df822f05aa016c0e782ed028603c446a828d150a203c188883881e306fc0e782ed038e1eec54280f109e204ac3df40f185da0a4431785ab01e244fc2a485fd02a504061538675054e3e241708101265a35b2080c21b045e3e24080874316410b8602d859722da4e247ca8274854f086c1178f890b2e0a9c7868475020246dc94089c0854f3e2410d822f05c211d40808597054e3c348db928111c60f1478142a79f12086c11782e10b2e0a9c1788ecb25023c32178c475078a17548c08f0c85c30e3c652421b8436006c7c489cc8437165c02d821b05aa3e24170847485d315fc28c863f009a3dfa170c597181e016c10d82d51f12014c33a817a85b3060c0c581d885af19d434082cfa3021efa161d181080e10142048be50c22152434081b1073e0aa40ba42a38e2621aa0d1c5c303450a4e934855c84eb465c28c880e84e70c4c149419f9b26067c787427185660c9a137c8eb12f909b619e8a0e84cb4e141fe80470812160442c822906721d942b5800904c9099e21f87650ad6099609d80cc84c72bd42a44239a19e08ca114c859087d08860238409003211bc3b942178d0206862f9809b0012068407d85a30b56085c2ed85c50cd6198412542178be6026c00481a10cd619843c68075202600ec2d582fd0036098c1368b6d03b723f465f41a18b560b5a0cfc2bd1bf9061e0138c3a827f065c4d440cb8196087c00d822881db024c2be92e50f11032e065821f00361c6c09f8fe71f96014c0e0867501da1efa09fc21f01961c6c1c3813f06aa05540c381c901da05320c3c21f01960e1c257415590224bec40b413f81960e1c38d8273027e053633b804a827f087c06583870e3604fc0c184ae827f09cc0fc83650f5a04fc02584b1273504fe333818d0c7a190c45e40ed896213fc3ad93a90e51035615c82a28197220410f801b0d024d3444086770e3640d49cd84b1096902e6933845a800316ac00d82e5017204e42cb809b0012221433480d50b4e0b9459e85ab003602e409c80010196196a000c5ab05ca026c44286690b4e1c6400d80b90272165c0048661059e0b9405c8b3d019616ac172809b110a19a400486610e321ce4000801b017204e42cb856f03ea3dfc2e2920b027d035610b885f100e4e941918661220d032e2d5801b05ca04e404d88850196433c33487190f723a2c308803b0c2a088439c823916da00749d440cb8e3216ac065861d051217c42cd84c08197169c38c85970b56026c00488b311be1ce408785c51502093a000c00105ca1c647f385ab003602e409c85970136002421391a909fa195c10c80d10be6003c11080771f4a3692000c2e50e323f9c2d5801b017204e404d8601019619d427884b3219e02143dc80010c2a3a2a065c5ab00a502e62d582e50e323f9c05c80ed021502e617285ab0036014c065866905ca1c647f380b90b4616ac00d809b0b9e035420884131f1e09c4429850505e1035605c85ab00360b942e780cb0cea1c6404d80d501d63e3c429872681ab02e42d582e50e323f9c9178529084d032e05c85ab05ca18442048615080a152491781a30a52032c18c8d2105d102e62d187190b0216ac04d8009004e0b9405c86110812185406a86570e72043c0858405245e15bc30e814d1a421ee40f583e481ab02e420486110b4616042d5801b05ca085c9cd8807274a002c7ba80d52302014a06ac01b25824ea419140b98b461c642d580270172035410b885f1f76176c9d28075082246042a493a90345035638c82e50cae0354085d181217a1a0a06ac2e50b56026c442867506f102e62d187190b56026c00480eb270a104c02390131f1e02bc0e680d5200622a405c83ad04ce061c32040ed8cae109a06bc80304062a8a058c1b10a91029e23f91551f79028e30a8713014616f412386930c56102c2be8b4b03f6328c05887ed0cea1a1435784b8814716f41238693004e42b400e800d1696049405386c5014615f4315866b07761f1a051c5ab0145029e2de82470d261c4c20586770da9028e340884f0b7a091c34980a70606028c54840a78afa213c2de90ad003a091c34981fb20ca1c5c3fe80a38c1e101c9b1934a814301b48284081820a3202037c62d2685) (ReplayFast.packedGroup 6 0x16141b983fb003a0a2c0e4822b0636104420a8425011a0524340866b0cfa169404986f1030a299c2b681c30c320e1a145c381124a00242c281f906e60fec3b288d30c324b0c01385f90b6e00741158411082a1094046831b051640dc1c3c8bf00962f8462490db057a37046ec8ddd1b223de4512401d870207e449283fb0886161411585bd23aa42b49368027001a0074092804a84570e040fc822b0b0a10541fd8387124a02342218411185609545fb8764870f07e410d422b8702038c1c081f90292086c0468387045643b425a90fb050e3e840ec8254870f2a5c0fcc4070d0207e21c0c149003e0aa4009437f865a081436a415b81960c0a0a4c14902b60dee30a821a86e71a041b6415b82921a0414e815a83bb0d9c12a4149889205242be850d124a08a41fd81dc840b351434983068293026c1b98149082a006c04d820483bb14340ee4373880e0776340815a81db07745af40eb81d61efc20a86810cd603b4118934280d30dcc035806912010dce4898067128107e60fc8b6b269507e62be815b05fe07e433b80930b4a2dac33582ef0f3610c48d941f983f21684939880f0b7a1cba1b6c27f00ea0db4180815a845320a4114436d84fe001418082fd00ea101c153c0cb054d0dae469856317e109fe0da85a9227e07049c680090e3609fc1b585bb0b6e175c3789081088e038a198c19316b109fe2be92e1271a44fc1b581c10b7616dc2eb827f080e1d94071427f8e363f2c0e092670afa4b841b5836d0b6e175c2de833104fe158a1b6cfcb038215f4970836b0ab216ec2db86f10eca19541dc8cec86d70aa438d84d0812701d404940db9326036c50f435b803e4b82154c57f0b560aa4331866f0f4908e62768238855316ac36581bb0475092e33689c2833b278c0ce835b06aa0aa44f1850d033a278c125836b0e32026c01d889504350dae69089c284970d540f58b3d0726168c07d824a833b427c4f140c383d2072406180c502460672193c6510c65056604f8158839716ac85781ca842f1a0410b41db8036076a170c09b001219ac330421796d601d410b85ab0136239210bce0516da0b8410b91f285c303ec702429d880e086a12ec90308a225e2110cb3704b907665a592f500a906561fe822082a323d477740e1804e054438982e1219e1ae437f9191001203842ef82330655054609487be82070b6425840cd88ea0c9c057c2b30539022e29386ac800702bc0018681032606ec0c08189008a19ac04592ab114e040c1a9408b8cee000c2048681032606541b584c313b20fdc1cc4003816a000c01385ab043601140c98189032a0dac85581bb015e160c4928b1d0b5607443098e050119000e0c9836b037602d41b98045031206040c981bb032a0dac855836d0606022c10d80031249022e3b180cd011622a40ec4003815e0db41b5850d008a06240c0819303760654855821b060622a40ec80b711d2000c0a8844c86e702bc2c1437190a607fc226436d832621ea1b5c6770d0201140c990bb13b10be633b84b4852310b4210427384e60a4206ac0d51eb1075625281d4849f007c17c41cb8b56072a03ec24f21ed00ce03e803285471914151404380861dca1acc1bd0ac106fe0e781be869f15f4342409183f202421a4cbe507cd0cf68fb8a54867706ec1a741bf837e136a19cc01b21ce009c2d585b4853b0a7415a8d5086573d4c2da86690f110c9e6c08e67053611d20b2c3e102ca210c4698ba70b660eac087936f08310c863b286f720cd0c7e9498cca8213042407a431d8d463aea18dc35f004e0d72189c2b50566357a178c4871d750bb687680e388b6038a174c9af17e903ee2e085c501f505ee0bd827111b23782170c4f1022d0b7e33b801285831bd454e823705bd0abe38d885d24221ce418a8236854f0dcc10d429f9a0237546e88bc707290a361f18446848f1c4c16d850083e701dc43940218042281203bc5a500ed05c661d836682ab00240b8845a80670c8468380331aad03e631f88d3142503ce389831c81d300149c640e58c8a14cc09e4005800a450417e80cb138500160f68301000a039417e871b01960e440798b4302990396180801b000a01b40f68b6d24d2142437280fa800b0c040f6801f01ca348400280f91c0a0e2417e869708aa03a402586791b6d03a604d853d02aa495a072c01f01ca03d420a809b22820812072c01f03da0dac07286e104a9038e492821a80e7006407480e300860fc422a805500e503a6071842f080a115420480e922c612dc14f8f2700f23ca46a18f210676380a074c4050581038e8b181bb048e0a3415380e30752010c1fe841311a611bc07484c708e611ac0668bca81d30ff423786fd008612ac60381f3020a166430540e3854e0a341239163008606ec24e83a907fa301c237801b00e603a405680e2854f091c02183fd08de0a9a146c24722c6010c0dd9169217a44d42c383fd08de0a34295919103e61bf415741f395a602b40f942af837604ec4b74247a2c60ea48b18247096e0abc1fc82c1853e05d2123c2af048e42f41fc82c0848f0abc1fc824705830a7c14742af80860a7c8b18457068e107c6b784bb09450a9e5f48072853f006474191690822161414f85f118550a7e1fd840717d24f2c21f428d8eaa110431286270701015602a829e82e303340b84101845e040210dc21b1d59)) (q (ReplayFast.packedGroup 6 0x1a742a486f1005615f400e938d0182007c04d8c2d0ffe1cbc0a980270f120e5c8aa859506fe109c4af40c5803a007c0b692e10b4a00ac0f9840f24a6091c2058455271a03148a6812902a211ec49c40c5803e49a403680c10c9e48fc06292f700e221e20b6c0c102d9068e4e185cd13c90616015826282e31124098c71111da0e0a07fc01f013625e44bd896512c236fc0d38956818727244ea8c7d0261030606080c3009203fc00f840924d2030420383f101861dbc2798bdf1516153c22a82bf0abe0ef44e2881a8187080c10e8409080e030c0b88d208187030c4f84171803e06140639259003e10240c281a5080a101c0d1823d0dd605c211ec405080e4e2a0c2c0c3043a101420483f1080e007c18c83590a262abc0c29105116a186c34c88f317b106161ac8aaf23720332061c21d0182030c202840907e2101c00f8679030a08f4929861b16da1a6428787f1155e1a8c18c938b0a2646d403589e4847b030433c867f043a00142028409080e007c0638b6d138a05c210ec0e90136285406083a5089208740c28566843b1ee44e1895100d60f4c3d4879509ee2812101c67501810616060801f0cf2004a072c09b089e080c00940c181821024203801f013619dc2838013226e4d344e140c19cea10140c2801f25c2102492985a5080e00ac9c6826b018203940bb821d002e08f485e870326121d04147423d803e10240c280c101ca05dc2d2821d080a4b8413584b1003e115420481850182039411e917902ee094420292e107e2494c2c085a50fba313c7e980cc847b002c0bb85a50439039600f80c724b210240d2818525c21014203802b0b02039418383671d050616060938d084d030600f80530056117c22a825b030a11541d284490136255c4b48979018225ca0c2c45504b64e34015845f074a112404d818505ea291c5108a4b0183179c06041859452296c53585eb01830304169413d940a29445109047147503962d2813d030a1cda061c261049208f406182e5080a10241f88407003e494c970826b01ca13cc40640e585ca4b8476085810b4a03943ee91b5067e460475e4261849200ac0618407003e098417292e1110e377c03b824c84d7494c16e8887155d09862788ebc84a337d4149424981860b9404d80e90f2209248aa8426849308f404d89e3089218143f987a708aa0e944ed89df07620f2a11ec0c305ca101c00f809b043e1e4465540c3849208f41288005062e030c72a809b13c611244dc89d4847b101c00f8ccd04920c5c12882610187160404d844f03ae19ac3c884050812007c934876d03d200148b280c3047a001a130c251000a0984035896484c3395422489b9013601ac4bc425184a2460473a4251880e0c5c0cf4249862e101c00f80131cea46040cf412f8caa04ba0d1c1a306cd008604d8a1500422542118cc2300a507de2c985910f124dba0bbc01f03ee0bba057c0af08e9052638981488197262c3dc8e6902ee34a2034c881000a2dac17e83010d02032c124823104a23ef442884c900d23322128c0cb04921532065c0cb049319dc44040cb84922204082801d06020bf443d90f9258a032c125c89b1385092614b868113b108c6440821704622204340801d05fa0c04204815b049508c6440800505fa0c04153422b8f7e47340bd42038cee00241ad844e83ff07fc49a82e7126507fe17a82eb132907ee00f828683f30a646c441e18b4a19bc33b867503f6192c130415186ce0c1c094815083a723842c541b1823a4bc20c6c5ab0cee19d409c81a10ed506163478a128287236c934413f83ce078448540798afe16542d68611054204e201ac035116101be02b8102801b00342cb807900de026c0048a530bda051203cc09b0012050a037c5ab001a165c09f809b0012169c0d88893058e0c8c2f9935b00de002c2998f7480df16ac4a286868003000402d400d8136002403780b100de00342d5809b0c1a19d49048413086e1a04037c09b001206c42d18075001a04fc2d58079279e17b4247841300dd051604d80090362284a006c13f0136002438a85ab028a00747c786170bda17bc529926104d6003420e922d002a0a048028e8a801b1c5430b85ed1f763e3c04d9179001a092413d821a828b177c09f809b00121c5430b85ed0bde294c09f87150c2e3e3c2d5826b028a308c38a8f8f0136173c429821a828b026c09c841d050248b209fc6150c22026c00487150b5606c40e980b103421e3400d8a130da2400c2028138826b23840c640d794c601945248a0f12da249c22882f500ce11e44eb8027028a2992032c92712da01940768185025225b453189ad023204fc6b6877f05d6277451987d9144e17a406b89ad12da04643bc873f14be04d4233418580ca04a4493896d01da298c4d68119027e35b43bf82eb13ba28cc8aa87d90406289c03384510e6504fe08c8301027e2772032c1eb030a07ac2c78a6312da009c532806508a2283c3bf88b903fe1da20c2d3170726032c489414996021a0c4398247204904fe032832481d704a449d8d6c81270d9c8ba401d829216ac0a482a903f2086c0a482310702023400e8093080603ac49290ed169626941e4825081d708b40a4409383f20e0400e822b06e6024c0259265027e106a049c381003a08ac0fc814905fe1a047de80930d9e106c261833101d500761c08009124a) (ReplayFast.packedGroup 6 0x144914011800a24b2004c0051251001e004800581de011c00f82df003e011c07480050606008400383070125001e003802101d202cc094801101ce35ba008c047003a19dc00840078042001c00f92d9008e03a4181887f003a026418382050022022c3a44099808e001400f809386120b2c33b83a0811723843694021808e03a41ae83670d2630dc1818657000e007c96c90c500420014056808b0e1e4d32045d3450ce500160a1813b0042011c056801d003e001c064800513861004209846926a203dc4ce40058116001c00f92d9000a011c00e81290606047c43f86570e26031409a8c3a811702cc002c9e502861a8400284f502a2145c0ae813b008e0074003809b02ca0ea40454005808e007400f8007000a07b40844005800a3954350826f0042022404d89e30e1a1a8404c8007130604ec0648469027a0f844f040058136278c38686a1004202640238005130639544ea93610346423419989e101262742059c047003a031a023c0470296450424f80b3029645040b340b3803e001c0a587811786450405990c90ade1e041b3835d0e260a2448785f50d7d02ce07780b501660c3402381330cae06ec0a585a90b4a162c0e9828302a6117205ac047061a127a059c30d008e127c05a801f197e03941e483c70cae06ec003813101ea39fc73e80b3015a017c9c24167808e04ce2ce80e4816b0c3418340478266052c00f800701ea08cc20a80b51726011c072800701360ff49c28689015a017c7a040b58266001c00f80f5082a4e349c280b5067904ce73580e5003e04ca0b0d20b0b8225720a8d2b713c1052e010801f00a6051e33a822b0f09050e09d80c9003e001c7e3413d83461d344f241098212270a09dc0e501363652099c3c9197904c600f8007108902ae33a8490807b00f43518493015504ae33b857a824b4d544614113856235ba085c675036902fe4d08a47017e443a07fc00b038d03de1e480e481df001c0b940eb828e044c4b640e786520396003821a81971a3c34d83628023004418340258ae61ecc3f580248183268448489b703ce04c2035c00b00d502ae0d687f68153002c7dd40a5a3e2400a050c0bb00ef002c30b40758a5e0f840b081c10641008e1b7818e801701d400e85ab0cea006c167837b0892002c74540138ab6083c7b2400b8b56006c0098077003a37d44b3813923ae002c0078ab30045004e03b801300e901de16385ab0be201d400e85490b721e5c1748f69004604e2035c0090892007403581b907f61c4c16d810b0b0a08a4154801d0f7d01b600b813b077d01ae2c292c307f60024224802300d62494208872b0b0a4da496183fb0eaa1d9486f856b039e4c7c2da8e0c80d7002422483ab04ce2492011c06b003a01b485e8297230242f420880490b0a007443983af004609fc91f4023803a05240118027024901b600e80cd055219d4118406b8b0a007403a8a8b0cea0332015c6d110221b62012c00723c5008600380aa802713c40b44011865a0814477400780420094052809b000e25e40f280a1142a0d041be878f0e7e11540108a63023a177490b814b14d604cc0358a3913c60bfc04d80eb1ffe2a9a003c455004203a403680070e2600442798bdf005614043498aa7093e009c0948d6d036203ba008c02101d21c4c00f80531cea127c32b87810d0600ac03b40078cee03a400f8007002203940a14011819603a400f80070cae0044010871300260b9403680a50e220b8c0608539081a39541c287930e9602a4477835d01ce092a065c0e9003e001c00880210e260b9403680a50e22115404d82cb018214e42068e55070a1e4c3a580a911de059c58740a98252145c01080e90d26081435d8d6f015206c407b89ad066e25b2060c011004203a40c340a581d203040108533014a0044322833d0db103060108027004203a452480c117f2004401581f0818303a44b28a49025204745fe8d6f0042030400f802b019629346cf8bdf0d8d032e01080c11afa35ec366874e818f0cf45d740c58dae08146b740a5804e0082036c021004b191438980e90022009c2998c3a804303a400880c1003e112404d802105ca00940f4806d014a03145c5849f149e234422a80b512ce17346df8c9d030a04f2062c0e914a1029601082f5004203a424f8025016a1154036802103d20b944b380e90022030400f897b1716028407f88550b9a061464e406d92a2008417a80e9140900960748025140a009430f8020804b03a41838e55004201b405080250c05028604d80a480db03a4183836700420b9400880c1003e026c24f8a51149e11542e68967130e3c5a012c5cd02e10086036801108aa00947098455004a03a40108a17068a2812012c01f00da494c07480c1014204aa010c44901d2227404d8a15003e01b493480c506ce193c16e80c7141e27ac4a8811d0bd2008450281a9004903163408e8280db03a434b80b500da0d9c17c40a1a66207a41a9406d81d202d40954011805601b4050809b0196004422a85d90afa169433487c68023032c00e8153018a01b415480c10f9e1334013812500220522065c06d055215f406280c1003e026c2078c290e564dbc2ab85b508aa102c26684c302ee49a49298df50aba07f2036c0e90136328c2a8806d003a30b420781f702a6009c12a80ca818b007c04d80c517be13cc33a802b0cf6))) (q (q (ReplayFast.packedGroup 6 0x1a040d080650b56018c85781cb043619dc006800b03d233b45748b9108260c72032c21b0b5601949a6816680cb16ac132934280c7018c01d807f0acd018e01d806302721c642d385a3270a07340a540638e3216ac05485a72006029432b86830c4e028202cc5ab09b1013603684808087000c27f80e6806b023c02c40299cd6006465e40238aea00d2010c04522d5007e2fa85c8800f1c4c32286430086007c33a8005000e1b5c0c786910b2a04bc50382f1110e4e140ba40078cc6001c05580e2803f007c3668645004e04a46b78043004e06c200fc6cd00d2009c02180230bca190c31e80f5009a02ec014801f00420d0c5108d45148e14b40ea806305ca127c0328361149501961e6804280c702ec07a92a3017d0086076811d089626844c98a23136e0cbc17a87110dc60a1430380dd00c6096200fc02700ca00841a1801e80cb1b340344029804e24e41a6895080471b343598749276a009c13c86430d661c4c28081090caa1d2439c86cd008618f432280271a8a043411a85c7048206cc011834d03fe049a011c98b13ce0da404d81a513da280450180bd026e055c01480230fa20faa021c0a30e2602b432280650e7203ac05180ad0e92010a056c6450c7a190c05d80d6815718f432180bb0289028e35a864500ca009c0514065801a0192051ca49135a04a40db896c80db002c036409f8cee02aa04cc01503b1017637d805c80d71bac035408b83060642043c00b05ed01fe005808680eb002c7c8406d821e0d22035c6f705810156129819a809f058c12140478016085201bc4a108f900c62bf80f88013130c0e184c6800b002c002936f0e5616d4616857d185200c42de80e3006e011c0048449011a013c1f6805500d62fec06b406b801600149b785b518521cac0188c2d0b7a038c0238009089202342be804f07da073c309936b1c1a00740dc8055082e01ac03a9227203605dc08d406b801600142da8c2d0b7a0024046836d03b901560e4803700da02dc02a84171b5d015620d80e7099900260238005001600dc2da872b26de00c410d840b17f6015426193890011015600580d68013011c00580e3043610cc002840f081600dc61685bd0e564dbc0188c290b6a133400482d90e420cec1db8a8c8013002c00285b506da0d9c002800b0e564dbc0188008808f00140058c2d01c600dc2da872b26de00c42be817d03b6102c0e78bfb008e4e1c54680d6809f002c2f192c316a5011e00581db039204c201bc06b0539002600e8784800b001400e800b0346074c01380fd0292069c0c3832d01c617f40048037034a285404682d0806f0024002801d0016068c0e981a701c617f407e8149030e0cb42f28027006e002c2e5804708a205cc00f813d266d011e00585cb0c0a03043fc813d20ae1cec00f871d144100de0048005003a002c0d181d3034e038c2fe80fd0292061c19680270b96293c4db8a29008e04fc04f80bd0dba291482e80e114de055c01b821b248a103c0518735216234dc3a382b502f100de005801d089201ac5b382f503710026002801d0016068c0e981a701c617f407e8149030e0cb42be8027227e11b453481bd01c241840048a150016172c53789b71452011c0ac8a448013002c071801d00121124046806b037205cc13e8e8b0232100c0d48be0801300742e5821b0c0a103c3fc87ef0e961cec3ba8783001200dc4f58951017a0dda01bd0b1006e036c4ab4037a1d602f41bb89608013022c004809920da02b2002c027001600742f080fd006e05241958f530036152444086930016038c41480050d56013c224806b1a8a0492027c00b003a086c2039331009e278c8cd80c2809f351411240058bfa034c00240438aaa39d200ccc23045e006487685ab032a010c1fd83f117fe023410d4043a2c61374021804f0b02006461185a501a218fc03f805505ae2c02068c09301ea0a32043c6810b56006c8c081390cd219ec07f8045010e3eec8f380a4810f01142cb85ab031206040008211010e1cb406840ff8cf616ac00d91810272165c07f86170be646a410c40ffa302250a002c00501fd030600280c080d700140354007800e04d20f4c0050b19079e00282ec827f001409f4059800a01620efc005057503b600280ec81af001406b41db800a001c1b54065800a01920a4c0070291074e0038396838f001411041bb800a0dc20dcc00504b906b600281da81c3001407041a9800a0ce2071c00501c5069e003824682fb001c0be40f9800e03e20aac00502a900de00280368163001c058412d800a04b20a0c0050281020e002808280a3001402841a5800a077a018c0070061068e003823a811b001404640b7800e02da0b1c00702c502160028084831f001c3104187800e0d3a0c2c0071125048e003812282ef001459b4173800a0e2a0b8c007163905b6002877c82cf00144294165800a43620aec0070f19054e003851082a30014873414b800e219a0a1c0070cc104f600282c88277001447e4133800e1afa098c0071361043e003810e823f00145d44109800e194a07bc00711bd03d600388d281df00147d040e9800a4992073c00521ad039600385d28193001c2c5407b800a01ea062c007115102d6002845a816700140f740ad800a246a04dc005122d026600289208127001c2b6408b800a247a023c005125500860028908803f) (ReplayFast.packedGroup 6 0x10341f98015084a005c7d8829f1baa37849908d0080130014012800d23020024037400da30219d40008b6b003608bc0288553043e14a44d1815110023fdc32080270529002e35180828013001421182910099001e005819e800718dc7f64001800a00240008e05000600fc3b9803b013217f445b400380060024000812b1c09000e0008007096a00240008e05011201a40018085011604840c48123036a039404b4007801200047028089002a00840068069023e1904003808106e9001e00380110095008600680210011003625a8001810e00240468001001a0024242926b00fd0006004800d090a49ac000840d00f61252046c40d00010036006800901d20162043c00901031024033400d801204b433a800901d200540038677001a046c02581e11b6d01ee204800880030004096800880d32db40b28e04801301a433a800880d3001c03d871b00121a040348fe706ca226c0bd407b80121a046908b6d237a05ea037c01716f5019e00c8000809725c42e6807a8013001489b40078012001c08a80588013001c004804b0cee3732025c0070096002415b86771cd1012e0038009022a025433b83e880130a6c15682b11b9e02546e54007804e012c09480070011012e0258d6d00ce353c14c82ab1ad602546b740678f7e012e013801d00c6005433b806702da353c025819904a614546b391b906221c5c0b04067803a2f62031c0270cee0024094402da07e00ea008c027002201bc52882f500c5004600884510059018e0138011004e00b401380630e2201bc528406380ce009c037806314a101be01381eb262e1c6c1c989e502b63f2a031c1e5035500f633b812900120d9c23140018002086c032800500c6159c08d803c80c700dc0a040018102160410d8065007600140318001164a2d2c0378003068d01be031867700ca00140e8806f257603ec8f980df009502069a180370c8d01f603e80251d7501fe33a8d7080fb377401d8425000a0054699861b16aa01943ac821b0f4601f41ed8ea880fb0fcc21683f11319000600081e680f7000453140778002035a03ac00102a901c600080b880df0004437406d80020d2a032c0010119018e000850680bb000435540578002075a01ac0011f9900b60008a7280572db401584b513160d440948009142d00ae015802716da285a015c785002a1a9402b4009805a00240028533004e031c38982fd0056012a016c7bf001300b425b84ab0a66009c00484f8805b14cc01a84c30d020014299803521ba482402e802d0e2e08dc0bd405d804e001419e8062806b018c02e81071f7200d202ec533000a482402e80271db201940b680f280cb016401ac53309420524250800514b214cc211920900c6017427c8107004e3f4c7c68825022218c4038835704ee10b4059803504e5018e002911280bb0014151405980b21efc340894880b31efc02bc6811d7d011e0008de10032141c204840507e224f40238d36809b000405a403d800206e201dc00101c500de01280052302005c0f140258d02051a011ca35090a093a00bc015002e009431a82b30572008c63f82c51a5234ac27592931a5a34cc249803d146a346c11180811a31008e01280170566008c3408cbd006e087c09d4037a30239ac521848d266200dc7394023a302009400b82b90c6a00542ba821b0076008c02680d9079238f45c68e7d1fe23a32026cb550ebe1e7c6608cbf109a0c7a01dd181004a0ae415989592302108c2599293235203540e28308804b005c00a803b0cea333c8c08e99004a0f2410d4025999e009411386811cf500968c08e9916aa251c3b08ad1006e0dd41f980251d55011e75581af1d8500ee33a8d36802f005412f86750a1e0acc162913900062db4690889b06360bf404e400380060114074807b1c09005675e8ddf0cea3b14159830a801f3af46ef800f1afe0af433c8ec4801f39e46bf82b11bbd003633b810a801709341898e1e80031c64000800b00ea19ac03482fd001a16ac300815b033a059c1b2821b0c22050a005c5ab058e014c00581392302159a005c001058e002c2d580530cea01a480180a520d60b5402b81030f7d002e2d580530cd201a400687190be6050c8d040018b56018c16380010c22086c0b3808705e6002c340934d042e19dc2d5885f00b23e240378378801716ac308821b03763732000c001058e16ac00b805280030b1c38c86810002002c09c40018e320004005c2c300ed00062d585a30cd21a0405881430b4e1524087800b12ea07d4052800f002a00ec8208047009a14ec00082be809b00ec2d185a70a92043c2d586690d0202c40a1800b12ea07d40529041008e19d400a82c7096602bc568400b8b46169c2a4810f0cd2050c34080b1002a1c6401d85ab001616fc2e28421100e01f42798535019619c412b81ac801f00ec16385a70b461c642d5800b0c5203dc007804d0cd21a042a485bf0272043c2e284210936091440381bf0add01360078015058e4d2a007c2c70b56005c02987190c5203dc2d385a30a9212742e29179001e013200bc2e102ba01b200ac5a70b46018c38c900502d2005400b8655019214040a18153021e017431484d709023e3403284a90d0601b61af821680cb1c6401d82c70016063421084e3009501766fa8169058e168c2c4805d0c59018e38c8074807716ac00d803b00c6)) (q (ReplayFast.packedGroup 5 0xc7de8f5b0012003c0cb84c3061e01da007c003002600540ad800e802b004c00d83010079004e00d800325f63d9400380570f76062c00d80031eca156c003820b0465000e00d8009000e000c00982cb269a003a009c0030036002400380528007006c00480070026009c00187d9139e082411982cd05b246f4067820704ed000e003801b0026064c59a8197004e05bc10f80010012001400b867705f62c44100875d0fc600548de8bfb163628d44a380031c7a015469640178036004c0cb8183004e001c0bf800100120414119820d05aa01ac00b835523a63e3487e84c304da3aea00bc0070466006c0138009020a005c18d91bd000a16a4580803b1dba0242009c01b000e007c11982090025007e17d806306cd004e00d8129000e006c11982d500d6004c00480050a3a0d9c27382af097e00c401a91cd0841006e02c86770035007600389cc8037006c00080590c4e0254626871b227a01941b2821b062a00c4038401b800e191c02c8053002f001404a8627189a04cc0f086630cde16fc18d803b062a007a003c0070042007433b801b00020f0485e8023002d008600d8007005d007600d800716d60a5a00dc01b003a3d6c33b80510afe0404294401d803619dc003801102d5006e00d8005000e007403981fb0055007600d8041217607ec2428005000e00041e08061005628d478c82b316d600a200dc0070969006615e82a4800f00645b58007038e0fa414c82b11ad5001e0bb83c1001e001c98482ff02ee001c98480ef003600fc06283a30a51006e0bb800726122f048e18305012a071c002803300360f04007822f1545006e1b3801502de006c71c82591a51006e1588d6704b233e2003c1c716d600141e0800f162200041e0824d1ada053c3af879f007208bc003401780c200a415582991da5001e1e08061049a001c215802880230aac089400780c203341268007014e00a44bb87f6801f00044e1400d9cea00246b6400b8002019410d8017003a00040088019013e0034005800f008e04ec5da400b8022005c2028001003a006404f800d0b02087c2d28015030a01f4023800b1335005e008801905ae1242008c06705ae101c2c0805d080a10241f8821f101900362c08011001a0172008d181003200440218490802300042c0826923020064002806504364d341f8880c801b221c2c093c904d201248c090bd045a05240068df50472017c5388bcf022e40fc11f871b06be0cd2006d181217a08b4580800d0092041401d807502e1003685e8581045a460443993c9064e04cc01d859707c6034436d81c90382073c2b78756801300048c086750012077c01b80050076) (q (ReplayFast.packedGroup 3 0x3e33a800b0002001c02d8b210ade09d2001c005001a19d4001400d800209c400c800c800b003c33b80090009003e000814c800b000427c40038002216c0fc8e748003002c0028003000e003c02980030002001c11982090f0a3d6c984801101e100060008005800619dc25a80091d060ae475f4001800600140008003004e003c00a87850c4e474c626813302be078484b400180060004002c01d0f0900060018007001e00141198597043e004c313857f1552024c0bf820d002a474c0278045025200042428213055628d473e4015802239d2009c0030f09003e33a87848007003c00d800321f20c44016400f8036) (ReplayFast.packedGroup 1 0x80090c8d00066ed800b000a000c004800d0002001c0bd857f00da01e49a5400d800e0014119800d001e0a6433a80011cc9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28914 : (runProg 6 (evenMask 217) (s28914,get4 s28914 0) p28914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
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
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h48 h76 h82 h86 h88 h90 h100 h102 h112 h116 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28914 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3848,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,(R Z5367 u86 86),Z887,Z887⟩,⟨(R u102 Z1959 102),Z6490,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2859,(R Z7241 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z201 1),Z4232,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1236 26),Z5956,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2134,Z6721,Z2134,Z2134⟩,⟨(R u124 (R u116 Z3117 116) 124),(R (R Z7515 u24 24) u88 88),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4744 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1438 124),Z6136,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2329,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2329,Z2329⟩,⟨(R u127 Z3259 127),(R Z7655 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z702,Z5066,Z702,Z702⟩,⟨Z1629,Z6311,Z1629,Z1629⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z7094 u24 24) u88 88),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3974 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z972,(R (R Z5460 u48 48) u112 112),Z972,Z972⟩,⟨(R u102 Z1975 102),Z6566,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2940 113),Z7296,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4310 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1294 26),Z6007,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2166,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2166,Z2166⟩,⟨Z3177,(R (R Z7537 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z492,(R (R Z4845 u48 48) u112 112),Z492,Z492⟩,⟨Z1493,(R Z6172 u82 82),Z1493,Z1493⟩,⟨(R (R Z2369 u38 38) u48 48),Z6936,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3323,(R Z7707 u44 44),Z3323,Z3323⟩⟩,⟨⟨Z721,(R (R Z5144 u48 48) u112 112),Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6370 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z7133,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4048,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1064,Z5688,Z1064,Z1064⟩,⟨Z2025,(R Z6611 u44 44),Z2025,Z2025⟩,⟨Z2997,(R (R Z7404 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z320 15),Z4468,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,Z6044,Z1343,Z1343⟩,⟨Z2182,(R (R Z6796 u24 24) u88 88),Z2182,Z2182⟩,⟨Z3216,(R (R Z7562 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z557 79),(R Z4930 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1511 26),(R Z6199 u82 82),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6981,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3437,(R Z7777 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z744 79),(R Z5202 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,Z6402,Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩⟩,⟨⟨⟨Z141,(R Z4128 u86 86),Z141,Z141⟩,⟨Z1096,(R (R Z5843 u48 48) u112 112),Z1096,Z1096⟩,⟨Z2104,(R Z6656 u44 44),Z2104,Z2104⟩,⟨(R u127 Z3063 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4676,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1392,Z6096,Z1392,Z1392⟩,⟨Z2225,Z6828,Z2225,Z2225⟩,⟨(R u63 Z3238 63),Z7604,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1549 u90 90),(R Z6227 u82 82),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2534 113),(R Z7052 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3496⟩,⟨⟨(R u15 Z761 15),(R (R Z5303 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1899 102),Z6448,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2796 102),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z948,(R Z5372 u86 86),Z948,Z948⟩,⟨(R u102 Z1963 102),Z6519,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R Z7252 u44 44) u82 82),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z226 65),Z4244,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1274,(R Z5964 u82 82),Z1274,Z1274⟩,⟨Z2142,Z6733,Z2142,Z2142⟩,⟨(R u63 Z3128 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4764 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1465,Z6144,Z1465,Z1465⟩,⟨Z2340,(R Z6908 u82 82),Z2340,Z2340⟩,⟨(R u127 Z3263 127),Z7672,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z708,(R Z5081 u86 86),Z708,Z708⟩,⟨Z1645,Z6343,Z1645,Z1645⟩,⟨Z2594,(R Z7102 u44 44),Z2594,Z2594⟩,Z3613⟩⟩,⟨⟨⟨Z35,(R Z3986 u86 86),Z35,Z35⟩,⟨(R (R Z996 u24 24) u52 52),(R (R Z5503 u48 48) u112 112),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z2001,Z6580,Z2001,Z2001⟩,⟨(R u113 Z2952 113),(R (R Z7313 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4356 u48 48) u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1298 26),(R Z6012 u44 44),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2170,(R (R Z6759 u44 44) u82 82),Z2170,Z2170⟩,⟨Z3197,(R (R Z7542 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4894 u48 48) u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1497,(R (R (R Z6179 u24 24) u82 82) u88 88),Z1497,Z1497⟩,⟨Z2380,(R (R Z6947 u24 24) u88 88),Z2380,Z2380⟩,⟨Z3328,(R Z7725 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5168 u48 48) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1755 102),(R (R Z6379 u24 24) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u124 (R u116 Z2688 116) 124),Z7144,(R u124 (R u116 Z2688 116) 124),(R u124 (R u116 Z2688 116) 124)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4056 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R (R Z5734 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2030,Z6624,Z2030,Z2030⟩,⟨Z3008,(R (R Z7410 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z335 79),Z4502,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,Z6056,Z1366,Z1366⟩,⟨Z2186,(R (R (R Z6801 u24 24) u44 44) u88 88),Z2186,Z2186⟩,⟨Z3220,Z7568,Z3220,Z3220⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4941 u76 76) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1515,(R Z6204 u82 82),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7007,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3455,(R Z7836 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5218 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1831 36),Z6411,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2750,(R (R Z7197 u44 44) u82 82),Z2750,Z2750⟩,Z3719⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4174 u48 48) u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1153 u24 24),Z5856,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2110,Z6672,Z2110,Z2110⟩,⟨(R u124 (R u116 Z3105 116) 124),(R (R Z7501 u24 24) u88 88),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨Z390,Z4692,Z390,Z390⟩,⟨(R u26 Z1396 26),(R Z6104 u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2237,(R Z6834 u44 44),Z2237,Z2237⟩,⟨(R u63 Z3247 63),Z7633,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6240 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z7070,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3515⟩,⟨⟨(R u79 Z786 79),(R Z5320 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1906 102),Z6456,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2815 63),(R Z7218 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,(R Z5402 u86 86),Z960,Z960⟩,⟨(R u102 Z1967 102),Z6536,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u116 Z2891 116),(R Z7263 u82 82),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4264 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1285 u90 90),Z5980,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2146,Z6738,Z2146,Z2146⟩,⟨(R u127 Z3153 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4773,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1478,(R Z6152 u44 44),Z1478,Z1478⟩,⟨Z2344,(R (R Z6912 u44 44) u82 82),Z2344,Z2344⟩,⟨(R u63 Z3273 63),Z7688,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z713,Z5095,Z713,Z713⟩,⟨(R Z1656 u88 88),(R (R Z6354 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7112,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1016 116),Z5605,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2009,Z6587,Z2009,Z2009⟩,⟨(R u113 Z2958 113),Z7321,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z284,Z4440,Z284,Z284⟩,⟨(R u26 Z1302 26),Z6026,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2174,Z6768,Z2174,Z2174⟩,⟨Z3208,(R (R Z7550 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z512,(R (R Z4905 u76 76) u86 86),Z512,Z512⟩,⟨Z1502,(R Z6186 u82 82),Z1502,Z1502⟩,⟨Z2384,(R (R (R Z6954 u24 24) u44 44) u88 88),Z2384,Z2384⟩,⟨Z3380,(R Z7754 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5179 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1770 36),(R (R Z6386 u24 24) u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2706 49),Z7159,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4072 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1082,(R (R Z5749 u48 48) u112 112),Z1082,Z1082⟩,⟨(R u36 Z2049 36),(R Z6635 u44 44),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7429 u44 44),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4538 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,Z6072,Z1375,Z1375⟩,⟨Z2205,Z6806,Z2205,Z2205⟩,⟨Z3224,Z7577,Z3224,Z3224⟩⟩,⟨⟨Z618,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z618,Z618⟩,⟨(R u26 Z1519 26),(R Z6211 u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2526 113),(R Z7040 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3462⟩,⟨⟨(R u79 Z752 79),(R (R Z5254 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6422,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R Z2776 u38 38),(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3735⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4190 u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1171,(R (R Z5865 u48 48) u112 112),Z1171,Z1171⟩,⟨Z2116,(R Z6686 u44 44),Z2116,Z2116⟩,⟨(R u124 Z3109 124),(R (R Z7505 u24 24) u88 88),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4710 u48 48) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1402,(R (R Z6114 u24 24) u88 88),Z1402,Z1402⟩,⟨(R u124 Z2271 124),(R Z6864 u44 44),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u127 Z3251 127),Z7641,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,(R Z5041 u76 76),Z688,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6276 u44 44),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3527⟩,⟨⟨Z811,(R (R (R Z5348 u48 48) u86 86) u112 112),Z811,Z811⟩,⟨(R u102 Z1951 102),Z6468,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2840 127),(R Z7227 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z966,Z5436,Z966,Z966⟩,⟨(R u102 Z1971 102),(R Z6551 u44 44),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2912,(R (R Z7283 u44 44) u82 82),Z2912,Z2912⟩⟩,⟨⟨Z247,(R Z4294 u86 86),Z247,Z247⟩,⟨(R u26 Z1290 26),Z5996,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2156,(R Z6743 u44 44),Z2156,Z2156⟩,⟨(R u127 Z3164 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4791 u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1482,Z6166,Z1482,Z1482⟩,⟨Z2354,(R (R Z6918 u24 24) u88 88),Z2354,Z2354⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7696,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z717,(R (R Z5134 u48 48) u112 112),Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6362 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z7123 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4034 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1037,(R (R Z5647 u48 48) u112 112),Z1037,Z1037⟩,⟨Z2016,Z6603,Z2016,Z2016⟩,⟨(R u26 Z2984 26),(R (R Z7399 u24 24) u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4454 u48 48) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1306 26),(R Z6034 u82 82),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2178,Z6791,Z2178,Z2178⟩,⟨Z3212,(R (R Z7556 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1507 26),(R Z6194 u82 82),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u102 Z2394 102),Z6971,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3395,(R Z7761 u44 44),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5189 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1812 u100 100),(R (R Z6395 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2731 113),Z7169,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4110 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1086,Z5831,Z1086,Z1086⟩,⟨(R u102 Z2072 102),Z6648,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3056 127),Z7459,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z366,(R (R Z4634 u48 48) u112 112),Z366,Z366⟩,⟨Z1387,Z6080,Z1387,Z1387⟩,⟨Z2218,Z6820,Z2218,Z2218⟩,⟨Z3228,Z7587,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z634 15),(R Z4980 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1536,(R (R Z6216 u44 44) u82 82),Z1536,Z1536⟩,⟨(R u113 Z2530 113),(R Z7044 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3488⟩,⟨⟨(R u79 Z757 79),Z5267,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1893 u38 38),(R Z6432 u44 44),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2787 102),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4206,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),Z5931,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2128,Z6713,Z2128,Z2128⟩,⟨(R u124 Z3113 124),(R (R Z7510 u24 24) u88 88),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4733 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1411,Z6123,Z1411,Z1411⟩,⟨Z2319,(R (R Z6887 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u127 Z3255 127),Z7646,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z692,(R (R (R Z5051 u48 48) u76 76) u112 112),Z692,Z692⟩,⟨Z1606,(R (R Z6294 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u49 Z2550 49),(R (R Z7089 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3539⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1955 102),(R Z6474 u44 44),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2849 127),(R Z7231 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R Z5368 u86 86),Z917,Z917⟩,⟨(R u102 Z1960 102),Z6492,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z7243 u44 44) u82 82),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z213 1),Z4234,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1241 26),Z5959,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2135,Z6729,Z2135,Z2135⟩,⟨(R u124 Z3120 124),(R (R (R Z7517 u24 24) u44 44) u88 88),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6139,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2331,(R Z6905 u82 82),Z2331,Z2331⟩,⟨(R u127 Z3260 127),Z7659,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z703,(R (R Z5069 u48 48) u112 112),Z703,Z703⟩,⟨(R Z1630 u24 24),(R Z6331 u44 44),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2572 113),Z7096,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3976 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R (R Z5484 u48 48) u112 112),Z973,Z973⟩,⟨(R u102 Z1976 102),Z6568,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2943 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4312 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u26 Z1295 26),Z6008,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2167,(R Z6751 u82 82),Z2167,Z2167⟩,⟨Z3194,(R (R Z7538 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z503,(R (R Z4855 u48 48) u112 112),Z503,Z503⟩,⟨Z1494,(R Z6174 u82 82),Z1494,Z1494⟩,⟨(R (R Z2370 u38 38) u48 48),Z6937,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3324,(R Z7713 u44 44),Z3324,Z3324⟩⟩,⟨⟨Z722,Z5145,Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6371 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 (R u116 Z2678 116) 124),Z7136,(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4050 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1069,(R (R Z5689 u48 48) u112 112),Z1069,Z1069⟩,⟨Z2027,(R Z6612 u44 44),Z2027,Z2027⟩,⟨(R u124 Z3002 124),(R (R (R Z7406 u24 24) u44 44) u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4470,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1355,(R (R Z6046 u24 24) u88 88),Z1355,Z1355⟩,⟨Z2183,(R (R Z6797 u24 24) u88 88),Z2183,Z2183⟩,⟨Z3217,(R (R Z7563 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4933 u48 48) u76 76) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1512 26),(R Z6200 u82 82),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6987 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3439,(R Z7789 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5204 u48 48) u86 86) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1819 36),Z6404,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2743 113),(R Z7191 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3701⟩⟩,⟨⟨⟨Z152,Z4140,Z152,Z152⟩,⟨(R Z1100 u24 24),(R (R Z5847 u48 48) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2107,Z6659,Z2107,Z2107⟩,⟨(R u124 (R u116 Z3099 116) 124),(R (R Z7494 u24 24) u88 88),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨Z380,(R (R Z4678 u48 48) u112 112),Z380,Z380⟩,⟨Z1393,Z6100,Z1393,Z1393⟩,⟨Z2229,Z6829,Z2229,Z2229⟩,⟨(R u63 Z3239 63),(R Z7613 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5005 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1550 u86 86),(R Z6228 u82 82),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2535 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3498⟩,⟨⟨(R u15 Z763 15),(R (R Z5307 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1900 102),Z6450,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2801 u86 86),(R Z7215 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z950,(R (R (R Z5393 u48 48) u86 86) u112 112),Z950,Z950⟩,⟨(R u102 Z1964 102),Z6527,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z7255 u82 82),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z227 65),Z4250,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1280,Z5972,Z1280,Z1280⟩,⟨Z2143,(R (R Z6734 u24 24) u88 88),Z2143,Z2143⟩,⟨(R u63 Z3140 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4765,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1469,Z6147,Z1469,Z1469⟩,⟨Z2341,(R Z6909 u82 82),Z2341,Z2341⟩,⟨Z3264,Z7677,Z3264,Z3264⟩⟩,⟨⟨Z709,(R (R (R Z5084 u48 48) u86 86) u112 112),Z709,Z709⟩,⟨(R Z1653 u88 88),Z6344,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2608 49),Z7106,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3998,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,(R (R Z5594 u48 48) u112 112),Z1004,Z1004⟩,⟨Z2002,(R Z6582 u44 44),Z2002,Z2002⟩,⟨(R u113 Z2953 113),(R (R (R Z7315 u24 24) u44 44) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z275,Z4368,Z275,Z275⟩,⟨(R u26 Z1299 26),Z6015,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2171,(R Z6762 u82 82),Z2171,Z2171⟩,⟨Z3199,(R (R Z7545 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4898 u48 48) u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1499,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1499,Z1499⟩,⟨Z2381,(R (R Z6948 u24 24) u88 88),Z2381,Z2381⟩,⟨Z3372,(R Z7726 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z728 15),Z5171,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1756 102),(R (R (R Z6382 u24 24) u44 44) u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u124 (R u116 Z2691 116) 124),(R Z7153 u44 44),(R u124 (R u116 Z2691 116) 124),(R u124 (R u116 Z2691 116) 124)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4058 u76 76) u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1074 u86 86),(R (R Z5739 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z2036 36),Z6628,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z3016 u90 90),Z7412,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z340 79),Z4510,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,Z6059,Z1369,Z1369⟩,⟨Z2187,(R (R Z6802 u24 24) u88 88),Z2187,Z2187⟩,⟨Z3221,Z7569,Z3221,Z3221⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4944 u76 76) u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1516,(R Z6207 u82 82),Z1516,Z1516⟩,⟨(R u49 Z2514 49),(R Z7027 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,Z7839,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z749 79),Z5236,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z6412,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨Z2753,(R (R (R Z7202 u24 24) u82 82) u88 88),Z2753,Z2753⟩,Z3721⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4176 u48 48) u112 112),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1154 u24 24),(R (R Z5857 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2112,(R Z6675 u44 44),Z2112,Z2112⟩,⟨(R u124 (R u116 Z3106 116) 124),(R (R Z7502 u24 24) u88 88),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨Z392,(R (R Z4694 u48 48) u112 112),Z392,Z392⟩,⟨(R u26 Z1397 26),Z6106,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2238,Z6837,Z2238,Z2238⟩,⟨(R u127 Z3248 127),Z7634,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5035 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6242,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3517⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1911,Z6460,Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R Z7220 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,(R (R (R Z5408 u48 48) u86 86) u112 112),Z961,Z961⟩,⟨(R u102 Z1968 102),Z6539,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u116 Z2896 116),(R Z7264 u82 82),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4266 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1286 u90 90),Z5982,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2153,Z6739,Z2153,Z2153⟩,⟨(R u127 Z3154 127),(R (R (R Z7526 u24 24) u44 44) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,Z4777,Z455,Z455⟩,⟨Z1479,Z6155,Z1479,Z1479⟩,⟨Z2345,(R Z6913 u82 82),Z2345,Z2345⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7690,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z714,(R (R Z5098 u48 48) u112 112),Z714,Z714⟩,⟨(R Z1657 u88 88),(R (R Z6356 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7116,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4028,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5634 u48 48) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2010,Z6595,Z2010,Z2010⟩,⟨Z2961,Z7332,Z2961,Z2961⟩⟩,⟨⟨(R u102 Z286 102),Z4444,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1303 26),Z6028,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2175,(R Z6774 u44 44),Z2175,Z2175⟩,⟨Z3209,(R (R Z7551 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z518 15),(R Z4908 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,(R Z6188 u82 82),Z1503,Z1503⟩,⟨(R u102 Z2391 102),(R (R Z6955 u24 24) u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3392,Z7755,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z734 15),Z5182,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1791,(R (R Z6387 u24 24) u88 88),Z1791,Z1791⟩,⟨(R u49 Z2707 49),Z7162,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4078 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1083,(R (R Z5819 u48 48) u112 112),Z1083,Z1083⟩,⟨(R u102 Z2059 102),(R Z6636 u44 44),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7433,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4540 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,Z6075,Z1376,Z1376⟩,⟨(R Z2211 u44 44),Z6817,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3225,Z7578,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4951 u76 76) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1520,(R Z6212 u82 82),Z1520,Z1520⟩,⟨(R u113 Z2527 113),(R Z7041 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3464⟩,⟨⟨(R u79 Z753 79),Z5261,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6423,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R Z2778 u38 38),(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4192 u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1174,(R (R Z5870 u48 48) u112 112),Z1174,Z1174⟩,⟨Z2119,(R Z6688 u44 44),Z2119,Z2119⟩,⟨(R u124 Z3110 124),(R (R Z7506 u24 24) u88 88),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z401,(R (R Z4712 u48 48) u112 112),Z401,Z401⟩,⟨(R u26 Z1405 26),Z6118,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6876 u44 44),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3252 127),Z7642,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,(R (R (R Z5043 u48 48) u76 76) u112 112),Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6287,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z7086 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3531⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5351 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1952 102),Z6470,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z2841 127),(R Z7228 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,(R (R Z5439 u48 48) u112 112),Z967,Z967⟩,⟨(R u102 Z1972 102),(R Z6552 u44 44),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2920 49),(R (R Z7285 u44 44) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z249,(R Z4296 u86 86),Z249,Z249⟩,⟨(R u26 Z1291 26),Z5999,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2163,Z6744,Z2163,Z2163⟩,⟨(R u127 Z3165 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z472,(R (R (R Z4795 u48 48) u86 86) u112 112),Z472,Z472⟩,⟨Z1483,Z6168,Z1483,Z1483⟩,⟨Z2355,(R (R Z6932 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7698,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z718,Z5135,Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6363 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z7127,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4036 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R (R Z5659 u48 48) u112 112),Z1046,Z1046⟩,⟨Z2019,Z6604,Z2019,Z2019⟩,⟨(R Z2986 u60 60),(R (R Z7400 u24 24) u88 88),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z300,(R (R Z4456 u48 48) u112 112),Z300,Z300⟩,⟨(R u26 Z1307 26),(R Z6035 u82 82),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2179,(R (R Z6793 u24 24) u88 88),Z2179,Z2179⟩,⟨Z3213,(R (R (R Z7557 u24 24) u44 44) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z551 79),(R Z4918 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1508,(R Z6195 u82 82),Z1508,Z1508⟩,⟨(R Z2397 u112 112),Z6972,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3397,(R Z7762 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z741 15),(R Z5195 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1813 u100 100),(R (R Z6398 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2732 113),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4118 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1093,(R (R Z5832 u48 48) u112 112),Z1093,Z1093⟩,⟨(R (R Z2081 u100 100) u112 112),Z6650,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3057 127),(R Z7481 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4636 u48 48) u112 112),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1388,(R Z6083 u44 44),Z1388,Z1388⟩,⟨Z2219,Z6822,Z2219,Z2219⟩,⟨Z3229,(R Z7592 u44 44),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z645 79),(R Z4984 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1542,(R Z6218 u82 82),Z1542,Z1542⟩,⟨(R u113 Z2531 113),(R Z7046 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3491⟩,⟨⟨Z758,(R (R Z5288 u48 48) u112 112),Z758,Z758⟩,⟨(R Z1894 u38 38),Z6435,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2790,(R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88),Z2790,Z2790⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4208,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1180 u88 88),(R Z5935 u44 44),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2130,(R Z6714 u82 82),Z2130,Z2130⟩,⟨(R u124 (R u116 Z3114 116) 124),(R (R Z7511 u24 24) u88 88),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4734 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1425,Z6124,Z1425,Z1425⟩,⟨Z2326,Z6889,Z2326,Z2326⟩,⟨(R u127 Z3256 127),(R Z7647 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z693,(R (R (R Z5053 u48 48) u76 76) u112 112),Z693,Z693⟩,⟨Z1625,Z6300,Z1625,Z1625⟩,⟨(R u49 Z2551 49),(R (R (R Z7090 u24 24) u44 44) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5360 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1956 102),(R Z6476 u44 44),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2850 127),(R (R Z7233 u44 44) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3856,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z922,(R (R (R Z5369 u48 48) u86 86) u112 112),Z922,Z922⟩,⟨(R u102 Z1961 102),Z6495,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7246 u82 82),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4238 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1242 26),(R Z5962 u82 82),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2136,(R Z6731 u82 82),Z2136,Z2136⟩,⟨Z3124,(R (R Z7518 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),(R Z4750 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,Z6140,Z1447,Z1447⟩,⟨Z2338,(R Z6906 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3261 127),(R Z7662 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,Z5072,Z704,Z704⟩,⟨(R Z1631 u24 24),(R Z6332 u44 44),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2573 113),Z7097,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,Z5489,Z978,Z978⟩,⟨Z1977,Z6571,Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4320,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u26 Z1296 26),(R Z6010 u44 44),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2168,(R Z6752 u82 82),Z2168,Z2168⟩,⟨Z3195,(R (R Z7539 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4879 u48 48) u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1495,(R Z6176 u82 82),Z1495,Z1495⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6941 u44 44),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3325,Z7717,Z3325,Z3325⟩⟩,⟨⟨Z723,Z5147,Z723,Z723⟩,⟨Z1712,(R (R Z6374 u24 24) u88 88),Z1712,Z1712⟩,⟨(R u124 (R u116 Z2682 116) 124),(R Z7140 u44 44),(R u124 (R u116 Z2682 116) 124),(R u124 (R u116 Z2682 116) 124)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4052 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u86 86),(R (R Z5702 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2028,Z6615,Z2028,Z2028⟩,⟨(R u124 Z3003 124),(R (R Z7407 u24 24) u88 88),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4498 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1356,(R (R Z6047 u24 24) u88 88),Z1356,Z1356⟩,⟨Z2184,(R (R Z6799 u24 24) u88 88),Z2184,Z2184⟩,⟨Z3218,(R (R Z7566 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨Z579,(R (R Z4937 u76 76) u86 86),Z579,Z579⟩,⟨(R u26 Z1513 26),(R Z6202 u82 82),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6990,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,(R Z7826 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z746 79),(R Z5207 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1822 36),Z6408,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2744 113),(R Z7192 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3703⟩⟩,⟨⟨⟨Z158,Z4142,Z158,Z158⟩,⟨Z1129,(R (R Z5849 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2108,Z6667,Z2108,Z2108⟩,⟨(R u124 Z3100 124),(R (R (R Z7496 u24 24) u44 44) u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z383,(R (R Z4680 u48 48) u112 112),Z383,Z383⟩,⟨Z1394,(R Z6102 u82 82),Z1394,Z1394⟩,⟨Z2230,Z6830,Z2230,Z2230⟩,⟨(R u63 Z3241 63),Z7617,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6230 u82 82),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2536 113),Z7057,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3506⟩,⟨⟨(R u15 Z764 15),(R (R Z5309 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1901 102),Z6452,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2806,(R Z7216 u82 82),Z2806,Z2806⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z951,(R Z5398 u86 86),Z951,Z951⟩,⟨(R u102 Z1965 102),Z6532,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u116 Z2886 116),(R Z7256 u82 82),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z232 65),Z4252,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1282 u90 90),(R (R Z5974 u24 24) u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2144,Z6735,Z2144,Z2144⟩,⟨(R u127 Z3151 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4768 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,Z6148,Z1470,Z1470⟩,⟨Z2342,(R Z6910 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3266 63),(R Z7681 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z710,(R Z5085 u86 86),Z710,Z710⟩,⟨(R Z1654 u88 88),Z6348,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2609 49),Z7108,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4000,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 Z1005 116),Z5601,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2004,(R Z6583 u44 44),Z2004,Z2004⟩,⟨(R u113 Z2955 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4424,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u26 Z1300 26),Z6023,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2172,(R Z6763 u82 82),Z2172,Z2172⟩,⟨Z3200,(R (R (R Z7547 u24 24) u44 44) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4900 u48 48) u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1500,(R Z6182 u82 82),Z1500,Z1500⟩,⟨(R u102 Z2382 102),(R (R Z6949 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3375,(R Z7736 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5174 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1762 u100 100),(R (R (R Z6383 u24 24) u44 44) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7157,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4060 u76 76) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1075,(R (R Z5743 u48 48) u112 112),Z1075,Z1075⟩,⟨(R u36 Z2037 36),Z6631,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z3037 63),Z7423,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4522,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,Z6063,Z1370,Z1370⟩,⟨Z2188,(R (R Z6804 u24 24) u88 88),Z2188,Z2188⟩,⟨Z3222,Z7571,Z3222,Z3222⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4945 u76 76) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u26 Z1517 26),(R Z6208 u82 82),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2524 49),(R Z7029 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R Z7845 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z750 79),Z5240,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u36 Z1840 36) u44 44),Z6416,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨Z2768,(R (R (R Z7203 u24 24) u82 82) u88 88),Z2768,Z2768⟩,Z3724⟩⟩,⟨⟨⟨Z173,Z4186,Z173,Z173⟩,⟨Z1167,(R (R Z5859 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2113,(R Z6683 u44 44),Z2113,Z2113⟩,⟨(R u124 Z3107 124),(R (R Z7503 u24 24) u88 88),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z394,(R (R Z4696 u48 48) u112 112),Z394,Z394⟩,⟨Z1399,Z6108,Z1399,Z1399⟩,⟨Z2240,(R Z6843 u44 44),Z2240,Z2240⟩,⟨(R u127 Z3249 127),Z7636,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z669,(R (R (R Z5038 u48 48) u76 76) u112 112),Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6244,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3524⟩,⟨⟨(R u79 Z792 79),(R Z5341 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1913,Z6462,Z1913,Z1913⟩,⟨(R u127 Z2834 127),(R (R Z7222 u44 44) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z964,(R (R (R Z5412 u48 48) u86 86) u112 112),Z964,Z964⟩,⟨(R u102 Z1969 102),Z6543,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u116 Z2897 116),(R (R Z7273 u44 44) u82 82),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4270 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,Z5991,Z1287,Z1287⟩,⟨Z2154,Z6740,Z2154,Z2154⟩,⟨(R u127 Z3162 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,(R (R Z4780 u48 48) u112 112),Z459,Z459⟩,⟨Z1480,Z6163,Z1480,Z1480⟩,⟨Z2347,(R Z6915 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3292 127),(R Z7692 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z715,Z5116,Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6358 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7117,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4030,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5639 u48 48) u112 112),Z1023,Z1023⟩,⟨Z2013,Z6598,Z2013,Z2013⟩,⟨Z2965,(R Z7338 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u102 Z288 102),Z4448,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1304 26),Z6031,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2176,Z6777,Z2176,Z2176⟩,⟨Z3210,(R (R (R Z7552 u24 24) u44 44) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z519 15),(R Z4910 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1505 26),(R Z6190 u82 82),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u102 Z2392 102),(R (R Z6957 u24 24) u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3393,Z7758,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5183 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,(R (R Z6388 u24 24) u88 88),Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R Z7163 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1084,(R (R Z5824 u48 48) u112 112),Z1084,Z1084⟩,⟨(R u102 Z2060 102),Z6639,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7442,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z349,Z4550,Z349,Z349⟩,⟨Z1381,Z6076,Z1381,Z1381⟩,⟨(R Z2214 u44 44),Z6818,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3226,Z7581,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z621 15),(R Z4958 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1529,(R (R Z6214 u44 44) u82 82),Z1529,Z1529⟩,⟨(R u113 Z2528 113),(R Z7042 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3465⟩,⟨⟨(R u79 Z754 79),(R (R Z5264 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,Z6424,Z1871,Z1871⟩,⟨Z2781,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2781,Z2781⟩,Z3745⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4202,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1176 u88 88),Z5883,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2121,Z6695,Z2121,Z2121⟩,⟨(R u124 (R u116 Z3111 116) 124),(R (R (R Z7507 u24 24) u44 44) u88 88),(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4718 u48 48) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1406 26),Z6120,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2300,(R Z6877 u44 44),Z2300,Z2300⟩,⟨(R u127 Z3253 127),Z7643,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,(R Z5046 u76 76),Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6290,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z7087 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5352 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1953 102),Z6471,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 Z2846 127),(R Z7229 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3911 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,Z5447,Z969,Z969⟩,⟨(R u102 Z1973 102),Z6555,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u49 Z2921 49),(R (R Z7286 u44 44) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z258,(R (R (R Z4298 u48 48) u86 86) u112 112),Z258,Z258⟩,⟨(R u26 Z1292 26),Z6000,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2164,Z6747,Z2164,Z2164⟩,⟨(R u127 Z3166 127),(R (R (R Z7534 u24 24) u44 44) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4798 u86 86),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1491,(R Z6170 u82 82),Z1491,Z1491⟩,⟨Z2358,Z6934,Z2358,Z2358⟩,⟨(R u127 Z3299 127),(R Z7700 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z719,Z5137,Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6366 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z7131,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4038,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1048,Z5660,Z1048,Z1048⟩,⟨Z2022,Z6607,Z2022,Z2022⟩,⟨(R u124 Z2992 124),(R (R Z7401 u24 24) u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4460,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1308 26),(R Z6036 u82 82),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2180,(R (R Z6794 u24 24) u88 88),Z2180,Z2180⟩,⟨Z3214,(R (R (R Z7559 u24 24) u44 44) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4921 u76 76) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1509,(R Z6196 u82 82),Z1509,Z1509⟩,⟨Z2401,(R Z6977 u44 44),Z2401,Z2401⟩,⟨Z3399,Z7765,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z742 79),(R Z5197 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1814 u100 100),(R (R Z6399 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2733 113),(R (R Z7183 u44 44) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1094,(R (R Z5834 u48 48) u112 112),Z1094,Z1094⟩,⟨Z2083,Z6652,Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4658 u48 48) u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1389,Z6087,Z1389,Z1389⟩,⟨Z2223,(R Z6824 u44 44),Z2223,Z2223⟩,⟨(R u63 Z3234 63),Z7596,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6219 u82 82),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2532 113),(R (R Z7048 u44 44) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3493⟩,⟨⟨(R u15 Z759 15),(R (R Z5294 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1896 u38 38),Z6444,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2791 102),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3765⟩⟩,⟨⟨⟨Z194,Z4210,Z194,Z194⟩,⟨Z1181,Z5939,Z1181,Z1181⟩,⟨Z2131,Z6716,Z2131,Z2131⟩,⟨(R u124 (R u116 Z3115 116) 124),(R (R Z7512 u24 24) u88 88),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4735 u76 76) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u124 Z1427 124),Z6131,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2327,Z6891,Z2327,Z2327⟩,⟨(R u127 Z3257 127),Z7651,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,(R Z5057 u86 86),Z694,Z694⟩,⟨(R Z1627 u24 24),Z6302,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z7091 u24 24) u88 88),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3542⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5362 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1957 102),Z6479,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2852 127),(R Z7236 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R Z5370 u86 86),Z940,Z940⟩,⟨(R u102 Z1962 102),(R Z6516 u44 44),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2883 u24 24),(R Z7247 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4240 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1273,(R Z5963 u82 82),Z1273,Z1273⟩,⟨Z2141,Z6732,Z2141,Z2141⟩,⟨(R u63 Z3127 63),(R (R Z7520 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4761,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1464,Z6143,Z1464,Z1464⟩,⟨Z2339,(R Z6907 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3262 127),Z7667,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z705,(R Z5077 u86 86),Z705,Z705⟩,⟨Z1644,Z6335,Z1644,Z1644⟩,⟨(R u113 Z2575 113),Z7098,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3984,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z984,(R (R Z5490 u48 48) u112 112),Z984,Z984⟩,⟨Z1978,Z6579,Z1978,Z1978⟩,⟨(R u113 Z2947 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4354 u48 48) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1297 26),(R Z6011 u44 44),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2169,(R Z6753 u82 82),Z2169,Z2169⟩,⟨Z3196,(R (R (R Z7541 u24 24) u44 44) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4885 u48 48) u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1496,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1496,Z1496⟩,⟨(R u102 Z2379 102),(R (R Z6946 u24 24) u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3326,(R Z7723 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z726 15),Z5167,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1737 u38 38),(R (R Z6375 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u124 (R u116 Z2684 116) 124),Z7141,(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4054 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1071 u86 86),(R (R Z5728 u48 48) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2029,Z6623,Z2029,Z2029⟩,⟨(R u124 Z3005 124),(R (R Z7409 u24 24) u88 88),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4500 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1361,Z6051,Z1361,Z1361⟩,⟨Z2185,(R (R Z6800 u24 24) u88 88),Z2185,Z2185⟩,⟨Z3219,Z7567,Z3219,Z3219⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4939 u76 76) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1514,(R Z6203 u82 82),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6999,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3452,(R Z7833 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z747 79),Z5215,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1825 36),Z6410,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2745 113),(R Z7193 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4146,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1141,(R (R Z5853 u48 48) u112 112),Z1141,Z1141⟩,⟨Z2109,Z6668,Z2109,Z2109⟩,⟨(R u124 Z3101 124),(R (R Z7500 u24 24) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z386,Z4684,Z386,Z386⟩,⟨(R u26 Z1395 26),(R Z6103 u82 82),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2236,Z6832,Z2236,Z2236⟩,⟨(R u63 Z3244 63),(R Z7626 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5009 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6232 u82 82),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2537 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3510⟩,⟨⟨(R u15 Z766 15),(R Z5316 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1905 102),Z6454,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2814 63),(R Z7217 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,(R (R (R Z5399 u48 48) u86 86) u112 112),Z952,Z952⟩,⟨(R u102 Z1966 102),Z6535,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2888,(R (R Z7260 u44 44) u82 82),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z233 65),(R Z4262 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1283 u90 90),(R (R Z5975 u24 24) u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2145,Z6736,Z2145,Z2145⟩,⟨(R u127 Z3152 127),(R (R Z7524 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4771,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,(R Z6151 u44 44),Z1471,Z1471⟩,⟨Z2343,(R Z6911 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3268 63),Z7687,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z711,(R Z5087 u86 86),Z711,Z711⟩,⟨Z1655,(R (R Z6350 u24 24) u88 88),Z1655,Z1655⟩,⟨(R u49 Z2610 49),Z7111,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4002,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1006 116),(R (R Z5604 u48 48) u112 112),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2006,(R Z6584 u44 44),Z2006,Z2006⟩,⟨(R u113 Z2956 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4426,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1301 26),Z6024,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2173,(R (R Z6765 u24 24) u88 88),Z2173,Z2173⟩,⟨Z3201,(R (R Z7548 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4904 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1501 26),(R Z6184 u82 82),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u102 Z2383 102),(R (R Z6952 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3378,(R Z7749 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z731 15),Z5175,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R (R (R Z6384 u24 24) u44 44) u88 88),Z1765,Z1765⟩,⟨Z2700,(R Z7158 u44 44),Z2700,Z2700⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4070 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1081,(R (R Z5747 u48 48) u112 112),Z1081,Z1081⟩,⟨Z2040,Z6632,Z2040,Z2040⟩,⟨(R Z3042 u60 60),Z7424,(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R u79 Z343 79),Z4534,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,Z6071,Z1371,Z1371⟩,⟨Z2189,(R (R Z6805 u24 24) u88 88),Z2189,Z2189⟩,⟨Z3223,(R Z7573 u44 44),Z3223,Z3223⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4946 u76 76) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u26 Z1518 26),(R Z6210 u82 82),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2525 113),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,(R Z7848 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5243 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z6420,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R Z2774 u38 38),(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3733⟩⟩,⟨⟨⟨Z179,Z4188,Z179,Z179⟩,⟨Z1168,(R (R Z5863 u48 48) u112 112),Z1168,Z1168⟩,⟨Z2115,(R Z6684 u44 44),Z2115,Z2115⟩,⟨(R u124 (R u116 Z3108 116) 124),(R (R Z7504 u24 24) u88 88),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨Z397,Z4706,Z397,Z397⟩,⟨Z1400,Z6112,Z1400,Z1400⟩,⟨Z2241,(R Z6851 u44 44),Z2241,Z2241⟩,⟨(R u127 Z3250 127),(R Z7638 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,(R Z5039 u76 76),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6246,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,(R (R Z7084 u24 24) u88 88),Z2541,Z2541⟩,Z3525⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5346 u86 86),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1923,Z6464,Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R Z7226 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z965,(R (R (R Z5414 u48 48) u86 86) u112 112),Z965,Z965⟩,⟨(R u102 Z1970 102),Z6547,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2909 u88 88),(R Z7277 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z244,(R Z4282 u86 86),Z244,Z244⟩,⟨(R u26 Z1289 26),Z5995,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2155,Z6742,Z2155,Z2155⟩,⟨(R u127 Z3163 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4788 u86 86),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1481,Z6164,Z1481,Z1481⟩,⟨Z2348,(R Z6916 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3294 127),Z7695,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z716,Z5127,Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6359 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7121,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4032,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R (R Z5643 u48 48) u112 112),Z1025,Z1025⟩,⟨Z2015,Z6600,Z2015,Z2015⟩,⟨(R u26 Z2972 26),Z7341,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u102 Z291 102),Z4452,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1305 26),Z6032,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2177,(R (R Z6779 u24 24) u88 88),Z2177,Z2177⟩,⟨Z3211,(R (R Z7553 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z531 15),(R Z4916 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1506 26),(R Z6192 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2393,(R (R Z6958 u24 24) u88 88),Z2393,Z2393⟩,⟨Z3394,(R Z7759 u44 44),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5187 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1809,(R (R Z6394 u24 24) u88 88),Z1809,Z1809⟩,⟨(R u113 Z2727 113),(R Z7166 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4108 u48 48) u76 76) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1085,(R (R Z5828 u48 48) u112 112),Z1085,Z1085⟩,⟨Z2066,Z6647,Z2066,Z2066⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7451,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z353,Z4628,Z353,Z353⟩,⟨Z1382,Z6079,Z1382,Z1382⟩,⟨Z2217,Z6819,Z2217,Z2217⟩,⟨Z3227,(R Z7583 u44 44),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1530,(R (R Z6215 u44 44) u82 82),Z1530,Z1530⟩,⟨(R u113 Z2529 113),(R Z7043 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3467⟩,⟨⟨(R u79 Z755 79),Z5265,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1892 u38 38),(R Z6431 u44 44),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2782 102),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4204,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),Z5915,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2125,Z6712,Z2125,Z2125⟩,⟨(R u124 (R u116 Z3112 116) 124),(R (R Z7508 u24 24) u88 88),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4720 u48 48) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1408 26),Z6122,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2318,(R Z6884 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3254 127),Z7645,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,(R (R (R Z5047 u48 48) u76 76) u112 112),Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6292,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z7088 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3538⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5356 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1954 102),Z6472,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z2847 127),(R Z7230 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3922,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R Z5450 u48 48) u112 112),Z970,Z970⟩,⟨(R u102 Z1974 102),Z6563,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u49 Z2926 49),(R Z7292 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z261,(R (R (R Z4300 u48 48) u86 86) u112 112),Z261,Z261⟩,⟨(R u26 Z1293 26),Z6004,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2165,(R Z6749 u82 82),Z2165,Z2165⟩,⟨Z3175,(R (R Z7535 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4809 u48 48) u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1492,(R Z6171 u82 82),Z1492,Z1492⟩,⟨Z2367,Z6935,Z2367,Z2367⟩,⟨Z3318,Z7703,Z3318,Z3318⟩⟩,⟨⟨Z720,Z5141,Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6368 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R Z7132 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4046,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1063,Z5662,Z1063,Z1063⟩,⟨Z2024,Z6608,Z2024,Z2024⟩,⟨(R u124 Z2994 124),(R (R Z7402 u24 24) u88 88),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4466,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,Z6043,Z1341,Z1341⟩,⟨Z2181,(R (R Z6795 u24 24) u88 88),Z2181,Z2181⟩,⟨Z3215,(R (R (R Z7560 u24 24) u44 44) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z556 79),(R Z4926 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,(R Z6198 u82 82),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6980,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3434,Z7768,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z743 79),(R Z5200 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1815 u100 100),(R (R Z6400 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2738 113),(R Z7186 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4126 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R (R Z5839 u48 48) u112 112),Z1095,Z1095⟩,⟨Z2084,(R Z6655 u44 44),Z2084,Z2084⟩,⟨(R u127 Z3062 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4660 u48 48) u112 112),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1390,Z6095,Z1390,Z1390⟩,⟨Z2224,Z6827,Z2224,Z2224⟩,⟨(R u63 Z3235 63),(R Z7600 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4988 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6220 u82 82),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2533 113),(R Z7051 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3495⟩,⟨⟨(R u15 Z760 15),(R (R Z5299 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,Z6446,Z1897,Z1897⟩,⟨(R u102 Z2793 102),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4224,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,Z5955,Z1235,Z1235⟩,⟨Z2133,(R (R Z6717 u24 24) u88 88),Z2133,Z2133⟩,⟨(R u124 Z3116 124),(R (R Z7513 u24 24) u88 88),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4740 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u124 Z1429 124),Z6135,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2328,(R Z6896 u44 44),Z2328,Z2328⟩,⟨(R u127 Z3258 127),Z7653,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z695,Z5062,Z695,Z695⟩,⟨(R Z1628 u24 24),Z6304,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z7093 u24 24) u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3543⟩,⟨⟨(R u26 Z875 26),(R Z5366 u86 86),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u102 Z1958 102),Z6488,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2855,(R Z7237 u82 82),Z2855,Z2855⟩,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28914 ok28914)
