import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s36662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 120952453365780) (lf 57349)) (node (lf 57728185999399) (lf 864793393975787578) (lf 1098999263142838328) (lf 57728185999399)) (node (lf 12101532535098593296452) (lf 7600878308063751618604) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 68727060930661) (lf 122607492759602) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033271307) (lf 3490139) (lf 990907372917112852) (lf 5033271307)) (node (lf 96218744414351) (lf 1080949679992307728) (lf 8560262136579375169606) (lf 96218744414351)) (node (lf 133605361377491) (lf 7084387493895012302902) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114419) (lf 122610311200848) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691175943) (lf 105564055560256) (lf 990900775847247908) (lf 3691175943)) (node (lf 855784546461073558) (lf 1080981565829988368) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725987057755) (lf 9150666044325327929434) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 7231889363602151653384) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269911) (lf 1080956277062172707) (lf 891806191956049962) (lf 1269911)) (node (lf 516143) (lf 9298239962830412316700) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 127558314950676) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 882782497342259212) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1204359) (lf 3506491) (lf 1098971775351734292) (lf 1204359)) (node (lf 1400875) (lf 1080969471201902627) (lf 8117477222917199183932) (lf 1400875)) (node (lf 129206509461643) (lf 8265105209906579554348) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194347) (lf 909834883244310596) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887652997285959254020) (lf 3228003) (lf 990883183660941348) (lf 9887652997285959254020)) (node (lf 4362461201) (lf 837764092583575568) (lf 1098993765584617552) (lf 4362461201)) (node (lf 134155184308420) (lf 9298167919530025418806) (lf 134155184308420) (lf 134155184308420)) (node (lf 8121147495) (lf 1099000918718709842) (lf 8121147495) (lf 8121147495))) (node (node (lf 14496825494) (lf 105557613084688) (lf 115455969345572) (lf 14496825494)) (node (lf 94902964506261946789871642) (lf 7084306414808068325404) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980386013) (lf 1004411577682149384) (lf 16980386013) (lf 16980386013)) (node (lf 68726792364093) (lf 846751502105542664) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319069) (lf 927848737165393964) (lf 972875381952938034) (lf 1319069)) (node (lf 565315) (lf 7895990182247599030312) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 108864469516324) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 891789696731381772) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 103359462211604) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 1117005970372755534) (lf 891820483728162884) (lf 8633859947400709554314)) (node (lf 100949364644900102929465358) (lf 8264961095818015064110) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991999184976) (lf 1099000917779185732) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745222791) (lf 3506545) (lf 107756703383588) (lf 11745222791)) (node (lf 11216124835160998084624) (lf 1116988373152940048) (lf 1098999263142969436) (lf 11216124835160998084624)) (node (lf 9076798001593970114710) (lf 8265105220901695832128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 630578715964833800) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 774708756574732316) (lf 990883183661088806) (lf 14698373275)) (node (lf 1548349) (lf 6862972507520915324956) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 122604942196748) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 8560181037701221892104) (lf 1056879) (lf 1056879))) (node (node (lf 88255274378863047984037892) (lf 878304193596047406) (lf 107759387836472) (lf 88255274378863047984037892)) (node (lf 5302181895) (lf 7600923341861002149928) (lf 5302181895) (lf 5302181895)) (node (lf 9076870068535266164902) (lf 7248535588) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293461) (lf 7969876222341210996748) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 990900775847247892) (lf 13355835527)) (node (lf 7315234829) (lf 1117015865977405536) (lf 9002956971651933814852) (lf 7315234829)) (node (lf 6510223377) (lf 9150449847353957941294) (lf 6510223377) (lf 6510223377)) (node (lf 16443662547) (lf 1098987168514957382) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 3187075) (lf 1044938474622779428) (lf 5570207763)) (node (lf 16376103090) (lf 1135009369000722448) (lf 16376103090) (lf 16376103090)) (node (lf 51133398278219) (lf 9150593980134220103758) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 1098953083653881864) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 846764701413228684) (lf 774711499381112872) (lf 801734197529428010) (lf 846764701413228684)) (node (lf 12685107373) (lf 8043645193033766928412) (lf 12685107373) (lf 12685107373)) (node (lf 942183) (lf 91265840758804) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 990866692060708872) (lf 1958111) (lf 1958111))) (node (node (lf 127005875364007) (lf 1116988376039227438) (lf 115454224498744) (lf 127005875364007)) (node (lf 5973352519) (lf 8855446054063609479208) (lf 5973352519) (lf 5973352519)) (node (lf 1080992019110461608) (lf 1044926379995160614) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260709) (lf 9002983962463372509196) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548869) (lf 3326259) (lf 846767993437601812) (lf 548869)) (node (lf 31338833158153) (lf 981891933633462330) (lf 7305793462074738245692) (lf 31338833158153)) (node (lf 12101532535098593280008) (lf 7084387488397454164012) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 13429734148749317144620) (lf 122608834625592) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403029131) (lf 3244381) (lf 118754504278036) (lf 10403029131)) (node (lf 855780147877691534) (lf 783718697226534928) (lf 945866977925791818) (lf 855780147877691534)) (node (lf 16443449555) (lf 8265006136212335362102) (lf 16443449555) (lf 16443449555)) (node (lf 2007283) (lf 12818677840) (lf 2007283) (lf 2007283))) (node (node (lf 1237127) (lf 107213658325008) (lf 111056043720740) (lf 1237127)) (node (lf 9076653868811560468630) (lf 1117012562409111568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567320846489067610) (lf 9298240000213807661152) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980598971) (lf 882780298319167496) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237135) (lf 1116985074618007587) (lf 945849385739747370) (lf 1237135)) (node (lf 1564847) (lf 6862963506918730334248) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 134155384815636) (lf 7315726437) (lf 7315726437)) (node (lf 17248952545) (lf 972854491231846412) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335435) (lf 3375425) (lf 108856349229076) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1116998268757737507) (lf 1044938474622943292) (lf 90068884478223274941366282)) (node (lf 14832722061) (lf 8855419034664868462636) (lf 14832722061) (lf 14832722061)) (node (lf 16040943823) (lf 945863686705791044) (lf 16040943823) (lf 16040943823))) (node (node (lf 11610988683) (lf 3178857) (lf 846770192460890148) (lf 11610988683)) (node (lf 3020234769) (lf 981879282806915088) (lf 1098997064119550032) (lf 3020234769)) (node (lf 65426781003799) (lf 7896071256936496496698) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986798647) (lf 118754504335448) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 117660831105040) (lf 1098997064119549988) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 9297915703657241051164) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2072797) (lf 972852292678778888) (lf 2072797) (lf 2072797)) (node (lf 114852675792889672121417788) (lf 8560136001704948105224) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1843361) (lf 1008913530458210348) (lf 1098976173398556722) (lf 1843361)) (node (lf 1614019) (lf 9297942731852075089960) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 122609103093796) (lf 7449927751) (lf 7449927751)) (node (lf 3244301) (lf 990868890009927692) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3375433) (lf 891820483057057812) (lf 13221568645)) (node (lf 3020251173) (lf 1008923977362178134) (lf 891820485607211076) (lf 3020251173)) (node (lf 1071978770998051014) (lf 7084387489496965791790) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17181843694) (lf 108858027147334) (lf 17181843694) (lf 17181843694))) (node (node (lf 44531361898509) (lf 3228021) (lf 115454224302116) (lf 44531361898509)) (node (lf 12550856883) (lf 927841584031383568) (lf 12550856883) (lf 12550856883)) (node (lf 8120901719) (lf 9298140903429819285568) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077785) (lf 7231754255613330292744) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 33537050976269) (lf 878301993364799516) (lf 8117414160427787976742) (lf 33537050976269)) (node (lf 33539064438813) (lf 8855220867485170778140) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471084095471648) (lf 76972189941772) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 115457138689183988937637950) (lf 909801898767892488) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 30239321546759) (lf 878307492130979886) (lf 945864778902454328) (lf 30239321546759)) (node (lf 127008023109831) (lf 9150449844055423057960) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161833) (lf 134155384815652) (lf 7584161833) (lf 7584161833)) (node (lf 3391773) (lf 909804095912099852) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3162451) (lf 945866977925742612) (lf 7305658333200028598407)) (node (lf 59927477723149) (lf 1135039060579942512) (lf 9003002007648207601732) (lf 59927477723149)) (node (lf 1728595) (lf 9298086850338686091310) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 972888576562495562) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 3416479) (lf 909834881834975268) (lf 12013756563)) (node (lf 1499191) (lf 1008911876090232848) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 8265123247394833252438) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360920) (lf 846751500763168776) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 990895282853224588) (lf 783718698635870248) (lf 990885382684344362) (lf 990895282853224588)) (node (lf 12953559213) (lf 9298023790048298139676) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 14965735444) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 76969572204556) (lf 8658067577) (lf 8658067577))) (node (node (lf 8486285992611741450374) (lf 1135014320159031342) (lf 7248412728) (lf 8486285992611741450374)) (node (lf 5973270537) (lf 9298239969427482083368) (lf 5973270537) (lf 5973270537)) (node (lf 1925227) (lf 891817740988891178) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 9003056020057410568204) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548875) (lf 3178809) (lf 990883183660941332) (lf 548875)) (node (lf 7046897705) (lf 1116999922454822970) (lf 8560172059089269456956) (lf 7046897705)) (node (lf 12175256455500754599946) (lf 8043645201829859950636) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 120952655151160) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 3375457) (lf 127550597431316) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 927833887449874448) (lf 1098989367538090058) (lf 8781505959233624260750)) (node (lf 14832836805) (lf 8265069186607118663734) (lf 14832836805) (lf 14832836805)) (node (lf 16712114405) (lf 972892974609006674) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 95668450738192) (lf 115454224498724) (lf 14429642899)) (node (lf 66524816023593) (lf 1135030259721961488) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305051) (lf 118760074371160) (lf 15101305051) (lf 15101305051)) (node (lf 16846250171) (lf 972852292208754696) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140627507527822) (lf 783720904101576748) (lf 1098971775352045610) (lf 8191210140627507527822)) (node (lf 8657575993) (lf 8264916056523206393896) (lf 8657575993) (lf 8657575993)) (node (lf 7852630117) (lf 122606955348004) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 6936723446222775697420) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3522881) (lf 118753161838612) (lf 1089541)) (node (lf 102815948431499) (lf 1135012670153392192) (lf 945859283089244220) (lf 102815948431499)) (node (lf 13557596300) (lf 9298167914032467279916) (lf 13557596300) (lf 13557596300)) (node (lf 16040714415) (lf 1004421477313478724) (lf 16040714415) (lf 16040714415))) (node (node (lf 11611119757) (lf 3244397) (lf 93463857414180) (lf 11611119757)) (node (lf 7583670289) (lf 1135001672419213328) (lf 127550597431376) (lf 7583670289)) (node (lf 119311441748167) (lf 9150449853951027707962) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 120953527591004) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361555) (lf 123158389325840) (lf 127550597431332) (lf 10537361555)) (node (lf 138001394393259) (lf 7600833263271384809500) (lf 138001394393259) (lf 138001394393259)) (node (lf 794719) (lf 74774039224328) (lf 794719) (lf 794719)) (node (lf 141304224522429) (lf 882780299124572168) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 319523) (lf 1080971124496269356) (lf 103361341259832) (lf 319523)) (node (lf 1613893) (lf 8855256902879259574312) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 115461539381284) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 7231970430594467725324) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 972885277557686292) (lf 4764803079)) (node (lf 24741897609229) (lf 1135024766928781398) (lf 945863679390908484) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 8855274920576303972398) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986913395) (lf 972886377539240006) (lf 7986913395) (lf 7986913395))) (node (node (lf 5435957261) (lf 3252619) (lf 7248216100) (lf 5435957261)) (node (lf 16308986035) (lf 1080963973643681808) (lf 16308986035) (lf 16308986035)) (node (lf 1777879) (lf 9150666030031676768320) (lf 1777879) (lf 1777879)) (node (lf 113643749955258445950943320) (lf 630578721870413832) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85837127537679366701088780) (lf 927848736091652124) (lf 945847186716491814) (lf 85837127537679366701088780)) (node (lf 68723839311917) (lf 8264961085922410414108) (lf 68723839311917) (lf 68723839311917)) (node (lf 1013431976714764448) (lf 1044957718492545036) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105567) (lf 990866690986868744) (lf 2105567) (lf 2105567))) (node (node (lf 88859811084653856798556166) (lf 981891932828155950) (lf 108858899480632) (lf 88859811084653856798556166)) (node (lf 963883583311200390) (lf 9150512894450206359592) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132506789404841) (lf 122606687027238) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359007) (lf 990868890010124300) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2751602697) (lf 3293523) (lf 1098989367538040852) (lf 2751602697)) (node (lf 103365704237196) (lf 783712100156669968) (lf 945864778902536262) (lf 103365704237196)) (node (lf 12470512451469747699730) (lf 8265123225404600696878) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867123) (lf 122609103372362) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1243008891726479364) (lf 3408255) (lf 990899676335603748) (lf 1243008891726479364)) (node (lf 30239992635415) (lf 963883575726948368) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733373595) (lf 8855446079352376918102) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315186392) (lf 74772159692808) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 221199) (lf 864783491727163427) (lf 882798990822244394) (lf 221199)) (node (lf 139101174472877) (lf 9298122869240100470812) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876131) (lf 122608834625556) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 945832893064839180) (lf 8658034801) (lf 8658034801))) (node (node (lf 2751782949) (lf 927848737836482614) (lf 115455969345592) (lf 2751782949)) (node (lf 5436383241) (lf 7084333445201925619756) (lf 5436383241) (lf 5436383241)) (node (lf 7315742763) (lf 1044957720505810986) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 3758391316) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 882798990016725012) (lf 1204357)) (node (lf 11342758024) (lf 963877535526600768) (lf 7748524327043827548220) (lf 11342758024)) (node (lf 15772278987) (lf 9298023798844391161900) (lf 15772278987) (lf 15772278987)) (node (lf 7449960527) (lf 1004418178241675324) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 3490145) (lf 846767993437601828) (lf 1155085)) (node (lf 7583686701) (lf 1116985074618007568) (lf 972892974139195472) (lf 7583686701)) (node (lf 120960776290500) (lf 9150548930943806783542) (lf 120960776290500) (lf 120960776290500)) (node (lf 2072821) (lf 115455969452114) (lf 2072821) (lf 2072821))) (node (node (lf 14563860617) (lf 107214597963792) (lf 7248412708) (lf 14563860617)) (node (lf 1405189058732695592) (lf 6346436651858344083484) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 14832853149) (lf 747672311309844488) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084845) (lf 1098953083654176776) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6509830173) (lf 878304193461829676) (lf 1044928579286925354) (lf 6509830173)) (node (lf 1153027620231151776) (lf 6715398561528040243240) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564517) (lf 105015977410596) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 765688909715030028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 134148203675668) (lf 4630585349)) (node (lf 129205167055019) (lf 1008919577168183374) (lf 8560280145480326545468) (lf 129205167055019)) (node (lf 1695823) (lf 7084369475098456277038) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 107764958199876) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301739535) (lf 3285391) (lf 93465736462372) (lf 5301739535)) (node (lf 7583834129) (lf 927837185984806928) (lf 990907373990936658) (lf 7583834129)) (node (lf 9076798002144061571270) (lf 8265069192104676802624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 1099005860212703327) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627475) (lf 136352529055760) (lf 882796790993584166) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 8855211860285916020764) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 122604942032908) (lf 1843423) (lf 1843423)) (node (lf 1153060609606779068) (lf 882780301003620360) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1400995) (lf 1135014320024813612) (lf 945863679390810168) (lf 1400995)) (node (lf 15369543813) (lf 8264979106917989695528) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 122610311200804) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 7969840193544191967244) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 909835981346619412) (lf 10134560903)) (node (lf 3020201997) (lf 1080983770423492698) (lf 107759387934788) (lf 3020201997)) (node (lf 62128917192783) (lf 7896071250339426730030) (lf 62128917192783) (lf 62128917192783)) (node (lf 7718199347) (lf 1044943972181205062) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 3449251) (lf 909830483788398628) (lf 1204243)) (node (lf 8929061901273685835922) (lf 927843783054671888) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843417) (lf 8855401038958056620110) (lf 1843417) (lf 1843417)) (node (lf 113643749955257345633878072) (lf 846751500763037704) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121506572230797) (lf 1080971123422527516) (lf 1098969576328790054) (lf 121506572230797)) (node (lf 12953559227) (lf 8264979100320919928860) (lf 12953559227) (lf 12953559227)) (node (lf 843877) (lf 1099000914021089292) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 945830695786921992) (lf 2056415) (lf 2056415))) (node (node (lf 127005338443943) (lf 1080959579020197934) (lf 990902974870536248) (lf 127005338443943)) (node (lf 5436399685) (lf 8265123222106065813544) (lf 5436399685) (lf 5436399685)) (node (lf 136904835899561) (lf 945860936248999974) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522847) (lf 945832894810177548) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92368171745412) (lf 3473751) (lf 127550328799252) (lf 92368171745412)) (node (lf 3154468903) (lf 927827290380009488) (lf 108858899562566) (lf 3154468903)) (node (lf 14430134419) (lf 9298167915131978907694) (lf 14430134419) (lf 14430134419)) (node (lf 1675405039932162148) (lf 122609640030288) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 151734483853316) (lf 107213658325027) (lf 909835981346619428) (lf 151734483853316)) (node (lf 93696104730989123407855638) (lf 1117005965339246608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 9298276023513268551766) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615723) (lf 74774038741000) (lf 8389615723) (lf 8389615723))) (node (node (lf 1319063) (lf 927848736896958504) (lf 882798992701292586) (lf 1319063)) (node (lf 9298023808194401632412) (lf 8855446047466539712540) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892515) (lf 122609640030228) (lf 1892515) (lf 1892515)) (node (lf 8657838145) (lf 1098955282677137420) (lf 8657838145) (lf 8657838145))) (node (node (lf 3825541159) (lf 1080963977066709046) (lf 118754504278072) (lf 3825541159)) (node (lf 7047159889) (lf 8855220876281263800364) (lf 7047159889) (lf 7047159889)) (node (lf 16846250187) (lf 1004410480989077554) (lf 16846250187) (lf 16846250187)) (node (lf 3408175) (lf 111055640756244) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 7248052244) (lf 90117)) (node (lf 3825541157) (lf 878307492936286266) (lf 127550597431352) (lf 3825541157)) (node (lf 12101532530699875680264) (lf 8264961094718503436332) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 68727060930605) (lf 1099000916571226162) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2885804043) (lf 3539291) (lf 115455969345556) (lf 2885804043)) (node (lf 131403384971431) (lf 1116978477548142608) (lf 972886378411655238) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 8855274924974350483510) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114419) (lf 127556167467088) (lf 16712114419) (lf 16712114419))) (node (node (lf 5838921751) (lf 89620666875920) (lf 1044943972181000228) (lf 5838921751)) (node (lf 1107989974220161190) (lf 1117010363385823248) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332555816989) (lf 9298239996915272777818) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 765686708812726280) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269903) (lf 1080956280485314600) (lf 909820588586516522) (lf 1269903)) (node (lf 1581247) (lf 9298275991627431346204) (lf 1581247) (lf 1581247)) (node (lf 1597603) (lf 7248535572) (lf 1597603) (lf 1597603)) (node (lf 17249018097) (lf 891789696731217932) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335431) (lf 3522875) (lf 972875381952888852) (lf 1335431)) (node (lf 32438747504683) (lf 1080969474624847936) (lf 8560199080687033729084) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 8855401020266358947884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 107757508788287) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652997286160605188) (lf 3260771) (lf 1044926379994693668) (lf 9887652997286160605188)) (node (lf 7583834159) (lf 864785690750451728) (lf 990910671452045392) (lf 7583834159)) (node (lf 1761367) (lf 9150666024534118629430) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 990910671653404760) (lf 8121147479) (lf 8121147479))) (node (node (lf 14496743560) (lf 107215269134352) (lf 990910671452045348) (lf 14496743560)) (node (lf 94905178124558541550665770) (lf 8264898035527627112476) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101304989) (lf 74773166686216) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658419804) (lf 7748479262460251439112) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12953329821) (lf 963877534184423468) (lf 846774591849726002) (lf 12953329821)) (node (lf 581699) (lf 8264925063722461151272) (lf 581699) (lf 581699)) (node (lf 134155989721284) (lf 108858027065380) (lf 134155989721284) (lf 134155989721284)) (node (lf 3293449) (lf 76971183112204) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 972880879511109652) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 1135020368882270286) (lf 7748524331441874059332) (lf 8633913990596238000266)) (node (lf 100949364644900102929432590) (lf 8855256906177794457646) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541480) (lf 909835989198389318) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892706439) (lf 3424627) (lf 108856349229092) (lf 13892706439)) (node (lf 1466419) (lf 1135002771930857488) (lf 1099005860212736104) (lf 1466419)) (node (lf 1777753) (lf 8855401031261475225664) (lf 1777753) (lf 1777753)) (node (lf 66528440393817) (lf 630578717038575624) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8043618171440365453450) (lf 878296495806578716) (lf 1044926379994841126) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 7084333436405832597532) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555800657) (lf 882782499154460684) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007735) (lf 909801896888844296) (lf 1007735) (lf 1007735))) (node (node (lf 10773348921001831055364) (lf 864786790262095907) (lf 1098986069003108408) (lf 10773348921001831055364)) (node (lf 6912925767) (lf 7896071247040891846696) (lf 6912925767) (lf 6912925767)) (node (lf 1908841) (lf 14966161444) (lf 1908841) (lf 1908841)) (node (lf 3326229) (lf 882782500026875916) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3211601) (lf 108858899480596) (lf 11208417415)) (node (lf 33538124849165) (lf 1135030264486920288) (lf 8560262135479863541828) (lf 33538124849165)) (node (lf 7583965201) (lf 9298023799943902789678) (lf 7583965201) (lf 7583965201)) (node (lf 16443662515) (lf 1099000917913403462) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 3219847) (lf 103361341259812) (lf 5570453523)) (node (lf 1999026) (lf 927847081589604368) (lf 1999026) (lf 1999026)) (node (lf 51133398278171) (lf 9298167932724164952142) (lf 51133398278171) (lf 51133398278171)) (node (lf 141303956283609) (lf 747672307484622856) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 990879889489084556) (lf 878296496611885096) (lf 846770192461004842) (lf 990879889489084556)) (node (lf 12685107357) (lf 8265006121918684200988) (lf 12685107357) (lf 12685107357)) (node (lf 942187) (lf 122606686879764) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 1044909887589253128) (lf 1958079) (lf 1958079))) (node (node (lf 127005875298439) (lf 1116988373153112110) (lf 118753162035256) (lf 127005875298439)) (node (lf 7047094343) (lf 9150593959243499175976) (lf 7047094343) (lf 7047094343)) (node (lf 1117020816129425576) (lf 105014501408806) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309861) (lf 8560280119092047478796) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 90119) (lf 3359031) (lf 91264834125844) (lf 90119)) (node (lf 57728185999397) (lf 1008913531397734458) (lf 882808886426894396) (lf 57728185999397)) (node (lf 1663051) (lf 8855274919476792344620) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314407980) (lf 6375997496) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11476770955) (lf 3277149) (lf 1098997064119549972) (lf 11476770955)) (node (lf 1071961176664260774) (lf 819747494782369808) (lf 972888576092667978) (lf 1071961176664260774)) (node (lf 14832787653) (lf 8855301946572114755638) (lf 14832787653) (lf 14832787653)) (node (lf 139104933028069) (lf 7248535632) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1499287) (lf 94568939094032) (lf 972888576092618788) (lf 1499287)) (node (lf 35737953558569) (lf 1135026961187029008) (lf 35737953558569) (lf 35737953558569)) (node (lf 1567305453124927516) (lf 9298276029010826690656) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846315739) (lf 891787497708126216) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564823) (lf 1116985074618228776) (lf 990885382684540970) (lf 1564823)) (node (lf 1581121) (lf 7084324435803647606824) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 105014500835364) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 1044912086343516172) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597579) (lf 3408193) (lf 111055640920084) (lf 1597579)) (node (lf 102816082665643) (lf 1116998271643877440) (lf 103361341423676) (lf 102816082665643)) (node (lf 14832672909) (lf 9298140892434703007788) (lf 14832672909) (lf 14832672909)) (node (lf 16040943791) (lf 945863680263340100) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049477) (lf 3211625) (lf 882798990016725028) (lf 95118293049477)) (node (lf 7583670313) (lf 1008900880973791248) (lf 1044956066809086032) (lf 7583670313)) (node (lf 103367511432038939215151174) (lf 8043645209526441345082) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 1098997064119607384) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 119857706909712) (lf 1044956066809085988) (lf 3959660571)) (node (lf 103916399648939) (lf 6420241642551826022428) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810589) (lf 990866691188293640) (lf 1810589) (lf 1810589)) (node (lf 139105067245757) (lf 846751503984590856) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15101075617) (lf 1080958476085461027) (lf 882808885621522488) (lf 15101075617)) (node (lf 1630403) (lf 6863008542915004121128) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 12818448420) (lf 7986798631) (lf 7986798631)) (node (lf 3260685) (lf 1044912086343680012) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3424585) (lf 909834881834975252) (lf 13221601413)) (node (lf 4094009387) (lf 1080981569252753494) (lf 9002902928456405270596) (lf 4094009387)) (node (lf 999912930287337614) (lf 7600896323561772761134) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541480) (lf 122608834707526) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1140957193) (lf 3277173) (lf 118753161838628) (lf 1140957193)) (node (lf 12282388627) (lf 963870381587218448) (lf 12282388627) (lf 12282388627)) (node (lf 8120967257) (lf 8855446067257749012544) (lf 8120967257) (lf 8120967257)) (node (lf 66528306077753) (lf 630578719991365640) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129237020685) (lf 878304192388087836) (lf 846767996659007526) (lf 51129237020685)) (node (lf 68723570860077) (lf 9150368772665060474908) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471083827036192) (lf 122604942393356) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105595) (lf 9002920909869565952008) (lf 2105595) (lf 2105595))) (node (node (lf 56628540153895) (lf 927848737299611694) (lf 972886377069330488) (lf 56628540153895)) (node (lf 118211393151111) (lf 9298023796645367906344) (lf 118211393151111) (lf 118211393151111)) (node (lf 8121032745) (lf 860280998456541222) (lf 8121032745) (lf 8121032745)) (node (lf 3473693) (lf 7969903243938975268876) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3195219) (lf 972888576092618772) (lf 1122313)) (node (lf 103915460059277) (lf 1135043458626453624) (lf 1044942872938086468) (lf 103915460059277)) (node (lf 63228026216531) (lf 8265105211006091182126) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 1044946177043005514) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 3539325) (lf 107757508788260) (lf 14161240211)) (node (lf 31339772796967) (lf 1080969471201902608) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 8855419057754612645974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284712) (lf 882780298319003656) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 270359) (lf 878297596123529256) (lf 93465736577066) (lf 270359)) (node (lf 12953559197) (lf 8855364982673246896156) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 107764957872148) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 846753699786293260) (lf 8658067569) (lf 8658067569))) (node (node (lf 8486322021408760414342) (lf 878304194132918326) (lf 134148203872312) (lf 8486322021408760414342)) (node (lf 7047012361) (lf 9298275998224501112872) (lf 7047012361) (lf 7047012361)) (node (lf 7449976939) (lf 105014769614890) (lf 7449976939) (lf 7449976939)) (node (lf 3227943) (lf 1098955282677858316) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 91266713174036) (lf 77978150488493595035746308)) (node (lf 7046766601) (lf 927847087293972544) (lf 882808888305942588) (lf 7046766601)) (node (lf 12175328513094792527882) (lf 8265006130714777223212) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211047) (lf 7248535608) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 3408225) (lf 1099005860212703252) (lf 11476885643)) (node (lf 3154485289) (lf 963862685005709328) (lf 7969939306820854759498) (lf 3154485289)) (node (lf 16443482329) (lf 8855364996966898057270) (lf 16443482329) (lf 16443482329)) (node (lf 16712114405) (lf 990907373118521426) (lf 16712114405) (lf 16712114405))) (node (node (lf 12282159239) (lf 95662008287248) (lf 118753162035236) (lf 12282159239)) (node (lf 1405158271937331240) (lf 1117024657037197328) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 15101305051) (lf 74773166194696) (lf 15101305051) (lf 15101305051)) (node (lf 16846119099) (lf 990866690986672136) (lf 16846119099) (lf 16846119099))) (node (node (lf 1318945) (lf 878297596391964716) (lf 7969939289228668715050) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 8855211866882985787432) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 105015306240036) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 747674509326467084) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3547567) (lf 120952453529620) (lf 872488965)) (node (lf 129205167038635) (lf 1135014321366990912) (lf 8117540273311982485564) (lf 129205167038635)) (node (lf 14765605004) (lf 9150666019036560490540) (lf 14765605004) (lf 14765605004)) (node (lf 8855513644349823500462) (lf 990899676537126980) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 774704907278172292) (lf 3260781) (lf 972870983906312228) (lf 774704907278172292)) (node (lf 4362412049) (lf 819750793317302288) (lf 1099005860212703312) (lf 4362412049)) (node (lf 135804250415303) (lf 9150566947541339553850) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 1098999263142862940) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361547) (lf 131952334995472) (lf 1099005860212703268) (lf 10537361547)) (node (lf 102816351084699) (lf 7895981168451274506268) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 1098953083654496264) (lf 778331) (lf 778331)) (node (lf 139104664395965) (lf 7748515291257270468616) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 352291) (lf 1116987276527599660) (lf 891820483057057848) (lf 352291)) (node (lf 1459221259480481796) (lf 9297978760649094119464) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257863) (lf 122609640030244) (lf 15638257863) (lf 15638257863)) (node (lf 3440913) (lf 7305757406889440149516) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617434119) (lf 3244363) (lf 1044942872669356052) (lf 2617434119)) (node (lf 59926403964965) (lf 1008926174237950042) (lf 972885277557784644) (lf 59926403964965)) (node (lf 6510223439) (lf 9150422825756193669166) (lf 6510223439) (lf 6510223439)) (node (lf 7852679251) (lf 1004421477447696454) (lf 7852679251) (lf 7852679251))) (node (node (lf 5435957257) (lf 3309943) (lf 134148203675684) (lf 5435957257)) (node (lf 16308920467) (lf 1116992771199516688) (lf 16308920467) (lf 16308920467)) (node (lf 15101272279) (lf 9298239982621621616704) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445950812216) (lf 9002641686692668473352) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736280084) (lf 963877533110681628) (lf 990883183661285414) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 8855256896282189807644) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005191840) (lf 76973062479884) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105535) (lf 1044909887320621064) (lf 2105535) (lf 2105535))) (node (node (lf 88859811120682653817520134) (lf 1008901984982138926) (lf 1098987168514752568) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 8265105207707556298792) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835915945) (lf 882796792805621798) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408159) (lf 1044912086343876620) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740061023700435124228) (lf 3342675) (lf 115454224498708) (lf 9740061023700435124228)) (node (lf 103365704237196) (lf 819740897712504848) (lf 972886377069412422) (lf 103365704237196)) (node (lf 12470512453668770955282) (lf 9150566940944269787182) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867109) (lf 1098989367538212938) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 151734483853330) (lf 3441023) (lf 1044942872669356068) (lf 151734483853330)) (node (lf 65424633258023) (lf 981897974504865808) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 9150593984532266614870) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410180968664) (lf 972852292208590856) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 188431) (lf 864783498371137576) (lf 7748515309948968140842) (lf 188431)) (node (lf 12684992669) (lf 8855419025868775440412) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 122609103093780) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 972854491231715340) (lf 8658034785) (lf 8658034785))) (node (node (lf 31338833174565) (lf 963877534855512118) (lf 1098993765584617528) (lf 31338833174565)) (node (lf 7047159877) (lf 7895990184446622285868) (lf 7047159877) (lf 7047159877)) (node (lf 7181262891) (lf 122606955888682) (lf 7181262891) (lf 7181262891)) (node (lf 3309867) (lf 103358119837716) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 93463857414164) (lf 1335429)) (node (lf 15570641062) (lf 981891934036115520) (lf 7969885255928744820796) (lf 15570641062)) (node (lf 13893197963) (lf 8265069181109560524844) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 972880879981101116) (lf 7449927759) (lf 7449927759))) (node (node (lf 24740957921293) (lf 3514795) (lf 882796790993436708) (lf 24740957921293)) (node (lf 4362461225) (lf 1134999473395925008) (lf 990907372917112912) (lf 4362461225)) (node (lf 134155184308434) (lf 8265123229802647207990) (lf 134155184308434) (lf 134155184308434)) (node (lf 2007269) (lf 122609640243282) (lf 2007269) (lf 2007269))) (node (node (lf 14563942537) (lf 102265520603152) (lf 134148203872292) (lf 14563942537)) (node (lf 1531963) (lf 6420223628153316507676) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 1004393985495842824) (lf 16980353243) (lf 16980353243)) (node (lf 70926889492573) (lf 7231970428395444469768) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4362346513) (lf 864785697394393132) (lf 1098971775352274986) (lf 4362346513)) (node (lf 1153027620231151776) (lf 6862972514117985091624) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6778560549) (lf 107764957872164) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 7969795157547918180364) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 882808885621522452) (lf 1409392645)) (node (lf 129204361715851) (lf 1008919579315667022) (lf 990895279363031100) (lf 129204361715851)) (node (lf 44535523139655) (lf 7600878309163263246382) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194665) (lf 107759388057668) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301985295) (lf 3441009) (lf 882803388063301668) (lf 5301985295)) (node (lf 11215908652483279650832) (lf 963865983540641808) (lf 1098993765584830546) (lf 11215908652483279650832)) (node (lf 8191327264458147414166) (lf 8855365002464456196160) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 1099005867393450088) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 138549404860432) (lf 891803990382542886) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 9150359765465805717532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 860278797688422412) (lf 1827035) (lf 1827035)) (node (lf 1139548161054572732) (lf 9002893888271801679880) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1466531) (lf 819750800632234030) (lf 972885277557686328) (lf 1466531)) (node (lf 1630279) (lf 8855274917277769089064) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 127556167467044) (lf 16577781959) (lf 16577781959)) (node (lf 3195157) (lf 8560136003903971360780) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 108857020432404) (lf 11208302727)) (node (lf 7315234853) (lf 1117012567442522202) (lf 1098986069003206724) (lf 7315234853)) (node (lf 53331750412305) (lf 8043645202929371578414) (lf 53331750412305) (lf 53331750412305)) (node (lf 111830139851395719213236274) (lf 1044957722384859206) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1543675923) (lf 3473785) (lf 103359462211620) (lf 1543675923)) (node (lf 16443220147) (lf 1008908577555300368) (lf 16443220147) (lf 16443220147)) (node (lf 2040025) (lf 8265123242996786741326) (lf 2040025) (lf 2040025)) (node (lf 136905775554793) (lf 882780298318872584) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121508719730843) (lf 1116999920441557020) (lf 7969939287029645459494) (lf 121508719730843)) (node (lf 106115557187757) (lf 8855274910680699322396) (lf 106115557187757) (lf 106115557187757)) (node (lf 876645) (lf 12818087956) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 9002956938666584981512) (lf 2023663) (lf 2023663))) (node (node (lf 100616656707719) (lf 1080959575597277230) (lf 1044946171204288568) (lf 100616656707719)) (node (lf 5973270597) (lf 8855419032465845207080) (lf 5973270597) (lf 5973270597)) (node (lf 136905372803241) (lf 1004418176765280294) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178789) (lf 8117540246923703418892) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138699) (lf 3490135) (lf 7248412692) (lf 1138699)) (node (lf 7449468971) (lf 963856087935844368) (lf 1098987168514834502) (lf 7449468971)) (node (lf 16309248211) (lf 9150666020136072118318) (lf 16309248211) (lf 16309248211)) (node (lf 1675407238955417700) (lf 118753631862864) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1237015) (lf 107214061027363) (lf 108857020432420) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 1135020364117164048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 8855446081551400173658) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 1098953083654012936) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319055) (lf 963877533915988008) (lf 9002893906963499352106) (lf 1319055)) (node (lf 532543) (lf 9150593952646429409308) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 118753631862804) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 765688905285795852) (lf 17249050873) (lf 17249050873))) (node (node (lf 2751782921) (lf 1080971125167358006) (lf 1098997064119550008) (lf 2751782921)) (node (lf 5973352457) (lf 9150368781461153497132) (lf 5973352457) (lf 5973352457)) (node (lf 16846250155) (lf 1004411580500721714) (lf 16846250155) (lf 16846250155)) (node (lf 3457327) (lf 5369004052) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3195187) (lf 134148203511828) (lf 155653)) (node (lf 2751766537) (lf 927848738104918074) (lf 1099005860212703288) (lf 2751766537)) (node (lf 12101532535097922191368) (lf 8855256905078282829868) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 13429788193594314408036) (lf 107758515421240) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033517067) (lf 3178845) (lf 1098993765584617492) (lf 5033517067)) (node (lf 131403384971407) (lf 1134992876326060048) (lf 9002983994349209714758) (lf 131403384971407)) (node (lf 14832836819) (lf 7600923349557583544374) (lf 14832836819) (lf 14832836819)) (node (lf 16980549875) (lf 127550328922192) (lf 16980549875) (lf 16980549875))) (node (node (lf 10256777044238822162438) (lf 107212852920336) (lf 108858899480612) (lf 10256777044238822162438)) (node (lf 1107989974220161174) (lf 1008926169741606928) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725718605853) (lf 9298276025712291807322) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 765686710691774472) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564827) (lf 1080956277062393896) (lf 8117477213021594533930) (lf 1564827)) (node (lf 1564859) (lf 6420241649148895789096) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 14966161428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018081) (lf 76971182948364) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597575) (lf 3277117) (lf 103358120001556) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 1080969471201927232) (lf 972880879511273532) (lf 90067113590792198824411146)) (node (lf 14832722117) (lf 9150548925446248644652) (lf 14832722117) (lf 14832722117)) (node (lf 16175194319) (lf 107758515519556) (lf 16175194319) (lf 16175194319))) (node (node (lf 95118293049483) (lf 3309923) (lf 91266713174052) (lf 95118293049483)) (node (lf 7583686673) (lf 927836086473162768) (lf 1044953867785797712) (lf 7583686673)) (node (lf 48934106587207) (lf 9298239977124063477814) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 1044953867785855064) (lf 8121147447) (lf 8121147447))) (node (node (lf 118757994446984) (lf 113260637044752) (lf 1044953867785797668) (lf 118757994446984)) (node (lf 94905178124558541550665754) (lf 8855193845887406506012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386013) (lf 122604673957896) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419772) (lf 7969840191345168711688) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15100813469) (lf 981891932693938220) (lf 882803388868755506) (lf 15100813469)) (node (lf 614467) (lf 8855220874082240544808) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 122608834625572) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 945832893065134092) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 1044938474622779412) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 981902379597906006) (lf 7969885260326791331908) (lf 8633913991695749628042)) (node (lf 100949364644899552838074382) (lf 9150404811357684154414) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753663541480) (lf 909835982755938374) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892968591) (lf 3178869) (lf 111055640920100) (lf 13892968591)) (node (lf 11289920813158002606098) (lf 837769590141796368) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288983) (lf 9150548936441364922432) (lf 6510288983) (lf 6510288983)) (node (lf 66528440393785) (lf 630578718380752904) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1286173) (lf 783715955829489692) (lf 91266713321510) (lf 1286173)) (node (lf 35738222026781) (lf 8043564128240474112028) (lf 35738222026781) (lf 35738222026781)) (node (lf 106389051217826615441096736) (lf 891789698409218060) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1007727) (lf 7969903241739952013320) (lf 1007727) (lf 1007727))) (node (node (lf 10773348923200854310916) (lf 864786796906020910) (lf 909835981346619448) (lf 10773348923200854310916)) (node (lf 56630687948871) (lf 8265006128515753967656) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121098345) (lf 134153237332004) (lf 8121098345) (lf 8121098345)) (node (lf 3293463) (lf 891789697402585100) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13355901063) (lf 3260753) (lf 1098987168514752532) (lf 13355901063)) (node (lf 59927477723173) (lf 1117024659922944112) (lf 972885278900027460) (lf 59927477723173)) (node (lf 62128917192721) (lf 8265069182209072152622) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 111063492853834) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 3375485) (lf 1098981670956531748) (lf 12013723795)) (node (lf 16376103090) (lf 963875879145439248) (lf 16376103090) (lf 16376103090)) (node (lf 67626206978123) (lf 9150666037728258162766) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905641238745) (lf 765686706262540296) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 990895282853224602) (lf 783718697226534947) (lf 93463857528874) (lf 990895282853224602)) (node (lf 16980091067) (lf 8855301932278463594524) (lf 16980091067) (lf 16980091067)) (node (lf 876611) (lf 122606955347988) (lf 876611) (lf 876611)) (node (lf 9445859000902036996286) (lf 1098953083654602760) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6715398561535624495238) (lf 1116999921649516590) (lf 120952453726264) (lf 6715398561535624495238)) (node (lf 5436399625) (lf 9298167911833444024360) (lf 5436399625) (lf 5436399625)) (node (lf 1117024664621465768) (lf 91266713640998) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3326245) (lf 990868891083964428) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 945847186716147732) (lf 155655)) (node (lf 57727112224777) (lf 1080966176089964602) (lf 7969876248729490063420) (lf 57727112224777)) (node (lf 50033081278475) (lf 7600923344060025405484) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788191944845590572) (lf 14965932088) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624254603) (lf 3293533) (lf 120953527566356) (lf 13624254603)) (node (lf 1071961176664260750) (lf 837761893560287248) (lf 990902974870585418) (lf 1071961176664260750)) (node (lf 16443482323) (lf 9150449851752004452406) (lf 16443482323) (lf 16443482323)) (node (lf 16980582645) (lf 134148203995216) (lf 16980582645) (lf 16980582645))) (node (node (lf 1761431) (lf 94562496643088) (lf 990902974870536228) (lf 1761431)) (node (lf 66524816023607) (lf 1080987063388209168) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567320846287716380) (lf 9298276037806919712880) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16846315707) (lf 909801896486043656) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826967) (lf 1116999921246863400) (lf 1044928579018293290) (lf 1826967)) (node (lf 4362575929) (lf 7600833269868454576168) (lf 4362575929) (lf 4362575929)) (node (lf 7047258181) (lf 122606686879780) (lf 7047258181) (lf 7047258181)) (node (lf 17248821441) (lf 76973061996556) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3440961) (lf 5369167892) (lf 1597587)) (node (lf 96218878664843) (lf 1116998268757762112) (lf 1098981670956695612) (lf 96218878664843)) (node (lf 14765605060) (lf 8855446056262632734764) (lf 14765605060) (lf 14765605060)) (node (lf 16040911055) (lf 1004418178778546244) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246853) (lf 3309929) (lf 891806189405683748) (lf 10537246853)) (node (lf 4362444817) (lf 1080958476085461008) (lf 120953527566416) (lf 4362444817)) (node (lf 103367511432038939215151126) (lf 8265006138411358617658) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113038991888536552793096246) (lf 1099000919121363032) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 6107144219) (lf 119859854393360) (lf 120953527566372) (lf 6107144219)) (node (lf 103916399648923) (lf 6715389547731715719196) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353181) (lf 1044940126038065160) (lf 16980353181) (lf 16980353181)) (node (lf 139105067049149) (lf 9002857859474782650376) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1335331) (lf 1080958479508570156) (lf 891816085010481208) (lf 1335331)) (node (lf 1663171) (lf 7084369471799921393704) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 6375997476) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 76973062160396) (lf 3293453) (lf 3293453)))) (node (node (node (lf 107761535877253) (lf 3457353) (lf 107757508788244) (lf 107761535877253)) (node (lf 3020251149) (lf 1080981571400237142) (lf 909834882237677636) (lf 3020251149)) (node (lf 1071978770998050958) (lf 7896044228741662457902) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17181843688) (lf 945864779774967878) (lf 17181843688) (lf 17181843688))) (node (node (lf 44531361882121) (lf 3309941) (lf 120952453529636) (lf 44531361882121)) (node (lf 16308953267) (lf 981884780365135888) (lf 16308953267) (lf 16308953267)) (node (lf 15101272279) (lf 9150593972437638709312) (lf 15101272279) (lf 15101272279)) (node (lf 66528305946681) (lf 7969624018563054534664) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51131384569877) (lf 864780749122306076) (lf 882796791798988838) (lf 51131384569877)) (node (lf 68723570860061) (lf 9297942725255005323292) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345474265) (lf 1004418175020449804) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105591) (lf 945830694042075144) (lf 2105591) (lf 2105591))) (node (node (lf 88858040197222780681601030) (lf 963877534318641198) (lf 990900775847247928) (lf 88858040197222780681601030)) (node (lf 127007486173319) (lf 8265069178910537269288) (lf 127007486173319) (lf 127007486173319)) (node (lf 108807751488355205487820840) (lf 860285396503117862) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490077) (lf 945832893065330700) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1140924423) (lf 3227987) (lf 990902974870536212) (lf 1140924423)) (node (lf 12617883818) (lf 756690501989793808) (lf 1098986069003436100) (lf 12617883818)) (node (lf 12470512453668972421186) (lf 8855401021365870575662) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9224480056519836713138) (lf 1044957722653294666) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 3359103) (lf 945863679390810148) (lf 14161436819)) (node (lf 31339772796951) (lf 1116998268757737488) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733439179) (lf 9150566962934502342742) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284696) (lf 891787497707962376) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 270351) (lf 878301994170105896) (lf 846770193803214890) (lf 270351)) (node (lf 16980123837) (lf 9298086840443081441308) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 107758515421204) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 882782497342128140) (lf 8658067553) (lf 8658067553))) (node (node (lf 8486322024707295297670) (lf 864791194952532022) (lf 972892974139195448) (lf 8486322024707295297670)) (node (lf 5973352517) (lf 6715398563727063498796) (lf 5973352517) (lf 5973352517)) (node (lf 8255283307) (lf 1004418177033715754) (lf 8255283307) (lf 8255283307)) (node (lf 3424553) (lf 91262015537172) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 1098969576328445972) (lf 1106053)) (node (lf 89464347826474012186542088) (lf 927848738507571264) (lf 9002893916859104002108) (lf 89464347826474012186542088)) (node (lf 12175328519691862294538) (lf 8855301941074556616748) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 134155384815672) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 3440993) (lf 134148204101652) (lf 13624369291)) (node (lf 4362461229) (lf 1008898681950502928) (lf 972888577434910794) (lf 4362461229)) (node (lf 16443449541) (lf 8265105215404137693238) (lf 16443449541) (lf 16443449541)) (node (lf 2040053) (lf 1044950569250971730) (lf 2040053) (lf 2040053))) (node (node (lf 14429642887) (lf 107214061027344) (lf 120952453726244) (lf 14429642887)) (node (lf 11511308769138242404392) (lf 1135039055815114768) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1810651) (lf 122604673466376) (lf 1810651) (lf 1810651)) (node (lf 9298289549712696230074) (lf 1044909887320424456) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2214830097) (lf 878301994438541356) (lf 8560262121186212380714) (lf 2214830097)) (node (lf 141300197728417) (lf 9150359772062875484200) (lf 141300197728417) (lf 141300197728417)) (node (lf 7315693605) (lf 12818251812) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 765688906225369100) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 127550328602644) (lf 1409359877)) (node (lf 129204227498123) (lf 963883583041880142) (lf 8560262131081817030716) (lf 129204227498123)) (node (lf 120959836651660) (lf 9298239971626505338924) (lf 120959836651660) (lf 120959836651660)) (node (lf 1974385) (lf 1044942872669577284) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 3309933) (lf 990885382684229668) (lf 1171471)) (node (lf 7583834153) (lf 837765192095219728) (lf 134148204101712) (lf 7583834153)) (node (lf 119311441649815) (lf 9298167921729048674362) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 127556167499880) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550643867) (lf 131954482479120) (lf 134148204101668) (lf 12550643867)) (node (lf 138001260109995) (lf 8043555121041219354652) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 1099000913752653832) (lf 778327) (lf 778327)) (node (lf 1153060609606975708) (lf 7969876220142187741192) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 417827) (lf 1116999921515298860) (lf 909834881834975288) (lf 417827)) (node (lf 1876165) (lf 7084387486198430908456) (lf 1876165) (lf 1876165)) (node (lf 15638257831) (lf 118753631862820) (lf 15638257831) (lf 15638257831)) (node (lf 3457297) (lf 846753701128798220) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3260747) (lf 107759387836436) (lf 4765048839)) (node (lf 59926403964941) (lf 1008926176385433690) (lf 990899676335702084) (lf 59926403964941)) (node (lf 7583965263) (lf 9297996778346138517550) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 990900776048754758) (lf 7852679219) (lf 7852679219))) (node (node (lf 5436088337) (lf 3375481) (lf 882808885621522468) (lf 5436088337)) (node (lf 102816619585683) (lf 1135007169977434128) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711885015) (lf 9298276011418640646208) (lf 16711885015) (lf 16711885015)) (node (lf 113643491687329514818043960) (lf 74769206771720) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85837127663781805736280076) (lf 981891931620196380) (lf 1044926379995037734) (lf 85837127663781805736280076)) (node (lf 68723570745373) (lf 9150404801462079504412) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564941984) (lf 122604942622732) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056439) (lf 74774039101448) (lf 2056439) (lf 2056439))) (node (node (lf 100617059377319) (lf 1008913530592428078) (lf 111056043720760) (lf 100617059377319)) (node (lf 1035945575395639430) (lf 8855401018067335692328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 1004410480183771174) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440927) (lf 76973062357004) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11342520455) (lf 3359063) (lf 118753162035220) (lf 11342520455)) (node (lf 12617883788) (lf 837755296490422288) (lf 990900775847329862) (lf 12617883788)) (node (lf 14698602707) (lf 8855446057362144362542) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250681444) (lf 1099000918181838922) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 151734014066692) (lf 3473791) (lf 107759387836452) (lf 151734014066692)) (node (lf 65424633258007) (lf 1008919572671741968) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675210) (lf 9298167937122211463254) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 990866690986508296) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614215221262) (lf 864783491928686632) (lf 7969876238833885413418) (lf 86441664369572614215221262)) (node (lf 16980091053) (lf 9150566931048665137180) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 6375997460) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 990868890009632780) (lf 8658034753) (lf 8658034753))) (node (node (lf 22542605918217) (lf 981891933365026870) (lf 990910671452045368) (lf 22542605918217)) (node (lf 5973254153) (lf 8043564137036567134252) (lf 5973254153) (lf 5973254153)) (node (lf 16040943819) (lf 1099000916034355242) (lf 16040943819) (lf 16040943819)) (node (lf 3326251) (lf 107756703219732) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 972870983906312212) (lf 1597573)) (node (lf 127554691580040) (lf 1008911880586788928) (lf 8560181066288524214332) (lf 127554691580040)) (node (lf 15772377291) (lf 8855364991469339918380) (lf 15772377291) (lf 15772377291)) (node (lf 7449927727) (lf 891820484734795844) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652990688889487364) (lf 3539297) (lf 91264834125860) (lf 9887652990688889487364)) (node (lf 3154452497) (lf 783720896249823248) (lf 1044950569250865232) (lf 3154452497)) (node (lf 134154915823812) (lf 8855446061760190873654) (lf 134154915823812) (lf 134154915823812)) (node (lf 2023543) (lf 1098993770618060882) (lf 2023543) (lf 2023543))) (node (node (lf 10738647176) (lf 107214866432016) (lf 972892974139195428) (lf 10738647176)) (node (lf 32439015923739) (lf 6715371533333206204444) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 1004400582565707784) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 7305757404690416893960) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6509830161) (lf 878307491996762156) (lf 882803388063350834) (lf 6509830161)) (node (lf 140750441922720) (lf 7084333443002902364200) (lf 140750441922720) (lf 140750441922720)) (node (lf 16443580645) (lf 107758515421220) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 846753699786588172) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 891816085010481172) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 1080977171206242382) (lf 1044938474891575356) (lf 6862972516324592599178)) (node (lf 100949364644900102929465414) (lf 7896026214343152943150) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194641) (lf 122608700719172) (lf 7584194641) (lf 7584194641))) (node (node (lf 11745222795) (lf 3457393) (lf 97861903990820) (lf 11745222795)) (node (lf 11216124835161132335144) (lf 1008901980485435408) (lf 1044953868054364248) (lf 11216124835161132335144)) (node (lf 9076798002144061571222) (lf 9150512907644345892928) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 134148204101727) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 138551552344080) (lf 91264834273318) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 9297933718055750565916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 1004393985764278284) (lf 1827031) (lf 1827031)) (node (lf 1153060609204125884) (lf 891787498379329544) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10773096719422698307588) (lf 878301994572759086) (lf 990899676335603768) (lf 10773096719422698307588)) (node (lf 5839118407) (lf 9150422822457658785832) (lf 5839118407) (lf 5839118407)) (node (lf 16577781927) (lf 127550328922148) (lf 16577781927) (lf 16577781927)) (node (lf 3227925) (lf 846753703007846412) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 945864778902454292) (lf 13355786375)) (node (lf 4094009357) (lf 1080987066810892384) (lf 7969939303522319876164) (lf 4094009357)) (node (lf 62127843434513) (lf 8265006131814288850990) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 108864469827654) (lf 16577896691) (lf 16577896691))) (node (node (lf 1812111379) (lf 3506553) (lf 972880879511109668) (lf 1812111379)) (node (lf 1540274) (lf 1080966172666970128) (lf 1540274) (lf 1540274)) (node (lf 16711950553) (lf 9298140911126400680014) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554777) (lf 74772159561736) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 103914654638221) (lf 774711497837576227) (lf 8560280133385698639910) (lf 103914654638221)) (node (lf 106115557187741) (lf 7600923335263932383260) (lf 106115557187741) (lf 106115557187741)) (node (lf 942181) (lf 14965571604) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 972852293551194120) (lf 2023647) (lf 2023647))) (node (node (lf 127005875314855) (lf 1080971124630487086) (lf 111057922768952) (lf 127005875314855)) (node (lf 7047012421) (lf 9150566937645734903848) (lf 7047012421) (lf 7047012421)) (node (lf 1117024664621465828) (lf 972868785353195558) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195173) (lf 8560262104693537964044) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006739467) (lf 3359067) (lf 134148203872276) (lf 1006739467)) (node (lf 7449468967) (lf 981870486713761808) (lf 7969939304621831503942) (lf 7449468967)) (node (lf 14698569875) (lf 9298239972726016966702) (lf 14698569875) (lf 14698569875)) (node (lf 1675407239156768868) (lf 122610042732624) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 3691175955) (lf 107214597963811) (lf 945864778902454308) (lf 3691175955)) (node (lf 93696104730988573316399126) (lf 981902372551442448) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956382669815962) (lf 9150593986731289870426) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 747672308692598792) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564833) (lf 981891932425502760) (lf 891806190077001770) (lf 1564833)) (node (lf 516155) (lf 9298167905236374257692) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 122610042732564) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 76969572335628) (lf 17249050865) (lf 17249050865))) (node (node (lf 7046766631) (lf 1116999922186387510) (lf 1044956066809086008) (lf 7046766631)) (node (lf 7047094281) (lf 9297942734051098345516) (lf 7047094281) (lf 7047094281)) (node (lf 15772246187) (lf 1004418177570586674) (lf 15772246187) (lf 15772246187)) (node (lf 3211569) (lf 115454224138260) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3309875) (lf 91263223513108) (lf 286725)) (node (lf 7046766629) (lf 963877535123947578) (lf 134148204101688) (lf 7046766629)) (node (lf 12101532535098593296392) (lf 9150404810258172526636) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 110016824881924623630630956) (lf 122608700391480) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9597722763) (lf 3195229) (lf 990910671452045332) (lf 9597722763)) (node (lf 131403384938639) (lf 774711497837576208) (lf 1098987168515063878) (lf 131403384938639)) (node (lf 14564352197) (lf 7896071254737473241142) (lf 14564352197) (lf 14564352197)) (node (lf 16980549875) (lf 127558314950736) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237139) (lf 92369915805712) (lf 1098987168514752548) (lf 1237139)) (node (lf 1107989974220062870) (lf 1080983764853276688) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725987057693) (lf 9150666047623862812768) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 846751500763332616) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826971) (lf 1080971124227833896) (lf 9002920928561263624234) (lf 1826971)) (node (lf 1564855) (lf 6715389554328785485864) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 134148203995156) (lf 1876069) (lf 1876069)) (node (lf 17249018049) (lf 945832893064970252) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1204363) (lf 3350935) (lf 107756703383572) (lf 1204363)) (node (lf 90068884532267570048622626) (lf 1080971125838446656) (lf 990895278289190972) (lf 90068884532267570048622626)) (node (lf 13624713357) (lf 8265123224305089069100) (lf 13624713357) (lf 13624713357)) (node (lf 16175194287) (lf 122608700489796) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537246859) (lf 3342691) (lf 93462246801444) (lf 10537246859)) (node (lf 4362444841) (lf 963864884028997648) (lf 118754504278096) (lf 4362444841)) (node (lf 65426915254295) (lf 7600923351756606799930) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986896951) (lf 1044957723592818776) (lf 7986896951) (lf 7986896951))) (node (node (lf 14496825480) (lf 113262784528400) (lf 118754504278052) (lf 14496825480)) (node (lf 94905178124558541550600218) (lf 9150341751067296202780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304989) (lf 945830694914506760) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658288700) (lf 8117414143935113560072) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1581217) (lf 1008900885470511148) (lf 990889780731052082) (lf 1581217)) (node (lf 680003) (lf 9150368779262130241576) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 111063492804644) (lf 7047274567) (lf 7047274567)) (node (lf 3195149) (lf 972854491232010252) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 103361341259796) (lf 9463472261)) (node (lf 1417261) (lf 1008923975214694486) (lf 8560181070686570725444) (lf 1417261)) (node (lf 113813078204559) (lf 9297978763947629002798) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175186152) (lf 108864469598278) (lf 16175186152) (lf 16175186152))) (node (node (lf 927837190347636870) (lf 3195253) (lf 5369167908) (lf 927837190347636870)) (node (lf 11289920815357025861650) (lf 864791188308672528) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526963769431) (lf 9298122889031309770816) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926621122617) (lf 6936606350433440595976) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 51129505521685) (lf 878297595318222876) (lf 846767994779959334) (lf 51129505521685)) (node (lf 68723839311931) (lf 8264925057125391384604) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095537184) (lf 1004413776973873164) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 974959) (lf 8117477194329896861704) (lf 974959) (lf 974959))) (node (node (lf 1368103) (lf 864786790463569966) (lf 108857020432440) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 8855301938875533361192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642281) (lf 134148203995172) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375389) (lf 891789699281633292) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3293521) (lf 111056043720724) (lf 13356032135)) (node (lf 59926403915789) (lf 1117024662070427760) (lf 990899677409542212) (lf 59926403915789)) (node (lf 12396716473473078771728) (lf 9150512897748741242926) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846315731) (lf 111057050402890) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 3391869) (lf 891820483057057828) (lf 14161207443)) (node (lf 1999036) (lf 981890277923356688) (lf 1999036) (lf 1999036)) (node (lf 51133398212635) (lf 9298239990318203011150) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956185305) (lf 74770549080072) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 990895282651873420) (lf 783718705078321192) (lf 972870983906426922) (lf 990895282651873420)) (node (lf 139100906021037) (lf 9150449837458353291292) (lf 139100906021037) (lf 139100906021037)) (node (lf 106994141370981130044981282) (lf 122607492284436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 76968230027276) (lf 2105473) (lf 2105473))) (node (node (lf 8486322024707362447522) (lf 1135002774548742190) (lf 127550328799288) (lf 8486322024707362447522)) (node (lf 7047159879) (lf 9150666016837537234984) (lf 7047159879) (lf 7047159879)) (node (lf 1117024664621449384) (lf 1099000915765919782) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3162407) (lf 1044912086612508684) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3473719) (lf 972868784883023892) (lf 155659)) (node (lf 3825541129) (lf 1080971125435793466) (lf 8117450201319434911804) (lf 3825541129)) (node (lf 12175328519692063694914) (lf 7896071249239915102252) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314358828) (lf 122609640030264) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11476787339) (lf 3318163) (lf 1098999263142838292) (lf 11476787339)) (node (lf 1071961176664227982) (lf 864783491727163408) (lf 111057922818122) (lf 1071961176664227982)) (node (lf 16443400389) (lf 9298023804341949300790) (lf 16443400389) (lf 16443400389)) (node (lf 16980582645) (lf 134155384815696) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282159251) (lf 107213926793232) (lf 111057922768932) (lf 12282159251)) (node (lf 66524279136297) (lf 1117015860944044048) (lf 66524279136297) (lf 66524279136297)) (node (lf 1567320846489067548) (lf 107764958093380) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16846250203) (lf 74772159856648) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564815) (lf 1135014319756378152) (lf 93465736773674) (lf 1564815)) (node (lf 4362543137) (lf 7895981175048344272936) (lf 4362543137) (lf 4362543137)) (node (lf 7047258149) (lf 105014769303588) (lf 7047258149) (lf 7047258149)) (node (lf 9482761497348356702400) (lf 1098955282677268492) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 115454224302100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 1116999922857476160) (lf 8560235109484052758588) (lf 129204361732267)) (node (lf 120959836651660) (lf 9150593961442522431532) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040911023) (lf 972885278027612228) (lf 16040911023) (lf 16040911023))) (node (node (lf 11610988677) (lf 3178861) (lf 909820588183601188) (lf 11610988677)) (node (lf 7583834157) (lf 1116987273641295888) (lf 1098999263142838352) (lf 7583834157)) (node (lf 103367511432038939215052822) (lf 8855301948771138011194) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130803) (lf 1044957723861254236) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107389979) (lf 123156241842192) (lf 1098999263142838308) (lf 6107389979)) (node (lf 103916399583387) (lf 7084324429206577840156) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 1044909887320743944) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 7305793433487435923464) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 303139) (lf 1080958476085649452) (lf 103359462211640) (lf 303139)) (node (lf 1728707) (lf 8264961092519480180776) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 14965932068) (lf 16040927463) (lf 16040927463)) (node (lf 3326221) (lf 1098955282677432332) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3490121) (lf 945863679390810132) (lf 1105927)) (node (lf 7315234859) (lf 1117010368419266646) (lf 7969903274725300846660) (lf 7315234859)) (node (lf 1071978770998018190) (lf 8264979110216524578862) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 1004418178912763974) (lf 1990771) (lf 1990771))) (node (node (lf 44532435656717) (lf 3342709) (lf 127550328602660) (lf 44532435656717)) (node (lf 12550824083) (lf 1008906378532012048) (lf 12550824083) (lf 12550824083)) (node (lf 16711885015) (lf 9298167925027583557696) (lf 16711885015) (lf 16711885015)) (node (lf 66527500640313) (lf 8117197971152999383048) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51131384569869) (lf 878307490923020316) (lf 7969876236634862157862) (lf 51131384569869)) (node (lf 35738221912093) (lf 7084369465202851627036) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564942040) (lf 972854491702034444) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105583) (lf 972852292208951304) (lf 2105583) (lf 2105583))) (node (node (lf 88859811120685952419553314) (lf 981880387217866798) (lf 1044943972181000248) (lf 88859811120685952419553314)) (node (lf 1035945575865442498) (lf 8855364989270316662824) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803303) (lf 1004400584578973734) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522845) (lf 972854491232206860) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1140924421) (lf 3277139) (lf 111057922768916) (lf 1140924421)) (node (lf 11611226252) (lf 774704900767711248) (lf 7969903275824812474438) (lf 11611226252)) (node (lf 12470404365078690807826) (lf 9150548926545760272430) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2007157) (lf 111057922941002) (lf 2007157) (lf 2007157))) (node (node (lf 945853788618670227) (lf 3383707) (lf 972885277557686308) (lf 945853788618670227)) (node (lf 65424767508519) (lf 1135012667535654928) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439131) (lf 9298140915524447191126) (lf 121510733439131) (lf 121510733439131)) (node (lf 1121531563521933528) (lf 909801896485879816) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 221207) (lf 878304193193394216) (lf 846770195682263082) (lf 221207)) (node (lf 106115557073053) (lf 8265105201110486532124) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876163) (lf 122608700391444) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 76971182817292) (lf 8658067521) (lf 8658067521))) (node (node (lf 1384489) (lf 878307492667850806) (lf 990907372917112888) (lf 1384489)) (node (lf 7047094341) (lf 6862972516317008347180) (lf 7047094341) (lf 7047094341)) (node (lf 7315742795) (lf 1044940128319766570) (lf 7315742795) (lf 7315742795)) (node (lf 3506473) (lf 93461307228180) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1138821) (lf 3326265) (lf 846770192460890132) (lf 1138821)) (node (lf 128104447402121) (lf 963875884313002048) (lf 891816085681651772) (lf 128104447402121)) (node (lf 14698537163) (lf 9150449846254446313516) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 882808887433527356) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 3473761) (lf 91263223513124) (lf 13624500363)) (node (lf 3154485265) (lf 1080956277062172688) (lf 9003002010946742485066) (lf 3154485265)) (node (lf 16443482309) (lf 8855401025763917086774) (lf 16443482309) (lf 16443482309)) (node (lf 16980549861) (lf 1044957723190165586) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429905047) (lf 100066497314832) (lf 127550328799268) (lf 14429905047)) (node (lf 1405189058262908968) (lf 1135043453861691408) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 16980353243) (lf 74773166325768) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 74774038904840) (lf 2072701) (lf 2072701))) (node (node (lf 4362346525) (lf 837764099630121004) (lf 972870985248866346) (lf 4362346525)) (node (lf 106115624304800) (lf 9297933724652820332584) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852564549) (lf 14965735460) (lf 7852564549) (lf 7852564549)) (node (lf 3252619) (lf 765688907835981836) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 7248216084) (lf 2483101701)) (node (lf 102816082649227) (lf 981897981551394894) (lf 972880880853516348) (lf 102816082649227)) (node (lf 14765555852) (lf 6863008546213539004462) (lf 14765555852) (lf 14765555852)) (node (lf 7584211053) (lf 1044957722250641476) (lf 7584211053) (lf 7584211053))) (node (node (lf 3154255887) (lf 3342701) (lf 1044928579017981988) (lf 3154255887)) (node (lf 7583637521) (lf 864786790262095888) (lf 8560262143176444936274) (lf 7583637521)) (node (lf 118211661586583) (lf 9150666026733141884986) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 127558314983528) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698127515) (lf 136350381572112) (lf 7969759143044550311974) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 8264916049926136627228) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 105012755988492) (lf 778319) (lf 778319)) (node (lf 1153060609606975676) (lf 8560172030501967134728) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1368227) (lf 1135001675037114412) (lf 107757508788280) (lf 1368227)) (node (lf 1613957) (lf 8043618178033072422952) (lf 1613957) (lf 1613957)) (node (lf 16040911047) (lf 120959097602084) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 7748479264659274694668) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 1098986069003108372) (lf 9597689991)) (node (lf 4094009381) (lf 1080983768276009050) (lf 1044942872669454404) (lf 4094009381)) (node (lf 5436465169) (lf 7600923345159537033262) (lf 5436465169) (lf 5436465169)) (node (lf 8255332435) (lf 1044943978019749958) (lf 8255332435) (lf 8255332435))) (node (node (lf 82209907356971112272592904) (lf 3424633) (lf 891816085010481188) (lf 82209907356971112272592904)) (node (lf 133603213598867) (lf 864793387331960848) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711950553) (lf 8265105228598277226574) (lf 16711950553) (lf 16711950553)) (node (lf 113643749955258445145505848) (lf 74770548949000) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914386186381) (lf 1008913529384468508) (lf 91266713518118) (lf 103914386186381)) (node (lf 11658900736126696767532) (lf 7084387479601361141788) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1153045214564909216) (lf 1098955282677751820) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056431) (lf 1098953083654373384) (lf 2056431) (lf 2056431))) (node (node (lf 96218610196615) (lf 1080959575597105187) (lf 972888576092618808) (lf 96218610196615)) (node (lf 8486466157489704943750) (lf 9150548923247225389096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388457) (lf 1004411579695415334) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490079) (lf 1098955282677628940) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11342520453) (lf 3424599) (lf 120952453726228) (lf 11342520453)) (node (lf 1433647) (lf 864776894657298448) (lf 1044943972181082182) (lf 1433647)) (node (lf 16309215443) (lf 9150593962542034059310) (lf 16309215443) (lf 16309215443)) (node (lf 1675407239156768882) (lf 115455096930384) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1243008891726479364) (lf 3506559) (lf 1098986069003108388) (lf 1243008891726479364)) (node (lf 65424633159703) (lf 1080977167783411728) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191345281055680184474) (lf 9150666042126304673878) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615731) (lf 1044909887320260616) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319067) (lf 878307491728326696) (lf 8117450191423830261802) (lf 1319067)) (node (lf 16980091037) (lf 9298140883638609985564) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 14965932052) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 76973061865484) (lf 8657969249) (lf 8657969249))) (node (node (lf 57727112241189) (lf 1008913531129298998) (lf 1044953867785797688) (lf 57727112241189)) (node (lf 7046995977) (lf 8264925065921484406828) (lf 7046995977) (lf 7046995977)) (node (lf 16040943787) (lf 882810542271004722) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 108856349065236) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 93465736462356) (lf 1138823)) (node (lf 15570641032) (lf 1008913531800387648) (lf 891816087560699964) (lf 15570641032)) (node (lf 14698504331) (lf 9150512896649229615148) (lf 14698504331) (lf 14698504331)) (node (lf 7449731119) (lf 1004411581708681284) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652997286160605194) (lf 3162467) (lf 972868784883023908) (lf 9887652997286160605194)) (node (lf 7583686697) (lf 819749693805658128) (lf 115455969345616) (lf 7583686697)) (node (lf 134155184259268) (lf 9150593966940080570422) (lf 134155184259268) (lf 134155184259268)) (node (lf 8121147507) (lf 1098993765584724050) (lf 8121147507) (lf 8121147507))) (node (node (lf 118757994446984) (lf 105564055535632) (lf 990907372917112868) (lf 118757994446984)) (node (lf 67623924949035) (lf 6862945485923151052828) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843421) (lf 882780300131205128) (lf 1843421) (lf 1843421)) (node (lf 68727329366077) (lf 7453331357280361742344) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6510092321) (lf 927836092177694764) (lf 97861904039986) (lf 6510092321)) (node (lf 1597507) (lf 7600842277067709333544) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 122608700391460) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 882782497342423052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 909830483788398612) (lf 4630618117)) (node (lf 8633913991695816810658) (lf 1080977173353726030) (lf 1098981670956924988) (lf 8633913991695816810658)) (node (lf 100948774286038799349235726) (lf 8043600166933097791534) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584161873) (lf 1098986069003329604) (lf 7584161873) (lf 7584161873))) (node (node (lf 13892706443) (lf 3482023) (lf 103358120001572) (lf 13892706443)) (node (lf 11216124825265393434640) (lf 1080959575597105168) (lf 1098997064119713880) (lf 11216124825265393434640)) (node (lf 9076798002144061472918) (lf 9298086860234290741312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 134155384815724) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 878294296783290396) (lf 972868784883171366) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 6715398554930970476572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 1004396184787566604) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 7969885227341442498568) (lf 1056887) (lf 1056887))) (node (node (lf 10773348923201055662114) (lf 837765199141748782) (lf 1044942872669356088) (lf 10773348923201055662114)) (node (lf 6912860231) (lf 9297996775047603634216) (lf 6912860231) (lf 6912860231)) (node (lf 15503777959) (lf 12818677796) (lf 15503777959) (lf 15503777959)) (node (lf 3277077) (lf 882782498147827724) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 972886377069330452) (lf 11208351879)) (node (lf 7315365933) (lf 1080987068958376032) (lf 945863681135755332) (lf 7315365933)) (node (lf 7584096337) (lf 8855301942174068244526) (lf 7584096337) (lf 7584096337)) (node (lf 16846332147) (lf 108858899685446) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 3539321) (lf 990895278289027108) (lf 3422724115)) (node (lf 16376103090) (lf 1116994970222805008) (lf 16376103090) (lf 16376103090)) (node (lf 1794139) (lf 8855446074954330406990) (lf 1794139) (lf 1794139)) (node (lf 136905775456473) (lf 74774038609928) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121508719730829) (lf 774711505823563816) (lf 1098969576329019430) (lf 121508719730829)) (node (lf 139101174472891) (lf 7896071240443822080028) (lf 139101174472891) (lf 139101174472891)) (node (lf 876647) (lf 105014500835348) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 9002983960264349253640) (lf 2023615) (lf 2023615))) (node (node (lf 100617059360903) (lf 1116988373152940067) (lf 1098989367538040888) (lf 100617059360903)) (node (lf 4765294601) (lf 9298140890235679752232) (lf 4765294601) (lf 4765294601)) (node (lf 9150666052579048063144) (lf 1004421475300212774) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227941) (lf 972854492574449676) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2885787659) (lf 3391835) (lf 972892974139195412) (lf 2885787659)) (node (lf 91277957943849737030778894) (lf 1008892084880637968) (lf 9002956972751445442630) (lf 91277957943849737030778894)) (node (lf 16309182611) (lf 9298276001523035996206) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028083) (lf 120952655151184) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838659603) (lf 107215269134371) (lf 972886377069330468) (lf 5838659603)) (node (lf 135801968418983) (lf 1008923970718318608) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 9298167939321234718810) (lf 1810525) (lf 1810525)) (node (lf 8255332443) (lf 747672310303211528) (lf 8255332443) (lf 8255332443))) (node (node (lf 1826977) (lf 1008913530189774888) (lf 7969885246033140170794) (lf 1826977)) (node (lf 516151) (lf 9150666010240467468316) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 127550328922132) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 846753699786424332) (lf 17249050849) (lf 17249050849))) (node (node (lf 31338833174537) (lf 1135014320695902262) (lf 120953527566392) (lf 31338833174537)) (node (lf 7047159817) (lf 7084369473998944649260) (lf 7047159817) (lf 7047159817)) (node (lf 1126030764498567338) (lf 1044957721042681906) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3244337) (lf 118753161674772) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p36662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3a9ecd3d9150e0abc54b53d9855a0ae45c953d78e120ce22a5c5310a954f562da85e2a7a7188c3108584a7a30e1c0858300a79f04c401753cd8da24f2e44a88d791b2235a2efc5b50bbd4f069e0895aa79304cc0528160a78f1df439b53c58a7a4b949d786bb097d4f0e3be9331275a16129e0ca2f068a28429dfc3ad0bfa16129dec577004a07aa19dc38506754eee0bb818102394ee62f8807f0ace08a445387f5904e1fd29dbc17f031a04729dad3ab276706840c08164a7634eb49d7c05b03d54eb62de85b90ec90b160da82c4a757068408e53a9854a31829d3c70906754cc63be93308f47223c3d153a582160c1a9d1c3ab0b660f4a9d0c1b70b6a079a1ccc383034e0db41cc433d870a0cf29cfc3850e120cf29cec5fd012e090a147c389051d4e6e1c181a3072d08960d9807f04494e6614593978c5e18ac2c2439d8f1a0e729cad2fb0f494e4e06880d31d894e463b58726a71f043425e538d807e0ece2c983b2907b223c41e538b82ee0604092538981c2010498b9387a62203d29c2c88f0f814e0e41f87c3904e1f0a972c5bf25c94e063c681ab07354dfe3b78392a6fb14c43bb84650a914dee03f931e9157164445553798b2a17c40d9807f265a08a49bbd2fb0fb54dd631e8f30a6e718f487553718caa037c07a82c510061ee29b7d35d0ef61d929b6c3ab0a7e14f41eb45578f1a155a9b5c0850451200e4708802a6d30a7c15a8ab68aaf14e40d58556a6cf4d9c2cc859524d94d9e87a859121ed049e09392590b2e4ad2093c5910b26496a091c12302f2049a8b0c0ed09050be61bf82f883ff06cc0da916083eb07fc10481f522794d9629e92eb26c700bc09881908fef23bc3fb536191261f2647487c8a6bf043409241ff9de242740ff90c6a6bb1c14381858483d306dc0f452e5836e4b929adc38307394d4609684ea889b14fc062844ca69b1c2c23d84f8a66b20bc44cc89b11314cce1c28711266318843b245238a72148c2a9416983560e720b3c16702ee05a2991c56726461832458c58f03851e863ee88e30f411e6631386488f2f161c3cb91f70b3e432c8dd81af008a1e640e2933521951e7613281c48f331f8c3ce883d0f2e47dc2cf91bb0b3a0e848fd931b20611e5e3cc8f11219608349ad933123ae161c8fc85ef04b607043ef879711624ccc31d8606a6671e6478890cb041a4d6c2c3934d23f2096c0e087df0f2e1ea499891d7266647ec38e91f526a2020404e80cd23c54d363cc934d1e211bce38487648ddf1bcc3a686eea6b700dc86553598efa1cd2998c7991e224ccc8fd8587266246ec86591f9041a109421391f51f4e478c38e82670c7207043059357a6761f7a9aac6050ac619ea9a6c3f723754c8638e860ca63f00cc066809c8f3347e486587992666170c2d1931f26414cde2b39323915e238444f531f8bde4c7a990c79923ae02347d3809722ce17c499081af0b0e4c8c992d3250fbd1e6699991fb266e15c42b790cb266246ec024802f269a081c3cc534d8ca619548f680ed23411e66865903100824ccc8fd81af0b0e070c3f0879911961f7c3cb88b1266246ec8fc934d26a71c7433d535188563e9a9a7c20721954cb60d7803d26594d368fa842b084a3e9c8f191d704ce4d2e31c93498bde1822998d0cb008a06bc2c39347107a1e743f19330a68f0e841d953458e3e182a9a1c1a702414d060d08120a67f0f748dd533d90724cee46888b0a6730574059533780ba472c1f191e2a66b096c8fc53338b4246ec1f791e2a663081c0e1532f8f32232c33d532d84ce0712995c6bf022e0c12994c3ef23ed4c9e8e583d923c54c963cb88b126394c8e865803d03894c7e8fc90cb2642167c8fb85870ad201ec1d291e30c724c7c30492f508254c86129826722ce022c7d3531f8056007c21c843b07a6472a98ec63b0c114c6e2cb804307654c6607080f6a62f16640e25315833205d42a387d111de2242989c0f726231f843dfc8b90f7d4c3e36d86e10ec94c360a580a2a6171894324530982f605e4147875b060d4c1e313828ea60b1b5c40588ef11a94c0e38384f8a6034c0412d82591da14c0676182611df14bfe04580b28c9b14e42ab460f8dbe1b9c3b2460b8c1e156c30546478c8e1d3c32652f98bde1832226c63108990a361c4828c8e7b14fc31884508e771cec3a5873c8013002400192f8a5fb042c08e52f38a7e1132428d2e703211fc697987f09083238442847938f262102857c5f10bde42ba97dc8e10fe1001e00380030be208a2455c71f0c19205e08681908f3f1e7c40b486f8f3221ba3cac7951155210e3ca8842a5f317bc20952f790a6234443647e98fd2238c40252f590a24bce47088aea5e3238c3f4428987120a22977cf810b3e3e2a3f3c8e10fcd4bb644b87b5917e1ed2975c111022a00ba974c113021e00ba973c109020e00ba1cdc38307354b9603381eaa5c714ec20b844ca5c3206447788e49f33096c12c82491f314b7e89382611f113e3e89a82611f1d4b7631f863d24054b6e0db80250aee07b296cc3f9242107060d781c0a5af4b445138923054a2722968d2d113ba0a8449a52d585460ae455a52d38c7a18fc91e52d185460ae448a52cf8ea61d44966c05f00c60642965c2a305722b02964d2c7259200cc01b8f66a5934b1c76a803d1d814b1e01a803b00823b0a962c19f0725) (ReplayFast.packedGroup 6 0x101aa38c19528da51be1a6861ca8db141ca35c76d0a9151a63c093eaa8cf08ac3a5874f067a060ca195465a8661d5c19e54638256518637e8326902f14f440b537f8f124dfaa2fc78b0c955176461882aa8b7152ca2cc40928af213444b5455842e3b2aa29d3e7082e030c05f84f728a311f4017544f90ee12baa26c4d326bd503e05a8171281d512e0568162a8930a24147862b0485511e3f2883ea88b062408e5443845e17faa20d2e9060d50fe05d8442a87b1c4c27e543b898a50e61de94378d56040c257461d8dfa04ac1be85070eda06642988891112620643e488c3064e0c940a981550e521c9c998807f0be2195406f8609115e4bec40187d904520b14354861d114150d60858304a80f1854a03543384560a32a18c14109f550be3e788eaa85b099c7cb542b825e1c041935429825e13aaa13c22104dd509602d81e8a7334e642a454238b6a07a2292c5250aa94dfe0d2937ea84316cc224541f8c2a1102a0ec12d0a0a1bec275541b8b2a099c9969419a6ae1832a06c1992819505e0d08162a82b105c226541382821c4c27d54118eb612faa07c32704420a32a06d37d28174d840aa5409a66a1522a03c0b9088150162ce85e2a80704ac0aa54018f9a05529ffc615077a110a9fec3bd080d4fee9b88078a7f3189c14653f78c620a329eec1a90aa94f162da93aea787167c2d985e28f971ed43e553b990de20ea9d8c6fb09d14e960c48124a7331ca49c4c8c311250e761c1839ca6ff149c2aa47f58fea1f5a9bdc8a111214de60d1935aa6e3015c02c81908fab004c3ea536b834e4d6a9b4c17511494d4e053802e917f1bec45f53518eda141c2a353398c4e0a2a411c82311391fbe44c87eea6631c9c2c88728a64306dc9e1531783664ee298ac53126294c361c393a4a6130e249cc52c5836e4ec247bc1b526e123d60db93c483eb01ac0fa48f380764c32478c59126a523be2c8932091db0a9c9ee48e98e0a4cc2473c2b726d1238e1bd937e91c306bc9c443b387420eca46cc26726f1234e2f9936a91a309549bd48cb8f16192245fc53326a122c60be930882d31e240b4489b80824c5a447c1af116122060239338837b06bc0de42278366089a114c1b304511526298854885f70dfc17d41d38362074a0e7c1b1039d07460d881d0839b06c40e64413874a104a17ec37f05f90c8e1be832284ff0e0413f41c3835e070a0dfc1af037d07160d781c4858f06d4163483386f64b121c9c37b072511c61d38470878f0e8c1e3446d874e11b2237c3a708dd13ae29984ea888314dc22047d190661f42418c8331061208e419882282eb226c0ba47cd91361f3242fc89b10bd213e44d88808f6f226c3db48279136213a400c82710011f9641387e48f5f209c3d74809904e2022082c88f0209004e4478012911b223c4464867911e219a3d6c88f0f5921c64478870917b22fc45e485d917e2172426c8bf10991fee45f87fa8cb7236432d487791b221da425c8d91095230e47488e690ff23a443f481b91d2206a450c8ef11411e6e477879a90fb23bc43e487591de21d242cc8ef10b120664778818901723bc40548b99172232a445c8b91115209645c8824902b22e440a488991a22222429c8d110a51ffe46887fe8f5323443d4486391c6218a409c8e310251ff647187fc8fb323843ec479191c21e42434c8e110d11d2647a8748914f23c43a448a591ee1d22451c8f30e91228647687488d5b234c356465b9186196a2b3c8a30acd227e45085668fb3227c2b347d7914e159a3eac8a50acd05d63eb81748fa31f640ba47c58faa05d23cdc7d102e904163e2810480271e6c00947918f22004a3cec1af0b221e72194c37d06510c861be8320864b0df4192432786fa0c9a274c53309d112ae29a84aa895b14d425644af8a6a12ba21fc537087d111629b8444887b14dc21e44438a6e110a208c3a5082110561d28414881f0e942074473874e11ca2a3c5310a8d15162988544a7bf067c9ef53d7870a4f5a981c53b26050e760d5839ca75f06dc9d7538f8a7a4e3a9dfc1b9277d4e9e1c293a6a7eb167c87a537d833a4df28b0c66b22c14c6e1d0931aa65b16549964523834a148a9a6c53b26994c1e1c4930685170e24145429187120a42228c53f08a108f60dc823c848306e4120423f837208fa27ac53b09e9108e1d68422889714fc22544498a7e1122227c53f089d0c0e1c38302860f0e1c1834309870e0c2219fc385067d0ce61c28338866f0e1419b41eb836e07aa0f3c1b703cd07b60db81ec848706e41214483875e120a0f2c1b703c90f561d583d4898314f426044bf8a7a12fa25ec53d09790c061c38300860b0e1c18242d983760b62122c1b904890f5e1d583d687a70eac1e943cf87560f3a1e8c3ab07a112e629e84b8897714f425d439787060e5a2a9c5390aa54f9e31292e289fb14ec27e44f98a7613e227bc53b09ed13ee29d84fa8aa314e42a8454f8a72153a2aac5390aa94ef61d593e6a73b06e49ce45838b064ef2995c38726551f4e3e981748f83223c3e080f48fdb23643f6487b913621ea406c8d910194fce9f78678a7e3189c32253ef907a23329f6c1a307354fae0d3839aa7d34e1446653e780ce16fc1eb53e5818202f401753e38aee00940f453e1870e1ad40858304a7bf14c43bc8546a7bb0aa41558aeaa7b704ac0a947cf9066)) (q (ReplayFast.packedGroup 6 0x16546dd81bf0fbe4cec304863d1d05395e06f80f49bdf562c69d8da1048e09246f74d2dab1634ecad18e572b9e34b26f7d59f1bdd573e1f28e82ab9b08140e04e6b819602726ddc5f10bde37bcad88e6a9b4f10a46d34dab852e0ab462f4da1ab1636ec69d95a31b420f8c6d555cb8f4a210420955c981c203d2ae3c6490bb9562e1c38d3b07124e8410b958aab8b1c74ace55c38e425672ae0c57b048956fe37285dc9d3b03841c283872b2a0b643318e9cab7b037c0708d932b2a36c2addc7a300e5567e1c28387071208fcacf823cab732e141508b8aab6f022c12255b580fe0272ad9c57303d956c61c283892b5f17f404b8244ab5b55bc47855ab8fb606faad4d38501ed569e43d84ae82eb14dc05d8174a623037c98855a590e21f8aad1c387071256862df806703d9567e2b9801f03d956762ca81c52b374d5c97c4d5f8fb61f8c3ef88410f5a4cec209809d08ba182269dcd3b1abd372e0408dca9bb312c46e6c05d07a9362e04285f3082934ee6e68d8b00824e1c69d8d8b008237640e25599907a4d1a6f1d3870389372e3f187ad014134ee6c58dcb048e362cac48d3a9bb316546f14dcd81c2037c6ec95951b99565e02080f4ab2b0e141c3959381da19ac16c54278132509a6e5c2491b95564699d8606ab1f06f4ac6c7a90139562e0c5817d023956261c283892b01561e9f480f48f830b143e08806ab0b03d49f48678a63b162498e558380fe02823d4c7a90fbd5606045823ca62303d4988888eaaff157c2e6557d808255ee07a9311038555e626d8120aaef16cc1ea55758cb2038c2385573838a55c633c956f91721f8269dcde304ce34eaab6c3870712079602d81e4aad70df437e88a0a9bf05ec0c194deaad3511c0e05567837206dc145556595fe115c66b4a37833e06745714a05940a28dc380812f0651558e3c5936aaac31e0c2ed86448ccb19a4332555f8dfa1ca2aaec2d32ab703bc33082e2a96300bc9f294b0aab301040de5557851a0a3c11781d90b09555635184c90da1553eaa7851f1959554e3c4864caa9f1a54658848d092613fc3378ad72a9e32bc9be889511ae1dcc26585c52aa5553e2958b570d12280c500869b27a619bc27f8493091a1a5465887730332191c32485c30e9a553c9c78ca9098e4f342a35553aa9e1b42aa8c74d0eb61912aa7c69d0d464e3c65454e58122021c2184879833a02e4a72854a8e8302e443c887510ba224422187412a7555360d38396aa971e840e1554982821c4c27c53898eda4e22aa3c7850dd955160d4877f0a49550e09595418dfa0c92a9fc7850c9954f63bc953b833a11842a555398d56040c17d546386aa088ca31553786aa0d3460555358a0e0552a99d0e3040a3caaa98c139048554be3f287d6aa5b1e1c9ad552baa56084c10290ceaa573c541038ee6aa53208c2a35527aa1600baa92d2e9005e0b2c1825523a5ce04725b5c45f08a62daaa90c45f1a05547e0cc812d0a06502ea05854699071714641551d84c2096c7c5551b84c2096c7be55199f5a09648685517a26209647f35515aa2a480c36692c2aa2b1b243679206aa27097c12b9130a9ef04ac1a686fd29ed30ae0a6814f1ee52cd659a8c2b0a062cf259ac5010a0e2cd267cc4cb098a33b42808cf8a5bf4b7c12d82591fbd5446101821122494cfe8fb933f2395543e08b84c0aa1b1a8c369550b81d6039c0c855098e9e4d6aa83c36b2735541609a836302c1540e1c281350321540609a833c99cb540422b846319c95406589845515f153863a58648a89714aca2594e1005d53fe3bb86030df614043945499848218a4a4c54fd8c62031422742f982060be2a7dc81b105553e66668453197953de40c8326a9eb1c04a1454f38bce53c6587845719c1179e230845315f117962f285690bcd53be06081df051d53b64378472a9d7011c05954e988ea12f2a68c63129a10c2614481890611539e2fd8242a9cb1104a71c85d112d53860988162a9bf02c40b054dd822e12faa6dc10d097d536615b82b117294e262a393890e4d535e05c80b718cd4e663b69398a9ab4f9414754cda99a11d43aa84f8a9a70ebc1d684f6a9a3031414754cf826a05929a9c52b03020424083941728964d4a17cc6ab05f1533623a84f7097a107c97554cb889a4e749fb54c9883e04fc27d54c7824601dc9738120a98b105ca5e544fa89e216a430c7d110c1530e08186ab26d1530609d8190a97f134425f54bd8e961d3ca5dc4fb2973060c9794cb38dfa1bec65954b7a6b652d63a6874f294950bea178154a9671f3441047f990361fe2a58c22d051952be19394ab09d552b61be88190f360c9407d82c3060952ae4278820a953060c27d54a783aa0a2c144875b294552960ea828f2947062418354a18b7e019c1ea546586b651929fbc0c527ed527e04e87af107d527600987f2a9374e242a354998bfa4bcaa4bc7c902a952560858120a927050419d549190ee225243fc87f1125523e3c48798a8cf1df43cc5465a8ce08ac1cd817702f65192a46c875291722442a55489821a1302a43c8990a915216110946182565182a41c131026600baa30c34d28c152063a687550e7151fe3d788b6a8fb1adc3b246658cca1d920d1c1a30f160e6aa3dc82f1132152aa3cc5fb048951de23a84f90eaa12f29cfc22b2866060c9cf547582560d140aa54739096) (q (ReplayFast.packedGroup 6 0x4ef468d4dd18a7a14fc70493bd1ba1351e04582409a7f34fc5b58d469a0739c42708e9a9703340c5c053e98a062a023f5c2790fd54db632986789a07340c2818d089be7099c1288df29bdf00f42c782591bdd3aee65782a518913ade2c781c09a4b0fdc1ee83ef1c96575c6924d8d9b1a4ef46d24eaf80123a9e6bb83e31ae2575c1fe8d1490c30f8c73e44e790c21102272c4e709ca4da26efc53d0a7e377c9de8e529d2f14f429f8de7277a398a736c20b111d395e36888d7114538de32993e9263133fea908cfe9bff4f2c36b4d818b2e4fcc9a347c590ee1f12078c6550cf500266c080091c6e03c474b8eb700860384a4e83b281e336040048e37008603c441f87c30a7a14ec1d791611cae37fa72dc05d26d903c675b80091c6e0ecc0218d80801357fc75d80091d2e194c0788e6d1cb612447538eaf1b02215427080e129d93a9e0048e972bfe3aec0788e6d1d6e1d643a885390a761244757873509c21c741e295f319fd396e0048e972bde06340bf95f71d4d0f162f784e1081d002675b95ff1d7616441d480f11cda17bc1d295ef031a14f40bf853b22c237fc6c081b50caa037c24584871d5e047c47895d7118a233472d88410fb24e141e2800901e957feaff848f1d2d57feaff84951d4d57feaf7818d02fe130cafbc4a51cb6047caebc53d0a7e57a26f8d32f107503c60788d809aa315ec24140f19d6e575c6a8803b16d637c403f853d0a760eb40788e9722c237fc06f82552bee38dc2128eaf029656c405055f78742575c6a8803b0a7a14ec1d680f11d2e45846ff80df293a4e32aebc53d0a760eb40788e9722c237fc06f8eb7084e38dc2c995d681e303c46a88eb7084e38dc2c98d8101c2575e0218e87a93a4d1a5b5c53b0a7e143e04b85fd084503c66c08eb700760384aeb95f7270638dc24a80f10f7a22242128ebb01321d843a8817f030e14fc75781630e3a143c743864316d54e0e01d80e1074e4e0c9c655f7abee57baaebd5ef02963abcaeb8ebb092657daaebc14b1d5e00ec07095d6abef57dc75355d7884a575c71b55fd8086575aafdc01f016519d645c8674abef1294afb55f98a7a14ecaf555f79cb614f429d853f079e0f442b9801f0845562e022958aa7d34fa433d55f5860a0c1c16681dd0b0957c6af5849eabdf1d843a88e870c8657bcaf855f388a63a1a9c1d38301e157c629c853d0a7e335c22a8cf0abdf117c29e853f08a63362af6c27903a157ae1d79160abd301741e855e78bde573e2c995ceabcb06dc10d55e386ca4e9aaf0c7830de11bce3be86f2abbf0c6c12155dd80aa0742aeac2671135574e2b184728caf195c32c8324ab7b4cb46afc0810bde357aad8c0f72b471efc3d55599a6264cb2acac0e10f7e03d2abfc7e52659553e06680a2aa1f55fc303538784de09d41b082449d3b020404e4e65810217bc2094dbb9b7607026d3cda710e5391e9c3932c9c731d543a68e298d2e1cda6fbc6bf2a1d376601e80371d911fae0e882bf0ffe1faa6e2c1f1038136ee97887dc9ad71f8c41e8185808a166c9a34085810a06142cd95b0810b06140428d6b008236ec71c8e649b7737dc6b5880781be15660209386839f200c3ed41cb83961f6c0e1855d0ab20b143f481ce83971f9c4018806839306c40e481cb0fa936de3cd88289b63166c02281c49b37166c0228dbb038936662f8860c9b2b20c446f4809917222ca3ebc2c710121f5a0c2c0851b3606146ca4d938b2e010c6c7883f268d363e06f8da6830b574c0c24d5b89c211ca3e0c0df00861f020c2cd5b030a364a69bc5b31bb1061669682eb030a36c402180df031605f407a87b90242200c162865509123712403c1cf0ac20b120c2c04301be34b41758659058a566440340859c5257546cd8d37010a371416d8d5b1b2a366474e8db71b1e0614696838507120e0c13c838d18922d0c1a6869918c506160be818502ca062c0be8493024136de02183850706562472382471b7e17a41c69347107e20e43e1933b01ee18340a6834d2a9e36da042ce291b36575469b80851ab6010c1c2838705b20364aeb549d907e369e3e180f4810b36fc04295bd1ab502166ad95951b62194cad188cd0cf61c5c2bd82d30afe06ec0c5838502fa0e0c38f871d1b3236dc0af8379048e02a40428047023902166968e471b1e09e402183a1036200bc0278da7010a527446955dbab4622d430655d98fce0742aebc0f50f7e20ec98d55d59c52366cae9c5931b7d38a6714859b1c73165471c55d18be21822732ce650385573e9a3933d0c113a7606c8e9c9c5338a4ad8ce651c85568e41e931aab1736ec0e04e43808a390a732c1f11a5938a6aca8d2d1c5235ac0208e651d1303849c34e8385b609b2732c1f10385391e1c283892b6d390e6dd81c29bd7071c10c4de98d9619e26ddd5990fc5368613381c09a77020427084149a5b36ec6d08d2d1a76568c7418e432b62096c6f58e470be20f8c6f44e479a5a18e46d0858f264937ae7418e432b6237ac2f88e889c873684696858f1a76568c7328e471c8618e42f79325048e094cacf8de8a64b06fc75ad3570c11399669683e31b4234ec73285ef1d12091c129959f1bd53a266968da10b1e4c940df4e839a5a081c6d04e5d8a022bea6f7c207038136ee69d8d2d2b4639741f18e889a5b3684ac58d3b1a5a55b40f78def1d6a) (ReplayFast.packedGroup 6 0x305cb2cc2b9155d595e8f486cb25694dee380937aacab0a945fd56539faa032c7aa5647804e02cab1cc5290e69439687282a505462a8a872cbf118330ae454e4bdb97b6439460c825f2c8d30663a78bdb21ca4fac3ab8c19182a591c1c690cf0b3a1cdcb1c90d2ac8f4384b1ac59d05cd30663a793eb0eae18f4b1a80a30b3a1cdcb238c19071a431ab28c4cb1bff37fc2a556478b3a18f4b23564f83aa4c32b26c2b714dd592e1f8911aac931a9436b40a38c7a445a04fc0a30006027ab23c71f2235591602e93a2ac7f0ab41548bc6ac6b18f486d550188b630729f6d3ed15460ad454353ed856e0ae45c553cba796152a962c135067543965ed82e70b3a44c285fc897117a19025edc56b0b8658fc85f825f049e0974854808b04820a0c10d8bdb21b542fe31d874f27d6170c60a90e52c8a42fc962821f0436016c2b487570e9e1a5cb1a8c3527da07b41a982832a022ce2962c74f27d63054b2290bf0b861d5c3b08b9303fa54ac84b92c52c6b15ac3a7869727da0b24b1a56458b8608445c9821b0d2630ccb21c30d180a0754556964185422fe2872c63b0e9e4fac60a85c30eae1d6c39b86eb186a30cc872838d0e3e434a872d0e50d9642fab1fc74f27d6170c2b5963f21c60974868824b04220e3485c808b04820a0c10d963b178d58fe3a793eb21c643441c68c152c7718fc88c53d987ba43d286cc2830c65426602e83d297b715ac84c963f04ba10ac2138bdaa13318fc2b48b9303fa084c84c8ee92c764f64a1290a904ee17c498e88af25f6234c86c84272c7f0fbc86a563781a22ab2a18c3eb22090976a18825f04ba3e32a18cf7f04c2438a9ecc56b0ad258da5edc7570e9e1ce486f90e30c76093c854808b2bbe0904141909903fa4f645f48b250a0a50c45ed563d81ee003c050563ba1c63dfc31d8b9304263ba4a128277050642a42f896230fe24c72a9bc2b31829363e6c7883ea7db30d46059537068e4fb460a56398e3e30d2b1bc28303d2007c12056358eae0ce419d828301260902b19ca6f15420d345585629a232097c86d559983fa4272714c7570e9e38a2a9bcb392a6e30d2ab6d56d04be092c8c7556da456093c8b653d9a7b24fb45e38a8f05622e2a992c5952649555e01e95989c8f00f4723553f89ae54faa58d5672961553e9cb9556a9c31d5ca70531784aa4c5a6f4c58b1bd15476019954e8e83115c3a0531180824c4243cc45b10f1545ea8e9516aa6b0664a9a535382f24d4a962d56d2589589eb149626abff0664aff55758a0655d26d0c03d1b4158c602081c28de70e1437955d5835e57529a5c589269505d61c08174ac5f069c08e53ff88aa4ffab11c2552c45587610b961caa871e2c9ad41db8226076a6ecc0451bb151b61a69542a89b0664a36538d835251321d0c3a12719234e0d988d282d30e0c0b4489b835e226a419c77910650e663c08398ac5b0f8c1f790e6ac57267c22989a6ac530a7414b895eac4f241c149890aac4b006c00e93d29def54ac10182111ded588e03f85f104515886a24823cac3f106c05f844aa7e7163402293f2a9bb1afca6e561d8b3a1b949ea561b8b5e16c43b256198116021c14646c38d861c9ab0bc54929c6110a79fc13709f106960d2855095e72bcc230845719b52bce582845315e53cd679a83f107ca491279acf3f07b23cd2b0ac18102f2058ab09d60f2c26115c2318cdeac27583c57a8455161958462fa8422ac1f118422f845315ed58362db83d2ac1701840c841db83b60c1ab04c06b041e54aab01c4571971580622b8c909e8302e422d843e9e6f582479b960307d6580279bd6091e823cc41f18f36ac13582cb0196092c01582e7a08f2eac13580c1fe9240ac03580492b560387e2580ab03c3dd07de43eab02c0df1bbd580e1fb83df24ed58061fe83e5248d3d067a08f5307ba3cf27a0c3ef07b23d02affc5030a8d2226444886cabef18a42c255f38a26105ca62855502ee05ec27d875725e557be05c845d0c2a110aaefc08b0485530629d94c0aba71e1c9b5557b8d2a1bbaabac12d2939054e0cc8152a93b06640aa5475832e51d271bc2af05722aaa6fac0411c6d346e73a8b6b1be9218632a82c4841b08341f38d1b10c208326adc0e11ab5458643484709d4f1294aba4e9781c2037c6fe4e898a7a14ec72dc6610905377e02093130385365e070957c9a37346c24a8d971b3e163c753804109123a247164d979a36365c10584951b3d36e669c814b1b71373e3b9951e9b2f081c6cb4d3b89c2574c69d4b6f8a0a2dba6c6c1af11364ddc4694d25875e45841714d1b87ba0836106853d0a7e3632106cd251a3600dc106858f0b863abcabd80e101be396ca4e866b1b9d3496aeb8d251c9537462e186449a4b575c6e88d2507f2387c24a8dde9cb714f429d80d901c2120ca4e4dd19cb615dc74b95df2bae3742aefc53d0a76194c32a949d22c2373a6e8c5c31d5e369474b858b00823744365820b2ae2070a72dce5b1b4a170c75795df1b9e57e4a4e8dd10082082c2c78e899d12070aaefce5b1bae016c0c6875d05860c140f581ef1b4a163c75380df2af906d640181b50fb20b1c2f495de979f2f842298bceaa430a340f64dcf8a7a14fc6e747c58f8a12baa76d56f03854ef607095969b9f37ec9de8dcea93b14f429f8ddb277a393a9f9c20b0385346e29e853f1a42)))) (q (q (ReplayFast.packedGroup 6 0x4c14a9c480fa1ca18c4b6882772cd607bc0518611043e08642e1859d0b3e17640e3828303aa075cb2d96cf2d9258343b886a52d9615b42c381bf0fb64bec08e82e301f6041c16182fd05b2203c18d88bd044e17c432056d188c6115455256cfa1ca18c413b81ef043e08642ce859f050607540eb960d03520684b0996cb0ada161c0df87db0fc64bec41e96cd01660b8c00c82d90636089c2f892b520f64c6c92c56cd91a601ec04682290be24a3ab65d17122fa0f7c78156c997fe0ae454f56c786b208fa3fec7fd0fba0702b62c19706a6238aa5fc10d297d5b0e2959416ad8358fcb328b92ad7f0744ad5c7e72b555af622a8fd4ad7700f4b5b95b4ad7300f404f96b78f520702b5ac3df23015aceae985e4ad63574c59d56ad80820702b54c3dd1f8d5a8612b967f84b609647de566ba7da59363a7936aac87590c155964cac8729b41588b18aa6f54acb3f8b93155a0a745fc53ed91da4fb45c9953715592f6e2b585690c6607d61e980c10511028e3a7936b01462f6c0fa96ad1ef636ac318828304365914b21966b07b25a8ab37c32b06f159ae2e196a927e942de07482e2a15b5abcaef4bdb97b6028c0fa96ad008e15bc3b187611b5618c485b859f042e5914b30966b2cde064414296a1215a0f64b455695855e0ac457650b79b56086c14190b700b618c42b585692d2a0f4c1f190acad5f0cac1714bb1978e0c345d856ad81461d3cb4bd36b11d9428e10881f9214507d605181f52d2d5a6e63d829716255a5e3a7936b2d2d5a6654c82b117cd5a5e4768dab04320a0c7bd47c189fe10da0fac0a317b615acb4d839d03ea086410f859f2d2a584c3188d472d2d07d60fa859f0b3a1d3c9ad952b0c6205ec1ce856b2d320a24aef832b2c26431c88d90eb213a3fec85e82eb0caa1f02b4cd52b0c620e742b596132d2907d63a7935b073a15acb1d952b0c62584cb4a90c71de2445cb459699116259ac84e81f507ee0cac5d8804b05d642eab4dc0a32d36086410f859f0ad65a546d582832d2f5a5c1f896a09b5736ac15782b105322ada96ed2dd23d218ec8f356ab80c607aa771c20f03f23b8ab4dc8ed01453dee7bd969aad53098497756a1ad4243d2856d0ad049e4412b44c0892d115a9eaef835d25fd5a96b5290f4a7b3590ca8b83dd27b25a961308f80ac873e0c1309104aa57590c158829905562a22476d52b11da0abc1588a8ead4744641308f84ad43093c855569f88f200ba779cef32d3e0fec1f68eeaad3f43ac1fa8ef09de73bcc88983f121dd58feb1f82af05320aac5ce50b7a16e44c2b1fd63f178e0a545d2569d80ce07a2859d127049e42cab4dd0b9049a3e3285bc24f216d5a6688c968b04c2577c7c2566d817a59b2b4bcef9049e3b927bdc261049e3deab4ad1192d1609841418d471f095a4e1568cbb08b6332ab45d119049e42c2b3bd677072559ee778968b21d559de6ca86d6a6e74dcc12790b721620ff47725661830659dc1445643ac862a5c1498abeac870a5c1548ba4896b019425a83d49b5736ac5758295157d58fe153829318bd54aeb1f88ed152d1ede31d92588c3b1edc30e5091a54a18ec95347b78c7e18f4848461da0f618ec83c40a397b6028c3a7861d2cbd1bfe16d85a28c3b54ac30e83410ad21d6cb3e8c330eea1bfc2e1859f042e01d49868aad180a0a840cd830d0d4a2fe41c990c10c6220b41e988d721860f6c36b46ff86821874a95967d18661dd41bd806b135626bc2c3861104362ab4150819b17f218c40ea8c1d180a14dc22b830d0d4a43448678393105e20a43db885f0dfe2282a95cb930e9e59ec619966118662e4c2f285cb219d18764d589af068254ac10f82190bb2167c61996092c8630541ce835906da0dac6168aad181630d459c877309961874a9d56099dce43041f890c6aa572e4c3a79609186659842f2952aac131d3c3ad8ef70b3a59e277bd6091ded5a460688f88ad1f3e140658ef0abf70054afd5681a1825a0477353d9a2624f64882568d90be2372b44c157016559feb3f829f056e2a72b43d33d076559fe54382a5170958eeb3f963b226159761ed90faa8f7067ca3d5373a26250c477c40a38e9e4dac3ad965d2cfa028c2ce968726e6085cb2d90e50c625a2403a93a32d1951ce26994da90b751cc42d568d8c7a446c87d86cd22265a3415c830d261a2a7ab46cc0d077a134460756898b3e43d4318911907b259148825373acba028c2cf968921ca08642cf863103ae4e8c31e8ef126e65a2e1ef90faad135a0c87a5687a1a218f48635685877a4ff4257887590ea2122b41cef907e24462b40c3df2185028eb3e965b0b8a028ab3fc63d0c76445ab3ec74f0eb61a4c2ec86eaacbb5994318967f056a3034b3d965d0b8e1794b3e567facca18c45c6967b2cba17942e2967d88aa445ab3dc74f0eb61a4cb3cc4db0dd959ceb398b8ca8af515c2a548df806a3baa051c0a322610bee46a88df101620c417d816b072559de1978093289159d61978242ace70ef45c75671833e5942b37c18925ce59b60458288acd705ec0ae9669a5fe0a22b33c3bd095d5366a6c8aaeaccb599415182b5170959965c5829f17e1598e0cf84cb28f51bfe2f680b901ae110422180810b4e182445788410fb21bfc20a56618622597e9b58c14a66b4f7c99a8832a8f71de4a3d8832acbb305c15a8b94acb7) (q (ReplayFast.packedGroup 6 0x5b5657496d3852a2af2b67cc1305422fdab63c32b047d5b06352956aab731dcc2a54293ab725b04b6382a705262adab63caa305362a72b60d5b9150e2a2414a8a8eab7356e415482b3053a2fc2adcd5b9055a0a5c5ce56bf85924caa0d1c36b03455af608184acad5359b4a2456a18e9e1d6c3755699aa022ab2b32d4d905565a62b2fd3610a8d595e9b0949caca72f9c1548b12ac830b641714f95ac823df41248f94ac83096412690a6ac7f0d6460556119d963f4c1fb8fbeac0f017422555d985320ac456055ab87b243ca2b2c45f0ac9560eac182b12b230a945fb5583957a0a64555554b881a1f52a8ac5130a9d513ea278442a8133f1c88b54038a0e0d4c99a53778a3e153a9b2cdab21c945f60ea821aa2f345f41ee9170a17f117c5fb863108aa306a7e3d60721d5084e7e38213040e3bc27f3c1990692500a7e3d117040a3d4a6f7cad1055a322a6ecc779281220ca5fcc7770a9515962e285648a4314842a94bdb82e6110a460cdab21ca22ee556964118292176b60963f2cca305414d8bf8904f552c03947918996114ca3d4565899615923a4c045268d1906261864c8c0f0b8c16783788acb1ddc85f854a89cf1a6c2d1443d88aa117c60d40118ae20042143c5ad078d028e13c88d28107013c0394011814659ac143856b002218c40418f991b565b1cb5040838c62020c3a78aad17f20a84b2f4011814659ac143856b0ad218cc008825b1f32096414185690436167c7e18fd507e24c0484c83d91f8d040608b83068023028cb358287010604042ec8c330b3e2ab460e84570ad615a4319827703de161c3ad8011042e4264273843d1b421f6c3ef87e70ffe4d9415e830d2c9e301221ec1ef1f8a10f47c944e7a2ae49e421ed5ab26090046051966b050e020c556845704ee07bc0d785870c22594c6ec81c10fb61f7c3ff933b057a1dd40089591043100462f880110c0d0f062f793248203028cb3582870782020c5568c1d08ae139c10d8569213215ac319827703de161c14181d5180a15946d087db0fbe1f7497d87e70ffe1e54b118101057a459421e917c8acb1d3c3ad8fc51fa63e8c1ee8fbf0b421bac7eb86cb1865139e10f966a8783020c5568c1d08ae07bc1e0443d861a169c2e643c18b0e15a49588fd52ca637bc84c87dd24f21e542d383dd0b9a49642d0965681071d3c9b58082877f117c555422587be3f1a080c56b0ad218cc84c827724ee588c8c68283260a4552041c0831b5618c415782b115c6096412d96bc81fb01140e14083a1ca18c4b668277010607bc2c38569213203f4112859f042e0efc01e8da10fb61f8c3f3883d0782040487286312da20ecc8a643c1a1ca18c4b6883b324810efe87286312da25b3413b843d07820efcb5f8f92887b439431896d11f89089607e8587043618ec87286312da209dc0f78283231a4ddc7e940fd8ad2020c872863121325b4403581ef0b0e184407e85c30b3a176410b965b0ee2190445d884b087a56ac87286312d9a09dc0808224887b474494386cd080d089687286312da2455a07ec08300d603f41d885a1044908a6aec87da844b439431896d10e9e18443ad86eb2cb61dc42e295150c82102441388c081fb020c2c380fd043504061e083bf03a103f687286312da25b3413b81ef0c22016c0ea82832c1a5b24113803d0382040407e87da820346648bc83dd230103f697d803d03821f8c3d6837f0a6e06bc469807f044a560cb5d82290256065405c856509ce03f40808790844f3f9cb548fc2810710f412d8f9904b236ac9808283043a167c7e183f11fa9004697d853711a608a4113801101060df437e844110ba1d2434f86a10fb110f621e858703de087c2cf8dd921ca18c4b688277086210dcb67959117b6025c28a9610ad9f07043f1883d0fb64becb1183b31f7d10f610f85c321ca18c4b6886110bb2596c3b886411182217c2cf843ca6ef36849bb9622ad9b303415c8aa4acd30ae46069669181d10f63d8965308620eec552840b08795ad67f38ed107d63f1a143d64d050d59f623087732bb959a61de95ee97b72f6cb6555918c620a0c0eb960d2d9522f621492548f631ec47aa485189f62b9a407d5910fbd001e2f88609115e22dc97d87e5000e0702143c56f014659ac14388511b56095c12d824900ea22f4318874f101e584c9e7c1a91b77147c2aa48519b5618c4124825b043e08642cf828303ae3c148bc960d2d69203e02387630ec248ac8c7808b050a220442847b1a4b20f7c93c4287813218443ad880f00d60a1c60a8aad0542066c5fc8631183a02e422b80d70f621ed442c889708860eec1de8c23021a12fc26184d32a7a30b2143c80f2cd6028c3ad90e50c6201d4b06964f050d22f60238089279e53aa143d0e50c625b4413b804700d602640f785870e9e5b24143821b0b86167c2ec965b0ee222f4b34830d236e4d940228dbaacd31a945518c0d01725774609864d0986134c60781032d0957760ce84cb0a964bb697680d6a6cb44f48e393058b5a577245ec17b034259a2143d6c9042e4b748728287050601d431896d104ee011c0f7856f0b0e1d8cb3e81bf2cb61f6c2e2830d25f649dc8c68c0d077a5b3460794eb03424d92407d66b101e305455682a103362fe43188c1d08ae087c10c85c30bb2071c0ea8c33180a1dd4352830d2ca230b49c68c230992) (ReplayFast.packedGroup 6 0x27241568914aa37188431181ab002206ec16885852c4a5c321a5c1ab0c4e1d3c9b5834b2e49458e55e82ad2de50d2e3a7936b06f2189ca8d862503560d2c28c8ab718ae116cab64519855a0c34559434ba2c606aa111c6210c46189c0d580110eb60a5c14a89232de62bbc48f85852dfe2b1c111972b14ed088e35287730a62188c310891f124616141c086270eae18441a5971315ae088c37e88a710360c9c097851915cd5cae0d58297052a189457180bb0ee6188c0088621123e248c2c28aef07021d6cb95973915ad5cee2e18646ae731dcc36c916b15ca2b9cb9bc4c702064c52af1c2c92bc65cd60c08304ae535c2424e546383060cfaa00d46302565ca4410826128015cce28a84f4ae6325144a393d2ae57141ca319729104209843e68fe6ae530d54a3192e1a5c2557ab92d72515820ab46305725852e0a5457647f9838e0b0c13f87f906414dee298937b2bfd54a63ad9705060a5b249e982c3127a2474a3685072a5145ae0a0916aa62b140c0969314ae471454aa4565f8a0e597ca9a570d805602cc7ca551b8bee08fa9eccccb055a2c321a5c34b258a2b5a113d3d904b2089a8d8c25b04b23dda8b5c5152699458e8b1825f049645aa8b1d163049e46c2854c24f21515466a8d9518adeb096c124901ea58b0d8c3ebc2d12589146628c8f3e8df31be43eb5665acca24cc1568a22accb0abc158891eaca7594c51382ad1269594e15782b112450c260dc81b703760c2245dd6652ca506ae0d588bb2e52176cb8081ab2ba622ec311862100225bd4b86564d90be20ba610c453077a5c8c2a545238b5e17820d5c1ab0a465934b6e45238e9e4f3c45d86230c4a0044b96875b0c423084b2681ab2d9e5cbcb928522ae47538ca1f452383565cac31286110a465c8ab97c4612cad5cb631186250eb61b6408684d12e1612fc9e9972180460f4a291d6f50a465c82b95cc0f154e0a845f9572983564d96b268292917759349b281ab11755c9e05d8453289d30862658c210db226a2ad3c6a52b4e5c0ab92c0110eb65b24b7f96f5133a4f4ab91cc0d1546115c5f88c0d181e5b8c5ff572197da0a8454f571f833a116c2a5571b86ca5c6ab7ac6230c4206ac00896f52e3e0a844c8571f8c4618840d580112dea4f4cb8ec2a113255c6e310875705a25c6aa49c2d12925044e1828303022607a2b89c13506c65c4ab8dd713067204f412056ddadba305ab8cc2a116555c5e23b84bcae2b05dc1cd57138c421d5c19d833d03760b44120802b27a55c460f68218ae1f060498156f78d0a1cd2b66c52b02cd5b260db81bb06055a662fb8d46acd7171436b565b8b5e17729b2c1ab0e9e18d49b59364abef1a5437650bf8c5a57da6dbc2a517dd14961528aa08a47067c85f41ab8c62189c0d58c1d0a6e00444d689b1272e59ac3a7875b155a02e49b5964f182a30141bd819b0db2308c081948b18660c34b2d8c2d035213642a985250a46144461a8b3918520d4c471812d1b6d596e556819b2d3242faa45c74f0eb61a04b3c50bf8ef20c34263854b217e225236cc4d10db11cfe05c83bd0e82110c25788590e7e522a9bbc74f26ed543622b944e9c6f5c2c2c241ab9c6e54340d5862b0c5e00443ad970f09ba551e3419546835706aca964f3f88f63cfa9b1d2e726c5543671b874f2a1a130c9bb550d9c6e59ac313862f0c620044308875b2da21774a8696cd2cb61714b2796c928e60f3cb7b8aa3154e0c341de91ceadef0ae405c944f181d51cea39909927195bbe0819666aa1b0e7471b50bf91ae5bdc337950c9c6f593485f8e37182559a60eb8068abdf1714b8154b7875e0eac4d18df7132942feb26862b0c5e00443a7875b2e1e42fc26184cb2cb61a0437650bf802218bc315964d2e1e18c413b90bf2cd61d3c3ad95ef0572067c5fc889510ee59a4b7794b709aa4e3c33086ecaddf0754b88566984ee593485f95ef033e2fe444a88d70eee59ac3ad965b0b8a5c0cb2796c8abdf593431896cd0eee1d6c551953b11222164af796ef2c9a18c455187772a76224442c9669002218bc3138277217e1774b2d85c509a24a923f4c7e9058d5c461668302ae031d3c3ad9700ae1f5bd415c970d933626742c24115897a12e408a83d2ae170ebc1d584b8ae1306ec1d7866b0b0952de5528a9f28762a9a4dad4b71163075445849b3936626d42c249a9934e26a42c2566b8c4e59aab83c4d30c995c161668304ae070c34b2457018d061baab7bc6ab02061d5c3ad8877101a5bdab7fc2cd28694d3e9a791f6984b308461784c51849308626584c918415bf622b96fb8172513ab7cd2eb097d5bde25682f908d20b0c33646d988ee4e3a36ac6d90e7e1b52b7ac90f12161612a6cd4d91865004600896d7002259343138292adbb2abc1508bfaad9f5b3c555568badba5a2ab79d6d5052e3172b78c4c9289d5bbe1dd83bd181e043426a84beaddb114c62b56eb861e5922b74c0c703215b9e0cc8a76ab4f23741de81032b4d595e2298aa48a8b595c2a256e5811e09028cbd2a524a60f7493950b3a32e42cab71c0bb289f040ca2756e18dfa0c8ab6fc52b086d526ea4d955eadbb092412d918ea89f0ef4355944ea32f092412d9196adb7479c8e383dd236d56660708ddea2ab56648aa56d98b9610228aad11703e24552accc2072b315b5e2eb86469f3308fc7bdcf991ef5))) (q (ReplayFast.packedGroup 6 0xe9c32c80e303621be2b28d2cb2ed24ea4ba5819f2806594422f80b115015e0e5b29781854a2d0abbfc7570eb60d84b9ac2c92e6a0ceabbeccd3054a318a3ebc7570fad5dee1a997798d4a0c34b3b575d825a04acbae4cc986ea38a2143c055050d1f5e1b98cc90fad5dde96b9775ad9202a405781daaec72b1c568d76315a15dce1528c38aee31db4b0b576f833a5dbab38c7752ce15dbe3b984612ca15d4e0cb94032cee1a94567550d945e0a844f24c45a9ae31141508c8d08ae32f2622d4d7188a319ca868c6e9b2b1dd41c98d952ea55db628f842c945728ac15089e0aed724bc49893d2aed31dd43b88aeaaecf24cc151891eaecb0a84621576385462aca3ebc3730fae09b2bb0d37727515d7e56182a316291f5e0dc95b70fae16126c6c2791b195d7656f949316115d66bac9757aeba2aeaba5d7572e955d66baf82a50542330ababd75905725d5abafcc59057231b2ba5d74b16195d7657282a316015d6e9d485d71f2a5d2426584c92eb60a84b968cc0aeb75cb4635574989961324b968afe9f2b4ea4ba48f9518ef31dc1508ccc9f2b13147ca82a12e5a3312ba4c75b126e2c3c49c84c527a61b6458153a9a5964ea4ba484cb2eb3332c1508c74ae930ae415284cb18b94ea69d484cb16194ea6265974aa5975d249658cd1054231ea965d2cb27515d26ba48b12aeaf0a9462e5755833e5b9aba9c6d72c922b2e3518acaaea3114c57d574f8a2a120c24e574dac062ba272ec46108a63972ba5cabd05462ba2ba4d2cb15d95d1e2f89324ae8b0b3433656f78eae1d3cb7b5743961e2c5c2838a82ae8302ec13f454582561512a49c36129255cfe7ff803d1ee55cf61d683a908615ce68f191bb07b2472aa4dc50729355cae1b982748c6709bc2fb8632a8e7024c7a74633a8e618cc2dc821aa8af515c2035729808a010482843938eea0e4ab8dcb63195a0d3466757138b6e0f5a7b1d22b0c7648a27a9cf530c7e18ec7aa4f539ea618f47b1570d8ee61dd466556778eea59dab7dc2792609018e0319320a57b11e425e5091a12218fc31e92bc83b7076ca924f4f8bee091279acf351e9e494c1ef9272adf31674b2d56ed8b3e596ab6ac5b7079d33262fb826c96d32da42818cc8ad830dd434393c6ad2f5c2cb7c56938cc65ca2b32c1b904dd594eb29966514c1594e2659652accb1314527565389922922ab6ca1913de28544e484c92e4d51ce3b187570ec21d3cb0d965b0ad618ca9b9c6a519294d965a18b5d2e4e2d3a962cc5d198232e405d92c4991b331465e944f19194c863b187570ec21d3c99052c59972513c6445199808e01e2782c089010e0642099c13303561d3c78286272d2d460654a84531521458e03083d29e0b04cc9b24bdb8d460ef45ed84ae9bdf17dc1204daba6e6092412d919923020fac7824cbb97c613145eb4af781260642099c133035632ec15782ad16261d6c3a7936b1b56593c568830d0c622bdc8b1862f28e62c041e784c9077a13648e54cbb8e9e4dac0d58cbb2d2a1d6c0998dab056218c457191630c5e0044b2d947308aa1714ab64cbba2c61d6c09981ab0e9e4dac6d5964f19a237bc5758dab0c6232ec05c862f0c221d6ca3984572de2330a8b1c011035604cc3a7936b2cca36acb2993970eb6593c318875722c60ab41578b1315a22bdc9ec830d0f220d3c1a18a81258a2b728b1c74f26d606ac8b182b115d204cc6d5863115c61164b4a80110c5e596c26585c5254a1344ab6cae5079e0ef493b51638e9e4dac0998aeb035636ac3188cbb01725a4c668875b2c9e37bc66580112cca1844265944f22c54c869d681eca2d7132c2628cf6a2c71d6c5138cc30db24e5a099c1331b7706a462dc74f1b75146631186250eb651ca099c6270e9e4dac0d580110ec61d5c3b0875b02665c9428c930d22c655b462d51638eb61d8c3ab8761052e0a544918c5badfe4c8228cc6210c46189c312874f26d606ac008916b22c655b462d82ad0a322ae448885852e362ad41a1879098b706ac3a7936b0c4e45acab686210c4600444e285852e3631243138c390d4a0dfc8b18ab70c4a315c22d80b90ee614c4308875b099654ec79f8891021a216445084430e020eec62d951b890213028b5c6270e9e4dac0d58011052e0a54b6a8ac70c4a2b8c30884cb2e4e5cb45724f95ae5a31ba79fcab718ae30e479f96ed18b9088e12d916e8267188431186270e9e4dac0d580110eb65c94111956d02665bfcb648584826706ac3a7936b0c4e5c94099862703561d3c9b5822322c60044313971303561d3c9b5956d0c42188c312875b1f2a14644e285850db245aca8d4f958022189cb8981ab0e9e4dacab686210c4618943ad8f950372161436c916b2a360ab45618a711576131ca01551b8ee62adc62b8c391686316462d80b906fe5cda7cac0110c4e5c4c0d587572a360cfc09e93bb29d63e521a5c07503da086a099c1ab0e9e4dac31397250446458c099834a9e7f5bec62c4133834206ac3a7936b0c4e55b43b985310c4a18442958131068204cc28c8ab718ae27146318c3918924d4c352956b02422244261971e826706ac313956d0ee614c431086230c4a00443ab861102660ab40cf839315862acc55a96c1105104ce55b8c57138a318c22d858523ca3cfc2808c5a826306849da816500ee01d40988133005e58960dd82dcaadb) (q (ReplayFast.packedGroup 6 0x18cc31287f900a629dc5748ab715da2b5c0cc94610a0e14c43b683810dfa208440c881b1132239445386c30a8d014e09983a72e56319c13a834106c209bc11086330c4a1fe42fb82452b5e1d3c9b586110eb60dec3b78053020a1bf417b8a7f157a2bd4a3085370176207c40d87fb114e09fc35281c7261a2b3a17bc02b2e561d5c17b84ff0a0e1404a648a7c85ef1d3c9b5972b2eaa1bf43b7837b0c4a188c13785f704ea0d04b3286110eb60bdcb6b864708661614b9697490b861454b7f8d9527121f1457986c526f5041656d8ad908a6041217bc6fd0ede14c4baa81758a922244449889d2ad6230c41887270d8a20ca082c6110eb629d456d8ad9156a513405d8891113a1fdc418827f1066071c186930d1589014e3b7837b18ee2a0c57c8ac12e862b7c298975528c204ac05d86fd1042207c40c881b11321f340ba87fb11ca229c2a3815301b609fc39385ab05ee129c0298651020a1ab23fcc74f26d618443ad8a850f962c445778ac315f62b840cc812b0a620dec05d8851105220cc1868ad5261a1fe4a1a48518c221d6c3fb88190f3609fc19081c705e24c3456a4633874e04cc13785f704ea0d84122802b28e656bc110834118ce5cacb32874f26d61d5c965974b2ed229ecbaa8c8b0dfa18cc6478a7318e62b9c5758a77064e140c42888210c7a521a319c3a70c6604ca539ca73195242fa539c74f26d61d6cb7f86d90a3229ccbac86a5061a170c263967699530ed42184c8f8a2a13ea645cc8b15b932364a782a1128d319e1ba827498a73e8c0658f0e95f32be463382a119791f2e3e58b16988f01540e94a2d999e0a8463c4a29991e0a8462349e3ab5e09ba4efca290542278c4ef946f18a528a65148a2d28de32c2645d2d515ad2146a30881911ca557c27f850510a131166228a77069a2b5a643d2e128c1146628c976294f3321c65443a794f20e9c3234c87989202dcb788ca6990b24c44ea82a1143d31fe05c80b718c9310664482a1188131de63b8b0e98e313ec6384c7395ce04b453b4c45868e0d4c53a4c3faefa0a8463e4c3ba3ce1b248f54b5fa3c64aa436592a496970d8419e4b3f914255ac37d8caa959b14045b04ac9833e152a53cc3a702661d3c9b58a7894f75d7c5774a798eb65ddc539c21f0436016c99045198a320ae4bb24a2b86821ce21a5c34b043d202e5b382a116951f5e97685488f9731fc1508cd48e7f1d5cb608cc927a51c663e580d68df31dcc35184c71bfd19061518a708a8b3c641ef91c28a335dcc64543a782661d3c1d384ad86d24faa1d3c1330b5e02643ab875b074e175c31084ad261a5bfc08596c9286a5dfc10b93d32e1256dc1d683a904da0d041b983752776048c08e842d09fa130c0c981a909fe1464a8685450542253c50d8dcf143d151631289cb13aa5cc44e084570a8914663ad96c927a65dac49c89050ee654a2256cdbb074e04cc3ab975b101604cc2d783a70bae12b428c86410c4a1be4b96861114561844ab687d726ca2d7a37cc3a70bae12b428c86410df21da43128611032a1c646448c39190a3084b968c868e3316bc1d385d7095a146432086f90c4a170c308837f0d4a1cfc05b972d079e1c64515d60325891c663b480990a621184a9d85072bba2254448806b11ae228436887190f6210ac956473f8c4a1844b968f3e8df318943088ccf18c632fc3b9819d18425cb466346418c4a1844a6b94f91f2a5cb46464519874e04cc3ab880b0e9e4f3c2d783a70bae12b428c82a10266170c04c86f90c821f5c515975b0e7d190615089bd0c822752515cb3f0c822d1a39fc775033618943ab861106a65de462089bb1876597c6e7887902de04a461f840b09fa26f49e984530e7e120461e46f9988e31e4320c6a5061a5dba28cc2a10c4a04cc04c87570e9e184451589e50fae4f4c5a596c118fe1be428c81a90c82311237cc3530ede0a84633845729ae066c308875b1f2a31dc62285072ee2547c08683bb2a3631ca256c3a70bae04cc2d787570e9e12b45768ab7123e248c3eb93d314ee5b0457793cf0ed2189457180bb0c221d6cba48ae90332114c61085072ee22b941dd94be895b0e9c2eb81330b5e1d5c25686f910170dd434c93c68df3175c099874f279e1be23e2c77514f229ccad38a7a8df318942e180992e921f1440580b114fe29e437c8a72901718943ab819706a65d4c186891712322b2456793d308a6141c6e78545159a524c56247c596222b5457d86f988a61a941869670895b0dec312813301321d5c3a7893915822be449b8ad30fae14dc05d93d315065b040cb975d162e1dbc1a984ad0a3206a4581864d0d560ef408184c30f8912b65878f952cbd0e9e099875b25ae5dd409996f90aca16bc2ee8cc92596170c30883a70df2202cbbe84ad1b765d2a9bbc3612c8112b63b485652f0614c4a9d8891095a322c352956b195e2b461b082e6895b1da41528c3906fe1a94256480b85720a840cd8c4318fa5dec5a446f989865d821d3d2cb0b861844bb483a715d62b1c5778a7706fe1a946dd92cb275212b4ba5456586e60b9a256c45f0a620664a268565112a224446b83c391421c6436843a78b5e177496585c302661844baf8ad10d4a0c34b2883a709864dda1d3c30d0d4a0decbb485872e061e5c46e88d509a621ec40597570a6a040c25684af078654e417c956b1142) (ReplayFast.packedGroup 6 0xf4aa73c6bb097d0cc619894e6ae2f189c983971705155cb62b9856b0bc555ce2cc9572ae43189c465571f803e02f40f59306ae370ef466e4b6d877a2db2333c6b70eca199c26047fd84b21ff2b8bc0bd04855c369d185b322c6019c98347fd8ffa0af232fc5b503d5197632f865d0ec95c163c18798adff1ac43578584ade313fc2aa56db82165b060d48120ad7737fc08056a38d6a593ab4ec7890c9559c63bb819d08ca152ab34c6b3097d2e96b1c8ba5152e0a845e35667ac361772b28d4870bc915162a291d2ac7358e415c82a3151158e65ce82a5151d57d6a50828f0c625b522a9c78509ba154aad3d567005e4f9402d828eaadb2f2454c82b917cd450e0f88203228554fe0db8290aa5301d4b34551b86e6059aa86c3ad075210d2653cca720f153e603a94d78afe1604aae802ea99b0eb41d4842ca9274ea42245487843216d42ee41a589b20692a39cb13055a30ca0d2c5270349514e60b969519a1511e2bc9720a87f1a8c2649666a85b15d48b14e5b8942396c24c541980f2015c02e844ea78f1854b7e53a987aa0184979539580ba01e29bdc6990a521cea9bbc3750e754dce2e885d726b908361068008a6cb06a4a9f4bb18b36365a07cc0cb04b22ec403940f381f2001407952ed8b661782970c2051b414b16aa1817b260d4aa62f7825b263949de1a38b1ea39f0da49c04ca7a09a0f7482d45b7875616da5aecb5d194e0d3465f514196422f2c1a68bb48d5b1ab4b8d50d999f634242828b7896472f645f28505164537d68db83f323cd207eb6d881f237e0f648e74cb58b3237d2118c231196931ce2fb8c7296b3166c5ac4f958d6e5c5a79fc7712e193aee35c97049c6f187ca1f4da18b2a3682714c6b92dfd1b6635b86d882031afc0804dff8b7e5a72272c53309c937bea6994cc9bd7534ca2945b78b6e16126e7d447265936ee3b985468403080410590a0995745048fe81f7219931c62d7859f0bc109466388cab1faa094488c4d959b2a49041f392569b2b0fcc1ed9276999f48d41f7920c999b0174b064cc987b60fcc1f69276998f0f641f7921c997b016c5a64cbb812a13cc0a14cb5827a2d2a658c043008a3fea656c375278d32ae638918e995304b40958bb6989b3134647c30b0622327a645ccc1099233323fac22b169517ce2f987f511a531fea6d8ada98e716e486c4c7198e2094ca164c719f0a09548584c6997162e541868b8691a323449ca962298ab478c78883fd23ed3136666830f1911312e5e28baf061a2f8a620c19f03322c825e7cbcf08aa117c5e64c3f869e30523eac0550fa930de0dc826c97631e840de4b7d86220c3c5ff4b618b1e4b0a5adc98d12da0c344bb4b598b2616348984b578b1e16542cd926a969b16e40f44b4784a623825a2c8b91683194c33d4b3f8eae1d3c39b8e290d0e4f4a57ccbb117cd2b6e65d84c909962f4a1fbc3f71e523c6c1f78f2087ef2b641fe83f724152b6690883f124512b561418dee958b4b9c0924a7984ce506253ac07f04a2563a3d4c7a9037929ce0208eda945b16540e14a2985ba1ccc17149df8b264d9a453c7570e9e1a64b1c4851ad46096c7ea82592d451a5e34b85a290473dec0d5481fadb6206e1f783e32365202e7dd826721c10d3e1a78b3906862d6a3fdc75b0b6e0454b6a47f98d464dca3e5c68f0dd50d3e1a7834518151f16b6495f48d870944b5d44ab8d4612aa356c6ad068e0d4c5ac46ad996a0d145be464d81da1272319c22b06c209b22d5d44d10465182253d37705cd0e9e1b082d8864701dc10f427f8db2134471b4175988a2bba082c7630ec217dc1229473011e0642031cc3f05725df2029c3a702661d8c3b0874f04ea09bc1b085f7048a51cc0478053035206440858063043204643264053874e04cc13785f704ea0d84122808f0056007ca3995af04420d04633972b2cca1d3c9b586110eb6014c0828175094e18d431285ab0ed218cc1be86fd06462d8c63f8c5d1972518429b881f10361fec453827f0d4a071c9868c4086471da43a7936b0eae14c419188910d5a13fc283850109f62d82356c19d0ca3132c2a343238dfa1da4308875b103255aca3083230d4a0b0ca1a8b4e8c671da431286230e9e4dac308875b194e2d5c6568c490a6e02e422d81950a0e0e042a4961711220eec3fb827f038e4c3410d8c810bae1a9453c8585167e0434a8d44a7ae965e0c2838ebb28c204ac41088990f9a5134068949c82eb1d3c9b58133048e1d5c308837b0542066c15c876f094e18942d58175168e313c63294610dfa14dc40c881b1052239445383930d8a1c9c27f850518e105d60cd802b0eae1844319865108c205d2328c4ff0a0e1404a648b4482eb1bf4298876f02e918ce312876f03361d8c3b086110eb62d0462585070172116c2a49771113a0eec4188833061a30dc08596ff03224f4c2eb821f023612fc1de8c4c8b57091c63b880b0bce277ca2644a785720a84ba589db13ae2d24628946f28c204ac283944d05ef208406887cd293904163a7936b0ec618443ad87cb145a1dcc0ce81052efa318c31280b7197e5834265971f1842224466387f7102e536c13f811b1bd504163b9874f26d61d6c15082b918fa2d3462a8625025631a426587912e3e0c344488a29103250d4161832080a70e9c099826f044209d41b0834118ce5cac3a7936b0c22))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc6e68e2a80c3371c20b847b1a56103c3ce83cd1d4a16cc030447b8a6a14c46da43cd9b8e105c70b83fb079a122c6d143cd9b8e105c29a8531148e385c207879d079a01861ea806108f50f361d7862d0b660f349798d2f017e0124a284e179b8e105c70b4e2b9c5638bc1f88d289c570fec1f68d1e88f711ec9794e179b8e14546a94dc79a5614cc29a85311b8e385c6748e331c5612f43a68b0508c6192467d4e339c2e34ac6e38e329c5714cc2988e2a9c7712ec25c81890eb6113a719c5330a6214d4674875b271d38ae29a810d19d138860d495529b8f371c70bcd2b1c23147cba44e059a56103c75283ed1c69371e69585370a6614d42988ce919b6371c1e58e0502f602fc2238e111c2e10c4023935e9c2f14c42998a530a6a33a41d7969e9c2314c42998a530a6a33a41d7969f0a6614c429a8ce900924d7a702c5370a6614c466d8e0525e614d46748dc70792294c1d7879d083211dc2c24e058a6614c429a8ce914a614dc66d83af0f3a11dc85f4dc78a6214cc29b8cdb0a6a33a41d78d2b1b8e113c3ad94da9b8f14c42998a530a6e336c29a8ce91a561e740c494e7097e1d6c35b8449083216126dac4490c4a2bfc2318cf09b47112422587572951354e27a84f70eae52e26a7c1412879351628d84f49a57134429a853109b234ac29b8cd70a6633a43ce847b25e611240618aff07aa118c2d98cf10a2a52f4321447b8a6a14c4523853719ae14cc6748a490eae42fc23d97328e171c2c38785849a8718949794d2b8a6e14d42688d2b082e14c426c8cd69a6739641ec8e349a57134429a85330a6234ca687c7e51b4122b6b2d85dd0b66113a444c3f11a5d221e2d886b70b0921963be8648881f34ac444888710ca103c1f788ad1a8635141f78d0f0c72162c2978d871b4621041fe871f115e347c70b934b008e057c12380b30236046478248ad9a56353c4438865081e0fbc31c858b0a6e14c41fe8d1f1b8e381436582110b9a354c4564d7b81b255f26a9c8672ead34ae4448491110d2226443888910ca354c2438e930ca634ac43488c51bd238426a9c8650b16103c31c871d0a12222c44688b3119a4d52444cd4f110e219420783ef0c72162c71988890e3a38ac6d18e2107fa354c68f4d4f9a9e221c432840f07de0f8c70e8e55111235ea6a7c88707de0f8c2488e1c910f219420783ef110e38ec6da8d4f11120fe47484e3b87f238ba6dac887081e21941fc8e91084a36d47344d4f87f23a8a443c3f907de38bc4438d4f1c7610ac7514e3b90ca103c1f78e2f0c72162c38e8da3084e39a2443c865081e0fbc71786390a6e14c42458ea30a12221c4319756881f103c1f78e3a9b830f8c70e4d8387fa347a6a9c5330a6a14c425895e9082e34ce26c8ce890ab222c285440f87f2219429985311d52103c6a988551a6639bc2128eb1090e360c74c814b2ee234aa42ac3f91d522154432440f87f23aa4432840f10ab21544378d2b090e3a62207c42b1d62109c73783f91d52219429b8533081e158c2438d831d3237046ad4e3f8f0a153a70dc8711199384e13b95a09b8f01742d284d107a91e761da879c9b8321a44628de91c2536d66c3885510de34aa6d1c5ef1b0e4bd43024d9d9b0e5d7c2844d7b890e39326b6c265115535162148e208f3b1e744324d338a6e14cc6994d2b8a6614d4329846c8f3b15a43ce8d2b07e20fbc1f683d91a5e3a9472c8dcd09623a5429a86530a6611b443987c31afe010cae44d2b8f3a15a471a83e307fa0fe470e8d1f1c7e38ba3cec79d1c7636746a287db0fc61f7c42088672676361c710975b1a86096c6b684630c161c746954d6d8a6e14c431e84669a8b38ec6ce825b113635b2444c5330a6a194c284888908d9142629985310a1134ae2148e329a4f003c04e4d13811a00ba688c08b005d1e762c383f107da0f646e08d131a5239446da9645008a368c748934700ba20d441f88410fca361c3ce8e691c36111c6bd8d110ae215bc29795d51136353c1238047011a2204a934d138a6614c46a28d17008a368c6938d13263620ec44584850a1234aa6d1c5330a6a371a6a2ce5f1a8a368a6e3c6531b8e0eca6a2c0451c8a3514730c2671b3539162998531076620d441d88411116361c72284291caa142638e85089cbf15a471fc4d11b9937062c385690a6614d472f8dc11a623aa46e6804509623a6432993471b8f4ee42364d878a6e14cc2f7840e9aaf082cb184d3381021042432cd8710ca38fc02183f107de0fb41ec8d331d723aac73085b31b9a12c474f976310de20ec9a3859b1b8d21966c388651a660fec75585330a6239cc24384911d66355a432cd8710ca355cbb58eab1ce73af429b8533084e121c7398e9f0bde103cbb9d2f72ec55dae4328d571b0e012475e85370a660f8473084271ce617bc20788570fca4e540f78dc72ed31654b1848659b0e5da4432976a9d673acc74f814b2ec65dc6444850aaed73af4badc5370a625d6abb4c5330a6221bc44597631d3e122c75997658296142abb1c5330a6a0384237576188225d7e4208884aebb1e242a7575b8c7a5d5e0688466858b196416244158bde10526e2c59b1b895d5626a96688be71ddc2a441b3836617ca6ecc19f1bb15d4e3139560ae63019cb98574983521542ba1c5d50b9e16122aac7890c4a15540bd844ea59b4b340f657318b7e) (ReplayFast.packedGroup 6 0x4e66268938ea287141c0cc9398a147025421141fda286428c0fe4ccd8c4a3332b74c36104e92c065498bc305722c02a6cc2ad1789528ea018a6c998725cc48382a112cd2f5678296e887af5344080971307ae0a3c2dd94a29603330c5ea82b3160122ee45d94d8ad235a448894cd3962a0acc66956e38e9a4d6ab60cb0d2d770acc665569f85520ab45e4569595da2a641538aaeacd741d40688f72990f1db42838c86ac9b1a4c2d15501955a5404616539b808e10da222d64d08894c0e54082a116911fc6ae887f111a54af628d9302a4d7147c24c4b598d664af25abc75b0e9e1bc2345cb5716b243d42c490f28cff19fc345858486df0dbc9cd47b7a4d618fc3db526ba4ae18f49355659a24a1b2c8945623ac3253aaa39c41925e5514eab69453056e0ad4576545396260acc66852d3a8a651ccb4a96589ec74b4c7b155bda36e03447cf4d11837201741d580471a21527e1d0803f293d4d1612f9344ab731acc25e55b581a256d2a27c57b289d568e47395a3053a0a6c57555a3957e0acc62f558f86d2553275dc3ab036e16fc75d92e483fb450c84b81fd219d192e3be864aab0b5d3c2505143840e450aaa9d0cf0d92434aa9fc62700a5549e547830d151554565e2830d175d53b613a808b04d9036e06d95969d773aec2c254e381a2096401e80812b1d53160d39494a97b043435984d509794ffe05c84c527fe538cb3854bb833a56e2a5cc4d92e9152a61bf86a51149523608596aaa8fb0d0412b825ca8bb069c97e54518e220cfaa27c22f261150f62ea96fea85f15d42b685dca817075414754058d6a4c329dcc6a3099259aa9aac12b069a05522f9c1990a0617cc43f84e8a6974d2c54d82b917954d2e15a82b715dd001e129859503e209e431e80069d7b09e4b114eb98e6610d2759d48d28753ac629e947c9d5715d42b685e29d530dd41364ea381625caa17bc507289a04ac17b946c9d3f0d649f54e9988ea5c8a74ac66505b11aa63c486488d4f206428386fd025651841a6956b2abe4cc4a9a86a70d524c5a749c65301c25612748c13b08fa13da196c32d05b11c8e33986010e453a060c0833a89d7152443f84ea9ce71e1c9f54e6f8ee65cda734c78b27d5397e1b483969cb30d641cb4af7847a023c57b4e2f8b2a38ba162c0e3058939562c781be9ca3176c3234e4da422482c1f192089c8b115430a944e9c77174c2ec85849c67166c2c791be9c5f00f413395bc9c5715cc2b585dc9c3b06e4a9f4e17ad765372708c3890f12189c3b24e058bb657826f7c2cb0601371e9e986449b83165475a8da0839b072c3ed800d0fce07326dac7830c91368e37294049b07187cb714d138a7214fcb094ced8c92584a675d5a301e91f560d887d499af335c29c853f2c263a0266dc53d0a7e103a66bc7610ea219225bcc59929da2d02444c0e10d23194c2394681827603ba114c229038115466ff80c52e6114be2838199271111ee34886810b0904560cc940a80c3018426c8114881f16cc1e743cd8aa205dc247840e80c301841e684972e920452207c4f90e96153a09fc13f081d10860238d12822b14d429885370842335c08a84d10799045629884210a6e14bc51d8a390a6a335c2998cdb00c2125424b8475076e04546f786bb030253a21e6c4211c5611ecb2283cc8f3b50bc393452f80c216742d0856908421e7484c888889032de42318a7e88431204210852f0e9e105c57ed2f314a705ec0c4812089031084297806109265312210c4810841291e10b85e48a23136470844218a6214cc2978ced148e14445298a550a6a33a4360874f0e9a018408694db271e0f241e5848f08f209fc090812308f65cb40bd807725e6108401744818a5e14cc29a8789090233ac2318afc890314bc3c48ced0d821d340308d83099a12041e6847b07921772240c4cd091e125c24084bc9b07134c2884ced8a5e33b429785330a6233f43c18cfb08c62c12676cced1aa7134c08696c099db14cc29a853119d21e146764d2b8e4e51741c94a478a6614c429a84d119d114be03086890a5e1454523452f948e34ac9e780610a6614bc2988a5514a6123424b84931c760f2423d8511217e16146a987550ebe1acc98596669aa712f40c4818b25e617e43b24a478a62354c9e78533148d354e695841708ea354a699c417297534ae69593cf0a6214d42998ce900c2105c6a9848f0859201e40395589a574f3c29a85310a6614546744cd9882e10b2578c5b31b99291e5828463261633ea444ca47111238d2523c3ef1b051e7669983ef1b811ade330938e8a2301842d0859d08f711ec71783f91c6911ee1f783ed1d4901866958dc700c254546958dc700c211ec3a6851129d212060bc855088f734ac0308dc70a6e14d423d85110a9e1e2466c846315e111ee03095f31b8d103e09d802e80c3371c695879d0a6e14d4298806119ae28e451d840f0a2a11d435d81158e1604542c2841d09e9103e69585310a6e0184207853529b6335a08ac4810229103e298853700c228e429a8cd71a56103c23d8a47022b1adc08a440f9b8e34ac20786bb0b663a9470283fb1a5e012428a94e9030237ba523c5310a6e018451d8a390a6a335c6e3879d0e16161423d841d2e6511ee23a8dc680c3385c6e3847500c10f361e68e2f07b239421e6c3e107da3872030cdc71a56105c23d80611c0a)) (q (ReplayFast.packedGroup 6 0x310662085291465310649184ff044a189c513851f143e4df444987c9033a0ac4620899c9967043425d4be58d665c2a514c3ab075e1a9435189ef1bee2862112c225299925de16482de844b14ac27f8a21142a248c514948f143e116c0ce894f044a1e64a338767146632cc2a442a9875e132c2628a2f297a2862112c94f144228544918a29291e287c22d819d017200ac1d4801d07560eb41d7899d0166026c1549561145e1dccaee854911261f247f38a031a9e286caba825f044a3f0a154c923055225da514cbe51451349e1d483af09b212625f2c3a9075a5db2514ca2712460ac44ce8bdd12ee288450a845d143e06745f2894f145228cca268cb391261f24620c50707520eb462084309453289c3bb819d056226745108a1508ba02e42bf802d07520eb4216843109fe146c04c8a1b0fae04b4035940d06824e7c514821903aa0b62620c09926aa18cc5014be5944e0ac4751899c8aa706a42a94bdd944e0adc4914bd9869a557a5dcc3ad075e1c1c6a24bb78a3a1942510c63114412c8e50186fb1a9e286a3a0c3bd287613143a04a2187560eb4062845092d725ac159829b122925ae48482a112d522fe05884348de718942244651826e534a2ddc923133a0a5c4e445878b0e243c14a89148b0f0ab4b8e43d7818a1cf217bc5690aea173c6e3411786d239a2018c05d2bae5ba41c482f7199a1bfc01885bb022e1e0c3b285872c1a05ecbbd411787ae5ba42dd811705ee333432880310dfe0e24aeb805d00f2011c379817b034e06a40d0811b260e4b942c3932b0eca1df445f8a2106f20972510c32b04b922fe1108b95150e2e2c5c88b19172e132c23083530b5643741958b888b7716ecb9b90990fdf4b94a6846f3add25c8c37f4551ad5e0b9a1ebc1172dd20bdc66680310dfe575c02e806b0aa25344b0683d3016a060c0bd80790ae616ec02397170de622fcaa187ef07ae31a412c8b232a2a59f4a9347ef94422e2c5cb8b95171a1fbc5c84a2184ae09645918a2129b22a52591d69f15312886b3e8a910f222a3a45fc7892e0d1fbe265879128060d040b08b188aa35ba497280312e621bfcb5f94ca822f5ba437f8ebb05ee3334b98815b0fde0e24aeb92e52e6e00c42c387650f060eec0358e110ece1e2c2a881170efa22fca6582032d2a2884a8c8ab115462aac5378b098996500a510c1a12a051fbe17b8ccd2dd20e24aeb8ebb25ca5cdc01885870eca1e0c9e293c305ee333475d9731278a5ba41c495d725ca5cdc01885870eca1e0ca6587671c221bfc328811702b6071c1dd806b2ac622fc3e087ee917f0aa41598c172eea304a3f7c5c300d65a5445f8aa31556132c18893df0fde085245fc25d06560c122c3d2e52e6e333432885fb199a19442c386fe8ca34ce42a8828c8b0f4b9408b8a2104860cd418244eb965e0acc537415b808e4e52018c0312dd20bdcb82805d0c8e4f0c9cd8078806313acb7482f71d7615449fc822125ca5cdcb988ccd28661bfcb8282470c6a0e2402e80790062011c024827525e6519c32385c327aa16742c3881709e2056a2c3c58708160d0427f811702364cac25e82c309da194445f8203038a366c7cf87e32b7a409c8e087ad1a4e391a45fc8bf0f2e0fb486048bf8b0e22fc87790f725de1b340688adf162e2c2437e942929565b8245fd347107e1f0c3d783ed2d223e247ff809d001e03d2328c5870ca222fc88d8ffb21d64464863931b0d9a20ec41c88b9267619e458fc5630c1122fe101884f9b3646da328c7970406444a275c2f7199a192417b877d0f125ba475d855127f2088437f92e5022e5cdc666943300ba01e402384d129d212f42348275068213ac5dc8be517b21bf409783271042213c2749341164513ae02e96e905ee3334ab38ebb0aa21bfc972973727f201e402385bf04ea045c268822f04fe53a411094332e625c141dd8647068201243be878b0ece01ac2e1859d25e6128420584ff0a56310417182c30ca22a645de8beb17ba32cc230812f09d5194632884cb2989194645f88910ca122fe40c887d2dc22c7c45f8bb6a98b2a6c0ce846128ad4f1632382f69d770bdcb7494d12c8a191a512d46129f65b1237fd4a129a257a217bc2f70dfe16cc6e696e92c8a53449e293f725da28842b596bf0485288600b939485ef5ba437f964527ee53449e285b31b9a179499582cb1a220b0cb5f8221048e09d4b958c6706820da426a94bd2db611a451082f7269628945468a6d152a321e22f85aa944b0ae45da8b21178a11842d542f7930a260454b8bbb17c22c9417b8be894434fdc1108c8719a65b049fb822114420acc5408add0a0e1bf409594611042213ca0a84e9160d28865758a21144a32bc5b282f7a8de0bda643c2b5056e4d2c56b8a7715d2321c31e85aa8dff5ba402e978329a24fdc2df92e5291a5cdca1a8079008e0124a6293ed045e3aec37f8274a98b5ba4bc194d129424b9426894c4af075ba402e95e92e6258340bd972389a25c8abbec51f09415dee08684d50241056e00c801702b6050abbbc2b917895836a68960d051d5dd60ce84612e251a4e34986eeadd35ba4bb8d5372ed7558c14956e980ba01e402396e900ba01e402380492ebf09bcbadd5af08615d5e5d182a117895d3eb3f825cae6f16ec35f8dccae6719bc173485b90b638dab91c10d02415c4e26585cb28ad) (q (ReplayFast.packedGroup 6 0x7bc15389c881fb166c07e41b59392091c015857d075e15840da8013062a09044088803058a44741249192836b15840da82c3139223f41578295039a073c2c182c7042e28ba2c1c561075e4474162880510260c5a0e6c3ab075e073488e8a2721fd07362cd8045039a03f20e7c3af213e456c2cd82c5039e03f22b0c9c905d20bac2c18013055a158448445839392091c015857d25b6090484f8249226d158617581b5139223f41d782af0ac2085c84f915b1762403a2b0c3ab14320b1e4e48247005615f41d7859b049203f43ed87dd10061e542b092b7232a038c32c82c68ac32724123802b0afa0eac1d783dd0b9a49f48bf856101c60b1e121831b058d06d64e4824711fa0094015839f075215dc1d583af248a497487780e30cb228ac51982e905d6453c2c181ed042e004c9318249055e169c2c791750b9a06d44544a33875228ac87783af24ba0eac92282c3139223f4162880525e21e5440980ff062a453c517821724c6169c2c782af0b9928be4c693e112d928ae1d4820321dd0a9e9f182a700250c0e35a8302944f289c1624a2987520eac99f4a27900a4bc407f49ef968a22ca4e4c9c913de287e1d593269437465c1ec83ef2501286687f83dd224927be4e489b513920eac4f74a1586fe0dec1894955868225524e4c3a921de5ca482889c907520ebc92e80e11bc527261d489c8942306bc2ca85ef2a5e0712501c59b2b1527d61d4849893df43fc1ec91129393165493249b58b3601149a382032ad12676ae982a892ab0e34aa682a8929f0ae41528013132523fe01b88fe924717bc12d88ff8b2a3ad40e048fd87520eac79a47b58eda597a1e0c25b07811a9e164830306021d5474046198d6a38122ddc59b0381101e3aa874b0dd903fe2d68c4680db06743bc84610a96225c3da889511ae2884313956100da03fc20393f10b865c0c52085bb0172026406b45bb98ce29aa203ca2107560ebc3a6877d14861d0452885bb09820464b8540ff80da189c510819d0ef2152c44b87b50c32035c04c80ff0b8619143a6877d2c9e27fa07fc7790a962254425840707520eb421a83ab075e03fc6fb852913fd18663138a21016a02e4a0589f081ff03fc6338a5081ff0ef46338a4280db01ac3139561144206743bc854b1122206444a88d700de01b42dd877d17724fc42e186a709d206743bc854b112a235c1cf83ab075e27f44f888fd13ea23fc07f948913e503fe0ce854b1122216444a88d710ee212c1de8bdb287e555425580ff1e82100430c861b0b2e11acaa548ff8ef21a743aa86d10cde32b2353c77d27e2170c313956114421de41c583ab075e5c0c5208741149e04342608ea91772296c110822b142204bc380832706824f0429694808b77189cab08a210ef20eac1d78a4314d613a44ff87412e0629442e1810d0d4e1912274c1d5043112a6a5a879885530aa41558a3285530aa44a780132e7a02c42dd42a98552144450f42a989d212a451787691452004c4e48381075a0ebc29881990a0e0aa42a3889111322294ab58b2289d3004c4e483ab075a184430f8449142912a64919365143e1db4283895514361bec154812d11fe28640cc8531002627241c08547262a2244081887d13de13a426d86b5261a12a49f188a11c0a185c51349238026272405b892292ab1454a698177030255e248ec3ab075a1bca45fc0990861149e48e832b072d0aae1d483ad0a5210b2009c013117e149c155440d81663dea155c2ab0f16189c015857d095a3a7c206954285570aaca8389592b1e0ac44a1440d82f61032293c527002524b604c93548a4f563c293491d834e042cb718304920b0eac1d785310a6a14dc51d8a3509a632ca353c74d0981149e0a2802b003a02ccb9e437193ee37dc52442ab855624c435383710a4e24121b8c02b003a0514059890f27020d64015857d06e11a9e15591cf12610aae155972112690dc61218f7a86bf1bec13087288557541c48281991442249c27f877708b2152444988c3055624e43c387f3121e0dc448e835f06824faa1afc3af075a353c49694ff127a0d7c73943718eee13fc1a483710a5224f21b8c6032abd0aae3bb84ff2a0e24140cc8a21124e11642a488990c2a14dc1d583af12aa24741be82ab121e0dc445286a50d4624646fb892886e30eb41d786f50dfa1c0449e892d0f020dc4b8a84fc8557255448e837d0eee13fca8389050332288449384590a92224c46187c91132224430a853704ee0e7c1558909136a246435386a5127a229428d8701125925563bb84ff2a0e24140cc8a21124e11642a488990c2a14dca32890f12aa0aac48489b5295224624aac3af075a353c49686fb073224f245fc0132a0e22fa47fc4cf17c922fe009802b003a5434ac780b28fe71e1c25645f38e960e6a206c24305190896a37944c82a30544282850714a905464ab850112a9004e1128757188222fc4a789230c4e2f74308874f0026349c50f4013875e0eb427a8a1b025a06545138a21142a117405c87770a061524b0b88930f92543404c87d700a2004ca4e8a2b1465004e51387770a0606545108a1508ba02e43eb812d0a92224c3e48151006a224442c941f081a0ac44ce88ff04ee0e7c37d85f326aa280c070822b00261f8c3f9955911a642d245fc3ad044a31043138a2712460ac44ce83a9117d3106620852b129d) (ReplayFast.packedGroup 6 0xebc328881102a106ce1d483af237a47bc8198bb1219905ce5108561149e2904229854b112a22444258877103250ec27489fc82df067c2b083a9075605bc1869779103651ea0b7c2470eda15840b985471122225440c816f13e617340ea94a70b06281a0b9c3ad075e13fc283865102a2252427a87552c9d05be43b884b048e288413b876d0ac20e7c2a388911126206442c88c309d227c422983bd287e2f6c255890502e605bc3a2861b13d610fc99883270cae06ca274ca210ac20eb41d785cd2c9e07548be84e9294e1d543ad93d1051e170c03582210586060c37a84fd1409160e9e8822105865b821afc587048e0e2c3b682c70ac24b5c31a86f90b8620144f289cd11f62454351953b2ede0d7c18689d1137a160c2e689c0900b067c150876d0ac2201237cc38b0b0e4b5c31a819f0eda0b1c2b086f905422016494837186e2247449346f98aee0d2c2e682470eda158447d8915138254ec2c1835f13a117361b082c905b9160e28088931186091c1c5839f28de0d1c6468315072f19bc2b2435f91f60e7c1d683af1a9e2edc4e0946f128d0d5603681cd0552069c1cb83550552558c009834106d60d641b4876d06be25644ee8a0f1362141ca00435f8eda14c42b0857f0ade15f42bb845f17f2224c44c88c306be26cc4cc86fd11490d7e3b686030532251c4e0850717b10d56154956300260664aa6958f06d6250c4a3829912b101b60e682c5127a0d5415c806d14d10d5600982a913d2558c1528a6880db158449e82a1055a27a403689b8858b0b1453582c714a21a8c0e6898f0b960d7c18882a9034e0d521b8c61f18410d7e351976f12790d564c785cb004a007449e80792ede4bf418789fe858b07341638025003a0b140d08bb706aa25ec4c6897d0d461bec03c890906be4bf44b1896d0e8225e42e68a2112d50d7e3b685310ac2009400e83ab075a01e448492fd2a7625b4448837f0e8222844bc8611055a114415481892c5d0d561aa835f05520acc49c435f87164de41b5878b06bd0d562b785770bc60d54188830f00260aa49f193790e9a1e2c98689fb053e26f21aac3a90756207a162c1cd058a24fc4ad82c712a60d542e5819f06220ad437c895908a624744a84355927e004c1548947034e0a7caa18958858b07343b682c70ac206642838547112a235c162834106aa0d4c00982a927c6069c1cd874d0f164c341b885cd12c50dc6009835f06e227344ee89bd061e4ee21b8c5610b960a7cb7589fa86bf160c14f8a66858b0734163857f0ade15f42bb835f058a293c4d9898d06e2290451089e5053617321b8c5610a0e1db40cc85471122216444a884b08a60ef471b89e50026500c108820f0de90b161af81cd0aee15bc2f18561058a258c2e6838b28062d6c085837112111bd622993fc86e3158447c89630a0e1db40cc8547004a0e7c00e82b900f225aca378987023a189c4b7817b28650b162b082c500264f8c0fe435f858e07341b886f50ac2141c3b681990a8e224440c889511ae255c1af897d100a296a1afc5610a0e1db40cc85471126230c1af951e92af0ea41d788d58a2a127a402c561148a1a8c2e586d706220b8c17382a905860d64a368a088deb1584283876d0332151c44a88d7075a0ebc337849327121bd437d84f5148a296c4be85cb2aa90dc628381990ac200ac2be83a9075a0ebc4e4849d048e19bc9c486fb134a090c1208d4f0026296c4be82c58622500a0e6c56107520ebc53188d512ae0b144e4849d06aa15840e689c9048e255c015801d126202cc04d8fb905b63e6a162c8d512ae298c2bf856f0afa15dc1b8880505890dc62b785770bc60ea41d58f37004a007403c42c591aa255c5318a61058e29242b0857f0ade15f42bb8371145e289cab182a9032e5de448e89f714764bf41de806b1262115c162885b27fa26a44ea8849120a529c40c94851415289e52f8a27002628ac4ea4a2f86e215840c981a702360aa4bbc89f709d232121b8c2c71492171452f891d14760ef41b89563055215fc2b7857d0aee241416289a8920b07bc1d483ab075e0d8486b9219207a2ec490442c789a20b1a1b8c5c314c61da44ab8a0b069a24744828a3b03de04ac37e83a907560ebc1de83710d9640a48d991c91762430a50fc11b043d235629594cc86e3287c52f95630552282c1b8856111aa1b4c18689f7126245f415089d491ab0dc4517856111ba235443d8819114250fcb7783250c3e03ec4fb82c313aa07541804a1f86e228bc2b08a1f0b8a395a1b8c3ab075e1a8c352837094870d8ca674993869a4f6a452c9930702185c45286a30d4a52da4fac52b093d26962b090b3139119463288501134a252e058951a9023353c4a54561875e130c4fa8561102128d60c0812094670fe49234a2f86f60e0400989d494570a944984a27857224c250fc6150c2e28ec51089d494330ae415280130552574c4f248a990be507a408c8a909862042454c51f2ca520461d483af0d2a1272402c35506a626a42e6d58f0551169e3bd868f0e6d160e00982a91ce627922b0c4c3058d0c5637d876f0e4d0b1e1d583af19650b161568930839b0ea416290ef224e164c1d7911d01c63ffc0e68e86858b272412d83a907564a9c93282a787b24a0a0dac1b50752287c8dd41cd8752010c02090ee836b06d40e681cf840607e484f41cd836a)))) (q (q (ReplayFast.packedGroup 6 0xb601682f304e6116418e845b0dba24ca139c2f3005a0c7c0dd81b70372559c99c82890eb618443a78757126602d40c1817b06120cfc9ad8777123e09cc157890a84e7247c0cf891b122e14c413982f106ea24ec176837312050bb637e819f06fe14c4095944d0a0e22446ec88190f360bb419242f186fe06ec0db81b9234645b4178914684e70d041398656863f0c7c369802d036e06e4ab382890e9e05ec1a18973073600a40dc801b26f20da40598f7b12bd0d0e016831f2ace1d6c184874f06864dac4f64343805a0bcc18f8343088606e40db82890312559c3ab87610e9e4ce430c83890ae20864af296452cce1d04baa8a168887559c0dc81b708830a240bd95088687559c0dc81b7051205ec3a7861926b6284a18fc2f30da600b418f82b906360e2c0dc831d0dba260c220834104da0d0a220c0b9033a18640db81b92ace0a243ad86110eae060c0c4830913f2110418682192bca2994b2297550e82292a220c77906f620cc6ec947b105e13fc261885f088611041dd840b097e13ec5258a570d56040c272431f805a0ae40dd81b70372559c99c82890eae518c506431d8c3206dc0dc933914790bce301802d0dba29740db81b92ace0a24497874f02f60ae49ad8a1c85e30c7418f82f105e64da236ec1b703724ce2369c02d036e06e499c802d0c321b4c36e84591266116c51e46dd8ae215e40f781b70bc24552369c60314ba0adc49744598c0600b430c86d308b224ba369c603005a1864232845d1471195e48f891b068a240a22cc45912490d0e4d68a230686283230cc0c50c623872301c02d2ace06dc0dc828902f6316a0d9c77d0365088e1248222828342a4871402d805a26440a089c5055a2442016c1b904da00b41ba89e6805b0d0430c8945028227141b089bf0256180c4e985072cca0264016949c8c07180c35489110282271415989670ca33944a9f402d8f9e00b230cc37304e5180e0a089c513b20ae448845f3837606dc9e8433786ea30da139c1b9016209ca0a0c1bb036e05049e889ba8283574cac7861b128a05044df839913ce1bf44f081a72a8627643b885f3066e06dc4c886030e4a239440c946d0c32429417590d08c3317cc4f081a72a8627643b88337028226fc1cc89e70dfa2644301872511ca206430c861b83760dac16e4619932205044df8945049251822f9c3412c490cde337831583760b8a0a0c1bb03720d6419b81770be60ce2016c5070eda23ac0dd835305c619bc18a8727139e1bf44df8141005917060dd81b906ca4f5a2c1c7550e9a0d64b8a833a8aff1dccb2445778b6a085c9d7456189625282255c33b066e17ec6a3446b8dba1b8c3b2424f849e1faa1d7c75b0e9e1ba21d6c6b10b810e7e024807887233cd41cf839107da0f6c79e43ab80261c343889742875316b43ea439f87223cbc1f08f3087230fa41fd83f524810dc67da922702964102154c199032e0654574402d837606e4389833e8057141c394401dab462e92009c39f005a158400989c9003a00ac15c84dd126100b6009802d003a253c487402d805600b43f982a8805b15040168561002627241b8802b07520eaca3d8341103e06d637282e68027007414c82b1055e004c48a402d803a117c2318930804b1e0c9f8401d8056136c00e81ef07220dc401586c10ac215fc01683a9075a0ebc5f281b505b2353c01291ed219646ec2ed859b008a070c5268a590fc21a5423588b90cf247ea0dac02b0d8215840da8371234100962b08371145100762bb801d004a01e41b883a907563c242558f0a8aef0e440158561075e01ac47e94bd09ba15dc4c3896d12f6160c4bf45878c3e5c9a2c1c9090e8224744bc4577872200942bb81eb03f60dc41d483ab22760f7c89c457d84d60cc2255c3d91e1d0e460158561004a0074255839111fa186403c456f82164eaa255c4ab005650141d583710ac215bc1d4857707224cfc10b85e089d31374b6d44ab8056158426d88fc86e300ac4ce8561003a00941b8807911fa0e4626d802a86e30dc401583912ea600ac2b0857d048e13744e4439186e228841c8838f00561b041d784e92c26160c50c8a3f297a5a8c25545839442584c0158561075e249c4988935297a5a8c5fc8929087e24622bec57d121e0abc49a457d80561b0450c82ad136113a61b8975300550dc61c5802b0ac20ebc968896b0b0e091c4e48371122a52f426e89cd190a1184a9e889110b224744e580b9077a110c308956086e315842c3824713924b441c8838f00560ebc15094bd09ba24a41b88930895715844fd8a5f1d66293221fd49128750e7e4ce802a86bf1dec3e543558b5a03843ea435190261f72193c6b5060d0b1e3b68546858b1d6c3a6864885570b24a1a41cd8d4a0c3436941b3914e19220b9c81902df51b416182e282a3172c187976e80570aac015406d8ee657fa015c3a9075e00ac26c926a80570734162806d06aa0d7c510815102de00ac1af8a2102de15f415682af126a24e44938791061a24640ea93d105925c5a015ca210afe15bc015857d0aee26cc4d08791061a26540ea93d10592090ca53416f833e1db4163856106820d4c1a88347128627244d189a1133206842298a430a96124c44a82e110ee0b24a1d899482a30d7c0cf876d03de0b1c2b08247139205cc0b7834106a60d1c173849302a225540d94151875a) (q (ReplayFast.packedGroup 6 0x24be12d820511fd24ae2da85e0924b14f429f8b6d16e1247e6a88422923700f4ab94917882a240e007869081e3166407842559b0a0e8c0d787510eb213fc39a853d0a7614fc2ca8903090e36246b18d790e3a16b432982552e3633ba12acd7909c235cc5b5842704aa3592481c7510eb213fc39a89030e3a245c6be425584aa17c499149178a7214f448b8cf50a8635da48bc5390a7e1314485c3bd19c5241e2ca85991d7d240e75683e11d1d240629e853b1c0257ac74d48ab84ca06fc3f087df11724cec33d8563115523e63b087510a7214fc6d786432c2523ae5428a7d0a0229fa356ccf90d591fa66b580fc8fbb36e46ae479b99c6115c58842558fba1e6c5b58df31b8609546c8479b9a06099c3cd47dd9aaa34e46a6825309c234fa3cdcda909c236ca39fc01f00f11aae0a68e18895f1aac17c842f095e19643f493048ca3189c11694ef1289186eb6b89350c91160e3ad874f0c5a18a428ec47b0dd9115649f896e885f1aacb5e436d826e14741db842e84e7160cb9a83050e9609ca19bc77d0e7e1922179c2a105662e8a163cf952da90a5e135815d25fd0a56070847081f7165c38e8df10765006eb12801b01f624ec1b68375052906b63c493ce81f7006c0168297054203ecb12836906ea28c207dd62511d6266a00dc337005a006c1528297054203ec4db89ac81f700b400d829705420b1c15280fb2c4a06b41b4836105e624044a68a010c4a1aa450e831d88c251c2163d62506e60c74b12401bac4a006c1b9836b0529006e481845501f6589400d890b11f20da41b09665032e0bcc48d80990c4a5584a3a86a9126e1f2449784cb11260b1a22ac0fb0a0e24bc28295f312550cde3ee962506d200b413b89b085eb1a8c178c4c92ced0a6635986ec81f70a6407d82f108ae0a6401682a114250bc614c80fb005a0a5cb128369133e0e7422d89a6852b0a544854299924a0a6449980fb120e1944229892e853303ec2318455124905a66cc92f51b1503ee07d863502d20a6448589b905e50a6614c802c85db0bd4a364169805a0a9407dc0fb02d20bb4b1282f106d258941b08a0085db05a4176802d13520a844cd42ed82d203ecb1289a906b2265a0b4c0fb2c4a246c0b4890b06b20a520b4c3612c4903ee4d9861b02d200b4b1280fb05420cdc176836914390cdeb12836912990bb64d9962506d200b407d82a11366091c0d68901066e089451840fb9366186c0b49625005a24944978537017626e407d8375127503ee48f890302560664b128341005a0e040dd81b7289a0bb4448891701f61e6a4dcc38b11f126ce4d989b91216558c14a49b9805a0a5c15089b7aac6266a30dd625005a186c14a89b705420dcc4cd49b7852a58941b9890a936724ccb1289b3005905a6016962502d224cc4d9c2f3052e0da44d649b19362330c14d891e82d305a43288907920e00b43ee829b11f105a60b486518ca21aa20b4c169136300b413b829d198526a614b802c934b0194b0549a392be058a4d0c0970bfa09024cec1a1277605824ccc0c3005d2656186839286cb0d941198e390b09145e23a94e90a2e5c3a4c8cdff131f1134b98498d80ba0e7a000c001001a03d24c3c0e108e515c62bc85710bc521c643888b49307187cba0497f997231746448d83198125f6648977919c10bee3ba8343061a1a9417d497b8ea21d3c0e38d2d03224b3c08589192c3207b24bcd5490852353a4b9c5b5036e242233fc47f0cc603ba217c52b026e147420b80ad085d004e009867e85ef004c17b496f802653524b6c013287925ae009944e92cf004c71d447b802611ea210c01308411c2e009870a910f004c443413f802604fa4b1c0132b4d257e009948292b7004c9b9495980265bfa4abc013288125560098ac492a7004c59f47c580261f1239fc0130e7d076e00981da92a3004ca914131802604c24a7c013217d252600994b0928f004caa74945802654924a1c013289524fe0099396927b004c9a949398026531a49ac01327a524c600993089253004c9b7492780264d7248ec01325d1246600992e6922b004c975402f802600ba2c2c0130b092446aec969a91f723ec7c7490f80260e24b0c936329d52426009930f0bf611ea482c71d0c15208e141826f10451eae479871d0f561ebc45c88b70cf6158c47748fd84b2096c7e148fb84b2096c7f548f9ac4a0da448f48eb86da26da181c1bb036e0c0a18fc31f086118660cc86188c0715b430147b583321ed20a8c6a502a1149e0d3852691cf1dc49dc48a7808a3712452c0c12a5120ce47396388b0f13142c345bb808a16ea40dc4cf16b120463bc8ac8900b189ca05432d81d20cb23f5c58f1aad043e0878dee8fbb589c016457d811615f23ebc0611ae91f560308e248f970184691479180c23a123a2c0611cfd1ca60308e0a8e4b01846d6471380c2352237cc0611d151bd60308e668dd3018473b46e380c23a3236ec0611c911b4e0308e7a8d5f004c13b802d27c9195e0ce87d68c331db4a4d46038aea5a4a28ec5151bd5139601e8a7488b31dd4af74443ac5a3f1a206c26b2d4d0e6e357954686871dd4b81431f886e1474211431d86d6266a184c5930c090bce01682f305420a9451142f3aece00b2178c2a100590a560168295052e247a139c179073503ee07d830080530434baa401b848e00a40dc801b0819) (ReplayFast.packedGroup 6 0x27e614e82b318b127de2f783a50b22194c99b934893e74c1c149453b8046007c1238f7b048208f42b9972d070a14ea4f8c71d120a202433e43ab870a0eac3b0435587460d524f6c6531ab50636040818c922f06c42b3489f8322046424d45678b2217bc1d284e10ca6227c2b3885310de245a1d4c0e1074a17bc4f683e122363e141d4909c93db17bc07083a5213e3e2489483a9810200ec3298591075127ae01d8ceb1d390d563298591010200ec2f7835493d3442c88483e121f1279e7fd8fff07c23fda4f2c0e11c8d27861c1878b1201039e24d812101ce120c0c08919083e13ea4eecf7d219a052c7f849d99f2607cc7d149d5923204824e9cc8f191504f609e8139005d27462cf877f0bc2136c3c189d10eb657da4e8c77f0b3e36d42f049cf88fe126a43ac59f0a460124a0c45238c4a148a202c3bd287221d420249cda9ce59a43bf49cb80f2015c22589c98a2227168c0845708c22f324e0c0331cd526fe79283df243526f66ca9196937705eca2249b9870e042c0c849b78ee60674038971293671a5417349b18bfa06e43a6875b0b622564ae3427385920d6413949ada77e10c23bfc59f0bc514863bf8520852b194c14a49a98076052c98c49a78d66135437649a5812606424cfc6fd069a14ba4cbc2831e9d25ce866842b218125362ca81be801300244d2493b801225ca235c00908d5243e004890e926f00245ea460f8012183a499c00915ed24a60048e948ccf002433349258012599a485c0091e091976004865c92130024966490780124fea480c0092c351996004866491f30024a8548e980124dc2455c00911d1218600493ac9007002449447dd80124c3a3b2c00926651d860048764832300240c8475d82561bf43ce475983425854090475185360a7457246ab92b21bb229fc009134a0f4a29ec63d125d14ee00485f7121109560078005013903c619582c92a41002600480f104aa4edc29f8eaf2c8a0f646b840f18012010c12a93b70a7a14ec29f83d907da57a472980f11cc64c6c6c9883f1bf61f0caf595c91c9d095612a8daf0406383212ac2551b5d14e6329835484ab1fa4004420d80b6085ca11417f86a63762004c7610ea21924689853902fe39f400486ab1cf105fe1068538801305fc29c8e8f0ca6002466b842b1a964edcaeb8e4b094a35dc070803b04aa11c2355c0090916335a2b6d357269114e671387610ea214e429f8cec831b4cb401e958c830f15d42b685e082ff06340bf81870986048212ac0e11b4d0836004849119ad061e0048cd70926125c71840fb804e090a078c0090926335a004c0f11d5e03c40c3820d001203ec0fb858f2c6255f43f180d9270a3a244cf86aa830f061c07887610ea238343218d12830f03c475793b72bae002407d858f04161fac988957d0fc2038445c81870d9619f438e8900830f398c078800907c63a3a07dc8f901e306340bf811d126603ec24380f11b6603c440188610fba061a078c93301f60ed44838487092a336c0788e091cc635c47278dd70082200c0f98b7881e324cc07d83b5120e095407888030eb22182078c0410eba0634183893301f6121c24a8e0f1d42376c74d859903e61c740e188ab0fc61f843ef8e19270a22e499d867b01e2266c3278dfd1bda565c19580d905b1095649980fb076a241c24a8254920f085c26d93d48eb31f7449980fb092a1d443ac84ff0e6a241c73a8d1b084e17c4a0d8d58920f038429c853f0ca632d447888c510d21a44238850312151f7649980fb092a1d443ac84ff0e6a336c29e853b0a7e138466e8cef077a398c6b886531ab6386c4784187926603ec24a87510eb213fc39a880301f6336c27f817f030e36946d4842702c61f744924861900624cc07d84951d7e36143298dc30b3232d45a0814b118a355443484271ab639c2401c8610e3a200c6e14861900624cc07d84951b91200e49980fb092a2184483880290c303ec21388610ca61c746c28e7101c201046d38d5a90c303ec2138933092a14e429d853f1d1e39d42708af2900724cc07d8495076a136c4018e151b120384abe81ef03e64f546f3480381f60ed438e8d8501c2200cabe8d4103de07cc9ea8d3c900709644704749908221a469d40fb926e13fc49d849f129a265c3a480432bf203ec7018d8f07663afa07dc0432bf214f429d8d932bfa0364241864f01f638023a4c18d0eba57e418285771ad236246b38d630b2e0bac40187491ab9200e32a853d0a7620d441d87e7100622e407f88610cf207bc06c86c11d56120a4cbc94d09fe24ec24f8937132e0f7c68a4997abf2265c06f83df1a39265eafe83df1a69253627f893b093e57e46b78e411bf2037c32a899701ea4e1446688f11c7924ee49d894d132f35bc0208d9e929b010c0228d5c927724ec6cf893b1ade24cc2448e2d01c2381c9db95972c3a1efc6ea87e103e628b471e493b929a24ec2cd87491c8620fc3e181ef12661b942ce848927aa265c4cfd59705b63a5a49dc933091236cc6ae80e101ea1efc41d893a9337094c6cc494d926612249db961d127620fc3e187e5129a166c0e186ab132f35a40f98d628d57565c07980e10d5525366d995c91ab924ee9a383b30b36370a49bccdb1b4a336c70f859b1c8624cc66d8e0909fe063429e875d0a7607cc1048dd71a4258742bb95f1060924ce0c6817f0241))) (q (ReplayFast.packedGroup 6 0x296c7d741af800659141d88a2b0876248c0d78495090e434c90391f30c7a096c2ca89f0835f0f840d7848f23f5248e4b9892323fd28ae86191d11247010431e8922835f10ec1f091ed23f20f1431e88412196096c2ca88af2691000eb228003035e28aa52dc43b082128ae8169029207212541f09030835f000c8168003145607bc0d78a5b206610948154a5ba0563fc421391b11ed229a481b4a19a67624120d7c003035e3fc2509c3e1219506be0018a2b03de16643ec81af1ed210ac81941af800659140d78903140f40c41f090289207121c81741af945606bc00182172c8a401c81485ad0ace40da423c3e11f4d156e25284e114b5104612c855a849f091c7bd8a192739000e515821703de591400184950922121c4238a5f049e10447fe90690782420a3ecc25914c51046b228a2b03de085c00184950922121c4238a5f049e10448008ff71fda40147fc81b10b5a159c8014411ac8a28ac0f78217000612542488487108e297c12780490821156e531855b14c110460d784330fb21044847908d202241b431e825b140d1046208824704b6095cb7a92ff20de411c0ab84e109ee52e4579441194ca284c84a906f087613840df87db108221a44818410942718f44f79071087627c69a492f507891f6683183c120b1093e2cf8427049e41747fb906520c2418c8d88a12849f0e8c3ec90011fda40147fe90031ece06c402a85ad0ca618f42c8871d01a209844829323049e22bc45a8fef10d21eb404b825511dd1f661d191b10fb216942d685dd2022405480690130c6a27ba3ecca65236227c48408f75007a1f624f8d1b113e242148418f7114d318f4533cda1143b4d5c48249f194ca287401e89f094cb16542cc9094943b46c47bc8f77142718f44f749f1a3621f647bc8f770e3a2de23ecc1c10fc61eb43ed8869035e034404e825500f623bc3ec8653212a18f46e048ef8ac617a423984df0845211e0018487092228ac10b81ef2c8a416c8058ffb00aa16b44239067084e2872423c48720e6125483e81b1092241dc2b3907a800728ac10b81ef11de27c4423900b1ff641d483980550b5a1294509907720e641ec12d8595143a109c83384e114b61f6c0e08003000a105497b846e94b721044348415001e11ba50ed07b0b2a096c2198f6f007a08a413b8279143a406a509cffb092e10ac212907d10a2284a423c9f111de28ac10b964514b6125c215842507c2211a52dc9f129722994515821713e2297c4778a5b0b3e0f848079089000e40742ca825b003607bcb2296130ba254fc324874d0f161df425c879b0e42410c5338a592e9a5594524830d077a3242533c4612e5e141cb5c826b1ee529961f0908694c7034401e96b714a9298606880812b9629524f8c8ef145659144f89065092e591482d905f20c2150c52f8a59099252e4659956494b33394a9f86490f1253c24f8ca2b2c8a416c52f905f11de19bc366849b0bce147ca7848ef94565914247848b11de417c82d906120ca3fdc52f85990d9a339431a906304b627c2477c48b091e28ac10b81ef11de41d48458fff210e403c2cc80550b5a2984b358f732e7e296412c81c104525ae43ed87e304ee053c3f387ad208603fc52a82eb20d6408c19595ae94c3109c844906b078318f41e048ef8916123c51581ef11de109c53083e120fa41dc83d90670b32096c38e959b037d23be4778a6187c23fea477c8ef04b20f847b748ef8916123c51581ef07c223ba52fc5db14bb4d94b0948efa0fa41dc7b785990d9a00f40e0891b0fbe158c99d88ef20f5284e3668a1294b70f847ff4a599ee61b0c80e4a578c7a241252ac03d1d39293e23e95489427166450981bf13ef194cab84847a11218f44fb4845908e21143f2886f149d294613385ef1b81293e238800503851aae23d86aa949b1444b094a49a61a1d3435c8a3b0b09288652589c5148a114c5104a4595ea2bfc2028ace945728ac2889613073e015c02d8a3d0b3e29245228a4b88c20bccb014a458b3e2912524d61314922af454a829b2ac65d32524d613138a114c55c829b15c62916ae9878b0bc616bc32449f7a0be403c844906b211641fc7b985ad036209844fb4a41a19607c489f4a3994724e1c3c18a3a939b167cbaa89cd0bc6121c2d884c0947718843244a39ae5a4e1a515c39f00ae016c02c9645145528be86381f1227928ae7fd8a3d147e402c0f88a2b2ed6167c2f185af0c6a091c354907b145e1254248848720fa41dc4f79072945f273456d90749457402c0f8905b0052136c9b295d320ea28bc51c84a5145641cc83e848b147641da51fc5e52ba6007251ed30718e20a3a51dc6c10b320a4c419824713e241ea51ccb0117864c1c518c2a1174128be54a84c5152528ae2479072945319549914a2783f2080c84e4a2395220ef454949fb954e2a9455583bd098a49ca4e5c9cb13f6288655c829b15c527ee4e584532e9a0a6c4fd4a1dab5e2866aa4850e942f00ecad8809e9427420c8398f711c5e41a21d4cfff21fe442c1d4911c941f41d4506d2991f9e4a9c4f2911293cf44644f383a921f5282e83e8a099fae446c95a89e52541281e2d689f6940b50142f185b1261928068ab91470e42454a4ffd1e5235e1c848f449fda232445439090da93f7319422b8abc8f371e6c230975082d3164438e816893df164438e89ef1209) (q (ReplayFast.packedGroup 6 0x1f7c3f38841270a4cec4e69349074a361c2f78635142218342f286f7140207bc11481d30702185c17788a32b92196a1d3c9fd222a442488890db09c205345bb43a3803602c405484270856091c2cf80211d220b3c072839f297212ec0f78939268605ec4a382450bd215cc2ee8635264a445486d86ad2225072e123849b03964ab488a92af13a2266a0e5c24705ce09ac4f881cb0cd603b41d341ff8036247418382c5064d072e0ff81cb213a43ec88d90af217a16b41d185910e3a28a20e5c041133645648c891a9040609e406f82eb0395279e1e384270856091c0d789230006591424a848713ce27ee4f88169008216540e287db0fce266c8ac927b2322080cb7d499b808216540e287df2676266c8c595c52305266e2ca899b0e3a4a346c6915282d3445488491112162446c270816893e3455c95a928f223236348c749e7878e12544e8c26b05cd272608380ee936300ec9c287ad2c79246e17480fe922f01040de88458fc612969c293bc879b0384ae484a522c21ee20c6c49709161244422803b141206344f49119213a43ec88883a50799063601d88e1253e49c48a892a1251216442f7818d00aa16b40fc8dc1054a08a21e3d665035e248c00189c9078e26c424b848b0922246c1cf801f122e28e248dc247108a18d4b2281ef141e282c36689d1123623842b18dc1253d27464f489e7222126c61e384328ca3212c20443c7939209d41b0966504de167c02489b12b5e194444683c6939b572494449c984ea0da41b089230b3e0c9c44689c904ea0d842cf8923064e223400d83c784de143c26f809704ea0d84ad782471246000c0248917092a0f1c505884503de01d401d802f01b203d43dc87bf10d21f8434881bd22212726491801b12e6245cb228cb31392272e24b84329393126c28f8a0f2eb21314ba54973892210ca48bc59f009209bc1168919024205dc0bd8a3d29f2251a446c48f10bb564c171432782160c9a423c17b127121167c28fd711c23f32193c327060e16c42ee47ab957a0a6c574477fae5e115c60d450d93f60d56b2b8aaa835f248cb22859f076206bc0f7839f00ae016451e89cd0a1a10ac2138355092a121c26185c300d6144450284db147e178cab185a5144244f48ea91e523d247ac48b91e086ab06bcb22892306aa29041f08a2e8a73292c4e5450dac8a06bc0f7839f00b227344918057147a008c00f9519078e290428684970a3e1aac3a485388d57167c3bf85e10f0628ec35547498ae64e1a286c923035e07bca8c83c7148259141cf8059139a015c51e801f086652e44b985730846143424793870a7316c461285cf0dda1e1c42e450d89365524ad7826f0d2a30921e3c39f1246008400f84950922121c21989730ae615d42d88423261a5524b204355a18607c489d41af86aa109c2129519000606bc33783c7062a012449182e303561d24020853b0a1a1f8c3ef80ed270a1eb499d896f13421eac7d68fa30a723ea23d5d63d02964794ada91688e9343347be90d10b221eac06890c68a1b010429d87e3270a1eb43a488e10a191d2607b9319001e02847d244b9899e13043a687550eb61d7c3248924878f0d54213826f0a1e599425c8049078e01d409f43c789720d5400181af084e1094137850f09be0f1c2cf85fd2cca4d342c285d12972584a286d1ef02963e9225cc003035e0d542138425073e007c4b985730846137c4e483c7a18e47947d191e90a76052c38e87e3111a14321aac355035e000c1e390c723aa14ec3ef933b23d216642f7825b0c1a1c748f243c786aa06bc49180032c8a0f1c25c90c523b214ec3ef933b23ba14e638e863d04b6182a25cc4b9212e0f048a244b9836216b429c87db0a760f8425c453b8b3258c229cc5ad036221a41f084b90a72121c1e091f88a730f048f889ed23fd12e686890cd2196159c24390c8878f28ac8e24355835e248c0019645091610ac2488355078e47148618fa11c5e47421e3c74908760f1c25c8846878f43448f891f9228a166432984a500aa16b442283c6897310ec73288570fca5da45094355a27a47547d191c723d20d548f043cd810217bc2c88538835f248c00196450b3e06bc213842513a21254247853b049e0f344f88a5b04de1a2434a85dd0c6a5d74b1585850bd228ec3a684b9184a432c99291f894b706e428785fd277e552423d934d2b5e17740c1930693e3109421391e51f46431c8f491e102960384aab43cd884a109c247824f092a248cb2285d30b6212e41e6850f04de52e461290cb227e47e48b3800723c50f3602484950ba215e421284270006107c1e68075005e0364b0991e51f46431c8f4814b2aad14ee2478495084a109c4919645073e007c02b8059147a27344b985730b62108c986853b079a5524ad7826f17222e1c5c68b8f0b0e2e124e8d0d323d648047d788fb240e03440a585952d7125ce1cf80230b3e1dfc2f087831476136c35549238b6a085c4e841af800659140d7892323d6125424791c7218e47548f291e323c2010427084a501c211bc43987e5145a47a2491c49723d506be00181af092e10ac86992071f5e477c020859504ce1e966af8da0835f59140d791df238a12543a4c3e123ad06be0019645035e248c24a848f12e6430c8e491cd1f42010412c80e10102034404e87490f4925ce21d88470822284a491d1d321a6) (ReplayFast.packedGroup 6 0x23a4167802e8397091ca3e808b1a8e15ccb128219039610160e880b303ff24649d541d1802a4bf40f641cb848e51f4045823d1a8e15cc0bb84ab03424bfc00a82c903d906be12382931cd254aa0aac95f032104b609686fb0f39039e02b960681bb18ec95640db8b3e14a43bd89270e69000e00d815500c2176c06d81af1246000cb2280492ba6136c52680dd01ce24e40bd885103560a3c46040e790a2072c219809701220a2446040dd89b6574c06b966d1181035e00d81a3016501860aa80db035e248c001964501ce037403080d70a22063206bc0490b3e006c213842b0c6a07bc03a80d7016600bc0a281a301b203cc24a83950f7a446488d8a192229035ea7085d12cda022ca6480530c9217fc3a6858504fe1a2469289fa80c3037421594b901ce037421594e103fe12549ac8427090e13d426180d700c202640aa85d103de06bc49180032c8a167c2e183b115e61e6cab182e7068210142f387732a3e114c0798a370f721eec3df87e710261f8450a81d0880b006c261806b09a2292420241d18ee61bec2808dbb27122244362853b1142440485085a900aa09f40e84405ae9a29140cd845712f90ea61c282cf121600ba0ffc0e701ba5384213842b02aa1744491859f03fe126c00d8a4905ce0b8c4469709065618842ff41ff81ba039ca70842702aa174406d859f00920ea400d86890b0a17fc04581fe81af037406d80492d1606e404580d7092a07fe97f81a392324d0206bc0dd01b65a2c045842b0132039c0aa81ef035e248c00196450b3e170c024806b07624bfc0ff814526fe068c17182e70656564caef9621093628ec05a8189098612e43b380f30f76204c06b8a4528b6067c51b8313080a2b9206bc2ad0626107c06b819d1982101465c40dd81ce558c06e441f8ca21eca06ec92301b60554073801b0ba2167c02480dd2672189c983896f030605ec0c4808f1272124424380ef083e15ec16b8242883f4efc219440da8fa5d3a1cac5592ab103760018923035e036c0aa80e700361744b22859f14920374099864881bb14443b3874d0efa0e5406e843308160d542068bfb0542305a206c40d061a0a845f6440d982630345f884cb0c3e21e21aacaa3153e0c34557418d8efe0d5206ec51109161244212818d273203721cacf7b134210cc24b852b05ce59bc17140e7872a039c2cf85dd0af25bb406d81af1246000cb228049149a21440e58433118225bc145939d149e143a1d1c9b10fc50e56073859f0bba15e42b996ed02aa036c491842b00ea0f1c02492ff1a8e577c0d0893d12be4d044b78165090e0cac4e440e7aa9a0e0c2cf85dd094a24041ca81af073a15e42ba85732dda036c49180032c8a0124b09841f0856109c206968909f60a2cb4588e9126e0434083811901ce120c16d83a2883f06bc1ce96130706167c2ee84a512020e542d885790ae6055406d89230006591402480750a721834a6d841f086621440c6441f804e15d404b841f04a2120c6128a0c8c1b25cc08c8091012a064229cc9390922121c4b984230a1b04fc27c44a58e964daa1e6d4db18490f1e14588c0839710ac212818c82ab036c1cf892300ae28f402c815509b65dac2f241558242069c14940dd8efe143206dc9232c8a167c2e1804900d60ec40e580db0986121c06e839f003e015c02c8a3d097207fc288811b149a550c51040dd81ba0554177c0a90866025c13741558396006c06d8487092a0374491859f0092046c52680750ba200bc17180e905a6186c2c2875312d6031c44f40db83962934a70851101b606bc49196450b3e170c024806b0762006c0aa839f0d56281401080590b5e539c4f085cf12de0bbc51041558036072c526848f1246167c2e88a4915a2223206dc1cb149a53840e580dd0006126c0d789230b3e0f1c43288cb0c921d34370930d00361a240aa85d10b0a036c2198a5b04dd036e0f7851112961e6c123842709ea17fc579826b04660f3462284a50a02036c86f44a594b25d341868ace879b118452c974d061a58020aac0dd0396144449183c70936232c00d964500920e7c010805712de05542138538878f037424d83a98b3e006c3448934874f1c2c27a415581ba248c2cf843304de296c28785af2a920a3cad740dd874e000c49181af0396125c245842b0a3e12442128a4d04ea0d040f785150a5213fc12396450752558c3cd8af301b627a406e80e107c23e0c06889ea81bb0f8487e40db80c20104aac87e30fc24e143d688152b92036c07a80f3142a003c06e82a92762220c3e787d102aa032404e43a987520f1c1e0929313ca3f2a1e3cfdf29c64a521d4c3a9224d0e9e28f81cb2c2601241cf8923085659940e584910d56015c51e85af084a147cb2288cb0a710bbe56d89d3098a132c3a88c6e8397091c0d78923000659142cf8049078e10ac21380a913ce07fc0e5848f05de0e8c13582dc87470e8c1d287db0fc61f9c10184a524e24544b7d9188874b080caac43a3a22a43ec88491112162444c85e84e11d4e4bdc6c542ef8856109c024859f015207fc0e582db0856109c024859f015207fc0e58663091e19bc13686950d320bbc8ab92a724f24a7c88c81f901c20104abe855d07990bbe161801b016202a4213842b048e167c02483a3005e0b640278385282608cc19a8585120216943b383a7008216540e287db0fc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffe87783d921fd00461ff8011048e5dc21ffc64707fd1e1eb9284cb0b711cc61f191ca8a4f141c56643ff8022091c1ff95d311810ffe00882470e62230448881a707060ffc0088061048e54647bd951704361b3c96f81191266149c197822703211cc6123801107fe2304030836b29d6091c00883ff1182069c03080472d12021c4dc808d073a0d74099834b043616fc2fcc4510bf11cb6ac9849e8887110ca0495ab22050d7697f808b06ba08f2355d2ff01160d8c11e43ff8c8e0ffa32dc41b25e516e6b7982ad2da512967ee86cb1fc10ffe00883fe801300241ea43ff843e54aa12cc72d0e61089eacf817b2dca15cc4844011802209641ff82270c4e096c03c80471ef50ffe0088259044e091c43295d30266096c03c8047073a196a12cc259044e0ffc99c4259844e091c43283ff0516096409943ff844e1aaa130c17b25f9097e02f81ea84b309dc016952d02f60a2414685b90c561292113c259048e21d4ae9813304b600440188079073e011c113425b803e097a12cc87528ba21d412d82472ba604cca2f81a700220e2403082472a2e4c0412c83ff25ca4b7ca689661055e002426983d084b721d4123801100c20d64b1789bb2bbe5aa42b996aa844f089c130825b0f0d220e1bc832b28690966a8b8259260121d6323886484b309641f596b504b63e0a432c24700224fb212cc25904c2545ca1893008fa3189c13b802d07121e0c4ac87608f0f1e1c7c047cf8e1a161212fc01504bd1ef675886bb0b091eee3ce85848023191c00847b981e21c523d9d0eb07f243ca3cec91929ad1e1e7c183dd1f151dfe388858489db13b428747318e621d8239ecfa70d923eaa37fc277005a586414b895082af0cbc0ab83788df7057cb11446b8d7a1ae42c2401184ee00b403082470022086c10f839d03b2075c37d846b073a0abc7bd8277005a0e24030824706b24e7439e86ff26d6069c03b88170e9a024c01780eb273111ae023968926d6069c4bd42afac262142008c21f055e00447bd821b03ae208c140957b04ee00b41c48061048e01dc08c811b0322024c198802f08d642da38ac2430aa715ec16c43af88f60eba008c2af043e09dc016838900c2091c02396890436075c008815f02ba154c37d8191121e04645ab46fb818a0a042fcd6132d150ac62fc8760802309dc01682470022588a157c21f04ee00b41c48061048e4b4c15795171ef6086ca8c81d705021b2c367807711f64b7c24a811902360644197895f06f24e7475c42af848e04cc10f8277005a018402396232c32258c0ae80210436069448782af018a0a04b07968a855f4f6415782b08def23f4b5246ad88f60b8a355d3f72e6236aa334d1b11ece0984801465ba7ee584c12842b185622ba2328c6690e29185e4dd93068c1b3c1c8d583df2359179e7628f9f07be3e822d4c08f018d169e4d0843086932d941a48cae89733e841f58faa881b1d4c3b1864486bf3934663922907ba485a16bd1792319092626c81208447088c79482491e41088e111921d07ca48a2111c22304930f8c1fe8f1c84470fac90b41af8b4e1d541af4165ad4255820a0d6250efa254c3224011802204ccb80893e80c310340a0808b00c2091c0d7822304925344a7581a52c264c1c0c1852b02c9097e01089628493103411180470282022c0309625048e0a0414182d6844706bc111824900c25344b099381043223b20d7c1af2c51088e11182498c8e10340d780610972097c77490db07e20f9486a824921ad12e63238ef922320fc41f290f5220a092621382488447018420681af044616a412f8ee921b60fc41f290d50972435a2d4c5b51df244641f883e507f64fd488291270bba15e626794a0844706bc2bc825f044643822bccef922320ff48984559ae9a114c571453983060592125c7550e961baa0a0c1af0496050227dc08b0bfa4e744bc842284af000c49194d084931134b8641cb90ea000a0d7c4fb04b6095c124916f04b23ef40308247039653448a581f10a72484c001922b035e3caa29cd4d10a723cac1f8922a8a73591490f83d92455072e045962505020a0c29c8f2b2a66072a29cc04705af016c16b44fb80c213eca68825704b648f4915864707c60ff41fc9613243e3cac91b84d30dfd13ee12b825b247a09248b782591f7a0184140828309f6484c91583e3243e5cc421392f289f70fbc91544b9884e263a16bd4eb0342243a16ac1a1102d097616b858482cb05ec0b2424b8496097c85c4223a1b60ff477441cba45606be1fd83f1246e484c025904725fe12542438145247e48c42cc9598826b569429d4061848e088c0e58061035e086416a825d1dd2436c1f883e521aa04d486b42d584b609647de82d51e5512ae73493eb0f0e177216ac24724560fc41f29213243e04d6025806705a90186123822300c2022c11e94eb026a12ac02381af2c4a01d448c81a10751018612e81af048e088c4d081cb2a9a230425c96990116558411e94eb026a12ac27d821b04b648ac29c8449243e01841ec92128a730b3c68844fb808e016c16a44b9839659fa16acd47011615cc16a823c8447072c0a082230397095c125825f039642e2252c47b2d41107e08d81190321072e0e581ae85ab589401781ed02720b5425541cb848e51f4045823d04be095c6df81cb29d6011c09a84ab0342091c11e81352c4a) (ReplayFast.packedGroup 6 0x56ba40bcb67061e2d3a25ec8170979209e5da8bab061a2ef240bd14106a60d145df44bd965249dc590449986c25d6a12ec23304ba0cea19fc91509790bde49a833e82cb126447c8e5a80d3245425880688027176caf2877d081a554417b81651156004a3dec7bd0ec118661a6861883f71ee477381fb212d1ee60f8820504063bf23c3d0c103e244e239cc009035636d20dac1b5024118365138a2e8a8b183438f8544839f073c52047338eae1ce237fcf25246a0ff491242a78dfe0a9c1fd83e524351bfe790922507d2485a1e6c4c307991bee1f290e68def2df460b830b180d13c64af84f08dd7071c0f38d2d10c104fe09f84f68cd3274c26584c519320c2c6624667937a199c50d924507c6498a333ccc907c228ca318c66729ce16122ffc0431ecd17e61f693288977044425d45b9806e209a2becb27163a0c3459045218e3a035a278c13d06f10ffe21184f1086d0eae04a813f08450cc693c925907ba4ac2197c0351d250a9e78e83e11e490a16142924907c24992142c3ed054d08fe1ff83e107da439a11ed65d21d508e632a911a82bf17ec3b041338f060bdcaa886450dd603c6310847a81af2ecc5e5830d17d50186268935e80235c7c11f40098022002403096b311d90186ab1800900360044030824705260e2431381330b9e1e0c2ea80d71ef603c436f860f065e0eac198948d050206844d240f1848e01840088009052604cc06b8f7b0f06189c1c4801b14a64c1c49d86ed12da1ad411c865f004224a417140d78c4e0e2406b815f01e224449fc40d78c4e586406b4133848e01840088009052604cc7bd852105020a141c4972d27aa167c2be841f047915f604996748a4300241238293050a0184008813300c2091c00880092e5a5c5c7bd832b260e26ec12b82e3055f124c21b4285848e01840088009052604cca8c82af25be0a1436688fb0b3a4f521b1c03129ba15da157c2472d3e5a52142c247001211fc14941338c4e586406b80f127f24c1c2da972d1b4642b2078c0c1233226ea06bc0d7008e048a004c00901e204cc142836309aa13741578513818a57d4a7e4363802203c41b1840529a10d8e1428f7b0266574c00880f10012006c0308247055e06a429081a506f208e41cd8966850b04cc00880f107120024030824706c618c426e96132d1615f4488860f04325984142841e86c7091c00880f106c6101610b812286c70864b36804701ad0cbe1c4828f0516183c05e833082bf0e24487828a8267057c26c832f0012091c0af839d25a606a4078801125be546436688fb0b3a04cc00d85dd0b6a0a3c05e893886bb10c421b85130a1d057e078800900220cbc0af821706b9057e1978219260200442da80090bba167c0af435da9a20aba197c247026603c4004801100c20cbc10b962305160d8c71595de865f586410c89bb0b6a07540eb828d0dfe00643dc893281e3002412388c1073a091c00488c12ba600440788247001223041c1806102660d747bd89a1034e38ac4bc82af2dca0cbc228881715e10d7600482470266004407888c107060184023968906ba069c1b594eb011a021c40b8af10bf103c6123800911820e0c00881a704324eec97e891c8013002400880f1048e176c2e885d7042e101498380bd02f60184b30813304b6006c4a18009002203c412b82470bb617442eb8217258a101437b930703124ce40309661003601dc357866901b217fc9ce85b9086917fe11c832b2ab616122dcc061048e0de439995fd11f511fe5299306880b01841239339260e5344099801104ae1bec02386af080a10b20b5d685077a05aca2b440589f611fc9df40f1aac603c20abc773279a54ea078c1570022002412385db026626ec14781d72776048c2e8823d048e04cc14780610c921df42488495282e0b8c0788378847b057c98041578022002412380610bb604cc09185d70ba2006c10c89bb27764fe40ab804b0c920a5c4bd4157803624f412380610266006c324877d06f2055c19588fc8013091c00885db0266558c3548247001200447bd89a10bb61e1c96f8973048e169c7bd41d189b2048a0afc6f707e221420aec0270479002612380110bb604cc2eb85d100c202640e880472ac65a24b9285b902ba01d42ff815f0006109c20284d10892063c004415f848e018408c97250b72057c0ae80472d12026400d8085121624dc216841929ae16122ffc0470036029c0d145b9848e0184023968900220264a7592ff010e101485984cb1c4216e2202c41f0ea602149858002867f17fc2c241d1aac600442ed82470266174403094e10c921df4441833f003608640e884052d12021c4bd433f82ee05ec0d0837904320cfcafd80f0910700442ed85d1048e04cc324877d0ea61d34030958102ae25f41b18883124525f60d0829711060054b88493d927a4eaa401c47f0cd912ee23c84ba8757173c1d5880306f125e600882471c563e624acc7710dad25463b987691a1124962cb859b13be44d2395c59d0e5624923bfc33f0e1a1dfa499c5dd0b3a0b8a491c219123b16d448449118afa022c56a860e8c630e249fb8631121f15f430748fd85c6124c3448699085a16141bc93bf28a1232e5c085070a022dca451c75b0e9e1bb244fc6bf03b52236386871112cd1f3e2d994e68ecb1d943e74875a376478c1f88f1090cb470478b83df23a1)) (q (ReplayFast.packedGroup 6 0x30841b84c71a696334c5f44c0783ae301a4a4c1d712910eae0c1844f075531a605f844e98cb117c46544e59fa24454272918a98b708b460b4c53a416280c86d49339266444a32dc02f017e196a623c03700e531060fa95a094f70da400e406380c629ea0fad3f703e92efeafa80c1018a0f420facbbf2e6215a40fa4c3f819a1b0a443c88729b530de06980d11d910416ad78104984305340a78f6e982f1abc1444c078506252258ecb1d1a152fee0cc854a97cb2fac5f18507164d2f765df8dfe97b73f440658f50962f343466a82b9162d2f5601c80431da90d3e0e38d2d03720a040eb822d069d2d36225844901862d325dfd3f72e6224c4a168288945f1abc146499d88c2117c54b4999914e1db43bb8d0c817f02fc4cc4817aade19da3dec05f089d1d7e0a48fe28e7303ac65d4339945e1eca19bc03f1f090cd63aa875b0ebe1ef216fc2c905561d5419c40a5814a267207dc5fb066a03ec4944133866e04cc19b873905be205a5bec2a116352d562f78ad4902f1e0c3cc895685bf07ec19b85db02461b9426e84d50e72091c2ea87830036192498587990c4224d416f95b716f91ce639c83368afb15f440b831106162d525dcc6cd0d9e3fa25dbcaef0a0e29da19bc3370c8d2ece3b993cb17571dcc3684ba595922a625a2c0a516892e866098c2f061a300a493c1a925f91cde493873692a71df44a98648971f17c402195ce96972fc41868bec968b0dcc4ce49b788d64c3219bc9b713764c1c4ab89bb260e08644db812309860b14986801b066e07ecab185c3013202a405780b1123204740c981a9168a25842be80d71896229428388930f924d545648af7175a2ed435283612e66055a5a2c1230986006c19b8247169658246cd8b44936f0864ab189bb136d2e06b43860a96fb18d420789c52cf65b2cba387b0814b02ac05281fe934b023c4d24b778032591a37dcb770df63baa5bbc3d907e23bb25b9c0ad014e2462184c71d06112dc60cd977892b7256c9ac4b6d9b363b9a099c01b02652dae9798a3701860f525adc5ef125d0b7e16881ab06c20b7a5acc5f115a90c2618483b296972a3c54a94a315352d168db80d31e112cfe5478a6d06a62a6a0afd58902be577a594c03f2b9d2c8e2f895ce86134cf41844b1d8a0a33f2580cca90f692bde150830d173128c65188bc295ab165475a81c4937b189c4de4ad184662d2a566d1bb07e2478a4dfc9bf241902de5ce80b72cf92b265e482a1174d2b16101820f1de129f6057804c94eb189c4b74a1d8b2a28740e04a6ba752103a407c80f03811bde8ed86c923bd1ade37b8c688c6306ac324435186320d440e140f18b9e03c445145b7821a1ef4318875b0d6e16da3eec1b90fb929a60bd93a492c3549c54c495d92ba2e444b08b19172e2e24531d46f114921feaff887f28391ee622780c3284507ee0fd87b91dc529869c98c5294b311ac1834a4f893a128428a95ea8fbb17dc23d411382264e822fbc5f70bf61f72148c1830521292e07282d88cfb0ccc0a146778cfa157433b4a498a2a34ca39ec73d1f5d29168b291e904a6431a520c505160928fe789871d1e2d28f62cf92ec946f253c224480b901648f2519cccf07da4b62517c3f3222d28ae91b92350c724892514c37526f5289e88b8fd304ce4ac211cc239217928860fb9238943727ec0e2416183020582455c69509410d3e01780e581ca22aa1a4c34f069230fa4f9c42d089e428a4dbc9f327d917d64db8a1a86cf09bc13a83672b5d0ac62fa82b0875f17d431683ae93d7091c4f5484f909e431a108c2110406445a47dc8fb218d0416225844929fa05ec0c481048c63504431849e386c2278a4fdc04513f526de2e589b719a1286e4db8bc69433489c7e8814920ed28566d889fb03791fbe3f794fc94273f6c0a4908694230cccae082d8935b08bc4d643d7a7ee4e741eb4a0da9965cc2505c6b51289250e2b9856b1285282635e9424940311ec45149fd86d209d24f4c2b713d117fe01f85fe93f700f40208f6c93e31d6c3ab866d129d255e4ab826e93d726847bd44ed886213b421b49e9856a2ba24f2c9e51631279ea88934e93cb2e445cb86191711277e5938be317d616ac5de49d3929e113a4e6c93f051d26f6a778948936f17242e28bc8935b07842c2499b88d60cf24c7c1ab28be0a4a0b0c17902c1232e2a088ca81f3081407c4363842e0d8a113c281044d25f623089b6839b1dd40e6496faace25ba4b5c56b12d5180e2bd860292f70024872495180124c724a3c01b128d24c600d89308577002415d42c180120b0215fc009057d0af600482bc914f1dc44a848a583324d4222ec45d280d206e00488a68213042445241118222206a4bcc53529851ff601e87fc81f300dc07c402b8eda00aa3f8c5930fe1093612695b48e471dc4391496d86fe39ba4afc2671b812516b64894492a758944a941ab801206aa12ec08b04d656dc01781398272097217bc01b05ed255e24c8274928715ec4d643ff87fe10c249ec4310846145421b49338fd2494a196c2e3065a0b9a39fc0170e7d08f611e9112923b2f0c1de8bc0922309bc47e8244921f3c3c10290c691fb09bc195827491f7081c8f348ed8ed234aa19ed6c912ad08d611a826e84bb589412e833c915703a40c846698cd22b6a441ce9d28fe4d2228ec5cf0f0625b428e486186c2) (q (ReplayFast.packedGroup 6 0x3b8467a8f79019600cc00490950c6a40141028a6525c21f8c3ef87ad0ffe0afc13b892f0d8602742f4902100f6091412088fd05c533e61fd908a99eb40146778ee1040a0024532803703821f7c99d90950c6a33d49a4907099eb33d4213905699eb33bc77083f120f933be671864699db0fc41f78ee119c6424a675c60f024533a612d807899c740146748ce320ae41f401883d920c933a684a821719c6415c80a881b0fc620f402283b299c741f400181cb03de085c80294d1202a002484a8a65037e1f7c99d8009200a165431e80072692182481090710bd2106c4d0842712220b8a1fec3fd20f93386470925099bb3e8c0a5902c860b059c009425f83120c1412f4915922a0cd266dc8cb21b132ee6169591155529062838a40901f18ac4074cab8f061bb25b9cb65191629da4dbd5b3048904be09794ae83bb07744db431f81620c7a5b4c1a109b60484a82801b16e52d2e1f190c288d738e4235473793d22c320d7c737035d2cf60048cbb09965b3a59dc5b316731674adf4b37ab761f8a599c5e527aa04ca598c599006e08240e1456d8b2a00242b6881a965f085c596c05b23312cae02d807896332d2c65d4a6f812a107a50cc5f10bde461a509c0472d121cfc440890692831e043be93ec91cf1bf41a69142901f1c14a214737ac4a1dec2e985d90e6d1cd62ca880e8d9f1cd436787050e06259a402c5ff268d1b3e12587348d7f00f46e58cd48403080465546afaaa61b3c36691328c8b059c509801289d75344b8644a98356558446044558d7632ca1ebc21729a1004e53783d7165e004c15c8b38802712a459d80131c421152254c3d709d6004c2ed957a87af5ac41eb839d166d0f5e66d83d6802729bc26184d9166e11840094455966e33741ebc4cb00270f5c59c80132ac62cba009c45514de06740098b3d16d22274418889511ae0f5c59c8b2d14de06742548b3b061a07341c9866f06820b9a254c38b09d606acab0445588aa2cbc53783d716720acc58c84a92e31116603b86ae88ab0f5cab18b38802711641eb8b392ac62cbc408889511ae1df453781ab05422cac0098b3b1ba2558c597877d035625041a18b2d03aa593c40286b90c8a175c087826100ee115222cca6f16320acc1cc8b2e87af0f5c5968a6f0c6a116459986bf2c86593c50c445987ae2cb453782a527fe2cac5988cad2c850f5e6708b3b14de06745fc889511ae21dc22c8b33286e0eec473830d165e29bc15293ff16562cc4aa6835907ad11666708b3b14de06745fc810d112a235c268845926862cba670d5d314de0ae45974cdd966e336e2308a6e8bff27ec2ff4817902e14ea399c74f0e65335e03a938a99ab00f40e04cd380120632667c52d02cd1ef6ad087bd03d9328600c802100f1031e02b80c689d700242754c2b8306331a1e4c3c904fd13ae2758b1890131c7433b880925f11cee296873a942732846158a129943410c7dc814b2465326e215873a97a712842b0849e9413041c090430186022824a1a4a798b2a29e46d049239246087a492c92526cd2f360db8067005d09a61348ee8971b071c69692fd277624225c2c6e50bc91dfe16d877e8e2b0c3460644c1812603941998714866b0cd426043cb879653724dcc5912bb51e860df87a1188d247e85882792139216e16782dc8e732e145c6967310b513ce39c843481d703ac04a84f3123d19f68fe903502963eaa1c3c3871372039433e46bbabd2426435d939896a332845a885051935154e19585532d8d2ebe5d791310b2244ca5d7c58f0b16162489a467d812619f2387d549273a090c38784f496f72e8c5e98baf1b062f325a3d2b125664a7488b9079168e46324e6c19101ca2732100c201225607cc8ae4b35966a2dea5b7cb1d19f2132467a8b6f19d1332667884c91a0d2b2e3528aca998f062407780be998708cc1364b698eda152a293c52716d12aa65548a6e867f009c23c833e99770024b6e4cb58356502c4604cad83aa5342654caaf001259546194c8fa7f2097c1454aa9953e2aa45558aa712da2aba626caa9155614045584bf797fa2cac5f7861917ed2b1604380c6921f1454a6448fb958a243a108c21111f5312e14e8c6098633d5c0658fd6984f03bc0bb81208273009c09c824483c7078c4a24bdb94a64fe2568cc8f17b5296e14085a89443452451090de84ff0cd413f4a118df659ea4e6c0931421266600d89cc86db006c1b6496b8a822662388c71115a1089e0c182268f3b006c4b5472f806e00cc7c2472b8b3a296a257c103095d0f0e3b483c284bb06e412e45818b021e72034c01500d11706397872a825b141409643a983760ea21b2c5c106c925e61bf8978847b08fc11e4b83989a312a0abc4cb02ad2dee6188c270a0a2cda5baca3708960b4c05f4b1d963a2dec5c1850116e9326621e9500992300245fe8ab1054a30d258ecb1d0a0e140c6824a1980122cac1528b3886e30dc450c4c8f81a6034476743c783560f1a622d4ef03be1d6c19e4c3b854a2b5a19ac74d06692d7e5af8c3b0d9a1b3c9594ae1833a5b9a3e2c10b08d61f1237bc6f723ad0d16188830f158d05d60ba8c4515c20d1454246ff8dfe0fe41fd8f28991b4bcc225862d07a9321633580ed1909322e15c97809913016c1cf4b4d889a37fc5a64c85817e253c9794c21984200ec0208f8498433fec01e8f6e86e3) (ReplayFast.packedGroup 6 0x2b1c9868755149116de57685c300d605aa2c3caed0b8601ac2c3816b95c6130c26c84d115d2156457287730d4605aa2c3c5b50bca13446e68388881f1674b0e8a588533316c3c1930b0c8e5c142ed93650b0e269c2c3801b0c8e17543c18649126a5c142ed94e105322e7403886ea8533161c9b286470f06192498585db29c20a745e285db17820a642078bc3077a131426d92728533021400d85d50c421e0c26a85b70531269eb22820d005250144d38bad053a30e24d3c9a718b231743a08c56934f269c14e8bc10e822f124d3c9f91785161e3239705003617543c18649126a4d94574930b15c62adc3418e29134e2b1c2c38ae48dd738a478786eb03f23bfa62dc78326164d942ac4b19951e115c5e045598ab21184ba649bfa44e488491d83c121bd24ee0428283127526e62838199289a4d849aa499d933a2a542318be08b7b574c4d985bd27da5a8c46045bda7c20b6c35a84db1955078e2de81e292f7021467547658eaa1d924a4c01712911dfe44987c9112220643bf935482ab02140d081549293009c62d462d835218b245fc94912dd1166147810f08b1206e35093168f73042c9a0417f8a0e05fa3bfd42728c11d8e2129748849306a4124470d8e3e26e21bcc77f06f114764df851d07d20f6c78d451da4120fd478e44ab8af614747554187830e266400e43bf84da334a1c4c62529fa1ee2005d0471fe612ac822800b20820e241df903f0bde2cbc29e8ed8877f0efc81d842700150e268048ff303e20efc81d800b2082411c7f98427078240fa005c4ab208a3fcc1df903b208e3dac0058ed90006072c21c827503de085c12b8da120121f6c97d88411d7a39941c4400b9fe6411c97087e30f5a411c8208ff304ce4c7c005803d019a1e8c03982051fe512ae17383bf207641041fc849520850efe38683bf1db212ac10b8031207a0f6c821961d05cd12ae255870da08a0fbc82044ab895640f41ec904089570efc76c9009204a07e47f9881b0fb61f9c3b1904715e216cc08088bf04f2405cb1a84ab0e1a25ec4d0856d207d22feb1a85b3204a12ac1df8ed90062002438684a916311c367f983bf1db2411c136827529da344438685fd207e15b431e90408e1b58942c282450e1a04e23b1d00904ee5344982964520791d4e099801c881b094cae843bf87e241021c4d017134240fa1c2c3bf155905ce3b7955f02e623921c1c62512f21bca0c7c6af2cb2432a09ec07500ee04f20c5c6cb014105f62278002810b02140c5817d023a0e0c0e59579031d0e0e69681c707120e0c10d8384831f02142cf8d2d038e1d8c0c787530432000c32488ac870b103400e408599da021404c8385071209bcad788bf010933b63b1875307120e0c32488c099c701d403b802e82930524009414f81625b7a089c5b5022505260a490471eee053c8464c8582963d82138c22104e1318606580d31fa930c63238a96898f131c6dd429589460a525becf27084a3c7a5bac0d318612dae0698aac82932dac0a681491fc92dae7de814b24752d9e06588828ebf1d7c0a6814b1f751d7e3af9238969f26c445a4b4d9e4a3d7c38f8f5c9013164440440b796965d5c05b8ac896970a746308c3902a2317257bcc6317960a745774ae195c229ac538829b14d92b865b18b2114ee2d9c0a88b4e94d70acc5be454992d615224dcca6b0ac626e21b8c3710012004a535c5910cf64fbc1d044f789ee3fec01a8ef084d33b0c1348ef8925b294c14741eb8aea38a40f548ef969a584a006d57d001a16e2000c0010f41008e00f80228e031a3c4964303860623ba097c701025d1f162c993488be717cc3e2433f80320cfa35cc6b92e8903ee3a580fa94cb1e2498545ff876217fa52dc05f14b527ce0cf8ae0895f12bca9c49ad830627ca4d1c94f16d5097612e8d46837706ec5ba406986222bda011c02300d1263e0dd8c8492f316cc53540fb8eae03ea0dcc1b913590bde2c2841d05ed24b61ba81ae91df1ad40ed47278d9a1c9a38dc5070c8b51342d5889304421f24496826e8c5b136449c45ed898e22922dfc0090c8912ce2598bbe8b1b521c10f455f8342268a27bc03700823b72271c4e3222e163487544e38b1e166c92b43fd8c5a11242d985bf089a138c10d83fc89c718b4979817b0892113427185b30c8e397c00e44e38c5a11242df85b304350ff64c7953683a753442df94fc827f2d2c86740cfabd2134cb0940c985c61544ac940a1a0fa02846769056814302846718ee120fa33e4050859f019241f4067906514ca16cc2f08ce30432033c2bc9064819f028467183e51dc1032683e80a119c63b842cf8a650bba16cc1f290648143424c83e80a107f2422a050c48720fa032483880a11ef210ac847908509c20ff4770804921260f8c832805d019e13dc09f84f50306511c3ab92e2819f41f484990950c722994583851108c233ea064c0a1084e3de2050d07d014241c484990050b1e33bc3ec40a1a12a0284212908e8143424c8028207212641f431c83fd1dc24014133803d009236841f1895f0fb61f8c3ef90650be217b42f587e710d21eb4433933b00ba408430583f90372025c38d908b005e03642b1855f090e4214477847108e610e425185050a02138c23394a1014203240679015001625e40e94cef87fa3b84802909303de07dc644901487fb0ff48494a6599de)))) (q (q (ReplayFast.packedGroup 6 0x6c261866f0b860b6c3448369126a161435485e900ea00bc08c84d127a21a044e48dcd0306274c1bc855915e618d41df8b1d061a39745a843bf877e43c41ec9100877f1fa4992926686f30de48d39115100e41da1bccb1d06f22d44186897e86f327cc2938bb32ef22b2c35182a118790db60778333092a091c135961d0c6a0b6c1df43338926125421a80b701de09bc2e8859d0d124efa077c6990b3a122405b83330ba21224249801b00ee01d408d81192ac60554278816b0d120b6c1bc893501de331c3ee89630b510cce00d804708da5a24440836d005e0b6c4e440b78912124cb0e849506660b6c05b87610c4654643694623866602dc3b0859d0dca587450284d92ac62e0c32e86b708c2214205bc4950b3a1b94b0e8da3140a1364199956305b6188c31a8247055e0264023826b19d202dc1df86cf0cb90efe1df90d121823fc45c790a6855f125415746d3877e3df44ee90d1218243249c18ff0877f366c3c3919d100e409a199c6e51d56167424a84d90912368c2d989cd2c3a2814650849305ba0b64aa48eab0c460ccc49881d319d2143c02384348667281465082dd05b239a408d873f09860ccc0238a3905250cce03585c30b0e50641998009077e09b430687388d9f01a429c465d92c201b4185831115a502de03580b700d9192e2cb93468c83022ca7545939916190229ccac90566312a29bc419146d14b666084cb1989123666e91e48787110c6ef8ca686ef006c49a402d84ee00b449f430787861234343837705ba14b40d0837729024ecc29c8a43276a19740428047128a016c18343c386ee333a01fc03f078514d601f956a8a6700fca564531807e1f4a0f3c03f1141058e02d92fd03cd05560d081632c2a060c0aa93ba8a171dec3674385870a11842318c2c8a1358540d0811f02c6060c0aa425984b2256c325448d86ee1cea1d1cb932b1e2be21d0cfd30c763f52143c009138102062ce86210b0900fe1d183a1007e1b4c3928287010216cc1d18da307bb07bc3f442878e520a1c3c883a30e4a1f5c3f587db10d25d8c1ee43a1850e12543ea42878da600fe1d087cb007e011c040939503de0a1c0048a030e4911be0048d9a87430fd4143c7d50fae00fc21587450a6e109c14386f90dea5dcc1e240818dba02041d087d507b61b4a236c0870112107a040c3a301020f7624486e887430204143c5090745020614386d3010212541d1408181021f52143c081074221ac421828707ba0e844368853007e10ac3a28537084e1be41e286f487bb374c01f83e907ce347c5978e3487435d8c3eb408187b60e8441a883f0f2621a43f283df050e0f74bb18080874314cc29a83a108de11b4002855d268d0e86439886b0fca210c1ef828707420f74040c08107ba0a1c1d1848d1afe58746b0448d850e0f7c68c848d07ba34ba246c3a30b3a1b949ea8d311a2e07bc0228a2c874321ac421828707be21cc3f283a307ba02041d08d2f1a32167437293d51a6207bc2c996311a2d0e8602183dd10d6210c14388730fca00fc1d08de100b636f48cc859b03de58c21d0c287007e2cbc1d98de4810300fc6948ddd165e3a9201fc7d70e26020401f85330a621be41d0874510aa0eca1d0c3a30742123437443a18e260204bb1886f10760e8437c40818faa020438984250fae1d140a585330a62142c1d1888510d25d8c284c48f0dd102063ea87130dea1f5c1d1849701021d121d1c50907461c4c371842b0fa91b8e28486e30df216441d187130e4a01149a388351082361c21486f48a131b8c37c874510ae1f54284888b10760614392485787461c4c3a286f90dc6109c6ce86f487471b8c37c88570e8a1c9413387d702960e8caea48578dc61be439288570faa00fc2c88dcf268d215e21286f50a6e215c39249cd89a232ca42bce652afe215a143c5370a6a0a1a040c0810a6e14ccbb085330a625d9242ac83b029621524d3c59904063352179c2f3178a0a7462e487f80125732048c09110fd26960d0801b279225520acc04702b2161a0aac01b00ee01d40aa4937aa7e19221b2c3751c520b7c1b282aa9253141c3bf492386ea254a485c36905cd242602e8c68920f06ac14688c091e7032c47949019dbe3214768432582560c9247cc01b16ee57ec32d83d291d30ff46e686f2810b0214525487f810a29ba3eec08513491d860428a12898302142604707810a248a375c085139903ee04280fa8daf02143ee45f7810a17da072c08501c90ac604282b082cb02140b24259810a09622e0c0850b81107e042841e85ab021416a453f810a14fa36ac085126d183e042860e8ccb0214494465d810a242a310c0850cb916de04289088b0f02144834555810a5302294c0851201120e0428664881f021447c436d810a23a20c8c0850ec105ae042819080db136c08c8a8f0986170c035801b15da1794755972d090619bc2ce8da3081e24d42d98ac709260c3c36a88dd113201b426c8ae90a522bbc452816b06da29da294c0850efa1c1c480406d8236130c0358ae702d615545749419089e01b4023818302c629da241c5e515da072c26185b70c4a13642688ae915e21dcc241849f0a2a2b9c294852b15de112453b840b10fd120e2688ae509b22ba42f285b70c4a161c7558aed19422a3c26185c308d2120c36b830f0c411b5e35187730dae237443d842f0c43) (q (ReplayFast.packedGroup 6 0x18d427b91192bce4424591824f085242c413b82ef812e0962127d347085220fcb478801057d04ee0118493090a03a40f780091422280c09d82ef049e490c470904885df002412acce12099093e1f28edb11c23cca09dd25b24960f9479d4135a94204ca053c77d0bb624da011c49104aa012c011801b084e350c05f80d90706128c3798487092a0b14312824f01d217440f780a711f204ec84692c1257244b4329813508e104ee123863502760bbc886911f225e17bc32984710b2221c4304425584aa008e24883bf049e03a42ed8023092a109c0f78635027600241db80ef031a0864177973107ca44021dbd11516b64a32177c009006e165449781c10bde17c43ef9297230a4cec9a2826b137d04ee77a8f5107823d1a011d4e10922093c07485db00463d44a9f80ef0275008e074824f09222b4421994e1058a0efc2eb85db0ba207bc00482ef27460f3c8b1970d2e62007c011849504b21334137818d09c90bbe9648ad129c207bca9f80ef02763f4488a92751b42014459b413b801210cc0c682ef04de143c2fe8435090e13e41db813b117d10d6004938703190efe248824f0012121c95c908d225a23841b6c49509224b02127c1ef049e0db423e8527090e0efc21a80d3253e0eac88c43bf877e109c28644358a2211f4293871d003613fc337895b0f36164424381ef0c6a10d42f48605116e22cc3f288b90a762d0488844358ba2175c1df847d0a4e1c7400d84ff0cde256c3cd836d090e109c01a86350b0a193c2c8871d11e223344649385267603d430280e10bde4a221dfc48708fa093c1b68c610a4e0efc0708653006a561c47843bf8c6a07bc1b68527006a11f412783bf0869149e243847d06da093c31a800901a641cc4f7907a88fb03a4127836d092a149c23e80d32235149e2138b7488fb12541b6824f08fa034c95a447d892a0db4127863501a624bc2f79290875701041d5436d892a0db4213848708fa13fca7084f501d2176c7ad8f571e9624dc27087890a1a2bca23ec00901d212541b68427090e11f438e801b09fe256c31a89ef1e9a176c49b87890f361436268838288fb07bc76f8f651e923d643298d5b10e61f9423e436d849e03a41b68ed101a23d5223ec53b1df10db631a80e9092a0db412781ef00121434482847d116e343c76a450d81a23d5a23ec63501d212541b6814b00122d3c482436d83de3b0476980090b22241445b87e52d5a3b0a127c4950bb603a4243824f01de13fc2eb85d100360db423e8a410a1a109c1d3447d8ba2176c2eb8487003613fc4ad80e9049e149c7ac8edf001211f40708a171da1149e1b680e9090e093c27f801b12b6175c2ed85d10e3a02847ad800908fa038450b8ed28a1b13fc480871d1da6052c050436d803613fc4ad85db090e093c0778b110762130c2eb85d10b8611f449b84330f162bbc1b6879b28b22042278c37911d509561b68432849f176c49b801b09fe12544ad84870bae176c2e8847d049d029e05380e90036350c226818302f6076c383424f84aa0edc24a848709fe10cc127836d88360db2127c7890e9e1d2c3a6801b09fe256c2eb85d1049e14341bc855f11d5093e27f824f009e007c01084f104de22fc12c44f19562063438e8fd701f2446a12ac48701d2095424a84ff0bae176c2e881ef0036256c23e8f8d1eee3fac96483ab1fb111f600484ff0036109c49b83a70f120de447580b118990de65208b0b0a062c4212ac0e90bae17440f7803309e21254004852703de002404c86350142400c2cc86c319aa407c3ed87e30fbe21a43d687ff013a295412a82bf00f611f434882770bfa137c1bc84228a4f03840a58a1689e34484841800902961ea404f447da21e0eac837443581963e1a1dfc3ab019614ec3f088b91fb21c74478856300121cd21d5c53b0fc64e143ed886916f22224282931886db121c07485d70ba212541d593f70c4a538400d836d086610642c286b90f7a08621b6c42506d90eaea7082c50bae174400d83ab29a253f42268067277e19b416983b7005d0eae07485d70ba20de6a7082c504b20db64dd8d4284b326849df85fd06f103a62eb85d1042e02dc16294e104b2046c08c80e904de1f741b68487000625cc20c94d1277e0de6488866c86db175c05b807700ea046c08c825901d209bc3ee801b005e538416282170ba20db4a68826f0862250c9df891110050db608d811904b203a413787dd055f250c49e40e981d20b142438003084e4e6447440e984b2085c05b85d70ba2006c236811902360abc214972311d201dc03a801b005e0b8c07486d50f3a1eea157c07700ea00bc08d849f08fa5c8c692849e84bb09741578b7108ae11846068a6518250abe22b8461183e2994617425d88ae11846008a651805096605b82e704b2046cab1807500ee02dc2e8801b00061244b91862511d2196c20c895b1b9a109c30383ab2d85096605b956300ea01dc16285db003654fc12c82e309e2107ca72802f0c0e03b44fa413981da0b8a098c8fd0cc903be3c48936816f124c05b80ef02720abc236813129d504e605b80ef04ea011c13685d10912124cb0e849500361674a70842d0bfa1caca68862504ba04e44844333818e107a077c0b7003603bc3be86850c3503be199846d0b3a1b9424480b701de0dcc1b6961d04d64ce40238247068217440f78493092a) (ReplayFast.packedGroup 6 0x123c32189792b72173c05641498c42198431287fa802300441214065803624d431293a300ca0b1a077ced11d86099476340e984ea16fa011d2531406444a000c5db2a7e0524000842702f203a2000c001024606042e88149029a023400080090046175c00d863503de01d403b84211272246425080ef02ee19fc6e68585126617a411f9325050906060a4842b085205360008009004618d40f7814d221643bc89395e700863ffa0a6c0091406493c93283c124a505260048023000218d40f7818103fe280c0a484251f824994929895f0b2a368406885f10fbe5ae48ba87ff26760afc160860b04ee0d4cad789a106c248320a4c5db000254fc00d84370246000c0a6814883ff176c49b877d29c206040008e212a7e008c2eb85d1003607fc21282351492000c20e858527164d3211ac5092d2213c489141ff8012008c2eb85d10002006c31a90ef224e3e248898b290bd209fc11f8dcd1de506062ed953f0012008c2eb85d10002006c31a81ef0302280c0ff92951f96493c4af85e904fe08d212cc0cb188d08d6945838312f2000c93783e51e8907fe0f780090302280c2ed953f0046000431a81ff1fbe3f042f788ff02f23b320ffc1ef0302008c2e88001058a10c4219848b092e283c9c787d9082210ec1c183cf0b324a120c0c5db2a7e002401180010c6a03a48938f89221617bc59490ef02f3000c224814d8ba2000400d8dcd000601d403b8ccd01de196a0a4d61f108e113a011c0011c42008a07bc01b0cb503be00d84bb067e42643a6930a804703a403b8075042e03bc2eb85d10002176c00d953f01ee0f4c44384bb12de00bc011813b815208d207bc5db2a7e01dc03a800100364c2c32d874d067d03be00081230bb6558c000801b042e002461280a71292211c98340a7814e1314265852d16060a8463740e98002048a056c18102f206246a1853e814f029c2648c76814f14b457f82a118d5020e004827502ce0522011d5631679000604180e900465a0c004808301d2008c5ea80010bae174400d863504b2573a011c009014d000600480e90106029cb4186350046020c0538001124a02b401c934710724cec482964a815b18d40748083014e000477d8905116a20f498d8ed48003029c04180e900023bd41f89114814f020c04ec1ef1405020e01180e903de020c87a8f3920aa0274492800d01a6496204ec0830046415400490f503de04ea041c0ad0046029c49285db01de002400080e90986175c2e881ef0c6a170c2168937086e4efc3c5864f010607fc3f087df11721ffc99d809d068209ac4d08277057e03dc12e8cad031903de92d88f124a90276004860b013a49a49a2920e810702b42eb85d10046000421693bf014e002407481ef0c6a43c47758ff521ee43ac5088035120a034c45a87a3093e11dc04140ad8046029c4928009000203a40f7863501ee22dc3f2880103fe3bac85590eb01a602b415f8279213502b6011800103de03a400480a7124a18d407b88b70fca07fc87890f70e3a22cc45c842d0bae174400d80ad0b0a193c33d40f7aba2182c8bd871d22ed02b62f484190c125cc445b87e503fe2842053c001004610dc0538489004618d40f785db01d20004004814d015a0bbc7fa90ed01c23bac87880ef05b642ec32c82f70c1622bc45a8869270a11cc07b84df06f2034c87542f78046175c2ed82db21763fd487680e1000203a477590f101de174400d83b710e61f0c07b85070a0a538487580d3160a1a2417b40f7804603a4775803501ed0ede87686591fea0384878800908e6141428090eb01a62aac0a78a7e85df16540ff87db0fbe21a499d95d10c1618248bb91732032158c07089870a0a377a0a6c0090002008c07485d70ba207bc00d8635091205342ca81ff0fbe4cec30482598bd209620ffc1c12d5a00dc76d414da1e23bac7fa90d521da00d4390814d01c2182cad488b4815b176c056877d126d02b6177826b0116176c07780090002008c07481ef00361224387894d21e22cd405681fe85df002400080230c6a1f6c3ef88692676122417785e90bfa18242ae859521e23fd48768d5b21d10bbe2eb85d1003609663448584827712241ca80e124bd04d63f08563265d027638e8721242900060118493124a121431a8009013a00047fa90ed21ee43d432980e1026a128c238886d267604ec9a490e8827718d4011809d01d2000477590eb01a607bc7fa848521da038424990f70ca604d4251847110e6200415f827710da4cec87a85d10012538416289250bae574421482ef215504d601180e9026a04ea000c09d004603a4000824f806e29ca000c09d027600240118493124a121407481ef0c6a07043ed87e30fbe21a43d1933b049e000492d926d0142498406980e10106128c58f84708107020cabb400181d2008c2428493001202740f78925049e04ec000904d209e415432980d3001207043f187ad0fb621a41e0904b04b2128cabb804f0f410966238800f263e10a47b64001801207bc0e087e3270a1f84aca925101a60002127cedb1e66238479d409d801207bc501824f001253841628493090a03a42eb85d10c6a09641f88efb1daa3be4021931b2bce20fc77787af0852027212cc13b09a22efa04ec00907e23be47618b2301a20274772807b04b1093e2e88009004653841628493124a121407485d703de))) (q (ReplayFast.packedGroup 6 0x44421a1c5910cee19e438e865325350cfe88c907b253e0c862cc8d96862b0c54324878913890c5652e85e482230444224430b9146121c4f84111a5e625e405fc111017d0bde2cf96ed28421772104c88d0c1d06f63f985e4832707bc0e940f383de072c2cf80f327aa07ea079c1ef0396034e26d8122806b064c01a8205041e434a01ac03503260284079859f01a600040de85dd0b660fec1f29285220e121c2ca8d9724fd06f600082e3028e03cc2cf84270856012c52e81bb131e126c267812da9420862069c2e7006a064c079842701a6074c135836906e60dd41b08a1914da2a3c29e83fb07ca065c88382f726ca4f0a01ac035240d03d62918448806b44d40508193006a03cc0de80f501c24aec243812c837b082401a87bf0fc200240de42c1801218f45b54193828e3d942138f4b0bde002405080f31df6010431e8ad4828f109c025859f0396000c07382e300020ff40dd9577131e52f42ee412d87f64afa079d11b256a165421392910bde10ac957859f009602640508193001201041a081c515aa56748f582e30fb61f8c3b58841270a03cc7ab80030872263c1e292a081e71654104957d01e6003c0a3812d0829064e95a911b0142010491682650856109c95795c32521019e0238274803300043cc874d0032048c033810d097e5914a6582ab0fdd019e00480190f32008c3c480111849006600c82c1024500663cc874d002250d4986812300ce0064023827505b6000475581cb06c65612033c627000233a2011c0010022189c011879727aa0a3c53481cb00625ce2011c7990f16000423f806714a6189c091825b0f321d34000877d0f161e243b3801127f250cc110822d0aee50d416187b9048e072c4a28047292a064c1858031062a53f44e28022862b080cb48430b84ea0d0417b830b062a1f042a3889110325b84190812b15090c565748311161d0c2e56b831115bd0bde54a8a6d15362a3449488a4858315dc23f402586fe0dec1be8c80802300942e780110d6a32ac36b8bda802300942ea85cf0002189c00d8c8f0dae101c3e8822f002209ce2bb892c83632a64576830b15a5036e2ca82670d7d033664481fc80fb40b419f902700fa3da4066842720550336160903308160cfc81380cd0b3e06c48178903091e40c405082f7206e0c5438e83fb07c23b5c814827300060ff4a6885dd01b6574c03141b1867e409c06681b1014212542cf82f7140e16cc34a85dc85ef40c4066833f204e00040e583fb1dad06c6160903309c211a4205833f204e03342cf866f0ca6126c81b85ef0b221c740d88315074e0bdc31a80010c0a178c45986c10ce90bde2f085dd0a16135c67f41b1819a01f47b4833f204e16942da83430362401a160c33f204e01f42158f68819b0cfc17b902680fb0cfc81382f700fa3b5c81b8099067e409c0e580031fe200240f780010872165406882570c7a3684b5c8aad08221f8c0a2902b10ce109420b836708ce232c819407d9fe201f42ca903680fb081400480cd006621fc1f287d90fc61f7c3d688670ffe4cec81b863d263e5474304860b05820fec03e85eb032e0d4ca0188e3088a119a19fc33f07e23b5a1c1c00103a50cfe00483b1067e0f640f7803120510de62d98292868710ac21390330ace40aa0eec01b0ad215cc0ee433fa04e280c7f842f7a06a40b481b83f92062125424380a1205e0fe4818863f001212444f7903285272ce40008da284e7085c4c641d380ce574c00482f7150e0a4c5c8819d03a618d445d87712a6e019c0d5833f2ce2224440c8343073209cca838b9717122794009837d0dfa0d34a078637025614cc34e81e68687074c00482f70c6a22ec5c386a503a6002417b8a8705262e4419f9671112218d445d877100ce0e64aa69507172e0d645c489e50c6e14d219fc29300120bdc5c881d30c6a132c45d42f783a618d4a9b827711760a4c0338009056e2aac26585c7056e002417b8a9f061e15fc1cc88dd2a0e2ac444c88a500250bde004890d0ee20e64139950715622a84b198013025622944cf86190f6a224433886730c6e18f429a881b0b55074e033800902a2558c5c9415180ce074c1ac806700120bdc9c08c2d2ba630cc19f8c0502a22ab219fc06704e6074e00481d30026541c03342f7aac6019a0e9c0672ac6019cae980091176302c1498c2d0996074a149c39d00cd074e03381a7001226bc4d58c2d26b625045318c348303096c1cf40118f0617542e7897b191e1d942fd801080cf0a4c9f682f70c8e18c43c481d3058a0d0c00d81ab0012178c0c681810b3e53f4a68844d0a26019c1bc842909a20cfc02680f686f34fb4318878905ee0024149818d29a253f4323834303a6178c2cf859d17a5074e00481d303190d0e9f6970505250bde1a1803127da0bdc14997050356096ca7e81cb2e5a1cfc8cc893c86874fb4318878912820b14149970505ee170c31a8009024623ec2618b8b172a2e44408889511ae0d0c5c382ab0ade257217bc64727d90bce22f8bf885631b6c158808085df0dccb9594ed0156076a168d4970a610b1e0008646850b05dc51a425d803609fc2d9888684870bcc3d58a94847f32fc57d82b919cd08d60048a5683ff00244794181801200c414994fd031905e64118052829b31cc137414986c20b44172405f80be2b12056c7830292006c2d08427126a) (q (ReplayFast.packedGroup 6 0x11ce00489a6871300041c4440d8b2a10320b5c5ff02d50e9600483a488d700dc43f424f808a093a0bbc18302ed05460f7815088b70ec44024401ac4a11aa180c10b06010f468b58cc882ef05dc26043ad9ff6082c83c4271ab1e074a060c3ad09aa0f42037c4f108c6336a011c1d300de2f8c8e780232ad901be200806f164e11dc5f5854117ca03045de847308b62f9c54c812b069a503423280990b560da4138445b88e601bc59380c1177a11dc5f582471316262431a878b08b60892239c47717d603045de806f164e091c4c589892ada18d454c853908e6298a060c0c1174a03045d38a99054a558c5f340c188ee2faca32822b2ada03049fc436586ca578a23bc4770732514a23bd5630047008c5e443658d7a0d9222dca9908b64c2c5e8440180122e52037cea303a5008e23b838b153214e400481ad17c61de431a84612a762254448884b10b2191c2e1802309a22f5c5df851317a20ef49fe8f4124f2100403795e688ef0e2c54c853908e7130c00c8646818311cc54c80c517a2115c06081d30e2e523c4dd919904d2088411589de88e7074c1b994de84d309bc0e942638d66145a077c0ef04d2099c1318f2a88d316642ca92b486b70d6caa640a3a2ae463c051928e888f453407f9240888b118466543cd951a2ed415c8bba8667002465440f181e2000439f81cb0f064c2c3c18a3b2e0a0ffc19940f18f06006c0788648866f0cdc022803d1f7d0cde19b90ea875f12a40e94233a9fa09bc9c38233017d030e061844707fa0f520b5c9fb1f0200ec7fa4095a9ca02540b542918fea08ac148437180320832182c009060a2a7a0afc6e704121b7c0af430597fe0ae460241678efe2292074c4ff02960c12041c0e90106059c173848f0d75059e04180030a22059c323961282cf48a4222922481070b9c04180492c4a125424785a1084e10ec1fe8dcd27321d6c57e4083876a020c074c49505cd020e0248469082e1094b128083039601e4a0c805900b61d3c3128733129e0ebc7ca854f02ce5b340744167a466288456d40e999b62dbc515408388d210940058167001209d41b880e90026020c31e8473079a0004b1b447387f21d7a234c433092e0b9a222c3e7242d0dc60b38370887728dc22586610cc630aa210c9f70a750f361738f7f1f3a080c1e68fb9092a1fa47d843cd884209d40d584c3042e00041e68e73125a23021e6c2750842002410b8f911efe00040f782e7086a3ef42d885b3129a3ecc1e687db27021f9c4608277260902de05b8b848843002c0e982e70b3a1084502961d0065108616e82e70cc616740e58fb119423dfc7ce96250aee0b647c881f317623edc2448fb9050a0f6c21087111f6612dc3e78584886b1674082442187b60fcc1fa8fb31f762bc4763441daa26202a20ad7231849104610f80010dca1674b2844078b6612d21fdc5b302090fc60fe88ef04250f4e4f982a916c505260038df50bf20fe48df40d19942305a003c14923c6001c00485110709001e00380d1237508d604b93868067016c49580192845001e86591f90b2a091c003864723ee279c019842723ae4aa40d1c8b70fca5ab403e4149800e191a068d1e3000e17e2019c0331e22001c8fb91e301a200c439840d1800e07bcaf291e3149a10e48f1800723ee18fc7d380d10a222c340a491d70822432a0a4c0331e22012420d8417084a068c58393e923e9001e8f180331e22006c00391bb0396000c02481ef0002432c0048111084e10948fc8fa723ea165406896b9029601f2088c11107fa0bdc3148a00800f47e40198f110f2e001c1068217003224aa003d1e30c7a0ec40198f110f2e44fc8659739000e15b42d9964522ce475c082844708365344ad79499277e1b5c0a44033959a00cc8fc91e3084e475c2f7853d2195044608882f6806700248658fa700660fc48fb806b0f2e47e42ca8acd07a607bc6d087df23c64cec61f8d5f07ca459c8eb91cb0b66041436b91fb046a10948fa43f18b8601ac62a43d39e221e5c43a8c5523c60f948e58a3d278601946da43cf8b2a47021e2c5b502090f06016828c877f01145ea43b78086010446f43ab8ae615ac0824061834201821d4c10d09a251da1bfc1012b250dee1c5831886cf183c294810486c709d40e94345ab5a14ea19fc04707510cbe7d48fa51f5e0eac7be431581ba1874b1d863b256a0eac94f430b8c4a5062132c04104ca570a129c25316b106c64b5854a828f25841a281b0820b178c00085dc81eb0b2c17140f38b32164489640bfa9fa041201ac035017e109c00082f7089a012c2cf801b02221d5c4a7830b0cd61ae40dd81472b42086205fc4270096167c29180f525e625e49e1801b017d00d6197833f01e600d4001859f06c60c5201ac32f067e000c2cf80350e961924b284035865e000c2cf803506c70004a43403583a60cbc2f2859f0bc614a43c4876708564d642d889e127aa15c4b9693c305ce0d040798035084e012c04c80b1015209ac1b0899b26720d8c261848709ea24545bd8ae12a3e2c045ef4363ad2e2b6c95391e30a424a8a197c33f000603cc01a836312f61d543a5832e86c74d940798a5f13890cfe00180f3006a167c3ad874f0b5e0cfc2f19365138a0cbe360842b0dda121c197433f8e9e1d6c2cf80012cf2596a197c4f7067e16441a188cf0fca28b47788ffb065e) (ReplayFast.packedGroup 6 0x2c92119c38b03a6091c0c28be90a222f844c28981003a08cc1128bba8467074c00d84db0466294ca1942338c56228c317847a830b28a40e9416b802a007c0ef833c816705ac02f80b32c3e08ca059c16b29fa191c059416b8c8e05aa049c093083d05ae0b5818483af09845b941858166017c13986671e6e08a410d40b3816623020b5c05f02d63cdc1398297128631cc52d801b0cce046408d8077030a107c3ee953103ad0a5e10d827282d70024333881f0886017c0b5829704ee09cc0f780b30986005c0f98a1505ae138c3ed87e125f6205446982bb0d8200a41a88317120e0ae405a8aa51c8a2a9a15dc0170986529c1aa82bb0c2a117442c88912ce22e84269830505725bf460742bb98021c5460f42af8c2a1ddc43c4297830a09ce79b873f00be074c11982af04dd02ce139881f01660cc41c5805f08860cdc14b8a2d0fc2205418982e90c8e574c42882bb0f6e0e8a15dc4430fd20a5e221881f0166017c1059257144e366a139d5d304e607bc40f80b30716017c004958f002e110c271833706a217143f4925684e71e2c49b40b38c8e02ca0f9d6d1002d02ce1ce80092b1e0e1202fcf3704e6017c596864703fa07ca02fc05f016509ceac780b283e702cc3338f3708da011c058805f19422cb403c801d182e08ac23b826b07520d7a02fc18500bd02ce0f986471e6e199c2368047016600240d2838483e7074c0f78f370cce11b402380b3028a006c03a802f01b207ca131cb2d22a908ee004801711820e64a838359073a32440098bf72b06239c29241858cce3cdc10d811b00ee061416e834f04d9061612381ef0886098c3ef87ff0fc220543f1883d103e09dc11d82bd05760c642e28463030a495a11dd17d048e07bc22182630fc620f416394fd04ee08ec0c2881f048e110c13187e1102a0c5c1ba837306c20d043ef87ff0cce09cc526925684e7130c3658c830b8a329464982bf16a61bf422b852f248232741de84d3192d098e72a8db12ab2414a11dc81f061a199c79b821b04523cdc03b86670236046410d805b058e53f40f7801b015200bcabc84430d1633946bd8ca680bf3cdc3338119023601dc03a821b0152006c017823b04da006c79b807700ea02a401780b10132199c10d84432b1e0b1c0f7881f0236091c261834106c20dd4345806300be06fc17482cb060625143f082e325961d3440a866f0ed20c4c1c782570dfa0984297875d2de25d2a130c5932605095e96a8c5105422b7202fc07500ee046c08c932103da15a42b9857504ae0b8c02f841f0aaa124c4d6405f8036017c2448c2a84af021402f81bb0852058211dc26b05ba0cfc1a78237859626da114c43104de02444a1823307fe296c20f41f389c60f0a0f8c923070505461b48414812b025421841118c7601660048016804f44d4088802700b2012403c81ef0142121c004891725750166936815100b24b0a0a8c111014249b40a88bb1257634dc94383d925690546101920680b30fbc95a4027802a013c02e805900ae016c943915f0b5a028401381f1240e07cc11489252c621f6c3f382e32bda05448cd829705cd08a603a81ca83e3017494392c307c64ad2013c0a100b6457c02e928700ae04447f5841f00ea481c0f9822903e2072c0a580272b32121c95d4229a40e07cc050892524da58c45d887db25761f9c07f82e905c619ac19641f186da044209bc99d06162712088d2b5026e006c95f83e107da4a1c93685b300622bc4b2280490b3e000413f8419022104de09b92be82a301040f885ad001208a4b56827704f21f6c8cd87e712361baa09bd2c307f24ad2013c59516c1005e09b8c2d002e0e740e981ab196a230405e826103aa01dc0878962802f301409b8c2d03a606ac00d839d182a06a44608017061a30cc26e892d14a607644838123127215dc11d847b0ddd005e09b8c2d073a23040a88013026e30b41ce8c1503a606ac00d862d2a8a005c0138c35145e5b141108237105253dc6054151896a04de0d581510026541c09b8c3304ae230406984db04c5095e0a8801303a6541c0d5813718661ad4a5288c0826f054400981d32a0e305409b81ab060e0c3460281d508b215ba0a8c1450356054446082571866136c2de80d304c709ccabd42579182305409b81d30d820c346028cb5116245f4a538cad25fa02f41d582570c8224f20a8c1512a9a4dac3c08c35135e26ac531963e82a30544ae9842e82a3230421785bd098a054461186b327321a54064415183a606aca5381f527ee0a345568c05183a06243a09755184504de2a0838b02a204dc00985030a0e30a461a830705f212bc74c82630692598c61943078716230209bc4ff060e30d42808c291182150409b84af85f2308c5df9415238e0ef460e42f9a82a32620a8c15105f210be2658c3285f315041c28dd9068226ca0a8c38b266a074c1a084b702a2301435381d51181054699a93df112a001c25b831b101a21dc0a88aad0542038c2688c2281c70be421780e3095d12de1c5834918160c1c1a38c34896b06946164263899e098a254c51519b1026e2838a6301364d521d4c341097a0b9c16e868705b1058616d872c826f04dc1d4415997221184543411f94860564a8240ab8342047c4d280ab02c111fe2db8cd703d9075e01781d712dd11f6365911a81d30264074425d89a2097223bc0151889))))) (q (q (q (ReplayFast.packedGroup 6 0x17942e186350032130c056925b08e616643ed87df0ffa1f9c3ff838d071e5de415f8447019608a47984259a1d646dc19b8fbf248202cc101827700120962014d0eb236e080c19b8fbf04ee490400480b3005209660af81c10fb61f8c3f387a3260a453410b8f3100a20962014d4fd023a1fcc87591b7040602cc7df924100523cc41c88051019602b492d85990b7100a60788029030a247415c8a22823b047415742bb8b8a074c0f7837b25a5047608e82bb0b6a074c10b80011182069c5c641b788d6057e2ca9258823b0aec0e98217035604744dd828c823b0aec0e98217060e0aec0e982171e620474920805121d600040db81ab01f23efcaef81230ad6057c2c6411d8576074c10b81ab023a05ec1468a0d060f1544176c0ad0245047615d81d3042e04742038122823b0aec0e9821702390aee0e982af05760b7ea68827721d645340f791b70432591492093050fce1f6c1d2904c8577074c15780090002005c460839d2b060aec05692532ba6132c19942bb8012074c1578001002e23041ce9583043246dc1c590eb03de496c2cc81bf0fc2541c1cc881500263244a26889510960aec3668318857701ac2e18408855f496492b864702210a4e36c83c9129e51ca145d5070025059e0cc8166847f095c6248c3b04ae32ba118c0b10a5605520eec2bd20f105b616787090462338a0a7c275070502ee220828a817347a48638a4504ce022c7d140ad89b21b940568001017202ec199958f259502e605c80090526122405680010dca16d4249859d2cb650bc1d5849503de0aec14789312c26060ca728437085a108c27d9549257a0c7c135958f047e314c4ff838d16b902ee24480ad00022cec0a780bb139a5d6205dc14f01761dcc2e184c3015a0004249866f2aaa237444c88c10d32252c03188a503ad053e05d8009015a0004261866f0b864dacaa6958f0f020d041b583851922004c29781990e862eca05dc0b9001202b4000829301762bd455582bb2b1e5d2a05dc0b900120a4c2da80ad0002124c2ce86e5285e125405d82bb1262337c60d8437057209acaa68cb8817702b400080092e9602ecac78016817702b4000974b2b1e560a05cc6e5015a000459d82930036124c2448495087210b41d58437011a108c0ee95490816584c00485b5285e130c2ce866f0b860abc0a780b902da0cd448a8189015e512465d40b9816a02e405d8999157905b62e1866f015a000400d84930912125421c842d08161b9459d8293075610dc04681dd0b3a130c0049613055e053c176816d05be1b4446e887b10be50e4a0f8cf085db32745678c950ee21174b46955482db1a943fc82ed1805053e3b9814f02ae1d1c43c414f80120c1c5d9816d0332005c0a78a80860f006c3528acb153e0bb6057891482db1dcc3688bb311ba05b445442af80360bb41578b13155e2b4c3bb814f015e2a0c48a8bfb087e2c0a157c2af002e328c0578741122a33da176c01b1a0e2c3c64f8c2f278e02bc48a8cf285bf02b400086e5114e3cfc2e0946885a30edc7fa42b1a49a2d5487540ad816e167437284951665027e590829d14ed019616f84951e1e02b416f82ed05a210cc78b863d14c2091c762807d1e26052c04f87a710c6006c2ce80070a860f842338f0b087216cc14b86e11c7e0ac40329612815b0b7c78782ed0b3a109c24a842b0162001c789801b091e0f8478585b3052e0e9c0568e3f0d1a01ba176cf1703a6000417642f9807a1e92176cf0f001218f400b42df9e123c3c1f683d9000e0de478542d185a23c2416bc00916d90b467878f170c7a00245308ec5084a3c3403e803b1106165477342258b360f3a094c94304dd045635a93a081d70dd417340d58bb21a4a063c4dd0736294c4a3405780120892012c02506d20dcc13580c7003a011c01a836100f21cfc65080570942046c20f814327ce5c8c24f80eb085903461628caa818f011c06380a905ad031e02380d0804b02bc05482d706c20dcc1ba836904d60d0404c842901a213fc16b9395003a031c16286f3261a009414e82b305c618346248b4315ee0b0c06a812b26aa52ccaa04025803a01ac08a812917960a640128769004504a6150819b14d62e7c5cd8ba926aa02e438c4025804a2c845e58299173a2f045d68bb5032a4d54011861f0dfa1f1c35281e6822b04541508b18822b115c5cf40c785ae0074162930d004a4e5437984ff018e2a3c5368a8b15122a3454d8a91032e1bf4a3a812b0ede02ec30f87c705a2206417681e6818f4e5400e86f3018e006c16b82c5261a13fc1718ca105b20454255806d1d560a6c3b7877909ba31e208ac01d00360b64255806d1d56130c20f829b09ba04a4538811504850b5e2bb805b128a0bfc17142bda22e4acc190929c85770764a6842ad86423f3214bc59f07f5092e382870312ce092a040c0810dc210d207ec20501f904b6578812c84e7294c4e94261884e1122119d2b51fae446c5289290813706544529361013506162888be10466008c2658273034e14445f0818517d2098445288930f922a5c0ce89851302026c72c8bba84e714445f082330046132c130818517d22f1c2888be1046626144c088a528062be400481d3003a51bc5dd822b86c208ac16f4261952e098400b8273055a2f1a139d507164908ce1198bc70fe6074a119c511133a074c11982619d46) (ReplayFast.packedGroup 6 0x3f4084809d0196049c19b86351b364d1c5088ef3223220d4275856129422ca4a4f88692222128c2b1800f08e104260088d9b1de103f6176800103a609d413480ad0032072c24c409d813a097c7c2409d90a203f47eb809d1faa18d47c2821d076216ec3ef933b0f8a3f240de8fd3015a000413480190212074a0ded73b013903f60de8ecb043a3e146b5821d01fa3e120decfa3037a3f3c3668f85043a02741f98fd3000203c41018022837b08747c2859b07620cdc7b781bd04521efc3f08851038908a67c2959701c20aba04ec21d1f0a166c1d88337045207bc04e8fd704fa070a114c09d04520074b598fa31f0a09fc7e9409d845209e41a0809d2a9a007204ec259048e087404e8f8484f30964123821d1f0a02747da8259045229ea12cc009002e096411482ad1f2e0ac454e8269074209e410b8f928563002400b821d1f0a0adc50142ad843a0ec42d342598562096212fc2031f4508a61568fcf043a08a41568fcf043a097c7c2821d0fd2366c0f789d9048e17942de857684b309647e742b1843a0ec40569610855b136c15642af890a3f32156c277043a3e142cd83b1066e00241568fc5055e07bc0e087db0fce4c147c98fc5043a0ec41ef945501650abe10e83b10bca02ca156c2ad006208741d885e52c210ab610e8f8503de2efc2588fcd17623dba12cc2591d9509fe10e8fd7008a39b413ec7e3107a4c6c7b7425f87e63f4a12cc3f5043908a61fa8eca843b09547e7821d1fae08a43668fa284533f547b7821d1fae00dc7c2853b0fc222e44228fcd1f7e19dc38e848b1fa108767c28f6f043a08a47b7425584aa12547df42559f0a3dbc7eb80371f7e121c156421d843a3efa114c03700120e5210ec0e1091e3f320fcd39d12e506f61d88436836f184c98b41b5871217920b6c5070e4e229209ec01b027a05b49d34191843e0fc44ce417d8b321082090c4db0d2a04840918a530dde228c0868af102f905ee26d817b09b606440918a530396122c03a8425297a32320c8c123000605ee24b86ee82e30ed413f415f8cae05c4a4e415d815a446a09cc33922250476171855102ba154a082d4d1270d04062e285c9004503b6004863b2a1d03462cf83c4816f167c082408d8c8e08747a9818480e71b6c341893b04be0f0202ac3ad00f900de0f7801111f6072c1084029a8f20642008c02900e6015401b85b3011a00442ce80b70bca0344b98916311460a3a068c073005200c401b8055011a02dc2f2811d03ea08b45df87ef079629f450540b7806e01540468018802317840088104811b01540148bbf006e0de4258925121d6496c00488e1209901ce0468055023a02dc9fb822d005201cc5e680d921d607bc0048395209901ce014803700aa04740398a7c816f00a4b98808d805200dc02a821900e70f5cb224055805200dc2d985c3077604748db8139007e000402a806b15e2100c426889700e64b2c21a925b1d461b3436381d724a62fec269974a80e746dc09c8037005200fc000805515e20834080914d0a320bac8d2805d2c8a006c03b94bd09aa03b42c1865a80ab04e401b8029236e00fc000811d0432568417490eb0406057c798846b0fc22054189838d24160dd40318361047e006c5a281d7062e1b042d9812d086a4e3492c925b2e961b3438e8166807f00c46ff8752806f191c3db803f24ae138c01b90eb043e047401481f5045a07bc00d8ce31af6413201fc029023a00fc02a826d04ea087c10d8d112b420b2c16e4055823a01544f1843080ab496408e826b22e217c487587b7007e07bc0049324807f00a46ff81fd00e500a602a802924ae191c3db8037830a081c87540298052015401b801d037a047201bc2c50b86496402a8029023a388c8db803700d60834ab1930d229a023426180b70236046492d81f10812212442688db007e03c401281b4807f07e4011814701ae1b14034803f04fa2e72046c029058a558c92994db1c42029c34a80d0806f0e4409980550052508c00f82c502263cc48db863524b2047400480ad24b602342b590eb122200dc59887df267608a2046c13300aa00a416281132742538416683770c1e2cca02ac0b3023a43ac8db808d03de00a49208009041a057c8a681bf0b5a01543ed87e7088e57b41759171234a05ec1b0826b2eb505ee08e90eb209a01040f7800902be06fc3f19385003653b4ae4925101da338a09cd58f02390236014811d011a02644ab4109825208d2046d25921d6002479880b3248200a47df808d07d2494c056925b02121c7492a848504a9042608e800101d60da4031408d83de49648758f3101660474905826d236e1654004803703821f7c99d87e1104a00a492083e9071a494c056925b0e3e0d5c18d95b70bd235b2039c7b703090146028818302f6161a028c289078238a42bb4029816643ac02881090052047412c8f31036e0e443ed92fb00e602bc056813880e709dc08e8009045a023403941398012496c875904d11c2494400d8139005d096610b82de80e745c4469924c80a343ac014805104ee49048db8203209a0e943ed87e7260a2cb48a64051a36e00a492c8009248243ac79883eb24ae014401b82030b2a07043f187df07221e8c99d80ad00e6496c12c863505721794360835084b30024114c905117a0ac2014cfbf21d609dc08e91b7040600a412c80230166)) (q (ReplayFast.packedGroup 6 0x1c7407681ef04c50156002805504220af202ac0050082163c02a820b23c23a4c8f540558b1e00140ff8041111e1f8445c817d06864a7a002c07d014241dc83c90731ff601542c5936d118a233c43487e5111e4fcc0028c2100221a4421384e120cd072e0e59116846b07742c781ff0d960c848f041ff9b2e4a820c5c18b00f9072e23e90c682f711b40488432816b111457540038092072c10b859f0006000419394d102f60eac14b942f2dda09741308293082e106c21289eb04a205540ff8273016a121c11a891105210a4e0bd80030396000417b4291802e2aa40098333054a560c5f98bed12da2fd20bdc1cb0b3e000c26d817b14a60a44149862925e50a4e12e81c115e2522c22842918ba6136c20c841b038206f44e78278850f1094379427f8502251a0cdc19b14fd093e1df824f05a105c639b89e92d75006e00d817081e3006c078427d80360a4a13cc01b19c5020600d808084e7006c139424b8036092a134c01b0875097e00d85368413006c104425980360bba129c01b0d59094600d862c8483006c2af4235803630aa119c01b113d08a600d8b448447006c4d141ff8036274a0edc01b13a9070600d8966837b006c23d411580361c2a089c01b12a9044600d81da805f006c01740cf80361612052c4d70bc9023657894a1043501ceb1280a4807b00f42da8072807b0454089400b9dd23c1c101800b0fd23c6a005cf2b011a0bb479681111d8e099c7908595007a002c44d8d5f019e2df2088cf2b00123c8431e8595084e3c7c9a488b70fca3c1c10196310015023602f8111037a081c79083f7011a091c79586390dfe088c21584950ac23c9c79689ef1e4506f613a81118c8e017c0888f2a81df191c0c240cf81de033c763418d821604749d54169899a38820aec4251e19053eae4911081d3272c21840cf84ea03a202fc05f083a191c13a815c80bf053c04180cf03de017a067c14f008e020c90890e12452589451980b300be11b402e802f0016046c16380cf176248bc25880c3081d053e91e814f0c8e3ca487080091ec6005c49782750bde109c911415d9ec6005a0a7cad91e510476751811d0212074a08ec1ad1d46068408e95050012049e01c8647031a532c106411d965e191a084c001043503f608e82e681e301dc0d489d48147328436c84a6808b179403d4033808a00cc03dc031016500ce01c85e5015a167401995d314a6061a022c045149e180c018810d194200e4a5f94dd0eaa1d6c47a82d905220d6c00e40458022091c0938043008a056c427843708b6366c41d9117223622e46f48653090a4442022c0b3008700e426d85e4807301ec0218045006e00e40e282470c6a32c488d911921b61c7c5c0407b808a08cc01b4043808a23ec3238045015a010a022c07b008a00e43238035029d011632382c70396011203dc1c5048e004450191190072191c163807b015a39a400c803f047901ee00881c5048e18d488d807b0e3e32c45c0407b8072436a022c4950245010e1b8860c8073191c0e282470c6a011401c809d01e203f40219119222a3bc488d872f120a22d43d6883d0c9607fc03d40438c8e00e407e809d038a091c0de8469006e33543f1804300f6052c4d84043838a091c01c809d037a00dc32380fd08d233543ef933b008a18d49569349251a00e408481c5058e218413440398072028c1d881c5048e26d442740398146071413580452232445485885f10072010c7fd4039a2320ec432386351de200e4184815d1de5028e32382c70022072c09180370022071413580450c8e091c0568427090e01ec05181692231028e0e282470c6a11a4b5687db0fbe21a499d8229251e4ad495689ed253d01ee32381c5058e00440e584f7006e0114123863520ee3fec83d8a1d0141011603d81c1038a01ec1358241046a166c022846b0fb61f7c97d933b0852166c1d881c5058e091c31a82290f62264405140458482011403d81c504d608d412386351eaa2d6478141c18856004203dc24100f6191c0e282470c6a027407e81bd007a11a40088037038241ec3ef933b26921094833424180f63fea11ac07b1ff6071416380f10c8e072c008826b008e4e5403d901b046a09043378024846b0b1c32381cb0022011411a407b8c8e0714163824700f603c40e5826b0022366c02142418c8e4ad493c80ad07b64a9a11ac63504a5010e32382c7039642c488c8011008607141238635164501ee0e282c7048e18d403d826b085610a400882352232442485887f104ee247c6ff8a10846b0044119c1c5048e366a03dc647038a091c04e80fd00f63d5488c92b5037a226c00887e3084a1eb49478c6114a901ee963864701fa042404e81c50c6a08d40088037084a08cc120895f1b4217a42f787e31e861eb4143807b270d09062c892c7013a071412386351de22d9c8844235821202740e282470c6a0ec40de843116522c8c2f482352161017e023939500bd08a69a4840d230508769a4928c837b0b1c08483b101e204cc6ff809d1cc21ec2078c1bd0c8e000407883ab0e7e072c19b801101fa042404e821d1b363fea10ec6351b36446488d870d2bfa436c59180df216242f41958244837b191c07883ab00021cfc084824704820942084d7050c8e06f40e282470212034430b41c58706191a0dec64700021cfc0e583ab006253f449e41098022) (q (ReplayFast.packedGroup 6 0x2eb435282e7001600ec14e82a5030a170c0158e69007a008c3378157035a090a021d77f12ee1a9c2da8080807f00ac0e9826d29da00f41d58244807700acaa6803b005600fc05682e6807f00ec00e81f1008600ac01e806700ae2cfc01f8297054d00fe015803f0a39019e00e80430056074c0d68067026e00e202bc02b0156074a021c03b00160a6c02195a300ae07c457740578086568c01581d300ae0474039405780160a6c01e804315da015c12184cb0086002c14d803d15da1da402b8243013e229444887f7112a235c01d85c3005601a4003820f028e385c3a886a32aaa070c3378ad7169a083435340698086002c14d803b007a01b403480d103f501a602195a300160a6c01d802b007a074c099803f038e09b41108983036a2b8a02bc1ff008700ec015803d1cd2179201dc03b0056010caa68a8e808707f401581d329da3bdc033942503c6079201dc38b0c8e0072005c03d00162b0401d802b03a6010c7348ab7062201a40a08ac30b96015c02f822906a629c2034c03d00162b0401d802b008639a455b831103e22b0c02b80691bfe16d40688865086a1512034cac11cd22adc18881f1158607ec02bc1ad023a2af45848a708017010cab180690076002c0fe80570a820acc015803d03a60eac39f8b4b04da1a9c1224069807607ec005c03b00e200ec15981d30056010c0348117041a002c0398b42801700ac034820d001600ec15981d3007a010c9d0811703662bdc2da834d18920b2421a82e080d3191c021406180ce2caa02bc03b056600ac02b93810136010a02bc0432ac6090a021c271003900ee0e9958f00762e8c544846100ae2c6c0218187003a2e74544803b1746067401e8023099654f444a889d10ee203441881a1031a2e640348995068e2e6c071811f00c2028202bc043030e2e74419803b174625a44b28a89007a008c015805702fe2e6c03482ab05921d5419d83012775010e00e802b12a500ee544802b2702010c00e402b83a600ac03f8a8906d2007401d8ba300871e240218038807700ac0e9807f06d20dd40c3883312d22594544816d02d200f401d802280ff074c1b4816902da037c03f82a103a60dd457b416d8056074c1b48373038105a60e983690056074c1b0818081bf00ac03f82a5030a0a8401e80232ac625d44b880df0076090a06fc02b00fe0a940c295630542299458c803880ff00f401580230682074c1b4837306c20dd40e08a8f0302061c3ba86fd01be2a5403f8153832e1dd4448882911ca05b41c940df83a60da40d6801c80ff00f40118819038651b434e86a5058650d4545402b83a60da401e81d32b4620cc1b9836106ea072c01582b30a722d0c57b8c4900fe090c04dca650316315a03fc9c7138600ee265809a8057072c0e9837506c20dccad18341007a29c455b8ac3156a2b04489877506225b140cb86fd025620b4417882910561fb444c87cd1032230ca30946d041605a4121850728d62294a9a8153005623b499886c90076234403f80df11b217c433888f703920852105cab72d8a20bc44c8829032e00f4560877515761a8c29a86110bda2af4b4e85c305e1072e0e9837506c20dcc01e829b053a2bdc04f8ad715da1da40e587510d46070c44881ff0552090c5db84c683ff06b4ad141cb85360a74086803d15da092426882431c2e051c265800683871bf41c0881903ce09eca3041c196362c841508a6c8317115c01c418797962ea41508a9a83032ed45cd82a1151902865188a92807b074c050803d0fe600720a7cbc305722a4a076c0ed030900f60e9803d27ee53440a787ef045e07840de403d807a061c5ab8181006229a4b98828e830300f45ab80b30302048a0c3c14f007a13545df817d892a02ca0a7c03d0253136c37740f3a9fa2f3a028c4d502422efc059403d83a603cc01e826b136500f601e81d31d0603cc028803527ee02840fa812909ae0e42094c0092c2628446cd801080a3074c023805104da167401240ffaeee2a52079c1d301a600c4001826f025253f4116893c807b0b8c2ce80ad0d0600f4016892c81db29b415c8b2081431e0c01c879926160284ae9829905360acc55c845301bb4d9455e40a180721e0c98593651389010e22b879926162e7a019c0030086074c019800f015a010c52980390bca167401c95d327c215dc0c34043801e000c00881ef042e32c402180a10d8203748639119213a42f417583b3062e204c41b40dd80060f7400840a1815a0282021c00f03de00e40018043015a0044050c4350b661fa411e40438cc6085c0e085f705b639cc13683c6801f000c008800f008607bc3f4800f0086085c0f78003002232c488d8ffb213a4c6c41a883f0fce1f0c05090fb01fe4c14174891f0192053a050c00300224c6c41a88691a6e2bc414a9110801f000c008846f00060044050911b001e444a050c0030012213a007c5970d9a0ec42618cb11b024d1c41f879f0fca0284007846f1ff5003e337859719624d1c41a8841076257f4007846f0c9e158c11e82392c8a10e420991090832070401981d28143130c01c85e5148e07bc0e1823d2c8a0c64a68838b259501561d88037000610ac956911501e64aac29d87df2676037421380090439001600281dd039608d40c54005800a015488a911b2222445c2c5936d119a231c46493850f2a4cec4d4809d2232) (ReplayFast.packedGroup 6 0x46f2012c011001600c401e8025015a167400c85df0f0e03ca012d1c30062002ca7e8001048e4304173807d004a238413784ed2371009e00d8065237e430410391c10c76191c0c2821b001238cc05981490ac2023403e84a32d5a1f7c99d87db10d201f48dc80e1238225442b184708037019401380510082020c00d84270036019c037401b800601bc0f7801b01d2001c35780690dee099c048401b8006191c04e961301ce0ff405c83d5019a18a400d40cd95fa584a05cca5308950276215974880df01bc21580ff2e92109c024807980f2039cb09406f81fe02743b1898d0006584c52994fd089e32f421283b5082e1d644ce827304025bdc037409d81d2001c00186af00d238bc37b4083800e009c03280030106027405c8049019a0c2c00195512bc206b4a7940cd819a1094ba49612819b2634a7e800a813b01940138083000e000c04e80b987f2476a04ec065084e019e212800700060fe416381552e9219f40334083800e000c04183f9219d020e04181ef00060332041c0090b2a020c31e93488123165417c40838b2a068a020c051006e03648ea90c70006479c03e8041010605140488eb70fb602745af91d5000e03f42478497238e47842ad91e4813b000c8f390c700fa475404181450122001c1f391c701fa47ac470880923c2122c8f24091a18e091c13380b929d60272041c083218e036c04e807d020647ac048871d00a9040e863807d0082000c8f38589024a58c2041d0c701b6027403e800323ce16245af842b23ca099404182db2c0a467a06cc003218e00dc02880d923d6109403e80410206047c092d31301c2123c8f0411f9b42109c04e4103884e123206cd1e7006e001c364842523ca1c74048d0c7102e01f2028c103023e0144863842500fa00dc8f2871d068a158c2138a7904a9014608f80030122433c21384251f5647f438e80508123047c0018091131a3224213863907c604fc212913b03ee0492048c63901221254024800303de0f8c2138425024a01742438511048200bc03e80d9065e391c163806702964332092c13f1f4247341338a66823f12540248003240a47ac1f18427084a474c7d79201272a0b1c0aa807d029614440334103890e124424a80030206041e01b800482071344a5c811901fe0124b09817b076a039c1fe8c8d005e088c0c1955c81ff000c323402780ca000c90191e9004e0fe400340fd80ba123c2d08a530d7609f4646402780ca47a40019203092a009c07e898d07c6474207ed0d100fa01040f7853b0fc64e1424395c923e101967878f1701fe3b9c03281031d8a03f478c8a3f00a23c5a081c2d71e1203f40328f19147e3c5c213807d1e1a0104004959c81ff3c5431c80ef843e3bdc07740fd85ae3c242158ee71d8a0b5c7848f171c5e057207dc5d30d621bc2071c0e306ea0002071c03d0d1e06ba06fc107184d03164f480fe803b00e400e40858ad6021205ec03d28a5009e0138f6480a7014c00540bb8b860c52055c35302e5026e0b181e8812f134422a40858af6097a03fc26b0d5501462ca932d026a506a009d72b03a50006000801300a2025c0e982c700a2004c0e9800122fa06ac004801700fe4fdc14680bd137607d413c96d125ba02cc30e963b092a0e9417187e1059e564c40a82bb168d01fe0e98001043601fc26894a080ff004c0e9800122fa086c1138085083e05dc0be82e280a3004c00081d300fe287c028407f800255ea009c00103a6002400984c30136027cab1839d0732574c10f806b070a0a2c0048017066617141ce9583192201fc4528507112a2244449884b10321f2472c84090142267ca368d931325027e0e288c08137004c0008a1f03a5004e0008013034e191c46040858002087c0e940138002191c0008009002e23041ce954d2ba60544848400183a600240008017013e0e74aa681a726d60e64ae98767010a026c199958319220e1426580072a0e396411d8013014218dc5fd837d0dfa267c44886c503cd026e042809f034e06ac0e9809b024a085c496409b83a602140d58189013502160e9809f0356021405580bb051a085c4dd40ab815a130c0e9809f0732069c1ce80090002005cac18c912a0e396400988a5112220640b780a1801236dc5504085813e069c72c81d30356027c042936b0e9a5294a2e820d261902160e980ad05c6027c1ce95d3034e0024000801701fa021406289bb087a003a042c1d3000250bc042409f8012074c00080170b8606ac46080a1120e32d4147809f04420c140e38217098602b49dd80ab273a0b8c16180c901f613f430782e725a60d0435282fb15463024608942b103a2084406889905fa59c40818c1309a6303a055c0a103a6000448388c103560a3c10b8306814326ec0e980011182031400480172da200ca04fc1d3000223040d5809b880a0a3a04bc1d30012191c10f917d00ee027c04d838503e606a49fb844d012e076a04fc0090c8e005c2ab81a7082a424204dc009002e4b4c18285c523ce4a9418684c90996303c6a98c1280cf120422f806680ff06640ca8aaa80e70aa44f9819b07a501b6231845f15d101a639e8bb90949019e2308a8080af141c9514043915a584a01fc411024500ee0a184ef09e500ae01e85e48017002c01d82a5053a0614323803d001600ec14e8023054200ac0e982a5030a39a401f8cc30086)))) (q (q (ReplayFast.packedGroup 6 0x332001c0310b3e000c0a18219007900c606880310af2021a018c087015a0b9c00c803103560d8413780bf028100c62cf80d1015a0b8c00c86e7022e16d41048367012600c2043c003024501c615982b902a1018601e806080db01b405a4061817a1444045812500c2022c038802512fa118426583bb2976225442596d9076202ca030c11f004a022c0048aa315da021c1b9822900c207f2043c0cd0a222ba422f84cb00122a8c045807314ee0bcc44a88911126235c43e87c91186021c14f8ac7156e08ac56b812b01760dd40448bb30cde4ddc28d84ff012a2b9a044c4cb05e6224440c869d0e8650d41618089065102ee56b8a77019a1ddc4908aef176e05d405d40959c5203342888ae908be0024551808b06ea0d9456b94f50816203c200930d02d607840678697073e084a045c08b179600245148b8a811714440a880bd0d82047c5478463004a4ac40048b8b01163a8c590408b978a054405e86c109962a3c1528b9d00122e2c0ce871708c6051444988c30f9222444ba808b0c662ed2045c5070c02022c64380951371028e07480110fd2284203fc6c100fd024e12585fb022a1942047c08f012501a6080806908c2028a061c6210d06039a05dc6fd01164d545ec85ab26620256350869f262d022e40c877726aa1bf4a368bd90a6a0d342d58723272219540db4089844209b2043c6a5061e171c4ac407f8b9601e2037c85d0935017603f975a806f02a404a402f80ba00dc1d8802f02b6012a02ec05d006f004400c8003222600dc88b405d805e0ec402580330272015608d97230119012e05980ad047900de01b85c3067100de01780192226109c1f380fd21f500be019963b2236011c0198ffb222e00dc008801922261b241f3805521f613fc02e94b909361bbc034811d08f211d4017806f0112021c28182d5007500de1d88033008e02cc09c805d08da00bc268811b05c657a406180e4806b022c0548087027d006601a8019085612541d88037090e041c0ee80bb01dd00d605680348033125401a804b084e0004054851102b203a400c844d07fa046c1a5812100a608cca49401f83aa0344000826f0b9a5d6a00ac015003e01d408940a5899a04b4052410188c6117c58740798202054200cc01900f1010e00c8042814b0064052415d80322972022c0190089056600c819082af00646324155803208fa0a8c0190309016600c8058829b006412b40178032005a0a5c019079902d600c80b4829300641604145803206c20a1c0192ca1050600c814c827f0064483413780320e1209ac0190a9104ce00c81d6824f00646384125803205c208fc0190be9047600c83d080c700640314117803224aa084c0191339040e00c8b1681ff006452340bd803202f207cc0190a3103d600c974a81e70064b7c40ed80324b2a074c0192c25039e00c878e81c3006456e40db803232da06cc01918bd035e00c8c6c819b006457540cb80322a0205cc01919a102de00c8c7a81470064589409d80322c5204dc019157d024600c8c508107006463a408180322d2203ec019188501be00c8d0080d3006468340678032276a027c01913ad00ee00c8b7e8073006463e402b80322c1a012c0190bc900860108019004a2d941598a80804b0adc15a8a7680430064076401b805600660108019058a4c3200cc647003600840fd801900ce06b401282c705ce00ec01c811718ce0d84b95806f1706051c06b882700e615f4230871a807306b41638159007100ee16381ad00ce006c0108133016e16c40fd829700fa006401282471ef64b7c2a881f880430084163803b03be002a01dc03b003655440e28021004a09bc00c82c7001608b44a282e314fa0ee416681b8807707140338021004a09d41b0826f0036006416383ab01a200eca118025009a03d44de403b803e077c1224021804a0714137822104ea5cac1b08c67022e006c00c8067035a0b1c01d857d1706051c23080811dee3aac32f8021094d00ee16392e5003618d4032803b1dee01a40658c308077006c03282c725ca009403380d10cbe013c2f380f92d01006e16282c719420064033801b261a07142538eab0c8d006e1638ca10032016c0f5801b094e074a00dc01b001206b41558127058e322400c82e30236328408e873f004a09bc0418281083e0e1c01d88d48107009416387490135006e00d83710c8d006eab18009058e0064033930d0106006c04886b6803701ac00d83ed0071024603381ad058e028c3344083aac6002408e8067035a00941638007039e15f45c186b7028e319c13a826f06c2118411080808033019c0d68025058e191c1d58435015a16cc2da85b10032020c39f80092ac64c34a6d9387184a1adc003408385da191a040c0d70b56209a037c067026602dc2d882970762091c0d68025058e18d400d81fb00fa001c0568039259227141f2806f23a2430c8e98a1d239901f62618c7e80df0a5c1434069804a12e2028c5b307560202012c051058e011c5968ca10049019e163803c80a30b1c00580510c8e02b400c4051858e074c00589bb13a24fe2020cc07128e0b4c34482e4806309bc000402789925de2012ca750015006e032801b004e14448608225238200041238011004a07bc10b81090462584c31e84a929a201f4b5688070fbe467499d93490c1618248da87170bd2106c66d89110852) (q (ReplayFast.packedGroup 6 0xb741718123068219bc26183732b1e0d841ba80610042052c9a58071032e267c062938d124e053c0a3801505e900360028123000a002420882e28013002400b82708013002400d80190019006e00d801706c5006e00b80610012000c161800506823bdc0a881d3017a01c4114836106ea2a6c536814b0dfa51b440c815303a2031200bc0090006006a005c34f136d00260058009000a005a005c01b03a60024005801b05ce198c00e802d25ca02ca016c2e704da1a6c0dc401d800a26ec34d89988037001410f401785da0b9a005c00b000a00fc173800985b6001409180110002005c00e801b0012274400b800506ea0da41b98361001200b401a8a7d02c200e617f8110805b13fc00284c3085200b49fb81f509b2028a016c063026605540b3976d01e9007600285a3043e02cc6ff92e517ba0b340dc81d2802f00040028219137600244e882890015005601e8078802701fc05e4011800a08141018064801b00140914009800a00240f7801b1ded00262378009124a286c00987df0ffe00140088431186e00340a4863d11fa09bc04382be801b249400690548027001412780051e723b243ef87ff0fc61eb4004801108624dd41268c37002e3c0415f88fd010d00162888001002a004c0168047016202a4ac7801d0856109c00c828514a6010401c8633089a03a4033807522fa16044a385a110ba0012020c3750d32326a01cc0190056563c01c85a1091e03f43448273012e03a405380f500c6015c099403985ce0d84029401d802a01ec00e8015005a011c10d804304d60a042738040803b005401680a9003a0dd416e826d00160dd410d807504f204f411b401dab1e004c01c8109003900e601c802d2b1e02a4058827900a60d8442d40398d2a00b400a89d10072010e0fa80b280730b9c1ba8361005a02c4ac7803900a500b600a801304de27f413a8c672e560d84021804500920164116806b0b42125424782db0d12037c016896280d70b8c03383b5009d019e039815102120314010814b0e36049a02cc27506c25cac63389fd00a703d4076806302660554265850702cd011663389fd008609bc00a8957045e011403d80150436076414180c30d36033a022c26f0b460b8c022804f845a086c13c82d304fd010e13a836104de0054015964d00721a0cbaf822f005a06f412d804304fe00f2021d4d1018224b201cc015025100a613789970b460b8c098848303720bfc0144037949e0dfc24e402baaf6046c0904015802a1a5400d8015000600ac26d88aa80570b8c03b821726ca1764004802709aa0234019815d026e5344042961f037610a49c3402785c601dc03a88a3000600cc0ae864d01ed005600d8003004e06a46a98015015a294c078851f27ba05943a5890e804f009c009801b0012085c00185c3006604dcac78ea300da01cc01c82e7068200ac2618119023600dc13c810f01da5de407c402b801224940df87df267604dc173837506c20d04ac7806d01d2001c529805301ea04cc15082a3029a018c9718157015600ac2069349025d00e6056859d14a6010a018c2e7000203d42b2836106ea27cc09981550e36018a013c01b042e534428880e90065005600184d92ef9004e01c8221004e00540f7806103a6080c15982b5002609d41b08c67006100e600a826f0325009e0f78270802b07bc596801b03f9001e2888027000e022c04f8039002a0d840274015804e001c0458015013d00e601c802713660222027c009009d00e601380070072027c00a8c62807339cc04a8027800e022c62e4007800e0164049838b01e9001eaa28007034a00e401382b9158500e600382b914e1009e03384d9035252546a98007032e0d4c01c8ab315761714013406780b20e2c076405980b2001c0048c1880b301641b089b280b3016400480e3009d016600382b901b900e615c800780b2001c01c95450106005600587010125001e38b8015013a020c003807d0216092200ac00700fa1c5c02c800909d2020c2e6804e800f1c5c00a809d016e020c18684d90492001c08684c901ad005617480590016019c3c281a909ba03ec00a81ed14120e6c06a80cf043204ec13c406780121c5c033808106a61dbc02c809b0106141c0278461289a224c3e4836104ea02640af806b01a5019e5b481a50106013e04580630142024405a80bb0136013c033831d010102ee04580910dfa02ec23282b916860d34283944d1122224c40c88c302de19bc9c840bb811627cc0488a7108be1c6a05acea30143027404583ae8123055404880a1013a313c3c684ad0169028604895450126313a048c09102aa1fcc05040b580122fba049c0b5012a027405d809301d6027a049c2b9012502ee0758058816b1a6404ec0950112018a04ad58f073202240048bfc81270224561800914522a72044c0950112002454e4089812a02247518a708113025404e958f0112024a04ec199033e29c41b78ab6812b0254a83809d01d9027e0048bf0813b027402c80950462002a04ec09f112a235c2e2809c813f132cb38409d899602543b69507013e0e5c0059507013e1b4434e86a504b203e204ac0950116322c0404095811606742308093813e03b42838717026a191444a815511ae0d842e680f92e66132c35281cd1756171406c408bab1e0002044c45f0135021e13b95ae8063032c070809d144a) (ReplayFast.packedGroup 4 0xb8c02d80390236002a007c00f05c6086c4e8846d008e00e462080b2801f0b9c1ba821b00b6242c003826f011e003c073854d086d003e137821b000e05e42d182e706c20b8c01484830085001e01e8011000e176403e800f0006048c26a812d0059001e008821b043e0074015964d000e013c00d8252802301942e98027043200440d484dd09d201ea008c027043201942ec80032ba60044709839100d602b4018401180ae0044026402780ca136c34a802680cb086c10f802b2c9a0c8c02b8e130165015e2f9813b0605003e2e982170082015c07481bd001d004605480af060500362d08495084e001407e826901d10026ac98069001a00440048c211d2501661f68064808702041658074800f010c003405384ee014a027c04f000d00c613b8030805f09dc02c4005800a00ba025c0050095017613b805c810309fc003407f800a04e203ec0c7000d01ee13b847e80f300140c740778966001a03ac277136d01ce0028bae80db07d4003406b800a1bea032c0050f65018e8be800680af1e740034045977e001a020d4d1000d00fe13b80ec806b0014b1d402d800a2842011c947000d008600290ce803b0764003401b845e001a00bc0052249005600290ee802300147fd400d800a4442004d11b000b00340088151007a008c0e98009000a))) (q (ReplayFast.packedGroup 3 0xb9c1b0812301fe00da002c00b12160024001800705ce27442b2836106ea0014016806d014a014a002c2e706ea0d842b2800701fe0014006851100a50036020851101d1002e0048003000e0b9c1b0800b009a0864137801f00ba00b4064807727320112005c0070756000c07f803304de023c082835d01d1002610f800b0012001c00785a1009214443448a5300460034017400f80fe016400b83ef0029002e004849500aa012a004c0730016242c00382e705c6159403c834106c20dd4161803f0206018c03784ff006a00ec06d80b90dfa0c9441087cd28ea026428f80088017003c00c826f011e09d41b080490436) (q (ReplayFast.packedGroup 1 0x563c7518061017a0e34038831100be051c1ba83610216092403340058006563c0094003800e0024001800501e6014402540058012000c002800705c6) (ReplayFast.packedGroup 0 0x1000e000c01280050042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36662 : (runProg 6 (evenMask 217) (s36662,get4 s36662 0) p36662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h72 h76 h82 h88 h90 h92 h100 h102 h104 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u106 (R u90 (R u76 Z501 76) 90) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,(R (R Z7049 u74 74) u82 82),(R u1 Z3 1)⟩,⟨Z979,Z4470,(R Z7684 u92 92),Z979⟩,⟨(R u36 Z1839 36),Z5344,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2764,(R Z6444 u118 118),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z201 1),Z3739,(R Z7159 u74 74),(R u1 Z201 1)⟩,⟨Z1167,(R Z4765 u72 72),Z7788,Z1167⟩,⟨Z2121,Z5587,Z2121,Z2121⟩,⟨(R u106 Z2994 106),(R Z6640 u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z529 15),Z3931,(R Z7261 u82 82),(R u15 Z529 15)⟩,⟨(R Z1388 u92 92),(R Z4891 u72 72),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2351,Z5866,Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6783,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4241,(R Z7459 u118 118),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5191,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6160 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),(R Z6907 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3595,(R Z7081 u74 74),(R u65 Z25 65)⟩,⟨Z1023,Z4541,Z7708,Z1023⟩,⟨Z1913,Z5404,Z1913,Z1913⟩,⟨(R u127 Z2834 127),Z6539,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3769,(R Z7184 u82 82),(R Z272 u38 38)⟩,⟨(R u24 Z1190 24),(R Z4787 u72 72),(R Z7822 u104 104),(R u24 Z1190 24)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z5649,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u63 Z3023 63),Z6672,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),(R Z4007 u72 72),(R (R Z7281 u82 82) u118 118),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨Z1468,Z5062,Z1468,Z1468⟩,⟨(R u106 Z2386 106),Z5996,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3197,(R Z6832 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4284,(R Z7573 u92 92),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5216,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6198 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,(R Z6973 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R (R Z7121 u74 74) u104 104),(R u1 Z43 1)⟩,⟨Z1072,Z4644,(R Z7734 u104 104),Z1072⟩,⟨Z2001,Z5439,Z2001,Z2001⟩,⟨Z2880,Z6568,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z343 79),Z3831,(R (R Z7228 u82 82) u92 92),(R u79 Z343 79)⟩,⟨(R u24 Z1208 24),(R Z4811 u72 72),(R Z7851 u118 118),(R u24 Z1208 24)⟩,⟨Z2241,Z5739,Z2241,Z2241⟩,⟨Z3071,(R Z6713 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z660 79),Z4126,(R Z7339 u92 92),(R u79 Z660 79)⟩,⟨Z1500,Z5090,Z1500,Z1500⟩,⟨Z2454,(R Z6056 u92 92),Z2454,Z2454⟩,⟨(R u63 Z3234 63),Z6853,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z887,Z4324,(R (R Z7650 u92 92) u118 118),Z887⟩,⟨(R u36 Z1772 36),Z5260,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2645,(R (R Z6227 u82 82) u118 118),Z2645,Z2645⟩,⟨Z3418,Z6996,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R Z7141 u74 74),(R u65 Z127 65)⟩,⟨(R u24 Z1092 24),Z4716,Z7758,(R u24 Z1092 24)⟩,⟨(R u36 Z2048 36),Z5462,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2946 113),Z6599,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3866,(R Z7245 u82 82),(R u1 Z415 1)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u92 92),(R Z4848 u72 72),(R (R u90 (R Z1337 u74 74) 90) u92 92),(R (R u90 (R Z1337 u74 74) 90) u92 92)⟩,⟨Z2300,Z5833,Z2300,Z2300⟩,⟨Z3108,(R Z6747 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R Z718 u74 74),Z4191,(R Z7416 u104 104),(R Z718 u74 74)⟩,⟨(R u90 Z1531 90),Z5143,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2515 49),(R Z6107 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R Z6879 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z961,Z4362,(R (R Z7667 u92 92) u104 104),Z961⟩,⟨(R u36 Z1823 36),Z5307,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2696 u100 100),Z6283,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3493,Z7030,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3561,(R Z7057 u74 74),(R u1 Z7 1)⟩,⟨Z984,Z4496,Z7688,Z984⟩,⟨(R u36 Z1844 36),Z5352,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R Z2776 u38 38),(R Z6460 u92 92),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3745,(R (R Z7165 u74 74) u118 118),(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),(R Z4769 u72 72),(R Z7797 u104 104),(R Z1176 u88 88)⟩,⟨(R u106 Z2165 106),Z5604,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R Z6646 u104 104) u118 118),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z3984 u72 72),(R (R Z7265 u82 82) u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1393,(R Z4896 u72 72),Z1393,Z1393⟩,⟨(R (R Z2369 u38 38) u42 42),Z5870,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3154 127),(R Z6819 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4245,(R Z7468 u104 104),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5196,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6168 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3298 127),(R Z6912 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R (R Z7109 u74 74) u92 92),(R u65 Z29 65)⟩,⟨Z1046,Z4545,(R Z7715 u104 104),Z1046⟩,⟨(R u102 Z1959 102),Z5409,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2846 127),Z6546,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z283 102),Z3793,(R Z7191 u82 82),(R u102 Z283 102)⟩,⟨(R u24 Z1194 24),(R Z4794 u72 72),(R Z7826 u104 104),(R u24 Z1194 24)⟩,⟨Z2205,Z5657,Z2205,Z2205⟩,⟨(R u63 Z3036 63),(R Z6683 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z618,(R Z4028 u72 72),(R Z7286 u82 82),Z618⟩,⟨Z1473,Z5072,Z1473,Z1473⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6011,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3201,Z6836,Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4300,(R Z7617 u104 104),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5221,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2606 49),(R Z6204 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3375,(R Z6978 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R Z7128 u74 74),(R u65 Z65 65)⟩,⟨(R u24 Z1077 24),Z4680,(R Z7739 u118 118),(R u24 Z1077 24)⟩,⟨(R Z2024 u104 104),Z5443,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z6575 u104 104),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z357,Z3845,(R (R Z7232 u82 82) u92 92),Z357⟩,⟨(R u90 Z1262 90),(R Z4830 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u36 Z2250 36),Z5746,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3085,Z6721,Z3085,Z3085⟩⟩,⟨⟨Z688,Z4140,Z7349,Z688⟩,⟨Z1508,Z5099,Z1508,Z1508⟩,⟨Z2478,(R Z6075 u104 104),Z2478,Z2478⟩,⟨(R u63 Z3247 63),(R Z6861 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z925,Z4328,(R Z7654 u92 92),Z925⟩,⟨Z1808,Z5266,Z1808,Z1808⟩,⟨(R u36 Z2666 36),(R Z6232 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3452,(R Z7009 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3697,(R Z7146 u74 74),Z139⟩,⟨Z1096,Z4728,Z7765,Z1096⟩,⟨Z2083,Z5487,Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6611,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R Z7249 u82 82),(R u65 Z449 65)⟩,⟨Z1341,(R Z4855 u72 72),Z1341,Z1341⟩,⟨Z2318,Z5853,Z2318,Z2318⟩,⟨Z3118,(R Z6753 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R Z723 u74 74),Z4195,(R Z7430 u92 92),(R Z723 u74 74)⟩,⟨(R u90 Z1537 90),Z5147,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2525 113),(R (R Z6124 u74 74) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R (R Z6889 u74 74) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z966,Z4368,(R (R (R Z7671 u92 92) u104 104) u118 118),Z966⟩,⟨(R u36 Z1827 36),Z5311,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2700,Z6314,Z2700,Z2700⟩,⟨Z3500,Z7035,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3581,(R Z7064 u74 74),(R u1 Z14 1)⟩,⟨(R u24 Z988 24),Z4508,Z7694,(R u24 Z988 24)⟩,⟨(R Z1893 u38 38),Z5368,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2806,(R Z6479 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R (R Z7170 u74 74) u118 118),(R u65 Z233 65)⟩,⟨Z1181,(R Z4776 u72 72),(R Z7802 u104 104),Z1181⟩,⟨(R u106 Z2173 106),Z5628,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u106 Z3005 106),Z6655,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z551 79),(R Z3990 u72 72),(R (R Z7272 u82 82) u104 104),(R u79 Z551 79)⟩,⟨Z1412,(R Z4900 u72 72),Z1412,Z1412⟩,⟨(R u106 Z2375 106),Z5935,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3165 127),(R Z6824 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4254,(R Z7473 u104 104),(R u79 Z757 79)⟩,⟨(R u24 Z1624 24),Z5204,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2546 49),(R Z6176 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,Z6921,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3619,(R (R Z7113 u74 74) u92 92),Z35⟩,⟨Z1057,Z4550,(R Z7721 u118 118),Z1057⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5414,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u127 Z2852 127),Z6552,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3813,(R (R Z7195 u82 82) u104 104),(R u102 Z293 102)⟩,⟨(R u24 Z1198 24),(R Z4798 u72 72),(R (R Z7830 u104 104) u118 118),(R u24 Z1198 24)⟩,⟨Z2217,Z5661,Z2217,Z2217⟩,⟨(R u127 Z3049 127),(R Z6695 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4036 u72 72),(R (R Z7290 u82 82) u118 118),(R u79 Z645 79)⟩,⟨Z1482,Z5080,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6023 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3219,(R Z6841 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4304,(R (R Z7641 u92 92) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1712,Z5244,Z1712,Z1712⟩,⟨(R u113 Z2622 113),(R Z6210 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3392,Z6982,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R Z7132 u74 74),(R u1 Z92 1)⟩,⟨Z1082,Z4692,(R Z7748 u104 104),Z1082⟩,⟨Z2029,Z5451,Z2029,Z2029⟩,⟨(R u49 Z2914 49),Z6583,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3854,(R (R (R Z7236 u82 82) u92 92) u118 118),(R u24 Z369 24)⟩,⟨(R u90 Z1268 90),(R Z4835 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u106 (R u76 Z2272 76) 106),Z5750,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3092,(R Z6729 u118 118),Z3092,Z3092⟩⟩,⟨⟨Z693,Z4160,(R Z7377 u104 104),Z693⟩,⟨Z1515,Z5123,Z1515,Z1515⟩,⟨(R Z2502 u104 104),Z6092,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3251 127),(R Z6865 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z940,Z4352,(R (R Z7658 u92 92) u118 118),Z940⟩,⟨(R Z1813 u100 100),Z5290,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2680,(R Z6248 u92 92),Z2680,Z2680⟩,⟨Z3460,(R Z7018 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3704,(R Z7151 u74 74),(R u36 Z160 36)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4753 u72 72),(R Z7776 u104 104),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2107 u42 42),Z5499,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2966,(R Z6624 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3882,(R Z7253 u82 82),(R (R Z481 u12 12) u42 42)⟩,⟨Z1355,(R Z4877 u72 72),Z1355,Z1355⟩,⟨Z2330,Z5857,Z2330,Z2330⟩,⟨(R Z3122 u92 92),(R (R Z6757 u82 82) u104 104),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u15 Z732 15),Z4209,(R Z7446 u104 104),(R u15 Z732 15)⟩,⟨Z1541,Z5182,Z1541,Z1541⟩,⟨(R u113 Z2529 113),(R Z6136 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R Z6895 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u24 Z971 24),Z4440,(R (R Z7676 u92 92) u118 118),(R u24 Z971 24)⟩,⟨(R u36 Z1831 36),Z5316,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2707 49),Z6340,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,(R (R (R Z7041 u74 74) u82 82) u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7072 u74 74),(R u65 Z21 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4532,Z7699,(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u102 Z1900 102),Z5372,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2820 63),Z6512,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z247,Z3762,(R Z7177 u82 82),Z247⟩,⟨(R u24 Z1186 24),(R Z4782 u72 72),(R Z7818 u104 104),(R u24 Z1186 24)⟩,⟨(R u106 (R Z2184 u74 74) 106),Z5641,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z6667 u118 118),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4000 u72 72),(R (R (R Z7276 u82 82) u104 104) u118 118),(R u76 Z600 76)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5057,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u106 Z2381 106),Z5967,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3182,(R Z6828 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z762 15),Z4268,(R Z7486 u118 118),(R u15 Z762 15)⟩,⟨(R Z1655 u92 92),Z5209,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2550 49),(R Z6190 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,(R Z6944 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R (R Z7117 u74 74) u92 92),(R u1 Z39 1)⟩,⟨Z1064,Z4634,Z7727,Z1064⟩,⟨Z1977,Z5432,Z1977,Z1977⟩,⟨Z2871,(R Z6562 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z309 15),Z3823,(R (R Z7200 u82 82) u118 118),(R u15 Z309 15)⟩,⟨(R u24 Z1202 24),(R Z4805 u72 72),(R Z7838 u118 118),(R u24 Z1202 24)⟩,⟨Z2236,Z5728,Z2236,Z2236⟩,⟨(R u127 Z3057 127),Z6707,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4044 u72 72),(R Z7333 u92 92),(R u79 Z656 79)⟩,⟨Z1495,Z5085,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6036 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3227 u118 118),(R Z6846 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4312,(R Z7646 u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1757 102),Z5254,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2633 113),(R Z6220 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,Z6987,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R Z7137 u74 74),(R u65 Z116 65)⟩,⟨(R u24 Z1088 24),Z4700,(R (R Z7752 u104 104) u118 118),(R u24 Z1088 24)⟩,⟨Z2038,Z5458,Z2038,Z2038⟩,⟨(R u49 Z2932 49),Z6591,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,Z3861,(R Z7240 u82 82),Z406⟩,⟨Z1287,(R Z4841 u72 72),Z1287,Z1287⟩,⟨(R u106 (R u76 Z2281 76) 106),Z5825,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3097,(R Z6737 u74 74),Z3097,Z3097⟩⟩,⟨⟨Z706,Z4180,(R Z7382 u104 104),Z706⟩,⟨(R u90 Z1527 90),Z5134,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2509 49),Z6100,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R Z6872 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z950,Z4358,(R Z7663 u92 92),Z950⟩,⟨(R u36 Z1819 36),Z5303,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2688,Z6270,Z2688,Z2688⟩,⟨Z3467,(R Z7025 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3721,(R (R Z7155 u74 74) u104 104),(R (R Z190 u72 72) u100 100)⟩,⟨(R u24 Z1130 24),(R Z4760 u72 72),(R (R Z7780 u104 104) u118 118),(R u24 Z1130 24)⟩,⟨(R u106 Z2113 106),Z5505,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6632 u104 104),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z3906,(R Z7257 u82 82),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1364,(R Z4881 u72 72),Z1364,Z1364⟩,⟨Z2344,Z5862,Z2344,Z2344⟩,⟨(R u63 Z3126 63),(R (R Z6762 u82 82) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4224,(R Z7451 u118 118),(R u79 Z743 79)⟩,⟨Z1550,Z5187,Z1550,Z1550⟩,⟨(R u113 Z2533 113),(R Z6148 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3274 63),(R Z6900 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u24 Z975 24),Z4458,(R (R Z7680 u92 92) u118 118),(R u24 Z975 24)⟩,⟨(R u36 Z1835 36),Z5324,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2743 113),Z6412,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3538,(R (R Z7045 u74 74) u82 82),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,(R (R (R Z7051 u74 74) u82 82) u118 118),(R u1 Z4 1)⟩,⟨(R u24 Z981 24),Z4472,(R (R Z7685 u92 92) u118 118),(R u24 Z981 24)⟩,⟨(R u36 Z1841 36),Z5348,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨Z2768,Z6448,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z206 1),Z3741,(R (R Z7161 u74 74) u118 118),(R u1 Z206 1)⟩,⟨Z1168,(R Z4766 u72 72),(R Z7789 u118 118),Z1168⟩,⟨Z2135,Z5595,Z2135,Z2135⟩,⟨(R u90 Z2995 90),(R Z6642 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z531 15),(R Z3978 u72 72),(R Z7262 u82 82),(R u15 Z531 15)⟩,⟨(R Z1389 u92 92),(R Z4892 u72 72),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2352,Z5867,Z2352,Z2352⟩,⟨(R u127 Z3151 127),(R Z6786 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4242,(R Z7461 u104 104),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5192,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2539 113),(R (R Z6163 u74 74) u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3295 127),(R Z6908 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7102 u74 74),(R u65 Z26 65)⟩,⟨Z1025,Z4542,Z7709,Z1025⟩,⟨Z1923,Z5405,Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R Z6541 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3771,(R Z7185 u82 82),(R Z273 u38 38)⟩,⟨(R u24 Z1191 24),(R Z4788 u72 72),(R Z7823 u104 104),(R u24 Z1191 24)⟩,⟨Z2189,Z5650,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6675,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),(R Z4008 u72 72),(R Z7283 u82 82),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨Z1469,Z5069,Z1469,Z1469⟩,⟨(R u106 Z2387 106),(R Z6003 u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3198,Z6833,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z787 79),Z4292,(R Z7581 u104 104),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5218,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6199 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3357,(R (R Z6975 u92 92) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R Z7123 u74 74),(R u1 Z44 1)⟩,⟨Z1074,Z4648,Z7735,Z1074⟩,⟨Z2002,Z5440,Z2002,Z2002⟩,⟨(R (R Z2906 u104 104) u118 118),Z6570,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3837,(R (R Z7229 u82 82) u92 92),(R u79 Z344 79)⟩,⟨Z1235,(R Z4812 u72 72),(R Z7852 u118 118),Z1235⟩,⟨Z2242,Z5740,Z2242,Z2242⟩,⟨Z3074,(R Z6714 u82 82),Z3074,Z3074⟩⟩,⟨⟨Z669,Z4128,(R Z7340 u92 92),Z669⟩,⟨Z1502,Z5091,Z1502,Z1502⟩,⟨Z2465,Z6063,Z2465,Z2465⟩,⟨(R u63 Z3237 63),(R Z6856 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z888 u26 26),Z4325,(R Z7651 u92 92),(R Z888 u26 26)⟩,⟨(R u36 Z1773 36),Z5262,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2647,(R (R Z6228 u82 82) u118 118),Z2647,Z2647⟩,⟨Z3420,(R Z6999 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R (R Z7143 u74 74) u118 118),(R u65 Z128 65)⟩,⟨Z1093,Z4720,Z7760,Z1093⟩,⟨(R u36 Z2049 36),Z5463,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2947 113),Z6600,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3868,(R (R Z7246 u82 82) u118 118),(R u1 Z426 1)⟩,⟨(R (R u90 (R (R Z1338 u74 74) u82 82) 90) u92 92),(R Z4851 u72 72),(R (R u90 (R (R Z1338 u74 74) u82 82) 90) u92 92),(R (R u90 (R (R Z1338 u74 74) u82 82) 90) u92 92)⟩,⟨Z2302,Z5834,Z2302,Z2302⟩,⟨Z3109,(R Z6748 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R Z719 u74 74),Z4192,(R Z7423 u92 92),(R Z719 u74 74)⟩,⟨(R u90 Z1532 90),Z5144,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2518 49),(R Z6108 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R Z6881 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z963,Z4363,(R (R Z7668 u92 92) u104 104),Z963⟩,⟨(R u36 Z1824 36),Z5308,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2697 u100 100),(R Z6286 u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3495,Z7031,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R (R Z7061 u74 74) u104 104),(R u1 Z8 1)⟩,⟨Z985,Z4500,(R Z7690 u104 104),Z985⟩,⟨Z1871,Z5360,Z1871,Z1871⟩,⟨(R Z2777 u38 38),(R (R Z6467 u92 92) u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3746,(R Z7166 u74 74),(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),(R Z4771 u72 72),(R Z7798 u104 104),(R Z1177 u88 88)⟩,⟨(R u106 Z2167 106),Z5605,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3002,(R (R Z6647 u104 104) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z3986 u72 72),(R Z7267 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1399,(R Z4897 u72 72),Z1399,Z1399⟩,⟨(R (R Z2370 u38 38) u42 42),Z5871,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3162 127),(R Z6820 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4247,(R Z7470 u104 104),(R u79 Z752 79)⟩,⟨Z1606,Z5197,Z1606,Z1606⟩,⟨(R u49 Z2543 49),(R Z6170 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3299 127),(R Z6914 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R (R Z7110 u74 74) u92 92),(R u65 Z30 65)⟩,⟨Z1051,Z4546,(R (R Z7716 u104 104) u118 118),Z1051⟩,⟨(R u102 Z1968 102),Z5411,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2847 127),Z6547,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z290,Z3794,(R Z7192 u82 82),Z290⟩,⟨(R u24 Z1195 24),(R Z4795 u72 72),(R Z7827 u104 104),(R u24 Z1195 24)⟩,⟨Z2210,Z5658,Z2210,Z2210⟩,⟨(R u63 Z3037 63),Z6687,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4030 u72 72),(R Z7287 u82 82),(R u15 Z621 15)⟩,⟨Z1478,Z5073,Z1478,Z1478⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6015,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3210,(R Z6837 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z794 79),Z4301,(R Z7633 u92 92),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5235,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2609 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3376,(R Z6979 u92 92),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R Z7129 u74 74),(R u65 Z68 65)⟩,⟨(R u24 Z1078 24),Z4682,Z7740,(R u24 Z1078 24)⟩,⟨(R Z2025 u104 104),Z5446,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6576 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u24 Z365 24),Z3847,(R (R Z7233 u82 82) u92 92),(R u24 Z365 24)⟩,⟨(R u90 Z1264 90),(R Z4832 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u36 Z2259 36),Z5747,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3086,(R Z6724 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z689,Z4144,(R Z7351 u118 118),Z689⟩,⟨Z1509,Z5100,Z1509,Z1509⟩,⟨Z2479,(R Z6076 u104 104),Z2479,Z2479⟩,⟨(R u127 Z3248 127),Z6862,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z926,Z4340,(R Z7655 u92 92),Z926⟩,⟨Z1809,Z5267,Z1809,Z1809⟩,⟨(R u36 Z2667 36),Z6234,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3455,Z7011,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3699,(R Z7147 u74 74),Z141⟩,⟨Z1110,Z4732,(R Z7766 u118 118),Z1110⟩,⟨Z2095,Z5495,Z2095,Z2095⟩,⟨(R u113 Z2958 113),Z6618,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R (R Z7250 u82 82) u104 104),(R u65 Z450 65)⟩,⟨Z1343,(R Z4856 u72 72),Z1343,Z1343⟩,⟨Z2319,Z5854,Z2319,Z2319⟩,⟨(R Z3119 u92 92),(R Z6754 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z727 15),Z4196,(R (R Z7432 u92 92) u118 118),(R u15 Z727 15)⟩,⟨(R u90 Z1538 90),Z5169,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2526 113),(R Z6130 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z6890 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z967,Z4424,(R (R Z7672 u92 92) u104 104),Z967⟩,⟨(R u36 Z1828 36),Z5312,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2701 49),(R Z6322 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3501,(R Z7036 u118 118),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R (R Z7066 u74 74) u118 118),(R u1 Z18 1)⟩,⟨(R u24 Z989 24),Z4522,(R Z7695 u118 118),(R u24 Z989 24)⟩,⟨(R Z1894 u38 38),Z5369,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2811 63),(R (R Z6487 u92 92) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R Z7171 u74 74),(R u65 Z237 65)⟩,⟨(R u24 Z1183 24),(R Z4778 u72 72),Z7803,(R u24 Z1183 24)⟩,⟨(R u106 Z2174 106),Z5629,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u90 Z3006 90),Z6659,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z555 79),(R Z3991 u72 72),(R (R Z7273 u82 82) u104 104),(R u79 Z555 79)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z4901 u72 72),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u102 Z2376 102),(R Z5959 u74 74),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3166 127),(R Z6825 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z758,Z4256,Z7474,Z758⟩,⟨Z1629,Z5205,Z1629,Z1629⟩,⟨(R u49 Z2547 49),(R Z6182 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,(R Z6925 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R (R Z7114 u74 74) u92 92),(R u1 Z36 1)⟩,⟨Z1058,Z4552,Z7723,Z1058⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5415,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z2855,Z6555,Z2855,Z2855⟩⟩,⟨⟨(R Z294 u72 72),Z3814,(R Z7197 u82 82),(R Z294 u72 72)⟩,⟨(R u24 Z1199 24),(R Z4800 u72 72),(R Z7831 u104 104),(R u24 Z1199 24)⟩,⟨Z2223,Z5700,Z2223,Z2223⟩,⟨(R u127 Z3050 127),Z6699,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4038 u72 72),(R Z7291 u82 82),(R u79 Z646 79)⟩,⟨Z1490,Z5082,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6027,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3222,Z6842,Z3222,Z3222⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4306,(R Z7643 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5246,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2623 113),(R Z6212 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3394,Z6983,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3665,(R Z7134 u74 74),(R u1 Z102 1)⟩,⟨Z1083,Z4694,(R Z7749 u104 104),Z1083⟩,⟨(R u36 Z2035 36),Z5452,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2920 49),Z6584,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3856,(R (R Z7237 u82 82) u92 92),(R u24 Z372 24)⟩,⟨(R u90 Z1271 90),(R Z4836 u72 72),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u76 Z2275 76),Z5751,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3094,Z6730,Z3094,Z3094⟩⟩,⟨⟨Z694,Z4168,(R Z7379 u104 104),Z694⟩,⟨Z1516,Z5124,Z1516,Z1516⟩,⟨Z2503,(R Z6095 u118 118),Z2503,Z2503⟩,⟨(R u127 Z3252 127),(R Z6866 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z941,Z4354,(R Z7659 u92 92),Z941⟩,⟨(R Z1814 u100 100),Z5299,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2682,Z6255,Z2682,Z2682⟩,⟨Z3462,(R Z7019 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3706,(R (R Z7152 u74 74) u104 104),(R Z162 u12 12)⟩,⟨(R (R Z1127 u82 82) u118 118),(R Z4755 u72 72),(R Z7777 u104 104),(R (R Z1127 u82 82) u118 118)⟩,⟨(R Z2108 u42 42),Z5501,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2976,Z6627,Z2976,Z2976⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z3883,(R Z7254 u82 82),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z1356,(R Z4878 u72 72),Z1356,Z1356⟩,⟨Z2339,Z5858,Z2339,Z2339⟩,⟨(R Z3123 u92 92),(R Z6759 u82 82),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u15 Z735 15),Z4210,Z7447,(R u15 Z735 15)⟩,⟨(R u90 Z1543 90),Z5184,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2530 113),(R Z6140 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R Z6896 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z972,Z4448,(R Z7677 u92 92),Z972⟩,⟨(R u36 Z1832 36),Z5321,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2719 49),(R Z6344 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3524,(R (R Z7042 u74 74) u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R Z7075 u74 74) u104 104),(R u65 Z22 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4536,Z7700,(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u102 Z1901 102),Z5393,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2823 63),Z6515,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z261,Z3763,(R Z7178 u82 82),Z261⟩,⟨(R u24 Z1187 24),(R Z4783 u72 72),(R Z7819 u104 104),(R u24 Z1187 24)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z5643,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z6668 u118 118),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4002 u72 72),(R (R Z7277 u82 82) u104 104),(R u76 Z609 76)⟩,⟨Z1447,Z5058,Z1447,Z1447⟩,⟨(R u102 Z2382 102),Z5968,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3191,Z6829,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z766 15),Z4270,(R Z7488 u118 118),(R u15 Z766 15)⟩,⟨(R Z1656 u88 88),Z5210,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2551 49),(R Z6194 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,Z6966,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R Z7118 u74 74),(R u1 Z40 1)⟩,⟨Z1065,Z4636,(R Z7728 u118 118),Z1065⟩,⟨Z1978,Z5435,Z1978,Z1978⟩,⟨(R u24 Z2872 24),(R Z6563 u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z320 15),Z3828,(R Z7217 u82 82),(R u15 Z320 15)⟩,⟨(R u24 Z1203 24),(R Z4807 u72 72),(R Z7842 u118 118),(R u24 Z1203 24)⟩,⟨Z2237,Z5729,Z2237,Z2237⟩,⟨(R u127 Z3061 127),Z6708,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4046 u72 72),(R Z7334 u92 92),(R u79 Z657 79)⟩,⟨Z1496,Z5086,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6038,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3228 u118 118),Z6847,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4318,(R Z7647 u92 92),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1765,Z5255,Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z6222 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3413,Z6989,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R (R Z7138 u74 74) u104 104),(R u65 Z117 65)⟩,⟨(R u24 Z1089 24),Z4704,(R Z7753 u104 104),(R u24 Z1089 24)⟩,⟨Z2039,Z5459,Z2039,Z2039⟩,⟨Z2935,Z6592,Z2935,Z2935⟩⟩,⟨⟨(R u1 Z408 1),Z3862,(R (R Z7241 u82 82) u104 104),(R u1 Z408 1)⟩,⟨(R u90 Z1321 90),(R Z4845 u72 72),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z5828,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3099,(R Z6738 u74 74),Z3099,Z3099⟩⟩,⟨⟨Z707,Z4184,Z7383,Z707⟩,⟨Z1528,Z5135,Z1528,Z1528⟩,⟨(R u49 Z2510 49),(R (R Z6102 u74 74) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z6873,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z951,Z4359,(R Z7664 u92 92),Z951⟩,⟨(R u36 Z1820 36),Z5304,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2691,Z6272,Z2691,Z2691⟩,⟨Z3488,Z7027,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z194,Z3722,(R (R (R Z7156 u74 74) u104 104) u118 118),Z194⟩,⟨(R u24 Z1133 24),(R Z4762 u72 72),(R Z7781 u104 104),(R u24 Z1133 24)⟩,⟨(R u106 Z2115 106),Z5506,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6635 u104 104),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z512,Z3914,(R (R Z7258 u82 82) u104 104),Z512⟩,⟨Z1366,(R Z4882 u72 72),Z1366,Z1366⟩,⟨Z2345,Z5863,Z2345,Z2345⟩,⟨(R u63 Z3127 63),(R Z6763 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4232,Z7452,(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5188,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6151 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),(R Z6902 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u24 Z976 24),Z4460,(R Z7681 u92 92),(R u24 Z976 24)⟩,⟨(R u36 Z1836 36),Z5325,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2744 113),Z6416,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3540,(R (R (R Z7046 u74 74) u82 82) u104 104),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3555,(R (R Z7052 u74 74) u82 82),(R u1 Z5 1)⟩,⟨(R u24 Z982 24),Z4484,(R Z7686 u92 92),(R u24 Z982 24)⟩,⟨(R u36 Z1842 36),Z5349,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2774 u38 38),(R Z6455 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3742,(R Z7162 u74 74),(R u1 Z213 1)⟩,⟨Z1171,(R Z4767 u72 72),Z7790,Z1171⟩,⟨(R u106 Z2163 106),Z5600,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u106 Z2997 106),(R Z6643 u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z536 u12 12),(R Z3980 u72 72),(R (R Z7263 u82 82) u118 118),(R Z536 u12 12)⟩,⟨(R Z1390 u92 92),(R Z4894 u72 72),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2358,Z5868,Z2358,Z2358⟩,⟨(R u127 Z3152 127),(R Z6791 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4243,Z7464,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5193,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),(R (R Z6164 u74 74) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3296 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3602,(R (R Z7107 u74 74) u92 92),(R u65 Z27 65)⟩,⟨Z1044,Z4543,(R Z7713 u104 104),Z1044⟩,⟨(R u102 Z1955 102),Z5406,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2840 127),(R Z6543 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z281,Z3773,(R (R Z7186 u82 82) u118 118),Z281⟩,⟨(R u24 Z1192 24),(R Z4791 u72 72),(R Z7824 u104 104),(R u24 Z1192 24)⟩,⟨Z2191,Z5651,Z2191,Z2191⟩,⟨(R u63 Z3025 63),Z6679,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4018 u72 72),(R Z7284 u82 82),(R (R u76 Z616 76) u92 92)⟩,⟨Z1470,Z5070,Z1470,Z1470⟩,⟨(R u102 Z2388 102),(R Z6004 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3199,Z6834,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z788 79),Z4296,(R Z7590 u104 104),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5219,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R Z6200 u82 82),Z2594,Z2594⟩,⟨Z3372,(R Z6976 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R Z7125 u74 74),(R u1 Z45 1)⟩,⟨Z1075,Z4676,Z7736,Z1075⟩,⟨Z2003,Z5441,Z2003,Z2003⟩,⟨(R (R Z2907 u88 88) u118 118),Z6571,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3842,(R (R Z7230 u82 82) u92 92),(R u79 Z346 79)⟩,⟨(R Z1259 u26 26),(R Z4826 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u36 Z2247 36),Z5741,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3075,(R Z6719 u92 92),Z3075,Z3075⟩⟩,⟨⟨Z671,Z4130,(R (R Z7341 u92 92) u118 118),Z671⟩,⟨Z1503,Z5097,Z1503,Z1503⟩,⟨Z2476,Z6067,Z2476,Z2476⟩,⟨(R u63 Z3238 63),Z6858,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z889 u26 26),Z4326,(R Z7652 u92 92),(R Z889 u26 26)⟩,⟨Z1782,Z5264,Z1782,Z1782⟩,⟨(R u36 Z2664 36),(R Z6230 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3428,(R Z7002 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3692,(R Z7144 u74 74),(R u65 Z129 65)⟩,⟨Z1094,Z4722,(R Z7761 u118 118),Z1094⟩,⟨Z2050,Z5484,Z2050,Z2050⟩,⟨(R u113 Z2953 113),(R Z6602 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R Z7247 u82 82),(R u65 Z446 65)⟩,⟨(R u90 (R (R Z1339 u74 74) u82 82) 90),(R Z4853 u72 72),(R u90 (R (R Z1339 u74 74) u82 82) 90),(R u90 (R (R Z1339 u74 74) u82 82) 90)⟩,⟨Z2303,Z5835,Z2303,Z2303⟩,⟨Z3111,(R Z6749 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R Z720 u74 74),Z4193,(R (R Z7427 u92 92) u104 104),(R Z720 u74 74)⟩,⟨(R u90 Z1533 90),Z5145,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2519 49),(R Z6112 u74 74),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3263 127),(R Z6883 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z964,Z4364,(R (R Z7669 u92 92) u104 104),Z964⟩,⟨(R u36 Z1825 36),Z5309,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2698 u100 100),(R Z6287 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3496,(R Z7032 u118 118),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R Z7062 u74 74),(R u1 Z9 1)⟩,⟨Z986,Z4502,Z7692,Z986⟩,⟨Z1886,Z5365,Z1886,Z1886⟩,⟨(R Z2778 u38 38),(R (R Z6468 u92 92) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3747,(R (R Z7168 u74 74) u118 118),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),(R Z4772 u72 72),(R Z7799 u104 104),(R Z1179 u88 88)⟩,⟨(R u106 Z2168 106),Z5606,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3003 106),(R Z6651 u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z3987 u72 72),(R Z7268 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1401,(R Z4898 u72 72),Z1401,Z1401⟩,⟨(R (R Z2373 u38 38) u42 42),Z5872,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3163 127),(R Z6821 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4248,(R Z7471 u104 104),(R u79 Z753 79)⟩,⟨(R u24 Z1617 24),Z5200,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2544 49),(R Z6172 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3300 127),(R (R Z6915 u82 82) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R (R (R Z7111 u74 74) u92 92) u104 104),(R u65 Z32 65)⟩,⟨Z1052,Z4547,(R Z7717 u104 104),Z1052⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5412,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u127 Z2849 127),Z6548,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3799,(R Z7193 u82 82),(R u102 Z291 102)⟩,⟨(R u24 Z1196 24),(R Z4796 u72 72),(R (R Z7828 u104 104) u118 118),(R u24 Z1196 24)⟩,⟨Z2212,Z5659,Z2212,Z2212⟩,⟨Z3042,Z6688,Z3042,Z3042⟩⟩,⟨⟨(R u15 Z622 15),(R Z4032 u72 72),(R (R Z7288 u82 82) u118 118),(R u15 Z622 15)⟩,⟨Z1479,Z5075,Z1479,Z1479⟩,⟨(R u102 Z2394 102),Z6018,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3213,Z6838,Z3213,Z3213⟩⟩,⟨⟨Z811,Z4302,(R Z7634 u92 92),Z811⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5236,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,(R (R Z6980 u92 92) u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3656,(R (R Z7130 u74 74) u104 104),(R (R Z87 u74 74) u82 82)⟩,⟨(R u24 Z1079 24),Z4684,(R Z7741 u104 104),(R u24 Z1079 24)⟩,⟨(R Z2027 u104 104),Z5448,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6579,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z366,Z3848,(R (R Z7234 u82 82) u92 92),Z366⟩,⟨(R u90 Z1265 90),(R Z4833 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u106 Z2269 106),Z5748,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3087,Z6726,Z3087,Z3087⟩⟩,⟨⟨Z690,Z4146,(R Z7355 u104 104),Z690⟩,⟨Z1510,Z5101,Z1510,Z1510⟩,⟨Z2492,Z6080,Z2492,Z2492⟩,⟨(R u127 Z3249 127),(R Z6863 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z938,Z4348,(R Z7656 u92 92),Z938⟩,⟨Z1810,Z5288,Z1810,Z1810⟩,⟨Z2669,Z6242,Z2669,Z2669⟩,⟨Z3456,(R Z7016 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3701,(R Z7148 u74 74),(R u36 Z148 36)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z4751 u72 72),(R Z7768 u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R Z2104 u42 42),Z5496,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2961,Z6620,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R Z7251 u82 82),(R u65 Z452 65)⟩,⟨Z1344,(R Z4857 u72 72),Z1344,Z1344⟩,⟨Z2326,Z5855,Z2326,Z2326⟩,⟨(R Z3120 u92 92),(R Z6755 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z728 15),Z4204,(R Z7437 u104 104),(R u15 Z728 15)⟩,⟨(R u90 Z1539 90),Z5171,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2527 113),(R Z6131 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R Z6891 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z969,Z4426,(R Z7673 u92 92),Z969⟩,⟨(R u36 Z1829 36),Z5314,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2705 49),Z6328,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3510,(R (R Z7037 u74 74) u82 82),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R Z7067 u74 74),(R u65 Z19 65)⟩,⟨Z994,Z4524,Z7696,Z994⟩,⟨(R Z1896 u38 38),Z5370,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),(R Z6492 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3760,(R (R Z7172 u74 74) u118 118),(R u65 Z238 65)⟩,⟨(R u24 Z1184 24),(R Z4780 u72 72),(R Z7810 u118 118),(R u24 Z1184 24)⟩,⟨(R u106 Z2176 106),Z5639,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),Z6663,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3992 u72 72),(R (R Z7274 u82 82) u104 104),(R u79 Z556 79)⟩,⟨(R Z1416 u26 26),(R Z4902 u72 72),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z5960 u74 74),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3175,(R Z6826 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z760 15),Z4264,Z7480,(R u15 Z760 15)⟩,⟨Z1648,Z5206,Z1648,Z1648⟩,⟨(R u49 Z2548 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,(R Z6934 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R (R Z7115 u74 74) u92 92),(R u1 Z37 1)⟩,⟨Z1059,Z4628,Z7724,Z1059⟩,⟨(R (R u102 Z1975 102) u118 118),Z5416,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2859,Z6559,Z2859,Z2859⟩⟩,⟨⟨Z300,Z3816,(R Z7198 u82 82),Z300⟩,⟨(R u24 Z1200 24),(R Z4801 u72 72),(R (R Z7832 u104 104) u118 118),(R u24 Z1200 24)⟩,⟨Z2224,Z5704,Z2224,Z2224⟩,⟨(R u127 Z3051 127),(R Z6702 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4040 u72 72),(R (R Z7292 u82 82) u118 118),(R u79 Z647 79)⟩,⟨Z1491,Z5083,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6028,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3224 u118 118),Z6843,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4308,(R Z7644 u92 92),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5247,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2624 113),(R Z6215 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3395,(R Z6985 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R (R Z7135 u74 74) u118 118),(R u1 Z104 1)⟩,⟨Z1086,Z4696,(R Z7750 u104 104),Z1086⟩,⟨(R u36 Z2036 36),Z5453,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2921 49),Z6587,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z373 24),Z3858,(R Z7238 u82 82),(R u24 Z373 24)⟩,⟨Z1273,(R Z4837 u72 72),Z1273,Z1273⟩,⟨(R u76 Z2278 76),Z5752,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3095,(R (R Z6731 u74 74) u82 82),Z3095,Z3095⟩⟩,⟨⟨Z695,Z4172,(R Z7380 u104 104),Z695⟩,⟨Z1520,Z5125,Z1520,Z1520⟩,⟨(R Z2504 u104 104),(R Z6096 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3253 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z948,Z4356,(R (R Z7660 u92 92) u104 104),Z948⟩,⟨(R Z1815 u100 100),Z5300,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2684,Z6256,Z2684,Z2684⟩,⟨Z3463,(R (R Z7020 u104 104) u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3716,(R (R Z7153 u74 74) u104 104),(R u76 Z175 76)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z4756 u72 72),(R Z7778 u104 104),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R u106 Z2110 106),Z5503,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2986 u42 42),Z6628,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z3884,(R (R Z7255 u82 82) u118 118),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1357,(R Z4879 u72 72),Z1357,Z1357⟩,⟨Z2342,Z5859,Z2342,Z2342⟩,⟨Z3124,(R Z6760 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z741 15),Z4211,Z7448,(R u15 Z741 15)⟩,⟨(R u90 Z1544 90),Z5185,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2531 113),(R (R Z6143 u74 74) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R Z6897 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z973,Z4452,(R Z7678 u92 92),Z973⟩,⟨(R u36 Z1833 36),Z5322,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2738 113),Z6348,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3525,(R (R Z7043 u74 74) u82 82),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R Z7077 u74 74),(R u65 Z23 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4538,Z7702,(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1905 102),Z5394,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2824 63),Z6535,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3764,(R (R Z7181 u82 82) u104 104),(R Z270 u38 38)⟩,⟨(R u24 Z1188 24),(R Z4784 u72 72),(R Z7820 u104 104),(R u24 Z1188 24)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5647,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z3018,Z6670,Z3018,Z3018⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R Z4004 u72 72),(R Z7278 u82 82),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨Z1464,Z5060,Z1464,Z1464⟩,⟨(R u102 Z2383 102),Z5980,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3194,Z6830,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z767 15),Z4272,(R Z7568 u92 92),(R u15 Z767 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5211,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2569 113),(R Z6195 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3326,(R Z6971 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R Z7119 u74 74),(R u1 Z41 1)⟩,⟨Z1070,Z4638,(R Z7730 u118 118),Z1070⟩,⟨Z1998,Z5437,Z1998,Z1998⟩,⟨(R u24 Z2875 24),(R Z6564 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3829,(R (R Z7220 u82 82) u104 104),(R u79 Z340 79)⟩,⟨(R u24 Z1204 24),(R Z4809 u72 72),(R Z7846 u118 118),(R u24 Z1204 24)⟩,⟨Z2238,Z5730,Z2238,Z2238⟩,⟨(R u127 Z3062 127),(R Z6711 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4048 u72 72),(R (R Z7336 u92 92) u104 104),(R u79 Z658 79)⟩,⟨Z1497,Z5087,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6040,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3229 u118 118),(R Z6849 u104 104),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R Z885 u26 26),Z4320,(R Z7648 u92 92),(R Z885 u26 26)⟩,⟨(R u36 Z1770 36),Z5256,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2635 113),(R Z6223 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3415,(R Z6990 u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R Z7139 u74 74),(R u65 Z118 65)⟩,⟨(R u24 Z1090 24),Z4710,Z7754,(R u24 Z1090 24)⟩,⟨Z2040,Z5460,Z2040,Z2040⟩,⟨(R u113 Z2940 113),(R Z6594 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3863,(R Z7243 u82 82),(R u1 Z411 1)⟩,⟨(R (R u90 (R (R Z1335 u74 74) u82 82) 90) u92 92),(R Z4846 u72 72),(R (R u90 (R (R Z1335 u74 74) u82 82) 90) u92 92),(R (R u90 (R (R Z1335 u74 74) u82 82) 90) u92 92)⟩,⟨(R u76 Z2287 76),Z5831,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3100,(R (R Z6741 u74 74) u104 104),Z3100,Z3100⟩⟩,⟨⟨Z711,Z4189,Z7392,Z711⟩,⟨Z1529,Z5140,Z1529,Z1529⟩,⟨(R u49 Z2511 49),(R (R Z6104 u74 74) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R Z6876 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z952,Z4360,(R (R Z7665 u92 92) u118 118),Z952⟩,⟨(R u36 Z1821 36),Z5305,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2694 u100 100),Z6275,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3489,Z7028,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3733,(R (R Z7157 u74 74) u104 104),(R u1 Z195 1)⟩,⟨(R u24 Z1136 24),(R Z4763 u72 72),Z7782,(R u24 Z1136 24)⟩,⟨(R u106 Z2116 106),Z5507,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6636 u104 104),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z524 15),Z3922,(R Z7259 u82 82),(R u15 Z524 15)⟩,⟨Z1367,(R Z4889 u72 72),Z1367,Z1367⟩,⟨Z2347,Z5864,Z2347,Z2347⟩,⟨(R u63 Z3128 63),(R Z6767 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4236,(R Z7454 u104 104),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5189,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6152 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u24 Z977 24),Z4464,(R Z7682 u92 92),(R u24 Z977 24)⟩,⟨(R u36 Z1837 36),Z5326,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2745 113),Z6428,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3546,(R (R Z7047 u74 74) u82 82),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3560,(R (R Z7056 u74 74) u92 92),(R u1 Z6 1)⟩,⟨(R u24 Z983 24),Z4492,(R (R Z7687 u92 92) u118 118),(R u24 Z983 24)⟩,⟨(R u36 Z1843 36),Z5350,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2775,(R Z6456 u92 92),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),Z3743,(R Z7163 u74 74),(R u65 Z221 65)⟩,⟨Z1174,(R Z4768 u72 72),(R Z7796 u118 118),Z1174⟩,⟨(R u106 Z2164 106),Z5602,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u90 Z2998 90),(R Z6644 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z3982 u72 72),(R Z7264 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1392 u92 92),(R Z4895 u72 72),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2364,Z5869,Z2364,Z2364⟩,⟨(R u127 Z3153 127),(R Z6818 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4244,Z7467,(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5195,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R Z6167 u74 74),Z2541,Z2541⟩,⟨(R u127 Z3297 127),(R Z6911 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R (R Z7108 u74 74) u92 92),(R u65 Z28 65)⟩,⟨Z1045,Z4544,(R Z7714 u104 104),Z1045⟩,⟨(R u102 Z1957 102),Z5408,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2841 127),(R Z6544 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3774,(R (R Z7190 u82 82) u92 92),(R u102 Z282 102)⟩,⟨(R u24 Z1193 24),(R Z4793 u72 72),(R (R Z7825 u104 104) u118 118),(R u24 Z1193 24)⟩,⟨Z2199,Z5655,Z2199,Z2199⟩,⟨(R u63 Z3031 63),Z6680,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),(R Z4020 u72 72),(R (R Z7285 u82 82) u118 118),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨Z1471,Z5071,Z1471,Z1471⟩,⟨(R u102 Z2389 102),Z6007,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3200,Z6835,Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4298,(R Z7614 u104 104),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5220,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6202 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3373,(R Z6977 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R (R Z7126 u74 74) u118 118),(R u65 Z62 65)⟩,⟨Z1076,Z4678,Z7738,Z1076⟩,⟨Z2016,Z5442,Z2016,Z2016⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6574 u104 104),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R Z349 u72 72),Z3843,(R (R (R Z7231 u82 82) u92 92) u104 104),(R Z349 u72 72)⟩,⟨(R Z1260 u26 26),(R Z4827 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2248,Z5742,Z2248,Z2248⟩,⟨Z3084,Z6720,Z3084,Z3084⟩⟩,⟨⟨Z684,Z4132,(R Z7346 u104 104),Z684⟩,⟨Z1504,Z5098,Z1504,Z1504⟩,⟨Z2477,Z6072,Z2477,Z2477⟩,⟨(R u63 Z3241 63),Z6859,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z917,Z4327,(R (R Z7653 u92 92) u104 104),Z917⟩,⟨Z1791,Z5265,Z1791,Z1791⟩,⟨Z2665,(R Z6231 u82 82),Z2665,Z2665⟩,⟨Z3451,(R Z7007 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,(R (R Z7145 u74 74) u104 104),(R u65 Z130 65)⟩,⟨Z1095,Z4724,(R Z7764 u118 118),Z1095⟩,⟨(R Z2054 u38 38),Z5486,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2955 113),(R Z6603 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R Z7248 u82 82),(R u65 Z447 65)⟩,⟨(R (R u90 (R (R Z1340 u74 74) u82 82) 90) u92 92),(R Z4854 u72 72),(R (R u90 (R (R Z1340 u74 74) u82 82) 90) u92 92),(R (R u90 (R (R Z1340 u74 74) u82 82) 90) u92 92)⟩,⟨Z2304,Z5836,Z2304,Z2304⟩,⟨Z3114,(R (R Z6752 u82 82) u92 92),Z3114,Z3114⟩⟩,⟨⟨(R Z722 u74 74),Z4194,(R Z7429 u92 92),(R Z722 u74 74)⟩,⟨Z1535,Z5146,Z1535,Z1535⟩,⟨(R u49 Z2524 49),(R Z6120 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R (R Z6884 u74 74) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z965,Z4366,(R (R Z7670 u92 92) u104 104),Z965⟩,⟨(R u36 Z1826 36),Z5310,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2699 u100 100),Z6292,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3498,(R Z7034 u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3577,(R Z7063 u74 74),(R u1 Z12 1)⟩,⟨(R u24 Z987 24),Z4504,Z7693,(R u24 Z987 24)⟩,⟨(R Z1892 u38 38),Z5367,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2779 u38 38),(R Z6472 u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R Z7169 u74 74),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),(R Z4773 u72 72),(R (R Z7801 u104 104) u118 118),(R Z1180 u88 88)⟩,⟨(R u106 Z2170 106),Z5607,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u90 Z3004 90),(R Z6652 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z550 79),(R Z3988 u72 72),(R (R Z7270 u82 82) u118 118),(R u79 Z550 79)⟩,⟨Z1403,(R Z4899 u72 72),Z1403,Z1403⟩,⟨(R (R Z2374 u38 38) u42 42),Z5915,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3164 127),(R (R Z6822 u92 92) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4252,(R (R Z7472 u104 104) u118 118),(R u79 Z754 79)⟩,⟨(R u24 Z1623 24),Z5202,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2545 49),(R Z6174 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3316,(R Z6916 u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R (R Z7112 u74 74) u92 92),(R u65 Z34 65)⟩,⟨Z1053,Z4548,Z7720,Z1053⟩,⟨(R (R u102 Z1972 102) u104 104),Z5413,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2850 127),Z6551,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z292 102),Z3810,(R Z7194 u82 82),(R u102 Z292 102)⟩,⟨(R u24 Z1197 24),(R Z4797 u72 72),(R Z7829 u104 104),(R u24 Z1197 24)⟩,⟨Z2214,Z5660,Z2214,Z2214⟩,⟨(R u127 Z3045 127),Z6692,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4034 u72 72),(R Z7289 u82 82),(R u15 Z634 15)⟩,⟨Z1481,Z5077,Z1481,Z1481⟩,⟨Z2401,Z6019,Z2401,Z2401⟩,⟨Z3216,Z6839,Z3216,Z3216⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4303,(R (R Z7636 u92 92) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5243,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z6208 u82 82) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3380,(R Z6981 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3658,(R Z7131 u74 74),Z88⟩,⟨(R u24 Z1080 24),Z4688,Z7743,(R u24 Z1080 24)⟩,⟨(R Z2028 u104 104),Z5450,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,Z6580,Z2912,Z2912⟩⟩,⟨⟨Z368,Z3849,(R (R Z7235 u82 82) u92 92),Z368⟩,⟨(R u90 Z1267 90),(R Z4834 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u106 Z2271 106),Z5749,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3091,Z6727,Z3091,Z3091⟩⟩,⟨⟨Z691,Z4148,Z7357,Z691⟩,⟨Z1514,Z5116,Z1514,Z1514⟩,⟨(R Z2501 u104 104),Z6083,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3250 127),(R Z6864 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z939,Z4350,(R Z7657 u92 92),Z939⟩,⟨(R Z1812 u100 100),Z5289,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2678,Z6244,Z2678,Z2678⟩,⟨Z3458,(R Z7017 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3703,(R (R Z7150 u74 74) u118 118),(R u36 Z154 36)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z4752 u72 72),Z7771,(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R Z2105 u42 42),Z5497,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2965,(R Z6623 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R Z455 u74 74),Z3881,(R Z7252 u82 82),(R Z455 u74 74)⟩,⟨Z1350,(R Z4858 u72 72),Z1350,Z1350⟩,⟨Z2328,Z5856,Z2328,Z2328⟩,⟨(R Z3121 u92 92),(R Z6756 u82 82),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u15 Z731 15),Z4208,(R Z7442 u118 118),(R u15 Z731 15)⟩,⟨Z1540,Z5179,Z1540,Z1540⟩,⟨(R u113 Z2528 113),(R Z6132 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R (R Z6894 u74 74) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z970,Z4428,(R Z7674 u92 92),Z970⟩,⟨(R u36 Z1830 36),Z5315,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2706 49),Z6338,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3514,(R (R Z7038 u74 74) u82 82),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3587,(R Z7071 u74 74),(R u65 Z20 65)⟩,⟨Z1006,Z4530,(R Z7698 u104 104),Z1006⟩,⟨(R u102 Z1899 102),Z5371,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),Z6495,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R (R Z7176 u82 82) u92 92),(R u65 Z239 65)⟩,⟨(R u24 Z1185 24),(R Z4781 u72 72),Z7814,(R u24 Z1185 24)⟩,⟨(R u106 Z2179 106),Z5640,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u90 Z3009 90),Z6664,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z557 79),(R Z3998 u72 72),(R (R Z7275 u82 82) u104 104),(R u79 Z557 79)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z4903 u72 72),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u106 Z2380 106),(R Z5963 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3177,(R (R Z6827 u92 92) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z761 15),Z4266,(R Z7481 u118 118),(R u15 Z761 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5207,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2549 49),(R (R Z6188 u82 82) u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3322,(R Z6939 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R (R (R Z7116 u74 74) u92 92) u118 118),(R u1 Z38 1)⟩,⟨Z1063,Z4632,(R Z7725 u118 118),Z1063⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5431,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u24 Z2863 24),Z6560,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u15 Z308 15),Z3817,(R Z7199 u82 82),(R u15 Z308 15)⟩,⟨(R u24 Z1201 24),(R Z4802 u72 72),Z7834,(R u24 Z1201 24)⟩,⟨Z2230,Z5705,Z2230,Z2230⟩,⟨(R u127 Z3056 127),(R Z6704 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4042 u72 72),Z7302,(R u79 Z648 79)⟩,⟨Z1494,Z5084,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6034 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3225 u118 118),Z6845,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4310,(R (R Z7645 u92 92) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5253,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2632 113),(R Z6218 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,Z6986,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,(R Z7136 u74 74),(R u65 Z115 65)⟩,⟨(R u24 Z1087 24),Z4698,(R Z7751 u104 104),(R u24 Z1087 24)⟩,⟨(R u36 Z2037 36),Z5456,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2929 49),Z6590,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z375,Z3860,(R Z7239 u82 82),Z375⟩,⟨Z1280,(R Z4838 u72 72),Z1280,Z1280⟩,⟨(R u106 Z2280 106),Z5824,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3096,(R (R Z6736 u74 74) u92 92),Z3096,Z3096⟩⟩,⟨⟨Z705,Z4176,(R (R Z7381 u104 104) u118 118),Z705⟩,⟨(R Z1522 u26 26),Z5127,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R Z2505 u104 104),Z6099,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3254 127),(R Z6868 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z949,Z4357,(R Z7662 u92 92),Z949⟩,⟨Z1817,Z5301,Z1817,Z1817⟩,⟨Z2686,Z6260,Z2686,Z2686⟩,⟨Z3465,(R Z7021 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3719,(R (R Z7154 u74 74) u104 104),(R u76 Z181 76)⟩,⟨Z1129,(R Z4757 u72 72),(R Z7779 u104 104),Z1129⟩,⟨(R u106 Z2112 106),Z5504,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6631 u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3885,(R Z7256 u82 82),(R (R Z484 u26 26) u42 42)⟩,⟨Z1361,(R Z4880 u72 72),Z1361,Z1361⟩,⟨Z2343,Z5860,Z2343,Z2343⟩,⟨(R u63 Z3125 63),(R Z6761 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4212,Z7449,(R u79 Z742 79)⟩,⟨(R u90 Z1545 90),Z5186,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2532 113),(R (R Z6144 u74 74) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R (R Z6899 u74 74) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z974,Z4456,(R Z7679 u92 92),Z974⟩,⟨(R u36 Z1834 36),Z5323,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2739 113),Z6410,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,(R (R Z7044 u74 74) u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R (R Z7080 u74 74) u118 118),(R u65 Z24 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4540,(R Z7703 u118 118),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u102 Z1906 102),Z5395,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2826 63),Z6536,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z271 u38 38),Z3765,(R Z7183 u82 82),(R Z271 u38 38)⟩,⟨(R u24 Z1189 24),(R Z4786 u72 72),(R (R Z7821 u104 104) u118 118),(R u24 Z1189 24)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5648,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u63 Z3019 63),Z6671,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z4006 u72 72),(R Z7279 u82 82),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1465,Z5061,Z1465,Z1465⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5991,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3195,Z6831,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z768 15),Z4282,(R (R Z7571 u92 92) u104 104),(R u15 Z768 15)⟩,⟨Z1659,Z5214,Z1659,Z1659⟩,⟨(R u113 Z2570 113),(R Z6196 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3328,(R Z6972 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7120 u74 74),(R u1 Z42 1)⟩,⟨Z1071,Z4640,(R Z7732 u118 118),Z1071⟩,⟨Z1999,Z5438,Z1999,Z1999⟩,⟨(R u24 Z2878 24),Z6567,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,(R (R Z7227 u82 82) u92 92),(R u79 Z341 79)⟩,⟨(R u24 Z1205 24),(R Z4810 u72 72),(R Z7848 u118 118),(R u24 Z1205 24)⟩,⟨Z2240,Z5731,Z2240,Z2240⟩,⟨(R u127 Z3063 127),(R Z6712 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4124,(R Z7338 u92 92),(R u79 Z659 79)⟩,⟨Z1499,Z5089,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6044,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),Z6851,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z886 u26 26),Z4322,(R Z7649 u92 92),(R Z886 u26 26)⟩,⟨(R u36 Z1771 36),Z5257,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2636 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3417,(R Z6994 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R Z7140 u74 74),(R u65 Z126 65)⟩,⟨(R u24 Z1091 24),Z4712,(R Z7757 u118 118),(R u24 Z1091 24)⟩,⟨(R u36 Z2047 36),Z5461,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2943 113),(R Z6595 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3864,(R Z7244 u82 82),(R u1 Z414 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z4847 u72 72),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2295,Z5832,Z2295,Z2295⟩,⟨Z3105,(R (R Z6746 u74 74) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z717,Z4190,(R Z7397 u118 118),Z717⟩,⟨Z1530,Z5142,Z1530,Z1530⟩,⟨(R u49 Z2514 49),(R Z6106 u74 74),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),Z6877,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z960,Z4361,(R Z7666 u92 92),Z960⟩,⟨(R u36 Z1822 36),Z5306,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2695,Z6276,Z2695,Z2695⟩,⟨Z3491,(R Z7029 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3735,(R Z7158 u74 74),(R u1 Z200 1)⟩,⟨Z1155,(R Z4764 u72 72),Z7786,Z1155⟩,⟨(R u106 Z2119 106),Z5508,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2992,(R Z6639 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z525 15),Z3930,(R Z7260 u82 82),(R u15 Z525 15)⟩,⟨Z1382,(R Z4890 u72 72),Z1382,Z1382⟩,⟨Z2348,Z5865,Z2348,Z2348⟩,⟨(R u63 Z3136 63),(R Z6772 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4240,Z7456,(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5190,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6159 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),(R Z6906 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z978,Z4468,(R (R Z7683 u92 92) u118 118),Z978⟩,⟨(R u36 Z1838 36),Z5341,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2750 u118 118),Z6440,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3547,(R (R Z7048 u74 74) u82 82),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36662 ok36662)
