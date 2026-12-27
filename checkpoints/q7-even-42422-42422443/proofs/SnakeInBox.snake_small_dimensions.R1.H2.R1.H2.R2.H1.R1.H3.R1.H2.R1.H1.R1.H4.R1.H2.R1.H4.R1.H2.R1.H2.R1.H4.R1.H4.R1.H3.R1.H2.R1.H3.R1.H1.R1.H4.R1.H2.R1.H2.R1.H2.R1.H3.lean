import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s18896 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918841538850160698) (lf 90117) (lf 90117)) (node (lf 11363716799950966136868) (lf 12818571276) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 104576584825607806998102042) (lf 1098989367538040844) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1007711)) (node (node (lf 13892722831) (lf 138549404860512) (lf 13892722831) (lf 13892722831)) (node (lf 11658900736126696767540) (lf 107764957872164) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1990887) (lf 7305739413381651562546) (lf 1990887) (lf 1990887)) (lf 3326251)) (node (node (lf 33537319477261) (lf 819754091852234792) (lf 33537319477261) (lf 33537319477261)) (node (lf 860169) (lf 122608700391484) (lf 860169) (lf 860169)) (node (lf 2072805) (lf 9003002015344788996178) (lf 2072805) (lf 2072805)) (lf 3342709)) (node (node (lf 100617059360903) (lf 963872581281824826) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583932433) (lf 1099000919389798492) (lf 7583932433) (lf 7583932433)) (lf 16712130791) (lf 1080971123422527516))) (node (node (node (lf 1335435) (lf 107215269396544) (lf 1335435) (lf 1335435)) (node (lf 135801968418983) (lf 74773166522376) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 1098976173398310948) (lf 53332555816989) (lf 53332555816989)) (lf 1958079)) (node (node (lf 1466515) (lf 1080943082922639376) (lf 1466515) (lf 1466515)) (node (lf 1153027620231119008) (lf 122606687060006) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443580645) (lf 7969876246530466807864) (lf 16443580645) (lf 16443580645)) (lf 3277117)) (node (node (lf 86441664369572614215221262) (lf 1116998268757737512) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478226456770) (lf 945863680263340100) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1974385) (lf 3359103)) (node (node (lf 57728185999369) (lf 7896134317226884448332) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361377491) (lf 7305658325498614562824) (lf 133605361377491) (lf 133605361377491)) (lf 113643749955258445145505848) (lf 13087014952))) (node (node (node (lf 4765048839) (lf 113262784577614) (lf 4765048839) (lf 4765048839)) (node (lf 66524816023593) (lf 1044957718224109576) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718491165) (lf 1044956066809085988) (lf 68725718491165) (lf 68725718491165)) (lf 17249018049)) (node (node (lf 1761431) (lf 981863889644453904) (lf 1761431) (lf 1761431)) (node (lf 5839118407) (lf 118760074313770) (lf 5839118407) (lf 5839118407)) (node (lf 16577781959) (lf 7969885260326791331908) (lf 16577781959) (lf 16577781959)) (lf 3293515)) (node (node (lf 2214830097) (lf 6862999539014284247086) (lf 2214830097) (lf 2214830097)) (node (lf 121509793849541) (lf 1004421477447696454) (lf 121509793849541) (lf 121509793849541)) (lf 16577880275) (lf 878304191582781456)) (node (node (lf 16174669969) (lf 1117004865827766348) (lf 16174669969) (lf 16174669969)) (node (lf 64327672045637) (lf 7305793433487435923464) (lf 64327672045637) (lf 64327672045637)) (lf 2056315) (lf 95668451147822))) (node (node (node (lf 1138699) (lf 138549404860500) (lf 1138699) (lf 1138699)) (node (lf 94905178124558541550600218) (lf 115455096930316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 1098969576328626214) (lf 1827035) (lf 1827035)) (lf 3490077)) (node (node (lf 1269787) (lf 918820091528314908) (lf 1269787) (lf 1269787)) (node (lf 7047012421) (lf 1099000916571226162) (lf 7047012421) (lf 7047012421)) (node (lf 7181262891) (lf 7748542346939895201862) (lf 7181262891) (lf 7181262891)) (lf 3375457)) (node (node (lf 417827) (lf 1116991671688233012) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 990907373118521426) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905641320629) (lf 107212853018652)) (node (node (lf 8929061901273753084066) (lf 1117012562409111636) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 828753594659684364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701) (lf 1135006073083625524)))) (node (node (node (node (lf 155659) (lf 981891933633462330) (lf 155659) (lf 155659)) (node (lf 134152768102578) (lf 12818571324) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510733373595) (lf 91262283989028) (lf 121510733373595) (lf 121510733373595)) (lf 2105595)) (node (node (lf 13892706439) (lf 1135039060579942512) (lf 13892706439) (lf 13892706439)) (node (lf 516155) (lf 122609103093796) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 7969876243231931924530) (lf 1925315) (lf 1925315)) (lf 3522863)) (node (node (lf 10478164998020038606860) (lf 98961684070440) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 58829979623499) (lf 122610042732604) (lf 58829979623499) (lf 58829979623499)) (lf 7584211023) (lf 3424633)) (node (node (lf 1035923583015338118) (lf 918839883542921280) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7584096273) (lf 747672307484622856) (lf 7584096273) (lf 7584096273)) (lf 16577880247) (lf 98966985670696))) (node (node (node (lf 7158066364012550996100) (lf 927853686511222860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076653869361651826838) (lf 1004410478170505224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605901) (lf 1098979471933243428) (lf 68725718605901) (lf 68725718605901)) (lf 8658067553)) (node (node (lf 12013756563) (lf 8855247882485865283600) (lf 12013756563) (lf 12013756563)) (node (lf 614467) (lf 909832139229970470) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 7969885253729721565240) (lf 16443547845) (lf 16443547845)) (lf 3440961)) (node (node (lf 1564833) (lf 1117004865827602472) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 990899676537126980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175194345) (lf 3506559)) (node (node (lf 10994736874783047434250) (lf 963882476215369804) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089988771729391762) (lf 8560090965708674318344) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 141303956283609) (lf 138551552344104))) (node (node (node (lf 13355786375) (lf 113262784675918) (lf 13355786375) (lf 13355786375)) (node (lf 12953526455) (lf 14965571596) (lf 12953526455) (lf 12953526455)) (node (lf 139103053652125) (lf 990883183660974118) (lf 139103053652125) (lf 139103053652125)) (lf 3187075)) (node (node (lf 14429905047) (lf 963849491537641488) (lf 14429905047) (lf 14429905047)) (node (lf 5839052807) (lf 860288695843356722) (lf 5839052807) (lf 5839052807)) (node (lf 8121098345) (lf 7748542345840383574084) (lf 8121098345) (lf 8121098345)) (lf 3277139)) (node (node (lf 6509830161) (lf 7084369478396991160372) (lf 6509830161) (lf 6509830161)) (node (lf 120960038027460) (lf 1044957722384859206) (lf 120960038027460) (lf 120960038027460)) (lf 16309182643) (lf 927848735286345744)) (node (node (lf 16174817425) (lf 113256140800078) (lf 16174817425) (lf 16174817425)) (node (lf 103367511432038939215052822) (lf 7748524298456525225992) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8389615675) (lf 1116988376039227438))) (node (node (node (lf 5033517067) (lf 117660831187030) (lf 5033517067) (lf 5033517067)) (node (lf 137451705688218) (lf 122610311200780) (lf 137451705688218) (lf 137451705688218)) (node (lf 106390194929471084095537184) (lf 8560172046994641551398) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3178789)) (node (node (lf 6107144219) (lf 9298077833243826683932) (lf 6107144219) (lf 6107144219)) (node (lf 581641) (lf 1004411580903374904) (lf 581641) (lf 581641)) (node (lf 16040943819) (lf 9002956972751445442630) (lf 16040943819) (lf 16040943819)) (lf 3514795)) (node (node (lf 10773132748219717271556) (lf 864791189650931766) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5302231057) (lf 1098993770618060882) (lf 5302231057) (lf 5302231057)) (lf 136905641205941) (lf 837759151358033948)) (node (node (lf 1482805) (lf 138546787385428) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 990883183660941324) (lf 66526963769431) (lf 66526963769431)) (lf 14020102025499227619388) (lf 918841538581725238)))) (node (node (node (node (lf 1204357) (lf 1080971125435793466) (lf 1204357) (lf 1204357)) (node (lf 65424767508531) (lf 120959097626716) (lf 65424767508531) (lf 65424767508531)) (node (lf 8191345281055680184474) (lf 882796790993436708) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105535)) (node (node (lf 9731956873) (lf 702640713149677584) (lf 9731956873) (lf 9731956873)) (node (lf 1564859) (lf 122610311200804) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 8560262125584258891826) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375413)) (node (node (lf 120957017759898) (lf 864791188308672552) (lf 120957017759898) (lf 120957017759898)) (node (lf 99740291233316286277107722) (lf 127558314950716) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16175194347) (lf 3187075)) (node (node (lf 22542605918217) (lf 963875879145603136) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834460741651) (lf 882780298319003656) (lf 47834460741651) (lf 47834460741651)) (lf 2039929) (lf 107215269134376))) (node (node (node (lf 4630618117) (lf 981896882039767116) (lf 4630618117) (lf 4630618117)) (node (lf 31339772813353) (lf 1004413776705437704) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057749) (lf 127550328635428) (lf 68725987057749) (lf 68725987057749)) (lf 8658034753)) (node (node (lf 1482899) (lf 7600977371862391160848) (lf 1482899) (lf 1482899)) (node (lf 1663171) (lf 1004423674323501094) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 8560280143281303289912) (lf 7047274535) (lf 7047274535)) (lf 3547567)) (node (node (lf 1564827) (lf 6443139112) (lf 1564827) (lf 1564827)) (node (lf 5167996941) (lf 1044957722250641476) (lf 5167996941) (lf 5167996941)) (lf 1990771) (lf 878287698908119056)) (node (node (lf 61026049810471) (lf 8043744298613848326220) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972369477) (lf 7748461248061741924360) (lf 48933972369477) (lf 48933972369477)) (lf 141303956185305) (lf 864786796906020910))) (node (node (node (lf 13355901063) (lf 117660831105108) (lf 13355901063) (lf 13355901063)) (node (lf 16711622837) (lf 6375833612) (lf 16711622837) (lf 16711622837)) (node (lf 1135028616763637916) (lf 7231952430489609371686) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3318163)) (node (node (lf 1319049) (lf 1134986279256850448) (lf 1319049) (lf 1319049)) (node (lf 127008023109831) (lf 882810542271004722) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465828) (lf 7969939303522319876164) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424599)) (node (node (lf 12953329821) (lf 8043699249423435006004) (lf 12953329821) (lf 12953329821)) (node (lf 131405532717255) (lf 1004421477716131914) (lf 131405532717255) (lf 131405532717255)) (lf 68727597867061) (lf 981891930814890000)) (node (node (lf 92484965266054652776169490) (lf 981897974907617358) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804250415303) (lf 8560262102494514708488) (lf 135804250415303) (lf 135804250415303)) (lf 16980599003) (lf 837768497676632116))) (node (node (node (lf 9887580933094851559428) (lf 119859854442586) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33539064504349) (lf 134153237331980) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 8560280133385698639910) (lf 942187) (lf 942187)) (lf 3309861)) (node (node (lf 12550643867) (lf 85768350105628) (lf 12550643867) (lf 12550643867)) (node (lf 729157) (lf 990893079467360312) (lf 729157) (lf 729157)) (node (lf 16980467917) (lf 9003056051943247773766) (lf 16980467917) (lf 16980467917)) (lf 3309923)) (node (node (lf 10773348927598900822020) (lf 1116992771199762486) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7584096335) (lf 1044953873624399960) (lf 7584096335) (lf 7584096335)) (lf 1117027414004498612) (lf 927848736091652124)) (node (node (lf 33538661834789) (lf 1117010363385905238) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120901717) (lf 127550328635404) (lf 8120901717) (lf 8120901717)) (lf 17249050869) (lf 981884785264377910)))) (node (node (node (node (lf 1204359) (lf 927847087293972544) (lf 1204359) (lf 1204359)) (node (lf 65424633258023) (lf 860278797419986952) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 1044926379994693668) (lf 1810525) (lf 1810525)) (lf 2056383)) (node (node (lf 5570256915) (lf 864770297587630096) (lf 5570256915) (lf 5570256915)) (node (lf 11806492703664705601592) (lf 105014500868134) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 1044936275599523896) (lf 7852564549) (lf 7852564549)) (lf 3506487)) (node (node (lf 221207) (lf 1080966172666970152) (lf 221207) (lf 221207)) (node (lf 113813212455051) (lf 1004411581708681284) (lf 113813212455051) (lf 113813212455051)) (lf 16040911055) (lf 3416479)) (node (node (lf 57727112241161) (lf 981890278326222912) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026216531) (lf 1098953083654012936) (lf 63228026216531) (lf 63228026216531)) (lf 66527500640313) (lf 13086916648))) (node (node (node (lf 1613957) (lf 1080976073842098252) (lf 1613957) (lf 1613957)) (node (lf 66524279136297) (lf 990866691188293640) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 972886377069330468) (lf 68725987057693) (lf 68725987057693)) (lf 17249050873)) (node (node (lf 98966516678788) (lf 7896134284241535614992) (lf 98966516678788) (lf 98966516678788)) (node (lf 97926681115943859833552900) (lf 1098983323579875366) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 1044942872669356092) (lf 15638257863) (lf 15638257863)) (lf 3162439)) (node (node (lf 1826967) (lf 1117010363385823272) (lf 1826967) (lf 1826967)) (node (lf 6241755205) (lf 1004413780866187334) (lf 6241755205) (lf 6241755205)) (lf 16577896691) (lf 878297594512916496)) (node (node (lf 1071961176664227982) (lf 981896875395989580) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 882780298319200264) (lf 64327135158341) (lf 64327135158341)) (lf 9445854497302812229816) (lf 95668451049518))) (node (node (node (lf 9740061023700435124228) (lf 13087014996) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33539064487979) (lf 108858027065356) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 882796790993616934) (lf 794719) (lf 794719)) (lf 3244301)) (node (node (lf 1777801) (lf 810733701276532764) (lf 1777801) (lf 1777801)) (node (lf 1035941177349128326) (lf 1004423675128807474) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880550) (lf 8560262135479863541828) (lf 136355549880550) (lf 136355549880550)) (lf 3473755)) (node (node (lf 1335331) (lf 9150512901047276126260) (lf 1335331) (lf 1335331)) (node (lf 1071978770998051014) (lf 1099000918181838922) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 112434676557187077582389300) (lf 1116999919636250640)) (node (node (lf 102816619602099) (lf 981902372551442516) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061571270) (lf 4026826764) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16846250203) (lf 963877534721294388))) (node (node (node (lf 5301739535) (lf 131952334995552) (lf 5301739535) (lf 5301739535)) (node (lf 68723839311925) (lf 122607492284452) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990885) (lf 120952453562410) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 12550627467) (lf 9298140883638609985564) (lf 12550627467) (lf 12550627467)) (node (lf 5973254153) (lf 1098983324787834936) (lf 5973254153) (lf 5973254153)) (node (lf 1974501) (lf 9003002010946742485066) (lf 1974501) (lf 1974501)) (lf 3457393)) (node (node (lf 56628003282983) (lf 864793389479493690) (lf 56628003282983) (lf 56628003282983)) (node (lf 925773) (lf 1098997064119607384) (lf 925773) (lf 925773)) (lf 8121147479) (lf 981891931620196380)) (node (node (lf 64325524332597) (lf 1135026961187078234) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398278219) (lf 1044942872669356044) (lf 51133398278219) (lf 51133398278219)) (lf 1153060609606975708) (lf 1135007172595253302))))) (node (node (node (node (node (lf 155653) (lf 927848738104918074) (lf 155653) (lf 155653)) (node (lf 12416622771) (lf 12818571306) (lf 12416622771) (lf 12416622771)) (node (lf 121510733439179) (lf 1098993765584617484) (lf 121510733439179) (lf 121510733439179)) (lf 974943)) (node (node (lf 11745222795) (lf 138551552344160) (lf 11745222795) (lf 11745222795)) (node (lf 11658900734477227950108) (lf 107758515421220) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892547) (lf 9002839868166017318962) (lf 1892547) (lf 1892547)) (lf 3359023)) (node (node (lf 51131384569869) (lf 837768490630152232) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047159817) (lf 122608834625596) (lf 7047159817) (lf 7047159817)) (node (lf 1876173) (lf 8560280160873489334360) (lf 1876173) (lf 1876173)) (lf 3252619)) (node (node (lf 127005875364007) (lf 981886979791339578) (lf 127005875364007) (lf 127005875364007)) (node (lf 925793) (lf 1099005865245966440) (lf 925793) (lf 925793)) (lf 16712130775) (lf 1134996726765027356))) (node (node (node (lf 1597579) (lf 1080969474624847936) (lf 1597579) (lf 1597579)) (node (lf 7010591510958326464662) (lf 122604673794056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294605) (lf 101159096746020) (lf 51133398294605) (lf 51133398294605)) (lf 9445859000902036996286)) (node (node (lf 1728659) (lf 1116971880478474256) (lf 1728659) (lf 1728659)) (node (lf 1597507) (lf 882810541465698342) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 8560172056890246201400) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 1319067) (lf 112155823800360) (lf 1319067) (lf 1319067)) (node (lf 8043708269824413548682) (lf 1004418178778546244) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1657395039200723048) (lf 3383707)) (node (node (lf 10920940896786378440712) (lf 8043708269816829296716) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120410953375891) (lf 8560036922513145774088) (lf 120410953375891) (lf 120410953375891)) (lf 136905775554793) (lf 131952334995496))) (node (node (node (lf 9597689991) (lf 963883583041880142) (lf 9597689991) (lf 9597689991)) (node (lf 94300641436780481776877608) (lf 1098953083654496264) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 139103053766861) (lf 91263491981350) (lf 139103053766861) (lf 139103053766861)) (lf 17248952513)) (node (node (lf 14429642899) (lf 79171280338960) (lf 14429642899) (lf 14429642899)) (node (lf 6912860231) (lf 122610311200810) (lf 6912860231) (lf 6912860231)) (node (lf 15503777959) (lf 8117459212916736180292) (lf 15503777959) (lf 15503777959)) (lf 3342667)) (node (node (lf 4362346525) (lf 9297969756748374245422) (lf 4362346525) (lf 4362346525)) (node (lf 13758980293) (lf 1004423676470984774) (lf 13758980293) (lf 13758980293)) (lf 16577880243) (lf 864780748316999696)) (node (node (lf 1581201) (lf 1135019264605683788) (lf 1581201) (lf 1581201)) (node (lf 12544308438262711230532) (lf 7969876220142187741192) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 8389615731) (lf 107214061436974))) (node (node (node (lf 1812045835) (lf 138551552344148) (lf 1812045835) (lf 1812045835)) (node (lf 104466155454618) (lf 118760074313740) (lf 104466155454618) (lf 104466155454618)) (node (lf 1827031) (lf 7305793449980110340134) (lf 1827031) (lf 1827031)) (lf 3522845)) (node (node (lf 1946378259) (lf 7896125283639350624284) (lf 1946378259) (lf 1946378259)) (node (lf 4765294601) (lf 122607895019576) (lf 4765294601) (lf 4765294601)) (node (lf 1958123) (lf 7969903275824812474438) (lf 1958123) (lf 1958123)) (lf 3408225)) (node (node (lf 1368227) (lf 1135006070466150452) (lf 1368227) (lf 1368227)) (node (lf 647245) (lf 1004423677276291154) (lf 647245) (lf 647245)) (lf 139104664576181) (lf 783715955829489692)) (node (node (lf 8929043885775664726162) (lf 1135026961187029076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 91263491948556) (lf 1777753) (lf 1777753)) (lf 70926889558077) (lf 1135014320561684532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102265520914490) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1499191) (lf 107764958093380) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 801731996492808228) (lf 138003407855819) (lf 138003407855819)) (lf 2105591)) (node (node (lf 13892968591) (lf 1135043458626453624) (lf 13892968591) (lf 13892968591)) (node (lf 516151) (lf 122609640030244) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 9002893911361545863218) (lf 1925283) (lf 1925283)) (lf 3162419)) (node (node (lf 10478164998020239958028) (lf 963869282075574312) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 58829979639883) (lf 120952655151164) (lf 58829979639883) (lf 58829979639883)) (lf 7584210991) (lf 3449251)) (node (node (lf 1035927981061849222) (lf 9150503900445091135552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 801715503818375176) (lf 1728595) (lf 1728595)) (lf 16577781975) (lf 102265520603176))) (node (node (node (lf 1089541) (lf 112155823800355) (lf 1089541) (lf 1089541)) (node (lf 9076653868811560468630) (lf 891817738707189768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398229021) (lf 107756703416356) (lf 51133398229021) (lf 51133398229021)) (lf 8658067521)) (node (node (lf 14161240211) (lf 9150395787665754980368) (lf 14161240211) (lf 14161240211)) (node (lf 680003) (lf 972882534013272102) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 8560181064089500958776) (lf 1892455) (lf 1892455)) (lf 3473729)) (node (node (lf 1826977) (lf 1135019264605519912) (lf 1826977) (lf 1826977)) (node (lf 1679437) (lf 1004423676336767044) (lf 1679437) (lf 1679437)) (lf 17248952553) (lf 3539327)) (node (node (lf 10994736881380117200906) (lf 981896874993287244) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089990970752647314) (lf 9002812823478508863496) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 136905641238745) (lf 810743601377476654))) (node (node (node (lf 11208351879) (lf 1080977173353726030) (lf 11208351879) (lf 11208351879)) (node (lf 16711622839) (lf 105014500835340) (lf 16711622839) (lf 16711622839)) (node (lf 138553297944780) (lf 801731997163995174) (lf 138553297944780) (lf 138553297944780)) (lf 3227907)) (node (node (lf 1237129) (lf 981863890047156240) (lf 1237129) (lf 1237129)) (node (lf 6912794631) (lf 1004403883919212594) (lf 6912794631) (lf 6912794631)) (node (lf 66528037642281) (lf 7969903274725300846660) (lf 66528037642281) (lf 66528037642281)) (lf 3342675)) (node (node (lf 6510092321) (lf 9297978767246163886132) (lf 6510092321) (lf 6510092321)) (node (lf 5302214727) (lf 1099000917913403462) (lf 5302214727) (lf 5302214727)) (lf 9224480056519836713138) (lf 107212048072720)) (node (node (lf 131954281660560) (lf 1117005965339295822) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311441748167) (lf 7969885227341442498568) (lf 119311441748167) (lf 119311441748167)) (lf 8255135803) (lf 1135002774548742190))) (node (node (node (lf 13624270987) (lf 1080981571400237142) (lf 13624270987) (lf 13624270987)) (node (lf 35738222026805) (lf 127556167467020) (lf 35738222026805) (lf 35738222026805)) (node (lf 876645) (lf 8560181054193896308774) (lf 876645) (lf 876645)) (lf 3195173)) (node (node (lf 6107389979) (lf 927827291588378652) (lf 6107389979) (lf 6107389979)) (node (lf 7047159879) (lf 1004413779926663224) (lf 7047159879) (lf 7047159879)) (node (lf 16846250187) (lf 8117540278809540624454) (lf 16846250187) (lf 16846250187)) (lf 3539297)) (node (node (lf 10773348927599102173218) (lf 9150449851752004452406) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 794703) (lf 1099000918718709842) (lf 794703) (lf 794703)) (lf 1135043461982863588) (lf 864780749122306076)) (node (node (lf 33538930286643) (lf 981902372954128470) (lf 33538930286643) (lf 33538930286643)) (node (lf 8120901719) (lf 1098969576328445964) (lf 8120901719) (lf 8120901719)) (lf 114852675792889672658288700) (lf 927848737836482614)))) (node (node (node (node (lf 1335429) (lf 1135009371618508858) (lf 1335429) (lf 1335429)) (node (lf 31339772698647) (lf 127556167467103) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675162) (lf 909818389160312868) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056439)) (node (node (lf 87970662170760) (lf 9297861653864642740240) (lf 87970662170760) (lf 87970662170760)) (node (lf 1564855) (lf 127556167467044) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 9003001997752602951730) (lf 7852597349) (lf 7852597349)) (lf 3424565)) (node (node (lf 270363) (lf 918834384642424872) (lf 270363) (lf 270363)) (node (lf 99740291233317385788735498) (lf 134155384815676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175194343) (lf 3219847)) (node (node (lf 57727112241189) (lf 1116998268757901376) (lf 57727112241189) (lf 57727112241189)) (node (lf 63228026200147) (lf 891787497707962376) (lf 63228026200147) (lf 63228026200147)) (lf 66528306077785) (lf 112161125400616))) (node (node (node (lf 4630814725) (lf 112161125564492) (lf 4630814725) (lf 4630814725)) (node (lf 66524279136309) (lf 945830694914506760) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555767837) (lf 134148203708452) (lf 53332555767837) (lf 53332555767837)) (lf 8657969249)) (node (node (lf 1286277) (lf 918813495263854608) (lf 1286277) (lf 1286277)) (node (lf 1728707) (lf 1044940128051331110) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 891820483057057852) (lf 6912794663) (lf 6912794663)) (lf 3178821)) (node (node (lf 1826971) (lf 131948912214056) (lf 1826971) (lf 1826971)) (node (lf 51132458688581) (lf 1098986074036666436) (lf 51132458688581) (lf 51132458688581)) (lf 7852679251) (lf 89619861667856)) (node (node (lf 11142328850567594852366) (lf 963882476886474828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610195) (lf 7969822176946659196936) (lf 64327403610195) (lf 64327403610195)) (lf 136904835801273) (lf 918829992434565166))) (node (node (node (lf 13356032135) (lf 119857706909780) (lf 13356032135) (lf 13356032135)) (node (lf 16711688377) (lf 14965768204) (lf 16711688377) (lf 16711688377)) (node (lf 1135028616763637916) (lf 7305739406784581795878) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3326211)) (node (node (lf 1515681) (lf 918820090991149084) (lf 1515681) (lf 1515681)) (node (lf 118211393151111) (lf 882803389875388466) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465828) (lf 8117513256112264724548) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490135)) (node (node (lf 1319057) (lf 918833286473154612) (lf 1319057) (lf 1319057)) (node (lf 113813078204559) (lf 1004423676739420234) (lf 113813078204559) (lf 113813078204559)) (lf 66528305913909) (lf 89619862126608)) (node (node (lf 92487031319406406334308386) (lf 1080977167783559246) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 119311441649815) (lf 9002983960264349253640) (lf 119311441649815) (lf 119311441649815)) (lf 16980598971) (lf 864790095440904244))) (node (node (node (lf 9887797105876965343236) (lf 1080983770423492698) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 68723570860085) (lf 105014500835364) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 882803388063301674) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326245)) (node (node (lf 14698127515) (lf 1134992876326518812) (lf 14698127515) (lf 14698127515)) (node (lf 860229) (lf 1044940129259290680) (lf 860229) (lf 860229)) (node (lf 2072811) (lf 8117513259410799607882) (lf 2072811) (lf 2072811)) (lf 3342691)) (node (node (lf 1368103) (lf 963870382258569270) (lf 1368103) (lf 1368103)) (node (lf 6510206993) (lf 1044953867785855064) (lf 6510206993) (lf 6510206993)) (lf 1135041812513980596) (lf 89620667334684)) (node (node (lf 64325524299827) (lf 1135024762163822678) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120967257) (lf 909834881834975244) (lf 8120967257) (lf 8120967257)) (lf 141304224719069) (lf 100066497658934)))) (node (node (node (node (lf 1335431) (lf 927848738507571264) (lf 1335431) (lf 1335431)) (node (lf 93696104730989123407855638) (lf 1004393985495842824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 1098969576328445988) (lf 53332555817045) (lf 53332555817045)) (lf 2023663)) (node (node (lf 5570453523) (lf 918813493921382416) (lf 5570453523) (lf 5570453523)) (node (lf 96718788228421268288241696) (lf 860285396503117862) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 1098979471933276216) (lf 7852564517) (lf 7852564517)) (lf 3277113)) (node (node (lf 221199) (lf 918839882200645672) (lf 221199) (lf 221199)) (node (lf 129207314784459) (lf 909834883244310596) (lf 129207314784459) (lf 129207314784459)) (lf 16040911023) (lf 3441021)) (node (node (lf 31338833158153) (lf 1080969471202164800) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033618214931) (lf 6789149491433807593480) (lf 50033618214931) (lf 50033618214931)) (lf 113643749955258445950943320) (lf 117660831105064))) (node (node (node (lf 1105927) (lf 1117004870861127756) (lf 1105927) (lf 1105927)) (node (lf 35737953542185) (lf 1004423672310235144) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718556749) (lf 1044943972181000228) (lf 68725718556749) (lf 68725718556749)) (lf 17249050865)) (node (node (lf 5838921751) (lf 927820694518611984) (lf 5838921751) (lf 5838921751)) (node (lf 125358017388738) (lf 1099000915765919782) (lf 125358017388738) (lf 125358017388738)) (node (lf 15638257831) (lf 990902974870536252) (lf 15638257831) (lf 15638257831)) (lf 3162443)) (node (node (lf 1564815) (lf 119853210615848) (lf 1564815) (lf 1564815)) (node (lf 5167947789) (lf 945864779774967878) (lf 5167947789) (lf 5167947789)) (lf 16846332147) (lf 810737552788455440)) (node (node (lf 1581231) (lf 8855419052257054507084) (lf 1581231) (lf 1581231)) (node (lf 51133264076869) (lf 891787497708158984) (lf 51133264076869) (lf 51133264076869)) (lf 9187586568371679461560) (lf 107214061338670))) (node (node (node (lf 9731907719) (lf 131952334995540) (lf 9731907719) (lf 9731907719)) (node (lf 67624059232307) (lf 122608834625548) (lf 67624059232307) (lf 67624059232307)) (node (lf 778331) (lf 909818389160493094) (lf 778331) (lf 778331)) (lf 3293453)) (node (node (lf 1777849) (lf 837755299040804892) (lf 1777849) (lf 1777849)) (node (lf 1035945575395639430) (lf 1044940128856637490) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549880548) (lf 9002983993249698086980) (lf 136355549880548) (lf 136355549880548)) (lf 3490139)) (node (node (lf 303139) (lf 963869282746941492) (lf 303139) (lf 303139)) (node (lf 999912930287337614) (lf 972892981051457618) (lf 999912930287337614) (lf 999912930287337614)) (lf 112434528969722038816768052) (lf 1134996725959720976)) (node (node (lf 133602945179827) (lf 117654187327572) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191327264458147414166) (lf 107756703219724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846250171) (lf 981891933230809140))) (node (node (node (lf 5301985295) (lf 131954482479200) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311901) (lf 105015708942372) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 972885277557686314) (lf 1876163) (lf 1876163)) (lf 3244331)) (node (node (lf 14698111115) (lf 1080949679992864796) (lf 14698111115) (lf 14698111115)) (node (lf 7046995977) (lf 1099000916973879352) (lf 7046995977) (lf 7046995977)) (node (lf 16980517069) (lf 8117540285406610391122) (lf 16980517069) (lf 16980517069)) (lf 3482023)) (node (node (lf 30239724199943) (lf 918836585008037946) (lf 30239724199943) (lf 30239724199943)) (node (lf 630801) (lf 1099000919121363032) (lf 630801) (lf 630801)) (lf 8121147447) (lf 89620667432988)) (node (node (lf 64325255864357) (lf 1117024657037197408) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626072694859) (lf 1098986069003108364) (lf 67626072694859) (lf 67626072694859)) (lf 1056891) (lf 1135014320695902262))))) (node (node (node (node (node (lf 286725) (lf 107214866645050) (lf 286725) (lf 286725)) (node (lf 16443154611) (lf 105015306608690) (lf 16443154611) (lf 16443154611)) (node (lf 121510733439131) (lf 990910671452045324) (lf 121510733439131) (lf 121510733439131)) (lf 909407)) (node (node (lf 13892706443) (lf 1117024662070427760) (lf 13892706443) (lf 13892706443)) (node (lf 1564735) (lf 122608700391460) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1044932977064640562) (lf 1892515) (lf 1892515)) (lf 3440943)) (node (node (lf 10478164998020239958042) (lf 864790088797028392) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1663051) (lf 122609640030268) (lf 1663051) (lf 1663051)) (node (lf 2072781) (lf 9003002018643323879512) (lf 2072781) (lf 2072781)) (lf 3375481)) (node (node (lf 819750800901554310) (lf 9298140900131284402234) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 794641) (lf 1099005860212703327) (lf 794641) (lf 794641)) (lf 16712130743) (lf 1135014318951071772))) (node (node (node (lf 1335443) (lf 1080971125838446656) (lf 1335443) (lf 1335443)) (node (lf 9076653869361651925158) (lf 882810539452432392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605909) (lf 990893079265738788) (lf 68725718605909) (lf 68725718605909)) (lf 8658067577)) (node (node (lf 12013723795) (lf 7084360451406527102992) (lf 12013723795) (lf 12013723795)) (node (lf 565315) (lf 882796792805621798) (lf 565315) (lf 565315)) (node (lf 2007269) (lf 9002893914660080746552) (lf 2007269) (lf 2007269)) (lf 3375425)) (node (node (lf 1319063) (lf 112156629106728) (lf 1319063) (lf 1319063)) (node (lf 8634004080183119200394) (lf 972885278027612228) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175194345) (lf 3408255)) (node (node (lf 58827831894059) (lf 927853679867445324) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970954113218) (lf 7305712368694143107080) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 136905775456473) (lf 131954482479144))) (node (node (node (lf 10134560903) (lf 981897981551394894) (lf 10134560903) (lf 10134560903)) (node (lf 106115288719541) (lf 1099000913752653832) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510733389981) (lf 882796790993469478) (lf 121510733389981) (lf 121510733389981)) (lf 1157563659344281792)) (node (node (lf 12282159239) (lf 1116971880478834704) (lf 12282159239) (lf 12282159239)) (node (lf 5302181895) (lf 127556167467050) (lf 5302181895) (lf 5302181895)) (node (lf 9076870068535266164902) (lf 8560181070686570725444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162451)) (node (node (lf 6509830173) (lf 981880382721572910) (lf 6509830173) (lf 6509830173)) (node (lf 14832738507) (lf 1044943978019749958) (lf 14832738507) (lf 14832738507)) (lf 16846315731) (lf 878307490117713936)) (node (node (lf 1974465) (lf 9150666036628746534988) (lf 1974465) (lf 1974465)) (node (lf 48934106587207) (lf 8560172030501967134728) (lf 48934106587207) (lf 48934106587207)) (lf 8389615723) (lf 1080959579020197934))) (node (node (node (lf 2885787659) (lf 981902379597906006) (lf 2885787659) (lf 2885787659)) (node (lf 137451705688242) (lf 122610042732556) (lf 137451705688242) (lf 137451705688242)) (node (lf 1827023) (lf 7969876236634862157862) (lf 1827023) (lf 1827023)) (lf 3359007)) (node (node (lf 1946378251) (lf 8043699236229295472668) (lf 1946378251) (lf 1946378251)) (node (lf 729159) (lf 882810542673657912) (lf 729159) (lf 729159)) (node (lf 2056427) (lf 9002920943954426413126) (lf 2056427) (lf 2056427)) (lf 3440993)) (node (node (lf 1466531) (lf 9150666023434607001652) (lf 1466531) (lf 1466531)) (node (lf 6510207053) (lf 1044950569250971730) (lf 6510207053) (lf 6510207053)) (lf 139104933028069) (lf 810737553593761820)) (node (node (lf 8929061900174174208146) (lf 131948912312404) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973401685) (lf 882796790993436684) (lf 5973401685) (lf 5973401685)) (lf 68727329235005) (lf 837769597188259894)))) (node (node (node (node (lf 1106053) (lf 107214866743354) (lf 1106053) (lf 1106053)) (node (lf 31339772796967) (lf 115461539487826) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 828753594659684388) (lf 120410684874907) (lf 120410684874907)) (lf 2105583)) (node (node (lf 1187857) (lf 6641530507245635469328) (lf 1187857) (lf 1187857)) (node (lf 516143) (lf 118760074313764) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 7969885250431186681906) (lf 1990851) (lf 1990851)) (lf 3227955)) (node (node (lf 14832345243) (lf 98962489376808) (lf 14832345243) (lf 14832345243)) (node (lf 99739700883462732043010058) (lf 122610311200828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7449960495) (lf 3473785)) (node (node (lf 8486322024707295297670) (lf 927847082797678656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618231379) (lf 828737101985251336) (lf 50033618231379) (lf 50033618231379)) (lf 16577781943) (lf 107214866432040))) (node (node (node (lf 2483101701) (lf 112163272949836) (lf 2483101701) (lf 2483101701)) (node (lf 1515577) (lf 891787499385962504) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 111055640952868) (lf 68725718605853) (lf 68725718605853)) (lf 8658034801)) (node (node (lf 14161436819) (lf 9297969740255699828752) (lf 14161436819) (lf 14161436819)) (node (lf 1614019) (lf 990896932522786854) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 9002902921859335503928) (lf 7986815079) (lf 7986815079)) (lf 3506497)) (node (node (lf 1269911) (lf 113256140750888) (lf 1269911) (lf 1269911)) (node (lf 5167996997) (lf 1044942878508122180) (lf 5167996997) (lf 5167996997)) (lf 1974505) (lf 102265520676922)) (node (node (lf 1433647) (lf 112156629172300) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 7231952413996934955016) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905641238713) (lf 819750800632234030))) (node (node (node (lf 13355835527) (lf 1117005970372755534) (lf 13355835527) (lf 13355835527)) (node (lf 12953526453) (lf 122606686879756) (lf 12953526453) (lf 12953526453)) (node (lf 121510666272924) (lf 7453286337776762372134) (lf 121510666272924) (lf 121510666272924)) (lf 3285391)) (node (node (lf 1515671) (lf 1080943082923098128) (lf 1515671) (lf 1515671)) (node (lf 47834057990151) (lf 97862910705714) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584161833) (lf 8117477227315245695044) (lf 7584161833) (lf 7584161833)) (lf 3424597)) (node (node (lf 1319069) (lf 864790090139303988) (lf 1319069) (lf 1319069)) (node (lf 7449731147) (lf 1004418179181199434) (lf 7449731147) (lf 7449731147)) (lf 2007157) (lf 963877532305375248)) (node (node (lf 1466419) (lf 963883576398102606) (lf 1466419) (lf 1466419)) (node (lf 135804250415315) (lf 8560181037701221892104) (lf 135804250415315) (lf 135804250415315)) (lf 16980599027) (lf 1135014320159031342))) (node (node (node (lf 13624369291) (lf 1135024766928781398) (lf 13624369291) (lf 13624369291)) (node (lf 35738222026781) (lf 127550328922124) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 8117477210822571278374) (lf 942181) (lf 942181)) (lf 3227941)) (node (node (lf 10537361555) (lf 8855364982673246896156) (lf 10537361555) (lf 10537361555)) (node (lf 5973270537) (lf 972882535221231672) (lf 5973270537) (lf 5973270537)) (node (lf 16980517099) (lf 8560262136579375169606) (lf 16980517099) (lf 16980517099)) (lf 3162467)) (node (node (lf 10773348921001831055364) (lf 918834385984782390) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 925775) (lf 990910678095855704) (lf 925775) (lf 925775)) (lf 9298276040563618513076) (lf 918823944650850332)) (node (node (lf 31339638579237) (lf 8855419057754612645974) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288981) (lf 111055640952844) (lf 6510288981) (lf 6510288981)) (lf 14020102025499227422780) (lf 107214598209590)))) (node (node (node (node (lf 1597573) (lf 1135014320964337722) (lf 1597573) (lf 1597573)) (node (lf 65424767508519) (lf 122604673400840) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029609626) (lf 972868784883023908) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056431)) (node (node (lf 1204243) (lf 819734300642836496) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 127558314950692) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 9003056040948131495986) (lf 7047258181) (lf 7047258181)) (lf 3359031)) (node (node (lf 270359) (lf 100061195714600) (lf 270359) (lf 270359)) (node (lf 120410416455883) (lf 891820491177246788) (lf 120410416455883) (lf 120410416455883)) (lf 16175194319) (lf 3375485)) (node (node (lf 31338833174537) (lf 963875879816708160) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033483997203) (lf 972852292208590856) (lf 50033483997203) (lf 50033483997203)) (lf 66528306077753) (lf 112163272884264))) (node (node (node (lf 1122437) (lf 112163273048140) (lf 1122437) (lf 1122437)) (node (lf 35737953558569) (lf 972852292678778888) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057741) (lf 891820483057057828) (lf 68725987057741) (lf 68725987057741)) (lf 8657969217)) (node (node (lf 1482909) (lf 8855355968876922372112) (lf 1482909) (lf 1482909)) (node (lf 1613893) (lf 1044926379995160614) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 972885277557686332) (lf 16040927463) (lf 16040927463)) (lf 3293509)) (node (node (lf 1237135) (lf 136347495596072) (lf 1237135) (lf 1237135)) (node (lf 42336231399437) (lf 1098986069003329604) (lf 42336231399437) (lf 42336231399437)) (lf 7852679219) (lf 107212047712272)) (node (node (lf 11142328850567594819598) (lf 8855401037858544992332) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995625029) (lf 8560117987306438590472) (lf 51132995625029) (lf 51132995625029)) (lf 9445854497302812360920) (lf 918841538044854318))) (node (node (node (lf 1122313) (lf 119859854393428) (lf 1122313) (lf 1122313)) (node (lf 1116998273120780468) (lf 107764957872140) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 138553297830044) (lf 8117396146029278461990) (lf 138553297830044) (lf 138553297830044)) (lf 3211529)) (node (node (lf 1777825) (lf 1080949679992406044) (lf 1777825) (lf 1777825)) (node (lf 1035945575865442498) (lf 1004410480989077554) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131957033582820) (lf 9002956971651933814852) (lf 131957033582820) (lf 131957033582820)) (lf 3359067)) (node (node (lf 1581217) (lf 927840485727911988) (lf 1581217) (lf 1581217)) (node (lf 131405532717199) (lf 1044946171204460618) (lf 131405532717199) (lf 131405532717199)) (lf 68727329300533) (lf 107212048171024)) (node (node (lf 92487031301390908245950482) (lf 1117005965339394126) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164807) (lf 9003056017858387312648) (lf 135804116164807) (lf 135804116164807)) (lf 16846315739) (lf 918841538447507508))) (node (node (node (lf 9887797112474035109892) (lf 1135026963804553306) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 68723570860061) (lf 122606686879780) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 945853783786012714) (lf 1892581) (lf 1892581)) (lf 3211559)) (node (node (lf 12550627475) (lf 963856088607408156) (lf 12550627475) (lf 12550627475)) (node (lf 565257) (lf 1044936275599810616) (lf 565257) (lf 565257)) (node (lf 1925325) (lf 9002956974950468698186) (lf 1925325) (lf 1925325)) (lf 3285391)) (node (node (lf 30239724216359) (lf 981884780768084022) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583948817) (lf 1044957723592818776) (lf 7583948817) (lf 7583948817)) (lf 1135043461982748852) (lf 107212853379100)) (node (node (lf 64324987412517) (lf 1080983764853325914) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711885015) (lf 972885277557686284) (lf 16711885015) (lf 16711885015)) (lf 17249050845) (lf 107214598307894)))) (node (node (node (node (lf 1597575) (lf 981890282822516800) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123407757334) (lf 1004400582565707784) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817037) (lf 828760191729549348) (lf 53332555817037) (lf 53332555817037)) (lf 2023647)) (node (node (lf 1237139) (lf 927820693310341136) (lf 1237139) (lf 1237139)) (node (lf 11806492703664705601568) (lf 860288695038050342) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6778560549) (lf 7305793459875714990136) (lf 6778560549) (lf 6778560549)) (lf 3359035)) (node (node (lf 778267) (lf 105558753935400) (lf 778267) (lf 778267)) (node (lf 129207314800843) (lf 1004413780731969604) (lf 129207314800843) (lf 129207314800843)) (lf 16040714415) (lf 3506557)) (node (node (lf 57728185999397) (lf 1135012667535917120) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020455122562727954) (lf 747672308961034248) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 113643749955258445950943288) (lf 119857706909736))) (node (node (node (lf 2617319431) (lf 1135019267223158860) (lf 2617319431) (lf 2617319431)) (node (lf 66524816023605) (lf 1044940126038065160) (lf 66524816023605) (lf 66524816023605)) (node (lf 51132995575837) (lf 1098987168514752548) (lf 51132995575837) (lf 51132995575837)) (lf 17249050817)) (node (node (lf 1237127) (lf 8855364976076177129488) (lf 1237127) (lf 1237127)) (node (lf 125357547602052) (lf 107764957872170) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 1044956066809086012) (lf 16040911047) (lf 16040911047)) (lf 3244363)) (node (node (lf 1826959) (lf 131948912312360) (lf 1826959) (lf 1826959)) (node (lf 6241755149) (lf 1004418178912763974) (lf 6241755149) (lf 6241755149)) (lf 16443662547) (lf 878301992559493136)) (node (node (lf 1433745) (lf 9298140910026889052236) (lf 1433745) (lf 1433745)) (node (lf 64327672078421) (lf 1044909887320457224) (lf 64327672078421) (lf 64327672078421)) (lf 9445854497302006923448) (lf 981880387217866798))) (node (node (node (lf 9731907717) (lf 131954482479188) (lf 9731907717) (lf 9731907717)) (node (lf 67624059232299) (lf 122609103093772) (lf 67624059232299) (lf 67624059232299)) (node (lf 778327) (lf 990883183661121574) (lf 778327) (lf 778327)) (lf 3375389)) (node (node (lf 14564139145) (lf 9297996768450533867548) (lf 14564139145) (lf 14564139145)) (node (lf 8486466157489704943750) (lf 1044932977064927282) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960491) (lf 9003002007648207601732) (lf 7449960491) (lf 7449960491)) (lf 3539291)) (node (node (lf 319523) (lf 981883681256456244) (lf 319523) (lf 319523)) (node (lf 1071978770998050958) (lf 972892974609006674) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 112434676543674628493180980) (lf 1135014318145765392)) (node (node (lf 133603213615283) (lf 1117010363385823316) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061571222) (lf 91262283989004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16846119099) (lf 98966986031156))) (node (node (node (lf 9731956875) (lf 136350381572192) (lf 9731956875) (lf 9731956875)) (node (lf 68723570810909) (lf 122607894986788) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876131) (lf 1098999263142838314) (lf 1876131) (lf 1876131)) (lf 3260715)) (node (node (lf 14698373275) (lf 1134992876326617116) (lf 14698373275) (lf 14698373275)) (node (lf 860249) (lf 107764957872188) (lf 860249) (lf 860249)) (node (lf 2072817) (lf 8560262143176444936274) (lf 2072817) (lf 2072817)) (lf 3539313)) (node (node (lf 56628540203047) (lf 927843784262795322) (lf 56628540203047) (lf 56628540203047)) (node (lf 7584096333) (lf 1044956066809110620) (lf 7584096333) (lf 7584096333)) (lf 7986667575) (lf 107212853477404)) (node (node (lf 64325524299813) (lf 1135039055815114848) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961242) (lf 972888576092618764) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056863) (lf 864793393975787578))))) (node (node (node (node (node (lf 155655) (lf 981886984287633466) (lf 155655) (lf 155655)) (node (lf 16443187381) (lf 105015709261880) (lf 16443187381) (lf 16443187381)) (node (lf 138003542139083) (lf 1098999263142838284) (lf 138003542139083) (lf 138003542139083)) (lf 115457138689183988937637950)) (node (node (lf 11745222791) (lf 1135039058432458864) (lf 11745222791) (lf 11745222791)) (node (lf 532543) (lf 122608834625572) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 1098976173398392882) (lf 1990891) (lf 1990891)) (lf 3457327)) (node (node (lf 85837127663781805736280076) (lf 927840484519739432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 50033081294923) (lf 118760074313788) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063198040268) (lf 9003056061838852423768) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 3408249)) (node (node (lf 1035927981531652258) (lf 1135009369001033786) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 925713) (lf 1099005867393450088) (lf 925713) (lf 925713)) (lf 16577880279) (lf 95668450738216))) (node (node (node (lf 1597587) (lf 1135012670153392192) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651925142) (lf 882780300131205128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294557) (lf 1044936275599491108) (lf 51133398294557) (lf 51133398294557)) (lf 8658067569)) (node (node (lf 14161207443) (lf 810727104206766096) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 1004410480183771174) (lf 581699) (lf 581699)) (node (lf 1876165) (lf 7748524324844804292664) (lf 1876165) (lf 1876165)) (lf 3408193)) (node (node (lf 1319055) (lf 1080976068271767592) (lf 1319055) (lf 1319055)) (node (lf 8634058123378647646346) (lf 1004421477313478724) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1974511) (lf 3441023)) (node (node (lf 10994520702000933650442) (lf 8855365009061525962828) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 981902380672499858) (lf 7969795155348894924808) (lf 981902380672499858) (lf 981902380672499858)) (lf 141303956283625) (lf 138549404860456))) (node (node (node (lf 11208302727) (lf 113260637192270) (lf 11208302727) (lf 11208302727)) (node (lf 12416639157) (lf 12818087948) (lf 12416639157) (lf 12416639157)) (node (lf 139103053766813) (lf 909818389160345638) (lf 139103053766813) (lf 139103053766813)) (lf 3162371)) (node (node (lf 14429642887) (lf 8043744265628499492880) (lf 14429642887) (lf 14429642887)) (node (lf 6912925767) (lf 127558314950698) (lf 6912925767) (lf 6912925767)) (node (lf 1908841) (lf 9002902928456405270596) (lf 1908841) (lf 1908841)) (lf 3227987)) (node (node (lf 4362346513) (lf 6863008549512073887796) (lf 4362346513) (lf 4362346513)) (node (lf 14832738501) (lf 1044943972181205062) (lf 14832738501) (lf 14832738501)) (lf 16846315699) (lf 918841536031588368)) (node (node (lf 1974417) (lf 981897974504915022) (lf 1974417) (lf 1974417)) (node (lf 103367511432038939215151126) (lf 9002893888271801679880) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389615707) (lf 1080971124630487086))) (node (node (node (lf 5033271307) (lf 117658683703382) (lf 5033271307) (lf 5033271307)) (node (lf 1126004372998078618) (lf 120952655151116) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321753) (lf 8117450189224807006246) (lf 6510321753) (lf 6510321753)) (lf 3490079)) (node (node (lf 3959660571) (lf 918820092333621276) (lf 3959660571) (lf 3959660571)) (node (lf 860231) (lf 1004410481391730744) (lf 860231) (lf 860231)) (node (lf 1925323) (lf 7969939304621831503942) (lf 1925323) (lf 1925323)) (lf 3490145)) (node (node (lf 29139809902597) (lf 7527136373262611120182) (lf 29139809902597) (lf 29139809902597)) (node (lf 7583948877) (lf 1044957723190165586) (lf 7583948877) (lf 7583948877)) (lf 139104933028021) (lf 819744752848519196)) (node (node (lf 8929061901273685835922) (lf 136347495694420) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510288983) (lf 909818389160312844) (lf 6510288983) (lf 6510288983)) (lf 14020102025499227619420) (lf 864791194952532022)))) (node (node (node (node (lf 1138821) (lf 1080966176089964602) (lf 1138821) (lf 1138821)) (node (lf 31339772796951) (lf 118760074371160) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675210) (lf 91263491948580) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105567)) (node (node (lf 1140957193) (lf 7084252365015470014480) (lf 1140957193) (lf 1140957193)) (node (lf 1581247) (lf 122610042732580) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 8560181060790966075442) (lf 1990819) (lf 1990819)) (lf 3277107)) (node (node (lf 14832378013) (lf 837769590141796392) (lf 14832378013) (lf 14832378013)) (node (lf 99740291179273090748661770) (lf 127556167467068) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7449731119) (lf 3539321)) (node (node (lf 31338833174565) (lf 8855365002464456196160) (lf 31338833174565) (lf 31338833174565)) (node (lf 63227757764691) (lf 74770817515528) (lf 63227757764691) (lf 63227757764691)) (lf 16577650871) (lf 105564055535656))) (node (node (node (lf 2483134469) (lf 963882483530252364) (lf 2483134469) (lf 2483134469)) (node (lf 35737953558581) (lf 1004411577682149384) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555767885) (lf 120952453562404) (lf 53332555767885) (lf 53332555767885)) (lf 8658034785)) (node (node (lf 1286291) (lf 9298023783451228373008) (lf 1286291) (lf 1286291)) (node (lf 1630403) (lf 990883183862710310) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 8560262128882793775160) (lf 7047274567) (lf 7047274567)) (lf 3522881)) (node (node (lf 1269903) (lf 1080977167783411752) (lf 1269903) (lf 1269903)) (node (lf 6241755211) (lf 1044942872669577284) (lf 6241755211) (lf 6241755211)) (lf 2105585) (lf 734172510832263184)) (node (node (lf 25841409253391) (lf 1135019264605585484) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133264076883) (lf 7305739390291907379208) (lf 51133264076883) (lf 51133264076883)) (lf 136905641107641) (lf 837765199141748782))) (node (node (node (lf 11208417415) (lf 1135020368882270286) (lf 11208417415) (lf 11208417415)) (node (lf 136902151184565) (lf 122607894986764) (lf 136902151184565) (lf 136902151184565)) (node (lf 138553297944732) (lf 828753594928267302) (lf 138553297944732) (lf 138553297944732)) (lf 3293443)) (node (node (lf 1777815) (lf 1116971880478933008) (lf 1777815) (lf 1777815)) (node (lf 98531217821735768159698950) (lf 122607492366386) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032745) (lf 9002920942854914785348) (lf 8121032745) (lf 8121032745)) (lf 3408215)) (node (node (lf 10805813393) (lf 864790090944610356) (lf 10805813393) (lf 10805813393)) (node (lf 61028197556295) (lf 972888583004946506) (lf 61028197556295) (lf 61028197556295)) (lf 68727597867093) (lf 981874338628845584)) (node (node (lf 32439284441139) (lf 8855401038958056620110) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748119) (lf 9002902895471056437256) (lf 119311441748119) (lf 119311441748119)) (lf 16980599019) (lf 819754099167117364))) (node (node (node (lf 42333143965709) (lf 119857706958938) (lf 42333143965709) (lf 42333143965709)) (node (lf 68723839311931) (lf 127558314950668) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 8560262118987189125158) (lf 876647) (lf 876647)) (lf 3260709)) (node (node (lf 10537361547) (lf 981870486714220572) (lf 10537361547) (lf 10537361547)) (node (lf 7047012361) (lf 1004421476508172344) (lf 7047012361) (lf 7047012361)) (node (lf 1974507) (lf 9002983994349209714758) (lf 1974507) (lf 1974507)) (lf 3228003)) (node (node (lf 88255274414891845003001860) (lf 9150503894947532996662) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 647185) (lf 1004423677678944344) (lf 647185) (lf 647185)) (lf 1135043461982863540) (lf 918841536836894748)) (node (node (lf 64325255864371) (lf 1080981565830070358) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526963769429) (lf 120952453562380) (lf 66526963769429) (lf 66526963769429)) (lf 16980599005) (lf 963877534855512118)))) (node (node (node (node (lf 1138823) (lf 918839888039215168) (lf 1138823) (lf 1138823)) (node (lf 30239992635415) (lf 122604673597448) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 990883183660941348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056415)) (node (node (lf 3422773267) (lf 837748699420753936) (lf 3422773267) (lf 3422773267)) (node (lf 70922862567481) (lf 134155384815652) (lf 70922862567481) (lf 70922862567481)) (node (lf 7047258149) (lf 909828284765143096) (lf 7047258149) (lf 7047258149)) (lf 3424567)) (node (node (lf 778273) (lf 1116992771199516712) (lf 778273) (lf 778273)) (node (lf 129206509478091) (lf 891820484734795844) (lf 129206509478091) (lf 129206509478091)) (lf 16040943823) (lf 3391869)) (node (node (lf 57728185999399) (lf 9150548936441364922432) (lf 57728185999399) (lf 57728185999399)) (node (lf 63227623530515) (lf 1044909887320260616) (lf 63227623530515) (lf 63227623530515)) (lf 66528305946681) (lf 113262784528424))) (node (node (node (lf 13221568645) (lf 1080976071694614604) (lf 13221568645) (lf 13221568645)) (node (lf 66524816023607) (lf 1004421473286946824) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555702301) (lf 972885277557686308) (lf 53332555702301) (lf 53332555702301)) (lf 8657838145)) (node (node (lf 1482885) (lf 927820693713305616) (lf 1482885) (lf 1482885)) (node (lf 5704884293) (lf 1044957720237375526) (lf 5704884293) (lf 5704884293)) (node (lf 16577798375) (lf 990899676335603772) (lf 16577798375) (lf 16577798375)) (lf 3342661)) (node (node (lf 1564823) (lf 117654187327528) (lf 1564823) (lf 1564823)) (node (lf 51132458688525) (lf 1099000917779185732) (lf 51132458688525) (lf 51132458688525)) (lf 7718199347) (lf 783715955024183312)) (node (node (lf 16040452263) (lf 9298122895628379537484) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045651) (lf 9002839845076273135624) (lf 64327672045651) (lf 64327672045651)) (lf 9445854497302812360888) (lf 927848737299611694))) (node (node (node (lf 2751602697) (lf 10939531348) (lf 2751602697) (lf 2751602697)) (node (lf 1531963) (lf 107758515421196) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 8560118003799113007142) (lf 1826911) (lf 1826911)) (lf 3178765)) (node (node (lf 1515657) (lf 8043591149838238384156) (lf 1515657) (lf 1515657)) (node (lf 963883583311200390) (lf 972882534818578482) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355080093924) (lf 8117540277710028996676) (lf 136355080093924) (lf 136355080093924)) (lf 3391835)) (node (node (lf 12953329809) (lf 8855364995867386429492) (lf 12953329809) (lf 12953329809)) (node (lf 131405532684431) (lf 1044957722653294666) (lf 131405532684431) (lf 131405532684431)) (lf 68727329169461) (lf 1080971122617221136)) (node (node (lf 92487031319405306755432466) (lf 1135020364117311566) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 118211661586583) (lf 91262015537164) (lf 118211661586583) (lf 118211661586583)) (lf 16846315707) (lf 107214463991860))) (node (node (node (lf 3154255887) (lf 1135026965952036954) (lf 3154255887) (lf 3154255887)) (node (lf 35738221977629) (lf 14965620772) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925349) (lf 1098976173398310954) (lf 1925349) (lf 1925349)) (lf 3424553)) (node (node (lf 14698111123) (lf 981870487116922908) (lf 14698111123) (lf 14698111123)) (node (lf 7047159877) (lf 1044957721445335096) (lf 7047159877) (lf 7047159877)) (node (lf 16980517093) (lf 8117540281008563880010) (lf 16980517093) (lf 16980517093)) (lf 3408241)) (node (node (lf 25841275035655) (lf 1116992771199860790) (lf 25841275035655) (lf 25841275035655)) (node (lf 794701) (lf 1098997069152944216) (lf 794701) (lf 794701)) (lf 2023543) (lf 981874339434151964)) (node (node (lf 33538930286629) (lf 1117012562409160794) (lf 33538930286629) (lf 33538930286629)) (node (lf 16644776150) (lf 990899676335603724) (lf 16644776150) (lf 16644776150)) (lf 16980549853) (lf 1080971125167358006)))) (node (node (node (node (lf 1204363) (lf 105564055797824) (lf 1204363) (lf 1204363)) (node (lf 101717107957927) (lf 1004403881100640264) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 97860561813540) (lf 68725987057755) (lf 68725987057755)) (lf 2023615)) (node (node (lf 1269907) (lf 79171279978512) (lf 1269907) (lf 1269907)) (node (lf 11806492703664705568800) (lf 105014501015590) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908965) (lf 7748515317645549535288) (lf 1908965) (lf 1908965)) (lf 3506491)) (node (node (lf 778263) (lf 1080969471201902632) (lf 778263) (lf 778263)) (node (lf 120410416439435) (lf 945863686705791044) (lf 120410416439435) (lf 120410416439435)) (lf 8855513644349823500462) (lf 3539325)) (node (node (lf 57727112224777) (lf 927853679062138956) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020456222074355730) (lf 7231871349203642138632) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 113643749955258445950812216) (lf 10939531304))) (node (node (node (lf 4764803079) (lf 1135019269370642508) (lf 4764803079) (lf 4764803079)) (node (lf 66524279119913) (lf 1044909887320743944) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718556701) (lf 1044953867785797668) (lf 68725718556701) (lf 68725718556701)) (lf 17249018097)) (node (node (lf 1499287) (lf 963849490866536464) (lf 1499287) (lf 1499287)) (node (lf 1026932878448541828) (lf 122608700391466) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 1098999263142838332) (lf 16040911015) (lf 16040911015)) (lf 3260747)) (node (node (lf 8191210140627507527822) (lf 136347495694376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458639373) (lf 972886377539240006) (lf 51132458639373) (lf 51132458639373)) (lf 16443662515) (lf 837759150552727568)) (node (node (lf 1974447) (lf 1080976068271931468) (lf 1974447) (lf 1974447)) (node (lf 64327403610181) (lf 1098953083654209544) (lf 64327403610181) (lf 64327403610181)) (lf 9445854496202495295672) (lf 981891932828155950))) (node (node (node (lf 79174032212100) (lf 136352529055828) (lf 79174032212100) (lf 79174032212100)) (node (lf 94905178124558541550665754) (lf 115461539381260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 1044926379994873894) (lf 778319) (lf 778319)) (lf 3391773)) (node (node (lf 972878685320429704) (lf 864776896805077020) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 581701) (lf 1044957721042681906) (lf 581701) (lf 581701)) (node (lf 8255266859) (lf 9003056050843736145988) (lf 8255266859) (lf 8255266859)) (lf 3318163)) (node (node (lf 352291) (lf 1080962874132398132) (lf 352291) (lf 352291)) (node (lf 1071978770998018190) (lf 1004421478253002834) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 139104933028083) (lf 89620666974236)) (node (node (lf 6863008549520194945170) (lf 119853210615892) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061472918) (lf 801731996492808204) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9298289549712696230074) (lf 1080962877555081268))) (node (node (node (lf 9731956871) (lf 136352529055840) (lf 9731956871) (lf 9731956871)) (node (lf 11658630518499585720348) (lf 14965768228) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1925351) (lf 828760191998033970) (lf 1925351) (lf 1925351)) (lf 3309867)) (node (node (lf 1286173) (lf 864786790262095912) (lf 1286173) (lf 1286173)) (node (lf 729097) (lf 107758515421244) (lf 729097) (lf 729097)) (node (lf 1974477) (lf 9002984000946279481426) (lf 1974477) (lf 1974477)) (lf 3277173)) (node (node (lf 88859811120682653817520134) (lf 102261024522298) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6510190609) (lf 1044957723861254236) (lf 6510190609) (lf 6510190609)) (lf 16712130803) (lf 1080953531236483100)) (node (node (lf 11363716799950966136882) (lf 105012488036360) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 104576584825608357357895706) (lf 990902974870536204) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007727) (lf 918836589504331834))))))
set_option maxRecDepth 524288 in
private def p18896 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5be0ad816e834f057c0d341d782c2075a0e9c16103a50b3e1438d0885370a1c14d4299850e0a6215cc2a505710a9e15382ce873f0aac1cf43ff88b60ffa357c6b10d5d1a26358868882431ba409046618dd21982351c6e90db5002e351800a8ce71a8c339464f8dbe193a32dc6df0cb51be637d86f88d0f1bec34346cd8e161b32349c70b0d251b4638586d08dff1c6438b46d78e321b5a377c7230ddd1b5639186d48d3b1c8c34e46958e461a5237ac6f50dfd1a8637a86a08d371bd434d46bd8e061af232cc7030cb11bb638886ec8c8f1c4432346c58e221b12303c72b0c0d1c8639286068de71ca430346f18e4e181a377c7210c0d11ce37784728ddb1bb423946678de611ca329c6f108e5048633381208017194c005464f8c9e002a325c64b0015191e323800a84bf0a2412f426185120982200c45b08010f1e22e83c6879311741e44d0f86f2343a186c2a906190c461548310873b0aac1ce446988b211a2276c2ad09d9363e0a58d8e9b030a446c042bd855a0af268ac4611a2935be1478d6e9aeb058c6ba4d5588c635526b8c2911ae135de1598d769aa709346b24d2b8c6e34aa696c4e11aa50eb62a483ac9a3f059468f4921888e24820dcc29503710d862328360881f118420742bb855a0aea194c2b106510c8e158832286430ac4190435b88ca0d6a1acc46506b10d7e232835e844b0a4c1124229852608a2115c29304550996148826484c70a44131418b82c6062a0c3c163030d06360b1818c83bf05940ef41e382ca078a1d3c2b3074d06160b1818485b70abc16d43e188c60f821efc46307bd0f7623183dc84470a4c11142278526089a0f3c16503cd07860b281e083cb05940f242d9855e0b6216ac2af05a90b5e15782d6864b0ac4192432785620c9a1d5c2b307550f6623183d887b7118c1ed42a1851e0a82488c5151221105e230841688271184209441188c2104220ac4610829320e1588c82810f0abc0434d1d849636421d2c2b30749345e2318d1c8da70a4c69646c180721b0233bc70b0ced1a6634c86978dd21b4a27bc70b0d2d13b62538d1685bb13b427b8490810f014c26182dc8107021c04180289b27120c00e81889b230a4c2c280bf044d363e22c863708d136361368d8a87530acc1d44d8b886635e26c4c14304da361e07381049b0b03ec03e813e9aa318bc22e83fd071a1b5436b87230e321b843678d51022a0f1a6c1c49f09ad198e35886629af3052c6bc43fd81d6172c1c683fc9b03174c13242bd806e0af26bfc46307ed144e25d84d68a23144c28884909afb0a4c05f82229af7051421984590c5e35442cd86e50e131c2c384478d88b2051421984688ec31d843c887a10f1a09b46bc43a98a9202b41d44d7988b218dc2348d3b0539099e14882668d031a8c3404d7781460eaa6bac04703150e962308463074907560b081d49ae70acc05183a89ae3174c1334d6f8c7a0a826b6c2b3075135ae05f82289ad3331c1a58cce9acf058c25d81869acb0a3c0aa82a09ac701dc0da4269852209a26b0c2910ba609a26afc15f00ca069a6aec15f00ca06aa6adc33d06760cc46664d598cf2195a6abc6270bd5355606083dc9aa7057c03481aa8d6b1b7c35a45df88fe12042ef49178986245a6a8c3ef08d11bde38b87190ded353e315829a9a9b0cec04788b29a9719e43344d49855e119423182dc8d171c443454d4782a635160408092875b02b41d6421b8516086a695c2871a551a0e39186829a8704a409d80928cbf1c6432f4d4182aa173e06080de8b9b173c2e684908313058c0c4491782c6245a69fc0e907fd34f6285817503690d76232808b06b934ee35686e78dd21b9a69ac28b046a34ae0a5829e8bb70a442ed85110c451c4e23082910bba188a32ac66b0e2619522dfcd351a5516ee2df860b0b7534e60cf816c9a6f023c0394d3585e6129c650416b82b605aa0b8c15b005e05c2699c15b03fa05c2698c2e1194134be02482e7195134b62c780c9044d34ae24f8cae9a530bcc6574d2785be32a2692c15b02e1348e00b800f00bd348606880cb027d14ae29585250c45347e2a385dd03c934762c780c907b919960a2812108d2199439186e09a37168c2d386229a33178427985590a62124268ac5d10825034e2d88622819b034c066813e813f027c04e813e86bb14741ae4c9b80a200a235dc165040a326a35cc46506b9192638886ba857f0ab415f41f38c921ae2002c005000607cc68a46c1855a1b0233cc7110cf11b26060813e8c9b19343644d17868e0afa68ac2590a6a075a347c64d0d1d344e35e87030d8d344615682bc8ceb1c4c33a46c189520afa328c6510d811a36346867b8e0619ea4b5c0c3018e00a2490c5d101e6104a48bc05303152446230831506b915d634e87230e290a76143829c8adf15d423c856e847f08fc11e822f0476245a11fc23f12d608c4490423f846608fc4884c9b814214fc0f14c87824a04b40884c8381de03cc1934c238c1e183415782b106c1307e093812f022105b60ad816c983b30746118c1f186607b46434c218c2218241344c1d983a07e40f581f7184131fe1c6882e9853184430480f104cd307e0f781fb183d308e6118c1d985207cc0fe8c1c985330a40f88c829847308c63f81f51935343e1c1836d134934361bb837b06c622ea685c04b009e04fa684c14b0535) (ReplayFast.packedGroup 6 0x19d62368d248cd719d43354e1183a6058423880090355383624e80331a49297e345866894970f2c1af41078286041a4c2c5f7128f12942b949418d5e1c3a481c9411206251a46ec985130e108446e490382ea240a523c70f0d5e0a7a50cca47039a297c24e849b1432292a6fdc4791bf5297e7068a5f14a929c6137855894d7071c26a4a5f85260a446e981e900662a7414982911ba607a455984790a62120435d8df314d6297c53883b90ab6164426b4e0f8b2a156a706c2f314a937b60f48dd294330814599420f9432083c6f68d43052a0a3c705c4ff039538260c38475030a28ae0068d109433083c50c8a2a9c0f16ac2684b7180ca2af2340c4e10d0234b2539ca73092e12545404a73965a12745494a2b841e29cc5154b458ce605aa58ac4a50ad6121c2834ab385220a4c556c0a103cd2aae11a8970953712942fb856a94970a441498b3315362b42515ca4b14562cb45a28ded05c628f2554c06500e528ae5548a2b1bda2892515ca4b05c237b45154aa994960bbc17d8b1494e7083c149829514e611d40c34aa3801a0afa54fc4e1061d29ce539820e8cab19540b64a7385260a5415f800d0309292e14982950986014c0c64599949616645bb859516e116662cc85971705292e5768af30b262be250cc293052a359a107ca191546083c01c82bf1432129c551420f94e6083c0178a4a841f0cac50c8aa315562ab41a18a4b1552019c10786710cb601d40818a9e841f286455184a714e6083c0f48295051e349424b8ab30a5a072c15e8d429c0b0ae44a6c94d0d6d2aae50c890b1545286617882f51556036450c4e038ce2196c03a4e0180920b6a188c06909c20c426ffc5ad1bfb14b426c4dfb8902135a6fac4a3057537ce14882931bdf02b42a481e69ae7139c2834ab9806e0afa346c1690cda01ca000c001000606ac34681d6953714fc0f04a9980ca01d2336c6590cd9242e2538347057516be1e58d728afb12e416d420f85220a4c6f78a730b5e083c54f82930522251c12c8a98841f083c06b857c8d3312a415e457d8afa2aac149820f14e637cc2c88df5052228640168dd315361a6455985ad1572126c29a890b1bef156c54ec701129b19cc692490b877e253234cc57d06062aaa2bec20f045a29cc6f98df507c616cc06e83f5156628640cf82ef121615f405d821d0d320f22107cdf30c22187c6fb85b7041e253655186d18946084601c8d10841f0a3c6fa8a9d1be6184430f8df70b7225341fa83e3157229cc148829307720f046e980d91536286410782110336241448586d1121925364848235129937e625182bc9bef2a745398df31bea0a3c6fb8235033a2acc2d58aab129e0fb44a64df79bea37dc4868aab1bea0fb44844df79be616ac06c8ab306022862368c6d11b1d37ce6fa8293051e22ac12a8a9d046e08e44824df19be616da2d7cdf115360a4c14781ed03ea2a7455c82550b5e035c2d68aab14320c0c5594df59be22a6c53981f1153d37ce06d85b49be30a441498dd29bdf374c54d4ded85260a5402381849bd709e436d4da58512172437748b99b4a05b22a3c547070a0dac45c454791920dbc4e645438a8e150a6f4c5c90bd9379e09684169bcb053c0884c9b827e029c64d4de381fa17742094dcf8c52373a6f0c07d00fe00a2076c0ef01da377e02e805b0051377607385c904bd08762be80bb0439199e339866691db0e0c1b588ec9bb703241f040ab8af2167a053c0ab014e04fa6ecc435086e107447c442f886a10dc21788f2939703c413448c593960dcc4624dd78a3a022c1af4d7183d2374c60e4d35829634d226dc0f11ae1136626c847509b537562e385ec8d3f1a7c0824d1f8c26347c1134dd38142077a6e8c0c107bd373e23487290bd5373615982b10821372e18a8dc69b9303dc09f4dc78c12183420a8dc5825e1ae234fc6610d3d370e0978414808b00d4022802897e314b45f84d518ba235426e0c4a10ae136fe0a68110820f0a7408386610d5936f606083e084c3039c1304dbb81da03bc014426184ea09826dcc53d1ae536de0788d609b6b161c31145438a86188a329c50f0365194632886529b67191c3348d249b0b09ec6c242618b9209826d8c4a91a211b2623186c89b5f18ac6d6c29d0bda36ae37f86a69b3702cc6cd4da981e635426d3c12f1a29369633986b69b47172c18383fe9b43177420b4d9f89f212424b2c0bf044d2586331871e915725844b283851155367607583fe9b3702bc0144d998976011c0c44965838e25926cbc4bb0311365625382ba9b0b18ac14e4d7b81e610526bac4c305b535ae09780929ac7171c1ff496592ca0e0c4b04d51862a10526a7c0fd0bba105269fc635053934d631b829c8dfb1abc37e4d33808a017a68cc50f0369342625d8d748dcb12e426b46d18dca1b441e3472b826a037a394c6ff0dc51a063408666808b010c022813e8e4f048437947258a2a0d7a358c5c70d611c8e34e825e8e3302b42a481e48e2f003400c80b88e23140468c466588b21992385c5791aa11c0e1498d6a8df70fbc6bd46e988c236121fec45b07f91b7e1468d628db70a1c6a746b188b634fa189c49b1a65074631b8d3482c305840e8416982b605a214fc287053d06ce14681b28357057c0d541a982be06a2145c2a906250876145821c82ff05740bf41b5851a06d2187c2a9061d)) (q (ReplayFast.packedGroup 6 0xe962318461074a0e9c23c80111a210186173806086470d0c191408794560b5a030c087093212bc54384c700c1164e1dc8b3c810f0c0404344b188c6119416a408788c611945178087143512be23184651499125624a81ed03ee2b3a24acae303e22b2a04cc3b5066602620efc2eb05c22c9a01dc03b00c238a41a181de80eb040c03a42cd885a10e44ef4061873a0bcc230803b08ca139c19480611c520d0c4a6802f073a125c59584950cb619c40b682cd033a28a406b8ae6892b0cac017807502062c021cdc68b03a50b3624b8d38843f0bf41ce415f816a113a01dc03b02be242c0efc39d05e62a120afc15f1216296c1ce8461005e077c2fb844b089e0cac07f82f3163a2b54580806703e201d4336817083bf00bc1ce84971216077c59b821f0d6e19cc0b6819d033e2bec06b8a4483bf00bc1ce849702be242c0ef821f0d6e19cc0b882a583fa07d456741df873a125c0ad815f12162c74591839b15aa0aa429b81f502e219a437684e1157d057e485839d0c2e04cc1d680a1073209a40af815b092e00bc0ef86690ce21ad410f8b1d166e2c8c1cd8abf055214cc27086ec843f0e74307861d1be20b320efc02f092e05b40b881df033a064c0f48afb1c3e2aea0efc02f092e05b40b8819d032607a40fe81df15c6087c550415f88c611945428a9715162a2453b82a5092a00c429983b9156e057c27086b30dda12c42578a75010e2a1a1ccc53f040a2612166c2f71afe0b321c7c14b0c6e0a7c69d8d8e859b2c9c5a88b7b16be0ee455b403b859a00ec4158399071e119e307861d14810e3e52d860f0c3a11842da838f08ce0fe41d789e088cf2dac1de846713cd0e3e2308b7b16be0edc1c7439980760b344158a5b1182118c230859316f62dac1d783988b270e742c98b5f076e165a460c5911afd20ae1ce8b59118220ac2ca859315d6036c5a848c18c1e18746f8482b96b2296c5a683b7027a04ac232882b16a2279c06c8093118920ae52d83e311b912ae06d8a7c8737118c23284b1095e2a9c0438b1887330fe44ef83e913b10e3e1fc89e0861702840f2403b859a00ec0178a9080772e0452d8b630a660e742498b5300ce0e641c78d9516560ee419a846308c211944d489ab133e0ae41cd830b00761aca1ccc39915be2caa1fdc4a71a210e6615a8348871f056c548430f9562021c5a142cd873a151c46089c716560d24166403b8c920aa401d830e859b0cd4018839d092a38ac5b180670552118c2308465071e26a44d5899f10560ae41cc839b06161acc01dc6470dda00ec16684aa871f0cd4018839d092a38ac5b183b11c562d8c2a689a107f60e3c54843fb88c604ac09983fb071a26cc4db86290bce1c74373878d0222238a1c7c46308c226c44de838f025604cc2308111161a239413a827d08da25441028ad8934338ac5b1846108ca13f44d0838d1372268c1b889ba9343118c23289b313420dc44da49c791820d2417989c6939f118421384331371271e19b8e2b0c2e04ac099846116460fe470d89b90866044447248c19c562d345a98b1d067e0ed41a4812b026611844d589ad08420444470459787f204f4095846108ca271c4ef846706960dcc5a085971181237609e846302562d345a88b53075e119c4ed83c51672126404988dd146105c624b8170895712ac6a48b4292b314fc050820503c925361a28e288b37166c38486f091bb023c46145978126126623184651c4d0e765378e3116ae11841ce849916fe0cdc2a38b311c562d9c1fc83b5069226aa2a3c4a5042112662fb854708c2242c5988a5b089e2d9c05a89850902278c4e7439d9c622d5c033860f0c3a2e1c46e8b7f14b62d9c2cb890b16620ee44a6803109322adc0f489590d662bdc06d8b750b6a0e724a6ca5b16ce242c59883b91c622d5c54a849b005e253455bc33505712536017849b1299165e52d8b670a8e183c30e83910736165c520c0db0b6e35fa4acc1fb1529165e23089df0c1e18745ba85b507d227821cec46508c6151c1e28b49010e2adc0ae86c50a6638c45ab82a9073a191c01d803d1a92290425580d70dda2bdc1858a950b2e07ec4ac48dd91ba2b1a56fc4a7042123767188b5708322e1c30b860f025604cc2308b1104d204442fc81030bca237447c825907f22b7c1d68b6693c7036417a8a40939f118c2328b7505aa273a479c46111e6278c21089e89c6338a41a18b3105be38c45a4432388c211941918321001e11dc15f43ad88c611841d64e3188c6118423282d505ae11fc00b8328917322e415c4e2f867e0ae24e7c3c51691194e03d86528a8f273c23284630a8d273e0e38e2f08ca118c4e7836b13dd38be1c1846308ca27341b689ee9c5b18d414c4dab9b5617aa52dc46308c2296a715c53d0749296e05183a6875b0acc1d64a4d94b6021c5264e2988c2119427383209c4f012416b48ef883e23ba712c5dd01fa09a26d6c62b0b8e36b26bac0531ae9388e31f85bc9ad7048c6b54e2189720b6245bc34b116d387e10f81de9c370e2c20c8e1a9c3b17442074e1b881e0fe419b89aa81330fe44d540638556026403186469c3318fc3114e17889603cc22a4e1581e6105a709c6310e4d384607f84529bb703041ed4a5f8b1e376a192c017064911b604d81f103ae297c6924001800211b40b586690cf21a2c708400183a60004347866f02d1) (q (ReplayFast.packedGroup 6 0x4fc0778d9a9323058c0dc401b8026006c02f4979828e0a7249bc48516b1010e02f804300920d7a457c04900bd1d8612684ae8ac7094c12685708a0312e426a44f39a0e0bbc67744b5896a381a25ec2af17f10a7e457897882af14043b0805d0a0a0afc27e89bf0a4a329402d81570c3624dc0de818916a21c0c25e8dd109e61bf414f8c1506ee2712279c525132112f630d84f309fa141428084bd05b6355457b82090ac620dc5db49919542328c16f8caa87d3106c1f441db8b12076a4c5c58915d507762eb81dc878f17441e349718b1e2a524b7c4c31335259e1578c9a926f03643b0429f926e264414f823504820fb44b846fd8dfa25bc4b3898a92df08d4120896e92cf08e44b345258a4a34e260acc25033a065c60a4c25987e063c6374c1998ca063c61b4bf9897a12425edccd7180a0cd467b4bbd832e067460b4b9b98aa32c40c98c24972f21ac439838d10b926fe06b8760934f26fc687836306d6269a4a8c04912a1067e265819e971b0cec35b49bf9a1e0d8c4df4b8986f227921b1cd0f06ee0d8c4e94189808e06225abc42b086e277a54fcc591856064c65c497d97ca2f6c0c98bf88ec3071c3b04977846e245214fc235048225da0c3c4bf030d067e0cf829e9227204413687808f2323ac136897c8ec306f45a88d4716ad1bf6494891b046e244a0d0cbb3060232ba0cfc6fd198d01a60348a9e82af055c6b741998ec21e840a58790832b06540cc8b971712065c5c64199833206740c78ba283332e6c5da4195833206840ca819b183106660cf8c0d0332309a0cfc19f0322315a0c4c4bf03112e6e0c98b9a87af0f5c20b4b9d8a6615725c7cc31177a2e3c0c98b9c986334ec6188199181d34ee0c8819f18bd34e625a849f09a924e66de83f6820f09b4083483792720ddc1c18836927320cc1bc8878926f24e41f583f3126d224e1368892938b24f41bc8924899f133c26689c48a9315245de82f31771152618082f5197102b62a480ac8d1b01943464b578a3e2d5a698c42113552d5e0a98b570125041e073810695430bcc1738c9c81d303a421083a6931f263c1c18aa0853f18d414f4d0d937e0adc4f24cc78c6a148a652c60d0c3631ae2b385b692c318d429186fd1a7d049609281350125236e2648522915f22bc137827b11b522be4c3826d11f9097e2e480e712c217b208cc21b0232097a1f7c54f07de10c46e748a5915e09f445247198e32297a598c423166130f62718506976f138c2808490815b02b41d548ad976e0b8c65248938af608dc2d0488d912609e413d888c9127224c13b88ac96ff2dfc1b5837710512b1e30a861b158d2f366548d31195d147e242848b0a3d0a6e318829a96a30abc5a8497991be25e413a899c96a30ac45a88bcb81020d6a2d0c6310b412ea65d4830105ce2f2a5d4cbd105d233b25c3c4a11639265e23a8b86932326441f58996970f11dc28f4b7f906a0d8c4244b75888210b44dc4b5189062d4244ec89f06d6227249fc04d05b124e649f83e71271265e1f289929323265c1f8899094df10cc5374b67816200a259cc579167129061598de310ed07760ee8a4096bf12d426a4b5980360b625abc0b1016e3782575c24715d525060a1827b0db625045884b3188be27842e58b30818b089c11280c503112afe21f8abe96a3122428f4b4d81ce09c40824b4981e207641334b399b4a172413a87150bd52cc636b87208d3f10fc4e3827501ce1a7a58ec4b509a120ae28c882a962318942a7859e961b0f741ec80c705b12c0615982af07b12bde0b282b30a9212420edc1db044d2bae0ed8964959f09bc2e4854f0bd5030e1ef80c307b12b1e20b812d07c12afe2f5896192c2041255dc5571155267e4718c68888f267c66f82e7198d0f1e2238d7a817702ec1e34ab9972e07d45d440c381860eaa55bc12d04552a9e20a840f01ee35b2550c36d13192a5606482288cd719ac0b5411384f61b6a085c6d70d4d042608481130215266e0298188931f263c1b5899a8b430a6c4a085a094ef2e641718c3c94eb02840f14a6f9b1e34ec1674a4d80923882520c0f104cd28c602482d880b300b402c446d8a6e11b2340c2a90d011c2e2498e0e80eb019403a43e987d21c2a35bc49d0d6d286e0188ab693c700c471749e181d6368a4ecc28d1a79273e21e89ce938f09d46ee49bb828636124dbc4431aa118de2228da8859f18dc167472581021c9231ec63d1aa524862308920936b26d44db881304da1e0a4dbc26f04f61da24dac7fd104e09d43b549b1813e02e24d4c4b5096e188a4d1c4a31571086e2bd821a934303cc20948cd80a20b5a45ec8bd05ea0ba466048bd97960b7c5e148bb917a22ec1b7838713a522ee45e88bb06da233245ec38507060dac45e4951897a0b62459c04d027d22c668688b111660dbc4d248b1870a0dac45848b592a20e141c18377116925464a888cd06f222ca4a8c38706f626fa4a6c951134225341738bc4934326844a8c2f512a126864a68bc0933f0b7c1798cf092a30c041748cc4929b0bcc16f8bcc91c70bec1718c6a91bb19541078af3158a2b6c12c820d000119561078193031e2bca02cc1910caa0162462c465010204fa460c45908ba27c20ffc1cf03fd20ae28b84908dd3185435c46b780663812359c1530dd2377c2308dc88b2f053c6a244af82a20a821d3c1450209) (ReplayFast.packedGroup 6 0x20aa2eac45d08b2276a228cb55065a2cba204c3590d720f2c168812f0636105a1d1c3d10c450c865638358863717542ec8490808b145435c400f8636129c15d831b08b210240078a4308a2231c22f84590636269422d89b9063e20cc190800f0562129c521845707960e8c20683a1135a20ac1e0835f1422299c09380811a9a011451c48c7935a0ee41e08b6088a3290c007831b0642102422845ef810222d2228cb2908b2117c4d2845b13722bfc2f289c30ba217e43068a570206239c4d08c1f1495102618d840906720cf422845b189360edc2f281fd173911466ca8a5688130c6c25382bb001e2ca419d8a668643116422e89db0812116c4f5831d10ce0c6c4d9800f056230042538a4308ae0fdc06982bb079e15fc15b83511652282c2d88c070baa188a18dc45f08ba0c6c19084508813117422c845f13990c6e46385ef08a20c5418d800f094e290c22f845708b2211c4ea85b1139225ac508840913532d841dc86d116511026158840892d7117c22c8451062a17bc4ea89c9118e16c4423831b0562129c521845707820edc3688a0b1642102620583a10811231e2288315001e300425388c7148517be2288315001e30042538a430bde231e22f8459079e27222f7c45108b2117c18a8591148617bc4eb84fb09b117d631d86228bdf116418a845f0a9e2722228c00f1802129c521845b08b211441e789de88a3116c22c89df08b2116c521845113ee153c4fc845f13a2129c27d89f5163a13441c384b91196139e040835e88a30fd462b43cf96fa0f04010c211165d003e22d845d08b2003c01089eb08be1174190c459062a2732010c00f0042034e22f845d08b226cc4e6837906f627bc39288c880d72d1c16f8b2e8043003c22e84591366003c158845f08ba1164010840700d627341a880d306420ca61bc89ee8643117422c8867094e115c1fb857f1c31034e60084a70c22034c15d8e010bea282a069c45709721304509862280d711fc18e82d48043003c22d845d06f20dec4f681c7118d003e1588c01094e116c22b845909ce034c1e7832912d60c84193800f004201ac15f8b2f141612dc4df835f135226e41bc837b13ea232c0a7852b0bde11424dfc45b08b214544dc837913e925ae1a083cf18022cbc06984a708be116c22c89bf13a227d41c388cb010225aa4dfc3cf0682034c27382b118022cbc253845f08b6116443789d1096e145449d8b85097212ec58b8dd706be2a941748945026a289c0ba83e101ba25d405686d286530f3c06984e71802129c097806d064e0ca41a08b2f12d614541af82d1170925ae2808b5f06bd0f3e06984e701aa0f3c03683291486116c22c89df05ea0ee44b583cb137d25ae097835f0a2a3004253896a937f036451949ab8c360d441f0496b85be2d7c5a343cf81a6117c22d845913a225ac1e583cf027618841af43cf81a625ac1e783cb0562116c22b8459027e01ac437845705be0bd451680a3008925ae06984e71486116c22b896b064226fc1dc89ab0676280416f89a914b126fe22b8a0d13520b7c59d496b81a6139c1588c01094e290c22f845b08ae116438883b916ca2834530886f13a212dc18c89a907c225ac01a81251466023c46549a987a60d4c09f471188b611644ef46c985ea28fa2fac2f513fd034e3648a43094e300427380d3068a101c201871107722d9450682b108ae1164530833b106612dc29585070bea188c1a88dbc8e233004069834508b226b419d8a0114da129c15884e708b2215c25b8345135a101c22b852b17111b2652180d3068a100c22f845918de0cec53083b91391034e1a280d2881326a424840d38812034c3648c6e81a710242538c0108060aec5058b2f080e139c22b831f106e034c01a8d471169034e15884b712d60f8425c835101a61342015ca0b18022cbc2538a4308ae004c0158a830936141c2fa8aff137e26a40fe8591153a1c42364c45f08b20de44e944098812101c2738c01094e0aec5978ca51416035406c86c9144e0d4c1748b16994b282c158845f08ae1164423852b096f12dc2c38490993714b45974c6f88be11644d24c5788b6117422c89ea98ab0af45164c3185ce2c5a600c2f3184a3002615c301144d309e1de8b28984b129c1084c0389ce1242253c4a71805305616a8a31146a0f2c5194c07876e16bc590430d88be116c1864c03893e300c17a82f305e228fc06c8b729807127c5978c0186020bf459280d9144d2fe619582ba861b019c1864b8587ea135a5bcc08d00bd2cd6051802894872fe459a803914862de468884a305fa2e12521c0d914852fee2c18d5497f32fec521cbf914852fee17880d916f12fe618082f5170a1b4459a4059807a0e1c02c41d58a6e07521cdc18f041a05a4000866908e20e6a5dbc2930b0a188a5acc4ef1b3d014e0298b58831b342c0c64b5989860b625a8c58b07bd2aee23f847709ad222e24d8df690bf217c431888b0aa61f8a42fcabb10be15443eb4abb8a9e2aea2a0c5450a82188a04ccc01180e2fec04c8c028aeb18942e482610aea17aa577c53b0a72188a576c9f304de260203dc07b1a3103a613d80e895d72bbc576813e8aff16042bf8490849f190412784ae85bb18fc16e857f0abe16da550c24b0e052a560108326938b139c19449bf935213424cdc3fb069122b64568cac81df02cc05782950106)))) (q (q (ReplayFast.packedGroup 6 0x17d625c85cd857a28fa278c45d08b21732010c0d308ba11642788021062a17364d9837906f627bc0e388c88b6b165c59282f51469165e17f82f1144d008622e845909e2034c60084a71486165c20b812f0d7214544ed8b5f0041165e069845d08b213c443388691802129c521861506360d6425c802113b5152e09681350dd2105a278c0d3001e1514278861b0a4b18541a88de707b913c6060800f0a8a0b4415780d3094e0f743098587096e1ae418e83150922004c15f8363001e151416884a707ba160c26b44b7825e0d4c20b40d3801e129c22f845b08ba1164069887113d6274443784b70a8a0b44292854b0b2e0f740408587119612441bd84f11371149600780d30a49165e22c845b001e034c22e89eb08be27442a282d110de21c425386b90a960f742c38c028a97116c22c845d018227aa2a2c3db07b204d430d835e896f116422d80d3001e290c25b89f88a4b116c22c845d13d6186c6aa44b788b6116422e89eb13be153c5fd89f6879f2a542484363801e0c5e6008b7305e22cba069c00f1486117c22d845d08b227ac4e880d305a60d8c18b813b01020214465838713ea0f3c00883ab08b6115c22c84b70a8218fc4fb43cf88b2116c43782b316690c5e1b1845b08b211744f580d307aa003c2538a43062e26e41bc89f51aee116c22c89b908ae151425b89df057627dc15b863f0f210c5e22f845b08b227441b186b908ba27ac06983d505a221bc159800f1802129c5218457062e12442a289df079e135425b89f70c7e188c5db893b052a083c4ba8175128912de22d845913be115c2a783f113f2283c31d8540879f0f3c5b98341077e2cba1b1c45b08b211744f580d307aa117c4e8800f1802129c306851513be2d7c22d84590b6a2dcc1f889f681a7116422d845f13a211744f582b3001e034c1af861b1ba1034e22c845b10de117c4e8845d13d6003c253813501022d441ef88cb0c36161c1bd835909220c5c4dc4017862e1242007c45f08b6117422c800f002e27ac4e880d307960d645e5851511960e1c4fa40d3801e117c22d8459002e2744437845d13d621c44b58c01094e290c22b802b07a20b4c16883630d7204ec040808511960e1c4fa84b701a617342fa44b788b6116443788711b3500865b283b900410d8e22c801708b6003c22e89eb08be274401582d307a621bc43886210a2a27d41c388cb02a623141b188f71b7600d42cb436388b6116400b845d13d6117c4e8851513ea0e1c465896b1802129c52180ff01a6055c4ae855307ea27da069c45b08b223dc4fc844f087e26a41e7402b86b20d6c30d813507c1005e1b1800f094e117422c801700560acc25b80d313e6220446340d386c6003c00b802b096e145415984a70a4a104422180d3106e231a292c00f06c6005c01584b70a2a25ac60084a71486117422c83cb13de0de44d984430a4a0f3a25bc45d08b21ae41ac812f01020f2c46489f306f626dc4d9402b802e0d8c00784a708b212dc19082af00561ae4204812f110214ae2e884168057003c30a84171c2a0d8c00b84b706420d5c31083d307a20abc1e683c708b200ac1bc83870a56110c4688881119d14ae28a86150832129c300811d022e116441b845511ce25ec45a882b02ae152c4a981cd169a09c4391865c8057003c30a841701ee03ec1b185150a2e005c25b832105a60abc1e684a708b221e44fe802908860aec686802a896f0f3422e845913e617442218417136604bc1bc86b90a2a27ba00bc36312d6003c2538a43022e117422c8557002e0f1c25b886910ce0fdc4ad898104a214ac30d8615105638542a588f5039a1a7a295c6b906b204bc044841705b6184c30484b90b6d12de00780171486129c4b583630a9e116419082af096e259c20444b792d60d8c521854f001e005c19086150a56105c1ab862107a611641c384b7119e259e1fa887c919f048c15786b31a8914ae28a845907ea27ea25bc45907ea233a00bca43094e3004007896b06c612dc2ab85e108b20acc00b83cb07420d645e5851510561d4c1c38878802f117422c895b002e01361ac8bcb0a2a23241c389ee802f116422e83f7075234744b982511aea005c25c8add15ea083455a401788ba1164433840508ae0b6c05a800d002e013422a86b9122218844f78967070e054c46444b78aae045c22e84591a9e0f3c1e68411079635d41fb895b130216941288aa1016a25cc47a843f0d3e2bc41068aae88230d641ad86151b850f3620784110c2a37121b1c45f08b211744e68a4312d60d8c4eb854f07ea27521e3c0fd1b410d8e22f84591092211c22e89cd12d6003c60084a71486115c2e883c7088626941e68417057604c422883f506c614ac55d84b6879b117c22c8a43094e3004007896b078e110c2e8845d139a0f341d0851188be11644d28849108e115c15d8363056e18ec28887919416188a1e3c45908be0f1c22e89cd07c6180c08b8d4f07ea27542a989550c7a26343c885a1137f0904496496b88be11644e4845d08b2276c388896b001e129c22c885710b227a420485d10a2a20ac4f283a106f2103c22189ac92d7116c22c89df08be11644e484a7001e175422c896b06b20abc42b840892d7185430d84a7001e175430085fd08b2215c42c882b0742103c70a84170a96106447880fd039a25fc4e382750d3a1c542f648c78742) (ReplayFast.packedGroup 6 0xd5409f435784a63592169c27d04ee27cc4ca855f0aca158c6b2425188ba009422c806b11ea2304007856704a227cc169827b1aca2652169c0251182116422e806b11ea003c2b389f3087e21a42b088670ad220ac128845b13d6153430085fd0bd62c2c38f84550d5e0c5435c812701020a844648979132901ae22c802508ba230422d89eb001e153430081170bfa030c4f982d3049e265403585e90e3e0d46357829c85a7009422e8459001e116c4f588c1018627cc079895b05a6129c2b942d388ba116429f853b1a3a099c4b9898104e6073c56640c39b722482035c45d08b2116c4f58e2515d9009601281350276020406182d3001e116c22b845910e221bc46589f70b060dec1c389b913ea1454577862306a216ac25284e509220b44035834306b10d462c1800f07ba0eac0088db10a2a010c2da42d38186009400784a50276115c007845b08b20204465838713ea1454577837b1372164427d856a81f70e8c3648b2e8187030c01280fb061a0c7c1ac831d0562162c09d8457001e2bbc040800f08b21b04169845109210c7e30983d5096d0c36040813b026a115c311830d055e0b44007845905a6129418d430d87c2102c1ac42d390660dec3a940fb804a04ec22b800f01862bbc040812f08b20c544db8359055e0b4407d83f50b06188c2ec84bd094a12443a985b5070e17d443c40fb801e03de252856a8187009409a861b06ae0f7c1fa861b004a04d41ab83e1001e14f41aa8a9b082100961868025080a030c007845708b20e8415783cb07a20b4c07b86b9062a0c7c41986c101f616ac1a88a0b15de0d8a1a8c45705e62d9450983b50c46101c5be40fb88b21c4c4bd800f0d8220cc1f189c101f6366c22c89c311ce115421f8275161503ee22c871312f6115c08b85d11242188c473828f0526282c4c4896d05e6224a07bc0c3004a0c341d082d307a60f2c157800f08b21854310851506a238541e683c70a2e2e1c07b88330d82239c22a897b116a1acc0ab854904e2254a07bc61506a2105c07b80fb079a0abc221856f071602dc014451787ea030a1d1c2f318550e86007835b06be0c5436083a10b5601aa186c405001e03041d1830d06b60d7c4d5853d06c50c360078025061a030c1e583d10a2e0d442fb83cc8a2f174400784570c4617dc09884128747003c19586c1004a0c342e880c308ae20dc28a82b706be282c1d1438b88fa123c2b5430d81860fd4195800f0d820c341d0802506560c3418f82b10186003c22b835f07960b4c252856b091e14ec57781310826366c22a430d8d72129c28a8c3c804b0c3401286b907160d6a25ec4a91a22004c248438b8a2e003c22d845910de129425e402585620c3420280c3001e14941c583ab079600941af882b08a3128403544058a320b441af43a1801e14541a88b8700d701ac1798c308717003c186845908b621bc06089ab06be0b441b1430d81860c34007853d0a7e116c22b8459018226ac5778293041e28144ba820d01b6281a186c0c30d7214540078479096a116c22c830d13e904b6007853d0a7e11e4298812d06560aec228430d801e14f429f853106f204b4179838b061a2b4a1c5c47904210c3622d845d16362c8452b809b073e344c186412d88b611745aa8add16ca026c1cf86c70d7a0c3453640c3801e04b41c5861b018614f46aa40c38c362c0428b800f01860e842548d11002612f21d0c00f0a8a0e84415438b825a003c22b86b906be0e2c16884048a8b116c22c886e8a4b0ac42548d110576004c00b4415868a0f3a202c00f08b61164437836385621294601412d801e115c09686b906be0ac418a831d05a20f5c15d83630716124415b8b25106e0bf464d438b95de14f420a436386be0b4435c831d062a0ac4007845708b20e2c202849106c6105629c813707b9101622c883287170ac429e8833092104b61eb800f071614f430d8b010a2e1464096849087af003c25483a189420c5a1c5c61b0a4a1512096c12d0656145441b412d8c2a11641c5812d10660c541eb835a8717004c28a86210c3611641ef83dd06a234444198879070e1d4c0a988c5080a0d221b1c31b0c461ae42c3831d09210086240848505a20132007c00f094e0084069c65d057a034c17282ff1459034e59f82e914690086010800f1802129c25c8b7306c60bfc2e6402188b2117c010845d139a003c2538a4305b200340698b0d0b06275422c845f139234441f88b5d07722c92069c2d9001a28c400784a7071634442cb8c1505ea2c92026c82b06b20d7c18e813516a21242010c02101a601341d082b3001e129c20a865d0576344418a801310560d6232ec65d164a0b7c59f465d85ca0bc458b44158042034c02683a10566003c2538a4308b20b4420a8315063a100c15d84911066215c15b8c271649105602682d10042034c1d082b3094e197415d8d11002620ac18d86b9025e0d1c20a465d809a0b4401083d501a60acc25383630d3e0bc42cb84f10d72020426a8a0b08ae197234fc363009a0b4401083d501a60acc00784a708ae283c59282f5146a13c435c808109aa197626b85f58c7e188c00d831a89e314545af404d81a6003c2788315009a17d41b184b91c0216d22fac0d309e20c54026800f1802129c2fa8b7309721972026c45d08b201322fac4a705ca0bfc62a8c01094e17d432eca2b05b5)) (q (ReplayFast.packedGroup 6 0xa02004c28300e209fc2f181470e4d000e540820f15ca063c1488293121d000607b81e91502083c001800915ca063c106816b08d60002004c003150200240178a54801303dc0f48a811a4a0c4c5398dff1665000e07b81e91502083c33486790d16000c572806900b211c40eb81d3001205d40d34003841a0e6c001816080b319a4034846b00b101a6345867901ee07a40d58009040e01a40eb405980b2035c512405985222954540820f00b224640e3808f112d03de540820f05220a4c14a80f702322bf40f8890282332bf407b8259157903de14882931ba62b42069c26f046e1562034c5351665018647089af087226b201ec03d1521005e2318465002d00fe25d84d4807b00f40698b2a807b119401e8a3b14d200bc01f8061149a2d0c4d1832314d22d4c033832b069603dc03986570c9201a456140f788ca0234068c52d117500fe534803f16561b4401d403f807a28ec534802f093a05b433886b501a2286c01f8b5281a3187423280d1170238ac5b183b100762dbc52685ab127103461dc80d0807f046415c403d807a2d4c07b8323165500f601e8b81093629a401f806103222ac425d811d01ee2caa08ec4a301f714b426a403f80ce00bc0b680f70ce22cac32d803b0946023c5fc8072807b03ec2318465007a00fc18740fb94d203ec08c833116a504661958e2881f729a430b8133158601947158b63055603ec04d8ad9022f09a44ac40fb805e056c32586591a6d03de231846505f60b8c1ce80171685034e23282f305be0bd41ce8b43149a28ea068ca5b16c501861ce819300c101ae67783b919cd013611981cf0b921544026869103fd013634a869d0231009621283fc80431b5c367401789720b52007c025184a0084253800f002e16ac372401788ba116422f8017139a0094612802107a60f2c2538849108e116c4e8800f01f628c4240804d0c2207742d488bb134e15ac35984431b4d013600b8025184a116422f80fb146212044a889c908ba273401083d10796129c22d89d1001e115c026856b0ba21444221862302623452026c017184a116422f802108ba0fd44e64025894e034c22c801708be129c22e89cd001e00941fa89d50ad615c431e898d137e045c2fe8a470259009622c845f08ba273429e85391b79008600b85b5062e293432e401781a20f5c06880250c160134580801700d6183401080f7023a20dc248831d0bde1ae208ec02500d6077400740f7804a005c035860d0c12003c22c8dcb062a18dc2f986b90ad615cc0ee812f0102190408e80f713fa0e1c468411d93ca0e1c46140f788b2009407b8609001e1534300811d022e17f41028abf04ce0a7a07bc8fb070e2242026c017004a1834304800f01ee0c546dc804c81ef03dc22e845900d6009400789b30652077631f863b0ad503de1eb80d1802e01ac012860d0c12034418a83590b5e0132068c00f004a16a403580d10c7603da068c00f004a16a403580d10be6129c2b540d1802e00940078dc7094a17c46b9401788b2116c00b80d103ba2664120893a83bb009422d84590c8627d41c381c31195034600b812d0e1a1be4012800f0a9a1814300845b022e047c2fe845901a2236c4fa40d18c76190c4fc80d1133104b6007854d0c0617f42cf82fd0b39034630487050e0e1c3c34a86ff0d5e17a46f5827b04de257447b898318522d240e6821b12e9005e0128c5700d61834007845b08b221c443789f70b5218fc4fa83d706f20e1c4dc88cb0102101400b86b880d70344007853d004a182c22d845d08b227ac6aa845901a2116c012800f0c06045c2d4806b13ea04b41c386991a8e232a035c5a90c76190c0358998825b11e424084d101b203ea035c9f913ee0f8c4ef856f131625d4035823711ee2c440ee870f13061abc137829a81a30094304860d001e14f40268315090e17c429780d0809b0d6425b86b8804b003c22c802504a2013423c853b0a7a14e4169802b0e22152c25b83dd0d7214544f284b5025a133449842d3804a116c22c89df001e013429e8251004a0b4c06089aa85a714e429f845708b22bbc3898a03140a25fc12c8a08809b0944012845905a60c2c0268857094e20ac204831d062a12442c5830d080901361eb825105a60c2c012845708b2215c026430b85660ac41578320809b20ac010804d0636124418e86b902760c7c31142d3804a1c42128c0250ba90346252850681871c24588406b846e2502012c06b0b220094007845b08ba11644f580c301a2094447a80f70a7614f44d0425188ba11644f98457087e2844128851515de03da128c45d08b2116c4f58b15062a0f3429e856b09520d22068c02508ba116406189f308b627ac0358591001e045c2fe8419153614f406888f508aa0c541e3898104ea097a068c53b0ade116c22c845d13d6115c31b81dd162a14545778a09051e2bb44ca40c3804a01ac2c8800f0bee116c22c845d13d6174406884a5062a26cc06188f5087a2c2c1698de3130209c4136825112b50b4e585845b08b211744f585d10a7a0ea4206857104ce260413682518c7a2652068caa70a7a0f32035c45d004a116403588f504a2256c460845b13d6003c22b82d3141236e41b1830b02a603444648a21011e29421b1c45b08b211744f589730d762b340e7898101fa0d562ee82668617161468e80bf0a7e0c2c07e83c70e26) (q (ReplayFast.packedGroup 6 0x336c10181cd186e0abc660832308f6120c1ba8ca10082028c1cd4041986e319460c866b008104861568203039a30dc191847b0906126c0fa8375194204840b5819d1832028c66c412185660ab46688537039a0c8c23d84830cd219bc34586f502421c2c1068cd901463192105c15b0651080e1568c371912082c66d820303f60d82101c2ad055e33041588ccb0566334461b8c890416336c299849b02b61234013820303c6079452f82570fb20b1c3408c7a865300bc0338db284070acc1568cd10a66080c650832911160cce0178bf4865311ec15684830b22165426b8cd884170e6414f417f94d6017a020c041096605fc105820d0d76322214fc015003a0c8c02f82ad055e0a7c61b82df18710a7e1b1847b09060abc1ba8369053e135426b8725039209fc08e832906660ed419b83a18f420de61b58796866f0ab4158823b066e1ada199c2af05660b7c6734329855e1c941568cc1065230640e08d92853f0da4199837905ce0a7a1bcc369055a0de41cdccd9033a1e621bcc2df06670ab415782b10566338c6608ce719da0ccc24e8033076a067445c437581ae0c8a1b4c2ad055e349c6504363855a0abc66b82df19d50cfe0e2811c866f2f6c19f8ccb066e2fd21b0c323055a0d6606b8ca086af070c02f433f86660cfc5fe43298f360b043cb4323855a0abc45e4321837e0c7e6c98096863b142c284831b8f6a094441443178ff6297c436430b80be253208ec82106160abc1588bcb06d6206a011c31500460ab4224811c862b110c142430f855e0ac45e5430b86161d12186c2b1056614aa185c82107120dcc412881b05a70abc158821a84d306f413442b988b2117c42442b58fea297c43442ab94be1fa214fc2ad0566340c67e83b519b10a6e219841b0e6208643a84297852e21fc3198884852f18b4317887a82a305446b74269837609a2142c2b105663872141c37f06d22122140c281087e10e442c42818eea10c43be427f8b062c02134c1bf04a2206c41283750e89099e13a8de884a3147415782b101160d82121ccfb19ae0ee4682423385660fb41f883e510fe04de09b8868843303cc6e641d98eea21646df80f310aa03c4402823310c6086413981d88467141427e882d06fa217210dc51506b1076605a87d6800707640014219855a0ac420f8bef196e32ec19a83491059085e3f68a5f10a1085621f88e6842709bc1f74205845213042c78e0083ff09246be41dd84de37a20ebc36b12bd075627184e50c4506be19c833d17e906a628184f50921069e30d860d0b7906962c183dc82fb226411b889482f70d146b941378182160c1fa83dc826308e44a4412d8bce04a637b8522820315041d540a381ae34246c884d6812f161455040958c820d5a03ac7190da500265838a8d0012000408080090002025436084a9052201d41498dd315ae07c430c81290262106404b85730a7a2d6c209834314c604445a7810307f2235a04bc0090002025428286c0812b01d40048001007204a4098809716b6028c05c80950221025e5bb829100ea0a4c6e98ad703e20024000820f0c32184414a80970203242c5b64097893610642f285b10bf2252c4a1870102ea2d1203ac20f026e04ec094813103d201d456b8df316b602545b68b07040608145468aeb16ee063c2d8849b168a1c0203aca8d00ea0256004890b000101d603a802f14c501d65b681290c222c1c560825903d2083c09b8619052204ec098839b15d6081c5bb85f90a6a0c4c24d85e50cde261c37a86a10aba10cc141400980122a340be8ad7006612745838a6300ea2b040f88d250cd21a2c33c806504b206ac2368d2d08e22d6c5a781d70a7a100c04a83aa80eb2db4546817d15ae07c4019849d067e3494338865b00ea2b02004ca8d02fa2b5c019849d141e083c1428b7703ea14d45318b07062619a433786790d161bd435080090bc21564560853504b204b46ae8d5f03ae0a0c14082170432137426f81af012e0404709400982fa2b5c0fa8b8d1582127401983130ce21ad40d28b6d0cde1a8432d86690d1619e40be8ad70a6a07d4507820f050a019412c812d1aba357c69681d7042e086426e84df035e2d3c04b8009068a05ec70841a58782278a0bec291052637b46f98b5b02fa2ddc1dc82b5171a28620bec29112b105ee1dc83c116b6100c5b6416988c636d20b0c81b0f2e0904426415d806a2cd2026c273009904b629a825903a5018e19580628243026c0ea411d938a0d2208cc38b041103de26789290992249a038c02f1a4a19b4038406b80d63302069c48508fa134a034c48b08fa141a031c48908f6141a02cc47505b5000e2c2822680032bf455e829100020964568800312b22cca001c00104b22b4450c8a81005e0a4c1488def163e03dc0f4820f09360c4c299866f0dea1a6c1018ab315ca12040c7800300b216442ca8d8316590166538824280072a04000825915a2286414982911bde2c7c017831301ee07a41018ae5041e063c33786f50cd219e4299849b05562dc40ae80d300061bb40be81a880070a5414781a511fd000607b800115a2080c149829100022b446f78b1f05562a0450c802f16e203dc0f4820f02ba282c1428ae5031e05a433486710cde19e432d86a1034e06ac0d881af09be000c0bd82150426193c031809503ce14fc59980090202048437982970bc6) (ReplayFast.packedGroup 6 0x41405c85c9059604241f78149029609fc3a6410984e602d43ec4105854602e416583e9020a09cc05a87da820b0fa42bc854f0c4a17241f785eb0292052c38a875104d2369418787bf0a1e211205cc199110606641614079846e0b3a03bc48d08f606642b582570596026c01380e700ee218c03c88830c5e051423486e10dc61bac32f86af017204240f38105055a0acc12e825b18e631dc1dc8c74821301dc0cc810904d21f3408e82cb1106051404d862f10c601e423486e10dd61abc05c85c105620acc2e58877082e04bc09186e30cbe2d343f18683048a047c12e82a11846194c427411f80ee0664165886300f2220c0a2809b0c5e11a4371865f1b0d0426165819900ee220c0a2809b0c5e218c03c84690dd61abc13682cf04821ea205cc1450c5e116411982890dde02e43e6826904da0a7205cc50f0a16213c169888880f310cc441407781fe0a0403c8077108202e40a18141023a1d2c0e4836d10b902e603b82b900f2210410b82750596189405c87bb04d20d4416586250e3e099a05cc5c90512143c39086ff04cd01de03c8217059618942e480e70512094418782d30f761d2c42e814100ee142c05c811f0c0e198c14540b98136199442c4079891a11ec0cc856b01ce01e42e482cb0c4a09d42a785750bd61c74330871b0d9a026c07f8027002a02e455f83c3021236240f4814104d20474126809b033a0364003419d80620cac157819d0d1a29da0cecd93058e0652083c02b109d01e60cc80790b92041c41f40798332067403c41078332067403c85fb00c60cfc1428106833b0674220843d10c5067641f843f105901e60cc82cb055e0acc141883f105a189413a854f0bd61c5438f86830d5e26ec134811d0f6a070c0e2874710721e5403c831d13b20aac0ce428385960664031833f0c62041c141828580de071c3ae4283833209d4146811d044b050c6d7419d83320b2c41f882d105e18942a7845d16710666165809b033a0a1420c8225050606640e381c3023a050c13682411af20a9c43d84cb0b410666112819d050a1064159892104ae026c0e1819885070674186812f0566248418a877d0ede0abc158836506b61dc2112c19d0566248418a82250efa1dbc1bf8730844b067418a828508320b2c04d8225050620d431781450f1a1b8c32f8b4d0faa18f41994283833a0c3409782af05620d6c141875506ca1d22112c19d062a2164416837f0e95085e16582af0566085a0cec19d044a071c438875105a60dcc4224225844a0674184833f0582026c6c786e10daa0a5c4f082d3050d0a5e16082cb01360abc159882d07d220bc52f82970fd10b0620d841d10590a1e165809b10820fa414342258612067441a8225059618c416988490652143c0df87c2844b20d408e82c104490c2627d819d8a0a067205dc38d01750a1e1438297846e0e3a10bc5790af6085a0cec297033a20d441c83890e8d067616582af05620acc18b8309033a217443d887307d200ac435419d86fa067218bc367062d0cce6c6811c852f0c3c1848333037a0a5c19bc5090a1e1f1a14bc29706520d944384333906a0dc441c432986ca0a2416582a71662216218bc36510f50c26424884b06fa20a2165c317061220ec43f82af05961c941b2884c862f0c5c3ac431b85620acc20b8e17081d0c5e43f830906fe20ea165c885059621fa184c87f09fe2214165c3890eb20dc4187884c85930dac1c1884a84670abc159857904650b0e161838311110b1e23d848309ad0b166d589ba85870dac169884e84170a9c105809b03e613242cd42c185a60a0a15ac11d0c8612ba153c2af056615e42bd82b48547117422d8864853f0714283428d838a018a145c2751b0d0a1e15782b30fd6297c421427f83860472119c57b062d08960e4875484070bf4662409b8136080a105c287051a09a43e14203846621620f9c5090a16212412887c281370f9c04d407980f201dc18d409b87c6026c43483ed10a106761c0875482ff21741c4874a82d70e241bf82d31071056e285884a8243171c31585ea8147019c27081aa81370abc1598dda801703c41314007800e0abc005804185be0bcc676400b8646007423d8483002a05fa003c29f0646007415182ad002a0abc15882b31982332c6688c3700820484003838d07260e545fa802f00ce026c692800b0ce20c2432d8b7900e5026e191848d08f60ab424184970936336466d8399130a2a6c1038c89014609fc2d18ca118ca089410687ee801700bc0ad820b1a4a0b2c3334007855a30dc09082b319a20ac466582af198206745fa802f001611ac23784711a4a19a40f986c5073e001c1a582a680170ab461b829f00822fd4017816b0242056c1598cd10562332c1578cc10546002c04d839719120e6466d849b1a4a19a432486ed05860a2a0cec16b055a30dc0208121056633441588ccb055e330415182c907220674199800a833b0ab41588ccb054611ac1058bf48017056c0ce82c50582002c32386cb0cd2080a0cec15b0516067436186bf059219cc32682038cea0e7a0b5c2ad056205ac665419d80161b0c145412186460ab406b8cb503ee3282020c2ad186e0c8c101804103da0d62020c2ad0242336c10181cd186e0a7c191848d08f6120c020849719b2028c3eb8a9b18ca081c2d18ca1044a08343f6416b80ce2fd2020c2ad0242))))) (q (q (q (ReplayFast.packedGroup 6 0x2dfc20c8348800f00ac00382b3109201ec34284f7043a04da031c11d04d20074241818b000e026c1568015055e072439e805f0e720c8c03181750b662e845d182e1173d0136035875710f60abc158804c80d7015c00a801d011a009e02f809b064600ac00382ad055e25342d98026804b1e9401282af0e4a0e8202bc2af00ae1e943d080250e4a0de2012c0250e69015e00e80030906062c035809900ae026c02a80db0645015e015809b00ae01e43aa874b02ea1ce4134838f08320a6a04cc0570e7901ae0e3801d0006120c0c5847b055a0abc26a87f700d605d40de87c680f300ac15682af18a60b8c628406b933e238c1778c6280c700ac15682af004f2eb416f8bae8007001c04b802700060c84003402784d2364a001c003000e092c157802b013611ec156848301b213545e64003800e347412582af0566297c015809b091a009c158887b10ba018c5cb83c703ca02d40018a6f0f01018e01582ad055e0acc6538c9f05c62ec2001c0bf000e092c00180b5122500ae0358063000e0c7c01540638706018a035c47b00d6120c26a801d055a0054157807880c701ac003801d08f60ab42418015055e135403180971b2601e60de830a805701ac01587a5046a1fda035c2d3000e00ac0df8d93012e018c035823500ef0dac3f5406b800e364c04b837900c700ac3d082350fe901365e582c88057047400e801506ae11ec19f848309aa0ab4157894c804b0dbc169879680470abc158836d07062f2c42440218c7231aa003c04d00420b2c15782b10566001c03b8801106a018c3b783c7058201aa003c079004a001c1878022800f009402680211002136c04d848d004e0abc159800707ee297c0154079809a01dc41a83850e8d01de282802480d711340358a5f01821fa41f0857b0c16009402680211002174c41a882d059617e42a684fd0df6132441c406b81360acc1fb8cfb009a20b463f8063809a008415882b310020f1c4184025809a00944168859023e21041b884ff10b90096246847b0ad6009403b82df01360ab415782b300c601aa03bc025091a11ec2b5809b055a0abc15983b905be0bd403580d91791018e17a80d9179d00960318025016a217a012c48d08f60092031c063091a11ec2b582cb055a0abc15882b300ee01e404c80ab0a9e1e14520842719a6330c1c6834b020e21b2055c2ad0566337466a83f90ef210fc5204099891a11ec2b5802105960ab440a88090a9e109466e4079891a11ec2b5802105960ab415782b105660f1c20888151006153c6b44077891a11ec2b58021055a0abc15882b300ee35a422783c71006203418782d30e820e24408407780420b2c15882b30a9e20541e3844e80c7123423d856b00420b2c15682b1056601dc6648ccf0a9e0edc42f881500c60f1c0af4077855e0ac4159807707720b7c6704077891a11ec2b582af05620b7c672404d809a0b4c1958b7e80c70ab415882b3199a33cc1dc8cf8809b013443d804d06560d94425830f02d61d5a026c06300420b2c15782b100ee0d9c1c0804d1796070c0de8771023a03ac0b087970286067a026c2af056201346b0812f06b61d2203bcdb706fa2032026c3810e8100ae05a81e28043066405c82cb0c4a00840158859086a0cac42c809b00ee013408e407783ba1ca46c7402b859602e4010843b005601dc08e8199051901de03c82a70c4a026c03c8acf0fea1c6c11b80c2809b11ec244829e8057008405c843b0596153c246847b033215ac156802b056e3372015c02b055e0acc52f8021017210ec165854f065618940cc809b004e115418d804d023a01e456788690e361c2405582410f410136304804c80570acc01080b908760b2c2a7832b091a11ec0cc856b055a0ac40158cf919ba0cd404c402b80420cac0cc844a804b15ac15682af058e111a010c02100ee0b2c05c877d0eea01e408e81c503861e041c48730804302e40108219005621644388425004900ae010807703b2086416580b9091a11ec0cc856b04ae009c2a784310212079c6498c7d04b232fa010c2b105660664010844b1c2a182416580b9105a20d403c811d004e00ac026c0bf0ec2092468f402b85620acc0cc80210896385430482cb017220b441a8079023a1fa402687610fa900860108859023e0dac42040218832111401082cb01720abc1598025005615dc6de402b883200ac22c854f0c4a172414486ef0e2a179a015c07904d20abc15882b3017600ac075c33702b61eda05dc33f00f317240a58212804b02e416585c9054e21c422d80eb004a358c03c887b05a621241a686250b920a2404d86f10dde1c2438a8b11159e08b415a40798a9e18941054025854e18942e482890daa1a8c38a86f3159e07cc08e81c510f5008608480b90596026c03c810510d20a9c43887f50176008401241058212041403cc2a3059602e431285c90512026c10b885910aa21443f6811f01d6210408a86ad0de6143c3dd826904de01e2084c2cb017218942e4828901360abc1598a5f0546042410b885910aa2144075811f10820454379850f0f7609a41378d78822b1b9c34b86a308d2358c08a834b0791047e18782d302fd042615782b314be0a8c16580b90c4a1724246847b033215ac14482b10a9e042443482a710e200941c686a319ea33a4379834f03e62124169887a82130abc1598a5f020b) (ReplayFast.packedGroup 6 0x1ddc0ba80e104ca170412b8031060a1dec20f81d10216358a018c76b04f21d940b2816300622f5c5ef8bdd02122f8433e86790d1e19a41038beb000a0c4a018c76b04f201dc3bb816502c600c408a802f00ce311c62680651aba11ac286846d00e2100436f86890db9019e01781631a5a019c0698c49020a311470683351c05034e0698776822b058c6048d2d182500c63bb81630cfe19e432d86690062041408a80d3182d045623e848b02c600bc0b880730a0e1db4296842918e100c633c86690cfe196c23e848b02c600c40178e0d02e201cc634852d0a0d00c60b18c09182600c46084105802613b2018c33500622a62051c0770016059413180f10136030c05d80eb02ea09942e0801d04ae058c13d881d085a028c08281191812304c5eb8d2d022a19fc1a3865b182200c4039411984fa058c08c81090cf219a4706890b17c9046613d827d00ee00bc08a84ff00e6208c32d850b0c4e19c40b883130259045623e848b102e141c03781c70e8504260b18bdd1a5a2f9a039c077035a058c19584ff03960234554807300ce311a082c003091e11f424584850829028e001827b003a2074216827d00ee059413180f1018602ec075817504ae123c23e848b02c612146248c1717d2019401780fd0cd219c433c865b014635743588c6d0a1a1b641e7868706561b7c03940fd82c6305c5f4812f024601dc0d68e0d02e2319c638852d1bf2024c0e540eb8fce09ec3b340c38f1e09ec3af409b801601dc061809b02ea03f2061c16504c603c413285c1017600743f387f101d61d9a04dc163181e059462580bb001603f406181e9046207d46278c6104aa16b404d40fd82ca098c07882650b8200743c7879d0ebe03ae0a1842d1b5d030e005801d02ca09942e0826301e2030c3b587770c5608d414c86a70dfe17b4069c4250ee5030e0018163181e310c0b28263025e099430a85c1003a095c005848f08fa122c24280c318ba089440e80d3102e0f3c62d83070d722062069c345068e316c62c8d2d1a963832061c01d087e10b4429400b8386002a05dc16502c609941318613156d002e06981c500161d6c1c488868017042405d81c501d611f424280fd02ca030c08287df04e609f4407800b0efd03ae08480bb01a60e2408a80c3020a03aa08ac1c508fa121407e411382523752084c1c501a61ccc1c487a2820f106420f879d01e6044205dc1c501a6025405d847d091e15b40b28109020e1cea084c0d71839041e1c487de81d7059439d827304fa1cfc005872e81a7220406980eb0fba041604a80ba81d70594139827d1016002c3bd40d38f3e058c0e2887901d6025443e80d30996317a07ec09509a503ae3cf807702ca058c0ba81ff0fe503a611a8d7d0fe5030e0b18b8e81770594126863d023102e6123809982ca058c6be407b8f1208d43e7407983ba36b403d407780ee06f403b81bf08fa121426a8079126e11f40098d110036253203dc74f003a1cfa03cc08b0a3a264203bc7c100ee02e404c87b100f61d8c0a1816504f610e403c87af04ca17046d7407b8f8201ec03b84ff0f6610d405cc4fd0f9501ee07487af00f301dc04c87b1038e1cdc0a3807701321ec427e87cb04de17246d74077818602643d887cb01721d8c0a180770f5603ac356866100f61f0203bc7cb01721d8c03b81650176082403c87c0817701dc0b2822d041102e603b8165017208b405d80990f62058c11e822f0f92025c3d640b981fa1a9c37f87c50f9602d407487af0f561f0405c85c901321ec41378d5708621ee207ec7cb01321ec407487af04de38b43e240b98aae1ee203bc0990f62030c3e5807704f609bc3b180e90f5d01de06181050172030c3e5854d01321ec403b87bd020e03f203bc0990f621f1406187cb0a9a18d400e87af0b9201dc16241078e3e1abc4dd4105891e11f42b940fd885a0482075c0990f6209e40b281630db608b41178d7d0f5903a60b2800a81871f1428287b306fa1f0205cc0b50ec502660b28163013207fc3d64099812a02643c387c9017208e40e287c501a6132c64c4099849a1eac04c81c50f89026604c87af0f92073c3c380b902ca148426580d3190902e605c80990f5e123c0b2847d018603a43d581c50f8a1e1c04a82490f92034c3d684cb039e15c464a40e9849a030e04c87af02ca030c3d582090c7a1f2c13a8763049e0e2a061c0990f5e09c4139876302a21f2a05cc1650a9a02e460e80bb84121eaa05cc0b9049a1eaa05cc0950f72154c3e440ab81a6026e06b8b8e8133059404c826302460994304824d054102660b2800b1b02098c13281230c120a843e580990ec61eac13e848f08fa058c06b80950ada1e1c6308c3303222efa04cc7ab0aa2094c3e4401d81fa007203dc27b0872051414580e9074e1ebc3de80e1003901e621c8145049a1ec408986ad0cc20a2c07487af1c4a1ef203bc43f0f7101ae00181530166378404940639ad601540d140578b021312015c8bd05e200aa026c00316b100ae17f82e51781009e1df83b319a500961de83bb075e3352011c427087e10cc4fc401d82ca0d5200ac4390bd9001e41e837f0eb5000e0018383070e008c3aa4003809a01ac0128057003a000c00a8063004e0abc39281c1000e01dc3fa4007805605d4003402b8f860dac3db40078056001c3e1402b8056026c15682b1071e)) (q (ReplayFast.packedGroup 6 0x8e05c802301a623ca011c4610046038420d842511f90386230802311f210c447b40d38172118406988ef11e1034e23082cc818716ac6bf40bb87d6276a003c007017310640958133022102ae2558a8e8147026c474841f11c9026e21084391379001e04d8461000e028c2198d308147239420d88e0813738a4197833d14b90266299853516460eb456a400788c2001c47888e7084623da003c461139e001c4d6401b8caa006a044c5690ac2009a041c5ad1b81014602888b281030224014406b815e01aa001c003035101ee001815c80f3000c6dd407780060b72039c0030afd01c600180ee80df000c5b3406980061aca033c0031bbd019600180ec80c7000c6f040318006366a014c0030051009e0018490803b34444a6401b841e2a4c0cb8a7a80270ef4013400f800606b403b8082800f10f45ab4005800a13f400388368017020435c40078a0a00160038005001601dc0ac801b06560074009878f0f4e1e2c04c862b038e17243d1850b00c626ec0a180310d4a1a9c4b0800f0d3a369437f84ad0bd2124c03340638f4e002c3c7879f00e6052c6d74031885a00c2009c01d000a002c00980ff136a01940e380630ffa208c313881f0872051412f406380c6203c018843f10b5018e0a1806300ed019e15485c9138e09842f4853509c2194418840658016001400980ff136a007403b88270286071c44380638a1613344b04013803a004c0e3888707062202009c01d000a002c00989b5038e018c3fe8273016a1f4a031c26f00f2202a009c01b003a001c18280050016018c03480130ffa201c40585c70296026c6d740138b9201a40e3801300ce01946d784191335019e03b8823103e2074285862700de1334089406580ee18ac0a5807110f21aac28584cd0df2331a031c1c70efe0e0c3bd401d8036002c03b81ad1c15006e00d800b102e00743a1837f103d007623e848b038e141a00dc47d0916141c0028007038e018c23e8163002614b400d8331065a0afc4be401b803a006c03240638e661e4c1bf879e802b11f424284d4800f001400a8063000e2204137880a800f018c00589b500ee06b4003841900f6072c6f280f3013609bc033409b9026107c403407b801626d427f801d086a204c13580b50fc1007641e826f0ffd001e031807b038e13fc003826f003901ee0318099001601dc0d681cb001626d423e848b0a0e01a403c826f04d621d403d87e081331e9c137878a80f709bc2e58d9d0dba1abc0e880b90ff101e61c1880e80c7002c40f8063038e0e0c411406981e611146f2406380ee06b43a181cb09fe0dfc40b4015802a00140058063104e1dac3fe881f00d201be03b81ad0832107c21a881d102e03cc27f806e80d3002c41386290b921e3c03b81ad02c637a438e86a31b3a2074079807900d231746178de50326072c2968cbc80d3002c23e81630026111440b8069057e14b419d8a9e80f311f40b18bef17c62fb45ec817b03262fc2031c01500c61e0c440807b1a6a1aac37c814b0f4e01dc03c8007110e142c23e8163110e05ec4b08c5b032630b203cc7a700ee058c62e8c2f18f201e40d88193038e331c443407b8f4e106403c8de501e6019e43a841b10c1018e00a862b00e21a9c37f806700c61dec218877280c7002c00a862b00e21a9c37f806700e61064354867702ca11f42458163190e01e40e38de50a0e018c111822b0b0a02aa031c0f300ee058c03d809902ea316c1a1806305e6316204cc7f3083e1fc203dc23b016a01ea03cc00b00ee06b4247816508fa122c0b181cb09fe14b45c7814d016a035c08885731afa320c60e807b192d01ce03b81ad0ebe1e7c21a81070f26053c705407182ca058c14c8d35045a03a43cf40678c56005400285ed001601dc0d685c70b92201c405876901e6019c27f844500df37940e54067829618ac3ff806906fe071c03c401d8ffe0dfc39f4015800a002c03b815901fe26d400e80150236039c07280e30ffa1e2c396880b137610e435486a50d261a0c11285ff0b8a170c0da81b302ea05e40bb81ab0fca19fc33d80990172193c239822d0fa2059c2aa8200802b002c00280ff136a007403386ad0e3a26ec3fe881f0b9218a400a40678cc2002c00280ff136a0074033806f103d019e3308067101601be21c83a680cf00c421c843f10ad01960b1852d09fe2e3c3c9403193761a9c37f862b03b9007644080070706221a003c1c709fe001a002c00b02ca007413282630176170407080f10062209c3d387f910ea1e0c11a800500ce01941ff40678dba1abc695888080cb1084440400584ae00c43d380bb0ff2059413180f10f060c1403b81750016058c0028c43181e2f8c6968d5900cd001601887a701761fe40b2826301e21e0c182807702ea002c413816304ee00146048bdd0206019c624865b020a19c47068c44800b00c4005882702ca098c078878304ee1f8412b87a701761fe4182807702ea08d40b18d2d0cfe196c002806500ce2f841038bea80cf11f4245802f00e6141c41e81c700de1d6a032c163181a081c60d400584ae34b433c86690cfa1a3c33f865b0062002c413816504c603c43c182770f4e02ec3fc830500ee05d400e816300ca302c5eb8005020601cc22980fc80cb05940b18313000a00bc5ef40318016059413180f10136030c05d80eb01461dac11a8077003a) (q (ReplayFast.packedGroup 6 0x90c0098cdd07623402030c13f00c105d6309861b011d05be309861b0c3e023a0afc00105e20022052c0a503c504e645d80e39bae245c04540bb810602ea05fc08b117502b61db8cd080e702b46f74071830202fc038402189fa149c29681c5004205dc0be863f012e071c00284ff09de13e4039894701c60654000815f056e05d2010c17d038e001429684ef021602d427f813900420f8c0e2816f02f504e629681948047008c09c417d8a5a071c00284ff023a071427784f90226065437e837b02b105ee48d89251256234c491827b1b1505e60948215138505de296811c8227044c381417591360e14492412d82ea04b45c8417585be0bd45c9417185aa0b5c23f8324824705c41c2812282e32234452888e82df0dec1bb889e82d706fc4b7416982d207ec0f78b8a82d32eac0f68b9882cf2ab4104416199420bd45d9414b80a6052a0afc915123a08bc484415d82aa190c150415b824e1caa0acc17d1145053e25c802a829725c416a88cd098208a2045c51d011505260a48bd105e62f0a0a4c30105ea336208fcb9505de30e2045c08b037103160628d66809f013c6cb40a9931e09dc08240578306015a052c0a9014a047c0f040e9864e13a4074414792660e0c498414588fe11dc26a4143876a33fa082c8ed020a23ea038c14d00e104ce21b8132813710dc04d4141887623f209fc129026623c209ec6d303062bda011c02312d208e44c94123827a04fc13c827b11b104660918118827f253c13e88de827b23f44ce827712c504e649a8977123902ee05d89e6826f00140314133887a11044f44131835e301419d8cd6825310bc094408387da0fcc041412980c210c421988e8823304a46ad8118822b0ba464e408f822a023a035c09100d5029e05383aa81eb03d4033412d85d230d203bc96f0409008603b8581004104ae01c899a8253356c5fb4079800a044401a807882470cf4197833917e50106091804119820b9c66c412385e20b94101412185e234a208fc2910079014611f8050823b047418082f5194504765d682f31769026604c8028823724341b5890680a301444558241026102de089896480df02dc03740a38c3618342dc40278522023c051802682330cb45ff411786321ae2003c00705ad009e2eb8026822b05a42c58026822716342c4802681d313ac04740d581aa2eec16f8bb881ab0ba417a8cb280e701cc2db40cf819e035401e40b982e6083c05c822101d2009a085ce230b7612940394109814200a2083c61f0c2216e2082c36d11d5040e081836d03ad040e4ab838312a904062948b5e81ff22741b78385125903f6031809281e70a4c05f803c815b389405640ef816202dc00740ed81da0e0c1b6889f09ce24b2076c93d11420dac273892e809f013c025803c81d725c41d44051847e240445582371209001e003805081d3001c0ea40e7800e0402038c00700e10396003854081c7001c57740e1800e0632069c0071a65033600389b08187001c69040b9800e150a053c007014d02ae0038d1a8147001c2ed409f800e033204cc007013d023e0038622807b001c09f402d800e014416c40179bb2028a003c00701ce001c00b8465149a0b7c17880d91681001e00b8007007a00b401b84ec805b005c01680d9164d021e0e388b08077120423c84d4805b0f8c01d802c81070f9c4ee403b88ca005c52682e5163100b6047839c802f00b4231801701c60fdc2a385ab01ce28a200bc03b045a04e409580df007608b4307861d002e021c1d289390da216da00bc02d08ce005c074402d81c602ac01d80e5033600b411680830c1e118c30e83f70b2216dc00b8a5b0da203b424d816f0cde1bd404c855b01c20b8c2c94099813214cc1718b3c815702ac069854701860e7405c80ea81cb285c077839d002e1b440728a8681df131c082403b81c6036c01d40eb860228a2070c0e1163103a60708a2e81cf0bcc1ce40e38156034e07180d30739038e00b80e9168102ae17f821f002e0b94517403b943e00ec00b86d115d20b8c573403b8076293a043c46308ca12c423a8086811f0bdc071408381de035c04780ef01ce07a40558a1d0a7e2854041803a815702ac07580ef0076036c53240eb81560c0c1ce40ab811e03cc077408f81de001c01e808f01562dec06b8a4505f2242c59b40ab81b603ba047c0ef0156023c06d8b08811f03bc06b8107076602ac07f813d08c604ac51180171606294c04983c5011e22fa055c10703fa02ac54280fd01de0be406b8a16815707f407780eb1492035c055803b0766040a083ca5b15162dac0fe8b0481df03ac0778afb15c607f453e40ef81d6039c0778aca81cf03ac07381f114fa036c0828a8f01ae285c00b82ed150d041601d8a4881cf07340734103942e2924003803d027a04ac2328df50682005c0498a89150e023c45b40fd81d602aa073c0fd01ce29fa07ec0fd01ff00ec52940fd81d62b8c079c1e90b5a37ec6e040ed948a2cdc1718b4a81d703b4116861d027203ac11380ef8c2e04cc08b40ed81da2a5c0fc8a7e81db07ec0fb8b1281d708b435d849514f207ac53f40e985ca0ba451b40e7854a2c4c0f88ae081cb0b8c54240d386020b9c0698a3681c7077c2318465164e2c641818e27145100be017888a81c30b7c1748a2881a712645a0402384822aaa003c0230a0a001a05cc2fb0739) (ReplayFast.packedGroup 6 0xce003801b0396018409c400f8066001c00780668067001c00280af016603c403580330102071445d406b801e03c40a6806b18420a82007c0f1015e02cc05a814d001e272c13180f30bae0292035c00700cf006c0e5405588f20152030c16300e1017e05f81ca80ab121c29f80b6807304cc0a08060805713c41af402992de061c1af4015800e22ea006c00d012a00a46a0801902aa0054014c15d012a001c26c8adf00cd0036006803500723504015401581be02f404e82a10c16015404a815d09b21834002802b1752005401488cc80ab030402f83de809f036c06b812b0a5a13fc27c82bb021d00de28284fd006100260048bb300aa32bc01b8d2f009d00de0048bb3006e3284090805580122ecc02a8df91941016638b805880ab16fc29685011a4d002602a8bb302c206841748ca90a5a002202ec05d08a9007e205801e80bf001c00285cf1aaa0124691807a80bb24442274059806a013a005c00b1c02086a000c00100b1007e000801e80870004047403b80020392019c001013d00b60db8188804b001c042889f070e24f200dc4ff029a0094019801b000a000405780b3021a00b2019c14d004a00cc296890b021d00ce29381c709fe006c01a8042804b0094088402f89f213fc15d402589fe13bc0978c83008a006e04389a68013128c280400180120fec00040098072000602f805d000200241798a3c8013000402e8009003603740af401b85e62bca004c05d045a006c539800100762c3c51e8a93006605b4334868b00d6286402e8b0f152607dc11680011be60a4c06c80090d762acc0128b830b3214c4017406b83ee2b14116820f15b62374106825908e2074a01dc22d000201b4046806b007501b602e822d0036001c01d80d9045a1844149861f051e16f40ac403b841e05cc14a828f007501ae06c82f70011017e17a800080bb017402f406989760312033c8af00810196003811680c705e4030400b8a321ae4093812f001604ec01a80d280bf0a54147805a80bb057c107817301b21b4406d802080b7001c0e54059827e0f62028c4d90a260082027c00700bd007e074801f01cd00f64b8896f00e900ee01081ca8063001c45a402d8102033a00ecb9b177a03d200cc0bb0106052200bc0eb00e50046008801900bd005602c82be800f0054003801701b21a640af4007802a0a441498007016a374c14781c7002e035c06c810709b201442cc8ac915f222ac0fa8a7a802f350c00ac007005a005c0e3801500ca0074061402d838e005c00a8153012600760358006802f007402e805b000e054c06580af002e01e200ec00702a6007405980af1a8a24dc07e401d800e054c049807d00fe00c4059847d0039005e09b803c800f005c003802d02be01741fd402d9a86005e0de80170da2005c00381c7005a016c02e8d990076051400a84d9012e01dc04880b100ce018c02780cb018601a404d806d031a047c0b380890ace177c0554091819a00b203bc0d7005b001c0a980a1038e02b200bc1bd005a01741fd80e1005a017402d800702a601040488017034e02a400580c300da001404c4017805a001c048804101c203b40e180cb018601dc0028007005a029c070805d00b6054c0e3809900d201b435c8157089e0d2408c80170dfa03dc65840ed805a033602e815301220332070c0d70059029e51884751c4e28c449b847f0902029c0ba40a99c4e28c449b8481009d028609280de805b001c0a981c7015200e410885471a8e11d423e8d6b005a03f405880a101f2040a054c007021d013e06080a70349001e0de800701b2350a003c0d902120fd40e180db07c6054c0e38d471ad6024c092800700fa01fc4c780a9000a01bc081823b01c200ec36885ab0b4a013c3818a750229038608e80e1032902a60a9809300fe01f40928007038e0234076851f00de0414054811a821303640a98d470126036c03f807d038e13640e1800507ee01bc084811d00a2052c4a6410980fe01f40e384d9011a00e4108810908ea265c369893f01da38240ca4105820a263c0a381651b160db44964115825a04540fd816903da0bd46454115915a04540fa82df1901029e0a98069014d059649e891f1b162352070c0390422042423a8d1d01c1047e4cb8b5e8057043c2be802a822b04545d640079ad6350c00340f581ea2e6a07cc0f902ca063c176817c81f3060407c811f187d03e607c81f5174e0bbc646418f95722f520becc3b19e207d4647416585d60c0c07c8ba503ea2f3a08fc1f5192103e608f830305d62e4a07acc41031e31c204dc0f901e9005e04d801711ce23f421488f6817302e405b410b8a5a042a04dc09b02f9015e28d80568213059408440b982ca02e209ec13d12e105be305816e82fb2dd40be412b815a06441a38343025506466ca80ac827704ec31086b8831b1ae41ad851905b506062798bd282ff02041af4117822e22a41c2895e822f0e1c1c188a6805300a40408116800f2314003414f829e0bcc17a8bd482fb270c21589f882ef355430f8174829f2f1c1808cde810b0e141c188a081030214040414987e20f944f84143893e1402056c0db01ae050c24f80ac8287036c06b810f82920bfc17882fd178900f6087810d007902b60a784d4804b0efc1d88b688027004c0128143078202b20a1c0250286336a0bac0c107ba04fe30581748027)))) (q (q (ReplayFast.packedGroup 4 0x12400b81b900420f6c00980a300460022018c0d9009e003401483450016016c1ae80148053002c0184027922e00a2002c005004d00be0028054805700140374001800a0002003c00702450096002816e80430014089401f800e348a001c0050005006e003801a803b140406a401b8016013c0e580d9001900660278195004a002e296800b09fe3654020400b801603640b5804f005e0082005c4ef09f2013c02c84ff0032006c00e800b02b6011200ece2705ae2a8c010401b8a5a006c297852709de13e40278059038e001427f84fd02ee00ec0198455009a007416880fe803314bc29384ef09fe13e4002801902ee05bc00f8042803313bc27c804f00b20014296801b0216071427f84fd02e20d4c6ca805d00660064098801d02f500a66eb8028804f060c05c400980320fdc00440118942004425c80fa802300442a380051bfe128408080510b4e168c01584bb007e009c0df895900d100ae0158011800e00442508101000a00d40bf800701a100ae0038dff009612840ad8547004200ac45d404b8b5637f2014c185009600a202cc96f122e35d409e8d168083010406c894c807b003c02c40398972360a019c1290072018a007c007016a02cc0078033012a07141fd80ad02a206ec006856f07ee00f46b88116806700cc003801b00bd) (ReplayFast.packedGroup 3 0x24013400780521414003400d802e013c009800c802f002c02d800b002a375c6ba808a802702541fb400f809e0824003c005001601940038adf009e004c00b84d9001e152200bc095000d004e04a856e801f04740fc814e800f003c0148007000a2b7c0058503003a1522004c00b0006060c02d400581b2002c027800d00b600140058012800b001400480110052140c27a80d9009e025c017801b00b2015c001400581b2013c00680290a0a140c27a800b0c8a005c010802d000a006a00bc0d9009e0034005805b0027038c00a4009806200a428184f501b2002c027800d00b6007c01e802b041203bc15e80cb008e)) (q (ReplayFast.packedGroup 2 0x13d428180130022003c0a180008027001400680090192031c09a800b0032062c26184bf06be0052004c00d005200245a883df0b0e000a004c0290012013c27a850300b100260048039000a0062004c00b009e00240a185ba801f00dc039800e801300342c18005000e013c00885610b7a190400c802900a6) (q (ReplayFast.packedGroup 1 0xa4005800109ea0094027803f12e20044007893880072b7c0028007003200040068029009e25341e984c3122e076c0014001801a00a400580090192) (ReplayFast.packedGroup 0 0xb0006127c280800d00020fd40068003093e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18896 : (runProg 6 (evenMask 217) (s18896,get4 s18896 0) p18896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h36 h40 h74 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u94 := (R u118 (R u88 (R u86 Z1117 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18896 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4480,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1314 u10 10),(R Z5879 u70 70),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2321,(R Z7015 u70 70),Z2321,Z2321⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z335 79),(R Z4718 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1522 u22 22),(R Z6194 u82 82),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2531 113),Z7569,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3525⟩,⟨⟨Z685,(R Z5222 u84 84),Z685,Z685⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z6496 u94 94),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u118 (R u86 Z2797 86) 118),Z7839,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,Z3849⟩,⟨⟨Z960,(R Z5694 u112 112),Z960,Z960⟩,⟨(R u40 Z2046 40),Z6700,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u127 Z3049 127),Z4180⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4540 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1382,(R Z5987 u94 94),Z1382,Z1382⟩,⟨Z2352,(R Z7226 u82 82),Z2352,Z2352⟩,(R u127 Z3261 127)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4781 u84 84),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R Z1655 u94 94),(R Z6252 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2569 113),Z7647,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3602⟩,⟨⟨(R u15 Z741 15),(R Z5266 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1918,Z6547,Z1918,Z1918⟩,Z2859,Z3880⟩,⟨⟨Z990,Z5790,Z990,Z990⟩,⟨Z2121,Z6770,Z2121,Z2121⟩,Z3096,(R (R Z4240 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4624 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1412,Z6020,Z1412,Z1412⟩,⟨Z2368,(R Z7287 u82 82),Z2368,Z2368⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4884 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u36 Z1770 36),(R Z6330 u85 85),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2634 113),Z7736,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3668⟩,⟨⟨(R u15 Z760 15),Z5419,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1955,Z6584,Z1955,Z1955⟩,(R u113 Z2952 113),Z4004⟩,⟨⟨(R u88 Z1218 88),(R Z5812 u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2153,Z6839,Z2153,Z2153⟩,Z3124,(R Z4354 u112 112)⟩⟩,⟨⟨⟨Z194,(R Z4670 u106 106),Z194,Z194⟩,⟨Z1471,(R Z6079 u70 70),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7352 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3456⟩,⟨⟨Z618,(R Z5158 u106 106),Z618,Z618⟩,⟨(R u36 Z1821 36),Z6448,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2719 49),Z7770,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5582 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,Z6659,Z2029,Z2029⟩,Z2995,(R Z4124 u84 84)⟩,⟨⟨Z1283,(R Z5845 u106 106),Z1283,Z1283⟩,⟨Z2241,(R Z6920 u70 70),Z2241,Z2241⟩,Z3177,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4496,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5911 u94 94),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2330,(R (R Z7173 u82 82) u85 85),Z2330,Z2330⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z344 79),Z4728,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6204 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z7592,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3543⟩,⟨⟨(R Z696 u10 10),(R (R Z5228 u84 84) u106 106),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1879,(R Z6516 u94 94),Z1879,Z1879⟩,(R u63 Z2814 63),Z3860⟩,⟨⟨(R Z966 u84 84),(R Z5721 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z2050 40),(R Z6748 u82 82),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u127 Z3057 127),(R Z4198 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4592,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1392,Z5992,Z1392,Z1392⟩,⟨Z2356,(R Z7237 u82 82),Z2356,Z2356⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z449 65),Z4823,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6262,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z7655,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3616⟩,⟨⟨(R u79 Z745 79),(R Z5283 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,Z6555,Z1923,Z1923⟩,(R u88 Z2892 88),Z3885⟩,⟨⟨(R Z1046 u22 22),(R Z5796 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2133 u106 106),Z6815,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3109,(R Z4252 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4636 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u76 Z1426 76),(R (R Z6036 u70 70) u82 82),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2394,(R Z7303 u85 85),Z2394,Z2394⟩,Z3318⟩,⟨⟨(R u79 Z557 79),(R Z4890 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u36 Z1774 36),Z6402,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u36 Z2664 36),Z7742,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3703⟩,⟨⟨(R u15 Z767 15),Z5510,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1972 u70 70) u104 104),Z6592,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,(R u113 Z2958 113),Z4020⟩,⟨⟨(R u88 Z1228 88),(R (R Z5819 u106 106) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2214,Z6850,Z2214,Z2214⟩,(R u63 Z3128 63),Z4362⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4680 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z6088 u70 70),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2477,Z7359,Z2477,Z2477⟩,Z3488⟩,⟨⟨(R u15 Z622 15),Z5164,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6460,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u113 Z2738 113),Z7786,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3763⟩,⟨⟨(R Z885 u22 22),(R Z5601 u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u40 Z2034 40),Z6670,(R u40 Z2034 40),(R u40 Z2034 40)⟩,Z3006,Z4142⟩,⟨⟨Z1288,(R (R Z5849 u106 106) u112 112),Z1288,Z1288⟩,⟨Z2248,(R Z6928 u70 70),Z2248,Z2248⟩,(R Z3199 u54 54),Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4504,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1345,Z5939,Z1345,Z1345⟩,⟨Z2343,(R Z7178 u82 82),Z2343,Z2343⟩,(R u127 Z3252 127)⟩,⟨⟨(R u88 Z385 88),(R Z4764 u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6220 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),Z7624,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3563⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5236 u84 84),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1896,(R Z6524 u94 94),Z1896,Z1896⟩,(R u127 Z2834 127),Z3866⟩,⟨⟨Z973,(R Z5732 u106 106),Z973,Z973⟩,⟨Z2087,(R Z6754 u82 82),Z2087,Z2087⟩,Z3071,(R Z4212 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4604,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1396,Z6000,Z1396,Z1396⟩,⟨Z2360,(R (R Z7245 u82 82) u94 94),Z2360,Z2360⟩,(R u63 Z3271 63)⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z4868,(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6280,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),Z7682,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3620⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1928 40),Z6560,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z2912,Z3980⟩,⟨⟨Z1142,Z5802,Z1142,Z1142⟩,⟨Z2138,Z6823,Z2138,Z2138⟩,Z3114,Z4326⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4652 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z1436 76),(R (R Z6059 u70 70) u94 94),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2398 u112 112),Z7333,(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3326⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R Z4900 u112 112),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1808,Z6410,Z1808,Z1808⟩,⟨(R Z2694 u100 100),Z7754,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3719⟩,⟨⟨(R u79 Z787 79),Z5554,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2015,Z6612,Z2015,Z2015⟩,Z2978,Z4032⟩,⟨⟨Z1256,(R Z5828 u112 112),Z1256,Z1256⟩,⟨Z2223,Z6875,Z2223,Z2223⟩,(R u127 Z3153 127),Z4374⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4696 u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1506,(R Z6098 u70 70),Z1506,Z1506⟩,⟨(R u49 Z2518 49),Z7392,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3495⟩,⟨⟨(R u79 Z647 79),(R (R Z5174 u106 106) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z6479,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u118 Z2787 118),Z7795,(R u118 Z2787 118),(R u118 Z2787 118)⟩,Z3773⟩,⟨⟨(R Z889 u22 22),(R Z5636 u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 Z2038 40),Z6678,(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R Z3015 u106 106),Z4160⟩,⟨⟨Z1293,(R Z5858 u112 112),Z1293,Z1293⟩,⟨(R u36 Z2256 36),(R (R Z6989 u70 70) u94 94),(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u118 Z3214 118),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4522,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1356,Z5966,Z1356,Z1356⟩,⟨Z2348,(R Z7185 u82 82),Z2348,Z2348⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z424 1),(R Z4773 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1628 u24 24),(R Z6234 u85 85),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2549 49),(R Z7640 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3578⟩,⟨⟨(R u15 Z731 15),(R Z5255 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1901,Z6536,Z1901,Z1901⟩,(R u127 Z2849 127),Z3875⟩,⟨⟨Z980,(R Z5743 u112 112),Z980,Z980⟩,⟨Z2095,(R Z6763 u82 82),Z2095,Z2095⟩,Z3091,(R (R Z4228 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4612,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1403,Z6015,Z1403,Z1403⟩,⟨Z2364,(R Z7260 u82 82),Z2364,Z2364⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z4877,(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨Z1737,Z6290,Z1737,Z1737⟩,⟨(R u113 Z2623 113),(R Z7694 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3642⟩,⟨⟨(R u79 Z753 79),(R Z5301 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1935 40),Z6572,(R u40 Z1935 40),(R u40 Z1935 40)⟩,(R u113 Z2940 113),Z3992⟩,⟨⟨(R Z1181 u85 85),(R Z5807 u112 112),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2144,(R Z6829 u94 94),Z2144,Z2144⟩,Z3120,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4660 u106 106) u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1452,(R Z6067 u70 70),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7343 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3375⟩,⟨⟨(R u76 (R u74 Z606 74) 76),(R Z5111 u112 112),(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R Z1814 u100 100),Z6436,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2698 u84 84) u100 100),Z7760,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3738⟩,⟨⟨Z811,Z5564,Z811,Z811⟩,⟨(R Z2024 u104 104),Z6628,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z2987,Z4044⟩,⟨⟨Z1262,(R Z5838 u106 106),Z1262,Z1262⟩,⟨Z2236,(R (R (R Z6906 u70 70) u82 82) u94 94),Z2236,Z2236⟩,(R u127 Z3164 127),Z4400⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z4710 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1513,(R Z6184 u82 82),Z1513,Z1513⟩,⟨(R u113 Z2527 113),(R (R Z7440 u85 85) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3517⟩,⟨⟨(R u79 Z658 79),Z5186,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1833 36),Z6490,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z7814,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,Z3829⟩,⟨⟨Z924,(R Z5659 u112 112),Z924,Z924⟩,⟨(R u40 (R u36 Z2042 36) 40),Z6687,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,(R u63 Z3024 63),Z4172⟩,⟨⟨Z1301,(R Z5865 u112 112),Z1301,Z1301⟩,⟨Z2300,(R Z6998 u70 70),Z2300,Z2300⟩,(R Z3226 u94 94),Z4466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4484,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u74 Z1317 74),(R Z5895 u85 85),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2326,(R Z7026 u70 70),Z2326,Z2326⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z340 79),(R Z4720 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1525 u22 22),(R Z6195 u82 82),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2532 113),Z7577,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3536⟩,⟨⟨Z691,(R Z5223 u84 84),Z691,Z691⟩,⟨(R u36 Z1838 36),(R Z6500 u94 94),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u118 (R u86 Z2798 86) 118),Z7843,(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩,Z3854⟩,⟨⟨Z961,(R Z5698 u112 112),Z961,Z961⟩,⟨(R u40 (R u36 Z2047 36) 40),Z6706,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,(R u127 Z3050 127),Z4186⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4542,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1388,(R Z5988 u94 94),Z1388,Z1388⟩,⟨Z2353,(R (R Z7227 u82 82) u94 94),Z2353,Z2353⟩,(R u127 Z3263 127)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4782 u84 84),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1659,Z6254,Z1659,Z1659⟩,⟨(R u113 Z2570 113),Z7649,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3613⟩,⟨⟨(R u79 Z742 79),(R (R Z5278 u84 84) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1919,Z6548,Z1919,Z1919⟩,(R (R Z2881 u24 24) u54 54),Z3881⟩,⟨⟨(R Z995 u24 24),Z5791,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2122,Z6776,Z2122,Z2122⟩,Z3099,(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4628,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1416,Z6027,Z1416,Z1416⟩,⟨Z2382,(R (R Z7296 u85 85) u94 94),Z2382,Z2382⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z4885 u106 106) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u36 Z1771 36),(R Z6336 u85 85),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2636 113),Z7737,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3670⟩,⟨⟨(R u15 Z761 15),Z5430,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u118 Z1956 118),Z6588,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u113 Z2953 113),Z4006⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z5813 u112 112),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2162 u10 10),Z6843,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u63 Z3125 63),(R Z4356 u112 112)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4672 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6082 u70 70),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7353,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3458⟩,⟨⟨(R u15 Z619 15),Z5159,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u36 Z1822 36),(R Z6452 u94 94),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7771,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5583 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 (R u36 Z2031 36) 40),Z6660,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,Z2998,Z4130⟩,⟨⟨Z1285,(R Z5846 u106 106),Z1285,Z1285⟩,⟨Z2242,(R (R Z6921 u70 70) u94 94),Z2242,Z2242⟩,Z3190,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4498 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1341,Z5915,Z1341,Z1341⟩,⟨Z2338,(R Z7175 u82 82),Z2338,Z2338⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z346 79),Z4732,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6212 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z7596,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3553⟩,⟨⟨(R Z697 u10 10),(R Z5229 u84 84),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1885,(R Z6519 u94 94),Z1885,Z1885⟩,(R u63 Z2815 63),Z3861⟩,⟨⟨(R Z967 u84 84),Z5723,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,(R Z6751 u82 82),Z2083,Z2083⟩,(R u127 Z3061 127),(R Z4206 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4593 u106 106),Z35,Z35⟩,⟨Z1393,Z5994,Z1393,Z1393⟩,⟨Z2357,(R (R Z7238 u82 82) u94 94),Z2357,Z2357⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z450 65),Z4824,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6274,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z7657,Z2594,Z2594⟩,Z3617⟩,⟨⟨(R u79 Z746 79),(R Z5284 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1924,Z6556,Z1924,Z1924⟩,(R u118 Z2896 118),Z3886⟩,⟨⟨(R Z1048 u22 22),(R Z5797 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2134 u106 106),Z6817,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3111,Z4314⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4640,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u76 Z1430 76),(R Z6038 u70 70),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7321 u94 94),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3321⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z4894 u112 112),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u36 Z1775 36),Z6404,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨Z2665,Z7743,Z2665,Z2665⟩,Z3706⟩,⟨⟨(R u15 Z768 15),Z5520,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 Z1978 40),Z6600,(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z2961,(R Z4024 u106 106)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z5821 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2217,Z6851,Z2217,Z2217⟩,(R u63 Z3140 63),Z4366⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4684,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1501,(R Z6090 u70 70),Z1501,Z1501⟩,⟨(R u49 Z2510 49),Z7367,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3489⟩,⟨⟨(R u15 Z634 15),(R Z5168 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1826 36),Z6464,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2743 113),Z7787,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3764⟩,⟨⟨(R Z886 u22 22),Z5606,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u40 (R u36 Z2035 36) 40),Z6672,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,(R Z3012 u106 106),Z4146⟩,⟨⟨Z1289,(R Z5853 u112 112),Z1289,Z1289⟩,⟨(R u36 Z2250 36),(R Z6931 u70 70),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3200,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4510,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1349,Z5943,Z1349,Z1349⟩,⟨Z2344,(R Z7180 u82 82),Z2344,Z2344⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4767,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6222 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z7629,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3566⟩,⟨⟨(R u15 Z726 15),(R Z5238 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1897,(R Z6532 u94 94),Z1897,Z1897⟩,(R u127 Z2837 127),Z3868⟩,⟨⟨Z974,(R Z5736 u106 106),Z974,Z974⟩,⟨Z2089,(R Z6755 u82 82),Z2089,Z2089⟩,Z3085,(R Z4218 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4606 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1398,Z6007,Z1398,Z1398⟩,⟨Z2361,(R (R Z7247 u82 82) u94 94),Z2361,Z2361⟩,(R u63 Z3272 63)⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R Z4872 u112 112),(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6282,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R Z7688 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3632⟩,⟨⟨(R u79 Z750 79),(R (R Z5295 u84 84) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1929,Z6566,Z1929,Z1929⟩,(R u49 Z2920 49),(R Z3982 u84 84)⟩,⟨⟨(R Z1153 u24 24),(R Z5803 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2139,Z6824,Z2139,Z2139⟩,Z3117,Z4334⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4654 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u76 Z1439 76),(R (R Z6060 u70 70) u94 94),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2399 u106 106),Z7334,(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3327⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R Z5064 u84 84),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1809,Z6411,Z1809,Z1809⟩,⟨(R Z2695 u84 84),Z7755,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3722⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5555 u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2016,Z6616,Z2016,Z2016⟩,Z2981,(R Z4034 u112 112)⟩,⟨⟨Z1257,(R Z5832 u112 112),Z1257,Z1257⟩,⟨Z2224,Z6877,Z2224,Z2224⟩,(R u127 Z3154 127),Z4378⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4700,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1507,(R Z6170 u82 82),Z1507,Z1507⟩,⟨(R u49 Z2524 49),(R Z7413 u85 85),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3496⟩,⟨⟨(R u79 Z648 79),(R Z5177 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z6482,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z7804,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3774⟩,⟨⟨Z917,(R Z5639 u112 112),Z917,Z917⟩,⟨(R u40 Z2039 40),Z6679,(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R Z3016 u106 106),(R Z4162 u106 106)⟩,⟨⟨Z1295,(R Z5859 u112 112),Z1295,Z1295⟩,⟨(R u36 Z2259 36),(R Z6993 u70 70),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3215,(R Z4454 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1364,Z5968,Z1364,Z1364⟩,⟨Z2349,(R Z7187 u82 82),Z2349,Z2349⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z426 1),(R Z4775 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1629,Z6242,Z1629,Z1629⟩,⟨(R u49 Z2550 49),(R Z7642 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3585⟩,⟨⟨(R u15 Z732 15),(R Z5259 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1905,Z6539,Z1905,Z1905⟩,(R u127 Z2850 127),Z3876⟩,⟨⟨Z984,(R Z5747 u112 112),Z984,Z984⟩,⟨Z2096,Z6767,Z2096,Z2096⟩,Z3092,(R Z4232 u84 84)⟩⟩,⟨⟨⟨Z88,Z4616,Z88,Z88⟩,⟨Z1405,Z6016,Z1405,Z1405⟩,⟨Z2365,(R Z7262 u82 82),Z2365,Z2365⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z531 15),(R Z4879 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6292,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2624 113),(R Z7708 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3661⟩,⟨⟨(R u79 Z754 79),(R (R Z5303 u84 84) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1937 40),Z6579,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u113 Z2943 113),Z3994⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5808,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2147,(R Z6830 u94 94),Z2147,Z2147⟩,Z3121,(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4662 u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1454,(R Z6068 u70 70),Z1454,Z1454⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7345 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3378⟩,⟨⟨(R u76 (R u74 Z607 74) 76),(R Z5134 u112 112),(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨(R Z1815 u100 100),Z6438,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2699 u84 84) u100 100),Z7762,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5573 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2025 u104 104),Z6654,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z2989,Z4046⟩,⟨⟨Z1265,(R (R Z5839 u106 106) u112 112),Z1265,Z1265⟩,⟨Z2237,(R (R Z6907 u70 70) u82 82),Z2237,Z2237⟩,(R u127 Z3165 127),Z4404⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z4712 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1516,(R Z6186 u82 82),Z1516,Z1516⟩,⟨(R u113 Z2528 113),(R Z7448 u85 85),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3521⟩,⟨⟨(R u79 Z659 79),(R Z5187 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1834 36),Z6492,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u118 Z2793 118),Z7833,(R u118 Z2793 118),(R u118 Z2793 118)⟩,Z3830⟩,⟨⟨Z934,(R Z5676 u112 112),Z934,Z934⟩,⟨(R u40 (R u36 Z2043 36) 40),Z6688,(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,(R u63 Z3025 63),(R Z4174 u112 112)⟩,⟨⟨Z1303,(R Z5869 u112 112),Z1303,Z1303⟩,⟨Z2312,(R Z7000 u70 70),Z2312,Z2312⟩,(R u63 Z3232 63),Z4468⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4488 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u74 Z1324 74),Z5903,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2328,(R Z7027 u70 70),Z2328,Z2328⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z341 79),Z4724,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1553,(R Z6196 u82 82),Z1553,Z1553⟩,⟨(R u113 Z2533 113),(R Z7585 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3539⟩,⟨⟨(R Z694 u10 10),(R Z5224 u84 84),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1871,(R Z6512 u94 94),Z1871,Z1871⟩,⟨(R u118 (R u86 Z2799 86) 118),Z7845,(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩,Z3858⟩,⟨⟨(R Z964 u84 84),Z5701,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R u36 Z2048 36) 40),Z6707,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,(R u127 Z3051 127),Z4188⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4544,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1389,Z5990,Z1389,Z1389⟩,⟨Z2354,(R Z7234 u82 82),Z2354,Z2354⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z446 65),Z4815,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6255,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z7651,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3614⟩,⟨⟨(R u79 Z743 79),(R (R Z5281 u84 84) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1920,Z6551,Z1920,Z1920⟩,(R u118 Z2886 118),Z3882⟩,⟨⟨Z1038,(R Z5792 u112 112),Z1038,Z1038⟩,⟨(R Z2130 u106 106),Z6809,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3105,(R Z4244 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1421,Z6028,Z1421,Z1421⟩,⟨Z2383,(R Z7297 u85 85),Z2383,Z2383⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z555 79),(R Z4887 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u36 Z1772 36),(R Z6338 u85 85),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2645,Z7738,Z2645,Z2645⟩,Z3697⟩,⟨⟨(R u15 Z762 15),(R Z5499 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u118 Z1958 118),Z6590,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u113 Z2955 113),Z4008⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z5814,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2191,Z6845,Z2191,Z2191⟩,(R u63 Z3126 63),Z4358⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4676,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6084 u70 70),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7357,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3460⟩,⟨⟨(R u15 Z620 15),Z5160,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u40 (R u36 Z1823 36) 40),Z6454,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7775,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3760⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5584,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2032 40),Z6663,(R u40 Z2032 40),(R u40 Z2032 40)⟩,Z3002,Z4134⟩,⟨⟨Z1286,(R (R Z5847 u106 106) u112 112),Z1286,Z1286⟩,⟨(R u36 Z2244 36),(R Z6922 u70 70),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3196,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4500 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1343,Z5931,Z1343,Z1343⟩,⟨Z2339,(R Z7176 u82 82),Z2339,Z2339⟩,(R u127 Z3250 127)⟩,⟨⟨Z353,Z4754,Z353,Z353⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6214 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),Z7600,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3557⟩,⟨⟨(R u74 Z704 74),(R (R Z5231 u84 84) u112 112),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1893,(R Z6520 u94 94),Z1893,Z1893⟩,(R u63 Z2821 63),Z3862⟩,⟨⟨Z969,(R Z5728 u112 112),Z969,Z969⟩,⟨Z2084,(R Z6752 u82 82),Z2084,Z2084⟩,(R u127 Z3062 127),(R Z4208 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4596 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1394,Z5995,Z1394,Z1394⟩,⟨Z2358,(R (R Z7240 u82 82) u94 94),Z2358,Z2358⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z452 65),Z4825,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6278,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2596 49),Z7659,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3618⟩,⟨⟨(R u79 Z747 79),(R (R Z5288 u84 84) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1925 40),Z6558,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u118 (R u88 Z2898 88) 118),Z3927⟩,⟨⟨Z1129,(R (R Z5798 u106 106) u112 112),Z1129,Z1129⟩,⟨Z2135,Z6819,Z2135,Z2135⟩,Z3112,Z4318⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4644,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u76 Z1432 76),(R Z6040 u70 70),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2396 u106 106) u112 112),Z7324,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3324⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z4898 u112 112),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1783,(R Z6407 u94 94),Z1783,Z1783⟩,⟨(R u36 Z2666 36),Z7744,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3710⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5535 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u40 Z1980 40),Z6608,(R u40 Z1980 40),(R u40 Z1980 40)⟩,Z2965,Z4028⟩,⟨⟨Z1235,(R Z5824 u112 112),Z1235,Z1235⟩,⟨Z2218,Z6853,Z2218,Z2218⟩,(R u127 Z3151 127),Z4368⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4692,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1503,(R Z6091 u70 70),Z1503,Z1503⟩,⟨(R u49 Z2511 49),Z7373,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3491⟩,⟨⟨(R u79 Z645 79),Z5169,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1827 36),Z6474,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u118 Z2781 118),Z7788,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3765⟩,⟨⟨(R Z887 u22 22),(R Z5621 u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6674,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,Z3013,Z4154⟩,⟨⟨Z1290,Z5854,Z1290,Z1290⟩,⟨(R u36 Z2253 36),(R (R Z6984 u70 70) u94 94),(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R Z3201 u54 54),(R Z4444 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1350,(R Z5956 u70 70),Z1350,Z1350⟩,⟨Z2345,(R Z7183 u82 82),Z2345,Z2345⟩,(R u127 Z3254 127)⟩,⟨⟨Z406,(R Z4771 u84 84),Z406,Z406⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6224 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),Z7631,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3572⟩,⟨⟨(R u15 Z727 15),(R (R Z5240 u84 84) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1899,Z6534,Z1899,Z1899⟩,(R u127 Z2840 127),Z3873⟩,⟨⟨Z978,(R Z5739 u112 112),Z978,Z978⟩,⟨Z2090,(R Z6759 u82 82),Z2090,Z2090⟩,Z3086,(R Z4220 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4608 u112 112),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1399,Z6011,Z1399,Z1399⟩,⟨Z2362,(R Z7248 u82 82),Z2362,Z2362⟩,(R u63 Z3273 63)⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4873,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨Z1712,Z6283,Z1712,Z1712⟩,⟨(R u113 Z2621 113),(R Z7692 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3639⟩,⟨⟨(R u79 Z751 79),(R (R Z5296 u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1931,Z6567,Z1931,Z1931⟩,(R u49 Z2921 49),(R Z3984 u84 84)⟩,⟨⟨(R Z1154 u24 24),Z5804,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2141,Z6826,Z2141,Z2141⟩,Z3118,Z4336⟩⟩,⟨⟨⟨Z141,(R Z4656 u106 106),Z141,Z141⟩,⟨(R Z1442 u84 84),(R Z6062 u70 70),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2400 u106 106) u112 112),Z7339,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3352⟩,⟨⟨(R u76 (R u74 Z604 74) 76),(R Z5070 u84 84),(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨(R Z1812 u100 100),Z6412,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2696 u84 84) u100 100),Z7758,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3733⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5562 u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2019,Z6619,Z2019,Z2019⟩,Z2983,(R Z4036 u112 112)⟩,⟨⟨Z1259,(R Z5833 u112 112),Z1259,Z1259⟩,⟨Z2229,Z6882,Z2229,Z2229⟩,(R u127 Z3162 127),Z4388⟩⟩,⟨⟨⟨(R Z272 u22 22),Z4706,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1510,(R Z6172 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2525 113),(R Z7417 u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3500⟩,⟨⟨(R u79 Z656 79),(R Z5179 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z6483,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u118 (R u86 Z2789 86) 118),Z7807,(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩,Z3823⟩,⟨⟨Z922,(R Z5643 u112 112),Z922,Z922⟩,⟨(R u40 Z2040 40),Z6680,(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R Z3017 u106 106),(R Z4164 u106 106)⟩,⟨⟨Z1297,(R Z5863 u112 112),Z1297,Z1297⟩,⟨(R u76 Z2278 76),(R Z6996 u70 70),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u118 Z3217 118),(R Z4456 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4534,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1366,Z5980,Z1366,Z1366⟩,⟨Z2350,(R Z7215 u82 82),Z2350,Z2350⟩,(R u127 Z3258 127)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4776 u84 84),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1630 u24 24),Z6246,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2551 49),Z7643,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3589⟩,⟨⟨(R u15 Z734 15),(R (R Z5261 u84 84) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1911,Z6540,Z1911,Z1911⟩,(R u127 Z2852 127),Z3878⟩,⟨⟨Z985,(R Z5749 u112 112),Z985,Z985⟩,⟨Z2108,(R Z6768 u94 94),Z2108,Z2108⟩,Z3093,(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4618,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1407,Z6018,Z1407,Z1407⟩,⟨Z2366,(R Z7264 u82 82),Z2366,Z2366⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4880,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6310 u85 85),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2632 113),(R Z7727 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3665⟩,⟨⟨(R u79 Z755 79),(R (R Z5307 u84 84) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1939 40),Z6580,(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R u113 Z2946 113),Z4000⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z5810,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2148,(R Z6836 u94 94),Z2148,Z2148⟩,Z3122,Z4350⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4664 u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1456,(R Z6072 u70 70),Z1456,Z1456⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7349 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3451⟩,⟨⟨(R u76 Z611 76),Z5137,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1817,Z6439,Z1817,Z1817⟩,⟨(R u49 Z2713 49),Z7765,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3741⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5577 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2027 u104 104),Z6655,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z2990,Z4048⟩,⟨⟨Z1268,(R Z5841 u106 106),Z1268,Z1268⟩,⟨Z2238,(R (R Z6917 u70 70) u85 85),Z2238,Z2238⟩,(R u127 Z3166 127),(R Z4406 u112 112)⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z4714 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1519,(R Z6188 u82 82),Z1519,Z1519⟩,⟨(R u113 Z2529 113),(R Z7485 u85 85),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3522⟩,⟨⟨(R u79 Z660 79),(R Z5189 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z6494 u94 94),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z7834,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3832⟩,⟨⟨Z935,(R Z5683 u112 112),Z935,Z935⟩,⟨(R u40 Z2044 40),Z6691,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u63 Z3037 63),(R Z4176 u112 112)⟩,⟨⟨Z1306,(R Z5870 u112 112),Z1306,Z1306⟩,⟨Z2318,(R Z7011 u70 70),Z2318,Z2318⟩,(R u63 Z3235 63),Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4494,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u74 Z1330 74),Z5907,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2329,(R Z7033 u70 70),Z2329,Z2329⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z343 79),Z4726,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),(R Z7587 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3540⟩,⟨⟨Z695,(R Z5227 u84 84),Z695,Z695⟩,⟨Z1873,(R Z6514 u94 94),Z1873,Z1873⟩,⟨(R u118 Z2800 118),Z7847,(R u118 Z2800 118),(R u118 Z2800 118)⟩,Z3859⟩,⟨⟨(R Z965 u84 84),(R Z5704 u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z6708,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,(R u127 Z3056 127),(R Z4194 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1390,Z5991,Z1390,Z1390⟩,⟨Z2355,(R Z7235 u82 82),Z2355,Z2355⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z447 65),(R Z4822 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6256,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z7654,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3615⟩,⟨⟨(R u79 Z744 79),(R Z5282 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1922,Z6552,Z1922,Z1922⟩,(R u118 (R u88 Z2889 88) 118),Z3883⟩,⟨⟨(R Z1044 u22 22),Z5793,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2131 u106 106),Z6813,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3108,(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4634 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u76 Z1423 76),(R (R Z6034 u70 70) u82 82),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2384,(R Z7299 u85 85),Z2384,Z2384⟩,Z3317⟩,⟨⟨(R u79 Z556 79),Z4889,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1773 36),(R Z6340 u85 85),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2647,Z7740,Z2647,Z2647⟩,Z3701⟩,⟨⟨(R u15 Z766 15),Z5509,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u118 Z1967 118),Z6591,(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R u113 Z2956 113),Z4016⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z5818 u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2212,Z6847,Z2212,Z2212⟩,(R u63 Z3127 63),Z4360⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4678 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1496 u94 94),(R Z6087 u70 70),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u40 Z2465 40),Z7358,(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3465⟩,⟨⟨(R u15 Z621 15),(R Z5161 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z6456,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7782,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3762⟩,⟨⟨Z878,Z5599,Z878,Z878⟩,⟨(R u40 Z2033 40),Z6664,(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z3004,Z4138⟩,⟨⟨Z1287,(R (R Z5848 u106 106) u112 112),Z1287,Z1287⟩,⟨(R u36 Z2247 36),(R Z6924 u70 70),(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R Z3198 u54 54),Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4502,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1344,Z5935,Z1344,Z1344⟩,⟨Z2342,(R (R Z7177 u82 82) u94 94),Z2342,Z2342⟩,(R u127 Z3251 127)⟩,⟨⟨(R u40 Z366 40),Z4757,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6216 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),Z7602,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3559⟩,⟨⟨(R u74 Z710 74),(R Z5235 u84 84),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1894,(R Z6522 u94 94),Z1894,Z1894⟩,(R u63 Z2826 63),Z3864⟩,⟨⟨Z972,Z5729,Z972,Z972⟩,⟨Z2086,(R (R Z6753 u82 82) u94 94),Z2086,Z2086⟩,(R u127 Z3063 127),(R Z4210 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4600,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1395,Z5996,Z1395,Z1395⟩,⟨Z2359,(R (R Z7244 u82 82) u94 94),Z2359,Z2359⟩,(R u63 Z3270 63)⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4858,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6279,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z7679,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3619⟩,⟨⟨(R u79 Z748 79),(R Z5289 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1926 40),Z6559,(R u40 Z1926 40),(R u40 Z1926 40)⟩,(R u118 (R u88 Z2900 88) 118),Z3978⟩,⟨⟨Z1141,(R Z5801 u106 106),Z1141,Z1141⟩,⟨Z2137,Z6820,Z2137,Z2137⟩,Z3113,Z4322⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4648,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1433,(R Z6056 u70 70),Z1433,Z1433⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7332 u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3325⟩,⟨⟨(R u76 (R u74 Z595 74) 76),(R Z4899 u112 112),(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨Z1791,(R Z6408 u94 94),Z1791,Z1791⟩,⟨(R u36 Z2667 36),Z7747,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3718⟩,⟨⟨(R u79 Z786 79),(R Z5538 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1989,Z6610,Z1989,Z1989⟩,Z2977,Z4030⟩,⟨⟨Z1236,Z5825,Z1236,Z1236⟩,⟨Z2219,Z6855,Z2219,Z2219⟩,(R u127 Z3152 127),Z4370⟩⟩,⟨⟨⟨Z262,(R Z4694 u112 112),Z262,Z262⟩,⟨Z1504,(R Z6092 u70 70),Z1504,Z1504⟩,⟨(R u49 Z2514 49),Z7389,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3493⟩,⟨⟨(R u79 Z646 79),(R Z5173 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1828 36),Z6476,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z7790,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3769⟩,⟨⟨Z888,Z5623,Z888,Z888⟩,⟨(R u40 (R u36 Z2037 36) 40),Z6676,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,(R Z3014 u106 106),Z4156⟩,⟨⟨Z1292,(R Z5857 u112 112),Z1292,Z1292⟩,⟨Z2254,(R (R Z6988 u70 70) u94 94),Z2254,Z2254⟩,(R u118 Z3211 118),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4518,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1355,(R Z5964 u82 82),Z1355,Z1355⟩,⟨Z2347,(R Z7184 u82 82),Z2347,Z2347⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z423 1),(R Z4772 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1619,(R Z6232 u82 82),Z1619,Z1619⟩,⟨(R u49 Z2545 49),(R Z7635 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3575⟩,⟨⟨(R u15 Z730 15),(R Z5245 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1900,Z6535,Z1900,Z1900⟩,(R u127 Z2846 127),Z3874⟩,⟨⟨Z979,Z5741,Z979,Z979⟩,⟨Z2093,(R Z6761 u82 82),Z2093,Z2093⟩,Z3087,(R Z4224 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4610,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1401,Z6012,Z1401,Z1401⟩,⟨Z2363,(R Z7252 u82 82),Z2363,Z2363⟩,(R u63 Z3274 63)⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R Z4876 u106 106),(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨(R u36 Z1723 36),Z6284,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2622 113),(R Z7693 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3641⟩,⟨⟨(R u79 Z752 79),(R (R Z5299 u84 84) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1933,Z6568,Z1933,Z1933⟩,(R u49 Z2932 49),Z3990⟩,⟨⟨(R u88 Z1162 88),Z5806,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2142,Z6828,Z2142,Z2142⟩,Z3119,Z4340⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4658 u106 106) u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1447,(R Z6063 u70 70),Z1447,Z1447⟩,⟨Z2401,Z7340,Z2401,Z2401⟩,Z3372⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z5110,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R Z1813 u100 100),Z6430,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),Z7759,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3735⟩,⟨⟨(R u79 Z792 79),Z5563,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2022,Z6620,Z2022,Z2022⟩,Z2984,Z4040⟩,⟨⟨Z1260,(R Z5834 u112 112),Z1260,Z1260⟩,⟨Z2230,(R (R Z6901 u70 70) u82 82),Z2230,Z2230⟩,(R u127 Z3163 127),(R Z4396 u106 106)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4708,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1512,(R (R Z6176 u82 82) u85 85),Z1512,Z1512⟩,⟨(R u113 Z2526 113),(R Z7422 u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3510⟩,⟨⟨(R u79 Z657 79),(R Z5183 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1832 36),Z6484,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u118 Z2790 118),Z7808,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3827⟩,⟨⟨Z923,(R Z5648 u112 112),Z923,Z923⟩,⟨(R u40 (R u36 Z2041 36) 40),Z6686,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,Z3018,Z4170⟩,⟨⟨Z1299,(R Z5864 u112 112),Z1299,Z1299⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z6997 u70 70),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,(R u118 Z3220 118),Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4538 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1369,Z5984,Z1369,Z1369⟩,⟨Z2351,(R (R Z7216 u82 82) u94 94),Z2351,Z2351⟩,(R u127 Z3259 127)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4780 u84 84) u112 112),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1631 u24 24),(R Z6250 u94 94),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z7646,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3595⟩,⟨⟨(R u15 Z737 15),(R Z5265 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1912,Z6546,Z1912,Z1912⟩,Z2855,Z3879⟩,⟨⟨Z986,(R Z5789 u106 106),Z986,Z986⟩,⟨Z2109,Z6769,Z2109,Z2109⟩,Z3094,(R (R Z4238 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1409,Z6019,Z1409,Z1409⟩,⟨Z2367,(R Z7284 u82 82),Z2367,Z2367⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4883 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1763 u106 106),(R Z6312 u85 85),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2633 113),(R Z7729 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3666⟩,⟨⟨(R u79 Z757 79),(R (R Z5308 u84 84) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1942,Z6583,Z1942,Z1942⟩,(R u113 Z2947 113),Z4002⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z5811 u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2150,(R Z6838 u94 94),Z2150,Z2150⟩,Z3123,Z4352⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4668 u106 106),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1470,(R Z6078 u70 70),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7350 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3452⟩,⟨⟨(R u76 Z616 76),(R Z5144 u112 112),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6440,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u49 Z2718 49),Z7767,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5581 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2028 u104 104),Z6656,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z2992,(R Z4122 u84 84)⟩,⟨⟨Z1282,(R (R Z5843 u106 106) u112 112),Z1282,Z1282⟩,⟨Z2240,(R Z6919 u70 70),Z2240,Z2240⟩,Z3175,Z4410⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z4716 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1521 u22 22),(R (R Z6192 u82 82) u94 94),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2530 113),(R Z7567 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3524⟩,⟨⟨Z671,(R Z5211 u84 84),Z671,Z671⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z6495 u94 94),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u118 (R u86 Z2795 86) 118),Z7836,(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩,Z3847⟩,⟨⟨Z941,(R (R Z5689 u106 106) u112 112),Z941,Z941⟩,⟨(R u40 Z2045 40),Z6692,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u127 Z3045 127),Z4178⟩,⟨⟨(R Z1311 u10 10),Z5875,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2319,(R Z7012 u70 70),Z2319,Z2319⟩,(R u63 Z3238 63),Z4478⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18896 ok18896)
