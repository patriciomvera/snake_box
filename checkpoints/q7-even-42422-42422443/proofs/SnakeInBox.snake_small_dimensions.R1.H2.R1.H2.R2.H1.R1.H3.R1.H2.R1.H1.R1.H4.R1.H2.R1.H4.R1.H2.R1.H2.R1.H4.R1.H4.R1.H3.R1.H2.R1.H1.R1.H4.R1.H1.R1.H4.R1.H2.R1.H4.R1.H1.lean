import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s33442 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 97863514685490) (lf 57349)) (node (lf 794657) (lf 10201333784) (lf 794657) (lf 794657)) (node (lf 99739700883462732043010058) (lf 122609640030216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577880275) (lf 4698112008) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476770955) (lf 774708756306296856) (lf 129749620686908) (lf 11476770955)) (node (lf 101166412513444) (lf 9298275991627431346204) (lf 101166412513444) (lf 101166412513444)) (node (lf 1761433) (lf 122606552907812) (lf 1761433) (lf 1761433)) (node (lf 16846250171) (lf 828739301948194828) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 16913031292) (lf 5570453523) (lf 5570453523)) (node (lf 1369155862324903952) (lf 11543347244) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 1990885) (lf 14965850172) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 828743699994705940) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361547) (lf 131951059927056) (lf 10537361547) (lf 10537361547)) (node (lf 101717107875993) (lf 981897974504865868) (lf 101717107875993) (lf 101717107875993)) (node (lf 15772246187) (lf 1099008059235991647) (lf 15772246187) (lf 15772246187)) (node (lf 3522871) (lf 990882084149559332) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3285391) (lf 8707809056576439468082) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 6862945485923151052828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59929625468997) (lf 801717705861644300) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712114419) (lf 1098989367538040840) (lf 16712114419) (lf 16712114419))) (node (node (lf 81000833945388945089052676) (lf 1116999920441557020) (lf 134148204068932) (lf 81000833945388945089052676)) (node (lf 8633913990596238000266) (lf 8855256902879259574312) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 138003407855819) (lf 1004403883113906214) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 909804095509397516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1243008891927830546) (lf 9297843639466133225488) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 12416606357) (lf 963864884700430380) (lf 12416606357) (lf 12416606357)) (node (lf 7047258149) (lf 122609640030276) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 1062930883168206868) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 702645109854011416) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260109979) (lf 1135039055815114828) (lf 138001260109979) (lf 138001260109979)) (node (lf 139104127639725) (lf 81367887151112) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195205) (lf 828753594928267302) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 101162049634360) (lf 4630814725)) (node (lf 15503532199) (lf 100066027552796) (lf 15503532199) (lf 15503532199)) (node (lf 1974479) (lf 76972794044428) (lf 1974479) (lf 1974479)) (node (lf 16712130743) (lf 8707529812508821061644) (lf 16712130743) (lf 16712130743))) (node (node (lf 774704907278172292) (lf 963877534184423468) (lf 9003074078436385194076) (lf 774704907278172292)) (node (lf 7315234829) (lf 927833888658145320) (lf 7315234829) (lf 7315234829)) (node (lf 53332555702301) (lf 1062942977796333610) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056863) (lf 1062926485121990668) (lf 1056863) (lf 1056863))) (node (node (lf 5838659603) (lf 9150341744470226436112) (lf 5838659603) (lf 5838659603)) (node (lf 31339772796967) (lf 100062001201206) (lf 31339772796967) (lf 31339772796967)) (node (lf 7449927751) (lf 129749620613190) (lf 7449927751) (lf 7449927751)) (node (lf 3522845) (lf 747687702660694052) (lf 3522845) (lf 3522845))) (node (node (lf 990879889489084564) (lf 774702703892070424) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723570745373) (lf 16643981408) (lf 68723570745373) (lf 68723570745373)) (node (lf 13503521126143666995278) (lf 90166933094408) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3391821) (lf 909818391173873702) (lf 3391821) (lf 3391821)))) (node (node (node (lf 22541129293831) (lf 774708755769425936) (lf 6979878972) (lf 22541129293831)) (node (lf 7046766631) (lf 1134992876326453276) (lf 7046766631) (lf 7046766631)) (node (lf 1089990970954113218) (lf 909808494965243924) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 17249018101) (lf 6567806579146423091212) (lf 17249018101) (lf 17249018101))) (node (node (lf 1140973577) (lf 1116999922454822970) (lf 1140973577) (lf 1140973577)) (node (lf 16040419495) (lf 819749695282135084) (lf 16040419495) (lf 16040419495)) (node (lf 1827035) (lf 101161445654584) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 765693305211404308) (lf 2023647) (lf 2023647))) (node (node (lf 10330428900450345598996) (lf 837748700628860944) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 828762948696850582) (lf 102261024456762) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1925227) (lf 115455701016658) (lf 1925227) (lf 1925227)) (node (lf 3309863) (lf 828752495953510436) (lf 3309863) (lf 3309863))) (node (node (lf 1269903) (lf 837753100017549336) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 76972189384712) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577380161132323242088) (lf 97860561813512) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490139) (lf 1098971775351881770) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155655) (lf 3228009) (lf 909824986230325298) (lf 155655)) (node (lf 88521156264080) (lf 9150548914451132366872) (lf 88521156264080) (lf 88521156264080)) (node (lf 129207314800843) (lf 14966128648) (lf 129207314800843) (lf 129207314800843)) (node (lf 16309182643) (lf 129749620326408) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476885643) (lf 107212584878104) (lf 120952453644356) (lf 11476885643)) (node (lf 1400875) (lf 7600833269868454576168) (lf 1400875) (lf 1400875)) (node (lf 1794139) (lf 1004413778584485924) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 828739304229896204) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013707411) (lf 131954482479200) (lf 12013707411) (lf 12013707411)) (node (lf 11289920815357025861650) (lf 1116987273641558060) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990887) (lf 120952655151164) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 81368424349716) (lf 3195139) (lf 3195139))) (node (node (lf 14698111123) (lf 981863890047156240) (lf 14698111123) (lf 14698111123)) (node (lf 16711622809) (lf 786508) (lf 16711622809) (lf 16711622809)) (node (lf 68727060930637) (lf 747674506507681800) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506491) (lf 909817289648947236) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3178869) (lf 1062947375842918450) (lf 1597579)) (node (lf 95119098552453) (lf 756690505747988508) (lf 95119098552453) (lf 95119098552453)) (node (lf 12249124496039062568972) (lf 76972189777932) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16712114405) (lf 1098999263142838280) (lf 16712114405) (lf 16712114405))) (node (node (lf 81000834017453136398098436) (lf 107213658619944) (lf 1098989367538040902) (lf 81000834017453136398098436)) (node (lf 3020251149) (lf 102265856147496) (lf 3020251149) (lf 3020251149)) (node (lf 8191345281055680184474) (lf 122606687141926) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 1062926485121695756) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86321931657363) (lf 85771570872336) (lf 86321931657363) (lf 86321931657363)) (node (lf 16443138197) (lf 981879283209945132) (lf 16443138197) (lf 16443138197)) (node (lf 7852564549) (lf 14966128708) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 1098959680724058132) (lf 3326221) (lf 3326221))) (node (node (lf 85837127537679366701088780) (lf 9150287705672744402968) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 137451504287898) (lf 131955220676686) (lf 137451504287898) (lf 137451504287898)) (node (lf 139104127590573) (lf 81370839941128) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342661) (lf 8707691956389057855526) (lf 3342661) (lf 3342661)))) (node (node (node (lf 90169886736517) (lf 3416479) (lf 101162049650744) (lf 90169886736517)) (node (lf 12282290311) (lf 102265050841116) (lf 12282290311) (lf 12282290311)) (node (lf 1728595) (lf 1098955282677751820) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 738667309266403340) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723147) (lf 1080971124496269356) (lf 5301723147) (lf 5301723147)) (node (lf 59927477723149) (lf 131952670539816) (lf 59927477723149) (lf 59927477723149)) (node (lf 12839492374438441861148) (lf 1004403883919212594) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974959) (lf 6789140490831622602772) (lf 974959) (lf 974959))) (node (node (lf 12282175639) (lf 774698305845559312) (lf 12282175639) (lf 12282175639)) (node (lf 11437512781245968695318) (lf 117659958689846) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 135255904018598) (lf 945866978798223434) (lf 135255904018598) (lf 135255904018598)) (node (lf 3490079) (lf 8707610890496253411364) (lf 3490079) (lf 3490079))) (node (node (lf 270351) (lf 8855211858086892765208) (lf 270351) (lf 270351)) (node (lf 1056829) (lf 138555109113976) (lf 1056829) (lf 1056829)) (node (lf 16040943823) (lf 91263491948552) (lf 16040943823) (lf 16040943823)) (node (lf 3539279) (lf 801734199140040746) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9740061023700435124228) (lf 13087408144) (lf 6979895356) (lf 9740061023700435124228)) (node (lf 3825541157) (lf 10469769244) (lf 3825541157) (lf 3825541157)) (node (lf 8929206034056095482002) (lf 990873288258060308) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 8117333081340843999244) (lf 2056315) (lf 2056315))) (node (node (lf 10035172900632860393480) (lf 136347495530563) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 15973302438) (lf 8043600165833586163756) (lf 15973302438) (lf 15973302438)) (node (lf 12987084341976450695200) (lf 909828286174543928) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 8707628896098669903892) (lf 8658067577) (lf 8658067577))) (node (node (lf 12416393367) (lf 9664299024) (lf 12416393367) (lf 12416393367)) (node (lf 1107986125593821334) (lf 927843784262795322) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7449960523) (lf 1098993765584724050) (lf 7449960523) (lf 7449960523)) (node (lf 3244331) (lf 828752498369429540) (lf 3244331) (lf 3244331))) (node (node (lf 1826959) (lf 927825091357147160) (lf 1826959) (lf 1826959)) (node (lf 12027664488512300269574) (lf 90166329114632) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1990771) (lf 990889780730806280) (lf 1990771) (lf 1990771)) (node (lf 3277149) (lf 93465468239914) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 1062947375842623538) (lf 77978150488493595035746308)) (node (lf 417827) (lf 1080947480969609240) (lf 417827) (lf 417827)) (node (lf 1053962173196812426) (lf 134155384815624) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727597867109) (lf 120952453627912) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1155085) (lf 1116999920173121560) (lf 990902974870536260) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 774711501327269928) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 104576584825608357357961242) (lf 1004423674189283364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558109) (lf 76970512056332) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12013756563) (lf 6198790635077291409424) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 927836087681400876) (lf 12550824083) (lf 12550824083)) (node (lf 1990851) (lf 129757338239036) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 990873288056471572) (lf 3293443) (lf 3293443))) (node (node (lf 8043618171440365453450) (lf 1116971880478933008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 67624059232307) (lf 117654187327564) (lf 67624059232307) (lf 67624059232307)) (node (lf 68726792233005) (lf 76970377445384) (lf 68726792233005) (lf 68726792233005)) (node (lf 3350935) (lf 8117477209723059650596) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3309941) (lf 909828284765143096) (lf 1409359877)) (node (lf 11611185285) (lf 6715389547731715719196) (lf 11611185285) (lf 11611185285)) (node (lf 61028197556295) (lf 76972189859852) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147479) (lf 6272559594774731063308) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321394720901) (lf 1080971124227833896) (lf 945866979402203210) (lf 86321394720901)) (node (lf 33538124898317) (lf 9297996775047603634216) (lf 33538124898317) (lf 33538124898317)) (node (lf 1810525) (lf 1099000915765919782) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 1062926485121712140) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537345173) (lf 9297861653864642740240) (lf 10537345173) (lf 10537345173)) (node (lf 16443023509) (lf 9150666019036560490540) (lf 16443023509) (lf 16443023509)) (node (lf 15906676901) (lf 134155384815684) (lf 15906676901) (lf 15906676901)) (node (lf 3277077) (lf 9002920916466635718676) (lf 3277077) (lf 3277077))) (node (node (lf 121506572230805) (lf 756688305382555672) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094124061) (lf 9298276019115222040654) (lf 4094124061) (lf 4094124061)) (node (lf 1135039063399415980) (lf 765702099425329160) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3260743) (lf 91266444918822) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 8707773031077955321912) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 9297996768450533867548) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12470404365078690807826) (lf 1004400583371014164) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528440393833) (lf 738667311682322444) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1187983) (lf 1116999921515298860) (lf 1187983) (lf 1187983)) (node (lf 130303739076749) (lf 9298122875837170237480) (lf 130303739076749) (lf 130303739076749)) (node (lf 138553297944732) (lf 909824987639660594) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 8707601874500905631764) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 774698307187736592) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957911) (lf 138550679928886) (lf 101717107957911) (lf 101717107957911)) (node (lf 66528037642341) (lf 111057654505546) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 765702101304426532) (lf 3227941) (lf 3227941))) (node (node (lf 188431) (lf 819738700165857304) (lf 188431) (lf 188431)) (node (lf 581699) (lf 1080983764853325914) (lf 581699) (lf 581699)) (node (lf 1958095) (lf 1062940778772611080) (lf 1958095) (lf 1958095)) (node (lf 3342675) (lf 828755794488393770) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1138699) (lf 1080953530431176720) (lf 111057654333500) (lf 1138699)) (node (lf 57728185999397) (lf 963856088607408156) (lf 57728185999397) (lf 57728185999397)) (node (lf 12618104422856248672326) (lf 1062930883168428052) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255135803) (lf 6789203536828359393292) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 113256140750915) (lf 1204243) (lf 1204243)) (node (lf 368681) (lf 9297978762848117375020) (lf 368681) (lf 368681)) (node (lf 876645) (lf 1004423675531460664) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 7453286327881157722132) (lf 8658034801) (lf 8658034801))) (node (node (lf 12416458905) (lf 1116971880478769168) (lf 12416458905) (lf 12416458905)) (node (lf 8120639543) (lf 138550948364346) (lf 8120639543) (lf 8120639543)) (node (lf 109412288176133265261412394) (lf 1062970465587028060) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3162419) (lf 90164651589668) (lf 3162419) (lf 3162419))) (node (node (lf 2214830097) (lf 83569326784536) (lf 2214830097) (lf 2214830097)) (node (lf 50033081294923) (lf 6375833608) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679219) (lf 101159096745992) (lf 7852679219) (lf 7852679219)) (node (lf 3408225) (lf 9003001993354556440618) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3260781) (lf 909824988243640370) (lf 1335429)) (node (lf 1466531) (lf 9298239960631389061144) (lf 1466531) (lf 1466531)) (node (lf 42336231399437) (lf 1004392886252634124) (lf 42336231399437) (lf 42336231399437)) (node (lf 1675405039932162148) (lf 120952453644296) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 42333143965709) (lf 13087506460) (lf 115455700910148) (lf 42333143965709)) (node (lf 102815948431499) (lf 6863008542915004121128) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510733439131) (lf 1062972118612672548) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 76972793757708) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1220629) (lf 684626313297985552) (lf 1220629) (lf 1220629)) (node (lf 133602945163411) (lf 11543511084) (lf 133602945163411) (lf 133602945163411)) (node (lf 1876069) (lf 14965850180) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 81368558632980) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 9298275985030361579536) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104750433446281242) (lf 131948912312396) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 110016824868412175078228012) (lf 1062926485121237000) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3506497) (lf 990882084955062308) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 1098979471933276216) (lf 2483134469)) (node (lf 10847144904496058220550) (lf 8855211860285916020764) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12322920488879339913230) (lf 945832893937762316) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986667575) (lf 666609715228344332) (lf 7986667575) (lf 7986667575))) (node (node (lf 6346382602072256233604) (lf 819749701120606252) (lf 1098989367538286666) (lf 6346382602072256233604)) (node (lf 3020201997) (lf 1080956277062467624) (lf 3020201997) (lf 3020201997)) (node (lf 68725718605901) (lf 122606955577386) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606975708) (lf 8707773006888699510796) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237015) (lf 756683907336044560) (lf 1237015) (lf 1237015)) (node (lf 1098979476094877844) (lf 102266795671606) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 7449944167) (lf 122609640030278) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 1098959680724336660) (lf 3424537) (lf 3424537))) (node (node (lf 121506840682637) (lf 9150341748868272947224) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860061) (lf 14630518874) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584211051) (lf 90164651393032) (lf 7584211051) (lf 7584211051)) (node (lf 3244363) (lf 909818389160558630) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 1098979471933636664) (lf 11208351879)) (node (lf 22542605918217) (lf 981870486714155036) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605361377491) (lf 81370236354580) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259417144) (lf 747674508521160716) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892706439) (lf 1080971125167358006) (lf 13892706439) (lf 13892706439)) (node (lf 129753983303820) (lf 9150666016837537234984) (lf 129753983303820) (lf 129753983303820)) (node (lf 794719) (lf 1062947375842844722) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 9002758786880050085908) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 819734302119346192) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 1080963973644025910) (lf 100617327796375) (lf 100617327796375)) (node (lf 13282160193960349040680) (lf 1098989367538212938) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162407) (lf 9002776810074652622884) (lf 3162407) (lf 3162407))) (node (node (lf 1319063) (lf 9150404799263056248856) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 1117024657037197408) (lf 1728707) (lf 1728707)) (node (lf 7584211049) (lf 93463052107784) (lf 7584211049) (lf 7584211049)) (node (lf 3359067) (lf 909820588183748650) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2885902347) (lf 1135014318145765392) (lf 1062964968028782652) (lf 2885902347)) (node (lf 7046766601) (lf 1116978477548699676) (lf 7046766601) (lf 7046766601)) (node (lf 14430134423) (lf 1004400584444756004) (lf 14430134423) (lf 14430134423)) (node (lf 16980598971) (lf 8707664920497642422284) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422740499) (lf 1335392) (lf 3422740499) (lf 3422740499)) (node (lf 7583670289) (lf 837764095133827116) (lf 7583670289) (lf 7583670289)) (node (lf 942187) (lf 1099000916973879352) (lf 942187) (lf 942187)) (node (lf 1056881) (lf 8707664924895688933396) (lf 1056881) (lf 1056881))) (node (node (lf 6107144219) (lf 9150512881256066826256) (lf 6107144219) (lf 6107144219)) (node (lf 8120639513) (lf 1135009369001033786) (lf 8120639513) (lf 8120639513)) (node (lf 15906726059) (lf 129749620686943) (lf 15906726059) (lf 15906726059)) (node (lf 3326259) (lf 1062939679261163556) (lf 3326259) (lf 3326259))) (node (node (lf 270361) (lf 113259898847256) (lf 270361) (lf 270361)) (node (lf 58829979639883) (lf 6375915528) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577896691) (lf 990893079265738760) (lf 16577896691) (lf 16577896691)) (node (lf 3514795) (lf 9002839868166017318962) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 1062947375842558002) (lf 90117)) (node (lf 10805813401) (lf 131951596797976) (lf 10805813401) (lf 10805813401)) (node (lf 99740291179273090748661770) (lf 120952655151112) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880243) (lf 111055640952840) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624254603) (lf 774702703288090648) (lf 134148204068924) (lf 13624254603)) (node (lf 11342758052) (lf 6715389554328785485864) (lf 11342758052) (lf 11342758052)) (node (lf 16711868569) (lf 90166329393188) (lf 16711868569) (lf 16711868569)) (node (lf 16846119099) (lf 7453313345080875483148) (lf 16846119099) (lf 16846119099))) (node (node (lf 82814444134824463330082835) (lf 1080981571400237142) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 981879282807177260) (lf 1466419) (lf 1466419)) (node (lf 1876163) (lf 111057050353724) (lf 1876163) (lf 1876163)) (node (lf 141304157634800) (lf 828743702276407316) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 12550643867) (lf 136349106503696) (lf 12550643867) (lf 12550643867)) (node (lf 136901614297257) (lf 113256140750924) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224444023324234301610) (lf 1099008066416705644) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359035) (lf 90166933356580) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3408241) (lf 990889781536456754) (lf 1597575)) (node (lf 10773348921001831055364) (lf 756690504405811228) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132458639373) (lf 1004400582834143244) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980549875) (lf 115455700910088) (lf 16980549875) (lf 16980549875))) (node (node (lf 81000834017446539126980612) (lf 774711505823563816) (lf 1099008059235991620) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 9150404808059149271080) (lf 1417261) (lf 1417261)) (node (lf 120410684874907) (lf 122606687060006) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 945832893065232396) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1243006692703223812) (lf 6198808649475800924176) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16443187379) (lf 8855401020266358947884) (lf 16443187379) (lf 16443187379)) (node (lf 7852630117) (lf 120952655151172) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 1098959680724041748) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569877) (lf 8043483061248158040088) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260044443) (lf 1135043453861691468) (lf 138001260044443) (lf 138001260044443)) (node (lf 139104396091621) (lf 81368424022024) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227973) (lf 828753595465138214) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 1062950674377506872) (lf 10000375941)) (node (lf 100616656707719) (lf 8855256896282189807644) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695889) (lf 122604942589964) (lf 1695889) (lf 1695889)) (node (lf 16577880279) (lf 9002677717688710758412) (lf 16577880279) (lf 16577880279))) (node (node (lf 774704907479523460) (lf 981891932693938220) (lf 1099008059235991656) (lf 774704907479523460)) (node (lf 33538124849165) (lf 117659019165736) (lf 33538124849165) (lf 33538124849165)) (node (lf 68725987057693) (lf 1062972119015325738) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 1098955282677825548) (lf 1007735) (lf 1007735))) (node (node (lf 5838921751) (lf 9297915697060171284496) (lf 5838921751) (lf 5838921751)) (node (lf 31339772796951) (lf 1080963973643862070) (lf 31339772796951) (lf 31339772796951)) (node (lf 6912794663) (lf 129757338239046) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 747687702794911780) (lf 3359007) (lf 3359007))) (node (node (lf 990879889489084556) (lf 7600833261072361553944) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11658900734477227884572) (lf 16912449632) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16175194347) (lf 1062939679260966920) (lf 16175194347) (lf 16175194347)) (node (lf 3359055) (lf 1062940778773151782) (lf 3359055) (lf 3359055)))) (node (node (node (lf 22541666164741) (lf 774698305241579536) (lf 129749620391996) (lf 22541666164741)) (node (lf 31338833174537) (lf 7896134290838605381660) (lf 31338833174537) (lf 31338833174537)) (node (lf 981902380672499858) (lf 1004413777510744084) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712114361) (lf 6789167508031340363788) (lf 16712114361) (lf 16712114361))) (node (node (lf 18143082815497) (lf 622627) (lf 18143082815497) (lf 18143082815497)) (node (lf 16040419471) (lf 7600878308063751618604) (lf 16040419471) (lf 16040419471)) (node (lf 1827031) (lf 122607895085112) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 7453250299084138692628) (lf 1958111) (lf 1958111))) (node (node (lf 10330428900450345598984) (lf 102264245534736) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1107986675685277862) (lf 1080966172667117626) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7449976939) (lf 122609640210514) (lf 7449976939) (lf 7449976939)) (node (lf 3326247) (lf 7453313358275015016484) (lf 3326247) (lf 3326247))) (node (node (lf 1826971) (lf 8855274908481676066840) (lf 1826971) (lf 1826971)) (node (lf 11953940561512599404548) (lf 122604941836296) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175194349) (lf 97861098684424) (lf 16175194349) (lf 16175194349)) (node (lf 3539291) (lf 909820588183814186) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155659) (lf 3260777) (lf 945853783786160178) (lf 155659)) (node (lf 303139) (lf 981868288093667352) (lf 303139) (lf 303139)) (node (lf 1053962173398212802) (lf 129749620613128) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224480056519836713138) (lf 134148203708424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624369291) (lf 13087473688) (lf 6979895364) (lf 13624369291)) (node (lf 10994520700901422022666) (lf 94569274638376) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 51133398278219) (lf 945846088077295652) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084829) (lf 8707691942095406694412) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14161191059) (lf 136352529055840) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 1135001672419475500) (lf 12550856883) (lf 12550856883)) (node (lf 1892547) (lf 122610311200828) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 81368558567444) (lf 3219847) (lf 3219847))) (node (node (lf 12550627467) (lf 9150566924451595370512) (lf 12550627467) (lf 12550627467)) (node (lf 1116994424628641944) (lf 16107044940) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 68727060930605) (lf 801717702841434120) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522875) (lf 990882084149575716) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3195253) (lf 1098976173398753330) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 8855193845887406506012) (lf 125905692598437) (lf 125905692598437)) (node (lf 12249124504285601153036) (lf 122604942229516) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16980549861) (lf 129749620686856) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321394720907) (lf 11274616867) (lf 120953259130950) (lf 86321394720907)) (node (lf 7315234859) (lf 837761896110571560) (lf 7315234859) (lf 7315234859)) (node (lf 9224371956933029675162) (lf 1004413778718703654) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 1098955282677530636) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10268876947) (lf 702640713149677584) (lf 10268876947) (lf 10268876947)) (node (lf 12416491669) (lf 1080958476085887020) (lf 12416491669) (lf 12416491669)) (node (lf 7852564517) (lf 129749620613188) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 8117477200926966628372) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280084) (lf 9297861658262689251352) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 137451504222362) (lf 963883576398102606) (lf 137451504222362) (lf 137451504222362)) (node (lf 1135039063399416036) (lf 1062930883167813640) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162439) (lf 9002839861568947552294) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1062950674377523256) (lf 1105927)) (node (lf 15503646887) (lf 837755299040804892) (lf 15503646887) (lf 15503646887)) (node (lf 50033618214931) (lf 1099000914021089292) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 738667309400621068) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301723143) (lf 1116987273641295907) (lf 5301723143) (lf 5301723143)) (node (lf 95119232770189) (lf 136350717116456) (lf 95119232770189) (lf 95119232770189)) (node (lf 139103053766813) (lf 97862910771250) (lf 139103053766813) (lf 139103053766813)) (node (lf 974943) (lf 738671706776043540) (lf 974943) (lf 974943))) (node (node (lf 14429659287) (lf 7600833256674315042832) (lf 14429659287) (lf 14429659287)) (node (lf 11437512781245968597014) (lf 12214599734) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 66528037642343) (lf 1004418179181199434) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 6789167521225479897124) (lf 3522847) (lf 3522847))) (node (node (lf 778273) (lf 9150359763266782461976) (lf 778273) (lf 778273)) (node (lf 466977) (lf 981902372954128470) (lf 466977) (lf 466977)) (node (lf 1958123) (lf 91264028819464) (lf 1958123) (lf 1958123)) (node (lf 3162451) (lf 8707664936990316838954) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740061028098481635332) (lf 963877532305375248) (lf 129749620408380) (lf 9740061028098481635332)) (node (lf 2751766537) (lf 131951865233436) (lf 2751766537) (lf 2751766537)) (node (lf 1761367) (lf 1004423673115541524) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 765688909446594572) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956877) (lf 136352529055820) (lf 9731956877) (lf 9731956877)) (node (lf 15973302414) (lf 819749696624312364) (lf 15973302414) (lf 15973302414)) (node (lf 12987084341976450695200) (lf 1004413779926663224) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 9002776801278559600660) (lf 8658067569) (lf 8658067569))) (node (node (lf 101715631349909) (lf 981863889644388368) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515577) (lf 12483035194) (lf 1515577) (lf 1515577)) (node (lf 7449960491) (lf 1099000918718709842) (lf 7449960491) (lf 7449960491)) (node (lf 3326251) (lf 8707691955289546227748) (lf 3326251) (lf 3326251))) (node (node (lf 999887088542466190) (lf 10201169944) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12027736546106338197510) (lf 122606552645640) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986913395) (lf 97863514603528) (lf 7986913395) (lf 7986913395)) (node (lf 3342685) (lf 1062942977796112426) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1098976173398458418) (lf 1106053)) (node (lf 1351843) (lf 1116976278525444120) (lf 1351843) (lf 1351843)) (node (lf 8634058124478159274122) (lf 666609717040283660) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250681444) (lf 6979878920) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 42332338626571) (lf 878294296783290396) (lf 111057654333508) (lf 42332338626571)) (node (lf 12550774955) (lf 8855211866882985787432) (lf 12550774955) (lf 12550774955)) (node (lf 104576584825608357357895706) (lf 90166933577764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558077) (lf 909804095509331980) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14161240211) (lf 6346364587667236257808) (lf 14161240211) (lf 14161240211)) (node (lf 16308986035) (lf 9150512896649229615148) (lf 16308986035) (lf 16308986035)) (node (lf 1990819) (lf 134148203995196) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 81370840268820) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 1134986279256850448) (lf 1286173) (lf 1286173)) (node (lf 67623924949035) (lf 119853210615884) (lf 67623924949035) (lf 67623924949035)) (node (lf 110016824881924623630630956) (lf 909804095508938760) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3375425) (lf 909817291662245924) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3342709) (lf 945857082320977976) (lf 2483101701)) (node (lf 15369347237) (lf 774704902915325980) (lf 15369347237) (lf 15369347237)) (node (lf 43435743043599) (lf 122604942311436) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147447) (lf 6567707499954620760076) (lf 8121147447) (lf 8121147447))) (node (node (lf 95117487743109) (lf 1116999921246863400) (lf 990902975675990090) (lf 95117487743109)) (node (lf 59927477723179) (lf 11274911784) (lf 59927477723179) (lf 59927477723179)) (node (lf 53332555817037) (lf 122606955495466) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104664527069) (lf 1098955282677547020) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10268876933) (lf 6346436645261274316816) (lf 10268876933) (lf 10268876933)) (node (lf 101167016476820) (lf 9298239971626505338924) (lf 101167016476820) (lf 101167016476820)) (node (lf 16443547813) (lf 111057050353734) (lf 16443547813) (lf 16443547813)) (node (lf 3293461) (lf 990873288862040084) (lf 3293461) (lf 3293461))) (node (node (lf 121506572230797) (lf 92369177608216) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107771) (lf 119861129461846) (lf 8389107771) (lf 8389107771)) (node (lf 1135037413930598572) (lf 828752495148040200) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3293511) (lf 1062940778772791334) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617368583) (lf 3408255) (lf 990893080071340088) (lf 2617368583)) (node (lf 1384489) (lf 927827290380402716) (lf 1384489) (lf 1384489)) (node (lf 12470512451469747699730) (lf 1004403881905946644) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 70926621122665) (lf 8707601870102859120652) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1171595) (lf 1135001672419401772) (lf 1171595) (lf 1171595)) (node (lf 95119165653132) (lf 1080956277062631464) (lf 95119165653132) (lf 95119165653132)) (node (lf 138553297944732) (lf 1004413779524010034) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105591) (lf 9002749779680795328532) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 8855211853688846254096) (lf 14429642887) (lf 14429642887)) (node (lf 135802102669491) (lf 8855401025763917086774) (lf 135802102669491) (lf 135802102669491)) (node (lf 66528037642281) (lf 122609103339594) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 8117333094534983532580) (lf 3260709) (lf 3260709))) (node (node (lf 778263) (lf 100065759117336) (lf 778263) (lf 778263)) (node (lf 614467) (lf 1135026961187078234) (lf 614467) (lf 614467)) (node (lf 1974385) (lf 1098969576328445960) (lf 1974385) (lf 1974385)) (node (lf 3359063) (lf 8707691958588081111082) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2885787659) (lf 1080971122617221136) (lf 1062960569982206012) (lf 2885787659)) (node (lf 57727112224777) (lf 981870487116922908) (lf 57727112224777) (lf 57727112224777)) (node (lf 12618104422856248672278) (lf 1062972117538930708) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 801717703512834060) (lf 16980599027) (lf 16980599027))) (node (node (lf 1812111379) (lf 1117005970372755534) (lf 1812111379) (lf 1812111379)) (node (lf 7583670313) (lf 837764093791649836) (lf 7583670313) (lf 7583670313)) (node (lf 942181) (lf 101162049855544) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 7748434233061047418900) (lf 8658034785) (lf 8658034785))) (node (node (lf 828750302635278484) (lf 1134986279256686608) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524279136281) (lf 981886979791339578) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040960235) (lf 1062972122370768988) (lf 16040960235) (lf 16040960235)) (node (lf 3227955) (lf 909817289648865316) (lf 3227955) (lf 3227955))) (node (node (lf 270365) (lf 1080947480969445400) (lf 270365) (lf 270365)) (node (lf 58829174317131) (lf 14965768200) (lf 58829174317131) (lf 58829174317131)) (node (lf 8255332435) (lf 101159633616904) (lf 8255332435) (lf 8255332435)) (node (lf 3440993) (lf 1062942977796407338) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 8707773027779420438578) (lf 1597573)) (node (lf 1351717) (lf 9298275989428408090648) (lf 1351717) (lf 1351717)) (node (lf 59929625469003) (lf 747674510333100044) (lf 59929625469003) (lf 59929625469003)) (node (lf 1675407238955417700) (lf 990902974870536200) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 42334217707533) (lf 963877533110681628) (lf 120953259130948) (lf 42334217707533)) (node (lf 12550758539) (lf 819747496258879528) (lf 12550758539) (lf 12550758539)) (node (lf 138003542139083) (lf 1098968476817285156) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 1062926485121630220) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944596496403) (lf 684626314640162832) (lf 15944596496403) (lf 15944596496403)) (node (lf 133603213598867) (lf 131952938975276) (lf 133603213598867) (lf 133603213598867)) (node (lf 7315726437) (lf 111057050353732) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 909808493555908628) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477269) (lf 6346382606463792283672) (lf 33537319477269) (lf 33537319477269)) (node (lf 11585104750433446215706) (lf 136347495694412) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 110016824881924623227781164) (lf 1098955282677071880) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3522881) (lf 8707854084876131860516) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 101159767932984) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 9150359765465805717532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714443) (lf 1004418175020449804) (lf 16040714443) (lf 16040714443)) (node (lf 16712130803) (lf 7453151215494289850380) (lf 16712130803) (lf 16712130803))) (node (node (lf 702640716170477700) (lf 819749694678155308) (lf 9003074068540780544074) (lf 702640716170477700)) (node (lf 7315234853) (lf 1116985074618302504) (lf 7315234853) (lf 7315234853)) (node (lf 51133398229021) (lf 909820589593149482) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606910172) (lf 9002920912068589207564) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3691192343) (lf 92368640737296) (lf 3691192343) (lf 3691192343)) (node (lf 134152365310100) (lf 8855274924974350483510) (lf 134152365310100) (lf 134152365310100)) (node (lf 7986815079) (lf 120952655151174) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 9003074038853966594068) (lf 3490073) (lf 3490073))) (node (node (lf 121506572181645) (lf 9297915701458217795608) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094009373) (lf 131956025983066) (lf 4094009373) (lf 4094009373)) (node (lf 7584211047) (lf 909817289648668680) (lf 7584211047) (lf 7584211047)) (node (lf 3260747) (lf 909818389160575014) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208417415) (lf 878285499884830736) (lf 4698177596) (lf 11208417415)) (node (lf 57727112241189) (lf 85768350040092) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410953375891) (lf 122605479165972) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710125199416) (lf 8117315066942334484492) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1695887) (lf 1116999922186387510) (lf 1695887) (lf 1695887)) (node (lf 1062944631225090188) (lf 9298239969427482083368) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 778331) (lf 1062972119552196658) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 6567806583544469602324) (lf 2056431) (lf 2056431))) (node (node (lf 13745439023113) (lf 100065222246416) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418983) (lf 1116992771199860790) (lf 135801968418983) (lf 135801968418983)) (node (lf 13282196222757368004648) (lf 1099000918181838922) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211559) (lf 8707664933691781955620) (lf 3211559) (lf 3211559))) (node (node (lf 1319055) (lf 9297978751853001097240) (lf 1319055) (lf 1319055)) (node (lf 1459221259950268482) (lf 1135039055815114848) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 70926084186217) (lf 990885382684229640) (lf 70926084186217) (lf 70926084186217)) (node (lf 3391835) (lf 990885382684377130) (lf 3391835) (lf 3391835)))) (node (node (node (lf 5033517067) (lf 878287699444989976) (lf 120953259130940) (lf 5033517067)) (node (lf 57728185999369) (lf 1134992876326617116) (lf 57728185999369) (lf 57728185999369)) (node (lf 16577650839) (lf 1004403882979688484) (lf 16577650839) (lf 16577650839)) (node (lf 16846315739) (lf 9002812825677532119052) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570224147) (lf 1597536) (lf 5570224147) (lf 5570224147)) (node (lf 335889) (lf 8855274919476792344620) (lf 335889) (lf 335889)) (node (lf 106994141370981130044981282) (lf 6375899196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056865) (lf 9002812830075578630164) (lf 1056865) (lf 1056865))) (node (node (lf 3959644179) (lf 117657408552976) (lf 3959644179) (lf 3959644179)) (node (lf 12416639145) (lf 9298239979323086733370) (lf 12416639145) (lf 12416639145)) (node (lf 16040943819) (lf 129757338239080) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 1098968476816998436) (lf 3359031) (lf 3359031))) (node (node (lf 6509830169) (lf 927825092565123096) (lf 6509830169) (lf 6509830169)) (node (lf 50033081278475) (lf 14965850120) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846332147) (lf 101162049536008) (lf 16846332147) (lf 16846332147)) (node (lf 3539297) (lf 97861098766386) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 1098976173398392882) (lf 155653)) (node (lf 10805813393) (lf 136349643374616) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233316286277107722) (lf 122610311200776) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846315731) (lf 120952453562376) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476787339) (lf 878296495538143256) (lf 1099008059235991612) (lf 11476787339)) (node (lf 12349415590) (lf 6862963506918730334248) (lf 12349415590) (lf 12349415590)) (node (lf 2039961) (lf 122606552924196) (lf 2039961) (lf 2039961)) (node (lf 9298289549712696230074) (lf 7748461250260765179916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10134659219) (lf 1080983770423492698) (lf 10134659219) (lf 10134659219)) (node (lf 63225878437907) (lf 94564443062316) (lf 63225878437907) (lf 63225878437907)) (node (lf 1876131) (lf 122609103093820) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 8707691946493453205524) (lf 3162371) (lf 3162371))) (node (node (lf 14698127515) (lf 138548129792016) (lf 14698127515) (lf 14698127515)) (node (lf 12416524441) (lf 14362001484) (lf 12416524441) (lf 12416524441)) (node (lf 1941613) (lf 666609712007053320) (lf 1941613) (lf 1941613)) (node (lf 3391803) (lf 1062939679261229092) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3457393) (lf 8707854092572713254962) (lf 1204363)) (node (lf 10773348923200854310916) (lf 92369446043676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928551661581) (lf 828739303625916428) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028069) (lf 1098993765584617480) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 81000834017453136398098442) (lf 878296496611885096) (lf 990902974870536262) (lf 81000834017453136398098442)) (node (lf 3020251173) (lf 9297978760649094119464) (lf 3020251173) (lf 3020251173)) (node (lf 138003407790235) (lf 91265841004582) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792886373586534460) (lf 990868890010025996) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1243008891726479364) (lf 6862891436130552741904) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12013838485) (lf 9150548925446248644652) (lf 12013838485) (lf 12013838485)) (node (lf 7315693637) (lf 122610311200836) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 81370840350740) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569869) (lf 702645111196188696) (lf 51131384569869) (lf 51131384569869)) (node (lf 102816283967642) (lf 117661569302606) (lf 102816283967642) (lf 102816283967642)) (node (lf 132507057823917) (lf 81368558239752) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260741) (lf 828753595599355942) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 909828284765225016) (lf 11074117765)) (node (lf 127005875314855) (lf 9150404801462079504412) (lf 127005875314855) (lf 127005875314855)) (node (lf 1974417) (lf 1062926485121916940) (lf 1974417) (lf 1974417)) (node (lf 16577880247) (lf 6272631652368769122316) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 94568939520044) (lf 1171471) (lf 1171471)) (node (lf 59927477723173) (lf 119858042454056) (lf 59927477723173) (lf 59927477723173)) (node (lf 68725718491165) (lf 1098971775352168490) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007727) (lf 9003074034455920082956) (lf 1007727) (lf 1007727))) (node (node (lf 10268893331) (lf 6715389541134645952528) (lf 10268893331) (lf 10268893331)) (node (lf 11437233557518980268054) (lf 1116992771199696950) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 16040911015) (lf 134148203995206) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 7453232293481722200100) (lf 3408159) (lf 3408159))) (node (node (lf 990878240020267148) (lf 94568200896536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499769) (lf 136355548954736) (lf 499769) (lf 499769)) (node (lf 16175194343) (lf 1098968476816801800) (lf 16175194343) (lf 16175194343)) (node (lf 3457359) (lf 801734196187250730) (lf 3457359) (lf 3457359)))) (node (node (node (lf 22541666230281) (lf 878296495001272336) (lf 134148203774012) (lf 22541666230281)) (node (lf 57728185999399) (lf 927827291588378652) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089988771729391762) (lf 945837291984273428) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17249018041) (lf 765688906493804556) (lf 17249018041) (lf 17249018041))) (node (node (lf 1140957193) (lf 1597516) (lf 1140957193) (lf 1140957193)) (node (lf 16040386703) (lf 100067101294636) (lf 16040386703) (lf 16040386703)) (node (lf 1827023) (lf 101161445670968) (lf 1827023) (lf 1827023)) (node (lf 1153058960071049438) (lf 7748398204264028389396) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 101715094462613) (lf 9150422809263519252496) (lf 101715094462613) (lf 101715094462613)) (node (lf 1107986675685277846) (lf 1116994970222952506) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 7315742795) (lf 1062964968028889170) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 7748461263454904713252) (lf 3162411) (lf 3162411))) (node (node (lf 1237135) (lf 9150422813661565763608) (lf 1237135) (lf 1237135)) (node (lf 47834057990151) (lf 81370235961352) (lf 47834057990151) (lf 47834057990151)) (node (lf 17248952557) (lf 909824986230177800) (lf 17248952557) (lf 17248952557)) (node (lf 3178845) (lf 945849385739649066) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 548875) (lf 3309929) (lf 990889780730953778) (lf 548875)) (node (lf 319523) (lf 9150566928849641881624) (lf 319523) (lf 319523)) (node (lf 981897982089117834) (lf 129757338238984) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007157) (lf 4698177544) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 1080971123154092056) (lf 129749620408388) (lf 13624500363)) (node (lf 10994736881380184383522) (lf 7895981175048344272936) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 67626206978123) (lf 1004418176631062564) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732084797) (lf 9002839847275296391180) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12013723795) (lf 138551552344160) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 113261241024556) (lf 12282388627) (lf 12282388627)) (node (lf 1990891) (lf 14966128700) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 909808493555843092) (lf 3260675) (lf 3260675))) (node (node (lf 14698111115) (lf 9298140877041540218896) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 16643981388) (lf 1531963) (lf 1531963)) (node (lf 62129722466349) (lf 828739301008310280) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178813) (lf 90166933372964) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1089541) (lf 3228021) (lf 9003074055346641010738) (lf 1089541)) (node (lf 11342749829) (lf 9150341751067296202780) (lf 11342749829) (lf 11342749829)) (node (lf 12249124504285601103884) (lf 76972189843468) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1135043461982863588) (lf 134148204068872) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 95117487743115) (lf 13087604776) (lf 1062970465587003462) (lf 95117487743115)) (node (lf 33538124898341) (lf 8855274917277769089064) (lf 33538124898341) (lf 33538124898341)) (node (lf 9224371956933029609626) (lf 1004418176765280294) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719085) (lf 909804095509413900) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537312403) (lf 8855139796094808195088) (lf 10537312403) (lf 10537312403)) (node (lf 16443187365) (lf 1116987273641721900) (lf 16443187365) (lf 16443187365)) (node (lf 6778560549) (lf 129757338239044) (lf 6778560549) (lf 6778560549)) (node (lf 3424531) (lf 909808495569223700) (lf 3424531) (lf 3424531))) (node (node (lf 85837127663781805736280076) (lf 6346436649659320827928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1126002723126591642) (lf 981897974907617358) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9298240007368016167084) (lf 1098959680723648520) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3211591) (lf 91264028999718) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 8117477220718175928376) (lf 1006706695)) (node (lf 15503515783) (lf 8855274910680699322396) (lf 15503515783) (lf 15503515783)) (node (lf 63227757748243) (lf 1004392886789505044) (lf 63227757748243) (lf 63227757748243)) (node (lf 9150697582724241866934) (lf 7453223273088327909388) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956875) (lf 1116987276527599660) (lf 9731956875) (lf 9731956875)) (node (lf 130303739125925) (lf 138549740404776) (lf 130303739125925) (lf 130303739125925)) (node (lf 16913244378) (lf 122607492431922) (lf 16913244378) (lf 16913244378)) (node (lf 909407) (lf 738671707312914452) (lf 909407) (lf 909407))) (node (node (lf 12282159251) (lf 94567664025616) (lf 12282159251) (lf 12282159251)) (node (lf 11437512780695877238806) (lf 131953610063926) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 62129454243881) (lf 990902975072010314) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178789) (lf 765702100633337892) (lf 3178789) (lf 3178789))) (node (node (lf 221207) (lf 9297933715856727310360) (lf 221207) (lf 221207)) (node (lf 1441222253529727008) (lf 1080981565830070358) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040911055) (lf 91264163037192) (lf 16040911055) (lf 16040911055)) (node (lf 3195219) (lf 9002812842170206535722) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9740061028098951421958) (lf 981891930814890000) (lf 134148203790396) (lf 9740061028098951421958)) (node (lf 7046766629) (lf 136349911810076) (lf 7046766629) (lf 7046766629)) (node (lf 65426781003847) (lf 81370840555540) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 8707628891700623392780) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715085) (lf 13826023502) (lf 10805715085) (lf 10805715085)) (node (lf 15973269646) (lf 8855256905078282829868) (lf 15973269646) (lf 15973269646)) (node (lf 1585337444088922144) (lf 1004418177973239864) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067553) (lf 801722101559345172) (lf 8658067553) (lf 8658067553))) (node (node (lf 10805780629) (lf 79171280273424) (lf 10805780629) (lf 10805780629)) (node (lf 3825655849) (lf 131953878499386) (lf 3825655849) (lf 3825655849)) (node (lf 8255266891) (lf 120953259155548) (lf 8255266891) (lf 8255266891)) (node (lf 3211569) (lf 9002839860469435924516) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 963853888912982040) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 101161445556232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255348851) (lf 1062947375842476040) (lf 8255348851) (lf 8255348851)) (node (lf 3318163) (lf 1098971775351947306) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 1062947375842639922) (lf 1138821)) (node (lf 1368227) (lf 1134990677303361560) (lf 1368227) (lf 1368227)) (node (lf 51132458688581) (lf 1004384090159480844) (lf 51132458688581) (lf 51132458688581)) (node (lf 13724936103172250681444) (lf 129749620391944) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 42333143932939) (lf 878296495806578716) (lf 1062960569982206020) (lf 42333143932939)) (node (lf 11611234443) (lf 9150359772062875484200) (lf 11611234443) (lf 11611234443)) (node (lf 121510733439179) (lf 122606553202724) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 945832893065166860) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161436819) (lf 6715299469142098378768) (lf 14161436819) (lf 14161436819)) (node (lf 16308920467) (lf 117659287601196) (lf 16308920467) (lf 16308920467)) (node (lf 1597603) (lf 134155384815676) (lf 1597603) (lf 1597603)) (node (lf 3326211) (lf 1062930883168141332) (lf 3326211) (lf 3326211))) (node (node (lf 33537051025429) (lf 9150666003643397701648) (lf 33537051025429) (lf 33537051025429)) (node (lf 11584825526706189451290) (lf 1080983764853276748) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 110016382146554406048989228) (lf 990868890009567240) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408193) (lf 8707773020082839044132) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 101162049568824) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 94568469331996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12322920488879339946054) (lf 909804096918732812) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986896951) (lf 6789068428839538032652) (lf 7986896951) (lf 7986896951))) (node (node (lf 95118293082253) (lf 1135014319756378152) (lf 8707854105766852788298) (lf 95118293082253)) (node (lf 59926403964941) (lf 981877083783921704) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725987057755) (lf 93464864260138) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 8117477196528920117260) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537312389) (lf 6715371526736136437776) (lf 10537312389) (lf 10537312389)) (node (lf 134152768077988) (lf 9298276000423524368428) (lf 134152768077988) (lf 134152768077988)) (node (lf 134156258156708) (lf 122609103093830) (lf 134156258156708) (lf 134156258156708)) (node (lf 3326229) (lf 8707854076080038838292) (lf 3326229) (lf 3326229))) (node (node (lf 88521223348365) (lf 756688306724732952) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064438813) (lf 14362083414) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135039063399366828) (lf 90163980304392) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3342663) (lf 1098969576328626214) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764917767) (lf 3441023) (lf 8707854095871248138296) (lf 4764917767)) (node (lf 2751782949) (lf 10469605404) (lf 2751782949) (lf 2751782949)) (node (lf 12470512453668770955282) (lf 81370236289044) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528306077753) (lf 6789149493632830849036) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706443) (lf 1135014320024813612) (lf 13892706443) (lf 13892706443)) (node (lf 129753983303844) (lf 1116985074618466344) (lf 129753983303844) (lf 129753983303844)) (node (lf 16913244316) (lf 1004423675128807474) (lf 16913244316) (lf 16913244316)) (node (lf 2105583) (lf 747678906701889556) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 9150359758868735950864) (lf 14429905047) (lf 14429905047)) (node (lf 101717107859607) (lf 981884780768084022) (lf 101717107859607) (lf 101717107859607)) (node (lf 13282196226605860044900) (lf 1062960569982378058) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 765702103586127908) (lf 3309861) (lf 3309861))) (node (node (lf 10551960966120767406094) (lf 819738701508034584) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 680003) (lf 9298239996915272777818) (lf 680003) (lf 680003)) (node (lf 62129856946281) (lf 801734195516096520) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424599) (lf 93463052255274) (lf 3424599) (lf 3424599)))) (node (node (node (lf 5033271307) (lf 1116982327450206224) (lf 1098989367538040892) (lf 5033271307)) (node (lf 3825541129) (lf 9298140883638609985564) (lf 3825541129) (lf 3825541129)) (node (lf 12618104422856248573974) (lf 1099000914557960212) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 801717704049704972) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 14362894422) (lf 3422724115) (lf 3422724115)) (node (lf 368657) (lf 102266124582956) (lf 368657) (lf 368657)) (node (lf 876647) (lf 122607895380024) (lf 876647) (lf 876647)) (node (lf 1056889) (lf 8117369114535909539860) (lf 1056889) (lf 1056889))) (node (node (lf 1269787) (lf 113259361976336) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 9298140900131284402234) (lf 3825541145) (lf 3825541145)) (node (lf 16846266603) (lf 1098999263142862940) (lf 16846266603) (lf 16846266603)) (node (lf 3277107) (lf 990882084149493796) (lf 3277107) (lf 3277107))) (node (node (lf 6509830173) (lf 1116976278525280280) (lf 6509830173) (lf 6509830173)) (node (lf 43435877294091) (lf 6375899144) (lf 43435877294091) (lf 43435877294091)) (node (lf 8255332403) (lf 101159767834632) (lf 8255332403) (lf 8255332403)) (node (lf 3473761) (lf 1098971775352242218) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 9002920932959310135346) (lf 1138823)) (node (lf 10773096719422698307588) (lf 6346436651858344083484) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 51132458688525) (lf 1004393985764278284) (lf 51132458688525) (lf 51132458688525)) (node (lf 1675407239156768868) (lf 111057654333448) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 42334217805837) (lf 107212853477404) (lf 1062970465587003460) (lf 42334217805837)) (node (lf 15772115115) (lf 100066832859176) (lf 15772115115) (lf 15772115115)) (node (lf 121510733373595) (lf 1099000915631702052) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 1098955282677465100) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182728842672787832836) (lf 8855121781696298680336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8929061901273685835922) (lf 136350985551916) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852597349) (lf 122609103093828) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 990873288056537108) (lf 3227913) (lf 3227913))) (node (node (lf 51129505521677) (lf 6715317487938654404632) (lf 51129505521677) (lf 51129505521677)) (node (lf 102816351084699) (lf 138546787385420) (lf 102816351084699) (lf 102816351084699)) (node (lf 139104396091627) (lf 738671705165299720) (lf 139104396091627) (lf 139104396091627)) (node (lf 3547567) (lf 1062939679261524004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 909828284765208632) (lf 2483200005)) (node (lf 12282306727) (lf 9297933718055750565916) (lf 12282306727) (lf 12282306727)) (node (lf 13893197967) (lf 990868890211549196) (lf 13893197967) (lf 13893197967)) (node (lf 16712130791) (lf 7748299120674179547148) (lf 16712130791) (lf 16712130791))) (node (node (lf 774698310208405636) (lf 878301994438541356) (lf 1062970465587101788) (lf 774698310208405636)) (node (lf 4094009357) (lf 1134999473396219944) (lf 4094009357) (lf 4094009357)) (node (lf 68725718605853) (lf 1004423674591936554) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054703836) (lf 990868890815528972) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5838675991) (lf 756683908678221840) (lf 5838675991) (lf 5838675991)) (node (lf 134152767963284) (lf 12214435894) (lf 134152767963284) (lf 134152767963284)) (node (lf 7047274567) (lf 122610311200838) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 6789149506826970382372) (lf 3391773) (lf 3391773))) (node (node (lf 720662262378037388) (lf 6715389545532692463640) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8389107757) (lf 138553095848026) (lf 8389107757) (lf 8389107757)) (node (lf 7584211023) (lf 945846087204503560) (lf 7584211023) (lf 7584211023)) (node (lf 3293515) (lf 1062940778772873254) (lf 3293515) (lf 3293515)))) (node (node (node (lf 91269532598407) (lf 878287698908119056) (lf 111055641018428) (lf 91269532598407)) (node (lf 3825541159) (lf 1080949679992700956) (lf 3825541159) (lf 3825541159)) (node (lf 133605092909203) (lf 81370236370964) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130805) (lf 747674510937079820) (lf 16712130805) (lf 16712130805))) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (node (lf 129753983254668) (lf 9298275998224501112872) (lf 129753983254668) (lf 129753983254668)) (node (lf 778327) (lf 1099000916571226162) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 765693304540315668) (lf 2056415) (lf 2056415))) (node (node (lf 18143619751945) (lf 8855256889685120040976) (lf 18143619751945) (lf 18143619751945)) (node (lf 135801968418967) (lf 9150666024534118629430) (lf 135801968418967) (lf 135801968418967)) (node (lf 13282196226605860044840) (lf 990907373118521426) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3227943) (lf 9002812838871671652388) (lf 3227943) (lf 3227943))) (node (node (lf 1826977) (lf 837753098675372056) (lf 1826977) (lf 1826977)) (node (lf 1459208065340948484) (lf 1135043453861691488) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7584194665) (lf 1062942977795899400) (lf 7584194665) (lf 7584194665)) (node (lf 3440987) (lf 93465468174378) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9597722763) (lf 878294296514854936) (lf 1062970465587003452) (lf 9597722763)) (node (lf 101716168335525) (lf 9150666010240467468316) (lf 101716168335525) (lf 101716168335525)) (node (lf 1108007568553951382) (lf 122606552842276) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315707) (lf 828739301277106188) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422773267) (lf 16107724912) (lf 3422773267) (lf 3422773267)) (node (lf 925737) (lf 9150422824656682041388) (lf 925737) (lf 925737)) (node (lf 1892581) (lf 14965833788) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 828743699323617300) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107389979) (lf 119856431841296) (lf 6107389979) (lf 6107389979)) (node (lf 12416639129) (lf 9298276008120105762874) (lf 12416639129) (lf 12416639129)) (node (lf 16846250187) (lf 134148204068959) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 90164651655204) (lf 3424567) (lf 3424567))) (node (node (lf 270353) (lf 117657945423896) (lf 270353) (lf 270353)) (node (lf 58829174300683) (lf 122609103093768) (lf 58829174300683) (lf 58829174300683)) (node (lf 16443662547) (lf 1062950674377408520) (lf 16443662547) (lf 16443662547)) (node (lf 3162467) (lf 97861232984114) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 97861233049650) (lf 90119)) (node (lf 10805780625) (lf 138548666662936) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233317385788735498) (lf 6980100104) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315699) (lf 6979813384) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 878301993096364056) (lf 111055641034820) (lf 13624270987)) (node (lf 12349415588) (lf 774711499985092648) (lf 12349415588) (lf 12349415588)) (node (lf 16644751512) (lf 909817291058266148) (lf 16644751512) (lf 16644751512)) (node (lf 2072701) (lf 8117396131735627300876) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 1117012567442522202) (lf 10403094675) (lf 10403094675)) (node (lf 11289920813158002606098) (lf 1080958476085723180) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1925351) (lf 122609640030268) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 9002839851673342902292) (lf 3187075) (lf 3187075))) (node (node (lf 12550627475) (lf 963849491537641488) (lf 12550627475) (lf 12550627475)) (node (lf 16711622825) (lf 14630469708) (lf 16711622825) (lf 16711622825)) (node (lf 62129722712141) (lf 738667307118723080) (lf 62129722712141) (lf 62129722712141)) (node (lf 3440955) (lf 1098968476817063972) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3482023) (lf 9003001997752602951730) (lf 1335435)) (node (lf 11611218085) (lf 7895963154052764991516) (lf 11611218085) (lf 11611218085)) (node (lf 59929625468941) (lf 1004403881369075724) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980582645) (lf 120953259130888) (lf 16980582645) (lf 16980582645))) (node (node (lf 81000834017453136196747268) (lf 878304193193394216) (lf 111057654333510) (lf 81000834017453136196747268)) (node (lf 4094009387) (lf 837761894768394280) (lf 4094009387) (lf 4094009387)) (node (lf 9224371956933029675210) (lf 122606687125542) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 76972793823244) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1243008891927830532) (lf 702640711807500304) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 16443138213) (lf 9298122878036193493036) (lf 16443138213) (lf 16443138213)) (node (lf 7315693605) (lf 6980100164) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 1062930883168223252) (lf 3293453) (lf 3293453))) (node (node (lf 85835946946058649289785356) (lf 8855139800492854706200) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 137451504287914) (lf 13825212494) (lf 137451504287914) (lf 137451504287914)) (node (lf 139104396091565) (lf 990873288056143880) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293509) (lf 828753597881057318) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 990893079265853496) (lf 11074183301)) (node (lf 127004935774343) (lf 837755297698627612) (lf 127004935774343) (lf 127004935774343)) (node (lf 16107815056) (lf 1062972117002059788) (lf 16107815056) (lf 16107815056)) (node (lf 16577781975) (lf 738667308729532428) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301739535) (lf 107213927219244) (lf 5301739535) (lf 5301739535)) (node (lf 59926403915789) (lf 11275075624) (lf 59926403915789) (lf 59926403915789)) (node (lf 12839492374438441861196) (lf 1099000916034355242) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1007711) (lf 6272631656766815633428) (lf 1007711) (lf 1007711))) (node (node (lf 10268893319) (lf 6862963493724590800912) (lf 10268893319) (lf 10268893319)) (node (lf 11437512781245968695334) (lf 1135007169977614390) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16577781927) (lf 134155384815686) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 747687705076613156) (lf 3440927) (lf 3440927))) (node (node (lf 990879889489035404) (lf 774702705234247704) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 499745) (lf 138554572243056) (lf 499745) (lf 499745)) (node (lf 1974511) (lf 828753594659684360) (lf 1974511) (lf 1974511)) (node (lf 3490127) (lf 801734196724121642) (lf 3490127) (lf 3490127)))) (node (node (node (lf 79790579942186610048679940) (lf 878301992559493136) (lf 120952453644348) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 119857237147676) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089990970752647314) (lf 1004418175557320724) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315284664) (lf 765688907030675468) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214731785) (lf 119859854393420) (lf 2214731785) (lf 2214731785)) (node (lf 11409866894) (lf 7896026213243641315372) (lf 11409866894) (lf 11409866894)) (node (lf 1585337444088922204) (lf 122607895101496) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105473) (lf 8117333085738890510356) (lf 2105473) (lf 2105473))) (node (node (lf 10268893333) (lf 9297996761853464100880) (lf 10268893333) (lf 10268893333)) (node (lf 1107986675685179542) (lf 1135009369000869946) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7315742763) (lf 1062972121699680338) (lf 7315742763) (lf 7315742763)) (node (lf 3195179) (lf 8117396144929766834212) (lf 3195179) (lf 3195179))) (node (node (lf 1826967) (lf 9297996766251510611992) (lf 1826967) (lf 1826967)) (node (lf 12027736550504854511682) (lf 122605478772744) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 140753663541484) (lf 945853783786012680) (lf 140753663541484) (lf 140753663541484)) (node (lf 3244381) (lf 990885382684442666) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 286739) (lf 3342697) (lf 97863514751026) (lf 286739)) (node (lf 352291) (lf 9298140881439586730008) (lf 352291) (lf 352291)) (node (lf 1053955576127045770) (lf 134148203995144) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727597867123) (lf 111055641018376) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7453250302387237781643) (lf 1116982327987077144) (lf 134148203790404) (lf 7453250302387237781643)) (node (lf 10994736873683535806474) (lf 8043555127638289121320) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 67626072694811) (lf 990882084351082532) (lf 67626072694811) (lf 67626072694811)) (node (lf 70926889558125) (lf 76970377838604) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161207443) (lf 1117024662070427760) (lf 14161207443) (lf 14161207443)) (node (lf 16308953267) (lf 8043708252224643252268) (lf 16308953267) (lf 16308953267)) (node (lf 1925315) (lf 129749620613180) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 945837291111677972) (lf 3285391) (lf 3285391))) (node (node (lf 14698373275) (lf 1080943082923098128) (lf 14698373275) (lf 14698373275)) (node (lf 33539064487979) (lf 16912449612) (lf 33539064487979) (lf 33539064487979)) (node (lf 68726792429645) (lf 76969840574472) (lf 68726792429645) (lf 68726792429645)) (node (lf 3309885) (lf 1062939679261245476) (lf 3309885) (lf 3309885)))) (node (node (node (lf 872488965) (lf 3277173) (lf 101159633649720) (lf 872488965)) (node (lf 15369314469) (lf 9297915703657241051164) (lf 15369314469) (lf 15369314469)) (node (lf 1695823) (lf 122604942295052) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 1099008059235991560) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049483) (lf 107213658783784) (lf 129749620686918) (lf 95118293049483)) (node (lf 24741897609229) (lf 9150422822457658785832) (lf 24741897609229) (lf 24741897609229)) (node (lf 9224371956382669815962) (lf 1004423674323501094) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 990868890010042380) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86321931657349) (lf 9150287701274697891856) (lf 86321931657349) (lf 86321931657349)) (node (lf 16443187349) (lf 1135001672419639340) (lf 16443187349) (lf 16443187349)) (node (lf 16443613413) (lf 134148203995204) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 8707773011286746021908) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 6715371531134182948888) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124077) (lf 1080977167783559246) (lf 4094124077) (lf 4094124077)) (node (lf 1080994218402152620) (lf 747687700647411720) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3227975) (lf 909818389160493094) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 909828286778523704) (lf 2617319431)) (node (lf 127005875298439) (lf 9150422815860589019164) (lf 127005875298439) (lf 127005875298439)) (node (lf 12470512453668972421186) (lf 1004396185324437524) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2039929) (lf 8117306059743079727116) (lf 2039929) (lf 2039929))) (node (node (lf 9731956871) (lf 1116987273641484332) (lf 9731956871) (lf 9731956871)) (node (lf 130303739125901) (lf 8855401018067335692328) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832844956) (lf 122607492448306) (lf 14832844956) (lf 14832844956)) (node (lf 14093889000144529899614) (lf 738671709728833556) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 14429642899) (lf 7895981161854204739600) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957927) (lf 136351656640566) (lf 101717107957927) (lf 101717107957927)) (node (lf 66527500754985) (lf 1004423676739420234) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195173) (lf 765702101170208804) (lf 3195173) (lf 3195173))) (node (node (lf 221199) (lf 6863008534118911098904) (lf 221199) (lf 221199)) (node (lf 565315) (lf 1135024762163822678) (lf 565315) (lf 565315)) (node (lf 1958119) (lf 91266444738568) (lf 1958119) (lf 1958119)) (node (lf 3277139) (lf 828755793951522858) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9740061028098951421956) (lf 107212048171024) (lf 990902974870536252) (lf 9740061028098951421956)) (node (lf 31338833158153) (lf 138548935098396) (lf 31338833158153) (lf 31338833158153)) (node (lf 47834326425623) (lf 122605479460884) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255266907) (lf 9002776796880513089548) (lf 8255266907) (lf 8255266907))) (node (node (lf 87970662170764) (lf 113256140750883) (lf 87970662170764) (lf 87970662170764)) (node (lf 130853293572238) (lf 9150404810258172526636) (lf 130853293572238) (lf 130853293572238)) (node (lf 843877) (lf 990893079467360312) (lf 843877) (lf 843877)) (node (lf 1056893) (lf 801722102096216084) (lf 1056893) (lf 1056893))) (node (node (lf 12416393365) (lf 1080943082922934288) (lf 12416393365) (lf 12416393365)) (node (lf 3825655833) (lf 136351925076026) (lf 3825655833) (lf 3825655833)) (node (lf 7181262891) (lf 122610311299164) (lf 7181262891) (lf 7181262891)) (node (lf 3244337) (lf 90164517371940) (lf 3244337) (lf 3244337))) (node (node (lf 2214830105) (lf 981868287690899480) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 122607894986760) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 1098976173398310920) (lf 7852679251) (lf 7852679251)) (node (lf 3375457) (lf 9002920928561263624234) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1098976173398474802) (lf 1204357)) (node (lf 1400995) (lf 9150666008041444212760) (lf 1400995) (lf 1400995)) (node (lf 59928551710789) (lf 738667311078342668) (lf 59928551710789) (lf 59928551710789)) (node (lf 1675407239156768882) (lf 134148203773960) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 24740957921293) (lf 878301993364799516) (lf 1098989367538040900) (lf 24740957921293)) (node (lf 15772000427) (lf 9297933724652820332584) (lf 15772000427) (lf 15772000427)) (node (lf 138003542139091) (lf 1062939679261450276) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 990868890009960460) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7748434236364146507923) (lf 6862873421732043227152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 119858310889516) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929278100447367282850) (lf 6375915588) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 1098959680723976212) (lf 3350935) (lf 3350935))) (node (node (lf 51129237069845) (lf 9298239956233342550032) (lf 51129237069845) (lf 51129237069845)) (node (lf 11585104750433446281258) (lf 1135026961187029068) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 110016824881924623630434348) (lf 76972793364488) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3440961) (lf 945846088681275428) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1062950674377441336) (lf 1409392645)) (node (lf 1368103) (lf 774704904257503260) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 1004413776973873164) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986798647) (lf 666609714691473420) (lf 7986798647) (lf 7986798647))) (node (node (lf 95118293049477) (lf 819749693805658147) (lf 1062960569982451786) (lf 95118293049477)) (node (lf 4094009381) (lf 92365419806760) (lf 4094009381) (lf 4094009381)) (node (lf 53332555816989) (lf 122606955561002) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975724) (lf 909804097522712588) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 702645114753925252) (lf 6862945479326081286160) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 134152768077972) (lf 837769591349788726) (lf 134152768077972) (lf 134152768077972)) (node (lf 1892455) (lf 115455096930374) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 1062930883168501780) (lf 3375385) (lf 3375385))) (node (node (lf 121506840682645) (lf 8855193843688383250456) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860077) (lf 131955757547606) (lf 68723570860077) (lf 68723570860077)) (node (lf 1957999) (lf 90164517175304) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 91264163282982) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 1062950674377801784) (lf 4765048839)) (node (lf 31338833174565) (lf 963856087936237596) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020456222074355730) (lf 122605479100436) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515448) (lf 747674507984289804) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1171591) (lf 13087719478) (lf 1171591) (lf 1171591)) (node (lf 1062944631225090188) (lf 1134999473396383784) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1826911) (lf 122607492726834) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 8707610881700160389140) (lf 2105567) (lf 2105567))) (node (node (lf 7896026202252887867526) (lf 9297933711458680799248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 8855419040162426601526) (lf 135802102669479) (lf 135802102669479)) (node (lf 108807751488355205487820840) (lf 1062972121162809418) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326245) (lf 8707628904894762926116) (lf 3326245) (lf 3326245))) (node (node (lf 1319067) (lf 8855256894083166552088) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 9298276025712291807322) (lf 1663171) (lf 1663171)) (node (lf 7584211053) (lf 93462515236872) (lf 7584211053) (lf 7584211053)) (node (lf 3490135) (lf 93463186473002) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2885804043) (lf 1116999919636250640) (lf 115455700910140) (lf 2885804043)) (node (lf 7046897705) (lf 1080949679992864796) (lf 7046897705) (lf 7046897705)) (node (lf 16577650899) (lf 1004393987374891044) (lf 16577650899) (lf 16577650899)) (node (lf 16980599003) (lf 801717706465624076) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 14631329882) (lf 5570207763) (lf 5570207763)) (node (lf 925741) (lf 8043618180232095678508) (lf 925741) (lf 925741)) (node (lf 942183) (lf 1062972119954849848) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 801722104512135188) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959660571) (lf 927820694518611984) (lf 3959660571) (lf 3959660571)) (node (lf 8120639529) (lf 1116994970223116346) (lf 8120639529) (lf 8120639529)) (node (lf 15906726091) (lf 1099000919389798492) (lf 15906726091) (lf 15906726091)) (node (lf 3309875) (lf 90166933291044) (lf 3309875) (lf 3309875))) (node (node (lf 2214797329) (lf 1134990677303197720) (lf 2214797329) (lf 2214797329)) (node (lf 58829979623499) (lf 14965833736) (lf 58829979623499) (lf 58829979623499)) (node (lf 7718199347) (lf 909828284765110280) (lf 7718199347) (lf 7718199347)) (node (lf 3490145) (lf 9003074050948594499626) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 945853785262669874) (lf 1204359)) (node (lf 10773348923201055662114) (lf 6715371533333206204444) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 59928551710733) (lf 765688908842614796) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104933028083) (lf 1062960569982205960) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 80999653353768227677749252) (lf 1080971123422527516) (lf 129749620686916) (lf 80999653353768227677749252)) (node (lf 15771984011) (lf 819747497601056808) (lf 15771984011) (lf 15771984011)) (node (lf 138003542139035) (lf 1004400584578973734) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658419772) (lf 76970512121868) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182728842672787832836) (lf 9150269686876188377104) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416606373) (lf 138550008840236) (lf 12416606373) (lf 12416606373)) (node (lf 7047258181) (lf 115455096930372) (lf 7047258181) (lf 7047258181)) (node (lf 3260681) (lf 81370840334356) (lf 3260681) (lf 3260681))) (node (node (lf 33537050976269) (lf 6862891440528599253016) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109995) (lf 1117024657037197388) (lf 138001260109995) (lf 138001260109995)) (node (lf 132507057873069) (lf 828743699054886920) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178821) (lf 1098968476817358884) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 990893079265837112) (lf 4630683653)) (node (lf 11342766215) (lf 819740899189112860) (lf 11342766215) (lf 11342766215)) (node (lf 1071978770998050958) (lf 1004423672578670604) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130775) (lf 8117234002149041668108) (lf 16712130775) (lf 16712130775))) (node (node (lf 774704907479523466) (lf 13087637548) (lf 1098999263142936668) (lf 774704907479523466)) (node (lf 7315365933) (lf 113260972589096) (lf 7315365933) (lf 7315365933)) (node (lf 68725987057741) (lf 122606955855914) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609204256988) (lf 8707854071681992327180) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 3691175955) (lf 8855193839290336739344) (lf 3691175955) (lf 3691175955)) (node (lf 1499191) (lf 963870381587398710) (lf 1499191) (lf 1499191)) (node (lf 7047274535) (lf 6980100166) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 747687702123823140) (lf 3490077) (lf 3490077))) (node (node (lf 8117288054694580748428) (lf 6862963498122637312024) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107741) (lf 16107044960) (lf 8389107741) (lf 8389107741)) (node (lf 7449960527) (lf 990882084149297160) (lf 7449960527) (lf 7449960527)) (node (lf 3342667) (lf 1098969576328708134) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13745036271623) (lf 878294295977984016) (lf 120952453627964) (lf 13745036271623)) (node (lf 2751782921) (lf 1116978477548535836) (lf 2751782921) (lf 2751782921)) (node (lf 133605361344659) (lf 122605479182356) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130745) (lf 8707610877302113878028) (lf 16712130745) (lf 16712130745))) (node (node (lf 9346855575561) (lf 1080971125435793466) (lf 9346855575561) (lf 9346855575561)) (node (lf 11476983951) (lf 6863008545114027376684) (lf 11476983951) (lf 11476983951)) (node (lf 778319) (lf 122607895019576) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 765693305077186580) (lf 2023663) (lf 2023663))) (node (node (lf 31337759285257) (lf 9150404794865009737744) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968320663) (lf 12482871354) (lf 135801968320663) (lf 135801968320663)) (node (lf 13282196226605860028456) (lf 1004423677276291154) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3260711) (lf 828752495416639524) (lf 3260711) (lf 3260711))) (node (node (lf 1269911) (lf 102264782405656) (lf 1269911) (lf 1269911)) (node (lf 11953940561512599404548) (lf 9298276037806919712880) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8657969257) (lf 1098971775351734280) (lf 8657969257) (lf 8657969257)) (node (lf 3473755) (lf 1062942977796046890) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10403029131) (lf 774702701744513048) (lf 1098999263142838332) (lf 10403029131)) (node (lf 101166412513444) (lf 9298239962830412316700) (lf 101166412513444) (lf 101166412513444)) (node (lf 2040023) (lf 90166329376804) (lf 2040023) (lf 2040023)) (node (lf 16846250203) (lf 828739301813977100) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570256915) (lf 16644595832) (lf 5570256915) (lf 5570256915)) (node (lf 925713) (lf 9297996777246626889772) (lf 925713) (lf 925713)) (node (lf 1925349) (lf 6375915580) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 828743699860488212) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361555) (lf 9664462864) (lf 10537361555) (lf 10537361555)) (node (lf 16711622839) (lf 13825065036) (lf 16711622839) (lf 16711622839)) (node (lf 16846250155) (lf 134155384815720) (lf 16846250155) (lf 16846250155)) (node (lf 3506487) (lf 909817289648930852) (lf 3506487) (lf 3506487))) (node (node (lf 6509830161) (lf 119856968712216) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385855918146) (lf 115455096930312) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16443662515) (lf 4563894280) (lf 16443662515) (lf 16443662515)) (node (lf 3195235) (lf 990889780730888242) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p33442 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x136427444e789b2139a8ecc4e123b146b610091cca207138488151a9842e46b28cdc3d9233545b62b7916ca29b0f5c8a6514f87ae453a8abc60922ad450e1eb9142a2270f3c889514587ae451289ac3d12269439626590e4887f139421f44a789c2129a209c3d7082510361eb840c88170f5c205446187b21182128c21504a10a8610b82a088d30f64234446387b2118a23ec4e308f90c7610c831c881f0f5c207441187ae1042233c3d908cd12be27084ae8957138425544a989c212a2256c4e10959469e29891a8a32b0f648ca4e6d842e39b228ac515234d47fe0b091fd8fe61ce641d8738a3f709442a282eaa3f312640f547458e8a07528fbc03f07c147d601f91f381ee47c609291efa2ca0f828f6c0f7233d1f5e3fc87d68efb20ec3be51eb8b8e179a8f4c2930749479e0c181bca3cb18648f1c3e123c31e9c41851df81ea467a8eec7331061476e2ce85a30a2d47660c69102a3af1b9417281eaa3ab086433c86730639474e06b80d300550f861e783e0a3a3006c28180c2a39f05241b251cd89b21bec27451cb8cee132c35c446587b211928e4c0d1220d471e0f983b102ee06aa8e2c18d019a07aa3a0c79d0e81470e1038172a38319e41d344ed89b213b28dfc5c50b86145a8dec7f3107320ec41c49af86ee0de41b889aea3770ddc1bc887ca37302d40e24da7a372369c0d181a51b09369e6d3819f1b2946e66d08d8f0342381275dc417084a3aea8cfc3cf007e048c8b283e088cb18242324aa39546467a8d7d1af114146de8d58a4f075e28ea8dac6ff0b4e1ada232c11508c946ce4fa8099123d46c61d889e4916722cc1ba8890a35f0ec447051ad87ae160428b51ab87760ec457e51a9808a0b4406151a78a16008c12851a583ae077c0b951a38ace01cc27d828f10061dae3c8876a95470dd41b78aa2a34307740f38172a33f27641b689b8a33b463c10181df0381466e0858466a333138c2435197863a00ac14d818b0755465627084e308c1464e2a385450dc9464614983a6860f0844183518f840605ca8c6ca6d07622dba8c5c3d9021611928c4c6790751461e52f83b116c944ee37f913aa30b0f642325183842614c406185a10a2d4606035917f901a1c863f68720a1a71b84869488986ea22228bec679075545ee0c181c29cdb160404682a09ccb39b473282ab1d3539b615f82a71cd9437e15e90dea2f3147c2ad517785d245ce2e785cb0a2d0f761e783dc9d7f083c03982909d733ae48b98ea5082e3afa8b9ceb922e6105475451758a3e0f828b9c41b1d733ae475a84211d412e565ca8ba1096a2e628b8cdd104c238aa84ec41d083242728b7c03b22d545b6107807b052145ae29283e28f4f1fb43d3516981ee00f4887910b02451cce3f68732a2cf0f3c21181a1222644e48b2c7a90e6b1e4439a4823908e212441151638dde0f32275c4d90dee13aa35fc0b5015e1afc02c802aa25b148c019912ca2c3148c34b8598a2bf1dc4397515da28e1bf4372515b80f60a3a3b8c8410ee1162e8ad858b0b1a2e728adcb050b122cba8acc5170c3e16aa8abc11508d1455638d87a087bf00d41ef43198056439c18c8364a2a70b2c8a8c0450185453e041840ca29b06140c0840ca297138c2da802b02fe07aa0d4c4d909d606a48a4c7f10e7b212439e51478cea19cc28b4235896e2c0a061c213046902fe05f801501854516041840ea287020c20851418f321fde3fc87f6a27f010c87b802aa27b1a0489dc5c30dc9071e27086830dc907160e281d7038d44e607a8124a26f148411151358a86015c1f65133844244c6034912f8e9e1c6e421871aa25b082c1628224a25701440ac806aa253082c3a68222a24f19e437246b58dfe1ad2892c2730441448e383879ea24309b41528220a23f082c1568224a23b02e40d781b503d5446e1ef859922331e8c40bc835102d445634b861a8ecb44543b2470f8e1e20bc30d51178c9605541b247b78f6e4456420879ea22714a401f83e2a22303dc092510f8a560892886c12522171d4c398c8210e6120f639d87f9107944262bc851700520a82883c5c705d9441609d8633069619643bd8851106d440e33b84aa8b37020405c459787ae440a278c59b09e2165a881c581011a103a880cf17065a3bf287fc681074d43f627a8558a1ef041c08281ea8eb343dc3ac50c989ca174421f46bf835e06d405781eb020a432235ec6bd0da21afa864c215017600ac0d781b521911d8e0a4837d02e51c5e38b87628f671fb43d947ab90821eda383c7070f5543ee0a481eaa1f31eac87bc841100943d64208764a1e7052c0f54fe38ace15947f147cf8e1e1f3a878c53d07d5201e2ad870b8e16201a3bac70f0ee91eb638587aca1df1edc42088128eb7210c3ad47bd8a62427a389c7130f7943b63ad88430ecd43ae4208758a1d31dcc3b4c8350ed11cae413872a8b6b053c0a9802a8b6316d427f85b0a1cf05440a6802a828b051c0a2802aa1cb19dc0c284aa908b1e0c4288844a1c70a5417550e185760ae41528e6ca1bf0b041548fdea1bb3a1c0728df8a1b707640ef81c2a1b3436481f84192099436620e84232079435e86b9051084a40f286bc41f0832410a86ac42520b9434e0d881b703d543460ed81e1038508861058220a19f1b44866c1830751432e36b80592193016c0f550c784fa0b72862c2010799) (ReplayFast.packedGroup 6 0x13b496b87818f021fea96ed0e700560c341b2513f8102085c89f52d5810203022c5d2d50b162caa96dc1f502f212dc8d152c586e64b1296cc30306994b5e1b9813b0c660d2a96ac58b17b616445cc52d38fe61df41a252d19cda085c257808903120a84287802aa59f19b42de87fca59b055423e51fda3fa13b2965c4b5135519ae3359166a59318c432b52c7827604f457352c582764afa85ac17f0379424675c88512122109485a41138226043c0f5458d8b1a162459a4a75897e13042598a74a2f7070c8bd818105414b0e25f84c114dd4b0609d813d167d4afe379923783f648da95ec013003a030295dc18303d54ae60c183aaa533050c94c52b78f0a1e5295ac67124214ace0c19188a4ef060c93b52b181ae092417652af809e08ea94ec5d125394ab60f28368a557111c954d16b01b61744736843ea24307d489052a78cd61a8a952c1630e761dfa951d2a314f213145cd52a3898612fc52f46cf8f021b3a8b3c6ed22cd4a868e982eca53f0f641eb84a8a40f16dc903529d81b60bb294dc18303814a6631c83488e8b1d140b147c98e861f22949c6d30daa4a4a3a0c1770cda1d040d647458e721cb20d5c74503554a5e02180b8a52b0e6c24987910f1113ee38584faa52308f417482e70dbe4a42949c23d05da4a460f28366a51f0a4c8b5c0db22d54a36051928b8e521ea2944c55b250f1c2c3d05285846e0a128add15b24014a0e0c783a88fb71f6c3f852818e7e1e6293fd22d07c149f636d884ca4f71f4c3f784ec862f092418b802aa4f3081405a80eea4ef0a4c8be527581a203ba939c0ab24e302c48a5524782ee491a937c17f030200aa923c3b9248d49b60c1917ca4d71b4c36c86baa4d3029c2cc881d8e522072933c6ff0b4e179a932c6430dc9498e33e83a90c07180c37252618ab6497e385874ea49b060c926525d8076029a92dc68107554966149884d03c245f292bc177076206b290dc1f122420ee490d472b8e561fd48e652558dfe494e2d391eaa4a31dfc3fb91cca49f0a4c36886d507560784426524d85262134925c6db075549260bb92478cda0e6a922c2010df613b2879c4e321e5490e3519241903e1e5291fc12f025200aa91ec23d24770d9c0f29106a4731ffc3ea8474a40f03140e79206a46f13b48fe8162a46b08dc141523385ce0bb42e582a0a46306b439e87f1239948be111922d8eae1ea2915c207243248a60f28172a44f19c41f88492a44b439c1b352238d0612ba910c5a50a2d487e05980ad0055487626a84aca43719b40bb84c30dda07d43f787f10f061cf440f839b035a1a8c88780730ace02642ca881321ea0a3a90cc20701dd485e02180ba863719f40c3831b07594856068884d85260baa3a2c73d0e891d0635187411099484e0be8671073548460be8492a41f0a2416b520d82920d9a905c185095948260c786830959481e1cd828905d548163cc87f709d9480e06882eaa3f703448b751c5a28248028bac6fb22e946ee04180c0a34706b48a4d1492401465e33b84aca2eb0dd4862516f8b8e0baa8b5c5d105d545a63e787a4a2cf4804351915b903e1fc28acc7f7235944ee3d38746a2731dac3a4513783aa2002894c52923c9448637684c32401447e3c486ed09861fdc900511d8b8e0ba288dc78b0ff5443e35085230d45442610c91968d7f010c35f51058a5244a2878c0432239427610791a2954714bc8ac49af879e446a459c21523f506a60fa81a889d31bcc2744859842e442242bc52b222921561b9910490a713848e24851883e4272427c42522dd212601a91748ceb19d489d4847a37622ca421c9af15452106105916890770f3c8b543df879e0f7a41ac03f22cd20be2b7915a904f0f448784825807a443a3fcc52b223d1fb610591368fc300fc89c479d8a42448210ec20b04390a36107828c8523083c148428f841e0a3a203c3d3080d0f9e1e883e687db0f441f6423b841a08ea11cc20d0471100e1e984028447082c111421f8416087a145c20f0515089610582248613084418443db879e0f6a1f1c3cf07c5114e1ea845287d30f441f443eb87a20faa227c3d5089d115e1ea845688a30f54228449389b6124a21bc4df086d1d0e3ce87428f371e743cd478b8f3a1e2a3c0c79d0f0107563fc81d48e7f1fe439f47c78ff21f1a3c8c7f90fc11cee3fc873a80231e4400847578f221d5a394c7910e511c8e3c887228ef31e443bc47118fda1c42393c7ed0e4d208641388248f8b209c3e241039076040a3eac83b0fa9207e42488468fb721243ed47c190921f023c2c8490f091ff642887fc8e2b214438a47d990a21f623e9c8510fa51f0e42887c28f0721443c1477b90a21dea408c821105d1fa641087e88fcf20d43f347b9906a1ee23b7c8350edd1c9641a87248b83210c2e0476d90861db23a5c8410e951c1642087048f9721043e546cf90b21b3a401c8530d9d200642b86ce8fff215436747fd909e1b3a2e0c81f0b8115c6408857089f71ffc27d474b8ffa13ea3a4c80309f51d1e40084fa83ab1d240ea47438e960752396c74703a91c563a181d482071cb408140118e2a0042388c71100211c3638680108e131c2400847058e0a0042248c4db092111c626e847088e71374239447589ba11d221ac4df086910e626f843888030f4c200440587a610121ffc3d307fd11561ea8454a403)) (q (ReplayFast.packedGroup 6 0x283e5078d6309c61384272840d081600942868468947b4f443d44a0f89c21394507914f1885283e0ee81e3012228f40e1940f1af628f46b78a0f1a1a1a6c0d28a6e941f503c5078a3d976631bca078a3d287a1b7436b83310d6d28f6a1d8cbf00e6503c6bd85670122138464a8527058e00e416d8a3d287e133c934c6871af6064ca1b9268a87f35ec1638a3d287b13842664a3d9a1a35ec04886dd0dae07740f18d6f0d76070c34d81a5147950ee27084e5011a16042094bb3976650e6a078d7a976750e4694803701ee0f545d9884ea873067c686446f80961c12219c46f08da10cc2189136a86750cc4f594379af634a4a1484171aa550d606480cb0e0950cea078d5309c213944ff89eb07e227e234fd2410d3d50c627184e1282550be21183e2a85b048c50ad1dd0c35283e36e86d70d75268e4d18a151416130c5074a15896e12f450a542b8c4e121a67accf5078a34325d9d165023d2e965d984e309ca2e925d9cbb309c62e125d9c4e309c234a4a148d5307e22ecaa14c4e109ca453ca078c43084a35eaa13c7250e39509699f806ea84714342d95421821611a2a0ac64f090d502e27184e12831308e611803517c5502633391989847310ca0a851f2812309c1f087a90f421d5c385822328163064327865518960cc41938c151846507e07a919f283b05648cc54178bfa4652a04d4151856147c27181dd03c61384a0b8c1904461d543a787a70e160f8ca05864f281e121ca04816f187e506e0de84cea833042c231541786560cb418f8c151896308c01f93bf8be203d41f0879f0f521e943b88735277d505613c8be2a8270f648ab54118f421c2c3d487230a7a01442ac82f900d1503e27084e5281b15dc205540ba62630caa04c415084630da581cb0b160a12d458154078dda1a92a02ca6f096a299aa01c683031e0eaaa00c5650a4a4e622fac5f50cda0c229ffc21504260a02965d1bd0cad268e4d192cb1349449e37f912687030e041b3515fa2be0c229fed2870ab14fee0899184a69b09e49a653f980ae08e29c9c075083a4e4a9f7c2c327dd4fce22484b127e54fde1618224a66714ac161933304494fd633b84a6a7e7129c245841d170d4fc62bc85aea7df067c8868224a7db15dc20753eb8b0210429f4c159090d4f9e0b8816903d54f96266818509a94f8e26684d527c3061425753df8d9e0d2a9e9c0750aca4f4a9eec53d00a20faa9edd115033e20c43999110a7b30d3c12853d78cf21ada957c53f255d4f5629e855aa7a7107c20153d18e6a048a9e7c42507c54f3636c86d3279718ac35b53c9811602341d552cd8c964b329e3c04104494f1601c80331b214f0e14c818b07491d7611c83010ede1d729e0c02501811d6e3ad874ea77f20449dec3090fc24eee1dc861aa773009405e53b78a5617c411193b5860e1dc43a653b3820217dc22a53b1882e15942cc4b7980160c225bacb7516f212dc52853af9022206298ec5f726394eb618487790e912bfe3b8878c80a70efc57f4011841a01dc0298010a75713fc286862ca7530ecc5a853a78f4e444a9d2c7a507c14e8e382872ea743199c32a91b6a73f057c8cf539d803a02f29cdc017004a02ea9ccc3e3223216529cbc5670b320ee48b651158bde44529cac6550c314e4e2458404a72301a48bf8558a71f0e3c992538d900a15629c5c53d0ab14c0e8979302a71317f48c2538786de25129acd35904454e168aa83e0a707010493f8220a70300d41f0915500d14dfe020935ea27315bc89c916ca6fb141c2d9537b8e424d929bcc5070b554dde3859178a6eb14bc316850d0b554dce084831ca6e304f4964883d907a05829b7c5d30ab14db61b68b4ea6d715dc8a253698a5e1acc316536783261352230c49508c14d86020936104454d96028806aa5f700f40af826f25f54d8e2fe918aa6c31d3c3859312a6bf49fc111535d80a2057c035534f807e0f849a787a0a6b74d443f64827885e209a9acc75526af1e9c1f15355899a125423e535380d2088417c8558a6a314f43a7934f8e164d362ee8558a6971f5c400534980661fb29a3d25f0ab14d162b3874aa68727d41b78b44a4c3148493087eca68344bc035533fa25e088299ec7ad0e1124561b88914a67703d498d5339807a057c98d53378aee450a99ac01d01754cce3aa8727014d0f9e29e83e6a66312548a1532f892a133239dc77f0e760582996c5fd0c594cae08a860906394ca62bb85aaa41f02449075327902e164a992c003000a0a448748308a6470dbc57753218a364c7e2ee8594935f14944d7531d871e0c2298dc12322161fb298cc53d00a20fb298bc03d262b048c8858222a62714f48bc44538bee040422953118be21862987c5fd23354c3633687fca6171dec3c9530980820f6c9168220a60f085c10a82e888bb117423e53058e02179a301c6070c051a8e33686a2a1c700ac8e990e2a60700f410e530185d60bb414b92ff8482145a32dd1bd0cb54bf636986df0bcd4bee035912f04454be609e86f325ef07ec8fed1fd02c14bd60c786830955033606680cf00554bce0bb92f18cda0e62865c6d521960bb2977c63902860d2a976c4c303594bae09e863108e54ba6181860d06754b9e715826b1f394b9629683e08e830ee43a052e3a5c609e41358f68a5c737ec1368db2a5c31fcc3fa88391042196436485e0a5bf) (ReplayFast.packedGroup 6 0x238c008940b001e0f3c28f803b0846028407d8d4b1ab617bc1f1879f01fe1d2c105821119120c9466940ff8a7a34d207dc4230076004428f83cf2816135c03a819d1ad603ec424879f0f521e8438387ab0e461c2c2028403091a09e469c853d00a210c407f83ec833b108c01d8d63272503eea058c008143112c471800f0022502c07d8d4b00ea3004a0580e5014103fe2ad806b0ca2194c9a592ea8143108c01d851f07c61ea439480a1034a341a07dc4f90896238c00784230076004428f84d707c61e7c3d487cb0e521a2c6ad8bfd0d221154005800901f603fc50785bf033a1f2406f938104e609ec6448c11865633aa3e4c7c9086d0676211803b033a038c0504691884600ec28f83e30f3e1c1c34893dd1a691eee027871384ce08e2348c42309ae2e242df866f084600ec28f83e30f4a204427c84b50c26194432987fd10021fbc34881c909d91a463e384368d17112c471800f084600ec008851f07c61e7c3e58c6f0d1633741928c9d18221ea43ab803b04e61fb2345c4f911c6112c00784230076004428f83e30f3e1f2c2458455089e00243d0870b0f4a204427a868b0d22184c34c8bf30a3e09cc2ad46918a3e0f8c3d487230caa1a440ac816f17de09cc03546918caa13845c992f913dd1a2e471844b001e13e4211803b0022147c1f1879f0f964794008865518de047c63c832118f5047e192832b1991003ea0580111a3a34c4690851d0bde1a2c32a8ce30866003c08f832b1901003e24583d327261eec38987cf0e8e003c22a44338a7a346208fc0110ca2194c01c85ef0a3a2fdc139811f0fa21d5c15c8220823f15a426b856d10021f5c3fb848b083a01d427084e5089e1154004814101fe11d408f84ed08662eb208fc19d01c6047c050468b9a62502c69085ef0022147426b8d7b1902082c34584f51ade20ac385826d0ab51a2e24585ef0a3a0f4c9c987bb0e2620443e787470c26113c22a85390a7614f43458691028248e26bdc51d1af60c946664d7b8bde31bc3e588291adf184c34c8cfc970b138c27094208897238c2254b7f89ca4e042ac80dd0ba6111a225c44b00763492225cd772816357c008851d1a9e01d466b8d250832138c27084e5170a2e1c5bf83e308960fe46b7879e99af082c1088c91064a335264ac53d1a79238e66b8c9511c634926b7c7ab07a635bc20148e3883200ec008851f282e357c03a83d309c613842728b85170e2dfc47183e308961e7c6b7c70507ca34f26b1c7ab0f3e0f8a6a9c1e903ba1394694c0ef088d325666b841d01223252686c03b014e1ca43d483e299eb15e42d64cd78122353c68e8423192b07740f184e1170e2e2425b81c314a931be24593b28aab1c2c2aa4c438a5a4f1a604c4e109ca453a5c0c1c1017d283e27084e517011f8e41c87fe8f17138435984d2823f509c03440118022138c08f8159090e198c67a401189c613846bf80111a5250a42948d53082a10646b78c43099e13340c981bb0d0e31bc01f870d1ac60f648ab919519ae17a46bd470d8bde28548884011802234a2248c7cf0e19004600880351811065e0ac92688023047c0ac92691afe00442f781970a520f8c3d288110c261244343943d1add124624586952872354a008c1971afe14a41f187a510221e7c3b887a9023e138c26b84e11ac60f648ab8cd70022502c63740118be21cd429483cf0fc203d430d861903de05e42fa8309060e12f424883b902761f743f1877d0f161d0c96b80112491065e6bf852907c61e9440887a90e6a1e7c3b883cf023e138c2708a0f1ac60f648ab8cd7042217c464a8d6f281631bc3f080f50c3207bc0cb83071a1a130c30d4d0d89c6135c27084e517962eb40a192eb286a1f543964c959afe1e9440887a90e6a14a464a868709c613841ec915719ae502c2688c6f03261f8264acd7f09c613841ec915719ae17c408f8159282a184a507cd7f0a520f8c3d288110f3e1f2c08f81590bde113c22a80f7141e343464a861324d3193c8cc4d0d823e056436b86e106d6502264ac11f09c22ee45d2c13d03f61bb48ff9200941f35fc29483e30bde1e94408861b0d32343208fc11f1ac62e94a19411f974a35bc64a8a0f1aa634a420b84e309c20f648ab8cd7281631bc01f80f510761ea439a811f034634325d2cc95141e354c69484170b0a2e9436e86d709c21334267819324d2310c0dd8c6f0d6e00fca0b883b170e358c3d4844b0e6a047a934c4e1099e133464a8d290a4a283c6a985650b0a01d401d926905923432a1bc6dd0dae138435b84cca8371c3c3d2537d89fa4df264ac4e309c232546b1940b08c6505c63780f11afe34a48eec529233d35ee27084cd099e34a434381930a52186c8ee87e0992b325462184e11af635fc2f7941b1ade13342678d290d0e064c0dd852918de00fc50a81269af735ec9e894339ade506e5078d530916283c6a984e1170e10546944c959af6283c6a984e1192a4f446b7841d282e358c2458b86a7a31acca1e4c959afe32546b793d124594fce20c83e2a7a3502c6b185ef141e354ca1984e11a52106401d852907c61e94408861b0d0e04c4268522d812232fe0ee81e309c2506a64acc95006e32fc6374c959afe325465fca0f2816358c6a986dd27e532566378d290342283c6a9841d106a444c66b87a928621cd46b180f7023d2ece1f1922d278d))) (q (q (ReplayFast.packedGroup 6 0x87c42cc2b719f91f263dd864f001e00442708c23266e09b4020852104461d543a787a70e160f8c2ad80ff27a2105464a47bb8f761c9468c801117ee00cc29082230eaa1c848cc912b17ed1eee39280110a424dfa3a3c7a707c11c9613680108e3b004407d8c4d0a42316c02083e10f521d5c2abc26d04450fde27084e50106104a07dc48d002203ec1fb85570e3a31cc62d851f282e319c0ce84e109ca453c6318565082e0f541938c51042217dc3a387a707be2f9a38ecc5b0a3e505c63383d50a6606748d382d10d660c9c12985b10b6631442e98561042217dc27d85588aaf12341fb85570e3a31cc8d38385070e466238ec585286e03ea2abc011091a0fdc07d86d70dc2199c63a8c530caa1384272914f18c6155c6398c750dba1b5c27084e518ae1adc34b8bb117ae0fc45d1455798ea314c32a84e1234e094c19b943118ce17bc266851d033a1a1c30a882b26ee316a246c0fb07ee10c60dd84e1099d0fde0078c150656309c1e28c2a823f083c28d934481f71b7436b80fb0d760fdc07d811f066210c46c18d770d363452218c4310d2a1a6468844319ae61a5c685411f87ee03ec00780110dc61b7436b81e30bce155c2468431187e35cc16585dd1a1632f41d58b7b078a0e3c08f448d8dc607a42708bd50bba311c16582ea886312342ee8c471812502c218448d89c212322abc6e30dae179c00886e106620cac33385570bba360c67b865505ee2cd22abc55709c22f54246c48d17b5155e6b98d7719e2177432a8bde891b12cc5ca44319aae122c6b343f798d603ec639800f182a004437186dd0dae1384272914f18c6106c35d85e70bba2e5207dc00f0dba07740f184e101f630546358045266e0b4463183f7064e31441d481c118ae0304a0b808118ce313c245838f054e2bda1fbc00f01f631d460a82d1008a31ac36e81dd03c6070462b80c10102313c1d5848d07ee314207dc6dd0dae03ec2ab83310d7210c400886d70dc2503c6828d5b0d320cac3338ceb0caa2e8a348cc23185d10c607d80110dba1b5c0ee81e30dc20c9419583a90cce10c461581c31896309c32a918688631b5c370832b0cce1b7435c855701f614c400884e105a216cc581850d0af22e142188d15054e331a218c4e1171a19542188cdf09161a645cb455781f6004436e86d703c61b8461f8d0b05a20cc4192832b0d7235dc1d4866719e219545b28b09076e2e8a07dc53100221b7436b869107a603ec61f8c9519ae469c1688331064a0cac12986b91aee335467885b10b6614742f886550ba6158427d855681f70cc436e86d70d721a4420a80110dc21384195866701f630ac6258c2728161a6432a8c3b09162f5a07dc53105a216cc2bc80fa8d23503c00886dd0dae1b842708d4f1a0a0cc419586b91ab6199c67586990caa2f742598bd6891b31d400886dd0dae07740f186e1063e070462b83ab2742314a1fbc6dd0dae07740f184e10d320e3c0e086b916e903ee0f186dd0756004436b86e1196e349467e8331064a0cac69886670d7233346718699071e19545be400f801e50ec37181e905d5015629e8d42801f0044270800f00aa03ec01c83f70572112c3aa87270d22355c26780750326123405346918022148401c82b908961d3c385826d0bba1a4407f85588d23107c2b280750d210fde04881e903ba1394694801108961d4c40887550f4e00e4290940b09c24f4426784cd03261a1c2d383f727e6352c6ad85698bde186a1fbc44b0e9a0ae401c8521041613842728d1d1a4210cc6988cfd07a601d42f7874b26660fdc1f98b0e889700e429082b904da088207dc0fb007600bc5fb40fb801e1f2407d85691aae01d4008844b012207a40ee8c0d01de09e4072893a889713841298c0d01ca112c034871d0e4a1eec04f4569857a344207dc5690c1a0154a0580fb10b20af463e485985461b740f186e1008e14c406183250752182c42c82bd055232ca42cc6e303d2216412082ec81f703ec0488d529003037422347d782020c2207dc05501f6200420c87d681f7015407d8801990233f41e2832b19c503ee02a80fb0faf322468283c5182103ee00780110ad21474258943d0b4e2c1410086fb24021fc439e80fb001e01d4a1e80550962078c192918915e64fcc8e387d68ad3015400786e30dae15a42f393d1193a345419583c519f11f5e94580a68ad3003c02a87c90fae20042b493d11ab5200615e8d15066231f22b4c801083215a2400d3d11a6115a6008851f27e61ea439485688faf32641988d828f93003c00886e30dae16142f387d7083e159403a851b09c20b0498f881b0e4e1f223ebc09103d207742ee80ef17fa03944c047c9814e1eee0c984ce8aab15543d0469189c21d543a88727102e029c2cc868b83261a1c268454d8a9a1d2a309c53f0f7515a627084e5099e111c0c980dd0151123620c8d2c88e31484892444b80a2350a218cd6b0caa33b2202c5790541100e29e8c8481f73204644841916010156916800f8022238c0078c6318ea31ac62d809103ba078c0df805518d610742708b8680ab067428e803b285e1e94408879f0e0e0f4c27184d709c2122c2468c6707b2455c62882110be203ec32886530e9615a41fc88010fae100c238847300aa0faa201c4e309ca2eac25b8a62833b14f462f40fb8be2184c34c8c56814305bc8cc400f8896) (ReplayFast.packedGroup 6 0x2f8c1f087a90f421c8c3858570876f11b41db448f833e04921dbc0550a3e003c01b83e10f421c2c2ad864f076d11b621980550a3e003c01b83e10f421c2c2ad85590de21ea4391879f0f961c1c2ab80f70c1a135c2df8beb00a24f749b283ed270216f40ad815d08da4b240638837107e1d0c3fe848f0be611522dfc43300aa147c007803707c21e84385855b0ab21e7c2ab80f70c1a0fdc1e8827d0b7e1bc427184d709ca2afc56185bd08da1f8c96445bf8f9617cc22a866f11561d2a2b8c0550ab6193ca0e93648aaf0fe4219851f282e183402a8c3b001e00dc1f0879f0f521e8438387230e16155c2b8855b0ab21bc4600805126ca0fb497592c90fa620da2b8d41704f230022abc00f006e10cc28f83e10f521c8c2ab827b1801155e01b935d18010fe621983f90aae00fca0b8c010a3e0f843d0870b00aa014413c8b7e8aaf147c07d871d141e502c4718d67191a33b4020827126b50fe630c83f90866147c2ab871d141e238c1948c9919ee336c02082710bee0404111936106e24ed22abc61907f2147c01f80f707c21ea439a8757024a064c2ab878b0b7e088c2b845578aae326230cc3f90a3e03ec299803f01ee0f843cf87a90ee21cd4193812302b218648d3915319b6344498e8cc28c3303ec01f851f07c21e84385805509c6094ca0a855a87f30fe4471871d01ee238c38e803f0a3e0f843d487350cc6138c9f481228b7f09b42b8cc91034631f21fcc3f904ee134613c8bee87f3147c02a83f9269e03ea1fcc4330a3e4dfc1fc851f00aa0f843d487a10e461c2c2ad864f233205649b28bea87f300d40208bea87ef134438e80fb18ee502c656852107f232c41fb85ef02b2329c581926923c90fe6268871d01f631dc29088e3194209c46538b0326bd0fde268871d001e307407d8c770a42082c21983d100aa32c41fb8ca104e219549b08ca687ef502c6568cb10bde1b7427181e309c213941b5816f13fa46644ff89f90c9e0c841bf86191946327c1d489d31052277c977874b0ce20e3c3be83f907ee16fc2b844d1972a329c28f919f176232b426885f7193e2f546588433194e2c0c28f83e10f421c2c0ac91990c9e198c9898ca104e20c9c63b44d197aa32c46538b030a3e0f843d487350f3e1f2c5d88cad172a138422a919f024a05640c98bd7233232bc31384d097af12dc25d8b8897ab329c581851f07c21e944088bb1195a2e542f78197a33e065c30c4bb1994e138c5ca851f1606505c8ca8cb10bd247948cf864f27d12e5627184e101ee03d46569413193d2c0e01f804101f631da3fcd3dd0e931ecc3aa46e180624d722ecc6d709c61b848d087f8886710cc28f8d18886734641e78bfb10921e84385805509c610cc243864f04f245e2219c433190a03ec5818159233d10ce5fd80550dae1b8410d852104e6176469c84331a8e1ffc6a18b95001e30cc3a48ce70cce0a1c32a8aca972b17bc0198b0304464c543a98159102249a430c47ff806614849a682bb101e1d5c238443388661c744718ce7078a3402219cbfb04e62c0c99c8ce708662fec1398b0300664c6a2ecc5d9282e351a2ecc4e309c20f648ab8ccf172a2fec13993490ea620440198b03276e1d3c385874d0ee217c4290805509ae186430d933b0ca6194496b85f50efa1ffc2ec8558972b502c38e43f78ac215941fb8caa960703dc07a8b031a721824667443382b210ca587d34704452c0e27184e101e203dc2348d388a9f4dbc223443389c6100e331848680ab10cc58184ef00aa14f42018d470cc6507c1918cce88072c0c01f854f080614f429f80550a7614e427784f723ca194c01f83e10f4a204430d91e509ae2c3c3ff877d170a0c7c6674b85807e0f843cf877101ea0c1c96b919e961f1a34680454f89de13dc2a74b038a7a015427784f701f61c7420188e30082351c2a7d1e507c2153c91740ff8376133a02ac53d19ce13bc02a943117f603fc69c843301ee4e7a07fc0ff00aa0ca438e47bb941e1aea07fc53d19ce2fec13d84ef1a8e1eec07d84030066088c3a9881101fd1eee36b86e10cce0ede27181192342121a0cec271044503fe27784f72729015629e8055033a03fc0188bfa81ff14f46738055033a2fec0af827b01fe100c8d086dd0dae078c37091990cce26cc31382270752340450389c5076e277a07fc53d19ce09c427782230e9e1c2c3aa872100aa46840ce8bfb02be4664327855f05fe01ba02ac1e70dc20d9429f853d19ce13bc29b8119091a100c138805502b22fec01982230eaa1c84654806b00960a1c12840558a7a339c08c848d080609c40078c3316061eec02a80ff008210ca07fc4ef04461d543d3843309de138427283e3082e453c07f4b038dae138c37087f98cce121a3a4c4e1266e1fe45818a0f0dba078c58780111a8e03ec28e8c851a6a333c65c820b07a617c42b787490eae2fec5bac27326911fe65818a0f01f6003c008853d0806351c61980110dba078c3fc8b0f8af20b3c04083a905411fe629e8ccf09c24cdc07f84f709ea32e403d8d01071e0ab4148932521ea1d343fc4b0386421c7257bd0eb0e31298e28685010b65283e38e80fb001e0044270940b0f76323460c933727a232246408c910a3e10541ed879f0f9631bc1948c7891c7198c05047c98e461ed23ddc0110f761f243278521086609b42ad880f0eae)) (q (ReplayFast.packedGroup 6 0x177e84290370caa09dc54a43938726177c68082bf0556350c6948f4c9a8708bc1c94d399d26105c7474d018bba13fc583822f0a6a340466dc62b19b534d669a8f7f083e392269ac425082e3932680cf6f084a105c72386531ee5177e1c985df1a0214cc7bc82a71eae34a617082829a2b106474d45df8726177c6804d11810202f22efc22f0c1a3de41c3837b070a18ac1918cdb1eb6177c6888ca105053446141836b046e0b847ab838f15fa26fc56f92d7195318cc3bd8ca89a030e4c117853499ef4e8c0924ced83ae07840774cc9a14642ec20c8ec487270e4c67685dd1972098413c8b8519920afc1558f3f05c23d32664cdb519ee13fc3158cc9193e3d0420b8d011e8933de36d86d50d6e2ccc34b8dc4997313fc5498ab919720afc1558f6f1e9a105c3c58d011ee533b61c98cf707263de428c8ced054e3d5c1708f490a7e3e146e186131a0e43ac17c938c9a0f00d457bc04f0c262bdc0344ced8db61b549e58cec9a031b6c21d93c9081d33b61c98f790db62a5c66e83b3150a0ea419183930a69328e10281bc970b0bc458343938db61b5429986b7072617745c282bf19452e161c985dd0db61b5429986b7170a0aac66f826104f237241708dd699bf2ae42c88ada970b177427f8b0715262ccc1308279170a3eb420b84251f5e194c72b4b85960e0cac66f8c9915f619b46ff853309fe14642db8417084a33b43478d011c6e30a45c28e729a03194c7014ced9d3a41d4329c43b22890e4e36d86d50a661adc1c9865319670bdc6764653865614648318f15007e0f843cf90eb1966418c1958f15007e1464299908507c21e94408879f0ee2343c2db823719be326480185f101ea194a1c9c6db0daa14cc35b83931a02328e64f8cdf1945340668083929a0b17c48944d018db61b5429986b719fb0bf436d8a9707662a1466e831f0751337654b83b3150a060c655439399ba2a4c831832b1e2a00fc28c83e10f3e337487585df072632ce6598fb287270cac78a8533210a418c68785190b6e08dc1708cdf1fbe3264542900307262e162f8803f225219443678b8499f31dc41844653a2520c24183861b0ca618cc5c2866d0d9d33de13c8dc299db0bc4675c3bd15b5339e2f880f50611337e18f8ca099bb09e47044cdb8db6327c599832319af0ea41df81831471333e9fe83e29993327c1918ca0998f1e7c661d0eb0c2532e665c82bf057a394a65cce4705823de2659c6131c1132c60688cad840a03ba268c0f509a1328e36d8533063e0ea40c18cab04c209e48b88dd30bba328a655ca97077e2872654c8370cad329e9438c6699471a5c5994b038db64f241d4818f0ba22c0a650c6db05c20e9a64fcb3307662bea64cc50109fa0d3c9ec801f06391afe10a86be992b505c9fd4c8587a644e263ed30721c531de8b99300862f086418b42b5856a427218cc511063131d628e939498df148c9ed4c6b882e5002633c51b2699317e29293508cd712d43354c5783ea4bb21edc52507b527f60fa89fc8fa714b43e945f3896e17ca629c03d0445314601d93f2989f147c8fb4c4b807650ba61dc525276130ce06b90ca985705f491344e989b213a25ebc2b517ad090e0a8824288e300cc2384c2784ce4aba1c0c1490701308e02093c488bb190c22e4c1d87724bca427c3cf109d21261e78848905f083c41748258416209260ac6fb2189123608c848c982313848724c0d8a3e0f7a600cdf7082e37ca5fdc5dd15252f6e971826904ee37025ebc0730ace0a3a5eac4950821067628f804103392ece319834897630a4ca014b95810201f41754b7f804a005c07681b901750f6e20b83da960715ec209424384860d9a55fc27525c52ad610280cf03d50fee07a83fa941f14fc11c49ff83f205824fec4b7240127e610081f91425239e4738421082e41ba473d05f08364172471c1f703f62642455c581011a132c20845c98b92145a3ffc0c70b7a10e23f1c08b093a10423e9c04117651e2e04082a08cdf0c2c1d481df06c11866101922b016202ac0a281728be705e40fa81ac8b7f07cc92b457186e20dbc50945578de64b22268c5f1060d123e37981fb24f64baa1fbc2cf01790ede1db85571a5a283c1db84d119021484a0b8d2101ee00f41fb8c2f27de33f21fdc03d221a088a1fbc3b709a23204a0b8d210aae34b4297848f007a03dc290820b086601545fb805107ee1c643a6880526a50fde219805109c24cdc68e83f7042a0f4438387cb27ba1c1403d83fb07ea32dc22a88e7156a15e42f492fe8aaf0edc2688c8100aa1ffc5fb44d181f6123c1db94170866348407b8bf700620cb4671815f26ba1c7c3988122891f0edc13c8bf687f3501453443b78a3e0fe42ab83b709a209c42478c7d1832003c01b819f23e5135e8b28124891f09ec28f80fb007e03dc24744d1876e155c1fc851f09ae03ec01f80f709a2123e1f087a90e6a2fcc2478be289af155c1fc84330a3e135c0078a0f1832311c020935a89af147c01f80f707c21ea439a87570446135a268c0350866147c9c2935c876f155c26888e30e3a03dc1db83f9007e147c1f087a90e6a09b419684d79832123c63e44d189a20ede1db804107f2147c1f087a90eae135c2258be289af0edc020851f08660f843d4875700aa1e84385855904420144236c2f927010ede1fc84330a3e0edc60c80fb007e) (q (ReplayFast.packedGroup 6 0x20ea934c18f030e119a92bc03308e2014489852498e4201a291cc80521d632aa917d2d702764a92916c15506cd48ae96b8ae2a3cb010411151c58c5614d24a5c2ff129545d636d86d50d753eae15282bb056e043c10d828305c23f7a66fd3270ea132ae2a193f88f8f1f1c21c4c9f86060ea2591c2ff1289196e85b8ec10832427a087c10f07264794087895307262c8c5498b0704d209b432d8b851391196e595865b196228e232dc6fb0402130490087fb0f3645d41df865b166530760f983bf22c52c8e17e8953021e2a4465c8b231f5e2e161039274964749d410086f903b2081450e84c124021fbc3c18a1d164647cc66f4b238dbe0dac1b78fab06ca47cc181830b152e3074542410f821e0e4c15282bb056e3f7c1708fb304aa0bdc564410f8726043c136826916460bf459582010df6196e36d86d50d6e1aec306862509622cc432d84e896470e4c087825504d2254c17e8b2b0df608045998503164628e41df84c3238a0f32591c0d10df6080459986e3040a02ac0589205170a2bb425f92010fe61fec3be879b25de30545918c9f0b6a4aea087c953152647cc2e88a891522024436d85b7152e043c50e8cab22421fbc3f887c30e7a17cc62b8a8f039e05d421b83ef2439043e2e88a890402034437c80910a06140427f86db0dc6081405580b1197245142c484bf24021fc43e0842b07e22a3c0c284af03d6043c2da9184a44f00f411052058dc6439c95d81eb246605fc124802aa3e71b6c36a93ca99bf287466f8cab1af644828f2c2b705760ae474d4cd78db61b8c36a86df218a475a4a9cf9b19ae2a4c17d8952a38f00041f151bd978a0dc45a651a186e22a82507d0eb141d46661788379136d455e02d825084c3455c6fd82611b8d455e13c825f1f4d34061788d00a27344e48ab519580ae283a892c08301793e5617a89949ca73e1472984191f293e6e17b9124815302a47ca8f85082a3e6a8b8cdaf04c237028aad15500dd431602d90c4a2af3d5c1548e529edb034c7b651418a7e184c89dc7590ab144e616082ab1c89427637a81f9213944ae6a98ad2a24b0bd4178893e95ef00c457b510d8c6604ec89b50e58de6438e0fd84ec9f534aec0588fa88b1b163458450cb882e0f7a3d9c7610f6644d2862c35504a136ee20b8dbaa1771df4977509da5ae4c2c1e6505d86e226f282cc0311b6d3ec60fc8d529f5f0bf44d64fab85fa2a0a7d4c1e5028a3db604082e69eb7081451b4dd385fe244a6e4c2011aa5360e0f280ee9aff46b46bdd1411829354e37d8cdba40a3052581d17f00d1208617e8a948cdf174422345df85fe255205cc02501710e4e1c988210bbe2c0c15f8f7705560afc16086d509fe1b6c36f85330cce40d474c8fdd0f160b847d8825d05ee0a1468083710cde2a82581c3931042177c5818cdb1eed351e0aa823d06cd336e1e28f68870308f41c04b038daa1b6c36f85330d6e199c5818b331662336c81a8377045e2a4a66dc697078a4162581cb03045e337a581c589045e32e22efc5df0a663ddc15f8b030a66336c7bb4b038bbe351c6a98b029adf10ec2cb4b038a663e0c7bb82bf0c562c0c7284d538bbe351c2998f77057e3e0c27f86531f26105c3158b0a9a8f351c6a94d6b85fe25226a3c5331eee162415f82830db60efc1d98a331a8e2bca6a9c5331eee162415f8cb88bbf177c29a4d438c661962054c0a91f02106c7bf40a9882e10847c840a58152000c0524c6b806a31aa67ed13b2225337e17e8a9699af0bfc17e893299730bf454345df8db61b5435b822f0bbd31ae034915507bd30368de84ec9607109458545df89fe0cac60682c1057e0aac74c908320c23c4c7ee878b063e0e348008b030be203d48388309082e177a606c32b09fe1b6c60690611e2600fc65c8c6b20e217448a28e99084a2c1a65cc2fd152e162454348218726420465c8821078a415a65cc5331f3920861c98821045e3e72659c0d105cd208636d86d50d6e0e4c8408cb30726420465c8f9c8feb1fd441085e099731b6c36a86b7181b33f45998c9f063e335a2efd3a70eed0e4e1c985df0bba350c15f82ab181a14cc7af8f4d04ee0b841408cb8981b177c1c98d430db61b5435b86df0daa199c15582bf0bba146466f8d53050a094c1708dd71fc23f5432a855f17be20342c887a71819354e66f82ab057e354c7e74cdf8dbe1b5433382ab057e177466f827715b20dc41bc8655154226dc7f0814905c20d9a66fc2ab057e17747e782e11f42098466f4d438bba350c2998d6b1ebe35bc14086db0c562ccc64f83bf05c24ae451c4d6f8a6635ac9718a929ad714cc13b8a93050218a45988371047a2bb26a1c5dd0daa1b6c36f86b70cce2ccc5988d43078a327c34b83bf1eda28e411792b915260b841308faa9a8717746a18a93045e3dec32a8f5e9a8709dc66ec2791be1177e1c985df0a6633722efc5df0726350c66e4d5b85c20a026a1c22f1a85354e17082849a87354c15386db0daa1adc17b8ceb04ee350c1708fd29aa71b7c36a8667210a40dc32a8277045e340617b8ad88bbf0e4c2ef8cdd9ef20f147b545df845e1b7c36a85330cce1b6c35b85df1a0233746a18a93078a0bfc7d490431a0e37f26a3c2e12571350e13082771f51337629986df0daa199c2ef86db0d6e0b841d58cdd04ee09e46fe4d01993e0bf454b83b31509) (ReplayFast.packedGroup 6 0xcec3ffc623166915b60fd8d53046e05642e385cb0db61b5445c92d7086a2b7c1d98af10c464d2221ac313194108360fd86f709b2177c4a58b230c664b1409d8883137e47f43f987ef041a3eac027803110721f0c3fe87ff086a01a46a186570bda15b443187190aa2152c3a542e3a69608f408786df26a64a441b1821705c60c3c1859173005248ca9a9c37b26950f962f483e4a50b08641ec86090a2d10e60fd92c7246e47f40188069009a01440278438919b4a144df48819102221428b48c7919a234428b48c5918a231c28b48b9a6a645cc45c89bf11014d4e44289bf11794d460d980c0a69f0c3c1b253398c72050c36d86df0faa1df499c534d861e473a7d7c1fb0e563ebc3f943e58e561fcc41c87ef09b218c41f292c90cb21ff438f851d0d1a1c3a432c13b03f621929a5c5c7268b4d1458d53498b5e1ada9a2c2fd15154cee10b821519650f960fd872b0fe61f5439c8631027a11d495f816107ca00c4034533988e64a6422483030c15219627692370fe6097c85d486190ca218428b53338b8e4c9e2e59325821e16ba5edcabf17b510b615f82bd08594c7e1c2822f050d4c7625f8b1ea63711242575315a30a12ba8d0c4af03be11f2836c1fb027646823acd06d210641947da8cab0eb24c4a985c3bd1b914c0611b8280872f19b41cb515ba2b61a8a97fc3791f61095613682551b9d4be66df826d1c4d49ce1df8a36a27309e412f826b1e8d43868709138a40b1e5c1e651ff89f64e2a8ebc4cb241520f641e8656a3570dac143472b8de613b2074c72b01d146868ff91cc821f171c08750fb82aa0da2879d15b280d3db67b692329f5f04ec39c883902c609e46a14af795ee47f23e4c05126321f240344fab8f6632aa367c6390d9e4bba7d4c2f512392d761bc836f16b9335e26183bf1afd28461bd833c904308f409fc37b0501043e087813f10420bc4564499b8df6080437183bb098248043f887fb0e7a1e6c0d68c1502ea43ec8d04821821e2c6a282c30b2311075e7c1826b1c25043e17b813f05fa1be40eb8953021e14c429786d50dbe2a441008cb90a0a3ebc410866708fe0dac5468883027a1fcc39c877d13fe046419d837f06064a6454145058ba232cc2cb8a8901a2141428184ff0dc6081c93a8f6d0f163ea404885850a021b6c50e80c10982005c90087f10f8210ac1f8899b151d208617b813f1042254c087852f0ba20bf45448a91197216c410081d70a62161436d86d51f5e0de44418d530fe61fc43be87c10d7212c45088a1d040a472c93a8a8f01220fc42154a1185ee20847d7837905fa1b6c36f83b1150a284419a83a90716077c1b44a1186060c2c541870982762eca08dc11b00d21c6c384499b831e12bc879918483af04fc4a985d1021e14bc27e86db0daa1b7c170899b0cce0dac2d882f705fa1be465c8a89152237240eb86b924ea335c04881b3142228724cdc13f12a60b842e8810f0a5e161428285030db61b8c36a86df05ee0bf437c882115122a442d88cb913363ebc10392750122284450e80b10156051435c81b323ad28461008585098248043f8873d0f8216fc2158a8507e2500c547499b84021b6c36a83791f62220c35c87f109621f040eb9275012210ac1f88a8f2806472c50841d783ae08144cd4a11943a0ec4542499b943a0ec41d58a8487e702c40559204827f174409f844685cb0bd44ae413f821e14c41438387133604fc0878531050608fc172823d0a620a0c11b828706d60e141f989c314220eec1e383c914fa29dc96f89a694233724508909d17b13d6e37989be9387275c5ac8a4307763ec24dfc1fb25bd266e17b813e91071bdc276487f8dee139a1f9c20524ea0fcc243413f8cde043c09f8531050e0e1c59586fb0a620a0c11e8237050e2cc41c289bf139104fe0878531050608f417082870ba20e1c09f43f38a0a140c939413f8df216c42988283046e0a1c1b5852f0b0a14644cd927501220e1437c836b027e2cb44e589f915de13b409d87f30e721df44ff834502320c0c19d413f8df21b6c36a85b71eb621fc44189bd1386271c4e0863309be08046e484ed0f8e1fcc3f787f10a961ae43be88390ffa1f04258834b068e195c2f6842b027e0e441f993ac9eb72c644dfc1f909da1fcc3be92d715c9266e0eb8207040a266c7ad8b2d147637248be91aa9337271c4cd8dc9076245f44df4f5b840a075c0f68fab1eb62bac96b877b0f260f341d8917d15f13eae6e484ed0fe645f43be92d714620ec456f4393899e1ae2087c50507263eac08752f38a7a498291cd23927154bb60288b0396064e2a975d0f702ad48be1ce81ea8feb18cc1b986588f8f1bdc3fa84ec821f2c6c282810f07261f1c10d8287070a27123e3c5050726086c0878287070e1f1a915cb1f097e2c023e3c1f90a0a0e4c10d810f050e0dac14182370f8e48ac596823d245e2baa915c21b05060a1c37c836b246e08f409d8ae48f8f14141c980330cde037408782530a3208843aa872100d20144026821b050608dc2db922b165a174411e8b1115d64b5c3e3877ea45714141c980330cde037408782530a3208843aa872100d2014402681f90df2086c14182370b6e08f42e8843989da1fcc3f7877d0f8610e49158b12a55f00cca1252a58df648da943c11103d5435e86b8e8b1cfe105c74150ed995643b4417527b882e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec87185cd0ff61e6c60a83bd10c62f7a172cb1310e2171c36f842d08922d7436f8871085a11241298b1305ca171c06486db0d491cae15f82a71fa51a9606e811b13863ec446383af1675046e0fd872b0fe620e4379811a885b2c941c580c91626171c8cc810f03f60b9406880dd085a081407791510d4a2f6c895442d83f61cac3f887c10fe620e48cc86f3138604ec96f92c51f5e350c8fe8d0722562ae451581a308592c9658982e5164a21c25d9c2ab1e992c9608785c70b9a0c3c06486db0daa2c948a88bb31943188c35b4bb3a5fe0afc15b8ceb1b8609e47ce4b2581a21b7c07781d906d20b84591d0df1cc9231e18990cc90e7188c30546a58192043c15f82b70b9a3daa172c5c701922c4c7ca8b130b8e03247d4887316261a942e380c91f36231c17246a596260dac43880c9021e0bd42e3930b132e188c3524b1385ee0322439c6df15fe1124438c871021e4cec8b985c701920bdc47e48718b8e0324087887122e603242e3887290e30bdc17a887090e70bdc17a8872961b0bdc17888b095ff171c4a94af782aa4b342e585cf0dbe0f649429173042a0da2574c6b30b652b9e095817295c70df49a64a3188b2182a507d403099d253e1c281310c31252e5868b0107e22c5a46ac13b0c6620f2468caff0785233e36d86d50d71233618992829197445c24348c78de62332460c3b31b9122ee2b985ac9173060c45bc30b07511ffe10a821906c51a9636d86d50d6e17362b985ae8b9317342e4468d84021bec1b884ed0aa21fca2c6c3130751032606485c7163515b68398d1520c511261bd84488aa320e499c860d259111d619686b6889308f42a84435870a0a121f2c043026d03260648b1885c700d43e440c9a696043c06482e3090a172c2e7848f11010b8e06482e30dbe16dc36a86db021e173c2e585c726960f9421a856d0402220c3f8881f0fe61df43ea87ef01a21bdc26c934b04a6171c2e5810f0db616dc36f868d13962c9490c863902861ff42398b09089211d41e287ff0c161834311931d166a163435247ff86060c4c1a6878b046e32ca23ac6390faa050c23a84730efa17a46e492ef253232ac08083910ebe1dd4184468d9072136436d86d50b6e18cc1b887fd1b92195c306868d26724d24593456d8dbe16dc36a86db021e173c2e585c726960f9421a820111061fcc41c87ef0dee13649a585c70b96043c2db843915de2b9c31887fd0b5e2b842b683c50ffe2bc4431c62310c31b6c36a86b68fff220c3f8881f0dee162425f87c70caa1a922b6c6db0daa372432b860d0d1a1adc5784551861e0d8a21cc23d06f60a1221ad33b0dee136446388810a2e0e0446088bd04020dc431c88831b9216bc3f987ef10721ff432b860d0d1a1adc46a43e5a696172c2e7810f0dbe177c6e9843507022c8c31986f705fe08041b8894f11061fcc41c93390c1a195a171c0c92696043c36f86f70902272c10088830fe61fbc41c82e306d60dc46a389bc85c7172c24089cb09b2171c36d86d50b6e372417189bd0c661ff432b860d0d1a4d244e642e38dbe08f41bd922c8193032417183e52696043c21c81fb11061fcc3be933b0aa245cc247c6d50dbe0e1c2474551918222f41b792ef046e0e1c142443985c6172c2e7810f0daa1b7c591843508720dac247c6210ccd10e608785cf0b9610d40fd88830fe60bfc4a78621267110d617f886087cb11fc06442e3a696083611e83830509032606482e3258e032c0fd86f709b24d2c12985cb0b9e174408785b7110647f43f987ef0efa08345928aef118e0bfc6e48639253217a421c87fd01ea0e4467c8718841b03240fd88830fe620e417192c70dee032c91b934b04a6172c2e785d1021e16dc10680dd267610e438c8dc921d60f944df86131a850f960fd88bd15c62b9c1f28516841b07ec44187f310721df43ea87ef0dee032c8fe84d9164608344df86331a862ecc24792c908ea1ff42a8919501ea17bc3af88110eea17d430d40c985c60324065c379264503260fd88830fe61df42db85d12696094c171846b041a4cec06880c90dee172c2e7810f0dbe032c4688aef118e372409d91fd023210d4659827f116e08b4189829b066e16d42fe847c886b08dc21a834515fa0c0c1d987ff066d032e0fd88830fe61df43f785b70ba24d2c12982e308d6083499d80d101921bdc2e585cf021e233445e8ae30a2e15b40658cb2841b177c5918373041907465078718819316dc2e8934b04a60b8c235836b041a03740fd86f711061fcc41c80c91626046c57140c98b6e17449a5825305c611ac1b5820d021e218c65981fb11061fbc06880dd0dee13642e585cf0db6074446788cb15de231c6a9813b23fa48dc01888b706260ea40ba81830e2a032451d48b7a36e1e2c65641d18b6e17449a5825305c611ac1b5820d021e218c65981fb11061fcc41c877d0fde4cec06880dd0dee172c2e788b90a2e032c08dc13b258a26fc57b8d42819707ec6a987c301ba136436d88b7117607448fe92bf0062252c18983a902ea060c38a8a310193032c064811a92972b7c3c583b101de081451841d18b6e1b7c0e88139086e11f422c8ae907e22b8245cc6db0dbe0f6401488bd08fa48cc09d81df193e2eca431c1fb11061fcc3be836b0dee172c2e7823704fa354c2b68aef118e04ec1a2843523fa0c0c57e81190766) (ReplayFast.packedGroup 6 0x41746e2531d84b6371a984c04122514a8e01a9128a50316a48f94d0784ce341a90ec5ef0be2379a902c47d090d46be00b93c0a293452498a84cea2ab2ab41d88a2a96271acc2679149095e04dc58951498d66133c257810b022a0cea898c37d0292473c19491c2a23728a41d88aaaa1c700cc8988222a1c30f7c01a9154a0bb00fc8944f958c1248121c0c03d1b450b962938222827f04fc242894f070104fe36a813f0db60b9473291f30d6e1aec05a89798c4e35ea172c97905c935ee068933b0ba2172c36f8487099e34a4586847d07b211648b94d29899e121c37180ed228a446c4c84bdfa1c20322579c4b7170d2676109822d0055032e065905d139523561b988d490eb267443a4a3987620eec5794907920e28e41d78a4c933b0de44ce45718ae248741bc89d494971b6c36a832d0d7121ce36d86df10e504fe2b985c7149615cc2e38b7d01a24cec36d86d5027e08140779279016202ac2d785030c561ae414181bb047e3e540154b7d844e08bc2d7413f827e4ccc69482d296ef10644dfc52d261123ce1b8837913a104fe99d85d10b9e171c2b980dd228a4ccc11380b3015a0b3c659823d047e23cc4bc828706d604fc4df88c10dea2ddc30688fb11061fcc41c86570c66235a5bbc3d90db61b544c886b895f718cc1a349919322121a4dfc909111a26fc46c4a4f8c721df41a64a4ba63e253c2d74991a1c6133a4c5c109026d25e636a86df070e24ba475c8eb14960ebc51b49658daa1b7c497c6270ccd241e1dd83b115f523ae1dd83b115f12386361839a918308040fc81f3134921de1498313238121d6522836f135110ae14982d4827f23042e885c707e627e409f927711c6265443b887512f226444b889650df210ac450c5cf1332188c95f442b8db61b5435c91cb0962262c5ef9200827f04fc4c188c1114210aa46dc6db0daa1aec4cc83d9246d22861f9822701a24cec2e7836b11b6266495f8623066a0c546ad82e705a608fc90f442b97820fcc11380d1267627e42e885cf0db61bec49782d505ce0b4c2c2823f012202cc056842b11e6228447091af16ee23aa479c6db0dbe00ac95f8623062a0cec085860a88574a04a01802b120e23ac47984b307e2480421587c10fe1266636d86d50d6e47cc3119172925f0fcc17092da91c7034493c48c1918204fe11e813f07e523062e383f30db6293c48f89951332245447186f9125e23044b28a7985264ae2460c8c1132124be4cc8991229224bc90083bf1af5293e5be80d126760fcc11385c70db649e4963850325b60a1c170823f06d60b4c048921f2502293c53c5281830e0eaa90ec57116b543360c4921c97bb150c8664b7d87e6089c98d92da94f327e45be86ef2546458c3cc87f70e7e480453c4b7d97ba2e8c5408b7d16ef305426092810b7d29e653c85bf16ed4c6e17082d491b7236c4484a4fa6360ecc1df8a4ea6372a041d88b7ca23f08a41434c0da7c213322abc6f3181a155a848c57b0876102a0e6c1cd0731270e0ff89c29d7307d488f924690a33ae48488851084e108c84a49c38132270a11dc21704260b4a02bc057047521164229246a6171b6c36a86230d72233426752dfa05e40dc20b9030a5b7089c14152c981020b52492c3b3077e2492963c5730b554b1636d86d505a21ada95fc573250f16a428b5283903e1a724dfc6f3246a26fa91bc4af099d481608a8466a3f304c48c751a182620cf259dc30b16760ea28ccc119067924568cc83791229466648f836f12bd465699f806aa2b7004c99a47d78be21f5a8a4c9911332130c497512b825a06f288dc47923f1438e36d86df234126761b8899c939f0dc44e748db86de236a86fc41508463ada09fc227027d433602b875c9f63130c8ad4faf86164f0a7d5c52f0b553e5619d86e3021a4a1a732c22705b9360e82b8e89084a41026a9c6f90799351e37a83cc9a870ecc5234d15821604da680c13b068933e620c8f2099d716248b34cab819e01725ecc53d18cd2d660288b57806644ca4ebc37113ad2d4e01991310439090e12192dc961b07646c14aff819e054402e422b845614d2550c21704260b5a4cdc527255d253e11387d5870a0a1a25ec4c5097a2e4a395c52518d51a362bd840e8aa301fc03e81ea87e70e0457f80c905ee0bc417282070702043c2e380d12676340458680ef22e602442408ad3159e2ae4346899b15420fcc515447380fe4d4221ac4c115650e062e3866f05ca171c064810f0dbe0bdc1c0933b086a24245ec8b5922e61bd41b88481179a253c53b81f307761544902443585ca03242e382f7178a0e1408785cb0b5e1b7c1c080c905ee11cc46c83710e560b8421a447384021bec06884ed0fe61f54064810f0b9648642d78385050e08b4329809126761b7c1c082f7040e1b6c371894f0902030403f808103d604e43958371078a290c5a992db0c6211cc98d8b568e571cac6e44ae7828a2b9c0154ca1835e03025efc7db18552cee0ef8364964b009409b4b13a50a0cea50cc379098235fa422c8450d45270e26091a290e3130c8a48c5690c7007406b923285cb2c4c17285c7177d1a962e385cc8893137c986442d83ea05dc441911b07290b962e380c9021e21c458982e5142e0bc44db85c70db61b5436f85cd0892275c1b8930b19422862172cb1310e2171c064810f0dbe0b94680844916ba)) (q (ReplayFast.packedGroup 6 0x4e2a8ecd3ed0b2e475e06982eaa307034c15045fb8bf617e43725171825a04d48e951498c7a18ec28b5139844e0cf2898c6fb03fe47f288ac5a1250d442e1c38fb5844e0a1a22fc70123b618ec30f866680df117c257406d80de00040364f9f8a521f842f88a149f2f250417f8ad89e8f08541774e2d826207126cbc14902e535ee01e822322160472637cc6f05fe0bd458d4b31932a0bd45984c6f93020bdc4a643498afa102a0e6c7970f261df43c181cd06912dde36d86d10bcd2d6e31386bc96270edc00841278a5a03dc98b4121824e00140904b0380a2177428d8279160528861d98a2094ff0ecc53f4ae38a464452561c03718dd2a86296933a953719149a7470986e61c22466c6831199292e3228ae2918f19f44634a398cee475a329c64b245911762bd8652829f053c22e4a3384224eb24f1c2b3272d26c654d836d06ee2d124ccc37506ee28124bcc9b106ee0dd44fa487790ee288a4b2cb630762297243bc3b1154d211e2bd840a906728e451947e790ee45ca3e3c4c70eb31f9c3d1455b897613045dc45458a5a01049ac45158a5200fc8f1861c88eb14c40614063888a018a216c371153904261b6837716b5018e0318b85021108ee1d88b60821325e403186db0daa1b7c08486b70c4e2c34550855b1331042611d806312ca0dfc1b5897919da1b6c084847f08ea0b3419583ab19460bf45df82fd1b921bec2168bb710ca2d32216c9a70762278a11dc13f12f204242d4851504260b3403187c704622c3467686db075608ec36a80d1085a49e43118d7b0d7108ee09f85450dbe0d9411d832519460bf43ac89088f8f25e428a806319da16a41958a4b194635ea3acc2fd1b92237c1d8889e8a2b25e4084806308eb0b4c1708af6821304240318b8484771b7c28a410992f2042411d8063161a259410986df0eb211d22a2c6df1086211c28ad34f06ce15148c144758db61b544bc86b9021208ec4b2823301a249e46bd423b92f20424119821300c604fc23a832d063e0cac52582cd238233b465188c109620dac6bd837f08fe08ec216ccb30a2a45ca11dcac7239a1fcc6e4823b26722b0a11dca990762287a084c97900c60b744bc810900c61b7c4b28b0d04762e1421687599142156e1ec9204885b1b6c36a89790d72042419a80630ae6110c169859719da16a42e780d1250a49e491b410992f2018c16e897900c60b4c221859705c210b43278627071211fc36d86d512f21ae403182d319da16a42b98585054604fc34380dd0b6e173c068829301de49e40f69149162617a401687590212156c6e08d971c262ddc70e455b8a3a1854419882b0eae1c2c3f6855b0a7a36e2084ce2d0212446c3e39154821341c474c9061083204223acc759144a0ec45544e2d8a3a18544148833105643ac3ab870b0c261fb49ea8f42885b018c4bc82d305c208ec67685a9027e38b41908ca306060a24068829301de081c1c5830f22e622c444988a7115e0ec42164e2d80c62c3409f86df06d22e141c54dd18a4201448714d899b2e09946c44abb952a0dc45414a9b95760dc454d4dc5935a0de454a4dbd9b7a38ac1328dd09b7b09ec1318fc292f325e44b283f292f34c9c4bc84758db61b5423a4979a64e45d499391c501a24c9c03186db0daa03bc102820712f21ada38fca9f06e22b52084c109009e01a438c871f21d6204411c84ef18d618548324af5946a0ec457a4d299ede10647b948dba3b24fb2084cfb526663eb2031c5c7027e018c8f98d290212454c6594841828a470a084c6d500c61b6c084862707e61aec25880b5027e47cc3118dbd01222f6c16a8f47042e0f5c215884102ea236a694c1090c4e0fcc03191f30daa1b6c35d80b5027e188c6de86df26360c9c99f844301d6143c28a91cf1a5136f603191f3012204fc8ba84b10212188c313832d07e64c6c05a82d51e8e085c1eb842b11b605d44208af7a27209548b8410990c2018e99385a9059e018c57b8cb280c74c9c09f91a700c60cf419a81090db61b5435c84b1059e02d40598573012204dc240844308ca133c8a29403095e05d45ed92309083229c45791311125018e99382cf19664c9c2d48af701d61b8c076813f0a8a43140f581750ae608543299327059e16a405a80ad01660a8c8d3809101ba1b6c36a86b9096221041bf83890a2a094428b804b003e17a49858191093204dc0314b53988614b4020927e80c7193c0319231264609b470993091c59018e5a98f97246209e40318f8322523e7a420c573059e02d415191a708862102138c2710715210625880eb0dc603b42a290c503d605d4329809101ba34a4267815906fa05bca01849904a2012c7cb9231108237146db8d9d23ba36f2420c26d1b5238b44208e22a46328945548ac7226307d41d892309f2f2d4c89882791f063e5c7cf8ecf23bb03dc8ee513180da1c6439190f50f5244c49c08849257f14a47cf51319e9e20bc7bf4b5384d62d4a4d8c9b106f22aea7a3c2d5042e45ca57bc13f0c4e188c36f82150a8a4afc28a8af72262121a79ec33d13160cd26d7c33d04e30d3c19d42579e7a095c6e08daf04ca36ca12bcf4704e2095c6e74f47a63a37ea79ecf3d04f6098c1378f46a67f08548b94f3da67e3cf41338f68a67f09cc12c8fa6a677149428f8f9ca66b1484293852d213d4cce294861523c20f7a991cdb71b3a) (q (ReplayFast.packedGroup 6 0xbdc2ef537f93020bec564537ba53a165a975c42f0b2d4b6624a84d2a59343342695281972a02f2932c03f07c5495e28f853f199d47be54382fb129146ce5ca80c0a36302bc592510f86e224d287dd2c905b906560ca80f302492de61c78b7905213ae6202808505d9342e296937e993f1acc99444d789ae0f8a62bc6b31f55286e06882ec942f15e4167878a942747bc0904a0d8192179a504c64b21f527e624a8f9493eb0cb419391168edb10948078425200e27646f147678ece1db418049e58a66030a4ecc02f1a1526e62be849b082126a6984916b0819247e043843d081922de24e81b1099d22469bd8754911f10bc9ee47e78bfa125423346c3847a0bb2335c683116d06b60bb83b9035918e613992568b7f0bf417f8942869b1254987413f827e16fc1a68a1705ee272c90a866b236218e2335c34d142e16fc17b89cb13ea04fc06882ed05fa26e411e8a1325d635fc260863991c626a22dfc34d2792285a2c7c4e324c90d361a689cb05ea111448f434da4aa286c509834d123e0bd44e5858f1352130c1df91210fe21cf48d985be8b1f0d3448f82fb13720bd44e589f91426286c09f8891032618e40ed82ed109a08fc4f2866d076619ac1138e65037206d405b89f518fa12fc07891671eea3c442c78d7a8c730d3448f82fb13720bd44e58a1b0c720d3448f8a1305f626e417a89cb05fe285c4fc8a1b0dda27d425f92010ff61e6c0f481e1027e2244447822705060a1c12082df06d60b5460a92210bca0ecc93189e48c7327e450986ed027e224444782ed05d6213411b823d047e0a544f289d90cda0ecc113866b1cca02dc4fa914b18fa12fc504812d240235fc0a186390fe60dac3be92d9066519ae2c289f5097e459a1a6c7e7135227d450d8a13278e19ac1a6859111c6272a335c13f077a0ecc4e5921513c90d363f389a9142627e450d866b141a0614068820509c207ac09c813f05da08dc17586ed2402459c3f986c30cd219b43be89e50526272c17889b9047a276464f834c8fcf1f9c2228a168fcf286c509813f01a20bac17b8eb913951f7e301831c8f8b14042d5413f827e284a31bd2810fcd18d635c85f38a5e16ba249c3f10ce205f461584930fbe07243e28436827f04fc9e58a1a827f171c50b93c90b8e285c09f82fd137104fe1f9813f13523ae465991210ff61e6c3f8873d098607d411e83bf22c617cc11382d2856b1e0c261866d02ee491c1dc930d0d46443c62b86350c6e0ad275cc28905263ae44f2413f87e6171c50b86db14f227944fc82ff05fa04fc1d9866d123e26e48b380b50b0a39929e5c5c7142e018c9e4c2ff123d04fe2e38a1705fe247c17e89b914264f1c09f8a1aa78f12fc4fa53c58b8e4f0637f85e6a68f089c21553178a620a1a5d8c52b27ed17ce04880b510ea16fe2df85f313ca2ec450652eb90860bdc4e592bf844e46aa945cb5d142d1d0e09d87428fb712cc1f88493a4021f6c249458d8cfa1632899c51f270143ae0688cb305d607ac2e791569e8f3e54966430782020c1a6bbc577082135ce97581ea9abf3e549878334814b4a2c0524d4f8a4a147c29490c29a7b147c95f4d25842e3d1a678c64106c9335636d83a8997b49bc0de4cafa37e179a053c037033e029a648c1f903fa246a61fd1150d6d30162b385988e4b29545c784c31711065e6928725192203ec01f801100aa147c1e783e1032e1e7c3d28811180a32bc5898d771abe31d4678827d187e353ca1d940f197a047c6b94c3f8e4a324420c8417187e469c6b94c058dc607a498b4197832e3012389c20f00e61c120cbcd3d1a4a004428f8725192203ec01f83e30f3e43ac02a81970e262c4a0cbcd771abe1e944088725192203ec66a80111a4a147c0cb4d0b81ca2c0a392cd252266174c602852d1a1600443928055268e11c2899cc051a7a14b40208d0b09ca111c06e826b22654a3694683de9a7b014469e53b998a247842b44d0b856e342a66ac0f701ea33526afc5f10bde335666a94311abd43ce37690f2a76f03dc9dac5ef08a94ec60c48116a75b1484139847124be4f529d3c5cf0dc94e5610280b50385468e0fa91a2831b06349ca5241864e0ea2350c6a12482351a9d0c18f244611949d053a3831e4e8634183a8a73f07640de5397836204da9b0c3d70a5e4d829cac1890055490e92183cca72719dc2575223831e488a33fc67b0cfe145a9c6c03526b314a49ac4b25802a2c929c2c5891a554dde26f84d9174d4dbe37f86b68803137c26d8400a6c315dc28b4d638076358c9a6535f864a31822b7c4df09b601ec2b78406a6bb141c2d7533b87fe4cec9a8535b803e04da200c7af0e0e1ee43cf840100060f8a9a6c4df09b64d329a8c4db09b24d429acc3e122d24d4e26d84dd0bde113a9a8c695098d4d3e13a806c87ff137c26d856507fd0f9e26f84dd07cd4d3603a8400a69700fc1ee9349a2d24cfe26d84dd01ee114299dc7ab0fc94ce63839318a66701441f4417b8eae11c203cd0f500f20a440bd8704860f17dc1835323805e01a298ec6970a46164a98dc6410dc94c5e11b82eca443167c910530b8af216ca984c08d27d54a1e31f8666a4ff005c9dc52378b8e441c8c1d18305d13cd679a8f21082a3cba918c0d704a148b600e80d304a2441a8f9c59723ae103a300c6050c021b928f1c6430dca181423e51dda1f2) (ReplayFast.packedGroup 6 0x70e00d88dd0236240433c83d907ae488c37f81c30b4e46d435d860d099e12c447f86f50036237433c86c5117223ec46b91ad06e24b2a0e1c8ff0dea0f641eb801b11ba488c47b88bf038622640bc84bb0776027442e41c3917e046c480801b11ba1b1447f81832566070c18184b10b8e23ec8d687f30efa0bc417a88ad10d2286c11b823d11ae0dc41a3411b8036237447f86e90d0e046c1ec83d7244623dc25c88fb099a14144fe87f1103e0efc953411b87b20f5c91188f709721a1c2c288fb099a2144282809102f20efc8d1401b8236006c24988ff0dd2239447d84bf10da16142c488fd0a0a13345bb943e90db23ec3edd3fd22b2212a2c8ccc91d76425c20f8eaa8927046c480401b8326046c26a801b0762239424983d711ce41cc831841520f9124e281850f088a16aa00dc3b10052006c0c980bb0926161408d88ff11ca23ec0bb86f303ea270c7d888788927046c0c984d50b21046e08d8493277212c49c9817511fe1f6c04886f5076221768d188fa8fb71f6c2498ced2725046e3ed8493277212c49c983d9182223fc44e885d112623fc44e80dd0052006c1ec8ced0182253c43d848706f24b3408d889690bb1bcc27387f310722174222889e90bb226c2a983770cb11f6e3ed83d90926304442e8029003602ec43682ff113d21b617a82fb112a510444947db89264e4c0ba88ff11f6239443486f30762270a362c8ff07b21b12249c4930dfe1f6c4369253118521b646282f510d923161c680290a1e0a8c15091fa8fb7124c3ed8ba5235a1fbc3ec88e51856110447647db8926111443786ff0a22140c287850b05ea494c46246c58c6218cca1744938fb6239424988f511d9124e48586c50926241417f886c8fb7242c22188ed11ca1b1447b849391f612cc24946c58d8a16f44848905040205f43ed54418b4e3992a1fc3d707b212bc9f284a6a87743e49ea543980c6286a4fec6f313f90e5e1448303072d46861c28227234150de6768ca2a8530de460e489b87b218c4319889aa5074a0c3f8490d8df61bbc48651e583c61b92874c52d23c922c61c7830921d245b222bc4dd09b6115a074c1ff01d122a645488b090e31bb4438542580c6480a2cac565082e1652865c525219522a645485891169222644488a880af150c02b5421866207129fdc6d90d6d4e4e1eb83d9272548560319214921f0d5c128490ba7f6242c37b890ea7f71bc437989089137225c966889aa7730f5c1ec93f4a53f19b49fd51d1813206b2837d0d122dd40e61dc86a291eb174447a4ca9a3a247ac60ac2cd223923d61eb80db087d222e0ef81d90381141628288988b230f5c42888e48a0b070c0c288f7030623740f0817511f61bec10086712849070e47d90391116070c2c888f511ba14148c488d7206632a437d8c14995349b433c85030a1e508435e4c158c1a189c47f8ca920dd23d694f88f711ea2e9625988e491eb1bec94f88f70ce205f41c69039111616440fd8c150386136c47a92010fde1f6438a9211174a1b5403186bb10d2285c063916b11d930561ec813b027a50ba47ac67102fa07ec26d83d90db21b6c90087ef0fb248445d28715027204f423e88f4974b0f5c062843f11da0fc44724591a072222c94f88f7120212d45d288dd182a23fc2c883b310d20bfc47e8d7f06d60dbc1ba88d7115a4936320923c982b2e9446e929f11ee240425a9039111607ec27487fb0f360ecc1bc8c14a3fb036c864506f86060c2c38488d6974b4a7c47b8901096a40e44458591174940e6101813103812e9694f88f7038640cc5d281190382076c9268029003602f22c8c9010a06143c9ca88bf11ca16cc1de859120f92e961ec84b5174a23d496688d70276080437691fca0670dac1bc836f06ea23fc46b88ad09171904185823d06c5070e94f88f721b607140e1811902620814445886911f650a446e848b2066240425a83bd117e40e41b5837906de23fc46b830b19e140e61ec8ba511ea11f436c8a78a067462433c83290d721bfc17f88fc89174a7c47b83d707b241bc48085052312122c46b832106de40e48179033206239f429493b8a0df0f5c25a8e9720be41bc20c88e4a8670bd445f448b87ae0f64313832f11fe0de46bf9033091640c2a14c1c311f61bec0f690d1253e50a447b542f91ae4b3447a54298ce205f4a12c3d711ca1f6c86488eca8431ae416786ff0b5d32be27e8509195d507e0bf812d03812dee6e28b7a9447288c55b4e5384064aea69acd351ca5507617d897ea2d30bec4b44455a2d2115295bd247256e3072a0acab905ee2a1a9f7d3ef1571502e37284a12801502635886ab0dc9501e297922e908b0ee4422540599ae29aaa00c60108cd288e5118cd715794ff61d986a294cf12cc2608a66a7f7130c0fa9166a7f312fc56653f78ae615d437253f399ae248a9bcc4fd26f14e0e2969382a7df0bfc49c53eb92a60fcc50d4f9785fa3e5a9e3c2f5150d265e17d8996a45f45cc28b857905d50d661ac922e936f4f1c4db53e994d62efc66b8bc6a7c315cc2bc920296f72a4450e8cd7152d29fe3148534949b29fc52683bf16f529fe1d88a7ea7974a7434693caa7b70bf417d896ea7a304b419d53cb8b2e0ba29e4c29705a94f1e17d891c9f2f244417f89b695434cd45508f850a363e0a598c61f0c4a145a4cacf9705fa0bec4ca45df9662)))) (q (q (ReplayFast.packedGroup 6 0x17c44b58c8c94b3138c2708cd32826352a51ec61b09f245824b5d43118f11eee889803f14791a461bb936c88671a4421984b10dba1b5c0ee81e30d72070425887ba896b25cc25a896a90b34df41284433886613843ce8b888f77046436e86d70f751e765c784b5170d130e25b8a61096a296225bc4b709862e5a348c43309c2332431acaf314a911a628685010b5d10ce5fe885909621b7436b84e50866107420a8cf10d22111c06e8bf71a3201442348cb70af20b3c31a85b088d3004413c83d309c61384107807b0f3a320407d82d10a6200c42d780690a1a1c6438280f101ee11a46904bfda81e311a219c01110b2139468e851f088e03745fe82791a0e10cc5c0c0512701216637186d70bce216427284e11a4a102c68e885909ca1384692840b08462e0461b4c89809e01442194b818022147c27284e1081601542e984b1088a2e04644826d008215643a3c74710191e7601982a50f3a18e43a68cc308652166696844510b134b620a841b1a59216620e869109622e040088055082a174c5fb8c8104d614842ac880f0eae21642384b8183ba078c24682d117013496678857903d245ba67ec013273933362f785f11a4250c46664cf1988e33c46ab84151a5933c6210841b1a39311e27084e5229e311c6968427185d311e2108423188d332653484e10ab62e2265ed2351135267e1df83b3133d32be1d98d7e995312fc6bf4ca18c52188428b4c958be2148c34b85670c3620a487a877116f1324698c827b287520ee29484210d2a506c41d4c8583e213148e84c7d827604f402b466b831e19aa63bc18f0d064bd423283a8987f080c8d281bc81b303640154c118162328a5efd2bd01dd2f5e10181df037a02ac0588144976702dc05785b487ef02041fb400180020024091476785521d9c5eb4bb18cee1ada3d9c07f19411bae8a292228abf1bac2c492a68abb1b7c36a866680af1ecc02b44ef8abe13bc2ae401b803648ba5d2c01b280d2cc600d8b3095cf006c88a4aa3803632ba519c01b2541228600d88a093fb006c61f467f803619fa0c6c01b0319270e00d8cbc936f006c938499d803649ba22fc01b08bd24be00d9148921b006c8b8490b80364892484c01b2441241600d899c8487006c121490380362b9a2e4c01b0b91186600d86189203006c63e40cd8036033247fc01b18ed23f600d92dc91f7006c91f48f7803644fa47ac01b22e50c5e00d831691db006c90f48e78036476a472c01b237d237e00d910891bb006c8bb46bf80361afa46cc01b22b9235e00d8aa29193006c8a548c58036451a461c01b21cd051600d81448b6b006c2da402b803600aa28bc01b0a2d211e2cb89a9108e475a278c69509e10b5e17082d717bd22fe20f84251f7121c607a85f114651f6e37787da83eb07d443845138832358a18cc51306311b0e2e386c2807300e45d848bd8a52312a45ac52d1a7906261008c9080df062403748af80360e648e948ad80824412367c4dd0d9d22a62fe8c94914f083c64243198c8a0c6212ac26b04a922961398dd0913f05fc895489d81b2017244dc36f213922663b68e74912f132c9ca4745827a1d1244ac3870669224e872837302c21fca444c41b1c210e6610a8217196622244498446868719b410084d902ee448426187ef1afe1e0c38a83430731224e10a82172239223633684b907e24842444c0db0ba23492443cbb31ef1221672382a91e99220610c8217238118de00d863690fb4dec6594841803621020b0c63302761ce43be883902c21c2432b811925d121ee32e86610dc921e60dd886f8106485a436c0510a86097c3ae486b8bc617942fd48678c7a1522432c1db03c2070242fd21d1bde17dc712485d895e12a433b84d48df72b1c5128cd715991b169bf82ff05fa24ea287d3db27dd140e7cb89b6804708fc655401b8a0622fc00d910b115a0bf4011450b8a520f82281c2f70045122e38091ea8047006c01188fd088a442c42e4029909a07848f44023891600a428188ad00462364362885f1206223448481432549008e00d87010046142c1288ca915ed140e00d8485115a140c22288fc8a07122c28786c50a05143e443806510cd140e436802900ca21ac43786fb10c9122e00d837f11fa122c00d864100521c042818cf10cce0c9c97188ac8a0707940f3801b0e02190401485030a1e171c37286670bce1a9c2d988ad25c621a6166916e891721a44848879005237241d7848b11bd21e64348879119121a6926801a90bb50cc434485b897e1f6a288c2cb050d00a6014836b0a22140c287850b10ba216c42f8445111a0bdc14382271101216e42e801b090a00a442d802910f20bd44424879a216006a42ec85d0052006c242887d10db0bec42d485d90be111442e485f890a006a42ec02910fa0bf4446420d8e02199a014c02906de235a014c01b06d6190435d820d121a0dd401484452066056444488a9114e22bc45a93f90fb51b1623f801a8d771bf4497402980520dd400d910b115900a635d90330052143c150836b25220dbc43382f511791aee1ba885f05ea2292308c22704fd122e245801a86cf19041b3401b80362392307c6110c1e33f2282c00902390f6631983d88927111405e43d986e2195a1ebd0d91d0d070e36c86b88237426c753841d2125006e00d88dd023624040e188fd05fe0bdc4349215117d) (ReplayFast.packedGroup 6 0x224c48e42b981020ae494b496f85ee25ba4b5c6df0daa043c1f9857311762cc4333488f8afe21ea442c3bb077a28ba3adc311005511b63ad82bd054a39446c382bd1c920af472580510a7a147c13c86dd08da15623adc2a5110a391c7b78db501ca3ddc13c8f710a3e00bc028806918d61c646948707111e165a15dccc905f2341a15bc04312d61ecc5f142a585760adc152906321020ede1368d0a857302041db81b500b610ca152c2a5057234b42bc82b70546359c6e891c9220e02fc68881e103b6010c0e08ae91ac63eb48308dff20ca3c24309875b18a52ba62978ae89ba30a8c1cc82a50af234b415c8e1b056e359c6b1906120ca174c2228d11008637447844e1b8a5e32742d94dd18a42314c3a7870b2716416a6b1c2b71ace342a68ed3c7127132762d186ff001e1a9c64e42b9856e0ae474c852104da34b42e982b9056e363c68e8e909a5b34b406882a50af20a8c6b18d73a64a0bb26b1cd2d01ba0adc6b18d7320c237fc452905a9ae7094c6854d63854a358c50b8d2d01a215e415185b101da16bc27e852f1ae6077c8ab8359231135ce04082a3091a065c060839d00860cea6b3c26d04d6381a6b1c2b9056e3a6469680dd05720adc6c788a51d21355e49781e69a971ab42a74d2d854634b41528579056e16bc1788d110a3200b4111874f0e16342c8308dff20b64e2c17c88a49a7b22ac698c43f088d34b615c82b71d1e0adc15c8e9904da0a942bc82a30b5e14bc74e8d8f1d2222b438393dd1a4b10bc2234cf1a7c216ba152c2b7054a3f741368cf10ba6375c7eb8d218a4234769c5880f1a331d5c5ba4cf18546338c9f093252405338e8b5844699a70a9c15f8f56999f147c6674885910a0a9c15e8e44999b3dbc1538f4e999309e428f91409987013c29f9390997f154405e4cb78e0219e42d1892f03a2171422f4c9d83d6145a646c99d032d32260f081e5022d320603181e696bb04340ab49d796ba275c9454c538a56314a63dc67f095931e618f82dc98c7061c0154c5b82be09d4870482b8caa31d413b882b0e1613ba626c36f06f22d12271c4e32579311e11782270b6503fe10280d101fe03ba61bc1db245130be0a481969813500c7ca4bfd825604cc4574bf7840e2fce068819697df0df48fc418b8536062c92582ea97d722bc1774be7a06e0cc48428655064a400c2f892a320c52f8e02d8059032d2c4e28e83e084b31dc412c84d095e73c54704906b156a1c8c3d48c4f20c52ad613d86e094eb0e740cb4a598a5247da3f0c7e122ca142a4efc6790d71090e1bd824292d703b4219486b8a4e087a007c00f10d521ee007887a91ef003c9fb48d9801e502a3efc00f28011c760078e528dcb003ca044359801e0d62371c00f1ae51afe00793e68ceb003c3ef4603801e43aa300c00f274d17ee00791e28aa3003c2a845d9801e18022a7c00f0bf51396007931a89c7003c55a44e1801e449a261c00f0c05123600792ba8867003c47b4113801e044a218c00f24c50ede00790f084df003c33a41eb801e464a0f4c00f0d7d079e00788d883c7003c89e41dd801e43da0e8c00f0dc9065e00781ea81ff003c05880ab028a02d410180d103d6394c4ce823f1ed9028e70d8e0f0846364a050c6ff0c4e1aec36c863d08be1ada02ac00b000a028a008ca750985003e050805504d2003c5fb8d0b0141003e0078055014209bc685400f89c210cc0cb84cd0d0e003c02a80a104de00cc6988ccd0a56088c3a988110c2a1954008400f814203fc08c84310022003c1db8c2e81ff10cc0cb941700aa028413781dd03c6138407f852d0a8a133426786b3032606f46048c3702be29646bd40ff8142015462d815f03d103ee50383b313bd028607d8beb00aa03fc0af848d0021015607d8055190203ec02a8beb03ce02843278663193a25ac95140a181f601540f380110142313424681590a9d015602a81e70866065c27181d1014232fa271c0550866065c2718119197d138e5f1805580aa2fdc07d8beb17e6138c3aa82b71885138e02087a725c9015607d81e70022015427184e508622bcc38e854f04e6121c32792608a9f3204219819709c6138424384cd0c9e198c3438515193910c62198431032d13960088c8903ce03ec0ac816f15e61c74246827326822dd2246cc810a3e47b464694172862327460c8c78876f14b4644827321c6037429684e500aa09cc5ba874f0e16153a132c74f0e164e2a12cc33f0715079e07d8c7b17de079c67141e980222c4c12c8b7483cf342c139801083a3193c019801100aa09cc93040fb891a03ec0f485d881f700440f480fb091a079c671826501f6057c1db8267191200c40e8426583d203ec2468bf703cf07740f38173076e0154271803f0a3e1b8c5f7826517fa121a371c1dd03ce05cc02a84e304ce121c32791790dbb20343d388488daf163428b41e98dae07a43718be68daf318c36e86d7065a311a52cc0f501ee296420b8d6698e71c2c6334c63891a469c2198cbf032d311e35b8433287a065a61bcc5b18c6105c6394c198a52477a12cd12f04b12ff6327928907c12f8e0078be284b300cc027825900d52f9e13e82ec972f009415040ff8866065c27080fb0e3a003c07f8c1883a307440354b8784d64e0a579caf3007e00d45f34af398b600c45fb4a13807e284a1eec03f024a45941ee496b8bde)) (q (ReplayFast.packedGroup 6 0xe6419b85e514f913862e383990b3a1bfc70d83370986145c2a3824b09c219d2153c06f01fe3e6c151846d054e2c8c8f586ff08820bc42cb8b5d1d323a6c6c782791733263c68e4b5d85820bd48318e09210241cc13c8419127109666c78e8f006a0962153c2a505460cac03780ff1f36171c236853108ea004c00a802d065a0c7c48782a704b20aa44d185b30dca13842028fe11f8a3f5476e88351fb5268e2f288f684b33a646c78e8f1c6e3a747398c190be221240ac91290f3e193c12c42a79f360a8c15382bd05e21b9427084051c6239bc7338e611cd2068c3f0490f8a8e243a475c6ff0bce043c1f988e50c3e1572464c2c101ca3822037c2a308da01bc59182a5048208fc16f83931cda09f452188eb13460b045ae88c8934711b474d898f17cd23ae23682a500de09f41e28a429057432422343938316100c482406f847e0904152822d045e09f423680ff07320a8c4758ccd0ba6171c22085e517324764175897503b6034c457890300de311c2ba90cd25920e4c1548dd71fb23f6c072841d002225b21c9ce991056363a037c39911ce23146a5806f072520ae1528c470aea43349648e971346057c71b8331064a3a7473985f110553336152822f199923ae12082a5045a08bc13e846d01fe0e6415182a7057a33342e3844123b2334c5cc82eb1cd6078445788eb11ce02846a5917d236e195473748eb988e15d41d590cd259223ac0088e68973317942e3823f048208b411783991731334e2f285c7047e0904152822d045e09f41cc82a312ea2e6616f85791732006c2d98e1b0316176446286b925a2133a666c399054611a400d8c5b81b6111a5cccb9912092f9e1298e991d36363c74785dd006a333c29e8e909487290c15f82bd1d1525d64ba82a7057a398a5ccc4050807061c201446d81fe0a94151804508da45445c0c10f25012d767048be721012bce17b8fa893af275c17c891494fb130c1ad88f70a2d11b615182a501fe01141cc846d2501290e73e82c1206d269e2b6898f858234e24becd8f02be38da4bace7d05523f3a464caf32101221e6eb815f1db91b5e42e84ce81ff1b5c15282a301fe111422184311646165c44382a5054610c446482c11d323a3c7498d8f04f2105ca0a48c99c1242048318e9b20e609e420c9414910f0a8c15286d701fe110c22284311646165c06880dd04fa08f490c82a5110a0b0474c8e8f1cfa3a4c2ee841713e60dbc5a148859c12420481b90631d3641cc5f384190a3e316c78a46eb806a1f8236bc2a3054a111421882bd057e03fc6cc8ea9006a1b5c1958e411d520c7c1968e791d8a0eec3f046d7878a3a2a247c627056f1bf435b40ff873203b407f804501a2454427e84ff021e2e5490180c105420d7c02d848c81ff03b402280d108860e6413e823d047e11b45ca92030056030415b817f01fe23240e0819716ba123c3c5857f066e21ec243448f87320114060823f00560344089829d062e1bac266446d821e0fcc24788f4886314c46784403853a0fc61cc822f0dad0d7e128899d1186065a155c6d90da2199a152c2ab054a472457b828305ea24ea1acc48107150a961ac82a505be0d7a1f5c1b90366065a178c2f111090a961528cd3110d0d7e23682a30556171c5ca8445017a010c4c7802d1542174c152916f06be0afc7c28dc31f3a09e47c79411189d0d7e6da8f7704f20faa1acc46d0556171c5ca85d3054a0a8c1ac80bd005a010c1af8db51ede3ddc765851f04f23dc49c58805101a1c1c39087a726321b849b28b1308d63d7c0ac84031ef50d7e155846d0546171c5ca8359017a010c01685d3054a0a9c1af82df199a36c47aa8f511d8e147c13c938b100a203438387210f4e4c643709365162611ac7a5815908063d621afc46d055611049b585e505460d642e38b95017a010c00982a5073245bc2bc8a171c360bd415180bf030610c493f83f10372065c1af81d1123b0e7c19d435f88f6151c1af8157090a19320e3c4e1038e13321f8d20912ea25f44b4897f07e212cc7c84359888a0aaa179c3bd077629ba155c2ab054a0bcc6da8f6f1e7e0aec7bb42f385560bcc15282bf1f0a370c7a482bb1f390bce15582a305e60a0c4a942f381a24f846b942ab923a0374152835905e636d47bc8f6f05563d344d384430b2e3dcc20b90cb17321ea43d087230e163ddc13c84ef25fe01b24d3c2a50bba3dda179c359123a037415282bf1b860bcc15f8f85006a2a847ce827925da3e3a15bc0ed056d0bce1528359057e370c48e80dd05e63e145508b8086b3247415282a327c216bc28c852f06b23dbc7bb8f7b054a36d413c80351ee25044589435988da247406882a3264e0bac50b93e10b5e14bc27e85b1172a0e640768317018246bc95e82f700860cec1ce8359032e455c98f82372312065c1ac81570776290c23f8a77134e3d6c53e431781a202c40c192b3091a0c5c5f185b5028a2d72694c46b090d247617a891c87d72a846da8f791ede3ddc7b8853d00a24e2c6678805082e1c1c7b992eb07d5247648e8aa1054611b41528ce31a2200b469482bf1b863e147ce827917032e047c74d299b6a3de47bb8b031ee1263e1528ed1057e3b2a48ec2a308da02fc1cc85b1264e11a44a98b95048208f405e804319c60b7c50b801b03060a1c98f83870bbe34f40e081ed05ea1bd417b898f12ba) (q (ReplayFast.packedGroup 6 0xddc1b68aee9d2b192c2434e9186ee0dd44e54e73935a0dbc541485b893613322e2ca91150e2a14376885a8b87170c2e28ca10ab939ae8308f13210630648004e619eea3814139907a8587393c1588f52855b0b0c1568e689cbf077c04788c29caf26743714a47875e0eec5234a29897e28a21d0c3a102220c72157cfdb1d2e0abc7ba46838d064c52729c33b23ce0c7254fcaa9158e32bc56649b5936a0dbc54f4a9d86de2a72725c1dd026d391e1858a3094cf2e2431aca670c6910d621a8a249c8b153c3164a29898a28a26ebc39916621ada516ca2d06e2287a613c2670a7e44ec6134dd1918605141c54cc384ce330a6d8c4fd0a1218b2528c3bb14a1358e1cc802a9a73358c69c4d87811200aa6b9c39f08d9358e20f90d494eb055453a911695bb2a941b88adc9a5b081c5f391c294a30ebc1de8a509357267c4d54245848a33c2683c54f09860cea67cc39f0ce933c62ce85a3118a2c8a669c0cd1959333e4799342999b166c8e7473b82761cec96b4c91a55a441a340c089054119663788658875b0eb433e868097cf04cc4814bc991ee16ba4bacb5d0f67010c3d941e383a2078c4ba4bc18db22f024dbc0ab136d2f062c1859a973323dc3424157803a055a5c0c5d923092d7607680eb032d1d8e0ed8bfd0ec52c8e2cd81d095e70ba41758059134d139637e84e4942b0e640e882ed0b36151c1284911942a2442521c5c707321c0449781d094630df48e74a1586de24d24fac46d0715275e1b78aa4934f07ac12849a386ae07424c7c355032d25f61c282f492eb19f428b496f8b1e191c28b496b925225fc66b8984924f25c448c889b12b123ae5368bc119ae2f22464c65519211a063408516917301148d948878a7a47fa442c67f146121660228d108dd7044c8c2467399f23cba324ce391c82105c71d464594060dbc5a6459b8c92191428b457d8afa07422c6c4ff0f15138675c82e8895b15e428b4157804a055a236c65f0cca07421f9c279199d0bd60ed81e517fa05ca15fc399118a123a15ec06311750aee10181bc854b28540924259806a147c976410f8b6619cc28b40ff925e199a042c16702da065a037c06f01fe0a8c15283f3021e3e6c88e9107010a07841cc82bf0a6211d42028579008e163428b8259063e0c2c61b85b3196e210c15d82bd05ea40d47d08df11a0e40ba15dcd8d1caa3a2415d8e7e821f0e6406882ed021e23d40618015246633b42c643f381fe0a94151804522a201bc08782ed01a22e0207fc06f050a01bc151838707e603fc17442f191ee1b942d942c18a92231207fc2a3070e0fcc152832b045a03fc03782c107320bb451981db21690b0650d8d10857f01bc15f84ad05e211b416090810576418a256ce090582363a236ce9905763a3a15fc2bf057a36647608e5f05763aa2218c445086103fe03780ff05090d0e24786d90d7503fe07f82a504a60a8c1bd838706560cb418f83f308da11149e28441054602fc59185970bce1b440379107095a03140f083a9134e0bd44b08959124e25b41a1897288db0a8c1c383f3054a0cb419580ff045a094c037846d253a0ba42cd84ad0b2e269c17a896e895b0afc15e8ec11d8a397c6cc8e410a3a184c027803122821d8417c924888db0a8c1c383f300de286a178ce5705823eca07fc06f01fe447403780ff054a0a8c2bc822d0732171c519923706220bc2231c08b27d9100e8e090ff188d0bc61168399223a441c5198eb903c2100c12cd18926f903fe152822d00de0e6415180ff04b20bb451981e105d20a9c75c8311231109662e7896a81ff01bc15282a3070e0c7c1f982ed05d2078475c9189054d01be236846316460bc403780ff054a09645218f9b23d611043808597095a290c1528c3f12f20f14443898f11922212256c131064a232c421425988da118c15282f100de064c195832d063e12b412c82c11e2a418c8429003006e1f82256c2bf057a36647548ec51c821bac73c4463854a0a8c178806f08da03fc29884750552004c00a8017008e07142568f9b22de118c27084050db222e442c44ad88ea004c298890f12a6118e2e3916f0dca4c2a1c9c55d26090bc61c982f108da2c8c1709305054a08fc116823d04fa290c03780ff073212b44e1820308c512b623682f1054a09f4521806f01fe04c4231c2f512290e4e152822d047e11b413e82f1148601bc07f83990726270c1018af308c625f41608f1502be3822231c2bf057a39040af8d9887270a8c23682f116460a9412082df047e0e4c736806f073208b44ce822f047a09f452180ff066204c4192812d13ae241423f829f0dc624bc28b81b70cce1b4430584ad08c50bc6152853104fa01bc236839905460904154801b05e245bc28685c711d61bfc4628d570986163c9598405004a121c09884e091d711b403782a504820e6429882a30552508c00d42f187320a9429882a3055211a400d42a9873207840ed890d03790a9e2988cf480df01bc23680ff07320a8c7cd82a705522c8c52188eb08820bc42cb8b5d110f0a8c74c8e9b04ee2e62154c2a700de03fc7cd85c7054a0a8c23683990a6211d40098017008e13841788859049627d415482f513460cdc2d9850d0af22e944ba88871fba30dc13b891093470e64187835b1346145a4fac5311d3239f46c78e8f1c6e147c0af91ed1d2a2f9c4fa938897cf) (ReplayFast.packedGroup 6 0x3946f984191bed348688e8285154e469c2228579059e0fdc50b80bf0086441c0c181db03822ba419e4caf927a250c6578936980324f449189431ea624da553caa7180240bc88e4c01954e1114600885922393006220826100de447455085d30b2e415c6008d2120823d8481d817b82f64e2a7b1c1bb242d348620b904f208a34847b14aa784c20a1422285d31f4234748f5911d05261bfc88a8aa69d7724f49f9894297bb039475d8bdc95332a646c6476781ca1d9a72fc1e51cbd3a2e4aa83791225130e261854f066d3a1e8f48e870846109482a4e879d161084743502fa1ae11042cb4349a572500c1a44c0d88ee3032482c337021a24124d5d02f207a10844d550518db21522817d04320aa10548284fa1a06a37c48178fa1006a495a82bd04b20ae37f46908f6aa3ef078402e5181a30215620bdc17b101d47be05b80af121540f681f841b207947b62a880baa3d3410c81f84271cfd2d7e119853494ab29541d88b5e9fbb26647ee51e38b8e3e428efc33526e60cf26e5c25d04ea372a8edc0430679475e09681e8a3a7064c5094fa38b8e28ca75dcdf304be3e8a66fccdf04412aee023847493b73aec55d49bb93b626ea887d10f013a026c494510f94aa025c4b44e5d837602fa6c4d10f1281099e2e880db05dd098e1338d8904f6098c72e51d18b360d8a400c42f1001473e2999150a393147c2929056a38700d401f8d9e84cf3a246c682671ca946fe0f082eea36f043418e4191873a064230ec1dd07c9185e30e84f30c2d46be8d3833c98c70e9c1d4829b18c546b653483b116d53ebe7d78c63074940e62c49038a347426c3e98f9896cf2d9c1d88a60a327475435c4b6396c60ecc5d04b7194de0efc1d88b70961f2d841d98b9c84b7148412d853f161d23ae47593e90aa61bea2adc55b14d1237e08688dea30f2e640de42f385e62c7c1df8a34834b069475281a31c7106960d2819f1e3945f635686a71645361e6c38196a2f3077c9cf51778aee1f8a0c6c18d095d45ce0648a1aa2e323b4086833a97831b7c5e051658dbe0baa7a3cf47090d457606482eaa2b303248d95141807e47c286cc10d00553a0e5e485b091af441c4a946738d4e07ac46b464984da2f5a1ebd0d907ae450420a8e8282231924339841f084a3c6a086c111021a065a2bdc57b082109a603782689f2f3e5c26a426984d226fa2bec6fd0ccd15ee2bd857ca2970e640f346258c4a079a8a4d3f111b9451e32088f6a283436473f4e598b5203fa21ac435158d22fe45f8e58a27f1bf407f513d8dfa1ae24edc37506da276a89dd3a3261144ae0649202a24f16842cd912180c61b927a5c4cb0389392614b8e489ce73d2c739511587662af2884cab305fa2e2a48ec57f123a0a82882c6df0db6182c2e44aab87662aaa87cd0f71f9f37245634a9d9f9e2a7287bcaa907662b32878cacd077e2892330c65d0cc223dc7d550eba3fa111a873c217022a4cac14c802a94df29241d98a6ea1c7101490150e1a1f24c4a86ac8f505d93f5e9f0920300c616aa7c8d2b112012f2629786ad17913dfe50484869c9b13f49ae4e498496145a3e2c50d0f8932e665c8b068aab147c2aa83e097af2f5c7268f81083a3922726c4150832393a5ebce4d1efe108c7c8401b8732006a5d2c3991749270e1cc89c2857b111415e4b13807e2c4a3f0c03f0fc112de26084b68abf12e42af43d98dea0f62440c39917ad18de440863694674c1c51948a187322282506c06f14192fbe037932091ff0e6447f48dd87322372180c06f060119f633e8fd690b30b2c42c42a7859a0a9a0c5c0d30315181e0a48bee8743181c1d050cd8b4616741cc8516a19300d4946509d8de24b8203cc20f00f11d76037875c90db01bc43648fd84ce45023ffc7ff11f9425e2e28a96a0e701bc8f7504d95160bec4a64dc580de371281bc5a50732242447285489f8b3e147e24e91861e0cca6e2ce911b8907d65638acd03ea2892819cd671b6a09e47bb4fe1a75e164a7eecacb06f226ca7edce0504f241ea350c6e90d413f668c584ae92171ffc4854bdda0762f747d14fc59f8a29a2216c42d159526ae20b904c933f0dd44cf89aa9faf0c4c1d34a9d953a26ca7e7c37506da274a55bcdc9156d33766fc827920a52abe66e9034953337cc2128dfc945f2e6c8c38dc8944328bc51049e795320dc455749d78b2e0b4a4d5c3751356279a4ddc9d713752ac66769188945f0efc1d88ab0944328845174fc5898a2f0a7d9c18711d93ec620e80a29f5b1bbc9214fa997860ecc5b5469f8dde1a7c8b14f9b8d7a3e5e5d884ce9eb33d647024e1f8b2e0b526c9ce1f1b26105c6cc4e1f884a106470f4f85a5861c927b9c11311d93d7e2da805c9eb341ec7ba93ad20cd327608987de93570ec44d54b3184f22a8e1358f9891cf1bb494192008727168c37f88e7118a163a137d3ff04de3274142426fa7fe1bfc97e8aa3072609bc5984c9d8dfe168c2ce8c9d01fd091637f8215048925be4b781d09eaf3d6c5784af995f2226a7aaca3916512bf659a83b315f93d4e1dc929e9ea302ac058802a9e9f3d3c9158b189e9f35fc58c4b99830a2e627a6c4970999032603780c8936f054c4db4f4b86ea0db44de4a3b94760efc59a40538762014a79fd273165d2be61d98af89da304b409a802a973347940c18b989d8f04cc095802a9d77)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c248fe423b806a00fc6ce402380460b3c23d8ced161a2fdc011829308f6238c16682a30efe08ec32f864f0b5211ec01182cf0886165c14988e30bf633b41668217054632047cc8537232e156c7ac8553221219247e2455390ee3cfc5eb8c2324c108ee23d8023059e110c2cb88e311820a4c2fd8ced01ba0b3410b82a30b0a0dac1c5909d232e18bc2ad8a2f0476398455b423b8dea21dc11d89650aa613b22fdc5fb00460b3423d82a311c60a4c3bfc4d5207917ee01182cd050611ec17085fa8c8744843588dbc8bf70b3c22185970b520b341418579042e09046ab85a901a223fc6a58283047e33b45868bf711c6094c06e82a3090e053c23585fb0c8624043588885005a156c317877f137e1f268ef909a8eff1f246df462f8ab62f5c79f8b5323bd11ee33786c5004643ac04693cb047a08fc1498d6f261215e416782cd08f60a8c81e8e4b038911ee9e58237088e10f47d5836b09620aec42d84d509361c0c24381d10c5e11ec8698d11067607b418191e9068e1dfc3fb91cd12fe47fe17f8bbea3d3256c17f8b4ca22b1194533833a9faf28847e74d6f888e008c10b8d6f22624a726b7c5a9004615e416782cd21d635bc2239309087a19dc362846d2612085c1c28283090e25bc3698885847e090447f814f110a44544804e4b825a04d448047c5842e0b7c11f829521b1008e6718cb31fae47a467180b501660b4472580eb01da1f149bc836b24062e9436d833b1b5e237c02d80230df60bf49f44e4ba3d2338c05a80b302de03ac0768e4aa3f702bc05b802aa3f3475c8fc4fd78b523f5c67151318d4e1ab43119130a3f34e6c0b783e48ff31fe423851e999c60b4c2988fd69f334274890865f07151f267c587c91f31477e84486391c2131ee8c594190a1231ea1b4d3c306d1476e00d91bf83c2076c0de51a3915e0baa066c0cd2431021e04393eca33b500c9e184109ca73ddc5a99060913f01d486440d9913e394a06ac0d501b1463e48788f6a303043433a41c38da6070a46dc8db281944c60f58ae69a231f8c68842bb89aa4f940b782baa24f407420c8e7a836306dc0d8819690b7197c22385d123fa11b4372885a9b0f361c6e0511586420122494c985077e24a284ec5a9224d417e04785b490e721cc47a42c18db20b021b4c8c306d10b0636d82c09e673ccc0cf8ebca0af22d42958521214140f65b887250c693f1679f91a294cf17648c546359cc23dd49c1905e8ab718d42ad8a669f471b4c6de4f7f94d20efc5e14aab95562b5a302d4031f2a0e9c1d2860524d13cfe84d8ebd083242ca72dc185095139567bf838a9c8f0e6433e83a511ea46fa2a9c55321391c967e287249b97004c9ad4b8b97160bfc4b44dc79c6e10647864dbd8db21b7c4b74c0998124caa6c3c7d31c2533264ee83b313ed32de20c8425216d30561858e470db20e9a11dc23b14b52e5e47d918e945302fc09a81b5197d15fe2bf839f172e19d207fc67f095d017607f848500b9279e9c585590a7e373202ec0ff00ba28a44f3805d01fe2b761cc8a45996e30fa516c06f1515279e07f89e700ba28a609781291f45279e07f805d233a0a144f380ff1a3a01724f3c0ff00ba06ec61b8d86919b2914516442d8d2210b23b1c47703a11a0e00e840484c7500c4668597031e4e8c188868280bb0a1402e4257809e14fc8c0405d84ae098c2d385e301fe11141cc88d703b6079402e8c3684c74f1412bc763050a03fc222839904ae415c13185850b3e169472a89b11b122b7438f8a2d14521bb410080990e8240f44f34263a0ae095c14280ff1b8e11142e992fd241a26c46c48add145a28a404c84d51d4a396c75e8cc91b29095e3b180ff1b8e095c13182611b9630546de4763850a03fc22290571e7e1d8c46b4dbd850a4bf46de920d084a26c282bc2851b8e0984511844109aa0f5c2cb911c9e7f01bc4ed4a4586ee0db45224df59bea3cfa82ac951013228da824ceb7082e3a9a04bc96d012e296a6fac3bd077629ea6e3c0ff1b8e11146fa9216a08b37c40728e7ca07b0a4c88e4fa19f42347281dc409099d40be6ff80e51d1d3e9e01f80351b413e9646286b69f4304c465b4e558b3648326fac16d02ce15426e3c0ff186e441a6c3c44511ad34865728371163934760988c3e996f02dc0578bfd828a463a05cc017017101765fe812b026601746c382ee96270dbc5a748d988ee236247ec0e51c2121b68a289aa81ff21b447e8b130b3e0e6438085a501fe0e642e1886719412c4e245886c91fb0a14037886d0e0211141cc80c9141a235c88e929d09c20794069829d196e0d9c739826115062a444d68933152e11fc09d86ed226234742d98a63162604643148531123a23f2688c43d032d31f69c3891291fb02fc93f8c7d2572477c33a8045066e02f40da88fc98fb21648ed8d109287250c1d9893697bb4e8c26648fd82ae1542436c39910da23f4142884317ba167c2d2859b24752f76436828510864bf491d4aa78ca6121a47ec2851b8a21b62e982611a422a9c151886d11fa37cc5ee8e7e91fb147c47e8dc7247237d247ec51f18fa039447e8e5498fb00d428f825919863e92436cdfb1f4e3a2482480e510d92a9e5538d2108820984142844500de24cc5488a95135a2a1c379911d162715e42cb83d715d23e847448d8d1cfe39547408e8d18fa331c58992f69f43) (ReplayFast.packedGroup 6 0xcec19e859f0b4a121c1c58fa31b5e0c3c81b424783d20cec181833d06d607ec2cf85a501fe0a8c1cc92db1422253c11b84871f4621a426a88c10dc60c4c48482470e4a0abc1678c0908fa18d409c8f7f239a1fcc3be834514820efc5a842af87320b4c14c82ae8dc71b8c434c0ff129e121c0f48a11067607ec434932b05263022434c5a50b3e0e647d188690b4a167c1cc8fa3176611f2434d17908f900461f284b70022028c52d43e5945e2f5c1368f3e83d307a4434939b242e01fc03e808507c921a60f482d305261b8a3aeca9b1c911b8e26a82a3207907a60fd859f0b4a03fc1cc8131025a121c7d185e50dc61d741c5833500ba07a42f182d319f207423aec1fb026a04b48f146e3873204d409692db050e47e4498467d897e12cc4c641e383c6381212ccdf9208e40fc82990dd04b119ee09481e8857705bc15d81c4809f013c29f875c8aab46fc8b7408f838a45e49aa808e83f703fc09941e381ca3a5a07fc0ff1f5a06f62d3802281ff03fc0f18fd9177a167c2d283990e0224bc23f8fad06d6178c220837f037a469c0e281fa89530bec0c041bd86d60cec23281bd059e4dac68381d1074212a43428311234602dc0fdc6fb05f625aa0dec2a30732071433e40ff9f5a0dfc5de859f0b4a0e6438093e5099a12c40f18fd9090a24bc23f85d306d6193c15185e30882071c0de82d126d64454683833b01fe40dc1818537046e43e4a0e81fb1ace394c7b78fa70aa907ee07d86e303f649420dec701073216942cf892f038e0dfc26a93e509620dac3278585037a46fc33d81ed206e074411b866910d20cec18190f9283a47343f9877d0dc63a946b38e4f205e3dec8b385148dc703ec68093a91671078e3718fad1fb20cac5de859f0b4a0e64380892f08fe0dac2f184411f8a47e457b854903c643e27e2c32b05460e641698597148619f633e903c94870e641618e5b0f3a195e42d8fc50cae09e449d46e39f5a0cac5de859f0b4a0e64242847f09aa13349f281bb036e0b4c2f1837f148619fc43382df17c61b8a5dec0231f591e763ce8bb9171212e45e1479d977a1e7282bc27d223919ee266867b08d93f661c38fac9f6346c47b14fad87323eb488586c49f5b16942cf8f85925e08327afc05b14653a966d08f1304e63b2a644cf851efd2fae2d08d5685df0bbc6448bea9cb32c9468a91031aed023e8df808e9b8f371c78446618cc24dd25dec4b3097e2ef2271c5a10d6239620efc1df08f912f62718cfc896f12dc25e4e5f842a44c21a4c5970691386e0839396912f061444b4dd78732435264ac2b3192912b610b84ac856b1bb415a435f842a0d7a0b0c37302c133c633f8fd898f7004c7af4a7d842a386a18bc0ab062d183e1e7860e94931bfc67849fd843229f23adc39913f91c7e37e8dd68213042438f40a1873202821f9c03507e516ee1898c628b7316e42dd874a858731ec280918a855f0cec024875a855b0ab416182ae83bf077c0f2905e86cb166c1b24a47822a18247d643af875e2922452c8a51c09259e17688fd89c207848c4442991fa3a92099c96712a610a44b383850732111c72f81330256035452382869cbf0e1419e8c37148f14c47d88b7c9067291c41943659cbe0d927a5c06f019535ae1bd8652946f35ac58344bb897628da214c9670852254a595c099129910a64b38447085214c49f8916a8853259c2238429050e0c84553c47b27464aa2214c9670852254a3e0c7c11299237e93f80bf24da0c7245ac57f03a11f0617f8b1a8f1f03241744429954e259c2349057116a338c141896706762a9c1bd84690b62111c21480bf0412012416f823f255219e446f4429888e08dc2bc833b06062a9c1bd836b12ce16c4343858503263d2c048878b07ee0e3416f85d123fa11ec0168d3d07de472c94d86e703da177c037842909db254417f8b2a885313b46e487f30fe20f0c3be87c10f1e2bec3d38ae107c210a27a5cf4b08f52a9e4b38953067a259c19b8aa7045a14c42d785770b9a082422390d301b60432869c39901aa34c2553c9670b620cf429893f124da16bc2bb85cd066e11a4553831d24fe46fc69850578a6209f48a44fb18b9a15dc6984faf96322b947ad8b1c954f08f455342ad855a0aba329c23d0ca53eb645788f505d5320629891da97a7071416780b71f0d2e3623d844692cf1b140118287059a338a498c2d3052a3202492cb8d12e121ce43982ea897b12f45e94181924a259c1d88930811f06040474f9986a623da507d2b9141d3e1e5ca82eb10ca02ea7acc2ff22a919f6149867d05a623d418f80289e6719f47d7824f0a2d39a647a830d14652b6e87382472509265e2df899715b531eea0c818518f5398611f8900971b0bfc5cf48b5a0ae22d47c3851d1f0527ae5c689eb197a2cf26dec703090e36f423e4e57a6f60b4a727cfad1309392e433914a80cf00cc033431b91ba0c6c6634ddb87622db25e9cb9d09762f4a051cddb01463ec420a8d909bb709ac5eb4d8792320bfc4f94d6fa53a111a663c8af05cd320611f802a97ef3f6c6d382791e6528be5178aa384f209b46df4a2f9546361a4b2c1fb1125195e32b885a910b376c0728e688caf039432b485b9c222d4c6df46579c9e3af41db8ea48c9304d472b46378de6195a317c27904da36da2fdccc710910a2e1c7828a8aa718dc92c447ba2d6)) (q (ReplayFast.packedGroup 6 0x1acc09941ed817e06e465f41e7847a4a72024ce4d0c9a2f22008c1ed04b201240f380110c461a9c356852f07320abc2bc8ce2855f145c0f5828284b300440248387026507b6024824e83cf00441c3832d0265012602483870021036647b85b281af03644e04049802201241cc838501ae0a0c2e381e3890e09041c940d780220124116827d063e0e642d182c10052178c17680d704b1077e0378180809300441c2837b009200a4141806f038f08dc0c0cfaf138901262f1802914c64df4008853104fa012206ccb0915c23d6c58240a3892e1d8a008c0110cc6004424281df0882178c008847f0052071c1cc859d0b4624bc380837f03ce1b940e88e4b0a1219dc205824d03c603640379073030245bc15c80a283030e640f2890d1452156c32b40d9867606042bf88df03b603620f1c32b063e469c0f141c780220dfc220847f0e02193c014865f26fa178c2e9836b03a223dc2d985190a6248b48ec8263054224741d181c707320abc57b82ed03ca24345148a2300de07b2157c25122ae372c25e806f1485098e8b7923105d1096663184e0849f00a42d84011805200444a941e99b922c620b8c06f0c69004600885e30bca00a467e927f017e469c1cc824f090205c40b782630b3a168c12c86a7064645f40f44259a34e0df4683833b04b247540f58af71459098e531937d04c609661be833b0c9a19d40e3929a849f469c1cc838b04b2093c2ce85a3149245f42cd8daf0a91093e12c838b14c64df4127852f064616cc256857511ee0e9c1ab84e084b30e2c1908a2906aa3952127c38b234e36bc19d8f99061648da008c01103bf00a44a94011802211042f1824f0b46167437f802903be0e2c240817102de036419186a70c4643340f588d701ae07a206cc33b08ca1bfc037907323b2341c86680d904b2028e0518a8a84b31aac2678af303d6488c75c424f8b46167437f802908ea0c7c195801303be078e03781e90d5619dc33c81c50ab6253457a81e283d3269c47e8a1483bf168c2ce83991492166c125854883031bfc19d8d07219a151c0f588b523aa007c4594011805216c412c84410bca178c15791d9005216141cc8011038a43440b791070716092409a812d0056062c839806f212e028e05182ba80230dac0c09209002207a45118ebb17ae3cfc1db8428830300a42c2824f0302077c0519072857701bc1f2401180de0042157c26300524df453184d50552441c00d90c503620cec6d78c990e3a0e2a131c52f1c89096601485b1005211d400985310bca16cc2bc918f223907ee1e783d1210d07b65eb8c2304421d3c38584ef2706046a0b5c2650441023e26c84dd09be2eaa014c08f0052169c72f8d6e805300a4330808e809312b41744029805205ac7da4029811e00a42428262805305ac2cf808f0a5e16141cc805d00520cc45ed82630e0224bc310847f0b8621ec8c5844101fe012409a812d23ae2e640f68e5b21a2213434241ed836e2f8c4804049964a485c1698293049d00a60b5805d0b3e174c047852f0c1a0e641318701125e188423f85c310f619a42208029055e0ccc5ed80ff08ca07ec0248e5b0d0a0c2c54e404986662e6402e85850962012405781b9016e2f8c3ff8911136a07fc12c40498b0a01248c381ed057609620fdcbdb0cd22f4c5cc805d046e161425881c7195e0da405781b9016e2f8c3ff81fb15ae2aac0c4869e83f707fc0fd43698666017411b85850092461c82281ed155607ec15dc30d23c50abe16691a70aa909664dd88e7136900a633482370c1a0a8c2c288c100520ccc5ed82590efe0c2c4dd843511ce2b1a12cc8c10e4a3f5c563830b03f500a62c28327234e096401484d5049e1c944cf8fda84b313543928cdd04b1098e297800f0c59091e996811683f7473447387f315a242ec55241e9896e0fe2008c4d3002105ae2f185e5011e14bc3318e4481ff45144eb408f81fe023c2d3813282cb05ac0218165026247b20c0c1812065077e97c826b04f20394728408f83d207ec2cf8c47234e0b342d280ff0732023c0ef94030c0a1334123893b04c638b42ad82af085a4372157c36b0df5098e243884307163e8c23e90dd21b6156a123c0ff03f607a42cf8c47011e0b340ef9403234e0bec26682471fb6098c716892884c7210c1c58cdc83bf07ec2cf81e9188e469c2c281df09aa093c39284a91fb5093e26a872504c5077e0fd81e90462167c62391a7059a169407f8399049e17942f1906f0732121c7d181df0999093e15d8fa083bf25bc24d849703bd023e0f48231059a07ec2cf85a50732166c047830b1e660da2047c1fb03d208c42cf8c47234e0b342d280ff011e093a131cc011442078a127c39909aa093c131836b0e4a2a7c5fb8a6f1fb5098e1cc8337061e0c3447291a2849f0cac1929117199a121a047c1fb073207a407f86070b4a167c2cd8231188e469c1668263063e0c94187830d00ba2424127802b011e121a131c6070b3e311c8d382cd11960cac2aa424784c62624123896c84c719f425a42478972264a0f4c1e9067a0dac0fd80ff05460e6412382af0902098c26a877f18ee156c37d86359662216a131c1e9073203fc0fd8247055e120410184410c6a098c266929a8c6b07a40fd833d073203fc12382af04060cec1be836b0b0a17942f18675283e12c454f82fb12c625fc3ed8984855f) (ReplayFast.packedGroup 6 0x1241c584450e06060416b839908861ef4895859700de4fac15e824b009211145bd84a510a20abc26982790a3219fa16bc181011201241c58daf22e5033e0678bde857b03244d193ea830306040fa82bd00c60b6416e823304620e640248a1b1f22121c0a78e48857b06040fa808905ba08cc58682d918f21114381839900920a5c72a8dbd1c920b842ec41f5811201241c54181811201241c580d1073202cc07681f504660b2c659920306ae1b6c0c041f587320cec29a8daf061e39a20c0c60b11e902261c38089073207d40c0812d026a334a0c0c18101120c840fa8049088a2c9401185b100c633b48c490e2830302241958283046e07d403782dd0301081e06491a283eb022407580ed03ba0cac1cc804300920a0c0fa87b317c600ac7a88b2483eb0a0c07580ed03ba0e6411f88ec83bf11a418e40d7969a2f1465e8a02811302241c3837b01ae0a0c11b804903bd06a601283110809035e06b84450045063e25881c481af035c0378089050608dc1c3818186f601240c040d781ae03b407580890506085411f917081af02241c3837b0506431c129844300de08dc06b859705ae480a06bc04901ba035c15785911a6a12ec5a980511d3e421c20f908c82ff13040c8408984fa45cc04482cb04fa32ca0bac4790dd505be2128e088213362c3b68dec811333b4651827d06d60e1c113822f063e022415e8a1a8113089c6769439088a1c0c2218f970e4a02242cb8851019b01bc5804089888a12dc1d28b711afd01fe9598bdc8093121403f8131040e012403f888102e501260b7808901d601fc05a848108860334103844502d21afc38e83eb229a181c08481750b6211a4024817f067505d60378a8b094a075c5a980a8821301fc05a80ab22a213fc150912a819b0e1403f93ff050e18640238129021203340a38f50821301fc094812f021225d4066c0cd0ad9042603f80b50afd0226a1b807f80fe02241cc87c9090a0a8c10380dd170a02b405980eb028a21040cb81f517b6042421a83a1078a1a12084c07f170a02cc1cc80ad011203ac103884103ba13540318109059e468a084cb8501d6081c044807f01660e640568841028a065c267818f088a12143e481f517b605d4084839d082226c20bac6f515b21bdc56a4109970a081c03f84850f92022405980eb073202b44208145032e12c40ba81190122127420888cd0352042224ecb8501d6081c03f80b3073202b40a28197099e063c24e84b10112111424287c91082240c65581f517b608dc0ba81190122120496f91552236104443f81a90fe6289c85d8a1e83eb07741cc82d105960cc4192823303ea1f6c35e84a7093e11748d1449f897a127c4d844a7955e322466e449f8d2226aa0fac17501221f6c35e81f487433d9c6fc90470c72414a157cd93055d0e7643b8ab68113110c222807f004605a41b587c9090212141038399109a0b7416a80b301d62d742cb837d011222a41ce83a1093e156c0b886fa893f0224242844500fe008c426816905ba2d740758481040e22a41cc80b308860b542cb837d073a0e8404887c9031e2dc4819869e8743110c03f82d50b2e0a8c06e93f50ab6180c342842b16a602a452a439d899e135424f86af096a018c31181eb0c9a1b8a044c37d02d201fc2228023109a0b745ae844305aa165c07580b3073205bc1b587c909021214103833b060611940868089073a0e8425384b50962135411b8bb10dce216c8c691ad09ce1fcc3be8afb14820ec459c485ba06635fc563484d80fe05a43e48b8501d62d74165831f00fe08cc19684450046213403f8485065a1114011831f046605bc1b581591cd61f6c35e88ea909b1f6c35e82eb0db60e9c5b847db8732133c26a849910e5182e1cc834f04923dcc30547c9929e01fa301c7c91f0107d687881f482373cfc86f811a8823081c0a49275015a34b41248afe8117022c20891e489c71acc271449f893e133a2a8c5670c5d01fe2428b8501d61f6c2a88045040e030403f8081185e180a2a8c5510fb62e141038bdb00de2a54451848115222a3495e92450c621fcc3be80c922e62e5411b8be71a5a365c09c8a8313b60d2a2a8c7db170a15448a8837d09fa4af412891728aa31f6c5c280eb02d2081c95e855116ba01bc8b9837d1166094428382a1031e133c2ad817115151f6e5c28385050e1ef602280c1010244aa3bfcb05106635fa371c6af0d52479234fc1f5155205dc5124685a0ce41ec4528f748cfb353c28d85232141129617e8b068823129420846699f4611f232bc5dd157118d66a786352142148c84f46358a361474851462f8a46166488c91128c5b093428b4067843e44bc03345a59b76370a066c2130199146628c90490b3f32dc20f90928aff0e64066456d8506085406645559a7215b22a4c529283514ae2958ea71d82108475e452b8a56427c21190bc8a57109c212909a8a331ef465b8ec0897b2f0451843bd94760ef41dd8a8082ff1c740e0817f06fa0c7225dc52b16ad064659484bb16090226044819089730ec453244b78b62162c6fa907c81df23b407744b5895e47dc0c644a98b8e07421fcc6b720a23e921f2c07d22dd0b06160906086d300ec6c2430b87a2221a0ebc62f03ad0ba66f684211bd10b06850900f1fd2325484f42bb9c2a222470742b98842105c79542af9c2a383c20f8d9084b3))) (q (q (ReplayFast.packedGroup 6 0x13e22280291e7201bc6d685d3009e19a4769404f809e124c721404f8a3236b422283011da601bc0728933009e09f478383c51e2d013e79c8dad0ba6013c76c43019b5a3ce42e980e50602112a0b5c0410a4201bc136816a8fb7147c13c91dd27b919a60bd8f28874309cc0288033074208845ab93ad02f607dc3a686f126e24ce211ac577092a2f54848802508ce1f7c28086b10bca4ca20c8c051267a4c6202dd15b00b2016c1f5417f946a06440bf8234887f17f40ba44338b6a19a21f2d105087d081e1f280bf07320f940da81af121a04b419280430fb610cc10347db97c6218c66a8a328fb306ec35e43e5844e0f923e4d0030d2a3ffa1f2c3e50d890eb601a83ac87cb0f9419591d700b90f9616583e5242d1ef6024813682fb05f494a47b3852a0b8436f8d5b0452242a26bc03f09ad1dbe022833c8eb302241434271809243144ba82708e3b14a430d46f781960f5a2cdd3cd0b351bb693e91908dd72abc352c27704ea381a34fca55155d0c4e419802906262d9ca1282cd1f6a2f6c43b45738c4e1bf47cd4313877e350a087c6b315d2298c9be8573021e4da20b6c33d066a010c72e81bb0092262a087c52f10f615d4087405f8012017c6bd4167809205b40b391ec86031d443b7830081cf1a7c07383131cf5039e81580e70bba40b434f85d301ba338c1678a17017e4acc2d840e781ce3d74815806f202e05ec6f7469f81ce3d74815806f1bde18e480b460b80a24c8a0bdc52104e605ea132c52104ca489a2c1c52104e601441d04319842608cc1188295063239222abc2d10925039e0738ff9078a4012189c0e51bdd039e815900506563bec0738313234e39ec0cf90130a3e155c1ab8fcd056201cc51a858301ba00422c1c1c5202639ec6f780112192328c8bb91268aaf12cc0734519888a00a2189c0e7011209f4113831289eb022400844b38622008a073d01306563bec80280e71cf6067c81682c90a4a1db477d83dd9a1a002c1ee43f3892a4c22073d02b01ce404a1d3d38b22fe4d92073d02d0bba37bc13c804506563bec018900506d6084c1d68421082e409c80e845d010626e41f9822705960e9c259846d01ce4f1487b40e7810602ec49f844715a62b64073843d0aae0fac2da8ace896711140fa80b5056e29321f9c0bd088a02241b443ad8bba146c03783f309ea4e621b4c06f17f50bbe37f895284c703242f3844500de02fc451801108820174544936b06d2141c27f857905de098c0c189fd07590da606485e7088a469c5ca80bd0086004402e8a7d06790bbe5488a870b0a2a142e29245152e1fbc51c87d9151e12cc61542db87c60f7c1b442679cf23e7c720424d849a146413383370d521abc31183330466180c1cc82db03d6145c47191eb052e338a16dc24d0c060d0c243851904ce0cdc35486af066608c41198399114207444b78477052e0bba133cfb5049a132c28c86030686182c10d91c5067a188c35786a9090e1a7c3528399114225bc14b82db0b06099c8a746a5934e007c93b831c8c33121c30c88428c1709342658f950a32180c0c986a50c160c9c5508ec91ec247d47b2460b8a32180c1a1860b090e1b8e23e8399176645e2352c24d09963ed430183431e8e210a34fc4870c33192c45081d0849b180c28c824d10ca1af4287c62b0c4623fa126c603278a14648dc81c5088e093442c916a849b14640e280af016e180c9358343049a210c8f782490ffd093628c83332372111c0e280af016e180c35e862b0c46222c93583430732143c4d5861900560b5444e824d2351186608a92048a1f14648dc850e8a33180c09a812d0d3e1af48ba83310a3202d48eb805d0c32111a28cc6030a321a7e30193c511c60e6409a812d088e035430181bb05ba0b6419888611a7919ce37e8673227d06c60d886bc8d2321849e0464da3fa4f14223462585be0b5230cc39901aa10fc9bd82d48c171b4c9fd460391c600a22f9c52719bd16ee113884285733cd415c8f1d08363c6a2bfcef1082e3bba2b6c175032d15163ac83e28a331af419882dc820b04145ae44e7850e254a25ec399136e436a25dc0110d7912de5958b00896b02246e88b5c88ab13142608b2e800717bc005800308aa0f8a252c02905b90c6e10a8624862714c418986a509c10c4e18d80470a620e64252805d0626391c19b8cf50c4623d44b343138636129402e80470a6212d4193831311ba33d41cf913d026512d625a8313229112d672383370d6633d2252c531063e0d5c723431b8a620c6c2bc84a50b8e16ba252c531063615e423a8a33030e06a48c48c46892714c41cc91a7008a124c2528a170af2020433c84a7287202f2253c23f048216ec28b4493808a14c42538b95092616c2253c5c7117512960228531284a49fc35291a2892f125c64e42a58be203d4152449f8de61bb459a449d8aee17ca148c567052112362a586148823111449d43a5884215121d0c03323290d5e166853127e20c462228010861f464c19d42d7871635cc18e42bd8de6259214cc299274635da0fac2bd286e0e640c082bd040a02c407580ab03ea230c5ae848d133a09247b642bd80de060415e806303ea0b5c044830f063e0c440318445240633b48c48e6d094a155417e89068623012454a89ad143a2a4497f83b115622a12187c0631b5e286a16bca1b236601146d742bd8112) (ReplayFast.packedGroup 6 0x19c20b806f020a00040218f1f0436075c43587550e4202cc02480dd1c2601b403781d71c26057c8208a8b0cc60a0c1bd81c688cf0b14830400180de0004082852700ce105c7098033044a1d4440b87550e421d343d581f708ce384c019821b01ba075c03480512115119e05d807107d90006082852700ce105c7098033044a00040fb81bb1e3e42847098033020f1d543998106886f11ac84580510e0a0fd41f441078326049409080f502be403c19190408003019c20b8d27020a15940838f1f1c2600040c99061058a44b434b87550ea61d443998811102e048442b8617263a057c2f685eb0de2175c3fe88370cb100068ac8067082e04140fb81071e3e384c30685270436161415188250eaa1ccc21b80dd03ae00040af904109aa133c33b848f03e910de0338417020e3c7c08282a303ee20943a680bb00e21d4440b87ab0a4e0fb62b284d5099e1a1c2448593080e174c6924107820e07da160c0bb21f602fa0fbc067082e106c84d410580ce105c20d8105213505d607a85f128590416033841f082e3e0c753804502263c7c0dd8207020a1ef20b3c4cb1f29044e0338417083e3a9c830811302ce0cb483088591fd20acc8508115063e403a08ac0f50be222c2089c417083e3a9c1e98113059602b405a8fe900f60454196816720c10456709803101d603b48308045042616140ba81670426011408a4175a1423fa410790610b0a426416080f715c60434414846f005504567cb84cf0cca126425a41139c2600c407580ed20c20114109847301922d7408a8193015605d485084930d2e1c3484c81131ebe00aa0bac32d02cf0f148204115819222e2033c0671d6e16142cf40f38d5e1352033c0672126108485980f302b2424c0c981371e5a149450940f3a1261084859806700920e6405f939b22b603a47c98045090213542678677031a4e24962890081d30a8c5a94067a1261084859858500ce03a432684d481d3424c21090b300ce04dc79685250b0a03a485c90b31c3a064c0b380f307d611e408a4167890e198c827815f142503ce0c9803f01e604568fa90b081e711ac0629071214e01441f0879f0e0e0fb41f491350a8210bc21b8fc1088e1f0c16f85c70fde18140c485e7239a1bfc7d440e9a126108485990710326019c09b8f2d007e14940488d510d2e1c347cf90b120320454304846702ea28e40628985140e2f0c0fb91cd01d21fbc0ad914101e61c52033d093084242cc09b816680030004033416780de38740b38b871f25059e79680dd1c3a149401f83e10f521c8c324904f0f4a20440b3464982be4d3a0b3c585065a07d485c90710c9e1a5c30b41378086041e0dd8167026e041608381052735059e0dd804302cd05d60dc817507d5008600e802082fb19c40be40038a52000a30cc21711e9165629285948b1f147c9c544e5a2e6235a249c5850cf90fde03183f683f70f4c0fd4063888a018a218c90506790ad626c82b4880b04c432443438db2303218bc8d9170100860108c7a84330864523431386e61cea16bd0ff23390a9e1cc8fa484e3085c72441a98d663c420bfc387068503fe22280ff05b905b61138445016a399407fc06305a5033e00885e680c7018c07f8049042e09c406785a902da286c30c887d119e19cc267848708b226420b6c0cf059e2c3413882cd035216a407f80490af2085c17084430626008c8f9913f02da0f5c35586b103d61d6c2c7848682db085c3ae8842819f01bc0318a35019209c407f8049086206a4067801d2562101433c89f51ce62f6c4d68a91150e2a0c260919920d9033e13884310352033c67680d101920bb40b68bdb145905b672680c900de018c1b5890f27b21b948c48e6d232e05fc3bf811b154628b2067c0d101920bb4138806301fe03b40678e4d02d909c62d88023054e0a1c149806301ba13545ed8a210e4a1a120d4c0ff0eb105b616784930eb203441708251142e19e427280ed059e0124243827114e9018e024883302da0b5c35580630dca139474a416d906603fc0b681a885af03444198603040a03fc2bc821722f6233c50b831705d906a66588205042e285c18b88cf143505b630180ff27e214c43ac80491066180c9f8853108d203fc6588a17016211cc8c481a902da018c16b483391c616c207fc52f01fe4fc230cc0d11bad03fe02482cd00460a1c167857918ae3eac18986a7088603fc35688330c320f5a419c5790c4e3eaa339c02309c50e760378a368627169c0118fb5073200a402486030b4e16a42d094390aa619cc1898979155e0e72400c06f20991f7e37c86ef17410d5e99884950a1a247c2338b7f0225013e6d68f291e720d5c79d8f23009e13d601a85dd160620043ed43579e7213d41ab8ed300de00a406e87df1b5913d627a83571da601bc0278dad050e20cc06e895289eb0d5c769806f009e13d44a980dd106636b21abc04f1082008c2498dad1c860394027884100460dac03785b1063e44041ab80e723823bac1c7912b128d21066d68f0704ea3c8c79c884105a2390c0728f2900a244ca420cf391b5a3c1c13a853100de3c8c02784931c86039442086698a3e19a2420c4190b5e15dc79848339e721f7e31c8f288e8f10941d6466998d6001c864444b882e0eb2027c04f1e763ce428d8dad04f2174c79180351e520c063a3938a809f013c6d682791e71)) (q (ReplayFast.packedGroup 6 0x400c2918ca707c1002e18f832d01ce07dc35e800b20061f247ff808d1ff5002e18f832d01ce07dc00586990d2e4092005c31f000607dc19680e702c60d9c195800b05d2378a005c51d00620fb481290110346108c20a822507c2099c80d84f922821e7c06f800b21ea3f2c037828e87db0fb420d84211132402406f8fc700de17742b3931d01c6205427b8c7287db4034018839b8a3a071c1f084f7194d0d9e0fb832d0d7a0c7c0738367204a1a5c5c74367863e0cb407381f70d7a1a645c74163a04640a4291900f084249943d288110f46205c03783ec823f17c438e868926221ba43b884d10c66306409d87e103de339c0bb8367079e11bc70384ff02c60e6c39b8493023d11be3f08c1903de1dc4673817709a217c407a8211007e0f3c27f839b0ace1d2c026846f0a724432026c04d00ee1c1227fc633027603d4108803f079e1e1c3c487851072075440187f5286a14e42ea85630b8113f60bb86a30e8221144258713009a075227dc46b26324052278c8d119cd029e3b88ce680eb0b242b2807522c22074053436984f20da225ac2b3071e01ec148449993b2416a249c539261912367cf82a50be200c430d8e151c1e384c4168565102e2fba237c743107e1fd2233cd8b059237b2225c5230a52418a21bc2fb1eb10fb634b8523147903e607c84f90c5d0f0e0cf803701ea17c41c7915f02490d9e29480f50be24ef2183c5490a15000e0fb8002818704440084003865a0cac0278003063e3be42f880c31b56193c9518f20844b147411240c3860e0cac00181f71b563cdc78a831f1df20cb406182a3044e0b2c7748279071e0d9c79782d715510d9e774838f009e14742f888a70a7a3c9a061c32b000607dc6d58f211e6e030c13e85fb1dad030e18381f7065a0cac00181f5008a44946d58f37018613f4037827907863b5c8628367150d0f0e2fd8f2086cf07b415c4307865a0cac027800303ee3cdc28e8dab1c8200bc13c80e503ea3c9c028860b25da1c642e98707104e111a16dc955044e2502112c699038d07de00881ab888a008c088c06322550156165858c800706ac196832b009e000c34b811100aa03e6291861b23c2213a02ac32b063e0154719832d009e000c07c8c951c6103e6195831f00aa38cc0d5811101f20cb402780030d2e01bc984937b04fa122402785230b0a186c414882d0f96205c9d98e3d092a38fc35e842109e20bf455e41ab83560cac02a8e3883570cac78f8da313b23c62088c32d0656013c18f85f11dde13e4037832d0656013c29180030d2e0c7c02a85f11c661db40d5859881f30154196832b009e000c34b806f0a46161418f811101f213e42f885991c663bbc0d5c81b00764d5a07cc32b0b0a0154088832d009e000c34b806f0a46186c418882d0f4e205c2cc85651c76213c78d405580aa0114196832b009e000c34b806f0a460c7c07c802d0afe08442f881ab0596020442c80fd0182111404484ff03261e2c1c692b307862a5c4698b330f1a161c2a641ab8be21a5c29181ab1e363b7c7f1838f02fa229c4098829091a4c720d5c4171dc6159c0be88130bba4c7207cc0f900aa0cb4195804f00061a5c0378523063e08940fb8c050356204c87a882f1de107de76d8ee303ee3b7a112c045063e0cb416580fd08e62c2c27f91890f1507de2f886970a4630ec387881883571a5c2918567180a204c0bed0f50ee217c45bc40f9865a0154195800300de03e207ec8590112454a07cc5850d7a013c34b82b91616089c55e82fd0b0a0ae402786970b0a1af45d0844512e62c2c11382fb15790156196832b009e01542f88211063e037c1f780030d2e148c1b580f90962325430d8edf10520f3c3b887cb06ae3b943eb83072766114c24492b522861f742b0877d1dc21d2c2a192ee81f3013c2c286bd0d2e32545c78ee708423b7a02ac32d0656013c00186970b0a0c7c77780550d7a3bd4046c421171d0156195831f01be3b6c2b3805506ae3bca02ac31f06560cb402780030d2e01bc2f780e30bba3bda001c32d0656013c18f800300aa3c34789808d1e11038e2918fe10c35037e165858122761e2a046cda11dda17c4108808d0ac2159c8a18edd27460b2c3c5408d879e148c13c85dd1e1614f427d858e80ab0cac6d08f1308963c22001c32b1e120cac71b80031dba01cc6d0832d009e01bc291842501ca4322001c32b1c6e36847848055084a0cb4195804f063e3bb4037852301ca000c44f8f0c800703942f8802f10763c4421282890a460fbc2c0808d02fa2f547878003219101561958e371b4200bc196804f063e3bb42f88c5500de148c212883b05b61e7c3d487710e520c2400580f900aa03f492e80df01c606aa0e3c61b23c22122083cdff05663762082cdab1bda38bc3f08e1480cf0dfc1b3402d80ce105c20f8ea70013041410d8067082e0004004806f005a02cc3ac81d7151500b6000802d020a149c033841700de08943a88817001242842b29061263a174c8754009820a019c20b846700ce105c082821b03ae019c20b8009020a07dc00080431e3e384c0168527044a15943a888170e9a1eac0e3810709aa0fb426786870c56188c03d885d0be63fa40f086190ba634c2004c067082e041400080431e3e384c00b802d0a4e0894004874d0e0e082c1e984372711002600480f5201e0c8c97d9040838f) (q (ReplayFast.packedGroup 6 0x13400181930346430426a8861236600040fb832d0006002c03b804d034643040c981231fee0e3c18f809509aa15cc7cb86ff0656089c21b90c303ea09e449b4095a74647042694001814a011404a800300ee00c400580f503ee0cb431a81070002041413c85dd1606330c08a827d1f7d0456208893e820b4284082802c80030cb403b80a5020e00040fb832b088a022489580ad021242840168421217e26e40c0845d08d9042613c80df8bba2b22000c04500ee0c7c19680df10b20b2c0008089088a0da2083c0a500de0cb40838859059602242228cb8820f0254026807700160c7c196810722560294196831f001601dc0268095020e03ac222822724f2042413c8656821342847fa810921720b5c52a410780de2524113893904f242847fa838f0212258416b90b8814b0254026807703ee000c196863500de00c4083819f022a109405283de822b42844ec908e820f3b0c5818eb2812b013403b800b03ee0cb407281071d56149476185dd075a164475980950fb64bac737410781ba21640228077009a000c00580f503ee0cb431a810721423fd408481052171042686587650969041e2ee807704f207dc196863501ba2164022804d000600c400580f5042604247f683ad0842105c0838ff11fde4e2c041912508ba203427a80bb1372089c236873325fa064c1ab8dd1023a056490241098c6a037402280f5012a041e84783ad082e42a4082c083020902562b3838f0bba09e4037938b100a43d4146404d809a0cb40fb908520ca1494001800b01ea0cac04a84250842105c74e907f20ea0114041845d137211b40fa8105817603f60c99140812b0134196908320ca07dc84283ad00ed0136001800b00ee01340fb844b012a03f48308003001601dc02681f70896025424c80fd81ea109426b8193020902560268077001607dc00190630fc202448318835079e343c22585f101ea08440c9819901fa02542aa81070d0e044a083d07d00624b64269906b20f212240288491276d03f61e785f1006203d488987bb0f3e1e940ad87711022339c988861b0dd213f2026c1f701fa3a6c687800b0be2000c03b803101ea0844831844b079e42040e388490fc2306482e86e90f3e064c0ae815b0ca21dc40918ce70bea3f7c0bb84fd009a131489b856b0a72183a07ec0fd0326148c00585f100ee000c08281090ace041a082c5f1006220ec18381050d0e135468441099d1e048c7ea41058a4617c4018830714b2417434786890f3e11bc3d040fd8a4603f42b38105001617c4083d06100ee002c10882790bba0c2c82d410580161f8400140fd8016000c3f0800300ee00c400580f5024a1cbc3b88ce7071a3a3c02a8fd480ef002c0fb8003065a01dc7178e0901fa37741c78ce70eee1e9c52c8e1481fb07dc03b8e0900060c7c196832b020a064c0cf81231b3101de19680771c16148c0058bf100060dac6ff8a590f3e1ea43d287a10e6a204408f40778016000c07e85f10a461a5c089807701ce364203bc00301fa002c2f88697022601dc08481930346041c7084113807e0c1a083c1231bb2041c08a83571c1d042607e869700ee002c00187e10212044c6ec8107071e13c2089c045063e0b2c42c8055024611cc1d481b9219e034436d849682131a5c291800b03ee000c18f8c951bb2037c15d848c81fb01dc001800b01ea0cb407e80451c2e00fc29281090326068c71481130246377c2b3816324ca26bc3cf87a30d0e43d440b89e325b238820b1c4171c42020c24a840d088602ea091c04505964b52089c2a3056603040408dde8213385c29280f981ea450203bc003001603d418f832d10be03e4712807701fb366c01b819f024a1cc43d2884f1c2d01de1968c0f0006002c07a831f06d603f418487790f521f4422980771bbe037c71083db1c2d01de07a83090ee61da43bb87330566159c9c78291024604940ca807703de1d1207ec00b065a0e341c780551bbd03e600580030a461a5c07386970a460cb418f885f0016000c64a861b105220c43b887a719ce29641c68d911bb20156196805481cf00dc0cf82a480ab015407e408d80a2150c12f823880170c7c19681f70006002c04690291bda4044073851d10921e7c3e587a90e6a1e9440880f920421c1c01884fb021203c48c285e920ba0c1c3278687090e13540ac91d2821345048cf819302b23e5c332848681f300c407b93b5222215a4244868a811b0c7c19680e7011a1a5c00581f700060cac0848deb201e00c40b1864f03ea044c73b8425059203e2089d00f01ce1a5c291804510b23f2415985510226020c05d819306ae1c3480f41638a2a403a084c31f065a039c0468697001607dc001832b02c6378c084826703ea0a3e327851484cf01146f1803f01ce1a5c29188591baa0acc2a884171bca020c05d819306ae1c346f341098d2e119c6c5810901f1058e18f832d01ce023434b8523001607dc001832b02c6099c32781f5051e1774174900b06ce39d444c80e512d10d9e2ee827910b20d5c7f18593102a1c2c9c5900685d30a3c34b85ef1586038c73a856710b23f1a147c2b305923f1c42c8e7484cf0c7c19680e7011a1a5c291806f04f21774277880b1012204440b861509f24c720b1c00300620c7c19680e7011a1a5c1cd408d863e0cb407381f7000640046f0808d0a7a3ff2046cffb0062) (ReplayFast.packedGroup 6 0x6541e687970efa32cc11b8d010606058c90185cb0b9e050c1cc8227194222520cac0e302c6041c52a414386de07e4071844501221f7c1e687990f261fdc3c1814319660a2414981a721ca06520d3ca5f1746491c5b2414386de038c09d844501221f7c0fc83cd0f2e1df43ca881f0f321cfc3c98237113634041a58a5f17460c0c36488e901a21bb45b282b517350246071804902c60e640838a55035a089ca12943901fe0a240318237047e0244476817f0286268444d8a5e8287012419f8ccf088a07d44f9813f13ba07cc6a9863302ee1e5c3cc879304721df439f87830272050c1a381a7242627b4181811913de098622d93b083eb012419f8ccf088a07bc09d889b03ea2d9412ec177047107d66a981f484731e5c3c9877d0f0623841a541ad82c6038ca1c815d847a2cf2071cb8b01c6495439240e382c6089c071815b0ba601bc0d6925502b906b611280e314aa058c0d689f1197a20845a041ad81c6295411285c70ba601bc0d692ff1232277490d926713ed06b64d083791afd045e3f8873d0fde1e0c08b81ac81c700a40714225819a0e140b141a5834a25620cdc1630706190491e81a903350846311862b0a2d041e0688399020d07d65a1889b173d06a6948823d0f66286a0d2c2ff1685066e0c3839c833308f4142418782c6061c14340cd82c60334143415d92e205745cd419596c2296c9238b9c8317080c64640cd819a061e11381628303189c89c417d9cc228ca0bac23d0c21058e8848ab3088a45a20aeca5f16ca486c5d1415b8052122a091c6eb000240ca08fc44500524bf208bd20f248d041608b8af7023e373c12e8104823f2bdc13b8104822f2bdc13a810580020982015c1050675002e7848da10732002c08f81231d963c5478987471c6e0eb42108f11082e3c34022912508ba011404180bb0366216411393cb00b600ac4d4849505d645ac0f2840f022e141c1868250824701bc789821b1d4a002c78a847118be3c2a08fc0dd1b423c24789803500163c545818f0a80173c240fb800b1dfa09a4765806f0aae38dc6d0827501ca19a4789400b824600a406e84451b42047c71b80ff005e14c4785805102b601a4391880f1e1207dc6e38f1308463bf4994851f0352002c027415b84ea008c77e411f824600a406e8da105a23c24765826b00de14b40fb92af023e3bf2091c39902463c240fb8f131b423c2c0ad810f1e221054786936b088212720adc51f1dfa013c36e800a8247371c2bb8da11e2609e471b80e500de0e6478481f708463bf47888ae9009e048c32a8ecb0a6216bc7c2844512a9048e9c18f08823f0dd41bc80331e164bcc789410785260bac173823f0db6041c7d983aa823b169c3484113a21e12dc51a410787320a4c0c583ab05a6061c114802b047e331a082c001066d03e607c837906e2274a07ccb131409038e92791ea8183171c33740a78d661982052c073032101de07f84a480eb18cc31b4055902e1652026c6a90d5e07aa006c52f11ca21ea005c65504f64f52001c529277d000600580010be201340018077006201d405285230d2e030402a8113001a0a9430d81931052048c3b887cb1fce339c1da85dd01c615847f1914301062f5424493b71fc9003634b85230be20acc1c7856719ce05f43b9881310521da42c986150522152c006887080ab029c02a40c18d2e148c0d182a4814f013400080a50d2e002c2f88113000501560268001014a01d4005800300aa339c3b987690d2e01bc278819302463fa42b3828c80ab01d4026800b071a0e3c02a8fe8814b00040058003014a029c67387770f4e2962053c00b000217c4026800302260ee43f040a5800600040058075014e339c3b888290eee1ccc0fb832d0c6a01140268077006203d419580a5024a4c4403881930c9e03040c080ba814f013400581f7071a0e3c02a8fea814b17c401880f50e5e20a409293bb0c36064c67383c102461dcc7f58769051501d600580010be201340018077006203d410881f7065a18d403a80a5033e029c84f83c3024a3fac3978707211a0f44028853d27ba33dc3a5842f07fa039e2cb9094814f02940cf80f8814b17c401880f51d823aa4112914107c2044c0cd879f0d261d040534075809a000434b81f7065a18d4005800300ea039c34b85f102263a9a03ac04d00021a5c0fb832d0c6a002c2f8800300ea02940898c951ccd029634b80e680eb0134000869700ee002c00180a5033e0b24278838d00ea39b4113810680eb029402680010d2e002c001819f1f3e0b2403b810500ea09f4083c5dd01ca09e420881151456238c549410583ee0cb431a804d00021a5c05282c9020a184c03b410580060004026800b033e13c41c685f100ee00c407a832b0ec21d7c399872710221dd408e861509a20564327833f0716089c13e8a35237e48cc03880e5013d01d645f80751f710296026800103ee0cb431a800b000601dc195836b0d2e17c401880f504220a940ba861b038e06940ad8829105a30b43b8881709a2339c1c883b5014a3a8c1f98ea107a6159498e874b0bb616e429d853f27bd02963e585f104220f549da845309124c247508565263a1d2c2ed85b90a7e1b3a04ac06f1469000600081f7065a02548518003009a3b140cf80a4812b025400081f7065a428c00180a5801603d431a9140812b00040fb832d008a))))) (q (q (q (ReplayFast.packedGroup 6 0x13c6c0806f045a097626f84d9088a11040148b10845b013c6c0853109be136c26c822d059a00a40f78d13175a500c5b4825d2652225c25c425d809e36041688c490122356420c8d2e845b013c6c0853127e233142d785771ab201bc2b787bf0ed620ba110c4db09b22ca44c482f917a107ce20b83ff21de1652027cd45181e088464d84df09ba01441f487af0e0e1ee43cf822d189201146978525006a085c1f18d59084207cc6ba804f237508b626f84dd00a20fa4383879f005e34bc114c525279d089626f84dd266508866978c0f0a4e07d46a24217882e0ffa0fcc06f04d608820fac06f0082137c26e826b00a208843a483e882d717740b541f38596303c04884211aea0114292808308ba013c90180ba809f00d40dd804f06ae35a499f87cf274907be221802883d301bc7394173844e0b5206bc399115e0a540a2819681671b1404ac17301ae025402480d124f20664a128063016615cc4cc41a784e20e2a059d42500c6154c06892790886165c05982cb0002435c34f40b3a84a165c03180d1009249e42b9943901fe02cc5ed838b034e18ac3118270834f36bc35e8e1b1a2a1b5a0ccc0d702e603440249279088a0664501837527d1066617e817381ae02541cc8ac715660344024927902e628944d981f9088a2b2437c84c109d61fc43fd881f0f360f347ee8a9d03322b342c4855f1ea62b143358aa88333069c84e857282e7289487883b10aa62aa206bc095088a01bc9a240958092035c04a806f22e603244e28237048208f4572817316323d6c58e865d063505ce0378b1f0192480c8b9823d15ca01240b68237138a034458c8f5b163a0e1c0b98cad19ae28d204ac0d7073202540248445011207a40cc81ee83d307a46e482f7177d07be037816d95ca0dbc4e24095812a286c0b685cf0b960bcc0f7818307e2022413f41ef85e603447b68cac812b034411b8241047a08fc04a81ef015632b20f7c2051da202242184107840a3b4460890d90055025602482f3020e19e404a83bb15ca2714a128063053a1c7c58e8f5b1631041e57a83bb075d035e08380d682db034450d82e700c62182083c10701a205b41138b710a1e1d620d6c851012106a6212809081af01242228439020e05b411381a9284a50e41448063046e05fc46080f913d6035c6a981ad1b9228020d6c1ad169e290450c8b4a835b04ec65e8b6f04ba29b20d4d10b02da012411381070872111407c93e901f2230439289eb0df2354c3cc87950fee207c2758a69178640e45b541a7a84a018c5ad415d848205720d2c1f31469066e5ba8033112106560ca805d088a33f42c28bdb03364df4128806f04c62a5c36986d1167617120cdcbdb0dfe098a0cac11112a5061e0c1924082e705cc14282e1111e085c1208ca082e7144410b8db127561e2c143822f045a0fc41d184a70509058e0b981630092020405d82cb0546056488f84d517b61c941498a211c0a41ec7ba858320cd05ce0b18131042e02dc0408bfc82c71214040816327560a820b1c04910b2085c04080bf19fa23ec199839f04064a6c6cb8db1050e094461b8173087e4dec9f141618606183408c802a82bb460c6eb405394a2014a08fc53100220a1a029c0531469038e2bc8063005216ca048c06f01222c02066c015004a05f2048c0cd0b8e499c06685c7088a02440b180e3047a1b0c958911d03b6047c64882830452216419289c281c7061c0ae823702c20dac06685c7088a038c0b18385019e249c37381fd079a1e5c3be819503fa336a0cacb9b13e24b5c5a04161878e0f240b1827d019a171c22280e3070a033c9278b0f02c233244498b6507662e8a0b0cb4707662cda066c0e30122058c06688e3044a361c0fc89250dea0654113837b034a4b5c44d831302c21dec08c87f3106e0f643068283004600ac863934705aa02dc3e281b90d7a2d8c4418b0e832b08dc0aed2db02c5056e1818708828711140ad40918122038e88581628123066c0a1819501c6111404887df02ba069c0d681ef02ee06a45a38b4525822cfc336942909ba18c43cc879303aa4c343c192068353066c0718445012206540a1815d034e06b40f787df02c607d43c18793079a0dac0d441f581c6058c11e8a1b0dbe32cc14481a7088a02440ca8143033605740d68177072a0c0c1bd8362835b1f7c0b18a5d14c228fc52f8a5703f2079c1bc8d4709ba18c452992cf0f25069e0718163034e08f46598a1b06f61eca0d3c14301c6058c0838b3682bb050c071816302ba041c0b18d6b166d05760d6819b034e050c0ca80e3088a02443ef816302ba07e41e68a3f0f2608f45048783072e32ca0aec1ad0336069c0a1815d01c506b60a1809102c635ac5a3415d82c630743c98783248e0a240ae8cb2834f058c1b586531899066e0a180e3088a02443ef804902c626844f989d113ee079c11e819b13d232cc09f84df0b7a0a2414989dd0cda491c3c187850f26200c60e863106d6194c4f6414381c601240a189a103e602444fb8445032a1f7c0b1810713ba069c885813e834f111402489f3067e18cc47981a70f26354a0d3c7830092491c144916b240627a42db84488287069c14b816301c60dbc22280910fbe07e40ca83cd0f2e1df439c814302760e6411383871ab6286c11b82411a0232841818339023227fa0d3c36f01c6111404887df03f2) (ReplayFast.packedGroup 6 0x249b1847f2659003e04880090a5e007460984dd00e230d42bb80ad001e1a9c35688db073210ec591896f1a9607445a4832926c2151c1978c2118360d04612400f8aee0024297801d18264ca42d98c41001e0cc4194839926c2305c61482d31cae0a64136824121ed02b6004852f09be137426c80a70d66178c2f288f9099a2e9c1528bb480e3002429784df09ba13641f78415187a029c35993e30bc6179447c84cd174e2ed42ba82a4809f00242fe8c3107ce1ebc3dc8039188a085c61a87e7092a118401284cd08ee1abc2bd40398bfa1acc33093691e9a178c43d401d803a2f82013c28d189d00766188c2d044a1c1c3cf8c4f1881002609b801d001200e40278027006a02b40768207021203a403881dd1aaa10540c641dd808600e402784db09b2449443782a30326343c34c84c90516310a074c009004e04dc01a80ad003a03b41038109008600e46b882b11a9a03a4892418d809e14a41f187a50fd200e426d84d900e2131c34c8d0e81db00240138137006a013c0c680ec821300e40278c8f00e2325a076c039009e31a40388c70804f0074004822d0072013c26d84d9185a34ac691869501da346c04181090e9a1f94264819310de02ec05f8c59008a0a8c01341098e0e04dc1128d1681db106c99d402198da081c649401d801200740048109044208b4616806f18b203ac07681dd007234ac0278d230d2a012426e83990c3a06bc93c8f510d7a2f8c0108b268443088401a804f00e234ec11291230a1501c62948070844300e46388039045a3114037804301d603b402484db09ba08846b28d15035e49e42b68b1708b22c52110d38d009d0426004804f026e00c4084818d84fe0ab4159818c821304dc110815f06d6012422280391a5601bc69385dd02123ed44e44221826e11140048039044234ac67080890212349a110c04f044209fc15682b3884234ea156c0391a8109fe112912314b10886018804f0a5200e41f1879f0e0e08946a0818d809e14a41f187a50fd209fa09bc009003b00e45fa801d012102b60278529045a00e46228c3d00e310842a29350803b300c2108c0a8013013c01c80091a560ab400e8cfb0d2e13640378071016a2f0c01c84db09b2132c4c4869105fe2f42038c4db09b22ca42658b2e803b0024156813718b2013c01c8d2b0a46136c00e804517ea31fc26a868700e21d343a887cb102e4edc68f83571a36159403785930bba349a038c04f04d6314a013c82518fd007626784d50cee1a1c00482ad026e316402780391a56148c26f84db0442346c2b282b300e20074013807d080e06343df87ab0eae204c05680bf054620942c98c7f0ba64b1469840ad89ba13640768853015a11e40378b2085670ab4148c0950175088615684df09b2020c05d8443174d00261568137055a013c15a93590576013c15a9359001208841ab8c648443296415982210f3d002615a800884431c1c11040098072013c26c8291171200246bc42bb807234dc6a082b3056234ca15ac035007e2f92156c22d055a30b2159c4db09b212545dc42b1842e1edc93d42ad845a0ab461c804f26a61f3c3d2822d188221245f042ad845a0ac41568c34856308b461484db09b212541f989f9183e1814610838f16e50ab61168039188a159420b82170f56204c1168039188a013c614806f22c10a8626e84d9172109a620f84251a3508b601c822d1a56345c69389d917e908d61638470845b08d4116804f007600e413482911a8109a6294851300761094114879f0f4a1c1c3f483e71a6609a413fd3511a7509a626d84d9092a2e4a11ac03b007234fc6bc8c070452448c112422d809e00ec9ac80391aca08a43cf87071a6e08861f38d608073013c1168235056614a401c82210076144c13393591a9215dc2d78d610a62322c69b8bff07ce09cc38388ac844330e49ac803517c100e6027822d046a0acc01c852909ba09fc0088c25188230c44648be08073013c11a82b3045a14a426f84db09b200e42bb82670b6216bc3438531054208840318443175a2c4424a82ac844313740088221092a35b469d8c03119233ba133c4df09b2111412e84411706026c4bb403984ce013c15985290a2600ec11a85b11a06142c3cf87a921ea1d5c01c8c870a6216bc9f8856119760ac475f8269071e28d4668819f26bd0ace02784df09ba13646938d1717ea14744648ce1002202242218001158209cc63f40a38bb2299c051919a8543136c26c88bd08461f1a13bc0c900de137426c85af0b6617941cc82770cee25bc590427789b6136459442358966013c15a82a10076024420c82351aa233a413b86550a52142c89487a109ee201a11ac2a1056a013c01d84b3046a33cc1488ce4846b0aec02782b5054200ec159823526b23582159c2bb009e0a8413b865505660b2411a8d3685934d4c2f787cb105231d215dc2a1056a013c0488423096635b467782770caa0acc69d42a189660a8215ac22d09663094616804f188209dc32a8c31056743841f342a592de126c8fe40ff81fe00a2150cce1078a33ea148c50b051b448c1f3428b8eae1faa116c22d005208b4168826709be13643ac8443175e0bf4560422d845a09fe26f84d9088601bc588426989b613647aa426780de0972131c063059e08b6008855700de0974273404f981e35146be804f19360f9c68c87b4809f)) (q (ReplayFast.packedGroup 6 0x7400f91d500c6283c0ef40218b6a0124a15401d996206ec05580b1073203ac1f588c30b6a06cc02481070056007c8ea848f090d0026064895305de033a003c399000e002430f800d8d4e0032004c519000e14bc380865d01b1001e222851919fa1c040088667055619042ab8287134e0172002c0051a2e001469f8007076e320a003c0051a2e013c034801d004e0024002800718ba008469b8357007234cc01b8d40804f001469d804f00d2147c0138005003a317467f8ce502be068c5094069800a34fa027c00517f100de03785dd03e5009e196800880434d24424401d86620022002c005003a347c0108c8b0a5a07d45ff4021800a00740108d49004e35945ff82250e0e20145ec8d60804f001c00485330aee0b4413b40218426001400e8d1f000e00240108d6505a2024408784151ab9008626f84dd0a4a105c10b84010f560fa43cf91c6803b00745fa82250f6a1c5c3d787b9004234ac383880517b2349a010c0090bfa001c1318cb5011a15bc6528d1b042a4cdc2bb9361094202b40f5401d804e002401b801d180e1ed43918757004243a4679832d192500de0138009180e00dc679832d04d6324a01bc275180d00860288035000e01a437090e901ba0082013c03707ce1ed43ab8009009e009c5f4832f033a2fb2027c3e70e0e1e7c424403787ce1c1c3cf851f00120cc415a83e0804f009c5f2400f873200a40874005800a00dc0078c58806f4cfc3e687ad000a00da007c005001e01c43e687ad006f08945fa400f80120ca46654005800a1e7c383801c800b136c26e810908a2113c00284f307c1001e00384d91711001e0078007013a00dc212804f00fe02140478c71033e343a047c0e9001102160078037083201fc630819f1a05001e00384df09b22994042844312550216007803709b2001c52d8425009e01fc00480dd010a03b46388d41004e35e2042c00709b2137c2208a64809f001c007804f088a110426f84d914ca2e0c04c8976809f021415184df09b2013c5c184d9010a0a8c027800f000e110c04b404f8012024c24e804e810b02142219376810b0294003800f09b2023c014804f010a296a052c00f035200da047d0551609021603f800f18e206846b8400780fe07149bb8009026e136c26c8bb926ee11042218007011e0242003c4cb26ee1104258819300fe003c01b803b09be137426c8495010a149421282290b161e7c15187071a1a001c1f48c5d269634da042c07f006e002430686cd0d8e1b0426c8c711a82009c5df8bc30bc2208c34e407f806e003c00484df09b202140808419084a024c6aa83290a5e1acc66884d500fe340c0528b6901c60e3c65d41378d66110c220824e8203137c26c8b83014b02148fe4093806e003c20c84231a99023e01b800f0012106421284231aaa03b46a64085811e029402784df09b22e0c04780a5009e0a84049800909b6136421d843d0202021498792cd16a9021615081190012183436581cb03a61b0426c8b41259a445c25084a310f602141b58b9b107a27c2080c43d0876023c052804f0012040498784a109460464004860d03961b0426c887b010a2e6c46a89f08203023c052804f05420464004860d03961b0426c810108fa18fc5cd88d5090227c2080c08f014a013c26c81190542002430681cb0d82052c4f888d508fe2e6a052c0090aee02b4297808f014a17f48c5930f0942128c1cc896f0876239434685cd010e4b1c00a80850c063962052c009011e029422081ef093902b629786ad0bca16aa052c5770a5e165c46d85b306620b4a047c8b7014a10f421d808f0232003c0428137015a040209bc0090c1a136c0e586c109b22e4c4f88b410936235443d8b9a820300241a68093006e04dc00740a580120d34049800f006e00ec1e784df09ba13642cb88ef170610940568d411aca33646608d7918160404052408f80120d340c692cd011d0636004834d259a024c01b800f09ba13642208443172203b409bc4251a82359466c807102131f343d6801c81270ca4004404f806e003c21284231ae100de0078009009e316401b84430882345c04980ed1a562fd400e8d270f6a1c8c3ab8ab5046a33840008c7e81db1acc127409381da003c02781c5021100de007804f18b2137c26c81371706136426f897709b62eb447788f1006e1374223809304ce34ac21382691a46125468f80f71a4e2fd40c88d16826f003c02780ed0212136c26c84df175a0614651410998b2137c26c81370212299209bc4d9026e042452d413788860e64220800909b613640848a73125629dc04d8a3503de34ac21382690b12348c21d8409093629ec35781d1279a25ba084c19f19f503b600784dd09b203b4538808f08862e4404c898681db03b426d84dd09b22f2c04784cb088611045c88bcf049e4e145e640ed809e063c691404f809e003a074c52f04ba327a027cd171a4e0f9c3d787b9009e346c38388050a7a2fd40568c671a5502b6004852f0aee099c33085af03de00a4205840f0092225c592404f8012137c9a6856f27a6107465a8d2b1a4614bc35980e2803b0f9c1128c06801f30b462080090122003c6228421187a30c45f082250f621f3c00e8c13009e30e41948c2100e317dc0808456801f0024297801d1826137c26c800f26c617f423b80710d4e1ab40e883990b922e9a038c01d1826) (q (ReplayFast.packedGroup 6 0x3745ac8f00812701fc2ab8f0480ff470c6cf8f0300fe1e843858bd91e01023e2118090811b00a40274085807216c203fc52507c101f61d98ca8809f025440040379cca089c87d80b70485001e01b92bf000d006e1bc89ce800f001c7a58439006d001e004848b000e143428081430b65001e24584450052001c245800926f9001e245836b0036001c01b8c81050d006e1b5803709160e64027820d0c7a18ec1438531121a006a027c36b006e122c380839906620a042e382410a9e24345d24037809e1c048f584450052013c380839906d601f42e1807f228e23dc2ba8579257200da03fc04f06d601fc106864103d101fe53e807d86d60172027c36b00ba0dac00488431b8a09241258399009e01f414a8ed11d220ccc484830d23f60b7203ec5c707320bac16a81e515362422027c249073208cc11891e3133a0534096830d009d01c635486af03a1003622f859d0b461424006913e80c7018c9014069800e122a02cc1d10cfe15ea027c247005500e600480be804700cc1c0401f8b2e45ba00ec06f047a348200bc35b0a8e094400f86748013007401c80590012013c01180110329002600b862b0c46013c01c8023003a0e640348131038a1abc35480090262080c8f391bf216a0ccc18e88f503a20d6c2724069802e189c01c802300b21acc35686a7038a434419783292566121c88b80c909ca00dc0e840598072008c00e80c92782254a027c0390046005c198832d239e27943138327187e50848df8013090e1abc3549117134e139201cc01700721acc02783310aae0712027c059002e00e43598023003a013c0f28a2910c9013e02c804f00d1016600b80390d66434402c8069a2ca005c01c86a70d5a008c06481d080b3005c01c86b3038a0ca401c80170a5e1a9c356802307324acc02c81d10c4623d202cc5790a5e1b7c2fc815d0959013e00b80390a5e285c95985ff095a09041414005800a1cb2026c00503a900e601c93c10046013400e92aa809b005c33c92b3030e0c8c14340398192008e00e80290072008c126804d00b2013a026c39900720b7405b8023049a43ec0a283eb037630da01cc023049a005c1cc83311489008e00b832d004606f400e93c51add008e01181bd05ba06e405b82d521f6005c00e804d00b60b7c287803880b30b7416a917527820074101867b10ca07040c293091a61013e8ba93c100b1008e00b86230c560cbc4328dd7037a000416e80b7002e0cbc445886505aa18ac31183990046062c14b862c804718ac31386230a1e069a00bc017004601a200bc04f00e2005c35e407180d2080c0278399030649b414d89df038230cc47d401780e2005c02788ce804f080c8d281be802f01a4013801707321384175823f03ca034c5cb407180d2080c0278579142e45ea034c04f119e013c034807116ee1ad2038c04f004e093403486ff13be005c137839903c61382034c027009e007435e81c30afa04ca027c027002e013c8d0824c809f00740608069004e005c03e807105520bb4120804f10561bfc34884c32199013e00b801d00fa08bc1cc80c100e20aa41768241118a08f411f82eb099606dc7688405053e013c4b7407d804e0a1c00b4071808a49fc2ab8859115e21841754069899622ac8b58846809f1bfc5c64027804e013c00e806900e204cc35e4071899611ea034c01d088d019e064928080b300746b7404f803a004400b86fd009e08ac1538861002e0e6412083f8809f1bf49eb86fd003a2834955403985be0d7a01bc54704a21a0c5794023803a008c014812f025222bc43081b1028e2402011c11d003a008c35e8861006e46fc69e82d8806f007456e80230d7a06cc35f811d18b5008e00e8028802f0e6401180171f42093200bc023002e34740118017073200e409a80370dfe028434891cb090e16742d184751abe3e8c02790db2409013e2e386e48073008c00b801d073207144a986ff01421a44243859d0b461aac7d184a8806f00744a940238046009e348801d0021008e00e80270046254a013c0170002007416e8952802f007401b80b712a6009c01b8017008600ac8ea8045067a0074008936e806f007401b803900221a4201cc0390056013c0dc81b3006e0004013801d00b2254c16a91c500ce01c415b867900d246da038c027006e00e4015804f003a0164000895305aa02bc1cc8dd107d601a616f8d6e80cf142418a82bf01ae0e2a027c039005600dc0008027003a1af4027805980460fdc23488de809f169c37f927f061d00e601b801d007100de013801d006e081c0dd812d0fb20cd48ea913d0d721bfc0994037803a0cf48d3886110b20bac19e91a70d7a00740f281ed186e0932013c399004e00dc027805900560c34457405980fa06ec76881c300b2242a027c027073224341bf837d004e076c0f0802b0382132c7a34037804e07940ed81e100860114303802b1b5e070419e835302ce019c9024027806e009c021876e804f0e640138037133a013c034815500e206ec015848706ba1aea038c15503861aec243406987d6065c35e81b5235d013e0a4818a806f007401b803980221f6201bc01d00560d441f584ba804f00740a883eb0d7a180c67e401d803a32c41cc8205283e3d4405a844522e608fc0594021816a044200eccb1015602c41cc80eb07d6230c0dd81b3016a111401081070056) (ReplayFast.packedGroup 6 0x1df498092d681f305dc0bc8b6d177619ac9d1815b169902d61ba8439159100de1cc80b501f2280c1ba837915922f143208029006d03e61b580ef87323e8205ac0b5090a191206ec24125390236024808c81ab1cd409040d1882e0242014c049005102fe1498c14816b02d405ec06f1a4102d607c894f08590046000801105b9029e2ee806380de2c6a024c1ab0092111406e8063014e02d42d88e83093a002432e848708d6192c23b8f4b27ea156c08580bc816b018c22280490cc21ab43538399016a2b9ca1586470c0102d603184450cc20e6402485f90c3e17f40688487240a053c0ec80b480c7018c0cc40a39e9a1d8a031c1ab0146233c03140bda0a637e482382e3207d02d60a980ee815f4a643c084e8813b1adc00186b8811310d4004809c81030dac7d0800680b309e41368dc28023081c0108043017602fc00890fa804304c4040802100d2121a010c021010204c424340218cc6008405a8089009d008604086630042081c05e8535015e197c332804306420e640dd8447025a475c06a805914ce10ec1614059a20a0f944338058817b04c40408043017a28a41bf8156804300840084081837606bc0da808101f62fca040c0430642047c1cc81af036a24340cb85b501022a9c8b78446823f06d40d78399176624340cb4067888a01140334111812a044200bc6d3002d04761c3818081f7076407d4041806607e2011c0410045042e129804e80c3480c7c3405f80c2017a07fc3990b3503b600080ec81f7079425e40d38b522faa067c04902c902e625f8cea8117188431488fe810f0cf400a8f3c808f16c402380090026032406791a30172013c3c7823d22d64574045806f0122021c0088f3d0c4e1acc37b40cf809e15e408f85ae81171f5402740478192004c298804702564fc48d140478a624fc403787c10116033c10380c900de2aec29883250002011c048840301a616cc2ba82eb22d6468c15481e10216014c257894b2061034e07d83d68117033c0648abb0a6200041988047073215dc06985b30aee002407d86ff0386022c72c40d38aee03248ae878f0b5a45ac8d181e101a6090400188c50826042c25540cf819201bc55d8531064a00041988399019e15dc07f878f0b5a4a441208d57019503fe2bb80c900de14c41cc8f850196474412285b2819f081c0378abb0a620c940008331008e0e6407f8007019e16742ba90ff00a610e40488007040e01bc0238c7d01323a3c7498d15082a4f8c74b40ff80020444948836f0211033e1b28f850195006e49b82ff1559005602380148033263c1764013808e004c00ac04305ba004c023804301fd004e027811d0026006400a8ed1012a0dac064806f008e0a0c11b8129019e006c37f8f4e8253013c08e838706f602542ef81290211006e0378a35009e0e1c1bd836b0192033c37f83bd1bea006c66b8af0825301bc00c8015002604647638ed102220694189411d808e0436143804e8187030c037810d13962cb408b836b01924f0459a811d1952024208ec06f06d6013c06493c1166a335c51a849f23d602544aa81ff15fa433c181837b00022bbc09d8091050612fc11b92d32401043608b804f06f601bc0869107046e047400d8aea823b0254037804f06f6045c0869107046e090406482eb019e1bfc000836b073204bc08e8129053a335c51a88c7219e145c191804f023e14d2097c04f046e045c1bd806f003626f2086c1170192013c04a80cf0dfe1b441bd806f021a078411b82df07562714094c11d02522be457541299eb62b7c1d992fe823b3d5c5974117812a013c08b83870bbd045e04a810f009e0e141bd800102220af4084c06f02122512088c06f1ba62722087c06f09d9043602780010505006e0378b19070a171c22280cf0dfe0c440378f5b00362732084c2ff15d904062cb85811a21026e79082c51d99026604c809b1469028e35980a30202157403141018092000c2438f4b0c964482051c0490732028c2718486814716a42d083990c85000e00185a10b520e6427180a30092190c24340a38052000e00486b30202041c7468e890d0e39fc0018e850bde14740e38d8c8007041c0808e7f01f61ac43598003022204ca001ce7d1d1a157494380a308ca01fc738803f0005041e04a80be8203002404a811281f7168c1cc80fb11ca4334372854700b903ee35986ab236a032428480090b3a1acc35591b507321ac41c985d90882476436b84cf03c24e84340916e81db092418c40eba37a2f141bb8ac906d605d463740e9808208ea06cc03f007a416206bc2dd009d02c601e930300d502b68eb890d05d902ae01690bc814b0cf4015810d06a20c72050cab3013b4fe4563409784b2093a049cd8906ee024a00fc01f2415006e245843900de0274048801b019632a44e3401b813a02448f586e7091604fc5bb85c7012e07f421c8227268e11040508ca9097e001c43a801b022e4802050d347044e07f44ea89e10ae227ec319866d22c61e640e6873f0f220c0c642888d134a282c73282d5016e165c0be920b27a212c430686a0813b4f1404e934701f5027603789c4812f01bc22289130122111401484450b8e499c490843909164d1c48d891500fa245a049c94106da257a03fceff1e06367c03f8e3501ca09e489980511e0101fe0498ec900fe3c146cf8f0304e614b4143806f011a)))) (q (q (ReplayFast.packedGroup 6 0x5060378db316a637ca06fc05d1bf6041414280de8263161454c8090825f011414841138012189c37e81471f35044617e814081a708cc06940d98076044200bc6df002d032e0a1811281934a4c02440c380062dda052c1d9014902be01d80c2813309cc0cd4097826204ba046c009026200ac18180d909020e141c4837d06d6051c0488b770192032c04680990176025c10084bf015d03260a482fb27f203220a4c2fb158d032617d8d7f007629e487b403b809e0e1402780c901f6000c9e28441050e25f403382eb0b2e00ec0d641478052000c07d40ab80aa02aa0a2c003020a0b5416e817105be04ee03883eb09a901d687287f310721df4379837302761c2403a816125ed037606e8ac8828704fc059414185fe023a06ec2ff01b904fe3808048818b09cc238925f018904f616f88fe81d347fc046404d809a01c4313848701b30e14059404d80120362011c0e90046013206cc00103ee041c16a810700e2189c311862b00f24a7413880d906b1015605482b9244e09943a89089214a01548564095a2d601e2023c095008d04de04a82c081030e640404011812a004209ac3990421043e04a810e82130254084401b812a006a056c399015904ce1cc91fa825f0e645fe40c1812a030208ac0950229016e04a805a825b02544cb412b812a081a094c3990865049604a8d30824302540c44093812a024a08fc095128504761cc8bb28237025443c4113812a2652085c0950a05040e04a85be81fb02542ef40fb812a31ba07cc399118503de04a820881c7025449c40e1812a24d206ec0951245035e04a8936819702544c240bb812a256a04cc0951305025e04a897a811f025449e408d812a25fa045c095125901ee04a895c80f30254223407784a2192c3ff40479f62397201dcd1d09a9009e6ff80271b1e00ec0fb80788077022c03780771b6a003c28f80271b1e00ec19283270016011c26a8e051b4e108c1ee40479be2003c705865500f500ee6f0804700ee36d4119808b1be2009c6c7803b011a382c198800b01ea023c3d48735024a369c26a80910d6605ba047c00f0a3e009c6c7884f189631447048e051c06000c64f408d804e363c01d800f0caa3412045c04700ee36d411383991f4237c400380b2808f01bc6f88027008e022c61f804f087205b2045c095004e044c6c7407b8d0e032a023c0271b1e01e40018095008d01de10d80271b1e02442128e0903ee0a1c03b804e804f003c03d8db5004e38246ff816b1c0101ee03d80910116380c20b8dfe8117161404280011be2011400780950732449404180bb0bba1bac04081731591021604a885880f7155c704407983523822038c6ff0093000c8f5403f8a42146c7bc403980064bf2007c00f206a07dc840807100923a62007c091001e4184212803f1d31003e840800320c201e40058095049e1a1c01c800f012e0a3c8414039812a000c12780290072021483d407980f601e48408095040e01c474c4079812a01ec1038e9900f2000c8308091083241c42bb8b7c810b3a64047906080f746ac03cc08d00f2012406b4079811a42047038095040e3a64352906120d2109402880e50e5501c60d49060809300fc8304039809200e201fc095012201c4210907b005a020c7b1800b007e14941ab907701ee0f843d4875701fa02ec703804500823dda038d081004f000c04a8084804b01c426a401d85b2000e2208002801b14f429f8fb6800b01bc8764003805211142e981f70b0a178c2f2808d04a60a1c98b806700de0244001808b004a009c08d8a35001a038c2d984550ac20694002895112ae00741df90f3090a195416d401d9d16451c63e400583f601bc2148099110a147c7578d951d6a083c03d80510a7a163c0708035100a203487a87070e961c1403c872122da4c64182844d028200143708102801b07dc1438067011601741cc800d0039000e01481f700ba0e6406e800d003a000a06ec1f700ba00a498b82f10a8e1b64222800f0732298c2d9857709aa0d0c9f284cd27c633c4232802a804b15dc231940d27da16cc8818025062d009e0138006810b00a404240d9844e143c72f862481a716a48e240cb9bfe1454705405980b24b9a063c02d0cb5031628d90fd0be502d611e80ca804f04c4013409d9fa2398c2128fd281173a1c1eb85770052013c06493170b5e11048ec407d8002018e0fb82dc809b036476640378166018c0268037140602d4322404d806e12140694037806e2f1403e87990fee037201bc485006e2f141c38037178a013437e862705560272026c0c5177d00de501803714d6025403e87970f321df407d8095130200dc53581f101f20dec5a6813b01160132062cbc7006e501203ec6f5012a260401b8a6b03e230741e680c7178d00de5df8095018a2b240048091012a093c031803700124d1c5e3807d16d903ae0988203030a070206ed245177d034e04a80ea819b07dc16c40c78aa6376a062c2fb1301022e0e481cf1302031c5d4928f16da4a7411b916b0512042c5358227047e174406680dd018a0cfc1cc83b101a60dac075864501163b1c19c811d0606120c5e392f1176e293c3c340d3873208e48b18d47178e2f14069817e821700dc0048bc70dde0ecc11c83cc81f71e5c3be8799130207f411380f901f62d34085804d027a194c5db410b818e079c5d440fb8f2e) (ReplayFast.packedGroup 6 0x7401891fc807f044c0278285046e08f401f804b00a63d6c02440618cda02e4048405f828e009202ec293004b009416c4037800e0b62001c003006d015e0018ac880ab000c05340538006043a025c00301b1012600181088037000c00d4047800603a2022c0030259010e00180ca8083000c085403f800603f201ec00301f500e60018702806b000c03d4031800601e494e86af0d5207ac09a8009000640ec03c402f8006045a013c0cf008d009600382d4803f000c092401d800601e200bc0f906c1005600a800305fa0bec045401580060372006c2270285001e00182cb012900160598003800a013c04882a3002a003400280030ba60abc0638279022a03940038aa11a6a01040bd8751102e014a003c00101220054003800d0006435a003c015001a00140018017003a09ec42880390286013c2e38acb0caa164401280ef000d007600a800d01a1005e006801500060aba00ac441003e165c00e800d8122007c002801700d200541c58001001a0d54013800303ae01642108144804f110400a8017000a01a4000801f0716003401383550546000c55085d30112008416a82df027602aa013c0031c3d003600f82a3002a0014034801707160cfc00084410006041470f800315420034018802f004d00c600190af1f8634a402b402f8006174c6138fbd02f63d22006c0031542174c0168027184e00bc2ac938b001a105c7dd402f901e20243ab8817043e3d142ca8f40804f000c2e989e7101e1d5c10f85a51b6d007e002804e802f00541be838900e2001400b801f27ca135435f808d1b6248c4082401f80e2007c00b8015000205c200fc4b10e4a03ac3ce4017802e0054067837d0002056403880050006174c00f8027005e370c6dc8d9d0a364e2c40780a11b7e4d9c06a402f800a005406780710ba61484017803d04b61fb43a7870b01424e2c2ac8e191b9a14dc02d8250805f148400185d31b4a36ac9c582c524be21aa013c01f002e0054067800102b201c40018e2b1b52370416280031c56384c4df83a5024e00b4713932f1c45007e00b8015019e00040ac8003003e009c7c68ecf00a200c403587230f522a841f08f82804f01c40018033004e4d9438d874f266a088a013cf25215e0b1429380b11336017c0c981a309aa42aa00fc005002a005c067837d02b2000c2e9801f0066148404c87ed04b61d543a787210e1601ac0368559009614dc1288fbd1daa0b1402f83bf0189007e00a80cf0002008c0028441002a0df4000815900e2000c2e9801f1f1e146c12b8f43004e141c29b91450ab23e2440687a721963df2013c25100b602847c5401f8006174c9b28723101e2a849c54017802a033c00081590006174c013800f001600fc0188123002e0e9c7b840178246001400a80910112009c067800b0062003c0ac807101321fb4833875500de135439980b10326141200ac06900e2171c00a801702c60bd41754017800a3f7400a8049002e01c49d58003088203cc0174017800a013c00a85c7172a02dc04b8091006a017403893ab002e11048a2401780e236c400280031356016c03b8486802b005c00285c7172a013c00f8035002a0cf201ac291012e001a00fc0050b8e2e54027804500e5005e2e38b95002e04bc00f402f90da024200fc07f002e00140388abf0df5005e00285c7172a013c05b8097002e02b419e4017800a013c05b85c7059604ac88e82eb01060794119802b002e08649024005807200d40388069000a007c143828500ce0b2c022812b01de121c37185c700c2016c266845b0265007e01a8107044e0a1c002c035000a019c1659056800b000c01a802100e2001412985d30882007c392810709aa0a8c16a8aa10122165c02a401f800600d40108441005e2194061801f00de00d4220914f00e21e740018aa10042001412985d300aa0242017c04302d2010c01a828307d60b7c017803a808700d4141806900860fac16f802f015d010e01a844100060084034807101860794243847927c645141a4850d27560292010c021008604ac09b407381020a4201ac073000201cc09f80c9006a089c05e403580fe094c00185d30122435c2208597013a00d482187671cfd00d6001807f000a094c2e991c9006a02141808e80810b00d400191c9000a094c2e9874701ca4bb48254073850e000c09f82dd015d014e00185d31d5a3a7c2ca8eb0805f000c16a4005805e024415180b5000601cc84f809f00a600140428b531f39001612982d504fa001204fc003005e024422080b5018e165c0664073812200b4029c4410b2e00bc0018172805f00bc05a8069015d00be048806f088202d4001802f1d8200b4753859700a6415c728405384a64e0a017c441000600bc2cb80c6805f00bc21282530ba6384c3b38fe8805f000c7f9805300e6064c12980031c5642bc072802f013e509c30540538122014c068c003018d014e2208597018245bc8f9807103c2496c029800e816b3ed405a80d11a3a02d40488003000e360a05ac03b020e0244001806f0a56360c02e80b502261352068c067050d001601690af1fe642dc0028fc28107030c53c407f9be601fc0a38dfc80ff04c403f812b1b66009c16280831bf210843e94083826201fc08d80d11bed01fe098814101be024420b8df7010601142108df900b6358c07882910326470c03f852523e1)) (q (ReplayFast.packedGroup 5 0x9400282830122013400380b7023a0b8416f817d07d60984984800a800f13543928007001d000e00c80010056005c1bd802905ba121c5af828321f600940488003001202dc01c801b0372002c2c08adb0251000e000802b0032005c0148283004a03dc00d86d5007200a435e93c905be000a00dc37b00360b8416f9180803700042154017806e0e2a00ac07f002a005c55f8287007500664a780048017002c054401780163da200ac00b1ed5003e7ba800b828e004410d800b003e0cca005c01b0016013c10d842b002e050c1b5803f001e01f4012804d0512047c00c80148037086c005804f002e02440a1801f04da016412a802d05ba0094015804d05be0a5c0eb842102e21f8c35f801c802b011400a92b70035002e005821b050d002e1298d0b003e07dc01180910042002c70a803304a601bc10e909f20223c8407a8755041600bc0b9908d07a201443fc8711085e0fd40734023801607dc70a8ea901ca01bc84f86392119002e00882531a16002c129821b00460b943a7870b0a4e384c2ee8e1327163832005c2531a16002a00ec4d5003a121c9f281b923fa10f4553811d032d003e00f802a8017002c023821b070a0e1c00f802b05060124017800f0096426a007c01f201e003c129852703460fea024c05504360a0c00f802b008e0e141c3804900970074243804d00b6174401c84d5099a028c099811d27610126129821b00460b943a7870b009201bc5ec90890bba1a6c062404997b2416a005c1f70436002c04d801f00561834293836b1e3e0e8478c40478436018c017403b8bba015a00fc00504360a1c017821b050e0c8c0fb853505060e1c1908385004a4f24170813d05be341c01c86bd0007000c3f1801e806f0df41a78031820a004e01b80310082004c01d8379008500ee02b8089028e013c17f8d7f00ba047a01bc05705fe038a009c0090082015c0898acb009e044402b92ff05fe00541d8855301ad00460088013005e0432008c011000a004c1434011828e004200bc02105b9004e00980490075004e000804b00260a140274013828e0c9400080130232184401b8143052a005c02180411086011c01f807f04be023c03a80e08097051c08c8237007a089c01b80ed008f04840218041062600fc07082fd006900fe17d82ff00ad001e0838b71000e10aa00cc12300323f3a018c11100ad006600c8fdc804f0df45258025052e03fc90680d304e100661b5806f0c0e03bc4ed400380620dac02f800900fa03dc00e8027009a03048fe80db253a00ac00c8101046e0c0c09c81210006011c44187f30efa0d1417f80ba8063093401f80310093089c0024031810e) (q (ReplayFast.packedGroup 2 0x50a000c00106d6001c00280290012000c2dd400997b60a1c0094007800200a44a78043007e0f141e583770126045401380bf0206035c030808e800b0a14018400180320004014801500fe089c00980430082041417e827904be019437a8855006a000e07680248003004400c80290006121c000832300fa) (ReplayFast.packedGroup 1 0x1e80110002003400c8003000a00a4012800117b60cf453f80130c4204f2001c001070e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33442 : (runProg 6 (evenMask 217) (s33442,get4 s33442 0) p33442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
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
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h42 h87 h88 h90 h94 h96 h100 h102 h104 h106 h108 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s33442 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R (R Z7585 u94 94) u116 116),(R u1 Z3 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R (R Z5038 u42 42) u106 106) u112 112),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1893,(R Z6008 u68 68),Z1893,Z1893⟩,⟨(R u113 Z2952 113),(R (R (R Z6830 u68 68) u94 94) u99 99),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4058,(R (R Z7730 u94 94) u116 116),(R u65 Z226 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5192,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6196 u98 98),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3165 127),(R Z6973 u99 99),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4672 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R (R (R Z5383 u42 42) u102 102) u106 106),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨(R u113 Z2527 113),(R (R Z6500 u94 94) u99 99),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R Z7109 u99 99),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4886 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1428,(R Z5791 u102 102),Z1428,Z1428⟩,⟨(R u113 Z2745 113),Z6711,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3579,(R Z7253 u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,Z7621,(R u65 Z26 65)⟩,⟨Z887,Z5061,Z887,Z887⟩,⟨Z1941,Z6051,Z1941,Z1941⟩,⟨(R u90 Z2995 90),(R Z6862 u68 68),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z269,Z4184,(R (R Z7767 u98 98) u116 116),Z269⟩,⟨Z1074,Z5244,Z1074,Z1074⟩,⟨Z2338,Z6248,Z2338,Z2338⟩,⟨Z3200,(R Z6993 u98 98),Z3200,Z3200⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4750,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 Z1317 90),(R Z5404 u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u49 Z2545 49),(R Z6548 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R Z7135 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z689,(R Z4912 u102 102),Z689,Z689⟩,⟨Z1492,(R Z5815 u102 102),Z1492,Z1492⟩,⟨Z2788,(R (R Z6737 u68 68) u94 94),Z2788,Z2788⟩,⟨Z3633,(R Z7332 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R (R Z7649 u98 98) u116 116),(R u1 Z45 1)⟩,⟨(R u87 Z950 87),(R (R Z5120 u42 42) u106 106),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6091 u116 116),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z3051 127),Z6899,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4292,Z7851,(R Z298 u102 102)⟩,⟨(R u24 Z1092 24),(R Z5288 u112 112),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2363,Z6343,Z2363,Z2363⟩,⟨(R u63 Z3235 63),(R Z7034 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4782,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1343,(R (R Z5621 u102 102) u112 112),Z1343,Z1343⟩,⟨(R u49 Z2606 49),(R Z6595 u99 99),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3458,(R Z7178 u98 98),Z3458,Z3458⟩⟩,⟨⟨(R Z720 u94 94),(R Z4943 u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1520,(R (R (R Z5848 u42 42) u106 106) u112 112),Z1520,Z1520⟩,⟨(R Z2829 u23 23),(R (R Z6761 u68 68) u116 116),(R Z2829 u23 23),(R Z2829 u23 23)⟩,⟨Z3672,(R Z7374 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z147,Z3986,(R (R (R Z7694 u94 94) u98 98) u116 116),Z147⟩,⟨(R u24 Z977 24),(R Z5164 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2130 u106 106),Z6139,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u108 Z3109 108),Z6933,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u24 Z359 24),Z4508,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u87 Z1168 87),(R Z5343 u102 102),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6455 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7073 u99 99),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4840 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1388 u95 95),(R (R Z5676 u102 102) u112 112),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2700,(R Z6663 u116 116),Z2700,Z2700⟩,⟨Z3505,(R Z7228 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z748 79),(R Z4998 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5955 u68 68),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2880 u40 40),(R (R Z6807 u68 68) u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3739,(R Z7443 u94 94),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3795,(R Z7589 u98 98),(R u1 Z9 1)⟩,⟨(R (R Z810 u96 96) u112 112),Z5045,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1911,(R (R Z6020 u68 68) u116 116),Z1911,Z1911⟩,⟨(R u113 Z2958 113),(R (R Z6837 u68 68) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4088 u102 102),(R (R Z7737 u98 98) u99 99),(R u65 Z237 65)⟩,⟨Z1023,Z5200,Z1023,Z1023⟩,⟨Z2295,Z6204,Z2295,Z2295⟩,⟨Z3182,(R Z6979 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z440 65),(R Z4712 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1260 u26 26),(R Z5388 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2531 113),(R Z6519 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,(R (R Z7118 u94 94) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z657 79),(R Z4894 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1436 90),(R (R (R (R Z5798 u42 42) u102 102) u106 106) u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2767,(R Z6715 u68 68),Z2767,Z2767⟩,⟨Z3595,(R Z7257 u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3842,(R Z7630 u116 116),(R u65 Z30 65)⟩,⟨Z902,(R Z5069 u112 112),Z902,Z902⟩,⟨(R Z1947 u40 40),(R Z6059 u94 94),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u90 Z3006 90),(R Z6880 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z273,(R Z4220 u102 102),(R Z7775 u99 99),Z273⟩,⟨(R u24 Z1079 24),(R (R Z5251 u42 42) u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2343,(R Z6260 u99 99),Z2343,Z2343⟩,⟨Z3209,(R Z6999 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z486,(R (R Z4761 u42 42) u106 106),Z486,Z486⟩,⟨(R u90 Z1324 90),(R Z5408 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2549 49),(R (R Z6560 u98 98) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,(R Z7144 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z693,Z4919,Z693,Z693⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5820 u42 42) u106 106),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2797,(R (R Z6745 u68 68) u116 116),Z2797,Z2797⟩,⟨Z3641,Z7341,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3875,(R (R Z7657 u99 99) u116 116),(R (R Z87 u68 68) u98 98)⟩,⟨(R u87 Z960 87),(R (R Z5131 u42 42) u106 106),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2083,Z6099,Z2083,Z2083⟩,⟨(R u127 Z3062 127),(R Z6907 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4304,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1096,(R (R Z5295 u42 42) u106 106),Z1096,Z1096⟩,⟨(R Z2371 u42 42),Z6404,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3241 63),Z7041,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4790 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1364 u31 31),(R (R Z5632 u42 42) u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6607,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3465,Z7186,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z728 15),Z4949,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 (R u24 Z1621 24) 32),(R (R Z5852 u42 42) u106 106),(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,⟨(R u127 Z2846 127),(R (R Z6768 u68 68) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3688,(R Z7420 u116 116),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4024 u42 42) u106 106),(R (R (R Z7702 u94 94) u99 99) u116 116),(R Z164 u36 36)⟩,⟨(R u24 Z981 24),(R (R (R Z5174 u42 42) u106 106) u112 112),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2135,Z6155,Z2135,Z2135⟩,⟨Z3124,Z6942,Z3124,Z3124⟩⟩,⟨⟨(R Z375 u40 40),(R Z4615 u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5347,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R Z2477 u44 44),Z6463,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3265 63),Z7080,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u108 Z601 108),(R (R (R Z4869 u42 42) u102 102) u106 106),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1393 u95 95),(R Z5683 u112 112),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2712 49),Z6671,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3521,(R Z7235 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z755 79),(R Z5021 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),(R Z5963 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2912,(R Z6814 u68 68),Z2912,Z2912⟩,⟨Z3746,(R (R Z7450 u98 98) u116 116),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,(R Z7595 u98 98),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5051 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),(R Z6028 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2976,(R (R Z6844 u68 68) u98 98),Z2976,Z2976⟩⟩,⟨⟨Z247,Z4116,(R Z7744 u98 98),Z247⟩,⟨Z1048,(R Z5204 u112 112),Z1048,Z1048⟩,⟨Z2318,Z6220,Z2318,Z2318⟩,⟨Z3189,(R (R Z6983 u94 94) u99 99),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z449 65),Z4734,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1267 90),(R Z5393 u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2537 113),(R Z6528 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,(R Z7124 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z669,(R Z4899 u112 112),Z669,Z669⟩,⟨Z1454,(R (R Z5803 u102 102) u112 112),Z1454,Z1454⟩,⟨Z2773,(R (R Z6721 u68 68) u98 98),Z2773,Z2773⟩,⟨Z3613,Z7268,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,(R Z7635 u94 94),(R u1 Z37 1)⟩,⟨(R u90 Z907 90),Z5075,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1989,(R Z6067 u99 99),Z1989,Z1989⟩,⟨(R u63 Z3024 63),Z6886,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z284,Z4244,(R Z7805 u116 116),Z284⟩,⟨Z1084,Z5257,Z1084,Z1084⟩,⟨Z2348,Z6292,Z2348,Z2348⟩,⟨Z3217,(R Z7007 u99 99),Z3217,Z3217⟩⟩,⟨⟨(R u90 Z497 90),Z4767,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1334 90),Z5415,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2574 113),(R Z6568 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3417,Z7151,Z3417,Z3417⟩⟩,⟨⟨Z704,(R Z4928 u102 102),Z704,Z704⟩,⟨(R u32 Z1503 32),Z5837,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2803 u102 102),(R Z6749 u68 68),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3647,(R (R Z7350 u94 94) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,Z7665,(R u1 Z92 1)⟩,⟨Z967,Z5137,Z967,Z967⟩,⟨(R Z2105 u42 42),Z6120,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3073,(R Z6914 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4308,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1121,Z5302,Z1121,Z1121⟩,⟨(R (R Z2397 u106 106) u112 112),Z6419,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3248 127),Z7051,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4795 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1370,(R (R Z5637 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2658,(R Z6619 u116 116),Z2658,Z2658⟩,⟨Z3491,(R Z7193 u99 99),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z735 15),(R Z4982 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5863 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z6777 u68 68),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,⟨Z3706,(R Z7424 u98 98),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z194,Z4038,(R (R Z7709 u94 94) u116 116),Z194⟩,⟨Z985,(R Z5179 u112 112),Z985,Z985⟩,⟨(R Z2210 u44 44),Z6163,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3140 63),Z6959,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,(R Z4635 u112 112),Z406,Z406⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5351,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u49 Z2510 49),Z6480,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z7099,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4874 u102 102),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u32 Z1401 32),(R (R Z5692 u42 42) u106 106),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2724,Z6695,Z2724,Z2724⟩,⟨Z3553,(R (R Z7239 u94 94) u99 99),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5025 u102 102) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1873,(R (R Z5987 u68 68) u94 94),Z1873,Z1873⟩,⟨(R u49 Z2921 49),(R (R Z6818 u68 68) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3759,Z7485,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3814,(R Z7609 u116 116),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5055,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1931,Z6036,Z1931,Z1931⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z6852 u68 68) u99 99),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z262,(R (R Z4164 u42 42) u106 106),(R (R Z7756 u98 98) u116 116),Z262⟩,⟨Z1057,Z5235,Z1057,Z1057⟩,⟨Z2328,Z6228,Z2328,Z2328⟩,⟨Z3196,(R (R Z6989 u94 94) u116 116),Z3196,Z3196⟩⟩,⟨⟨Z459,(R Z4742 u102 102),Z459,Z459⟩,⟨Z1277,(R (R (R Z5399 u42 42) u106 106) u112 112),Z1277,Z1277⟩,⟨Z2541,(R (R Z6536 u98 98) u99 99),Z2541,Z2541⟩,⟨Z3351,(R (R Z7128 u98 98) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z682,Z4903,Z682,Z682⟩,⟨(R Z1470 u31 31),(R (R Z5811 u102 102) u112 112),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2778,(R Z6729 u68 68),Z2778,Z2778⟩,⟨Z3618,(R Z7287 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z7642 u94 94),(R u1 Z41 1)⟩,⟨(R Z940 u23 23),Z5085,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z2002 u40 40),Z6079,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3037 63),(R Z6891 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z294,Z4262,(R Z7816 u116 116),Z294⟩,⟨(R u24 Z1088 24),(R Z5282 u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2356,(R Z6316 u99 99),Z2356,Z2356⟩,⟨(R Z3226 u94 94),Z7014,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z512,(R Z4775 u102 102),Z512,Z512⟩,⟨(R u90 Z1338 90),(R (R Z5591 u42 42) u106 106),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u49 Z2595 49),(R Z6580 u99 99),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3434,(R Z7171 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z712,Z4935,Z712,Z712⟩,⟨Z1510,(R (R (R Z5843 u42 42) u106 106) u112 112),Z1510,Z1510⟩,⟨(R u63 Z2808 63),(R (R Z6755 u68 68) u99 99),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3665,(R Z7354 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R Z7686 u116 116),(R u65 Z126 65)⟩,⟨Z973,(R Z5160 u102 102),Z973,Z973⟩,⟨Z2121,(R Z6131 u98 98),Z2121,Z2121⟩,⟨(R Z3096 u44 44),(R Z6922 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),Z4460,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5310,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6443,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),Z7067,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z565,(R Z4829 u102 102),Z565,Z565⟩,⟨Z1381,(R Z5647 u112 112),Z1381,Z1381⟩,⟨(R Z2670 u36 36),Z6627,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3498,Z7201,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z743 79),Z4989,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5869 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u24 Z2866 24),(R (R Z6783 u68 68) u98 98),(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3733,(R Z7436 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4048,(R Z7721 u94 94),(R u1 Z211 1)⟩,⟨(R u24 Z989 24),(R Z5188 u112 112),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u108 Z2219 108),Z6184,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3154 127),Z6969,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4658 u42 42) u106 106) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u24 Z1198 24),(R Z5359 u112 112),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u49 Z2518 49),Z6492,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7105,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4881,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1413 32),(R Z5704 u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2733 113),(R Z6703 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3561,(R Z7246 u94 94),Z3561,Z3561⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5029 u42 42) u106 106),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1885,(R (R Z5995 u68 68) u99 99),Z1885,Z1885⟩,⟨(R u113 Z2940 113),(R Z6825 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3763,Z7577,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R Z7586 u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z785 79),(R (R Z5039 u42 42) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1894,(R Z6015 u68 68),Z1894,Z1894⟩,⟨(R u113 Z2953 113),(R (R Z6831 u68 68) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4059,(R (R Z7731 u94 94) u116 116),(R u65 Z227 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z5195,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2278 108),(R Z6199 u99 99),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3166 127),Z6974,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z429,Z4684,Z429,Z429⟩,⟨Z1235,(R Z5385 u102 102),Z1235,Z1235⟩,⟨(R u113 Z2528 113),(R Z6503 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7115 u116 116),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4887 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1429,(R (R Z5792 u102 102) u112 112),Z1429,Z1429⟩,⟨Z2750,Z6712,Z2750,Z2750⟩,⟨Z3589,(R (R Z7254 u98 98) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3827,(R Z7627 u116 116),(R u65 Z27 65)⟩,⟨(R Z888 u26 26),(R Z5064 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1942,Z6052,Z1942,Z1942⟩,⟨(R u90 Z2998 90),(R (R Z6871 u68 68) u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z270,Z4190,(R Z7768 u98 98),Z270⟩,⟨Z1076,Z5245,Z1076,Z1076⟩,⟨Z2339,(R Z6252 u94 94),Z2339,Z2339⟩,⟨Z3201,(R Z6995 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4751,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1318 90),Z5405,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2546 49),(R Z6555 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R Z7136 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z690,Z4916,Z690,Z690⟩,⟨Z1493,(R Z5816 u102 102),Z1493,Z1493⟩,⟨Z2790,(R (R Z6738 u68 68) u98 98),Z2790,Z2790⟩,⟨Z3635,(R Z7333 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R Z7650 u98 98),(R u65 Z66 65)⟩,⟨Z951,Z5124,Z951,Z951⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6092 u116 116),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z3056 127),Z6900,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z299 u102 102),Z4296,(R Z7852 u116 116),(R Z299 u102 102)⟩,⟨Z1093,(R (R Z5292 u42 42) u106 106),Z1093,Z1093⟩,⟨Z2364,Z6344,Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R Z7035 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4783,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1344,(R Z5622 u102 102),Z1344,Z1344⟩,⟨(R u49 Z2610 49),(R Z6596 u99 99),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,(R Z7179 u99 99),Z3460,Z3460⟩⟩,⟨⟨(R Z721 u94 94),Z4944,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1525 u26 26),(R (R (R Z5849 u42 42) u106 106) u112 112),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u127 Z2834 127),(R Z6762 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3680,(R Z7395 u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z155,Z3987,(R (R Z7695 u94 94) u98 98),Z155⟩,⟨Z978,Z5166,Z978,Z978⟩,⟨(R Z2131 u106 106),Z6140,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u108 Z3113 108),Z6934,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z364,(R (R (R Z4593 u42 42) u102 102) u106 106),Z364,Z364⟩,⟨(R u87 Z1171 87),Z5344,(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6456 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),Z7074,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4842 u42 42) u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1389 u95 95),(R Z5677 u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2701 49),(R Z6664 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3506,Z7230,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z750 79),Z4999,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1737 u42 42),(R Z5956 u68 68),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u104 Z2888 104),(R (R Z6808 u68 68) u98 98),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3741,(R Z7445 u98 98),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3797,(R Z7591 u98 98),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5047 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1918 u102 102),(R Z6023 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2961,(R (R Z6838 u68 68) u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4096 u42 42) u106 106),(R (R (R Z7738 u98 98) u99 99) u116 116),(R u65 Z238 65)⟩,⟨(R Z1044 u23 23),(R (R Z5201 u42 42) u106 106),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2300,Z6211,Z2300,Z2300⟩,⟨Z3183,Z6980,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z441 65),(R Z4716 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1262 90),(R Z5389 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2532 113),(R Z6520 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R (R Z7119 u94 94) u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z658 79),Z4896,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1445 u96 96),(R (R (R Z5799 u42 42) u102 102) u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2768,(R Z6718 u68 68),Z2768,Z2768⟩,⟨Z3596,(R Z7261 u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3843,(R Z7631 u116 116),(R u65 Z34 65)⟩,⟨Z903,Z5070,Z903,Z903⟩,⟨(R Z1948 u40 40),(R Z6060 u94 94),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u90 Z3009 90),(R (R Z6881 u68 68) u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z275,(R (R Z4225 u42 42) u106 106),(R (R Z7791 u99 99) u116 116),Z275⟩,⟨(R u24 Z1080 24),(R Z5254 u112 112),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2344,Z6264,Z2344,Z2344⟩,⟨Z3211,(R Z7000 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u90 Z488 90),(R Z4764 u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1328 90),(R Z5412 u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u49 Z2550 49),(R Z6563 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,Z7148,Z3395,Z3395⟩⟩,⟨⟨Z694,Z4920,Z694,Z694⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5824 u112 112),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2800 u102 102),(R Z6746 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3642,Z7342,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3878,(R Z7658 u99 99),Z88⟩,⟨(R u87 Z961 87),(R Z5134 u112 112),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2096,Z6100,Z2096,Z2096⟩,⟨(R u127 Z3063 127),(R Z6908 u99 99),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4305,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1108,(R (R Z5296 u42 42) u106 106),Z1108,Z1108⟩,⟨Z2384,(R Z6411 u98 98),Z2384,Z2384⟩,⟨(R u63 Z3242 63),(R Z7042 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4791,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1366 u31 31),(R (R (R Z5634 u42 42) u106 106) u112 112),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2652,Z6608,Z2652,Z2652⟩,⟨Z3467,Z7190,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z730 15),Z4950,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z5853 u112 112),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R (R Z6769 u68 68) u98 98),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,⟨Z3697,Z7421,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4028,(R (R Z7703 u94 94) u99 99),(R Z165 u36 36)⟩,⟨(R u24 Z982 24),(R (R Z5175 u42 42) u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2189,Z6156,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z6943 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4616 u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z5348 u112 112),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R Z2478 u40 40),Z6464,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3266 63),Z7081,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z603,(R Z4871 u102 102),Z603,Z603⟩,⟨Z1394,(R (R (R Z5689 u42 42) u106 106) u112 112),Z1394,Z1394⟩,⟨(R u49 Z2713 49),Z6672,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3525,Z7236,Z3525,Z3525⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z5022 u42 42) u102 102) u106 106),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1788 u36 36),(R Z5964 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2914 49),(R (R Z6815 u68 68) u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3749,(R Z7451 u98 98),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R Z7596 u98 98),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5052 u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1923,Z6031,Z1923,Z1923⟩,⟨(R Z2986 u42 42),(R (R (R Z6845 u68 68) u98 98) u116 116),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z251,Z4124,(R (R Z7745 u98 98) u116 116),Z251⟩,⟨(R u87 Z1051 87),Z5205,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2319,(R Z6223 u116 116),Z2319,Z2319⟩,⟨Z3190,(R Z6984 u94 94),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z450 65),Z4735,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1268 90),Z5395,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2538 113),(R Z6531 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,(R (R Z7125 u94 94) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z671,(R Z4900 u112 112),Z671,Z671⟩,⟨Z1465,(R (R Z5807 u102 102) u112 112),Z1465,Z1465⟩,⟨Z2775,(R Z6723 u68 68),Z2775,Z2775⟩,⟨Z3614,(R Z7269 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3849,(R Z7637 u94 94),(R u1 Z38 1)⟩,⟨(R u90 Z908 90),(R Z5079 u102 102),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1990,(R Z6068 u99 99),Z1990,Z1990⟩,⟨(R u63 Z3025 63),Z6888,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z285,Z4248,(R Z7812 u116 116),Z285⟩,⟨Z1085,(R (R (R Z5278 u42 42) u102 102) u106 106),Z1085,Z1085⟩,⟨Z2350,(R Z6308 u94 94),Z2350,Z2350⟩,⟨Z3220,(R Z7008 u99 99),Z3220,Z3220⟩⟩,⟨⟨(R u90 Z499 90),Z4768,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R u90 Z1335 90) u94 94),Z5416,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R u113 Z2576 113),(R Z6571 u99 99),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3418,(R Z7167 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z706,(R (R Z4930 u42 42) u106 106),Z706,Z706⟩,⟨(R u32 Z1504 32),(R (R Z5838 u42 42) u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2804 u102 102),(R Z6752 u68 68),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3649,(R Z7351 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R Z7682 u116 116),(R u1 Z100 1)⟩,⟨Z970,(R Z5157 u102 102),Z970,Z970⟩,⟨(R Z2107 u42 42),Z6124,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3082,Z6915,Z3082,Z3082⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4311,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5307 u112 112),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6420,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3249 127),Z7052,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4796,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1371,Z5640,Z1371,Z1371⟩,⟨Z2665,(R Z6620 u116 116),Z2665,Z2665⟩,⟨Z3493,Z7198,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4984 u42 42) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5865 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2859,(R Z6778 u68 68),Z2859,Z2859⟩,⟨Z3716,Z7432,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4040,(R Z7710 u94 94),(R u1 Z200 1)⟩,⟨Z986,(R Z5183 u112 112),Z986,Z986⟩,⟨(R Z2212 u44 44),Z6164,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),(R Z6960 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4644,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 Z1195 24),(R Z5354 u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u49 Z2511 49),(R Z6483 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),Z7101,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4875 u102 102),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1404,(R Z5698 u112 112),Z1404,Z1404⟩,⟨(R u113 Z2727 113),Z6696,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3557,(R Z7240 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5026 u102 102),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1874,(R (R Z5988 u68 68) u94 94),Z1874,Z1874⟩,⟨(R u49 Z2929 49),(R (R Z6819 u68 68) u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3760,(R Z7486 u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,Z7610,(R u65 Z23 65)⟩,⟨Z864,Z5056,Z864,Z864⟩,⟨Z1932,Z6039,Z1932,Z1932⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6859 u68 68),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z263,Z4168,(R (R Z7763 u98 98) u116 116),Z263⟩,⟨(R u87 Z1063 87),(R Z5238 u102 102),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2329,Z6231,Z2329,Z2329⟩,⟨Z3197,(R Z6990 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z460,(R Z4747 u112 112),Z460,Z460⟩,⟨Z1280,(R (R Z5400 u42 42) u106 106),Z1280,Z1280⟩,⟨(R u49 Z2542 49),(R Z6539 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,(R Z7129 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z683,Z4905,Z683,Z683⟩,⟨(R Z1471 u31 31),(R (R Z5812 u102 102) u112 112),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2779,(R Z6730 u68 68),Z2779,Z2779⟩,⟨Z3619,Z7288,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R (R Z7643 u98 98) u99 99),(R u1 Z42 1)⟩,⟨Z941,Z5086,Z941,Z941⟩,⟨(R u104 Z2006 104),Z6080,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3045 127),Z6893,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4263,Z7817,(R Z295 u102 102)⟩,⟨(R u24 Z1089 24),(R Z5283 u102 102),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2357,Z6319,Z2357,Z2357⟩,⟨(R Z3227 u94 94),Z7015,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4777 u42 42) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R u90 Z1339 90) u94 94),Z5595,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u49 Z2596 49),(R Z6587 u99 99),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3437,Z7172,Z3437,Z3437⟩⟩,⟨⟨Z715,Z4936,Z715,Z715⟩,⟨(R u32 Z1514 32),(R (R Z5844 u42 42) u106 106),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u63 Z2811 63),(R Z6756 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3666,(R Z7362 u99 99),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3976,(R (R (R Z7688 u94 94) u98 98) u99 99),(R u65 Z128 65)⟩,⟨Z974,(R (R Z5161 u102 102) u112 112),Z974,Z974⟩,⟨Z2122,(R Z6132 u98 98),Z2122,Z2122⟩,⟨(R Z3097 u44 44),Z6928,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z4464,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R Z1127 u94 94),Z5311,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6444,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),Z7069,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z567,(R (R Z4831 u42 42) u106 106),Z567,Z567⟩,⟨Z1382,(R Z5648 u112 112),Z1382,Z1382⟩,⟨(R Z2671 u36 36),Z6628,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3500,Z7225,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z744 79),Z4990,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5870 u112 112),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2870,(R Z6789 u68 68),Z2870,Z2870⟩,⟨Z3735,(R Z7440 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4052,(R (R Z7727 u94 94) u116 116),(R u1 Z213 1)⟩,⟨Z990,(R Z5189 u112 112),Z990,Z990⟩,⟨(R u108 Z2225 108),Z6188,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3162 127),Z6970,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z4660 u42 42) u106 106) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5360,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u49 Z2524 49),(R (R Z6495 u94 94) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7106,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4883 u42 42) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u90 Z1422 90),Z5706,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2738 113),(R Z6704 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,(R Z7247 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z765 15),(R Z5032 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1886,(R (R Z5996 u68 68) u99 99),Z1886,Z1886⟩,⟨(R u113 Z2943 113),(R (R Z6826 u68 68) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3764,(R (R Z7578 u94 94) u98 98),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R Z7587 u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R (R Z5040 u42 42) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1896,(R Z6016 u68 68),Z1896,Z1896⟩,⟨(R u113 Z2955 113),(R (R Z6835 u68 68) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4060,(R Z7732 u94 94),(R u65 Z232 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5196,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6200 u99 99),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3175,Z6976,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z434 65),Z4700,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,(R (R Z5386 u102 102) u112 112),Z1254,Z1254⟩,⟨(R u113 Z2529 113),(R Z6504 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,Z7116,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4888 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1434 90),(R (R (R Z5796 u42 42) u102 102) u106 106),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2753,(R Z6713 u68 68),Z2753,Z2753⟩,⟨Z3591,(R Z7255 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,Z7628,(R u65 Z28 65)⟩,⟨(R Z889 u26 26),(R (R Z5066 u42 42) u106 106),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1943,Z6055,Z1943,Z1943⟩,⟨Z3002,(R Z6873 u68 68),Z3002,Z3002⟩⟩,⟨⟨Z271,Z4192,(R Z7772 u99 99),Z271⟩,⟨(R u24 Z1077 24),Z5246,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2341,(R Z6255 u98 98),Z2341,Z2341⟩,⟨Z3203,(R Z6997 u98 98),Z3203,Z3203⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4756,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1322 90),Z5406,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2547 49),(R Z6556 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,(R (R Z7142 u99 99) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z691,(R Z4917 u112 112),Z691,Z691⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5817 u42 42) u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2792,(R (R Z6739 u68 68) u99 99),Z2792,Z2792⟩,⟨Z3637,(R Z7334 u99 99),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R Z7652 u99 99),(R u65 Z67 65)⟩,⟨Z952,Z5125,Z952,Z952⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6095,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z3057 127),Z6902,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,(R Z4298 u112 112),Z300,Z300⟩,⟨Z1094,(R (R Z5293 u42 42) u106 106),Z1094,Z1094⟩,⟨Z2368,Z6347,Z2368,Z2368⟩,⟨(R u63 Z3238 63),Z7036,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4786,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1362 u31 31),(R Z5623 u102 102),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u113 Z2633 113),(R Z6599 u99 99),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,Z7180,Z3462,Z3462⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4945 u42 42) u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R Z5850 u42 42) u106 106),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u127 Z2837 127),(R Z6763 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3684,(R Z7412 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z158,Z3988,(R (R Z7696 u94 94) u98 98),Z158⟩,⟨Z979,(R Z5168 u112 112),Z979,Z979⟩,⟨(R Z2133 u106 106),Z6147,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u108 Z3116 108),(R Z6935 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u24 Z365 24),(R (R (R Z4596 u42 42) u102 102) u106 106),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u87 Z1174 87),(R (R Z5345 u42 42) u106 106),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6459 u99 99),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7076,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z594,Z4847,Z594,Z594⟩,⟨(R Z1390 u95 95),(R Z5678 u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2706 49),Z6667,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,Z7232,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z751 79),Z5000,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1783,(R Z5959 u68 68),Z1783,Z1783⟩,⟨(R u104 Z2899 104),(R Z6810 u68 68),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3742,(R Z7447 u98 98),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R Z7593 u98 98),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5049,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1919 u102 102),(R Z6024 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2965,(R (R (R Z6839 u68 68) u98 98) u99 99),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),Z4112,(R (R Z7739 u98 98) u99 99),(R u65 Z239 65)⟩,⟨(R Z1045 u23 23),Z5202,(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2303,Z6212,Z2303,Z2303⟩,⟨Z3184,Z6981,Z3184,Z3184⟩⟩,⟨⟨(R u65 Z446 65),(R Z4720 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1264 90),(R (R Z5390 u42 42) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2534 113),(R (R Z6524 u94 94) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,(R Z7120 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z659 79),Z4897,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1447,(R (R (R Z5800 u42 42) u102 102) u106 106),Z1447,Z1447⟩,⟨Z2769,(R Z6719 u68 68),Z2769,Z2769⟩,⟨Z3598,(R (R Z7262 u99 99) u116 116),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z35,Z3845,Z7632,Z35⟩,⟨(R u90 Z904 90),Z5071,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1950 u40 40),(R Z6063 u98 98),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z3012 u106 106),(R (R Z6882 u68 68) u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z276,(R (R Z4228 u42 42) u106 106),(R Z7792 u99 99),Z276⟩,⟨Z1081,Z5255,Z1081,Z1081⟩,⟨Z2345,Z6272,Z2345,Z2345⟩,⟨Z3214,(R Z7001 u99 99),Z3214,Z3214⟩⟩,⟨⟨(R u90 Z491 90),Z4765,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1329 90),(R Z5413 u112 112),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u49 Z2551 49),(R Z6564 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3405,(R Z7149 u116 116),Z3405,Z3405⟩⟩,⟨⟨Z695,Z4921,Z695,Z695⟩,⟨(R Z1499 u95 95),(R Z5828 u112 112),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2801,(R Z6747 u68 68),Z2801,Z2801⟩,⟨Z3644,(R (R Z7343 u94 94) u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,Z7663,(R u1 Z89 1)⟩,⟨(R u87 Z962 87),Z5135,(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z2099,Z6104,Z2099,Z2099⟩,⟨Z3068,Z6909,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z328 79),Z4306,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1109,(R (R Z5297 u42 42) u106 106),Z1109,Z1109⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6412 u98 98),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3244 63),(R Z7043 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4792 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1367 u31 31),(R (R Z5635 u42 42) u106 106),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2654,Z6615,Z2654,Z2654⟩,⟨Z3488,(R Z7191 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z731 15),Z4951,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5857 u112 112),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u127 Z2849 127),(R (R Z6770 u68 68) u99 99),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3699,Z7422,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4032,(R (R Z7704 u94 94) u99 99),(R Z166 u36 36)⟩,⟨(R u24 Z983 24),(R (R Z5176 u42 42) u106 106),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2203,(R Z6159 u116 116),Z2203,Z2203⟩,⟨(R u63 Z3128 63),Z6944,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4624 u42 42) u106 106),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5349,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6472,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3267 63),(R Z7096 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4872 u102 102) u112 112),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u32 Z1399 32),(R (R Z5690 u42 42) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u49 Z2717 49),(R Z6691 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3546,Z7237,Z3546,Z3546⟩⟩,⟨⟨Z758,(R Z5023 u102 102),Z758,Z758⟩,⟨(R Z1789 u36 36),(R Z5983 u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2917 49),(R Z6816 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3756,(R Z7452 u98 98),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R Z7603 u99 99),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5053 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1929,Z6032,Z1929,Z1929⟩,⟨(R Z2987 u26 26),(R (R Z6846 u68 68) u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z256,Z4128,(R Z7746 u98 98),Z256⟩,⟨(R u87 Z1052 87),Z5206,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2326,(R Z6224 u116 116),Z2326,Z2326⟩,⟨Z3194,(R Z6986 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z452 65),Z4738,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1271 90),(R (R Z5397 u42 42) u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2539 113),(R Z6532 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3327,(R Z7126 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z677,Z4901,Z677,Z677⟩,⟨(R Z1468 u31 31),(R Z5808 u102 102),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2776,(R Z6727 u68 68),Z2776,Z2776⟩,⟨Z3615,Z7270,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R (R Z7640 u94 94) u116 116),(R u1 Z39 1)⟩,⟨Z913,(R (R Z5081 u42 42) u106 106),Z913,Z913⟩,⟨(R Z1998 u40 40),Z6071,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3031 63),Z6889,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z287,Z4252,Z7813,Z287⟩,⟨Z1086,(R Z5280 u102 102),Z1086,Z1086⟩,⟨Z2351,(R Z6311 u98 98),Z2351,Z2351⟩,⟨Z3224,Z7012,Z3224,Z3224⟩⟩,⟨⟨(R u90 Z502 90),Z4771,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R u90 Z1336 90) u94 94),Z5417,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6572 u99 99),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3420,Z7168,Z3420,Z3420⟩⟩,⟨⟨Z708,(R Z4933 u112 112),Z708,Z708⟩,⟨Z1508,(R (R (R Z5839 u42 42) u106 106) u112 112),Z1508,Z1508⟩,⟨(R Z2805 u102 102),(R (R Z6753 u68 68) u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3651,(R Z7352 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3883,Z7683,(R u1 Z103 1)⟩,⟨(R u24 Z971 24),(R (R (R Z5158 u42 42) u102 102) u106 106),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z2108 u42 42),(R Z6127 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3086,Z6920,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z341 79),Z4312,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5308 u112 112),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6436,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3250 127),(R Z7059 u99 99),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4797,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1375,(R Z5643 u112 112),Z1375,Z1375⟩,⟨(R Z2668 u36 36),Z6623,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3495,(R Z7199 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4987 u112 112),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5867,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2860,(R Z6780 u68 68),Z2860,Z2860⟩,⟨Z3719,(R (R Z7434 u94 94) u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4042,(R Z7711 u94 94),(R u1 Z201 1)⟩,⟨(R u24 Z987 24),Z5186,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2214 u44 44),Z6168,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),(R Z6961 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4652 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R (R Z5356 u42 42) u106 106),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u49 Z2514 49),(R Z6484 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7103,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z618,(R (R Z4876 u42 42) u106 106),Z618,Z618⟩,⟨(R u32 Z1411 32),Z5701,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2731 113),Z6699,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3559,(R Z7244 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z762 15),(R Z5027 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1875,(R (R Z5991 u68 68) u98 98),Z1875,Z1875⟩,⟨(R u49 Z2930 49),(R (R Z6820 u68 68) u99 99),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3761,(R Z7487 u116 116),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,Z7611,(R u65 Z24 65)⟩,⟨(R Z885 u26 26),Z5057,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1933,Z6040,Z1933,Z1933⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z6860 u68 68) u116 116),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z267,(R Z4176 u112 112),(R Z7764 u98 98),Z267⟩,⟨(R u87 Z1064 87),(R (R Z5240 u42 42) u106 106),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2330,Z6232,Z2330,Z2330⟩,⟨Z3198,(R Z6991 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R Z480 u26 26),Z4748,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1287,(R (R Z5401 u42 42) u106 106),Z1287,Z1287⟩,⟨(R u49 Z2543 49),(R Z6540 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3353,(R Z7133 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z686,Z4908,Z686,Z686⟩,⟨Z1490,(R (R Z5813 u102 102) u112 112),Z1490,Z1490⟩,⟨Z2781,(R Z6731 u68 68),Z2781,Z2781⟩,⟨Z3620,(R Z7290 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R Z7644 u98 98),(R u1 Z43 1)⟩,⟨(R u87 Z948 87),Z5087,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u104 Z2007 104),Z6087,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3049 127),Z6895,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z296 u102 102),Z4264,(R Z7849 u116 116),(R Z296 u102 102)⟩,⟨(R u24 Z1090 24),(R Z5284 u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2358,Z6336,Z2358,Z2358⟩,⟨(R Z3228 u94 94),(R Z7031 u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4780 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R u90 Z1340 90) u94 94),(R (R (R Z5618 u42 42) u102 102) u106 106),(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u49 Z2597 49),(R Z6588 u99 99),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,Z7176,Z3452,Z3452⟩⟩,⟨⟨(R Z718 u94 94),Z4939,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u32 Z1515 32),(R (R Z5846 u42 42) u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u63 Z2814 63),(R Z6758 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3668,(R Z7368 u99 99),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3980,(R (R Z7689 u94 94) u98 98),(R (R Z139 u68 68) u99 99)⟩,⟨(R u24 Z975 24),(R Z5162 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2125,(R Z6135 u99 99),Z2125,Z2125⟩,⟨(R u108 Z3100 108),(R Z6929 u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z353,(R (R Z4488 u42 42) u106 106),Z353,Z353⟩,⟨(R (R Z1128 u88 88) u94 94),Z5312,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6448,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7071 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z576,Z4835,Z576,Z576⟩,⟨Z1383,Z5650,Z1383,Z1383⟩,⟨(R Z2672 u36 36),Z6659,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3501,Z7226,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z746 79),(R Z4993 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5871 u112 112),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u24 Z2872 24),(R Z6791 u68 68),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3737,(R (R Z7441 u94 94) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4056,(R Z7728 u94 94),(R u65 Z221 65)⟩,⟨Z998,Z5190,Z998,Z998⟩,⟨(R Z2241 u99 99),(R Z6192 u94 94),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3163 127),(R Z6971 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4664 u42 42) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5361,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u113 Z2525 113),(R (R Z6496 u94 94) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),(R Z7107 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4884 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1423 90),Z5707,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2743 113),(R Z6707 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,(R (R Z7248 u98 98) u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5036 u42 42) u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1887,(R Z6000 u68 68),Z1887,Z1887⟩,⟨(R u113 Z2946 113),(R Z6827 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3765,(R (R Z7579 u94 94) u99 99),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R (R Z7588 u98 98) u99 99),(R u1 Z8 1)⟩,⟨(R u79 Z789 79),(R (R Z5041 u42 42) u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1897,(R (R Z6019 u68 68) u116 116),Z1897,Z1897⟩,⟨(R u113 Z2956 113),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4072,(R (R Z7733 u98 98) u99 99),(R u65 Z233 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z5199 u102 102),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),Z6203,(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨Z3177,Z6978,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),Z4704,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1259 u26 26),(R Z5387 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2530 113),(R Z6512 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z7117,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z656 79),(R Z4890 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1435 90),(R (R (R Z5797 u42 42) u102 102) u106 106),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2756,(R Z6714 u68 68),Z2756,Z2756⟩,⟨Z3593,(R Z7256 u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z7629,(R u65 Z29 65)⟩,⟨(R u90 Z901 90),Z5067,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1944,Z6056,Z1944,Z1944⟩,⟨(R u90 Z3004 90),(R (R Z6878 u68 68) u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z272,Z4208,(R (R Z7773 u99 99) u116 116),Z272⟩,⟨(R u24 Z1078 24),(R Z5249 u102 102),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2342,(R Z6256 u98 98),Z2342,Z2342⟩,⟨Z3208,(R (R Z6998 u98 98) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4759 u102 102),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 Z1323 90),Z5407,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2548 49),(R (R Z6559 u98 98) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,(R Z7143 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z692,Z4918,Z692,Z692⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R (R Z5819 u42 42) u106 106) u112 112),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2794,(R Z6744 u68 68),Z2794,Z2794⟩,⟨Z3639,(R Z7340 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R Z7656 u99 99),(R u65 Z69 65)⟩,⟨Z953,(R Z5129 u102 102),Z953,Z953⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6096,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u127 Z3061 127),(R Z6906 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4300 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1095,(R (R (R Z5294 u42 42) u106 106) u112 112),Z1095,Z1095⟩,⟨(R Z2369 u42 42),Z6348,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3239 63),Z7038,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4787,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1363 u31 31),(R Z5624 u102 102),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u113 Z2635 113),(R Z6600 u99 99),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,(R Z7185 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R Z723 u94 94),(R Z4948 u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u32 (R u24 Z1620 24) 32),(R (R Z5851 u42 42) u106 106),(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z6767 u68 68),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,⟨Z3686,(R Z7413 u98 98),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z162,Z4000,(R (R Z7701 u94 94) u99 99),Z162⟩,⟨Z980,(R (R Z5173 u42 42) u106 106),Z980,Z980⟩,⟨(R Z2134 u106 106),Z6148,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3119 u116 116),(R Z6936 u98 98),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4604 u102 102),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5346,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6460 u99 99),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3264,Z7078,Z3264,Z3264⟩⟩,⟨⟨(R u108 Z595 108),Z4848,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1392 u95 95),(R Z5679 u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2707 49),Z6668,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3519,Z7234,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z753 79),Z5001,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1786 u36 36),(R Z5960 u68 68),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6812 u68 68),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3745,(R Z7449 u98 98),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R (R Z7594 u98 98) u116 116),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5050,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1920 u102 102),(R Z6027 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2966,(R (R Z6840 u68 68) u98 98),Z2966,Z2966⟩⟩,⟨⟨Z244,Z4114,(R (R Z7740 u98 98) u99 99),Z244⟩,⟨(R Z1046 u23 23),Z5203,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2314,Z6219,Z2314,Z2314⟩,⟨Z3188,(R (R Z6982 u94 94) u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z447 65),Z4724,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1265 90),Z5392,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2535 113),(R Z6527 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R Z7122 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z660 79),(R Z4898 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1452,(R (R (R Z5801 u42 42) u102 102) u106 106),Z1452,Z1452⟩,⟨Z2770,(R (R Z6720 u68 68) u94 94),Z2770,Z2770⟩,⟨Z3603,(R Z7263 u99 99),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,(R (R Z7633 u94 94) u98 98),(R u1 Z36 1)⟩,⟨(R u90 Z905 90),Z5072,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1977,(R Z6064 u98 98),Z1977,Z1977⟩,⟨Z3018,(R Z6883 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z281,(R Z4240 u112 112),(R (R Z7794 u99 99) u116 116),Z281⟩,⟨Z1082,Z5256,Z1082,Z1082⟩,⟨Z2347,Z6280,Z2347,Z2347⟩,⟨Z3215,(R Z7005 u99 99),Z3215,Z3215⟩⟩,⟨⟨Z496,Z4766,Z496,Z496⟩,⟨(R u90 Z1330 90),(R Z5414 u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2572 113),(R Z6567 u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3412,Z7150,Z3412,Z3412⟩⟩,⟨⟨Z702,Z4924,Z702,Z702⟩,⟨(R u32 Z1502 32),(R Z5832 u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2802 u102 102),(R Z6748 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3645,(R Z7345 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R Z7664 u116 116),(R u1 Z91 1)⟩,⟨Z963,Z5136,Z963,Z963⟩,⟨(R Z2104 u42 42),Z6112,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3071,Z6913,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z331 79),Z4307,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1112,Z5300,Z1112,Z1112⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6416 u99 99),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7050 u116 116),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4793,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1369,(R (R Z5636 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2656,Z6616,Z2656,Z2656⟩,⟨Z3489,(R Z7192 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z732 15),Z4979,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5859 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R (R Z6776 u68 68) u116 116),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,⟨Z3703,(R Z7423 u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4036 u112 112),(R Z7708 u94 94),(R Z167 u36 36)⟩,⟨Z984,(R (R Z5177 u42 42) u106 106),Z984,Z984⟩,⟨Z2204,(R Z6160 u116 116),Z2204,Z2204⟩,⟨(R u63 Z3138 63),Z6945,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4633 u112 112),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5350,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u49 Z2509 49),Z6479,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7097 u98 98),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4873 u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u32 Z1400 32),(R (R Z5691 u42 42) u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2719 49),(R Z6692 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3547,(R (R Z7238 u94 94) u98 98),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z759 15),(R Z5024 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,(R Z5984 u68 68),Z1871,Z1871⟩,⟨(R u49 Z2920 49),(R Z6817 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3758,Z7467,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R Z7604 u99 99),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5054,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1930,Z6035,Z1930,Z1930⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6847 u68 68) u98 98),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z261,Z4140,(R Z7747 u98 98),Z261⟩,⟨(R u87 Z1053 87),Z5207,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2327,Z6227,Z2327,Z2327⟩,⟨Z3195,(R Z6988 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z455,Z4739,Z455,Z455⟩,⟨Z1273,(R (R Z5398 u42 42) u106 106),Z1273,Z1273⟩,⟨(R u113 Z2540 113),(R (R Z6535 u98 98) u99 99),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,(R Z7127 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z678,Z4902,Z678,Z678⟩,⟨(R Z1469 u31 31),(R Z5810 u102 102),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2777,(R (R Z6728 u68 68) u116 116),Z2777,Z2777⟩,⟨Z3616,(R Z7280 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R Z7641 u94 94),(R u1 Z40 1)⟩,⟨Z917,(R Z5084 u112 112),Z917,Z917⟩,⟨(R Z2001 u40 40),Z6072,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3036 63),(R Z6890 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z290,Z4261,(R Z7815 u116 116),Z290⟩,⟨(R u24 Z1087 24),(R (R Z5281 u102 102) u112 112),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2352,(R Z6312 u98 98),Z2352,Z2352⟩,⟨(R Z3225 u94 94),(R Z7013 u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z507 u106 106),Z4772,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z5589 u102 102),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2594,(R Z6579 u99 99),Z2594,Z2594⟩,⟨Z3432,(R Z7170 u116 116),Z3432,Z3432⟩⟩,⟨⟨Z710,Z4934,Z710,Z710⟩,⟨Z1509,(R (R Z5840 u42 42) u106 106),Z1509,Z1509⟩,⟨Z2806,(R (R Z6754 u68 68) u98 98),Z2806,Z2806⟩,⟨Z3661,(R (R Z7353 u98 98) u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R Z7685 u116 116),(R u1 Z104 1)⟩,⟨Z972,(R Z5159 u102 102),Z972,Z972⟩,⟨Z2109,(R Z6128 u94 94),Z2109,Z2109⟩,⟨(R Z3094 u44 44),(R Z6921 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z4444 u42 42) u106 106),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R Z1125 u88 88),(R Z5309 u112 112),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2401,(R Z6440 u116 116),Z2401,Z2401⟩,⟨(R u127 Z3251 127),Z7066,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z562,Z4798,Z562,Z562⟩,⟨Z1376,Z5644,Z1376,Z1376⟩,⟨Z2669,Z6624,Z2669,Z2669⟩,⟨Z3496,Z7200,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z742 79),Z4988,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5868,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u24 Z2863 24),(R (R Z6782 u68 68) u94 94),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3722,(R (R Z7435 u94 94) u99 99),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4044,(R (R Z7720 u94 94) u116 116),(R u1 Z206 1)⟩,⟨(R u24 Z988 24),(R Z5187 u112 112),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u108 Z2218 108),Z6172,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3153 127),(R Z6968 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4656 u42 42) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5358,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u49 Z2515 49),Z6488,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R Z7104 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4879 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1412 32),(R Z5703 u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2732 113),Z6700,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3560,(R (R Z7245 u94 94) u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z763 15),(R Z5028 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1879,(R (R Z5992 u68 68) u98 98),Z1879,Z1879⟩,⟨(R u49 Z2932 49),(R Z6821 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3762,Z7488,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R Z7620 u116 116),(R u65 Z25 65)⟩,⟨(R Z886 u26 26),Z5060,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1934,Z6043,Z1934,Z1934⟩,⟨Z2992,(R Z6861 u68 68),Z2992,Z2992⟩⟩,⟨⟨Z268,Z4180,(R (R Z7766 u98 98) u116 116),Z268⟩,⟨(R u87 Z1065 87),(R Z5243 u112 112),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2331,Z6244,Z2331,Z2331⟩,⟨Z3199,(R (R Z6992 u98 98) u99 99),Z3199,Z3199⟩⟩,⟨⟨(R Z481 u42 42),Z4749,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u90 Z1316 90),(R (R Z5402 u42 42) u106 106),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u49 Z2544 49),(R Z6547 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3355,(R (R Z7134 u98 98) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z688,Z4909,Z688,Z688⟩,⟨Z1491,(R Z5814 u102 102),Z1491,Z1491⟩,⟨Z2783,(R Z6736 u68 68),Z2783,Z2783⟩,⟨Z3632,(R Z7291 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7648 u98 98),(R u1 Z44 1)⟩,⟨(R u87 Z949 87),(R Z5118 u102 102),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R Z2029 u99 99),Z6088,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u127 Z3050 127),Z6897,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4288 u42 42) u106 106),(R Z7850 u116 116),(R Z297 u102 102)⟩,⟨(R u24 Z1091 24),(R (R Z5285 u42 42) u106 106),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2362,(R Z6340 u116 116),Z2362,Z2362⟩,⟨(R Z3229 u94 94),Z7032,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z524 15),Z4781,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1341,(R Z5619 u102 102),Z1341,Z1341⟩,⟨(R u49 Z2598 49),(R (R Z6591 u99 99) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R Z7177 u94 94),Z3456,Z3456⟩⟩,⟨⟨Z719,Z4940,Z719,Z719⟩,⟨(R u32 Z1516 32),(R (R (R Z5847 u42 42) u106 106) u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u63 Z2820 63),(R Z6760 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3670,(R Z7369 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z146,Z3984,(R (R Z7693 u94 94) u98 98),Z146⟩,⟨(R u24 Z976 24),(R Z5163 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2128,(R Z6136 u99 99),Z2128,Z2128⟩,⟨(R u108 Z3107 108),Z6930,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z354,Z4504,Z354,Z354⟩,⟨(R u87 Z1167 87),Z5340,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6452 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7072 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z579,Z4836,Z579,Z579⟩,⟨Z1387,(R (R (R Z5673 u42 42) u102 102) u106 106),Z1387,Z1387⟩,⟨(R Z2673 u36 36),Z6660,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3503,(R Z7227 u94 94),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4995 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1735 u36 36),Z5872,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u24 Z2877 24),(R Z6792 u68 68),(R u24 Z2877 24),(R u24 Z2877 24)⟩,⟨Z3738,(R Z7442 u94 94),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4057,(R Z7729 u94 94),(R u65 Z225 65)⟩,⟨(R (R Z1017 u68 68) u88 88),Z5191,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6195 u98 98),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3164 127),(R Z6972 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4668 u42 42) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5362,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u113 Z2526 113),(R (R Z6499 u94 94) u99 99),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z7108 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4885 u42 42) u106 106) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1424 90),(R (R (R Z5789 u42 42) u102 102) u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2744 113),(R Z6708 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3578,(R Z7249 u98 98),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5037 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1892,(R Z6007 u68 68),Z1892,Z1892⟩,⟨(R u113 Z2947 113),(R (R (R Z6829 u68 68) u94 94) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3767,(R Z7584 u94 94),Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33442 ok33442)
