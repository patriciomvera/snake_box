import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s39587 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 909801898767892488) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1135012670153392192) (lf 1098976173398786098) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 927841590339813430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946281) (lf 1004411578487455764) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1138699) (lf 3228021) (lf 81367618846740) (lf 1138699)) (node (lf 103365704237196) (lf 100067101294608) (lf 9003002007648207601732) (lf 103365704237196)) (node (lf 65426781003847) (lf 1008901980485746734) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515496) (lf 860285396771553322) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182981046450943836164) (lf 107213927710748) (lf 1044916484659019796) (lf 10182981046450943836164)) (node (lf 100617327796375) (lf 7084306414808068325404) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 9150548936441364922432) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 1044942878508122180) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719763613) (lf 131954482970736) (lf 765703199876530214) (lf 121508719763613)) (node (lf 516155) (lf 981879288041783336) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 909801897895477256) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 7231754255613330292744) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3359055) (lf 7748299120674179547148) (lf 1597575)) (node (lf 1384489) (lf 123158389325908) (lf 1098987168514752568) (lf 1384489)) (node (lf 12322848423038629232654) (lf 1080969475228827712) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443662547) (lf 105014500835364) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944059559941) (lf 3416479) (lf 765693304271880212) (lf 15944059559941)) (node (lf 1071961176664260774) (lf 1008901980485435408) (lf 9002956974950468698186) (lf 1071961176664260774)) (node (lf 1843415) (lf 864791189650931766) (lf 1843415) (lf 1843415)) (node (lf 8389615707) (lf 891817741525762098) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 1080971123422527516) (lf 945853783786012708) (lf 12282159251)) (node (lf 33539064487979) (lf 1008900885000749084) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 8043744299713359953998) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 1044943972181205062) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 963877534318641198) (lf 9002956955159259398182) (lf 221199)) (node (lf 1597507) (lf 819747496795750440) (lf 1597507) (lf 1597507)) (node (lf 132506789388457) (lf 1004384090159480844) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227943) (lf 666607518889443336) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 8560036924712169029644) (lf 4630683653)) (node (lf 3825541129) (lf 1117012567442522202) (lf 7453367414664683094076) (lf 3825541129)) (node (lf 1728595) (lf 1117012565899018330) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681428) (lf 120959097602084) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5301985295) (lf 117658683621443) (lf 1098959680723943444) (lf 5301985295)) (node (lf 1466419) (lf 1008908577555300368) (lf 1099005860212736104) (lf 1466419)) (node (lf 9224371956933029675210) (lf 9150666024534118629430) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732019293) (lf 111057050353720) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6107389979) (lf 92364614426664) (lf 945859281344233508) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 8855256896282189807644) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 1135039055815114836) (lf 1892515) (lf 1892515)) (node (lf 17249018049) (lf 1099000918181838922) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564815) (lf 100066497560630) (lf 882798992701292586) (lf 1564815)) (node (lf 5839118407) (lf 8265006128515753967656) (lf 5839118407) (lf 5839118407)) (node (lf 16040943787) (lf 909832137485139980) (lf 16040943787) (lf 16040943787)) (node (lf 3227955) (lf 7231889363602151653384) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 7748515293456293724172) (lf 11208302727)) (node (lf 10994736881380117200906) (lf 1080949679992307728) (lf 7453376426261984362564) (lf 10994736881380117200906)) (node (lf 1089990970752647314) (lf 7896044228741662457902) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147447) (lf 882810541465698342) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 105557613084688) (lf 8117459186528457113620) (lf 10134659219)) (node (lf 16443220117) (lf 136347495596048) (lf 16443220117) (lf 16443220117)) (node (lf 12839492374438441861204) (lf 9150666026733141884986) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609606975708) (lf 990895278490615868) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51131384569877) (lf 102266125443130) (lf 1098987168514752548) (lf 51131384569877)) (node (lf 103916399599773) (lf 1080949679992766492) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852564517) (lf 860268901815189512) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 1098999263142838335) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 1008913531397734458) (lf 97863783088178) (lf 303139)) (node (lf 180326886850628) (lf 9150593959243499175976) (lf 180326886850628) (lf 180326886850628)) (node (lf 7584210991) (lf 122605478903828) (lf 7584210991) (lf 7584210991)) (node (lf 3506491) (lf 1098953083654176776) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155655) (lf 3293511) (lf 9002956938666584981512) (lf 155655)) (node (lf 127005338443943) (lf 963883580894396494) (lf 891820483057057848) (lf 127005338443943)) (node (lf 13624713357) (lf 1116992774689718326) (lf 13624713357) (lf 13624713357)) (node (lf 13577380161132323242088) (lf 945860935041040404) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 3252619) (lf 909808493555646484) (lf 5033517067)) (node (lf 103365704237196) (lf 11543412752) (lf 8560199086184591867974) (lf 103365704237196)) (node (lf 12618104422856248672278) (lf 8265123225404600696878) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710125199416) (lf 882798991828877354) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537312389) (lf 878301993364799516) (lf 909818389160312868) (lf 10537312389)) (node (lf 1107989974220161174) (lf 8264898035527627112476) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827023) (lf 9298140903429819285568) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 122608700719172) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730829) (lf 138551552737404) (lf 9002812839971183280166) (lf 121508719730829)) (node (lf 1564859) (lf 1135001675372658728) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 990896930509520904) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 8559919828922833928200) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3539279) (lf 747674506507878412) (lf 1335443)) (node (lf 57727112241189) (lf 136352529055828) (lf 1098989367538040888) (lf 57727112241189)) (node (lf 16040714443) (lf 1008919577772163150) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 105015977410596) (lf 16846315731) (lf 16846315731))) (node (node (lf 1206980094371930116) (lf 3539325) (lf 9002776801278559600660) (lf 1206980094371930116)) (node (lf 4362461225) (lf 837769590141796368) (lf 1044946171472969802) (lf 4362461225)) (node (lf 1794139) (lf 9150449851752004452406) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 990896933328093234) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659209) (lf 107213927809064) (lf 103358120001572) (lf 10134659209)) (node (lf 94905178124558541550600218) (lf 6862972507520915324956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 9150593980134220103758) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 1098987168514957382) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319067) (lf 1080959579020197934) (lf 1098969576329019430) (lf 1319067)) (node (lf 680003) (lf 9150404808059149271080) (lf 680003) (lf 680003)) (node (lf 9150666052579048063144) (lf 860278797688422412) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244331) (lf 846751500763168776) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3277149) (lf 8560054939110678544396) (lf 13221568645)) (node (lf 128104447402121) (lf 1135030264486920288) (lf 882808888305942588) (lf 128104447402121)) (node (lf 63228026216531) (lf 1135030262943416416) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028083) (lf 127556167467044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706439) (lf 107212852920336) (lf 7748479269057321205780) (lf 13892706439)) (node (lf 12550856883) (lf 105558753935376) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956382669815962) (lf 7896071256936496496698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 120952655151160) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 1008913530189774888) (lf 1098981670956531748) (lf 14698127515)) (node (lf 68723839311931) (lf 8855274910680699322396) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 9298167937122211463254) (lf 1990851) (lf 1990851)) (node (lf 9482761497348356702400) (lf 1044950575089516626) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 4362346525) (lf 981891933365026870) (lf 8560199070791429079082) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 927833887852838952) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1126030764498567338) (lf 990896930777956364) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3359031) (lf 7748434226463977652232) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 9002893890470824935436) (lf 11208417415)) (node (lf 102815948431499) (lf 783718697226534928) (lf 9002902928456405270596) (lf 102815948431499)) (node (lf 51132995624981) (lf 9297996778346138517550) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 945860936248999974) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 13086916624) (lf 7748542319452104507412) (lf 12013723795)) (node (lf 16376021140) (lf 1008926169741606928) (lf 16376021140) (lf 16376021140)) (node (lf 139103322218715) (lf 8265069192104676802624) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054572732) (lf 1098983325056270396) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85837127663781805736280076) (lf 105564659540032) (lf 111057922768932) (lf 85837127663781805736280076)) (node (lf 12953559197) (lf 8265123215508996046876) (lf 12953559197) (lf 12953559197)) (node (lf 16443547845) (lf 122604673597448) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 127556167499880) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 927848738507571264) (lf 882803390747803698) (lf 1368227)) (node (lf 58829979639883) (lf 9298275998224501112872) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 860280997248581652) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 8560136001704948105224) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 1044909887589253128) (lf 1106053)) (node (lf 100617059360903) (lf 1008919577168183374) (lf 1044942872669356088) (lf 100617059360903)) (node (lf 1810573) (lf 1080966176693944378) (lf 1810573) (lf 1810573)) (node (lf 1990771) (lf 990873288258060308) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 3449251) (lf 81371108507668) (lf 11476787339)) (node (lf 7449468971) (lf 136350985551888) (lf 990900776921169990) (lf 7449468971)) (node (lf 14430134423) (lf 9150666020136072118318) (lf 14430134423) (lf 14430134423)) (node (lf 141303956283625) (lf 990896932791222314) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691175955) (lf 927831143905607708) (lf 1098969576328445988) (lf 3691175955)) (node (lf 66524816023607) (lf 783720903631814684) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450695200) (lf 9150666030031676768320) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 909835989198389318) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615939724) (lf 864786790262095907) (lf 990883183661088806) (lf 8117414157133615939724)) (node (lf 4362575929) (lf 783718699776720936) (lf 4362575929) (lf 4362575929)) (node (lf 66528037642281) (lf 1044909887320743944) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 666607515399782408) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3293523) (lf 891789696731217932) (lf 872488965)) (node (lf 31338833174537) (lf 1080981569252753494) (lf 1098993765584617528) (lf 31338833174537)) (node (lf 16040714383) (lf 123156845822036) (lf 16040714383) (lf 16040714383)) (node (lf 2007157) (lf 108864469516324) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 3441023) (lf 846758097833099284) (lf 95118293049477)) (node (lf 7583834159) (lf 963870381587218448) (lf 990907373990936658) (lf 7583834159)) (node (lf 104576584825608357357895706) (lf 1080963973643927606) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 105015306715186) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319061) (lf 819747495654899752) (lf 115454224302116) (lf 1319061)) (node (lf 138001394393267) (lf 8043564128240474112028) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 1080981565829988436) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 990902975072010314) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826977) (lf 1116988373153112110) (lf 891806189405798442) (lf 1826977)) (node (lf 1728707) (lf 8264979106917989695528) (lf 1728707) (lf 1728707)) (node (lf 1117024664621449384) (lf 801717705861644300) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408175) (lf 945830694041714696) (lf 3408175) (lf 3408175)))) (node (node (node (lf 882786900221427845) (lf 3375457) (lf 909804095509299212) (lf 882786900221427845)) (node (lf 127554691580040) (lf 756690501989793808) (lf 891816087560699964) (lf 127554691580040)) (node (lf 102158438020455122562727954) (lf 6863008546213539004462) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980582645) (lf 14966161444) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140957193) (lf 13087637520) (lf 7305793440084505690132) (lf 1140957193)) (node (lf 16308986035) (lf 1080969471201902608) (lf 16308986035) (lf 16308986035)) (node (lf 53332555816989) (lf 9150449853951027707962) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 7248535608) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 1116985074618007587) (lf 990899676335603748) (lf 14698111115)) (node (lf 1423205656265465914) (lf 8265006121918684200988) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7315726437) (lf 9298167939321234718810) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 1098993770618060882) (lf 3219847) (lf 3219847))) (node (node (lf 6510092321) (lf 1135014320695902262) (lf 990885383758381098) (lf 6510092321)) (node (lf 963883583311200390) (lf 1080956277062533160) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314408036) (lf 1044912086343999500) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211577) (lf 846751500763332616) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1122313) (lf 3309933) (lf 8117513225325939146764) (lf 1122313)) (node (lf 129205167055019) (lf 92364614205456) (lf 909834884116725828) (lf 129205167055019)) (node (lf 64327672045637) (lf 8043645202929371578414) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 1044940128051331110) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 123156241842192) (lf 9002920916466635718676) (lf 14161436819)) (node (lf 31339772796967) (lf 1135030259721961488) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 963875879145603136) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 909834883244310596) (lf 1056879) (lf 1056879))) (node (node (lf 103914386186389) (lf 13087637588) (lf 115455969345572) (lf 103914386186389)) (node (lf 139101174472861) (lf 9298167905236374257692) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274535) (lf 105012487716872) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 1099005860212703327) (lf 3375377) (lf 3375377))) (node (node (lf 1315106069458231330) (lf 981891934036115520) (lf 9002902918560800620594) (lf 1315106069458231330)) (node (lf 12175328513094792527882) (lf 927837192293302318) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194287) (lf 105013293023252) (lf 16175194287) (lf 16175194287)) (node (lf 3506497) (lf 882780301003620360) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 666609714423037964) (lf 1597573)) (node (lf 8486322024707362447522) (lf 1135020368882270286) (lf 945864778902454328) (lf 8486322024707362447522)) (node (lf 61028197556295) (lf 105564659679296) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896947) (lf 105013293449236) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624500363) (lf 3187075) (lf 7231871355800711905300) (lf 13624500363)) (node (lf 96218744414351) (lf 864786790262095888) (lf 1098987168515063878) (lf 96218744414351)) (node (lf 118211661586583) (lf 837769591886659638) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284712) (lf 105015306289202) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237139) (lf 963877533110681628) (lf 990885382684229668) (lf 1237139)) (node (lf 11511308769138242404392) (lf 927836091707932700) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 17248821469) (lf 981897974504915022) (lf 17248821469) (lf 17248821469)) (node (lf 2023615) (lf 990900782491205702) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 927848737299611694) (lf 8117450189224807006246) (lf 270359)) (node (lf 106115624304800) (lf 9150368779262130241576) (lf 106115624304800) (lf 106115624304800)) (node (lf 136905372803303) (lf 1098953083654496264) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309861) (lf 7453151213295266594824) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 76973061996556) (lf 1409392645)) (node (lf 7046766629) (lf 1135024766928781398) (lf 127550597431352) (lf 7046766629)) (node (lf 1974479) (lf 981902378054402134) (lf 1974479) (lf 1974479)) (node (lf 68727597867093) (lf 111057050353700) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 774704907278172292) (lf 107214597963811) (lf 945837291111645204) (lf 774704907278172292)) (node (lf 7583637521) (lf 1135007169977434128) (lf 1098993765584830546) (lf 7583637521)) (node (lf 138003542139035) (lf 8265123229802647207990) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846119099) (lf 107758515421240) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 864783491928686632) (lf 134148203675684) (lf 1269787)) (node (lf 138001260109995) (lf 9297942725255005323292) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 1080987063388209236) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 111063493083210) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826971) (lf 878304194132918326) (lf 7231970447087142141994) (lf 1826971)) (node (lf 11953940565910645915652) (lf 7600923341861002149928) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 882782499154460684) (lf 7315742763) (lf 7315742763)) (node (lf 3244337) (lf 1098953083654012936) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 1098955282677432332) (lf 4764917767)) (node (lf 32438747488267) (lf 864776894657298448) (lf 8560280145480326545468) (lf 32438747488267)) (node (lf 133605092909203) (lf 8855256906177794457646) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 860280998456541222) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 107214597963792) (lf 8560172037099036901396) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 1135020364117164048) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057749) (lf 1116994970223018042) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719069) (lf 882808887433527356) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15944730714125) (lf 1135014319756378152) (lf 945864778902454308) (lf 15944730714125)) (node (lf 139101174472891) (lf 7896134290838605381660) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 9298276037806919712880) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 1044956066809110620) (lf 3285391) (lf 3285391))) (node (node (lf 1581217) (lf 927848738104918074) (lf 1098971775352274986) (lf 1581217)) (node (lf 7047012421) (lf 8265123222106065813544) (lf 7047012421) (lf 7047012421)) (node (lf 1639378441600868452) (lf 1098955282677751820) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3359035) (lf 945830694041878536) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740061023700435124228) (lf 3457393) (lf 9003001976861882023948) (lf 9740061023700435124228)) (node (lf 8633859947400709554314) (lf 1080956277062172688) (lf 945863681135755332) (lf 8633859947400709554314)) (node (lf 12544308438262509879364) (lf 9298023799943902789678) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9150697582724241866934) (lf 1098969576328650790) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1243008891726479364) (lf 136352529055760) (lf 9002956945263654748180) (lf 1243008891726479364)) (node (lf 93696104730989123407855654) (lf 774711505353768988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1135030266232520860) (lf 1116998268757901376) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007711) (lf 1004418178778546244) (lf 1007711) (lf 1007711))) (node (node (lf 88521223348365) (lf 123158389948512) (lf 1098999263142838308) (lf 88521223348365)) (node (lf 139100905906333) (lf 837764099965665320) (lf 139100905906333) (lf 139100905906333)) (node (lf 16577798375) (lf 882780300131205128) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 5460866824533992112136) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 1080971125838446656) (lf 9002956961756329164850) (lf 1368103)) (node (lf 15772278987) (lf 1080959579624177710) (lf 15772278987) (lf 15772278987)) (node (lf 16040911023) (lf 882810540257738772) (lf 16040911023) (lf 16040911023)) (node (lf 3227973) (lf 9002902895471056437256) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 9002920909869565952008) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1135014321366990912) (lf 882808885621522488) (lf 88859811120682653817520134)) (node (lf 1663173) (lf 100067101540406) (lf 1663173) (lf 1663173)) (node (lf 7584211053) (lf 909832138022010900) (lf 7584211053) (lf 7584211053))) (node (node (lf 2885787659) (lf 3277173) (lf 846758097832935444) (lf 2885787659)) (node (lf 12617883818) (lf 102266124582928) (lf 1044942872938086468) (lf 12617883818)) (node (lf 47834326425623) (lf 1080959575597416494) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259515448) (lf 105014769418282) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1243039678521843716) (lf 783715955829489692) (lf 9003056024455457079316) (lf 1243039678521843716)) (node (lf 135801968418983) (lf 7600815248872875294748) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 9298122889031309770816) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 1044942872669577284) (lf 2105595) (lf 2105595))) (node (node (lf 103914386137229) (lf 136350985904248) (lf 8117333095634495160358) (lf 103914386137229)) (node (lf 516151) (lf 1008900885806055464) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 945860934235734024) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 7305541231908302716936) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3440975) (lf 8117234002149041668108) (lf 1204363)) (node (lf 2751782949) (lf 131948912214051) (lf 990902974870536248) (lf 2751782949)) (node (lf 12322920488879339945998) (lf 1116998272247857216) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 105014769303588) (lf 16443662515) (lf 16443662515))) (node (node (lf 1206973497100812292) (lf 3441021) (lf 6936741465019331723284) (lf 1206973497100812292)) (node (lf 1071961176664260750) (lf 1080959575597105168) (lf 8560280153176907939914) (lf 1071961176664260750)) (node (lf 2040023) (lf 7896071254737473241142) (lf 2040023) (lf 2040023)) (node (lf 8389615675) (lf 891810589130145842) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 1116999920441557020) (lf 990889780730806308) (lf 14429642899)) (node (lf 94902964506261946789871642) (lf 1080958479038808092) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942181) (lf 8265105228598277226574) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 108864469827654) (lf 8658067577) (lf 8658067577))) (node (node (lf 778267) (lf 1008901984982138926) (lf 8560280133385698639910) (lf 778267)) (node (lf 565315) (lf 7896026211044618059816) (lf 565315) (lf 565315)) (node (lf 136904835899561) (lf 105012755988492) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326247) (lf 9002677715489687502856) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 747674511205515276) (lf 4630814725)) (node (lf 7046897705) (lf 1135026965952036954) (lf 7748515319844572790844) (lf 7046897705)) (node (lf 50033618231379) (lf 1135026964408533082) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918087124272316500) (lf 120952655151140) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222795) (lf 136352529055779) (lf 7231970434992514236436) (lf 11745222795)) (node (lf 11289668611578869858322) (lf 1080966172666970128) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8191345281055680184474) (lf 9298239977124063477814) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732019261) (lf 115461539381304) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537361555) (lf 107213658685480) (lf 990895278289027108) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 9150404801462079504412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 1135043453861691476) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 990907379560972370) (lf 17248952545) (lf 17248952545))) (node (node (lf 8191210140627507527822) (lf 107214598209590) (lf 8117459198623085019178) (lf 8191210140627507527822)) (node (lf 6912860231) (lf 8855301938875533361192) (lf 6912860231) (lf 6912860231)) (node (lf 16846250187) (lf 909804096918732812) (lf 16846250187) (lf 16846250187)) (node (lf 3277107) (lf 765686710691774472) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 8117450174931155845132) (lf 13355786375)) (node (lf 102816082665643) (lf 1116978477548142608) (lf 8117459212916736180292) (lf 102816082665643)) (node (lf 8929206034056095482002) (lf 8264979110216524578862) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 882796792805621798) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 107215269134352) (lf 8560181044298291658772) (lf 10403094675)) (node (lf 12617924756) (lf 138546787287056) (lf 12617924756) (lf 12617924756)) (node (lf 12839366271999406669852) (lf 9298239979323086733370) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606975676) (lf 1044940129527726140) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51131384569869) (lf 107214867365946) (lf 945866977925742628) (lf 51131384569869)) (node (lf 139100906021037) (lf 1116978477548601372) (lf 139100906021037) (lf 139100906021037)) (node (lf 6778560549) (lf 666607518017028104) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 1098999268176199772) (lf 3293449) (lf 3293449))) (node (node (lf 319523) (lf 1080971125435793466) (lf 1098976173398360114) (lf 319523)) (node (lf 180326886850568) (lf 9298167911833444024360) (lf 180326886850568) (lf 180326886850568)) (node (lf 7449960527) (lf 860278798225293332) (lf 7449960527) (lf 7449960527)) (node (lf 3522875) (lf 7231970428395444469768) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 8560280116893024223240) (lf 155659)) (node (lf 100616656707719) (lf 963883583041880142) (lf 909834881834975288) (lf 100616656707719)) (node (lf 14832722061) (lf 1135007173199233078) (lf 14832722061) (lf 14832722061)) (node (lf 16175194345) (lf 945837291984273428) (lf 16175194345) (lf 16175194345))) (node (node (lf 9597722763) (lf 3375481) (lf 945837291111481364) (lf 9597722763)) (node (lf 12617883788) (lf 117659287601168) (lf 8117513257211776352326) (lf 12617883788)) (node (lf 12618104422856248573974) (lf 8855446057362144362542) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554793) (lf 891817740988891178) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286293) (lf 878304192388087836) (lf 990883183660941348) (lf 1286293)) (node (lf 1107989974220062870) (lf 8855193845887406506012) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843297) (lf 8855446067257749012544) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 1098986074036666436) (lf 2105535) (lf 2105535))) (node (node (lf 6936696433977169445004) (lf 878301994572759086) (lf 882796790993584166) (lf 6936696433977169445004)) (node (lf 1564855) (lf 6715398561528040243240) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 990866691188293640) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 630578721870413832) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3162451) (lf 76969572335628) (lf 1597587)) (node (lf 3825541159) (lf 138551552344148) (lf 990907372917112888) (lf 3825541159)) (node (lf 13893197967) (lf 1080977171810222158) (lf 13893197967) (lf 13893197967)) (node (lf 16846315699) (lf 107764957872164) (lf 16846315699) (lf 16846315699))) (node (node (lf 95118293049483) (lf 3359103) (lf 6936777493816350752788) (lf 95118293049483)) (node (lf 3154452497) (lf 864791188308672528) (lf 9003056054142271029322) (lf 3154452497)) (node (lf 51133398278219) (lf 9298023804341949300790) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 1004423675128807474) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237141) (lf 783718697226534947) (lf 107756703383588) (lf 1237141)) (node (lf 94905178124557991190806554) (lf 7084333436405832597532) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942187) (lf 9298167932724164952142) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 1099000917913403462) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319063) (lf 1080959575597277230) (lf 8117369126630537445418) (lf 1319063)) (node (lf 1614019) (lf 9297978760649094119464) (lf 1614019) (lf 1614019)) (node (lf 1080992019110461608) (lf 747674510333100044) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309867) (lf 882780298319003656) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3293533) (lf 9002812825677532119052) (lf 10000375941)) (node (lf 11342758024) (lf 1117024662070427760) (lf 7453376421863937851452) (lf 11342758024)) (node (lf 102158438020456222141603906) (lf 1117024660526923888) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712114419) (lf 127550328922148) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892968591) (lf 107213658325008) (lf 8117414150532183326740) (lf 13892968591)) (node (lf 12282388627) (lf 963875879145439248) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 8043645209526441345082) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 127556167467064) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 1080956277062172707) (lf 891820483057057828) (lf 12550627475)) (node (lf 68723570860061) (lf 7600923335263932383260) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 9150666042126304673878) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 1044950569250971730) (lf 3162371) (lf 3162371))) (node (node (lf 6509830173) (lf 1008913531129298998) (lf 8117513241818613563434) (lf 6509830173)) (node (lf 127008023109831) (lf 8265069178910537269288) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930667) (lf 990868890211549196) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424567) (lf 8117369107938839773192) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3195245) (lf 8560181039900245147660) (lf 13355901063)) (node (lf 129205167038635) (lf 819747494782369808) (lf 7748542345840383574084) (lf 129205167038635)) (node (lf 64327135158341) (lf 7600923345159537033262) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 990896932522786854) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 117658683621392) (lf 8117477200926966628372) (lf 14161207443)) (node (lf 134153036513428) (lf 1135026961187029008) (lf 134153036513428) (lf 134153036513428)) (node (lf 123709890977949) (lf 8855365002464456196160) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609204125884) (lf 891820491177246788) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85837127663780156267462668) (lf 107215270019136) (lf 1098989367538040868) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 8855419025868775440412) (lf 16980123837) (lf 16980123837)) (node (lf 134155989721284) (lf 860278797419986952) (lf 134155989721284) (lf 134155989721284)) (node (lf 3260685) (lf 127550597431391) (lf 3260685) (lf 3260685))) (node (node (lf 1400995) (lf 107215269298240) (lf 9002893911361545863218) (lf 1400995)) (node (lf 50033081278475) (lf 819750801236213806) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194347) (lf 765693306889125908) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 7453367386077380771848) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3490121) (lf 9003056017858387312648) (lf 1138821)) (node (lf 127005875364007) (lf 1008919579315667022) (lf 107759387836472) (lf 127005875364007)) (node (lf 14832672909) (lf 1116994973712973882) (lf 14832672909) (lf 14832672909)) (node (lf 7852679251) (lf 1004423673115541524) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 3473785) (lf 1098959680723779604) (lf 13624270987)) (node (lf 7449468967) (lf 138550008840208) (lf 9003002008747719229510) (lf 7449468967)) (node (lf 16577650887) (lf 9298239972726016966702) (lf 16577650887) (lf 16577650887)) (node (lf 17249018101) (lf 1004423674591936554) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838659603) (lf 927848736091652124) (lf 882798990016725028) (lf 5838659603)) (node (lf 66524279136297) (lf 819749700650844188) (lf 66524279136297) (lf 66524279136297)) (node (lf 12987084341976450695200) (lf 9298239982621621616704) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 909835982755938374) (lf 2056383) (lf 2056383))) (node (node (lf 8117414155484147122316) (lf 864786796906020910) (lf 1044926379994841126) (lf 8117414155484147122316)) (node (lf 4362543137) (lf 8043564134837543878696) (lf 4362543137) (lf 4362543137)) (node (lf 7584161833) (lf 105012488142856) (lf 7584161833) (lf 7584161833)) (node (lf 3195173) (lf 6936642379230459625480) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 945832893064970252) (lf 1409359877)) (node (lf 57728185999399) (lf 1080981571400237142) (lf 1044956066809086008) (lf 57728185999399)) (node (lf 131405532717255) (lf 131952938975316) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867123) (lf 108858027065380) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537246853) (lf 3473791) (lf 882786895388934164) (lf 10537246853)) (node (lf 7583686673) (lf 1008906378532012048) (lf 9003002015344788996178) (lf 7583686673)) (node (lf 121510733439179) (lf 1116992771199762486) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 1098983324385181746) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220745) (lf 878301994170105896) (lf 120952453529636) (lf 1220745)) (node (lf 103916399583387) (lf 8264925057125391384604) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 1008926169741606996) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 1004423676739420234) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269911) (lf 1116999921649516590) (lf 909820588183715882) (lf 1269911)) (node (lf 1613893) (lf 8855274917277769089064) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 105012756152332) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 990866690986508296) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3408225) (lf 990868890009927692) (lf 1105927)) (node (lf 127554691580040) (lf 94568469200912) (lf 8560199080687033729084) (lf 127554691580040)) (node (lf 102158438020456222074355730) (lf 7084369475098456277038) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712114405) (lf 134153237332004) (lf 16712114405) (lf 16712114405))) (node (node (lf 10035172900632860393480) (lf 95668450738192) (lf 7453367392674450538516) (lf 10035172900632860393480)) (node (lf 16308920467) (lf 1116998268757737488) (lf 16308920467) (lf 16308920467)) (node (lf 68725718605909) (lf 7896134307331279798330) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 134153237332024) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698373275) (lf 1116985077504344104) (lf 1044942872669356068) (lf 14698373275)) (node (lf 1423205656265465884) (lf 8855301932278463594524) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7852597349) (lf 9298239996915272777818) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 1098993765584724050) (lf 3227907) (lf 3227907))) (node (node (lf 1319069) (lf 864793393975787578) (lf 9003001993354556440618) (lf 1319069)) (node (lf 1035941177349128326) (lf 1116985074618368040) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639371844329750628) (lf 105012756578316) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3277113) (lf 882780298319167496) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1140924423) (lf 3342701) (lf 945832894810177548) (lf 1140924423)) (node (lf 129204361715851) (lf 963862685005709328) (lf 9002920942854914785348) (lf 129204361715851)) (node (lf 51132995510293) (lf 8265006131814288850990) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 1044926379995160614) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 123158389325840) (lf 8117513229723985657876) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 1117024657037197328) (lf 31339772796951) (lf 31339772796951)) (node (lf 16980386013) (lf 981890277923520576) (lf 16980386013) (lf 16980386013)) (node (lf 1056863) (lf 1004413780731969604) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230805) (lf 117660831809622) (lf 1098993765584617508) (lf 121506572230805)) (node (lf 12684992669) (lf 9298239962830412316700) (lf 12684992669) (lf 12684992669)) (node (lf 7986798663) (lf 74773166489608) (lf 7986798663) (lf 7986798663)) (node (lf 3440913) (lf 134148204101695) (lf 3440913) (lf 3440913))) (node (node (lf 10773348921001831055364) (lf 1008911880586788928) (lf 9002920932959310135346) (lf 10773348921001831055364)) (node (lf 12175328519691862294538) (lf 95669055029294) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 81370236256276) (lf 16040943823) (lf 16040943823)) (node (lf 3522881) (lf 9002893888271801679880) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3260747) (lf 6936642381429482881036) (lf 1138823)) (node (lf 8486285992611741450374) (lf 117658683621460) (lf 990900775847247928) (lf 8486285992611741450374)) (node (lf 43435743043599) (lf 963875884916981824) (lf 43435743043599) (lf 43435743043599)) (node (lf 7718199347) (lf 81371108990996) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7748380189865518874644) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 95663149137936) (lf 8117513259410799607882) (lf 131403384971431)) (node (lf 135804116066455) (lf 8855274924974350483510) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 882810542271004722) (lf 2056315) (lf 2056315))) (node (node (lf 1237127) (lf 981891931620196380) (lf 1044928579017981988) (lf 1237127)) (node (lf 1405189058262908968) (lf 94568469659676) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 2105569) (lf 1008919572671791182) (lf 2105569) (lf 2105569)) (node (lf 1958111) (lf 990900776048754758) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 95663149137955) (lf 882796793678037030) (lf 270351)) (node (lf 1153027620231151776) (lf 9297942731852075089960) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 132506789404841) (lf 1099000913752653832) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326245) (lf 7748299118475156291592) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3473751) (lf 1098955282677268492) (lf 2483134469)) (node (lf 31338833158153) (lf 1008926174237950042) (lf 1099005860212703288) (lf 31338833158153)) (node (lf 16175079631) (lf 1080981569856733270) (lf 16175079631) (lf 16175079631)) (node (lf 66528306045013) (lf 122609103093796) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1171471) (lf 107215269134371) (lf 990873288056438804) (lf 1171471)) (node (lf 7583834129) (lf 864793387331960848) (lf 1044956067077619804) (lf 7583834129)) (node (lf 138003407855819) (lf 8855419040162426601526) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 122608700391480) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946378259) (lf 878307491728326696) (lf 882808885621522468) (lf 1946378259)) (node (lf 7010609527555859234970) (lf 6863008536317934354460) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 1117015860944044116) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 111057922941002) (lf 17249050849) (lf 17249050849))) (node (node (lf 1237135) (lf 878307492667850806) (lf 7305757423382114566186) (lf 1237135)) (node (lf 15369543813) (lf 864783493069537320) (lf 15369543813) (lf 15369543813)) (node (lf 7449960523) (lf 1004410478438940684) (lf 7449960523) (lf 7449960523)) (node (lf 3326257) (lf 747672308692598792) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 7231970430594467725324) (lf 4765048839)) (node (lf 10994520702000933650442) (lf 85767544340496) (lf 990895279363031100) (lf 10994520702000933650442)) (node (lf 1089990970954113218) (lf 9297978763947629002798) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147507) (lf 860285396503117862) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570207763) (lf 102265520603152) (lf 882786898073387028) (lf 5570207763)) (node (lf 12685041813) (lf 119852807913488) (lf 12685041813) (lf 12685041813)) (node (lf 53332555767837) (lf 8265123232001670463546) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719037) (lf 1004410481660166204) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537051025429) (lf 95669055676462) (lf 990900775847247908) (lf 33537051025429)) (node (lf 12685107373) (lf 8265069172313467502620) (lf 12685107373) (lf 12685107373)) (node (lf 7315693637) (lf 127556167467103) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 120959097733212) (lf 3293443) (lf 3293443))) (node (node (lf 1843361) (lf 107214866645050) (lf 945853783786061874) (lf 1843361)) (node (lf 4765294601) (lf 8855419032465845207080) (lf 4765294601) (lf 4765294601)) (node (lf 1957999) (lf 1099000914021089292) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 990866690986672136) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11342520455) (lf 3482023) (lf 1044912086612508684) (lf 11342520455)) (node (lf 8633913990596238000266) (lf 1116985074618007568) (lf 9002956971651933814852) (lf 8633913990596238000266)) (node (lf 12544308438262509879316) (lf 927837186387722286) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2039929) (lf 1098983323579875366) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 138549404860432) (lf 8560280123490093989908) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 6420223628153316507676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 1135012667535818816) (lf 794719) (lf 794719)) (node (lf 974959) (lf 990899682979577924) (lf 974959) (lf 974959))) (node (node (lf 103914654638229) (lf 131952938975267) (lf 127550597431332) (lf 103914654638229)) (node (lf 9298023808194401632412) (lf 864785697729937448) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15638257863) (lf 1004410478170505224) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 630578717038575624) (lf 3277077) (lf 3277077))) (node (node (lf 30239724216359) (lf 1116998268757737507) (lf 8560280139982768406578) (lf 30239724216359)) (node (lf 13893197963) (lf 1116988376643207214) (lf 13893197963) (lf 13893197963)) (node (lf 16040714415) (lf 882786897200971796) (lf 16040714415) (lf 16040714415)) (node (lf 3260741) (lf 7748542312855034740744) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 8117513223126915891208) (lf 286725)) (node (lf 100617059377319) (lf 113260637093966) (lf 891816085010481208) (lf 100617059377319)) (node (lf 1810635) (lf 1008906383632629814) (lf 1810635) (lf 1810635)) (node (lf 7584194665) (lf 909808494965243924) (lf 7584194665) (lf 7584194665))) (node (node (lf 5033271307) (lf 3309941) (lf 882786895388770324) (lf 5033271307)) (node (lf 11611226252) (lf 105564659515408) (lf 9003056050843736145988) (lf 11611226252)) (node (lf 12618104422856248672326) (lf 1116988373153251374) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872496543863466164280) (lf 860290894329774122) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537312403) (lf 878297595318222876) (lf 1098959680724369428) (lf 10537312403)) (node (lf 855784546461073558) (lf 756690504942682140) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827035) (lf 8265123235300205346880) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 107764958199876) (lf 2105591) (lf 2105591))) (node (node (lf 121506572181645) (lf 136352529481848) (lf 801731996895559718) (lf 121506572181645)) (node (lf 516143) (lf 1080958479844114472) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 945830694914506760) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 7748263089678137262088) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3457359) (lf 666609717912698892) (lf 1335435)) (node (lf 31338833174565) (lf 131948912214083) (lf 1044946171204288568) (lf 31338833174565)) (node (lf 12322920488879339913230) (lf 1135012670757371968) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 105015306240036) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206980094371930122) (lf 3473789) (lf 8560054943508725055508) (lf 1206980094371930122)) (node (lf 1071961176664227982) (lf 1116988373152940048) (lf 990902975944425546) (lf 1071961176664227982)) (node (lf 2040033) (lf 8265006136212335362102) (lf 2040033) (lf 2040033)) (node (lf 8255332443) (lf 909824987639660594) (lf 8255332443) (lf 8255332443))) (node (node (lf 12282159239) (lf 1135014318951071772) (lf 1044932977064558628) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 1116987276057837596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 827427) (lf 9298122896727891165262) (lf 827427) (lf 827427)) (node (lf 8658067569) (lf 108858899685446) (lf 8658067569) (lf 8658067569))) (node (node (lf 188431) (lf 1008913530592428078) (lf 1044926380263669798) (lf 188431)) (node (lf 581699) (lf 8264961092519480180776) (lf 581699) (lf 581699)) (node (lf 136905372803241) (lf 76972189581324) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162411) (lf 747672307484622856) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3178845) (lf 9002758782482003574796) (lf 9463472261)) (node (lf 7046766601) (lf 1080987068958376032) (lf 8117450201319434911804) (lf 7046766601)) (node (lf 63228026200147) (lf 1080987067414872160) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724936101522781798484) (lf 122610311200804) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892706443) (lf 138551552344099) (lf 7305757411287486660628) (lf 13892706443)) (node (lf 11289920813158002606098) (lf 1116994970222805008) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675162) (lf 7600923351756606799930) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 115455096930360) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 963877533915988008) (lf 1044938474622779428) (lf 10537361547)) (node (lf 1548349) (lf 7084387479601361141788) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 8265123247394833252438) (lf 1925315) (lf 1925315)) (node (lf 17248952513) (lf 990907373118521426) (lf 17248952513) (lf 17248952513))) (node (node (lf 1318945) (lf 963877534855512118) (lf 8560181056392919564330) (lf 1318945)) (node (lf 5302181895) (lf 9150449844055423057960) (lf 5302181895) (lf 5302181895)) (node (lf 16846250155) (lf 945860934504169484) (lf 16846250155) (lf 16846250155)) (node (lf 3309875) (lf 9002776794681489833992) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 8560172032700990390284) (lf 11208351879)) (node (lf 96218878664843) (lf 1134992876326060048) (lf 8560181070686570725444) (lf 96218878664843)) (node (lf 51132995625029) (lf 8855274920576303972398) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 891817740720455718) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 113260637044752) (lf 891794097328144404) (lf 12013707411)) (node (lf 16376103090) (lf 1008923970718318608) (lf 16376103090) (lf 16376103090)) (node (lf 12839492374438441861148) (lf 927847081992372288) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345000124) (lf 105015977803836) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127537679366701088780) (lf 105564659515427) (lf 990902974870536228) (lf 85837127537679366701088780)) (node (lf 139100906021021) (lf 1134992876326518812) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 105012487553032) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 1098999263142862940) (lf 3178765) (lf 3178765))) (node (node (lf 352291) (lf 1116999922454822970) (lf 9002857882564526833714) (lf 352291)) (node (lf 180326886834184) (lf 9150666016837537234984) (lf 180326886834184) (lf 180326886834184)) (node (lf 7449927759) (lf 747678908379611156) (lf 7449927759) (lf 7449927759)) (node (lf 3277117) (lf 7305757404690416893960) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 548875) (lf 3375433) (lf 990866692060708872) (lf 548875)) (node (lf 127005875314855) (lf 981897979403911246) (lf 945863679390810168) (lf 127005875314855)) (node (lf 1810629) (lf 864793394579767354) (lf 1810629) (lf 1810629)) (node (lf 17248952553) (lf 1004418175557320724) (lf 17248952553) (lf 17248952553))) (node (node (lf 10403029131) (lf 3408249) (lf 990873288056274964) (lf 10403029131)) (node (lf 1433647) (lf 123156845821968) (lf 8560235114981610897478) (lf 1433647)) (node (lf 14430134471) (lf 9150593962542034059310) (lf 14430134471) (lf 14430134471)) (node (lf 16712130805) (lf 909832139498405930) (lf 16712130805) (lf 16712130805))) (node (node (lf 1220741) (lf 864780749122306076) (lf 1044926379994693668) (lf 1220741)) (node (lf 9076653868811560468630) (lf 9150341751067296202780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585337444088922204) (lf 9150593972437638709312) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056439) (lf 1098986069003329604) (lf 2056439) (lf 2056439))) (node (node (lf 8117288054694580748428) (lf 837765199141748782) (lf 891803990382542886) (lf 8117288054694580748428)) (node (lf 1564847) (lf 6862972514117985091624) (lf 1564847) (lf 1564847)) (node (lf 7584161895) (lf 1004423672310235144) (lf 7584161895) (lf 7584161895)) (node (lf 3490079) (lf 9002641686692668473352) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3227987) (lf 846753699786424332) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 981902379597906006) (lf 1044950569250865208) (lf 2751782921)) (node (lf 16040714439) (lf 1117005968829251662) (lf 16040714439) (lf 16040714439)) (node (lf 16309182643) (lf 107758515421220) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246859) (lf 3383707) (lf 7748434233061047418900) (lf 10537246859)) (node (lf 7583686697) (lf 927841584031383568) (lf 1098989367538319434) (lf 7583686697)) (node (lf 104576584825608357357961290) (lf 8265069186607118663734) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599003) (lf 1044940128856637490) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237129) (lf 783718698635870248) (lf 108856349229092) (lf 1237129)) (node (lf 103916399648939) (lf 783712102706954268) (lf 103916399648939) (lf 103916399648939)) (node (lf 876611) (lf 9150666037728258162766) (lf 876611) (lf 876611)) (node (lf 8658034785) (lf 945866978798223434) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319055) (lf 1080971124630487086) (lf 9002812842170206535722) (lf 1319055)) (node (lf 1630403) (lf 7084387486198430908456) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425576) (lf 860280996711710732) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326251) (lf 891787497707962376) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221601413) (lf 3342685) (lf 882782497342423052) (lf 13221601413)) (node (lf 15570641062) (lf 1135039060579942512) (lf 8117459208518689669180) (lf 15570641062)) (node (lf 102157552558725185994768402) (lf 1135039059036438640) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549875) (lf 12818677796) (lf 16980549875) (lf 16980549875))) (node (node (lf 927837190347636870) (lf 11544059920) (lf 8560136008302017871892) (lf 927837190347636870)) (node (lf 16308953267) (lf 981890277923356688) (lf 16308953267) (lf 16308953267)) (node (lf 53332555817045) (lf 8265006138411358617658) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 127550328922168) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111123) (lf 1080956277062393896) (lf 909834881834975268) (lf 14698111123)) (node (lf 68723839311901) (lf 864776895999770652) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 8855446081551400173658) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 115461539594322) (lf 3187075) (lf 3187075))) (node (node (lf 4362346513) (lf 1080971125167358006) (lf 945849387484594218) (lf 4362346513)) (node (lf 118211393151111) (lf 8855364989270316662824) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930661) (lf 1004423672578670604) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522871) (lf 8560090965708674318344) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 891789699281633292) (lf 13356032135)) (node (lf 129204227498123) (lf 837761893560287248) (lf 8117477227315245695044) (lf 129204227498123)) (node (lf 46734814781461) (lf 864786791604420654) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 990883183862710310) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 117660831105040) (lf 8560199058696801173524) (lf 12013756563)) (node (lf 16376103060) (lf 1080987063388209168) (lf 16376103060) (lf 16376103060)) (node (lf 16980353243) (lf 9150512907644345892928) (lf 16980353243) (lf 16980353243)) (node (lf 1056891) (lf 891820484734795844) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736230924) (lf 113262785298510) (lf 990907372917112868) (lf 85837127663781805736230924)) (node (lf 106115557073053) (lf 9298140883638609985564) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892455) (lf 747672311309844488) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 1099005860212703295) (lf 3293453) (lf 3293453))) (node (node (lf 1466531) (lf 963875884313002048) (lf 8117459203021131530290) (lf 1466531)) (node (lf 12175328519692063694914) (lf 837765199745728558) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194343) (lf 860285395295158292) (lf 16175194343) (lf 16175194343)) (node (lf 3408193) (lf 7748515291257270468616) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1098953083654602760) (lf 1204357)) (node (lf 127005875298439) (lf 1080977173353726030) (lf 1098986069003108408) (lf 127005875298439)) (node (lf 120959836651660) (lf 1135009372222488634) (lf 120959836651660) (lf 120959836651660)) (node (lf 7852679219) (lf 1044940126843371540) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 3506553) (lf 747678905762365460) (lf 11476885643)) (node (lf 25841409253391) (lf 819750793317302288) (lf 1044943972449714246) (lf 25841409253391)) (node (lf 14430036119) (lf 9298276001523035996206) (lf 14430036119) (lf 14430036119)) (node (lf 16712114409) (lf 1044940128319766570) (lf 16712114409) (lf 16712114409))) (node (node (lf 3691175943) (lf 107212853379100) (lf 909820588183601188) (lf 3691175943)) (node (lf 66524816023593) (lf 837764099160358940) (lf 66524816023593) (lf 66524816023593)) (node (lf 1585337444088922144) (lf 9298276011418640646208) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023663) (lf 945864779774967878) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615890572) (lf 864786790463569966) (lf 1098969576328593446) (lf 8117414157133615890572)) (node (lf 8657575993) (lf 8264925063722461151272) (lf 8657575993) (lf 8657575993)) (node (lf 8121032745) (lf 74774039224328) (lf 8121032745) (lf 8121032745)) (node (lf 3227941) (lf 7231790284410349322248) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 990868890009763852) (lf 2483101701)) (node (lf 3825541157) (lf 1117010368419266646) (lf 120953527566392) (lf 3825541157)) (node (lf 8781650092016033906830) (lf 136350985551956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329415253) (lf 122608834625572) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11610988677) (lf 3506559) (lf 891794094777892884) (lf 11610988677)) (node (lf 4362412049) (lf 1080963973643681808) (lf 1044950569519480914) (lf 4362412049)) (node (lf 138003542139091) (lf 1135007169977679926) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 1099000916571226162) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319049) (lf 878304193193394216) (lf 127550328602660) (lf 1319049)) (node (lf 138001394393259) (lf 8855220867485170778140) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 1080983764853276756) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 1044946177043005514) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269903) (lf 1135002774548742190) (lf 1044928579018096682) (lf 1269903)) (node (lf 6778691653) (lf 9150422822457658785832) (lf 6778691653) (lf 6778691653)) (node (lf 8255283307) (lf 76972189745164) (lf 8255283307) (lf 8255283307)) (node (lf 3178801) (lf 1044909887320260616) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 1044912086343680012) (lf 2617319431)) (node (lf 15570641032) (lf 783712100156669968) (lf 8117513251714218213436) (lf 15570641032)) (node (lf 133605361377491) (lf 819750795330633774) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549861) (lf 134148203995172) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 107214061027344) (lf 7748515297854340235284) (lf 1204243)) (node (lf 102816619585683) (lf 1135012667535654928) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398294557) (lf 1008908577555513402) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245757) (lf 134155384815672) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8043618171440365453450) (lf 1116985074618228776) (lf 107759387836452) (lf 8043618171440365453450)) (node (lf 12953559227) (lf 9150449837458353291292) (lf 12953559227) (lf 12953559227)) (node (lf 7047258181) (lf 9150666047623862812768) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 1099000918718709842) (lf 3252619) (lf 3252619))) (node (node (lf 12953329821) (lf 878307492936286266) (lf 1044928579286925354) (lf 12953329821)) (node (lf 1035945575395639430) (lf 1134999473396285480) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639378441600868458) (lf 76973062479884) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3309881) (lf 891787497708126216) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1140924421) (lf 3285391) (lf 9002956940865608237068) (lf 1140924421)) (node (lf 6862972516324592599178) (lf 981877083783626768) (lf 8117513256112264724548) (lf 6862972516324592599178)) (node (lf 64327672045589) (lf 8855301942174068244526) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 105014501408806) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 131952334995472) (lf 8560235087493820203028) (lf 1220629)) (node (lf 31339772698647) (lf 1135039055815114768) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101304989) (lf 1008911876090396736) (lf 15101304989) (lf 15101304989)) (node (lf 1007735) (lf 945863686705791044) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230797) (lf 119859855065178) (lf 1044956066809085988) (lf 121506572230797)) (node (lf 16980091053) (lf 783720904437121064) (lf 16980091053) (lf 16980091053)) (node (lf 6912794663) (lf 122604673761288) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 134153237332076) (lf 3457297) (lf 3457297))) (node (node (lf 10773348921001831055364) (lf 1008913531800387648) (lf 8117513246216660074546) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 963865989312331822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 122605479067668) (lf 16040943791) (lf 16040943791)) (node (lf 3547567) (lf 8117459179931387346952) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 7231790286609372577804) (lf 1204359)) (node (lf 8486322021408760414342) (lf 117660831105108) (lf 1044943972181000248) (lf 8486322021408760414342)) (node (lf 61028197556239) (lf 981890283426496576) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577896691) (lf 1098983322371915796) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 3375485) (lf 8560036929110215540756) (lf 1155085)) (node (lf 131403384938639) (lf 963865983540641808) (lf 8560235117180634153034) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 9150422830154240180278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 882803389875388466) (lf 8389615731) (lf 8389615731))) (node (node (lf 1499287) (lf 1008892084880695324) (lf 882803388063301668) (lf 1499287)) (node (lf 1405189058732695592) (lf 963864888726962204) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1843361) (lf 1080977167783460942) (lf 1843361) (lf 1843361)) (node (lf 1958079) (lf 1004423676470984774) (lf 1958079) (lf 1958079))) (node (node (lf 778273) (lf 95663149309998) (lf 9002893904764476096550) (lf 778273)) (node (lf 1153027620231151776) (lf 6863008542915004121128) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136904835915945) (lf 860268902083624972) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162407) (lf 8117233999950018412552) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 7231871351402665394188) (lf 4630618117)) (node (lf 57728185999397) (lf 1008926176385433690) (lf 134148204101688) (lf 57728185999397)) (node (lf 1974497) (lf 1008926174841929818) (lf 1974497) (lf 1974497)) (node (lf 112434676557187077582389332) (lf 115461539381284) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3154255887) (lf 105564055560256) (lf 1044916484390191124) (lf 3154255887)) (node (lf 1369155863667130408) (lf 927843783054671888) (lf 9003056064037875679324) (lf 1369155863667130408)) (node (lf 120410684874907) (lf 9150593966940080570422) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 108858027065400) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 927848736896958504) (lf 891816085010481188) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 7084369465202851627036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 1135030259721961556) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 1098989372571549770) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564823) (lf 927841589735833654) (lf 8560136020396645777450) (lf 1564823)) (node (lf 125357547602052) (lf 7896071247040891846696) (lf 125357547602052) (lf 125357547602052)) (node (lf 7181262891) (lf 891817738975625228) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 8560036922513145774088) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 8560136003903971360780) (lf 9597689991)) (node (lf 10994736881380318601250) (lf 981870486713761808) (lf 1044938474891575356) (lf 10994736881380318601250)) (node (lf 981902380672499858) (lf 7084387489496965791790) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147495) (lf 105014500982822) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 107214866432016) (lf 9002893894868871446548) (lf 5570256915)) (node (lf 16443220147) (lf 123151745450000) (lf 16443220147) (lf 16443220147)) (node (lf 68725987057693) (lf 8855419042361449857082) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224522429) (lf 909830485197799484) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 33537050976269) (lf 107214062059566) (lf 1044943972181000228) (lf 33537050976269)) (node (lf 12685107357) (lf 981870486714220572) (lf 12685107357) (lf 12685107357)) (node (lf 7315693605) (lf 860264503768612872) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 120953527591004) (lf 3318163) (lf 3318163))) (node (node (lf 15101075617) (lf 963872585778118714) (lf 990889780730855474) (lf 15101075617)) (node (lf 7047012361) (lf 9298140890235679752232) (lf 7047012361) (lf 7047012361)) (node (lf 7584211047) (lf 105013292859412) (lf 7584211047) (lf 7584211047)) (node (lf 3440955) (lf 1044909887320424456) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11342520453) (lf 3506545) (lf 1098955282677858316) (lf 11342520453)) (node (lf 8633913991695749628042) (lf 1134999473395925008) (lf 8560280149878373056580) (lf 8633913991695749628042)) (node (lf 12544308438262509764628) (lf 8265069182209072152622) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528440393785) (lf 1098969576328912934) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1243039678521843730) (lf 138551552344080) (lf 990873289130475540) (lf 1243039678521843730)) (node (lf 93696104730989123407757334) (lf 6715371533333206204444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 8265105220901695832128) (lf 778331) (lf 778331)) (node (lf 974943) (lf 990899676537126980) (lf 974943) (lf 974943))) (node (node (lf 121506840682645) (lf 131952939393136) (lf 1099005860212703268) (lf 121506840682645)) (node (lf 1564735) (lf 94569274966056) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 891787499385962504) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 630578718380752904) (lf 3293461) (lf 3293461))) (node (node (lf 88858040197222780681601030) (lf 1116998268757762112) (lf 9003001997752602951730) (lf 88858040197222780681601030)) (node (lf 15772377291) (lf 1135002775152721966) (lf 15772377291) (lf 15772377291)) (node (lf 8855513644349823500462) (lf 1004410478975811604) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293509) (lf 8117477194329896861704) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 945830695786921992) (lf 90119)) (node (lf 96218610196615) (lf 113262784577614) (lf 1044938474622779448) (lf 96218610196615)) (node (lf 1663117) (lf 1080963977670688822) (lf 1663117) (lf 1663117)) (node (lf 8657969261) (lf 1004413777510744084) (lf 8657969261) (lf 8657969261))) (node (node (lf 2885804043) (lf 3342709) (lf 891794094777729044) (lf 2885804043)) (node (lf 103365704237196) (lf 113261241024528) (lf 1098986069003436100) (lf 103365704237196)) (node (lf 12617996332616565440534) (lf 1135002771931168814) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259417144) (lf 882810541734133802) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1220755) (lf 819744752848519196) (lf 91263223513124) (lf 1220755)) (node (lf 1107989974220161190) (lf 8043537106642709839900) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827031) (lf 8855419045659984740416) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 107759388057668) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730837) (lf 138550009159804) (lf 8560090982201348735014) (lf 121508719730837)) (node (lf 1581247) (lf 1116987276863143976) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 1004418174752014344) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 8117197971152999383048) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3490127) (lf 9002677717688710758412) (lf 1597579)) (node (lf 22542605918217) (lf 131954482479188) (lf 111057922768952) (lf 22542605918217)) (node (lf 13893198023) (lf 981897980007891022) (lf 13893198023) (lf 13893198023)) (node (lf 16577880243) (lf 12818251812) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206980094170578948) (lf 3506557) (lf 765693307761541140) (lf 1206980094170578948)) (node (lf 8781505959233624260750) (lf 1135002771930857488) (lf 9003002010946742485066) (lf 8781505959233624260750)) (node (lf 16644833494) (lf 8855301946572114755638) (lf 16644833494) (lf 16644833494)) (node (lf 8255135803) (lf 945860937054306354) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 94569275613224) (lf 1098976173398310948) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 1135001674567352348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 8265123242996786741326) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 1098987173548294214) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 1080959575597105187) (lf 9003056034351061729318) (lf 86441664369572614215221262)) (node (lf 614467) (lf 8855256902879259574312) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 122604942032908) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195179) (lf 74770549080072) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3244381) (lf 765688906225369100) (lf 10000343173)) (node (lf 57728185999369) (lf 1117015865977405536) (lf 8560172059089269456956) (lf 57728185999369)) (node (lf 50033483997203) (lf 1117015864433901664) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724936103172250566740) (lf 127550328660004) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11745222791) (lf 89620666875920) (lf 7453331363877431509012) (lf 11745222791)) (node (lf 11289920815357025861650) (lf 1135009369000722448) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029609626) (lf 864793388674187322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 120959097602104) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 981891932425502760) (lf 103361341259812) (lf 12550643867)) (node (lf 35738222026781) (lf 8264979100320919928860) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 8855446079352376918102) (lf 1925283) (lf 1925283)) (node (lf 17248821441) (lf 1004423677276291154) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214830097) (lf 981884785264377910) (lf 891806191956049962) (lf 2214830097)) (node (lf 6912925767) (lf 9298023796645367906344) (lf 6912925767) (lf 6912925767)) (node (lf 15772246187) (lf 945832893937762316) (lf 15772246187) (lf 15772246187)) (node (lf 3326259) (lf 7305712368694143107080) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 882782500026875916) (lf 13355835527)) (node (lf 129204361732267) (lf 94569274605584) (lf 891820485607211076) (lf 129204361732267)) (node (lf 64327672045651) (lf 9150422825756193669166) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 909832139229970470) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 113262784528400) (lf 9002902902068126203924) (lf 14161191059)) (node (lf 134153036513428) (lf 1080981565829988368) (lf 134153036513428) (lf 134153036513428)) (node (lf 15101305051) (lf 7896134310629814681664) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606779068) (lf 103361341546556) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663781805736280084) (lf 105564660326464) (lf 1044946171204288548) (lf 85837127663781805736280084)) (node (lf 12953559213) (lf 8265105201110486532124) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 74773166325768) (lf 15638241477) (lf 15638241477)) (node (lf 3195149) (lf 1099000919389798492) (lf 3195149) (lf 3195149))) (node (node (lf 417827) (lf 1135014320964337722) (lf 8117450195821876772914) (lf 417827)) (node (lf 1663051) (lf 9298239969427482083368) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 1004393986301149204) (lf 7449927727) (lf 7449927727)) (node (lf 3326269) (lf 8117414143935113560072) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 9003001974662858768392) (lf 77978150488493595035746308)) (node (lf 127004935774343) (lf 981897981551394894) (lf 990899676335603768) (lf 127004935774343)) (node (lf 1613965) (lf 1008908582655885370) (lf 1613965) (lf 1613965)) (node (lf 140753663541480) (lf 990896931314827284) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11476770955) (lf 3424633) (lf 1044916484390027284) (lf 11476770955)) (node (lf 3154468903) (lf 131952938975248) (lf 8560280150977884684358) (lf 3154468903)) (node (lf 16577650899) (lf 9298167915131978907694) (lf 16577650899) (lf 16577650899)) (node (lf 16712130793) (lf 945860936517435434) (lf 16712130793) (lf 16712130793))) (node (node (lf 1237015) (lf 878307490923020316) (lf 91266713174052) (lf 1237015)) (node (lf 35737953558569) (lf 9297915703657241051164) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585320401457348640) (lf 9298167925027583557696) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056431) (lf 1099000917779185732) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615939732) (lf 878304193596047406) (lf 909818389160460326) (lf 8117414157133615939732)) (node (lf 1581121) (lf 7084333443002902364200) (lf 1581121) (lf 1581121)) (node (lf 8121098345) (lf 1044940126038065160) (lf 8121098345) (lf 8121098345)) (node (lf 3522847) (lf 666607514057605128) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3277139) (lf 882782497342259212) (lf 1089541)) (node (lf 7046766631) (lf 1008923977362178134) (lf 115455969345592) (lf 7046766631)) (node (lf 13893165199) (lf 119858310889556) (lf 13893165199) (lf 13893165199)) (node (lf 9224480056519836713138) (lf 122608700391460) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11610988683) (lf 3408255) (lf 9002812830075578630164) (lf 11610988683)) (node (lf 4362461201) (lf 100061195714576) (lf 8560280157574954451026) (lf 4362461201)) (node (lf 104576584825608357357961242) (lf 1008906378532257846) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 1044932977064927282) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805747849) (lf 878297596123529256) (lf 111055640920100) (lf 10805747849)) (node (lf 103916399648923) (lf 7895990175650529263644) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 1008923970718318676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 990902981514461258) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564833) (lf 1116988373152940067) (lf 882798990016839722) (lf 1564833)) (node (lf 1663171) (lf 837761895305265192) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465768) (lf 860285394758287372) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359023) (lf 909801896485879816) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 891789696731381772) (lf 13221666949)) (node (lf 127554691580040) (lf 1135043458626453624) (lf 8560181066288524214332) (lf 127554691580040)) (node (lf 102158438002440724053245970) (lf 1135043457082949752) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028069) (lf 7248535588) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973581) (lf 11543273488) (lf 846758101054357524) (lf 1140973581)) (node (lf 12550824083) (lf 1008911876090232848) (lf 12550824083) (lf 12550824083)) (node (lf 68725987057755) (lf 8855301948771138011194) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 12818677816) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 1080971124227833896) (lf 945863679390810148) (lf 12550627467)) (node (lf 1423172670715281436) (lf 8043645193033766928412) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1876069) (lf 9150593986731289870426) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 115455969452114) (lf 3195139) (lf 3195139))) (node (node (lf 6509830161) (lf 1116999922186387510) (lf 8560280135584721895466) (lf 6509830161)) (node (lf 1035945575865442498) (lf 1008898681950863400) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 1044940126306500620) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178809) (lf 9002812823478508863496) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7305658333200028598407) (lf 3260781) (lf 9002902897670079692812) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 864783491727163408) (lf 8560199085085080240196) (lf 102816082649227)) (node (lf 64327135158293) (lf 7896071250339426730030) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 1004423674323501094) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 119859854393360) (lf 909808495837659156) (lf 14161240211)) (node (lf 1499191) (lf 1117015860944044048) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 9298086860234290741312) (lf 14832853149) (lf 14832853149)) (node (lf 1056887) (lf 909834889686761540) (lf 1056887) (lf 1056887))) (node (node (lf 86322065875085) (lf 11544059988) (lf 1044950569250865188) (lf 86322065875085)) (node (lf 139101174472877) (lf 8855446047466539712540) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047274567) (lf 860285394489851912) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 1099005865245966440) (lf 3326221) (lf 3326221))) (node (node (lf 1315073083908046852) (lf 963877535526600768) (lf 8560181060790966075442) (lf 1315073083908046852)) (node (lf 12175256455500754599946) (lf 864786797510000686) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 1004400583371014164) (lf 16175194319) (lf 16175194319)) (node (lf 3440961) (lf 8117450172732132589576) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 666609713080860684) (lf 1335429)) (node (lf 6715398561535624495238) (lf 1117005970372755534) (lf 909835981346619448) (lf 6715398561535624495238)) (node (lf 1695823) (lf 927847087897952320) (lf 1695823) (lf 1695823)) (node (lf 7986896979) (lf 1044916484390510612) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624369291) (lf 3539321) (lf 6936723450620822208532) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 837765192095219728) (lf 9003056051943247773766) (lf 91277957943849737030778894)) (node (lf 16577650839) (lf 7084387493895012302902) (lf 16577650839) (lf 16577650839)) (node (lf 17249018089) (lf 105014769844266) (lf 17249018089) (lf 17249018089))) (node (node (lf 5838921751) (lf 963859940924637212) (lf 945849385739436068) (lf 5838921751)) (node (lf 1405158271937331240) (lf 864785696924631068) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1843421) (lf 963883575726997582) (lf 1843421) (lf 1843421)) (node (lf 2023647) (lf 1004418178912763974) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 878307492130979886) (lf 7748515307749944885286) (lf 270363)) (node (lf 96718788228421268288241696) (lf 8855220874082240544808) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751488355205487820840) (lf 1098983321566609416) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260709) (lf 7305577260705321746440) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 1044912086343516172) (lf 4630585349)) (node (lf 2751766537) (lf 1135024764781297750) (lf 1098999263142838328) (lf 2751766537)) (node (lf 1843407) (lf 138550008840276) (lf 1843407) (lf 1843407)) (node (lf 68727597867109) (lf 111063492804644) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11611119757) (lf 3539327) (lf 909808493555810324) (lf 11611119757)) (node (lf 7583834153) (lf 1116992771199516688) (lf 9003056058540317540434) (lf 7583834153)) (node (lf 121510733439131) (lf 8855401025763917086774) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 107764957872184) (lf 16846250171) (lf 16846250171))) (node (node (lf 87970997764232) (lf 864783491727163427) (lf 7248216100) (lf 87970997764232)) (node (lf 102816351084699) (lf 9150368772665060474908) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 1135026961187029076) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 1044946171204460618) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564827) (lf 1135014320159031342) (lf 93465736577066) (lf 1564827)) (node (lf 5704818693) (lf 9297996775047603634216) (lf 5704818693) (lf 5704818693)) (node (lf 7315742795) (lf 882810539720867852) (lf 7315742795) (lf 7315742795)) (node (lf 3211569) (lf 74774038741000) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 76973062160396) (lf 4764803079)) (node (lf 1400875) (lf 837755296490422288) (lf 8560235109484052758588) (lf 1400875)) (node (lf 120410953375891) (lf 8264961095818015064110) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982863588) (lf 134155384815652) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1543675923) (lf 100066497314832) (lf 8117450179329202356244) (lf 1543675923)) (node (lf 133603213598867) (lf 1008919572671741968) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605853) (lf 1080966172667183162) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067049149) (lf 882810542942093372) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1286173) (lf 1116999921246863400) (lf 1098986069003108388) (lf 1286173)) (node (lf 106115557187757) (lf 9298023790048298139676) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047258149) (lf 9298240000213807661152) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 1044956072647655516) (lf 3260675) (lf 3260675))) (node (node (lf 15100813469) (lf 927843788759089210) (lf 9003056036550084984874) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 8855401018067335692328) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517284) (lf 1098983321835044876) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326265) (lf 909801896486043656) (lf 3326265) (lf 3326265)))) (node (node (node (lf 2751602697) (lf 3441009) (lf 990868891083964428) (lf 2751602697)) (node (lf 8633913991695816810658) (lf 1008898681950502928) (lf 8560235113882099269700) (lf 8633913991695816810658)) (node (lf 64327135043605) (lf 9150449847353957941294) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 91266713640998) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190509587) (lf 131954482479120) (lf 945837292856688660) (lf 46731190509587)) (node (lf 30239992635415) (lf 1135043453861691408) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353181) (lf 1080969471202066496) (lf 16980353181) (lf 16980353181)) (node (lf 1007727) (lf 945863680263340100) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730843) (lf 123156846370912) (lf 120953527566372) (lf 121508719730843)) (node (lf 16980091037) (lf 819749701456150568) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 882810539452432392) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 134148204101727) (lf 3490065) (lf 3490065))) (node (node (lf 1315106069256880132) (lf 1080969474624847936) (lf 8560235103986494619698) (lf 1315106069256880132)) (node (lf 14698537163) (lf 1008901985586118702) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 846758100181942292) (lf 16040911055) (lf 16040911055)) (node (lf 3178821) (lf 891787500258377736) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 7305577262904345001996) (lf 1335431)) (node (lf 8486322024707295297670) (lf 119859854393428) (lf 108858899480632) (lf 8486322024707295297670)) (node (lf 12322920488879339946054) (lf 1008911881190768704) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846332147) (lf 1099000914557960212) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944059559947) (lf 3391869) (lf 9002758786880050085908) (lf 15944059559947)) (node (lf 855780147877691534) (lf 981880382318559248) (lf 945866979670638666) (lf 855780147877691534)) (node (lf 16711950551) (lf 9297996782744185028662) (lf 16711950551) (lf 16711950551)) (node (lf 8389615723) (lf 1004410480989077554) (lf 8389615723) (lf 8389615723))) (node (node (lf 1761431) (lf 1008913529384468508) (lf 891810587452260388) (lf 1761431)) (node (lf 1531963) (lf 981879287236476956) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 1135020364117213262) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 1044943978019749958) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 107214061338670) (lf 8560199068592405823526) (lf 221207)) (node (lf 140750441922720) (lf 7084369471799921393704) (lf 140750441922720) (lf 140750441922720)) (node (lf 136905372803301) (lf 666609717040283660) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211559) (lf 8559955857719852957704) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 8117315066942334484492) (lf 2483200005)) (node (lf 57727112224777) (lf 1080983770423492698) (lf 7305793462074738245692) (lf 57727112224777)) (node (lf 16107962574) (lf 1080983768879988826) (lf 16107962574) (lf 16107962574)) (node (lf 13724936103172250681444) (lf 115455096930340) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301739535) (lf 13086916643) (lf 81371108671508) (lf 5301739535)) (node (lf 1369155862459121680) (lf 102260219002896) (lf 1098999263142969436) (lf 1369155862459121680)) (node (lf 138003407855771) (lf 9298167919530025418806) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084845) (lf 122608834625592) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107144219) (lf 92364614205475) (lf 909830483788398628) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 819740899725983772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 1117024657037197396) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 1098989367538212938) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826967) (lf 927848737836482614) (lf 7453367404769078444074) (lf 1826967)) (node (lf 1630279) (lf 8043645199630836695080) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 891789698409218060) (lf 16040943819) (lf 16040943819)) (node (lf 3195187) (lf 765686707202113544) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 7305793435686459179020) (lf 10134560903)) (node (lf 10994736874783047434250) (lf 1008892084880637968) (lf 9003056046445689634876) (lf 10994736874783047434250)) (node (lf 1089988771729391762) (lf 837765193840148526) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147479) (lf 860290894061338662) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 105564055535632) (lf 7453376399873705295892) (lf 5570453523)) (node (lf 16443138197) (lf 131948912214032) (lf 16443138197) (lf 16443138197)) (node (lf 68725718556701) (lf 9298167921729048674362) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664395965) (lf 945860937725395004) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129237020685) (lf 107214598930486) (lf 108858899480612) (lf 51129237020685)) (node (lf 16980091067) (lf 1008892084881096732) (lf 16980091067) (lf 16980091067)) (node (lf 7852564549) (lf 630578720997998600) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 122610311331932) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 963877535123947578) (lf 1044932977064607794) (lf 1335331)) (node (lf 7046995977) (lf 8855446054063609479208) (lf 7046995977) (lf 7046995977)) (node (lf 7584211023) (lf 81370236092436) (lf 7584211023) (lf 7584211023)) (node (lf 3473723) (lf 74774038904840) (lf 3473723) (lf 3473723)))) (node (node (node (lf 92368171745412) (lf 3178869) (lf 747678904554389524) (lf 92368171745412)) (node (lf 103915460059277) (lf 95669054717968) (lf 990899677409542212) (lf 103915460059277)) (node (lf 1761367) (lf 963865983540953134) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 1099000915765919782) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1243039678052057092) (lf 94568940011548) (lf 9003001981259928535060) (lf 1243039678052057092)) (node (lf 93696104730988573316399126) (lf 6862945485923151052828) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778327) (lf 8855401031261475225664) (lf 778327) (lf 778327)) (node (lf 909407) (lf 1004423676336767044) (lf 909407) (lf 909407))) (node (node (lf 103914654638221) (lf 131952938975299) (lf 134148204101668) (lf 103914654638221)) (node (lf 532543) (lf 963864889532268584) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 909832137216704520) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 6936606350433440595976) (lf 3326229) (lf 3326229))) (node (node (lf 88859811120685952419553314) (lf 1116999922857476160) (lf 9003056040948131495986) (lf 88859811120685952419553314)) (node (lf 14698504331) (lf 864791195556511798) (lf 14698504331) (lf 14698504331)) (node (lf 1974385) (lf 891794096455729172) (lf 1974385) (lf 1974385)) (node (lf 3342661) (lf 8560199052099731406856) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p39587 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2e1c5830a861b0e2c186445b8762116a1a1c38906850cf61c4833c86770e2419d421d83d2087210cc1e90431087e0f4821e84f707ac13d52d981224b62231c3b108c511761d8845c842f07a410b43d5875a0f5224ec50709390c161c5830486130e2c18442d983da0b6213ec1eb04f90f5e1d683d687a70eb41e943cf875a0f3a1e8c3ad07a111861d8846087330e1c1cc44c98a0a1322262c5050989130e28284c2898f141426353ed875a4fb29ccc3b127314dfe0f5937e86e307541b8531587164c529ffc06504350a8e10b821d0b020a8a3bec84f0efa03fa41ec85b10791f2e44887caa7f34fe432153fd8be2183a9fdc14703154fe63fe8884a33b42648ce53f783aa0e729fac1d907394fce9b28884a7e301949f4821aa7df16142be8698853b1c7c14e81c2a7db01b42c383d6a7d707b435786a905b14fa606380c300594f9e29f802104354f961c5866d023a0c228cbc4fb0e6a144284dc6ad09e21b9222fc3b108bd426684c909b08ee465a84cc46f08d642629f1c1c9068e4f8609e8166a7bf11bc93a53dd88ee11bc93b53d98e5a13fc9ea8443107e210445688a110a220dc9ec8510a7b704f427f93d5088620fc42088ad11421e0441b816727b3066424453d790ba059c3c4c7f50f114f560a086a7088612ba9e9c6af067909c6138833ca7a34e2c8a7908508d2454228ac4fb0a290ef602483bca79f141c28184a6a79b15f42d653cb8bda17ac2a653c98716047418253c7828600b29e2c1cb09b64f0e27d872d0a224f0634093bf90aa223e448888ea77b13ec0e584db0a214eee67b8cff0886341a9dcc57d0b514ace87f928108da4aca9dbc7050e1a1b8222fc62d08bd4ebe9d78922a7574eac59253b5828a02ac0c551a18e721b8a8ced09f234211b48ce53b39c3e3d542368f0e88bf03c422f53b189aa136c6a753af93fe0d1c4f253ad875e171c2a653ab98460d1c609433f87120cfa9d4c1a9036604da9d3c5b9010614bc12f88650f5b1fa43d653a5836206fc09b53a3a72a4e860e981b3031d4e7e0738460a73b4e5c9cdc06104394e66282850708b54e5e2c285810e3d0b160f382c4a72b074c09b5393856631da9c8cb6319b20d1c67c538f8762039c22f525588da49529c6c6af067d4e2e9c4908b08ca42329c4c47308da45b20cac73903294e1e1d8845e8ec7213c3b15385823a0c2a9c1c3ad0af60f4a9c0c1e90afa08621cdc38703b20dac1cd434187120d029bfc5c7013209ea152c38d05494df61c381d50731096e0f2808304b54dee2dc85bd24e14de615093778bf217d42a6537583ca020c130439f8e8e0e7a9b9d2f10ec94dc639286cea6df00f49b5536d83ca0224130536b8ab60ee23fec84f0ff94da606d803f08de4c2c9b3d30501fd4d96427877c8eff1fa43bf5363a00a403c2358feea6c34d8423a846920114d86802846f201d4d7e29d853d0d754d7629985350d754b762c392dca6b71cf437353598e8e07741ce437186e21cf41ce53578e520e5a289c4fb0e62144a9aac55926a700d499852ef8ab24bba9a8d2f10f214d3e9a087370e3d4d36044825e8f7b22643de534b855a0adc54c5349a69215842ae9286a69345542ac9156a68f03c423142fb87060bea3d7c8ad0f5d4d1627d851302ca4d0e429878391421e0a9a0c6ab0d52153210dc1e904354b760f492dca67f0e1c1cf533d827e12c299dc7f110b3216c42c53398096038401653378d4e0504193533587121adc0cac5eb0e3d064e0c981a903294c8e29793230bad07d62ab81f4a6671e4c3b0c89b0ec14cc60f081f6a65f1abc38f532d8e721b82995c5d5265321b43ca53278d8a175a992c5370a620f4a991c8691132217a3aac7550f294c8636284750c894c7e0f0803b03ed4c762db85d2a63716e42e953198f3a21a298bc7f910db222443647598eb2220c32253158cee049c1844815902a22643fb47558eaa21b4989c6050ba54c4640a88990f2104a6097812903854c3e2af804108ee0ee2986c46f01b60402985c56103ed4c260e581a70a221e2c4568850a60f0404982c7970ef721d43bd5303902a22643b2468b8d161a4438f530182be02a297fc1ad03560a9438a830aa5fb17c415252fb8d0e1f24456888aa5f3023c05c52f78b4e176634786970e3d17562ec85210ba94bd62db85d681c3038c07081c2a5e7159c8bd52e9871a0a8a375c5090bf610d2374c6e90e061baa3d1c11d026d1d7e3af87a29013213c40447a5a5d21e92400c89910291d363a68800a22b16e42db9114a5e322643d24005800a00042dc825ea5df1b1c2eb51bf823e070a3ebc75f0fad219e2dc85b7237d20be3ac882e8ea31d4443347c38eb21f0a401c75110051e7e3cf889b0f7d1d763ae87aaa5db175c975c81525d32264434481d91361e7a14fc38d053d1d763ae881ca5cf1e7c44d87a68f3b22643ce52e587560ef23d4c7c111121ea2971c8570eeb21ec3ba52e1824a048401652df82360464016439d870e0e7296ec06d04394b6e3ec88ad11394b660f4829904e94b5e0f480210a7e087a96ac47108ca48c20f9c1e103e54b4e96589f911c64b461598996a5974b2c4d682af11ed4b3e15892cd85762a5a965c2b105762352964c06500d2070a963c2b105762a92962d2c5258e00c401a9016a58f4b147c7803b1ef14b160198039007e3dea961c1d1072d) (ReplayFast.packedGroup 6 0x1c05354d9816e062aa6bc7d9266d535615c8b86a7ab4f4c9ea86cea9a74fa415254d187620ebc26154cf81960a92a66c147031d532e33282faa9930ffc0a884c6a98f515441148298f1620a2a62c1170cca4d32a61c14d0385530699f87050e0e52baa5fd43b02d11ec63ed87b0a87b04f4351943d02d152f602592f8a977012c05c54b984ca4ba2a5bc3810fb21d6c193810f05820c22a5ac13f095d52ce10282a1053e1c54a5654b1880a1322a57c205054a52b60dd830aa9574d943d554a98b0e01b41ea546786ae519aa53c263280b032ca0254a58ede1ffaa51c00f0f5552862fd843ea93f011c9b5802ca93b4f549e9549b8b060f52a12c6ad284906460a484eb032152660a9833ea87f09e413a85c7287d0b5613482d4a92f20e442a54959082214aa49c7870fe1519ea208263073a06a40d69466a92320d44288514a91f047c24e42d585aa00b2a46c85927a51f0e3e18756a8c704f4a31548b8286051401654638696518aa44c7050e1a1b9aa43c76f10e55216337871ea90717a421146278c4e1c7aa40c745073951fe3f888590a2951f601e80a6a8f7171413e54798d5a13a43735477827a0d1c0b4547590aa51ce40783e2a8e3071c9a5946f8696179aa36c72727a551ae39e93f4a883098c3818707068206d4a20546989e61b9aa33d44128cb1c3c1a054638d460ca2a30c56925c946fe28391bea8bf220c3f6545d8b164ff2a2dc81110ad516608481050059515e4138864a8ab20e4245541d81760684a0e5453853e0a942fa827aa8a31e6c3ff544f837604daa26c2670b91512e970830aa893030421254478d721322a22c3c10cc7199408b848a8bcf1a8c09e838109ba1c9c0e584fb10a2214c3ec878311060ca4193816702d21b44367933d010616e430a80d90ba621a497887bd10be097c16286630bce2182a21c11d0611510613192e8a87f054c263543d8da250ee3c488a8a87305043538328a86f0504258543584fa0a12a19c257050950c6030821aa85f15f410d542d8292131aa15c5df084550a635084b0a84f204c453542587ee131aa11c55d263e508699485d6a833072ca0c541f82a61ae4263541d8652095c974541b87ce1052a0cd403282f4d0c0b454158aca16b2a09c6ad098d50462ef940f87821092a06c3c107c5502e9b5807ea81304fc3508443095d501e2f892e8a80b17ec97453f18ace15ec2d653db905e1fea9ecc6a1095d4f56441885283bb0e1c0ee53a78ffa1e329cec7ad0f1d4e164308850a6f31d6c428536b80ba017c0e15369801e1e329abc1d9267d4d360d3886490f71a8443d534b8e4e13749e953458be20a8299ec6cf0ab21b4214ec38d05394c9e26a93daa64307949d3530989f64c22151c1e905454c2e32f93d8a6030e2c9c252ff871a4de2961c1e9273922de0e59344916b07a49f845118e5a1442459c039260122c62ac9320915b156499348a189fa4f52138c38d04e106563558194913f0ae49a5489b86fe4d5a44cc1e126d122461d1936a911316f49a6487b89fa4cf242dc1af25fd213e01f930a83eb07840fa4843808a01fa161c1e7058507be0f081ee84bb079412e426183ca098212fc1e504bd0fd61d383f485fb0e0c17e420383c6080a0ffc1e303fd08060f1820083fb078c0fe43f1874e0fc217fc38305fd0be61c182f8864b0e041924297870a0a5a0f8c1e103e10b1e0f382c68feb0dfc961439786fe0e5a1dcc3a30771113e1d4844e87930e941e4444b8752112a229c3a908a511361d4844c896313f425844238a02108a256c4fd09591e2e3fa878a8fe71fd43f947e38fea1f8a3e6c7f50f99069e42d81a68f0f216c3c3482790b6209a409c85b10851dde42d87768fd3216c40947e78fd21f9a3ddc7e90f751e6e3f4879a8edf1fa43b747c78fd21f1a007c84f001d212e427884a8edb213c3b64831909e20c243cc87b10f1209643d8824902321ec40847b390f61eca419c891106520e64488838901f224440748839142227a420c8a110811f6e45087da90c322b4430475b915a1d6a41fc8ad107d20d64568834904322b441047d9915a1f623e4c8ad0f9121d643a8882909321d442447e590ea1f923e9c8750fa5211e44488469033222440c47b991121ee23b4c8890ed11f4644d87d08f6f226c3db485f9132217a3a5c8990e9520ae44c882a8e0322cc38048af916e1c02455c8af0e01219645a870090c722c4380486191561c02297c8610a5d217e42f852e8f1f2194297478d90c614ba0d3c78d034d1e2e3c781a68eb71e2c0d3400f8eb6003a3abc757001d1d4e3a9800e8e9f1d3c007474b8e96003a0fbc1e10ab207da195c38106550c8e1c08322864f0e04193432987020ca2257c4fd095d121627f8484891313fc244448789fe121a245c4ff091510862808420883f140420f44258a0210921f7c3a707dd0fce1d383f287db0e9c1f64451875211429e9c4fb0a21143627d850c8a1f13ec287519783a2465a1dec38927a50e7e1d583bc83bb07741cf539b83d24e6a9d6c1eb27594e361c4938ca73f0ec49cf5403839e144a9b6c5bd26d94d1e3169346a61f0e8c987531f8aba4c7a992c06326494cde1c09336a5fb0e3497e54018ace4b92150c38d05410a9e1c682a6886b142421a427583d609d213cc1eb04f109de0f58276898314142604401875e1002183c38b060d)) (q (ReplayFast.packedGroup 6 0x569c6b555b3808600dc6b24f2787b63c9aad8c54304f956be6d48e86ab5b1a542d355ab81b656a61c4838b2aee0b643118f50ab0b0b8c17485650dbe5612ad3c38d270209247108e312b4b0f6c6b255a381b2036c71295771c79568604180852b3f3a1c7308eeeab3b01e41ed80d11b79566e2ff85d29b530e241c5838d04ee36a413a559996ea0abc5bd559785da0b94acac3890716564e07282d8ab230aec1598c6c99670c3c65955879b2e19fc6b84e6b9cd616e47308e8aaae309f41415569811e09f273ac083014539ae71083d91e2139a62db80430eaa4cc2733c53b043d39861c4838d1cbf171c04c827c9cbb00d40fa48b1aa9622c272cc79103e138861c5838d1bc7161c036821e9b5314ec00d821e9ad7388473a855d2ad2397c9768e5d1cc23884ac3803b1b5239d4ab481b72ae21c4c20484c71cce00d46b580011cd639646f183f3095639a49cf8535073d561e73a8e5d1cc23884ac38da90812399c72f958f8aba4cc499492f49cbf55c47358e591bc61b1472f5587aad238842ae95711cd639646f1931f0f2a21b42eb88ad1cbf1b2c72f5355810a53bc0534e5daae239ac72c8de326aa561c2388e5cab0f3884ac0c0430ac639ee1dc87ff0f364cc272fce5f05c239eaab8d3551c42103420884051cc239d46d48e670ac6010cab4931f010a1e643ca876d10da028c15d85d2aacb06f438c86210d2a12742534e5d9cf60b84ab88e5c9cb70214abf4e599cb6396473d847508ee56047354e599cb603d40de81af1cb239ac2398e610ad20e7c09b4e71891a399603183d49cb355943c888011cb603d41c4838d081a39842368e690c4255dc17186df2b0e39c41ec8e65091a116c9c384a90966008c00e8e6707aa14ec13e8e592b1b02242de83f2ab1702140534e5b9cb6388401f93672acb388401f9565266156263fe83b8aaff1e643b680a6a6ab397471093551ce208f438e870b070e55fcac4860f178556263028e74aaff09349aace2126aa55962ae8e74a6ab4d54ab28e21007e4cc43ca886d1cea55a42eb55659c424d5401f93310f324d9472d86bd01fe4d54abf8e7b2b0e39842b292e5009a5592ac3c56508da39a4ac2c6952b07188432b5565a6aa159434a86570c4239a42368e61073e5592abfce2126aa00fc998879926ca396cac18e6b08ea55faac1ce2126aa00fc99887990ffa4c3cac0c40d1cc1396e06d80d91cd255dc72d557f9c4255f601f80feaaef0e241c5957581e218b416c53559c42378c9aa82e11cba39ec2b08e752ad208d40f8879510da175c6f1935505c239ecabb8da91cea1b14aba55779bc602740999564aadf0274a1955659cba092cab75375809e50029aad3751cb60e241c580e505b218b473486111c420b7c73d85611cbe39d436393550f2e21d4322846b2ac94d5673a8e211cf64d540998d6aaad316e4ab48e58aa9321b42e853759c4239d42ae8e5f1cba08d40f887910f2a4bc443693752a920a0cab485d70d9655d62088e6aa6eb39d472f8e2107120e341c38da9051600ec9ba8bef181a3964abb9569056655d2abdc1ef2af3558c05155779c42157498f95690f321e543b6886d01520d2c2eb55759c424c7c3ca886d2ae715742e9554987120e1c60687c52a9155c61c88e5eaabb06f40d781368f8b0e241c6955c8efb185406c877d06224fca3bec2c50efa1f129f9c0ff27e6190aab7cda9070e35ac068824114dd55b62a89312aad7020c053556987120e342d985b704fa0264733556787220c729bac3210b724dd2ab2d5431cc1558e3b48794aac3013ca30555f800e01e2aaec08f04e955663c987510f2a21b42ab86052ab1556e30281f10f2a1e4c43687512ab3174c2938596aaaf00fcaaac0ff260a07caaa1c567037a06bcaa155538266092aaa8c48d271d553e246954d8af60f52aa5c8750f2d55261908e58aa8f013c97255458ad20e7aaa1d2e52a82013c09b55418ace0e7aa9fc621273d54f61c5838d2a77018410b553987021a8c43054d9835a06d4a6c44598a7a0f4c22c553783d607a4150445988b21272a9ac74526ad54ce39f85a50c1d189e31586268da31a8c368553185a603cc31082e8a97300b49f494b8aa5f00fc0f7552da5d20a9413382090a9954ae32f8680aa5330341a2952788220a2aa41c0c12905537e38287150c1d20ee0e780bf29be1452378c0bf107620d44128851084a1bc4a8b552583b20e62a91c1530d7213129eac72727a9548609e951f8d460c9aa8ec4f30e760d8c373551b8e4e133c9e955198e6a545a0acc1c710a2215c3ad877502b2034aa8bc1cf0a295456332811705f9544e1a58c10aa2313740b4550f8fb622aaa86c4dd17a950f61a5943caa17542c12282372269542e7ee82391f4d5426970802d05960c2299cc08f03d64ce2a83d2df026d541626b84d51a79505ea0b93d2aa071bdc30455018b1e326aa7fc2c105fd2c7e58f8c4309a22c9a58fc4cf09ba2c7aa7ec127093953ee32f8682a9f3050c0c554f781de03ac0e154f58b260f8a66ec6a30d423372a79c745267d53c61b4937ca9df135c1f954ed828e0d740c554eb8712051c0e154e9828e0d02a65c11729951fb63ed87ec8b631a9ca1b45af8b5e14c42d854e7818e084415254e5808a02e2a67c5fb299d0c3614f81bb0619538e2e2827aa9c3048418254df884653764128856a9b7) (q (ReplayFast.packedGroup 6 0x3ba26c9c0431b2e360e6c981f286a3565430882c106a2360c3214d97869e08941138d709b1f19ec16d95950a6a184429e82df2aee363c1a781f907123d247b78ee304a211ac3228d9706922eba6c7c34f03f2363a6e9c1f90495365e1c38bba9b1f092c2d64d83aaee0b041a8846b1d853586abb834f0452363c0218d6105be565430881f50f2e21d409983df1b06365cac3846b0c8535866c7834f0b1655dc0fc83890716374c7048d9d1c6211ac70e862305b2005400e83df1c423582718ce3107be3582718c34f0b1607e41c4838b008a38c470e862305b200747104e31aaee38243098043069e08a40fa879710ea190c33f8df09ba7363c021834f045207d43cc87fd261e010c1a7822903ea55dc6e995a9002a007471883df1b0538c62c5834f03f23886126807e9ba71e643fe8dcf88da0ee26c9d5890f31363e1a7822903e21e4c3a88f050c0a0d3c2b882290b1607e438e870b070e165c6c78f0b05ba3b5c75b860f049a0e445e14d8f8cfe3ada456c5b9115935fe04284ab07e535ae29e821e9abb008c16c475583e2185e99485d286fb155c3aa81f0869f0df420786171c620d3c2ab8d6b1c4235746c781f31afe1e54436956d0b7216dc7458e611e21363e1a782391c6135fe1a78d5d0c2e38c42ab81f30f2a21b4ab686052ab216e42db85d50cf656841ee86bd06fa35ac1c5838d080610346bf8f2f00c21b1410f8f3d1b1314c429e86569aff1e5443687990eda1e44400837d081a100c30b8e31069e155c6c48d7f25ea16dc9aa4d5d9ba60df430b8e31069e155c11c81f30f321db4201840d1e723d6c04280a3014e03440af8d93026638621bec6171c620d3c2ab93311c620d3c2ab8d6b1c421e54436837d07b23c8cab68e691cd50df63ca886d06f91f3611c81f28c2f35ac1a78e310aae1f34a9e82210c2e07c23e6ce31006a00ec021834f2b36357230bce310076010c1a7879510da0df420795a71ba50df6718834f0aae3c1498985b90b6e567a1a7ce31069e0df479a804300763c042078dce86fb35ac1c5838d1b1e018410f856d1c620d3c7b4855d03c255cc7108f1f074a54f411081f10f22217c3ca886d0bae1a742e986030c0e14f429d8ecb1ab606f41c4837d0e320e1c756957705b212747a480230c26185c13e8f6f115e0b743e682831dc60e4460d8bff022e0bfa79ac34f1ad60e2c1c68d8f00c2087c2b68e311ed215740f095731c423c7c1d2953d044207c43c8885f0c2a3dbc3ca886d0bae1af43cc87fd0eda14f4298839f0cae3c041dc95af1b9e3cd473084051d2a3d5c26f956a9e6b0d3c6b5838b071a363c030821f0a6215b47188f690aba0784ab98e211e3e0e94a9e822103e21e4442f86151ede1e5443685d70d7a14f430d86572b5e373c2e9839f0c06181c34e837d1ab6186443288130f321db44008f35082a02141f984cb296a029aad7c34f1ad61c74385860f1c42070420384351e33129421f4d8f869e363c78c840f069e56bc7b4557981a255e40f955af869e373c7188d8f006a1574ab995af1e6a0214ada87910f321e54400876d10da0fcc05385d709ae3d5c2068f199e323c02adad31f1c6156be1a78e311b9e15746c780351cc23a54ad795b3846e07caad7c0830f321db4acec0d1014555ce2dc85b71d2a398479a4e319ad656741c5838d00c2087c71895731b4600f47158531073d569eab685b90b6e5682acdcd6b1c42103cacd559d869e35ac710959cab4b102c71b4e319c6255ceab9840f1c5556866d68e611b8138c61a7871d0e160e341c38e491b4639342a88e311c4616e4142860f0c0a2fe461085d3055e56844384e31869e392430295731c560d3c7248d6b1c4238c47308e370b6e103472080850aa2174c438876d014e057c1ee8ddd02663592ad0c76d1ce956767248e3107ba3592acdcd7707ba3baaab9c34f1ad6388472483d91c613c661a78d6b1c420f7c1ed8f1e9da718849c347e58aca4b921a7c38b1ad60e349c08249037a06bc09b838b1ad60e349c082210492388438e81c1069e1f942b08ed31e3235dcad981f30f321e543fe886d077211c46c484050a2e364c21a8d7f087e55962db959a9e330d3c3f28561071635ac1c69381044200d40f987e5006a3b4c1a785611ad60e2c1c6857d043e014c9c082211c421e643b187fd2aca0f6c1dc84711e321044ace55658f2a21b43cc876d006a1584ab28db701a256840515565880e10447828eef1df63c9e36292f49da70e2c6b5838d0afa087c00894008fcb35ac1c5838d0afa087c00893810492388471895a5280238aa1a7c38b1ad60e342be821f002250041a743519da60b7c74c434f9e4e35ac1c5838d0afa087c00d9381044209247158d771d6e3c2c01a82df1d3607bc3cc87970f2a1db43f2886d05c23b5c1c8834f2ae60a2c1a89564aae70e241c38da9181a0c847434351aae60d442088f050d963beaab9c389071a0c841a58e8704fa16cc782855d0bad55961c4838d070e2d14595832114b23a1c159827d0b6655cc782434f9ad6055cab2834f1b6e0c8405b95aeaacb0344ad080a49e4f0e2c6b5838d2702092471095651e4e365aab2d5a70ac60e2c6b5838d27020924ad982210afa388496b81e90aca56d40f9879510da1a542d385ff087a174cab285b30a9956d61c58d6b071a4e041248e211b260f6c79155a78716) (ReplayFast.packedGroup 6 0xb143cf81fe837b1e743de81bc87eb058474d834f05e23ada12cc7bf1d0d07f659d818502c20d3c021856303fa36bc6ce80d904b236b46d982f1044a07cc3c8879d0f7a0b1429486110c36080c6e2805300b636f41c4838d091a0f549c3853b004609f212cc2591b660d3c1c5838d05e20a3c62a425981b2158c021846d08e611dc6e28dc91bae18846d9834f05e208940f987910f3a1ef440082c5058614ac29481ff04060964029805b1b7a12341e8845b082e12a425983f51b8107f61a781f90e3a1c2c1c68ddd2b0207f46f68e8108da11cc7538ea91d32561475882251d5a183c71241fdab02158c021834f1bd2383c0fe847308e2119470a8e1d1c12159431086950cae1af46f88e19044a16e4713d42103e507f6ac08de91c1e0d3c1c5838d03fa11b423b8e271ec63d5c7a185650c421a5432b83751d8e0bc41478bea9c4f37a42b180431d1607cc3c887bd05d20d3c0fc838b071a1b7c1478e271d9609341788b8a9c4f11dc23680d9069e1594ac28efb1d86195c1788611058907f62b18043069e4cc46f88e190f220bc411285b9051e4bc43ce81fd04bd383e1a782290ac6010c0f987910f3a0d3c2b88e0f0e3a1c2c2c5860f069e07e41c68ecf1c4b09341478605172d383e1a782f1051e07fa6f4cddd069e07e438e870b071637a423684731d1e3a44ac28e831d2a3a5c307824d05e208943028ba69bbb09fc3e24785911e1e126b2c0df1ac9368e2b180432661363e0218e7a9acb186c2284c9d851e222259dc16105c5221e178831a9103528c9b6487f8fe6225a3e3c87510dd1f0616387c70f1d1efe147834e88170d3460a418582c238ac0c28e268633157c02083190ffe0ee218cc0d910fd08c66ee84771ca506166d1840b0462061471e846d08d637741708e52830b08c40c28e25069e0bc40fc838907160e341c383191bba11cc72081892b0a0dec724827f1c1d0c661a781f907120e2c1c6838703060dec13f8e2304560a3c099824b171508c63e08e25069e0bc41c4838b070e38a417182311c7a0ec407383191102388a18cc04b069e07e41c5838703d6023c016822b07222e7c03d824a84630d3c178861b01be0b143df87d104560e4418c41858f8238941a782f107120e2c1c382311c520b8c17288870ca238f464e8ca908ca0d1c72081851685221e71282e31dbe0b92118c6bd04620b843288e6a84631f04712834f05e2394c174855f0c2a18fc44387d702660c6c1188d648f8319ec7358e25069e0bc43e08e5308e2104472047c19c9a3b7c71e861b01be11941628e410f8206144368ee305c238a459d83211c46363c64fc5330a86195a59dc38907160e1c64b8c9f069a2cea771c55b0d7a3b8c7118ef58b72175a771c55b1b1e16cc2eb4edf9c9a1c4c38581b701ce188423084111c82131c7308e231dbe0b843734edf87120e2c1708e290d960c8464f4e6b9bba11b423b84731c7a394c7208e6b0dbe0b8a735c6211c4a0d3c17881f907160e3432b95850a6639246c78e0f8466388c126828f171522061908391192d102e712834f05e20e2c1c6838718aa2abc1578ca086a315ec73841bd83fe14a41624161aaee0d442058e2b1b4638f40de8e5305be0b746ee8e271c523b8c23681611c46389c1a7838d070e0a3c1c88c6c82c301041c483871b1e39342d9839107721ffc3fc877f10da04042eb8161069654a472041bd86a238ac2058da3037a56546ee804107120e2c16c80d52aee38f42358d6090ff1dfc07f41bd9c9a150c6c78e232aee38f42358613069e16e40de800b2b46377416d8e290d8e191443f92f1051e097a0dec5431b1e388c2dc95771c7a11ac30981bd1bba0b6c71486c70c8a220443692ee837b55dc71e846b0c263b7c44286450d7a03d42a182d30a9207b40de8389035e0e1c36386c51c5239040c4837b015e383c02281369c1f0d3c6c78e23051e01041d181e3005a014cad28089294622226cbc79d0401358607f877b0ff64c3a205c3511c56156c726435186a2158c2ae8f0486a355dc1a78d6106a2102c0218d971b8a367406d846d1cd636ca6cbce0f1b2e55dc7a4846d01b6010c1a78e6b1d95365e77a8043069e3c449878d970ffd3c4602195771df60ee43ff879b00863a2c0f94efb88da1a547a84ef5808655dc1a78ef508da11dc7a885650c46195c76186bd044a07cc7a6879510da175c2d985b91b1e3a3a77ace8b1b07010c6c14ee987724c5c2e94e0f9be20d3c112804303e61e643fe95771c120ee423284111c1d07f600381fc9dc70354ad54edf8ffa4c3a745c223069d102e1a88d611e0236dc2058df89cd70894aaa4e2180aa01e2205c03f069e088c71081f30f2a21b42058e8704fe363c76b8f050b6639a62eb86cb08223bea205c34f044600fcabb8ef51c4207cc3cb88750f324d943c8882b25e2036c0f18257051e22247778e6908de184c986864508a2135c2058efa9cd33c2c718c2dd050538861a7822307160e341c387c51d0e0a3c53f8b7517de2fac15d8bf90b4a2fec1888eb686a33584aca854305b60d446db8eb71b1e3a1c76b8e211b1e0a0a710c34f071a0e1c147839117dd0d461a7804306a2221c6cbc79b1b27088c0f9435182660d426c7c389071a55a21a8c04305b60b7cabb8d9703e6363c3cb87d306a2364c710846b2ace3b7a710c0431b2e07cc3cb87d32ace)))) (q (q (ReplayFast.packedGroup 6 0x181c38393f50d861b2c363917522fa1034208840522a640dc8b3803d189e09343298c2322360acc542511b9c96391c2ed8bef040a2ffc816c6611e69313eb018b7b1b8a08ac1568765221a4bc4af595d52235302e38393f50e1e1c548a291290aca1b8c8169147184a168c1588c4f17fa0c44605913f840a4c02816c567227615948a4870727ea14d481685a325860aecb06502da2921b148a185cb0e0e4fd4b0182ed08221014816913f007a02146e287650ede20043ff83f326de12a4235939f228158563b68dc4ac270ae4529561190b21432054c3db22c102963308686800302a400080a4a74f4e9c987560f80c64e0ab06ca910c722a22b05d603150a0adc533560385720aec5bd55e9a77e1452a89c147067d451e5c482b915251b26977870f0e0e451ca8986e327ea45ec89b83910d92168c8bf8c252587308c31c8c188d934bbc8a39513226e45fc1c8870727ea1c3c371871b0e2a30846128b7b0d920bb41728241055a08ac8bb8fb717de443c96182c9060230341a58b1702fa05cc14e55138aca45eaa74c85710f21822977d2ef0c0a1c1c9fa858b1842580cb0591292c1a095412680610a621c3c38386552bd23134a89821f069a0a6ca748b22ac1b1c1c9fa8c212c1644a42c5870f0e362e14117950b220e4b0caf4c5330e0e1954a8982c92bd1582e2c58243170a09343298c4b2c130c4460382052c0f2a3cb02c2af17f1580e302870727ea30842c5870f0e2a1b8c34c8c4d1896580c1c886c72271580e8a4867f2251580690983df1fbd4bbe38393f50b16451c89b824307222dec12a95f522be4bbc2b495ff87b24552977d1370b161c1c38a917f0d324bbaafec29b0bf957ee03183d2abf317ecae155f7885a570aafac42d264957ae29985312bd557ce080800b014d57c615a8c20abdf21844458682aa273134608951306924fdc61055ed8d8e3132af5c29b0436006c13c55e98e1e0cf419f829b012a09e2af3ca5315060d2c54955e58e1e1c1c6d755139646544c626559f828603ca3aac55d0ea937c601d8df09c1f3a9c70754b9aa6e52e2a96d3772a595566266959e8c7b156431e4e538e46394aa9ec2392ab154460e59510a58754f496155b5839656d2ad0c4d12b41578e01d81f2abc300fc0f94e2587123892aefc03d077157762ad92f4aa0b1344a82540989aa5022288c4fb0a21576e12495d2ab7f0494adf4b3b80862ceaa90c34b2a415476357951c8323075c0c855d983964d2aa12c4ed284909c635b8270a6df0e8c9b7488983ca2222427c1e1109d1fd639a87f487371cf41cd492792ce0aa44934d8f8ac611cc6c755d7aa1608d41218fb4abab020c2dc825ea6ab15540219354aba7159434a93ccaba315dc2bc871eab9f07843a5879103dd221e112888685f7198417d4e8384c63a0aae6c08f01164ba2ae5d3d329ba1092ae4c53f0a6e169aae3c06b07a157160d981ab0319116600e812308b1570e2bf83d2ab83019c0e155bf84160c2aadec0710482542aaddc0bf084156e6238847721f556de93392690d8a498aadac4d127a556be2f9854cab5702fc2ef8424ab53188c32b4f519b7a16dc20b8f510ba5569e047827aab4b1c1c38786e0a9871414a6155a38e824d5aad0c13f2b11567e45094950a1d566e0e58166ab2b073ca8d5589839605a2a3bc1c928ed561e39694faab0b1854162557d8306023c13f94baaaef0d140c55307807e4c1c0f94e8b81b6555a6fcce8b16bd35fe2558df91afd20264048798aae7008c200556787a2555600892e4a60b4c14abe554b8b16183aa94d33129fb1e649b280f8a96b060ca5d54a5aa9607caa51c46b1e2d4d5611e81f2a68f141c28483ce9cbb08fc72e4c9d83ca32726f7ce0d1d2a37ba6a9cd5316e518f6362863c9aa7354c2688d56a65f1e6c3e6c03b0aae1f32989cccf05663172977c67f18454bb61dc94a5014d3da64008dbc9eaf055c35e84f89ea317fc21f4f118a0e14147884f4d802a4b92414c82908453d2673793ed1e3935962558d649e73027420a4f358d02223c4314f2fa77e1a1a791c81511213c7e2db882d105e20643fd83f300022242788c45d2732005429a92e49df7141c2848e8e88c7150c2314b658a0614145b28d3709a234f2774c5050a12358604c85c70801120e36f84f8890301046b0441b8906120420d841926993b8e00d80b89dbf141c2828e949d9f0c2418582cd041a1532761cec30a06142421f4ec7821613e2761c71b0e12183a3b4c7690ea53ac614782009d53141c2828e989d4f18849cc4e9981ce117274ac3b1268d3a3e03183d09d172d945aec4cf16b93a0e35c815306813a062db8e7b8ab63ba2735c1e90499394e27d84d90c7214449df86829c7b0d7c9c64e258e724cba707d4f7270d382602d82009bf314ac228476b82021dec3b54df1a60e4c7a07dc77f01f537b63cd931e9bd31ab42604dd7850a0a2c1ad827c9b93105c6de4dc5810a028a6e0c149099136f6042881d8b6e0fc23a7c203103a1d3a6d9c70d0e0a36be32a86e29b5b19dca7e4d9d810a16dc97683f0967700ec01a8f80867709a40a7833a8f43080415f87b90f411efe9ed83b88a53010c1fac563077107fe397839710fe1a0a0fec18502c20d3c59d81fd1d3636dc6fc8ddd007e036474383f503fe0a3c0de41ff869e089475b41bd837a1e440f985230a3e) (q (ReplayFast.packedGroup 6 0x21c125425d9f8a38847e04087857659ac88d82052cc2198425096651836208c08b83c128a9003697885011112097c12e800d010e0e043518423104a1c0432d865d10bd388631c8890832f09542c5911b0bf6176c2d1960d0e56182443e88270a9e08842b38b3b03e61e643fe87630f224bc42b2966b0a6210fc84395eb2cd259bc0cb919b1c423fc4b389014a337466c8d496718c720ee2b37c5db017e108c1f3966d8a2e1052b34c58b0e56182443e88272cd6446c1468257111259a421180bb053d4d46af193512ba959ae60b82bb150d59a688d8221040a59842509665150a39d41889056accb0aec60b96651835107e1f3841ea02300ec0f9879125e239d406890111fee0f644448ff108064002b33d07b1f160f748364c39acaa30e22ebc72d29fd00162dc80050bad59961e095aaa52b404494183db25295526aa48794ac3716e42e9800590d221cc978879b000a07ca961c6392bd5065e14d8196987302742ed92c300e230e46108a8f055e07345fc85fb185602fc06987710eea208442b8425078230ec2509519188930e696180712cae14dc29a870f0e361c1c38a911b0bf601ec89f9661087e103c208840703b6128409984a5025a5834b0d872b0b1e1984b32829d098e093422d8565210e57ac31c86812566225426987e9187250346135665808a02349e394e4a9ff073c28a92e3a5c6034a704c5751c114bee2b282eca587595ca7f8c21151e0abc0e68bf904aa092c2c585a303f208146258c070e5e198418892c3188a128461d92fb2a2953feb2b911b0bf610fc12a824b0b1615942d18205210e5834b3095eb0e5619840ed961b0c721a0444587c903f21c3c38d87070e2a53fcb31812b011a0a72a7fc13705d2043ca7f5663821652eab30cbff05762a02b2fc7b70f2607cab2ec1c9069a226a988c2011cb31e7472c4e75807639d4ab181f2832f58cc7e191c107b6471a0b6d31107e505ae0b5819702d9596e1ec906cacb31374aec934302d9595eaf896558e0e4d5ab09c4772b01582eb098af896eb2dd45c28a8f05562fe2af8d60b170a57c4547565387a6031c14f55f9ac4201b4afc565186aa09eab27cd3f19ee0c44658564d865a0ba2b25cbc306222e9ab24c24304564432b23cf7d20aa0f7c826564580d20872b21d6431fba08bc7dd5643848a08b48c94fa5848208ac7d25641a2563e9c1ef9134ac03580491c563f8e5a4b0ab1cc4ed0dc158960a98342ac4301b410d561f9f4a08bc7da560981865892809c6611ca53fe67fc901307b23fca979c06b092a0f52843c70f0e0e5882364d0d92b72440a2f3c6c925e61c1c2f3961c8d4b0b742b545e7a10e179c1a287152c5e312c39786a50b1609249808a8f180e073418886612baf0e5c3f7888f0d0d1a961a285e7210e58bc625872f06fe01c44bd897f0a9e176c1268a8f055e07345fc85fb040a30ac60385010622198489b9135072e1fc43f58777104e1a9443050878e0e4d5c5c285e70e0e30841548bf90bf6421c625961f18962e142d785952269421e29a950b0aca159c615960f0946421c61d550b8e0e1c5432986988bcf25ec4bf83450a62542c12a824b0b46159c62595d72c1230840ee835506d60da46228a8f18223134591872d0bce545aaebd6332c61542e383961d170a1c1caeb8c4b2c3e16bca8555d785522fe42fd95bd0aca159c61585350a62128c61d83cf210f30cc1e0914b210e4582aded5bd2bad3b8e0088ee2ac6f132c3705631a25658c47d355ffa2f657fc8af4b7596ea0ab415c8a7ea5cf4b9c1004b7594ce0acc5ba5633885a01b41e954738fde1f2ca8a52f38e0e4d5c36487152c1658bc979858b2c6658dc124960d223617ecb1c8071182e10fc5429473078258ee2508c1aa8e756aca398822ac730aec1889301150158de364960b25e658cc88d824b0ace15942fd8205040e4e0cb1c9636815302a47dc5639ac7258ec60b963d8782306c250843eac7314d48b09639229558ee15d8311150158e621f84a1210e586ab1bd62f2c1958ce2b2911b0bf658cab1ac3c1281a122c41a880cac6744dc89c8daf2266569436295eaac630f6c89652f3ac5e4bcc17085692c1a163c84791532236586c2fd84731b5e45d2979c56b2c620954b0692f30c0a45f488d85fb1b5e04cc8ba908f08ea586a979d2f30cfe45fab18d1370c0a44d2b17c7070e2a194c2d18698a10f11dc2359087271e4562b16d40d28b7516c28a562b80663eaab14c88b112e1f243f982fd03320e5ab13c1d125855896047829eac470f0424554d5a9aa2a42b10c4f30dc151fe0e8947e8d4b16d405f80d308461094042856f0ba621a4400885f0d4a0fcab0fc3152c3b4d5c610561b95120aec60c561987ba0f7c933533ba32e4cec3fa547f8e6a51fc3fa56179fbe034482b560d9846580e15d8a90abdb1a9c9c252ef85662fea8a4c0230171446e88d82b305622a1288dcbef18170aec53f46c98e0e4bbc36493f50e1e302c610911b072244d42b286e32bda44e288dc7070e1e45142b286e32292313488d8b850b46312c31c8c32a23744a41208fa9189f04cc1764c0b8e0e4fd43878c0b189e1594371911b2bd7309415d8a92a5873cbc28a5147840a0c2a88dc5650d961b1c8bc913907222a141598bef0bf636be28b843e989f302c38393f50e1e44d41c88c4f1b5e3092627d1350722) (ReplayFast.packedGroup 6 0x46d4b2a80050bde17c438385db0e2a46dc2d08bf1055e2a4454380c10d32193c2518a93151255dc5454bf18e0e176c38a8bfb17e229fc05f86990c9e128c5fe8bf317ea55de26c83c12b9552768da9655000a17bc2f88bef182e308c060859f0e0e176c38a86990c9e128c6128c1918361c9c26c83c1150a073cae551b5acaa00142f8949d044246d48e0550782920632a4ec72d2caa00142f785f10a7214dc29a85310e1e176c38a91b70b4252740e89507055e2a1c12a824d00f601f4afd821f2a120474a2180230a2a0b24428885315062084441948328920f9c1e08a8b093a2a242308151098e132ca7484ed1525541e2d0872d0bde17c429c85370a6a14c438785db0e2a29fc5f880bf04aa093403d807d2bf6087ca84811d2886008c41d951905920f9c428885317da2084441842507822fd424e8bf308c2054426384cb29d213b45fe54e986921a8ca63c6390d9d52762d0872d0bde17c429c85370a6a14c438785db0e2a2fbc60b8a850182073c12a824d00e201ec03e95fb043e5424a7f811d2886008c41d9517013a0b0416483e710a230343ec882128920f0460d849d026604d460c846102a2131c265949d09da3092a4ec6a32a4218e49ea9577162d515606681c2a8a7072c52c5047a08e143a8e3c1cb09b6471aa1dc09104f150b60d9849c9f87045c7e153d78d9e50ec0b35369a93a1b427e1c3c10cca3f0a9a8c23904463ef2886c245045a08dc88644f189e250b298ccbfd055e30925fbcc1f055e2fda988c32d04ed4b0e3968514a38f4f5c28751c5a36a46dc8e0ca85055229fa8dbca67236b566415a82ab17dd46c61649314a337045c2445087ac12514a836c7070e2a1a62824d34327a5411e9a19588a08b0d54821c2d905d140fe1aa8c10a07b2a341598bf6a0231c9c26c93d29f8b0fac9b44fc3a98e10927e0c4dd069a4cea73cc205049939661648e3c9c43131c260814d270d365e398851498731cc428645e78b1e179a59dc1a5084921de88d8829951e5814610482587be0f748a5482380860ee23c7c2e90e030b3c1bd4607866e070a2f3c73129d21452002c539000916d629c85372a0d14b62ba83c8832f054c0a58460800b179cb2b8c39032e17ec002841f8e0e2a3c5fc82af2c39065e29985310bfa0a342f3965718720014110854f0bb61c545478c2b0a0202fc0cb858b0aca159c2d18c4b087e421c6268723083e01c412481dd18420dfc0e6852d0c0e578c3ca886d0ba616dc2da8423104a1c04330865f180e30ec34ec1270615181e03880bf1052034c3b88821084610942db8e092632174a296c2210bb614b401d81f30f221e643ce87fd233638241f184250b2f2084406452da0ce41f431c9580883f092c14682210a9e159c59d81f30f2a1ee415e85a3189614c414d9633040a301c18896170942586c61d83c12361093e72c8e08832f179cb2b8c39000a2a3c61580bf0a6614c42fe854f032e10fc127824c84b716dc3aa424f84420a34b0d85010bb60a6c1028c0703ba0e0c610824f2bc61e5443685d50ba61ca42db85b50846209438086610cca312c24f8c3a849f088482390490622556a0cbc005151e30ac29985310bfa10fc12795fb049a0a34110854f0bb60a6c1028c0703ba30840cb803b03e61e443c9825b0ea246dc8ea91c706220f0e2b78596832f1c1c38a819720ae15a418886991895093e14682210a9e14c4127829b2c66599c06890111f85001638393570009021e1ed906c801b010c0f94005a23617ecb358501051a021c11081e10a9e14c42ed95fb0a5a181c30280050aca159c2d182492c1a0034af187910f361e7420f83c310461a74af5911b0bf6421c21f469d874a172c3c786330d3a196c73c8f34883f181488d85fb2cd6176c03883e3101a36bc410841f0829003688d85fb2cd60a3400683c507864c44414d045207a36bcac08471207d003688d85fb20be41bc21f908725865602002c52d0a62021c88d85fb2bf6153c0028569049a181488d85fb2cd60a3411087070e2a081414d86992cc25834414935120d6003482a4829a36a4714006c3112c7900162968087049a153c1108605001a1e44298911b0bf657ec002400d83e6578c0219064800b1814006911b051a4bc4aea8004801b446c1029661053617ecb3591b5238a10fc1e084a5094258341888c1a800b446c14d86050c0e17ecb35828d044207842a785db209216e4002843f001a1294b06452d8a62021c88d85fb2bf601c4110854f0bb614b42c585650ace168c124960d0e56182443b880f07c6396488d85fb2cd60a34414803b03e61e643fe8823223617ec8cd843f210e57aa414d043104641b2296c08700e214b41d98569105121f66cb879090531c1c2ed87150d325834395858f0c120f943f4887c8a5b021c2a7852d0499208e1e283c30401065eafa81968a5b446c2fd966b051a08842ed8061040a0a6cae19661032e00ec0f9825d04b61e4212ed1d523820f648e3425ba5e200ec0f987990eda0e0c28081e11112020c12d956b1cea097c09e81c7017e14b44148111022a1d2a0cbd07b2cb6419a043c1970a9e088412a8567167607cc3cc87fd0ec61e442d1960d0e56159488d85fb2cd60a340f085310bb610fc84395eb0b960034043824b150a446c1108205053658ccb30825d062201e402b91b0810f168cb06911b0bf6))) (q (ReplayFast.packedGroup 6 0x5b1647a82b111bd5b0e1578c58ad7f0ac454a56bb954e0ac457a4ae795ce2a72b5cd6bb2d720aecb5f56bbad762bb2573cacb05622b9ab60cc8d055e3432b5ccd0b055e322a963d6b9258e34441578c90a58f4b1c9c956b9ad722bcab5fc2b318e55af60e894529563197c55856bb95420ac456756b9a58e2b4ab5bcaef15ee137453156b581820a5ab59c13d208d5ac63918d0ead5f00ec344536989ba4da2b56c35b05920ceab55c37305155aa604a969aa8b7516c1f156a78e5e0e5ab52cb51199a0d2c68756a38afe0f5ab50c72d0e5e342aaebc72f2bad5a7e0349616ad3b197c3308cb6ab7f56fca844ca38cc2328ab4dc5c104f95a662b2965aad2f15fc1e756959a262d4c1a58cce96af2d5c2688d08ad1f0dd432691a0ad1707ac1425659839659622fec71d0e1e1c6c38395d12cb614cc2fe56178e3a1c3c38d87072c2d5a1694092bd07b24a4ab3fc58f2cfb402cb3dd28f07b649f2b39c08d0116070ab34c01100260332033c06707a52cee32f83c11676122ab2ac5c104f158de04a81c2ac2f4e5c10f55ef89b64cea41dd2df107600b2af6ca0313d227bc4f5890f13aa1c8c31c85010cbe599a22ac4550939544e7e08a54a98301ec10f824ca633074c08593a3031e01f403d8143028a00b40f682e2a38306cc18451b780360f4a3d8c1f905821ec2824c36b26b11ec614b87b10645305627d95ed2b691f06268813f26111a7e26e90492a2113c61ae82d12a25107e34f87c0861b07ac0f481ed06190016278841f182a1694abb84f12b4600128dac7152b7e4c5409395c313061272002c41f0bda17ac00291b7298130568e084f12b464712414c3c10a2a5374a24462f803e0f4a278c4f1087a13c4b0b91c103ba20a2278d65509e24704b3c44f1acaa47045fb841f2caa5a3c8e0800509e218bc18891c10e2a46dca6a96929077041c09b462f800a470420f96552d1e13c40e8862f10763054b4986611ca659a498c4c15a36e107a41dc71529aa46da317c005238213c40e8872d0e1e1c1c317967f107646dc3268c150e1e1c1cb1b4c15a6760d14371496f8b1657d241dc5ed0bd659ec59384db26760d141a3967d182918be0028715023a59aca6a830912de4f2c164885d12025a143f983470fe913c639684fb0bda17bc2f5870f0bb61c545f7896712d6305c1c2854d29aa2ffc330862f236a2c5cb398c0d150a20eca8b83e710a22184a9c86a7184a13c460e51b58e2a259c2f685eb12d61534a6a8bff0cc22fbc2f78c1701820e1439684fb0bb6072c26d93bd10a22184af78c252d16303409e86a7261230740878117236a306aaf7c6610e5a176c27d8bef070a4ef442888610f5e215441c84db0e1e18e4b3386a1181a307416881530686095c13c8099052e132417a844108aa122460d462f8e2a259c2f685eb12d61534a6a84fb0bb618bcb3995ef184a59a63269668abdf18e4af7462f8e2a259c2f685eb12d61534a6a8bff0cc22fbc2f78c1701820e1439684fb0bb62c5c0e584db277a59fc42a8851184a18bc430968b1836303408f86a7183a46d622a91b509395a4e5f59691855e2a02b47d1c12d0d107eb0b91c1083d21fe0e4834d113621fcaf555ef8e462fbc6068bff070a1a8c33095eead1b0da49ac568b86be59f28dbc5ed0bd6470400291b72d160abc4ad568b8bda17ac8e08005236e4f2cb44c2af12b95a1e60c8bf3055e2a2298cd319152559f62f5870f05a259f2b42c96112c64f2ab41d5c30939121e1e08486a9330b44a4c496f8bda17ac4b793cb277a2402b40c309060e049410d5673828e0d74b39567facfe394c3308bff1f822c4ab3fcc191f822c6ab3ed673067a053c13c567b930e26242a6567997f6308ab3bc2af162159d60d4839cace717ac387833f068207b41688279004e4f2a9ebc4df27ad59c608f84a6acdf0b2419f566b83d207b418353bfa77e1a12b34c70f0e0e0ddc3715667aa721a8c1a59665913a1b3ab30c5172175596e2bb85a6acaf163c3425617a3821c1c9ab911aab5f17dcad7560d85662fb28e0c5f12c1a2a3c8e09616ac7b2c8c1a68c4cabd71c8c31c8682a3835834af585fb0be230ac05f85db0e2a44fc25091c0ac2f57acb0696170be217ec6158a8f017e176c38a913f094647068e08c06ac2f17c46228a8f1866312c0e7872d0a2a21743f98855111e1c3c383871526ae44fc6108c0706221fd43308e530d060d1462686310dc55836b0b84a52c2e57ac2f885f90bf600142ed87150b4e58f4b35960d0b1e44fcb3084a1079e595c5428a8b06220f0490e5657857602fc7e18c1aac7b0774b0b462f911e18bc31894faac67081c037561d89f21052b0dc58f2be9585e2fd85f1087d1e7e3cf82c6aaef1c1c38a9576a983259c4b5854c930707b41d8862d0a99216ea60820510b525e64c189850a9925de4bb89790a9925be4b789710a9958261668308ac0b209ca0855f586220292af5c5f12cad566627384c0aaef192c34c462f8cca045c387871510721f2c31754d5859a510aa4ec6a7028212ba8e0cfc3187545768ae83db22a51a262ae81f28c5f1224a658441058218ba342c6890dde1a128dbc8d1119a15328dac3bf2b952fc6a6a8c4a800b2fc4b2a80050be210f45fb4bfb95220abc5fd4bf797ee2a325fac43d183d2fc6b2a80050be252745f882b523812fc6a4e81d10e6a) (q (ReplayFast.packedGroup 6 0x15aa59cc1cb2d652cdea6e9482966759c409b4abd957a2c8a598d0f308d6435a594c13f09a2566a17cc66105f12b6633287cb05fd2b5e1ed906a95732ae45904ac18ca21a6255ec34718212ae61a38c0e956b1bd41944aa9acd63b3a4fdc65f090926be4d78349069a2d1a4d7ccdf068e2dc23f4c26306c60a0a3efc6a1027e135c25747b38fd21f823d8c26306b60a0a38dcab505d919f603e825488ab5afc56a42f78862033214bc71d0e36170413e96a90122070a0f1d6ef05765b62094c1e3000a1c7438d828b050a0d6c2e0827d2d52008c048829703b6070c08e969f2d86092c094860b2d32596c174853505b10a5e0f18005050a1704145835b04fa024401396a91cbe095c1a28c5b2d565a2c38393570bb61c5417b87b10cfa27ec2ff85ef135e1c8c22a83810d462aa45a896f918e633a4a3185010fbe1f6c3d988ab052e19840fc930118ad2aa6391870726ae1c3c27d8aa910a22ae426584dd099e131c5a74ab9839e4f4a554c6a30e46176c38a87d92a72518c19286610582510c59e44558e4617bc2f6870726ae176c38a8cc5168a333462e8501017e071c26e838527a6572c42883bf0f5e0a5c0fc9301049a325c2d08661236a1534b75811f08a927eeb5c96df14ae4c4a33ec70726ae1c3c2ed837f055e073415d872913f617bc4d78aa91666318c63e94630d4614043ec87db0fd6227445596a70cfa1b3c26584d72ded2aa60e680270e1e176c55c8aa90996137426794c916612aa635184fb0e522aa255cc729039a1c7438d8715165213749e9885d0fe61fd41888c51023a53540e193cb0b4227f609a8254935f5b0459b89af2bb127ee15d82af2d7226ac4d38b3518ca26c6a3795d88f631c1c9ab871d0bb627f44fd872d039e1ec4b6c8c790bde02f467795171052214468187af237e0a5c09a8dd28f631cb438393570e2a0abc59c8c69027a51fca8b831110a226c43ec944305820c8a17bc1e3000a0a1412b828b06b60d1462d96ab0e0e4d5c64a85ef05ee1ec452c8acf15672aec52bc1cb28c61374393948c8f6300140f196ab18b60a2c1a2835b050a095c64a85ef05ee170413e870726ae176c38a837f0e521ec452b86a31572297c5508ad728c6140406087df0fb61ecc45582970cc207e49808ab295735aac3878ab90996137426794c914b92ae638393572d560a2c1a285db0d461ca427d96bd15534f4c428885310ba54e444187f30d9e19f43fa4a578bb61c5452b8ac1157a2a5caec80c110a221743d787f3052e1fd40fc831126022aa23d8c7292d82298cb5b8ac52d7a5234a3142f78e0e4d5c2ed871514ca27f45788ad5154e2b6456381cb027a13ec1bf80c105ee1fac3fa831115724c043d8944285ef176c38a87af0fb21d6c14b832303f20bdc9808ab8992b078c002828b06b60d1462d96ab0e0e4d5c96396b92d765af464a86a319565ba2a46d48d0fc132ae31c84d927a93256b678ac2991f12744f74c5b86ea0a2a4fecc9515ed080e02d820293f7343c1578c8e936332ac1578c5a935f27ec15789b1135e51bc63349fb93f627f4a378cd0ad9f4b3c55d56bfadea29641a58aba95cf2b9cb5f51b5a36a33220f1d6d1087a078a8dacc5d017a3f0c66241e383c61c1c9ab91b5000a5b3cb7dc8f3134a0abc4fa56b18e5e5ac2b7cc0bf017a31f262bcca5055e315ab60d6c115dd5bde2638c88adeb0d241a68a56ade7145c95f56f185663202b76d5912dda33dab77d6d9055e324ab76c2af19055ba65648adf05622a6ab64c35b068146d638380050d7e078c00296d1236a073cb64872d013a145442b87752dd2034c0388254add72184a9c8ccb8d42332ab74c5ef017e02f44cc96ceadcf133c5a751b5800a02dc8da56e583a214528dac1e32da25b2439680052d7a1454428882110aa20e42f785ed0bd6176cb6796c30a6e239c8da8b3b11d95b460f180050e0e4d5cb6856bbad762b52b71c36f26b55b4638a96d12d87095412680612c2d2b9e57382bb2d855b861a286e6ad9300140f1870726ae5b24b6754c1a9820952b67c255049a01ecb679616ad935b2447c56cf8e2a5b3a59bcb55055e2cda971d2e327a5325664a82af1a295a3e387968f2da64f2ab6bc2b114a95b360788460ac4f13a437050439fc20f6c90a4ae7ad9a329a0f1c0050e0e078c35fc36727e917f6085939483c7182c0f143a981ea0ba20f1c0050e2a4b4cb6780052d32107c2bb85a72da617f4963858b0bb6078c35f96d9075210dcb5c4ab586b6410a1d4c723083e5b7ca8b8855111e0ea465386610d0218e467b43a98e460acc62983830cc20ea235fc2bb055e073462c8c932dae2cd20f1c5fd258e162c2ed96c703c62b445558ad514b20e0c3308437258e0ea4b5c441f86e60f1e08582ec875313ec0e595d90bce2154428888f10c21afc34041e38aee169c963858b0bb65aec55a86610622589c188866106fe5b1c2a795f5112a222c250883d0f922b9c27f81170912122c1e39515299654e443083a90c36037c0f1841eac4f4b1cb6396272d715b7e5a996dd85662caab6dc70f0e2a0d6c8e0c2c923820cfab6ccd13056631e2b6bc34d2dab198418895d6a8d31c3c383837528d15b4e1ba95e48a5b016c29656d1a5a65b3eb3580af016a56fab5fcaab156b5afc55a56cd8566314ab65c1cf2c7d5b264ff82af13655b1e397872b15a1) (ReplayFast.packedGroup 6 0x5dde27e84ff01b61132bbac3ef2ee72004422577181ce00b2bb7c61b05895c9e27b9726aedb1194ac0576b8b6e0fca6c9c5631b2516f60f285bca5930e2c336871e9f6b01b47da515d8b3e16642a64fada592087a412cfad104a45727dac58707a53eb67da8fab07b23eb2a71c33529c55da62f892fd2eb75d6c15057678a7614cc2d657658036030c10e92fc8c4b18a4312871eaec719bc38f862909395d86233914eaebf11ac8b6575da1b649fc2349278aeb7030c13d4067a70615ec033806d25f9597eb2f82bcaeb315f410e57578e465d56351946325b74b6c36757538c3e187438f57518d42134c3664b29869a2ca2333c6690cce153284dc7370ca2426aba7cdc5260636f2ba6c66d227d5d2e3989516ae93063404e81fcae83126403583d4add30134a004b97ae7e2e5c53c82af17851dceb7696e883af1dcc0eb84f50216063421e84a529fa064cae283690bfa5d0403e95f0ae83306cba095f0ae8f0f3cb4b97458b061c7aba1d5d10b4d5d0603d948b0a8214e42d38e6aa4435ce42d75043a0864882b9fd73f05760ac4534573f971e0acc537568d82165a32b9ed4a9054a17ecb4b4145821204141c693e903860514a2c568d83ae13d43b995c5026e042cb46573baa6e00b49f4806105495a363b984f503ae0634a7e968cad8f2f1453d82bb17c9464e111823523255a360a28147036a5a3400292e8854f07a4153568da6fe09ec299839f082958ce03d9632a9fb0dcc95bc10b032549de95592bd09564ada843c44307824a2a60dc3af07561052545c03f29fa07ca543d27d08d249da3b9c10b0ee6103c54547738ee62a1c60d4bf98a922fe23b9cc1b087a5a34252908705761dca60dc43d2d1a1294843840f1835421e099825504961594b634c2b907a209c59d4bf98a9654c40164773839a5a3425084a5016e02b4059809d09ea10f40eb850318560abc05f8c4b130225f461d8bf925be0f0484381b527d2063c16e85fd01e601c422080d313f620e43b94c1b83ba02dc21e8c1b18415cd6310845a9837077425280b71846163c54586310e565cd460d573984965b1e2be85a6a8af14f42d34c2b816e10f421b8c2a95175a340ee84a5016e13d421e97392e762a2c611973515a2238cb63858f2632306c1bb863915a92a2eb9d8a87887a02dc25293c706fe5a340ee84a1015a02cc27a81d70a062a3c46688d115162a4488d92df263213fc32f8437210e0ddc1ae8a8701762a4c54185df28221a8ca2b573b887a02dcb4684f52e72128425280ad0166075cb9e82bb130225f461d8c4b26324b7c1bb8137086e31347478c2b0c720f04b9d573d887a02dcb4681dd09ea5ce42528c232e6a30844b5872b0b1e4c6460d83770c723092b9dd29321ce11cc934573983ba02dc21e97379512306415d8c32a78f1ccc3978c4aa10f0e34a7581c3278e421ab9ac1dd016e2a1405f9734a78f081c9e34c1b83ba128405b8c1b2a56225441394112e6b10dc60b5733adee4a12317c5410c5d5cc616c865705d15cbe32f9622ae5b14f4033572b85c6188c16c568d887a02dcb4695f0ae53018c03f572786f21ba2b92c36f28d55c8e38787030c1d5c86328971f86ea1ba2b8ec01b2ae15c6e2cf859926814cce2cd85a126813a2e2b1846d1d15040e068933300f103f6081800301f95c6611b96aeae2f16dcab657158aee56b257fc34915fd5c4e1b39358ad4b2c045e3834b17592dce1a48b72935f26bcb52571196a2343c26b8d04ae1f35346ab84d716dd5c365ec970b97c6135c58456cd89b65b32985c4cd26155bd613496f4abfb1704afe56718ac659c2b58c72d2d615a8639596a0ac1319c4b0454998d725262a24c5e9289111663378458a9ab19c4a6a44f18d6613c234ec6770d3958862c396208837140420d548d8e1e1c1c2bb948d0dc557e682a904f07b24132a46c655291916062c095f8ae1308cc11e910aa32b46541149138a3234644919822922655c1e2bb85670b555c165198a3f0886289ab81c0632b8510ce2bf84332bf55c0603095e4adff0ee427096fd908e1fe2b7cc097097a0552830c46f20c15bde95b846d22055bd60a796c8aac75bd4ab19092adeb11ac23b908aadb30dd48d04ba186222e8265ed6d9061e0c5465e539d8b0208622dec5bd273a2222b77c9e3068e2482989d313178557f62c095fca36716dc2dc91b2add72dec5c3831116ed2ae655c8c1eadbf481c7e883df24055b66686831319492e965e08ba506222f82b68c1d103962c027c4c47107713e0e7c183d91f114a5e1ef83db252d5b3e55e8c20ad9b133458356c38476089c8ca56c1a2da42342379178ad7b07ac1415333a66607bab5bc55f22f95ace85990c108d642e2b54c31506262ffab0fc5572581443688693512c3d5a7e11f8227232559c62ad855522f5592e2ab855d0ac64a0aaf2c581043548c6af2847708da48c2af2d21508de4832abdc6130c2a3f227f6cfed1f2a3e6c2358fa29fdb3fb423b846d20113fb67f9846f1fd9558e23691728c8b184c32254c9a29e42142379156a91b19442d654838396411a989cbb3068e2c2a8dad48f094d40c632a9030a0d71c3c38386e32bca40c632693ca9d9f592c5f24dd397822c241a38bb09a0740bc1ed9030992b18b4b664c7d810655ea634d56303dd315e01f8f9498a30b8c36f82e8968f156c9a44b458caa))))) (q (q (q (ReplayFast.packedGroup 6 0x40a681482232fd140a6820823920515fe62518e8eafef2e3ca248bb8ae0717bcb8156a386b60a2aa56cfc114a15156b39945487af533c34e96a307ae0a942c194acafeb2bd415a8d12a7e7098c9f957f3856e2b22bf8caed1a170ad4685460786e6064a180c3010c0d5a5614c834299c712cc27c4b738ca615aa5a4d69516e62d241a68ce296e70d1c5b957ef94c20abc59a47a5a6361e9444456718c421182b25c091012617229bed64b2ce245542a891528c9f1924327854c86db0db49be57edad8e5fb415c82b715a55fb657982b51a21580e611960318955fae56f8bd1056a33dabc4c2b905762eea8d2c1eb00c60eb40229788a21f46941178239221d46968bd82232349467e8cf82ab05522b228cfcc6d056a2a6a884d1090472088c8cf5109a2ce08bc88457d18a865f42bf4c22f206d5f9e44f97e705560aa456857e795460ad463a57e586ce5492bf1d5a905c55f661d681e90b0e5f6496e57e1a326441c1179134a32708e48c957df8be204a2beeca6f062229aabedc28b011e0a0abecd6090a99537605f941129ba5d2a20dc38508365122a3ad4751b2d4b0e0e792c2afaf1ce49fe5645823a5912beac0050c1d5f4e0ec87a2afa3099c97f47a78f4e1edc15f57cf8d1a129abe6c4271f695f2e29e85350b4d5f2610e938100ca4ba2be3c42707a511464158450af8b081415257c38cda4c02be0c2c927c95efe09e834b02d15dc60e584d10a265254257543580260114a1a576faede29f415d8bc6aedf0adc15c8ad4ad6f0b0417256b388e2577ab49c28f2ba958de36f8414a9235244a2254858a0e5212b03c53d0a6a16b2abcc36f290155961ba8282a94b02dcb5554158c4e0b629f9c35b05014fb609e8322a6b7184c06d93f29ecf0cbc16c4e8386b63a0a7afc0472ee13d2631b85cd0d993d1e0d9833e89634f4ca4a84b09e671d049fa47458e8a4fd278ec6af26b50e661aa83989e1709d404896369e0b12d422d4f01a4625aca77fcc951b593bbe06f976e9dd7155c0f84ee98e2a5c041854ed78bbe3f0a75bc59d0b461532755c70d067d3a9ebd482e49d37158c2ab92109d0f1554b5b4e698a7614cc2d342a783d60a9a715c66d061136de16583049abb522c0c54bfba796183a12cceab1e0a38ac2ae8bfb1aba0a0c6db81fd02c23a6c74385b904b20d3c75b82f103e21e4417092f10f7a3c2c12f800b2b0936de6ae8bfb013a0a126bbc4272c1d35767158d5d1b6e39a40688d771d563a9c1c683891cbe3bbc78285b7069e5abc74987910c0a1e744008f011c1236f477584172c1d39a67348eab869e088c7154ea7869e0e2c1c38ea705560aa40fd8aaa9d4f0e341c48e5f1dde3c146ae8db70b6e39a41598e2b1d27157430b96ae9cd335746db838d0712397c7778f051c565abc01d8dddac2a1e626aec34f1c56088c6ee8ed71e0a15740f8879510da0e341c48e5f1dde16dc7344bfb9c8a3adc6ae871d071a0e1c88d8bfb2a66581a6aec34f07120e2c1c6838717de2ffc12c82f104ee09d474d85431ab92fee1c5838d17f60c44b494e45871a0e1c8e247658d2a5052290ce450a421d942078efe9b1b141c28497a28ecb1d94a528d8c9cdf01844214dcd8f36368a290c5211b1a373477f87658eca56026e6c5211b1a3734110804900fe088c0308e6e9b9b3a4c77f8dcd08063cca6e6d3ed1b9a00ec0f9879510da140c284843f2aca3d7a749c5211b1a373401d856303e61e643fe83b90ecb140c38b85090eca3d9c7538ec32c1e384e34a91b48ecb11dc2358e131d523d1a290c5211e66100cbe045218a423d9c2b08dcd046e021401d95788a43373401d81e1046e03442908f1d074a3b0c2b28e931e660214a528eff01463d243b2874b1d56551c7094e939dd23a4c73a93ed8aba3d7a290c2371e9200ec283850927da39bcbdf8f331dd23a4c1478520af83529477f57bf810a034401d80a30eda1e64b8c8f5e9e93141c284805500ae3d22a52c5070a120f6c76197a31e3919162b094a50c893aae06d80d91d563b7c7a352e781b611bc3098450a15b4b9c857846b21594b9e23b846d23f1148604197bf0a42147c973825eaf7f07cc43e87910a4e4bc412f487d90fa07cabdec7450c1d2106b1080cb1f691bbe26e81cb27a91bb637786ed088612242578837908220da2fcc38d0bf21c7aa0bc1cb282d5eee16e9314af4715ec1e74ee189da349a0a8c1512f4537de7708ed908e637daa5fd4bf0d9d5ee62328f4aaf6f09242d7545f8d9e517cb535367aa5e00fc06c9366af6b0c4443f57b38b1e1a02bd8c1530d720cfabd7cf4f08da3c1abd6c57b1cc95eae0998e16af5314e42a58656af4f159432b57a59e0e55146ca57a3829a00b2a49d493072d5e862518d28a88f054ca23579f89da1302358c6b10d6a1532bcec79b2d5d5e6e2508d329a33140427e8d188cdf15e4337854caf330354aab5797aef6057c40d884909c5013602692e4af2b12347895793851a378abc8d77b265f4cbc40f5783af06359a2e7c5b72efe4bac2e75773aefe5dccbc3578f8f363972bbdc50109fa5deabc3c4fd09f65e1abc6c4fd09fe184c225578b826637eabc4c08f00595e0627e84ff08d6184cbc08890af0f1b142705785826637fabc1c1331bbd5e069ed844aaeff140427e85b707d95df611e95e08f9b1f346ec577b810a0fbabbcc15f09c5) (ReplayFast.packedGroup 6 0xa341d583af087a27d40e7813b082a02744b580b7121e21ac501902d09ba214c3c1982690d70ebc1d886bd10d61344c14486b839e02fc28788570eea034c03b950f057a17543dbc7b710d5546ebae90fd08da4ac2a87c3ab075a4a441ed927ea05b5764a8d98188f6b59944f8463585920b9209dc13b08225aac4b5413b8996238c208863501a2146421e89f511c6073cc0a89e9121e1eec42a880f0996104431a80a1013e17fc05f88bb051a0e841d683b1205a0884a9982bd13fe1ed4396950f27fa162c1f1940d078a27bc3a58dad027626ec1c181112611543e38283ad076246d2816c5190a6e14fc1d683b1205a16b4307943d8e0a46d2816d81513d21cfc9fe858b281a24ee25189ee8f77132c287463592d6243cc0a89e911c6146421e89f5039e02fc31a893b00ee034c3ba88570a1d18d6c0a89e9039e17fc05f828d044254cc4ff872d29fe4f4c4298783057a1eec4398635304e175231ac3ab075a021e04390668a3360ac28189f912d660544f485df0a020e342a4854507560ebc31a841509ce13d4279851913e2243c501813f0d42608c39287b1050a275435d825707021c7c19486592a1d18d6c15981f127625ac2088635140654744ea83810e7660544f489f90bbe1404b9089ff2b921cac2c783751cf21ba437389bb0c621a6c8165257a4ae496423292468c6b238c4b580b730560274b4685bdb02a27a41469825121e27e447183a113d615ce1a5813d0d460e0439285df017e140426f97bf287a52fc3c085cd0fb22084430863528c650acad585730b7960aec0a843eb05337a44f85827af7e60963d889d4b04725ac1a2834b13aa6086131828089d713acb32581f93f20ae447146d186961b42b46c1c72d1a243abcfc3af07621ab4bcf581d89de5992c0ac5fb3029606e4ea86a1288e27c2c0cc9f12cca243ac0bc3c10de25112c0ac3ad075e032c21a581387560ec4907922b08d648da497c92f056a0aa446a492f91960abc497581187560ec4c07927508de435ac07c3ad0762602cc06c3d9251611b4870580ba55e11b487d57f1a4660f7c7ed56a3afb25a8cb3285490a6e0eb41d88a3d13ea2924bf88a2f1b5a272c2518657148e0c4431c9236afe30eb41d8844325160f0421c8a12afb31ce437394890e1e1ba430783ad0762384ab98c0b708295c3605b8c1aad47152429b8545075614fc1d796a3082a02dc4bb56a3acca0eac1d784cd082a02dc4ba56898e1a46d2b32c14929a159461d583ad2c9b49f47f795c387ba498aa83c3ab075a491492683db1fcd53d6b4488d0a9d74adc48a5475875a0ebc2ed85df086a281a95bd2b7016e25c2820c3ad075e02f405f90408dd7032c375543583a6042c0c75109938636b450e5041940e1bac4cf4efb8a6214f42cc8bfa8d4b1a84a0487230c7220fcb3243d78c52116a093d0410d4a128c82081270b065fecafd92dd299d049e09384391df64104093970307ae018c1e98fb50a6214ec29e97691c4a018c03f80472082049cb8191090cae4b6eb2682eca2c7074ca755109a68a210642092e8a1132c5c15a8a529ccb109c20a43d7824e2ec41eb4dcf83a6541a61cc34919552ec621c8fb487af410409386a50946018ca6793452c1e0f4c03f82630a6214f400a804727fa1ce41eb97308fdb2ec45e08be316121f56a3187ed2cb91f3e49b8bad178e51bc58046a5a952533c7474127824e15ec73284a30b5d049e82080631872533ca02858725ba5914bfd944300fe011402481272be2099cbec86a50515049e03190411872533c06594a925ba5feca02807f0092011c017801328860b2c8d882ef082e049c1c6838f03b25f94a9291bf091a09ec9bf836905ba16cc9be81550952442418b87cf0faa1f4c40087fd0f2e0fb40f9914d22c6373c84451099e022df261cd0411df6018c74783d31f6a570c29d8c39054206d40d680c307ae4424bf296512a494426af88263071a502c02384a3002a14f429882d905c60ba41ba86569c570aec5e04ce1ad9a5c3261cd4cf2b860a92579c71f09766012191c2c91c55049e82091931f6a501412b94a925ba049cbfd884103d20e3477d806300e20efc1d681330946128409a848d2886070c1608301027203b404a802d00920c8cbf696a118722bcca1a4c3982720adc15c859115762b3ca3a94f50396203452c87d902920cac3538acc95e75a84bf8910915a20c542ca87b3a17a4844236922c86470b0425084a300e24d5ca92839b0e420d143d98c3915e60c8c6aa8d570c720b742ca97328647338419187e110b2545a670c1cf28b63382579caed15e62b0c57a83230d4618e426c92da98730b0415c8c3915de2bc416e85930c725cca61cc34529ea203440887d910ae0c8c61c84d9158d1ecea1a82b9157e53d43d98322a86b34e456f8d3f2213073ca2d5041ad4641045ba97e52fcd4106a9a962100c601fc02296a33016471414585ff301a01240229029221e4df414294351cbe16cc29d91090ba657ec042904110d160361ad91c4b01710e4b0758099d0238dab51d6a316ea601ea9a91c4b00b189423056a380c601fc02296a32fca018c03f8b97286a14ec21c95fab00729dcc00cb95055e2f02bffc2af17195ff61b093faaff7160c33b8e64afd3136ca0b545b8b2a516abf0c097080159262e2833504f9464e8c996492fc14106400841707e1)) (q (ReplayFast.packedGroup 6 0x3c4d049f9b02a267a4fac6af13e31cdc32886e293df178450a49eb801e262a4f4c9df288e28b24eac6a10e521b3a0dcc1b90e3d26ee02185630f7e3592006c5630019265e33683069313003c4cf477d80721df24b6c43d149925ae0ec94f32b91257627f84fd08a524ee1c1837f062d243e33d888691c7158c6c148b9ab460592455c2bb0566003c4ae4863806a157430b81f28d3f1c9c34f47db868a0e4479981648f7725141e0893c88930b2418383050e1a3d1a101c5750405044e38686e280eb54cc15789b713661ce4aa595f480e7073c39a851510ae1dd442a888f302a17c4a99807300ea044c9fe858b2bea285c22480bf013a034a224cc5b149d044ec0a83ad07621c1439c8a19302e28e43ed812d093901d603985f12a6660540e787350a2a215c3ba811301a6027403a858b0c1e1c1439c913f13a101d639a851510aa203c1d683b107c601d450b89cf281a36b451a40758e6a145442a888f0a160eb41d880751b5a274445591b4822717c4c0a80bb017e5f144df407580ea316c51c40758782316c50c407380e217c4a999815039e1cd428a88510fb22154447807500e61f6c39c979f27fa162c43187bb039e1cd428a8855111e0e841d683b1139e26fc45c89c91156044ca4789c48227073c28a8851104221544478839101e0f0459d972f2a5627ec08995bb07c2178c2f2855f08923f12455c7350cb21c34340886b8c625b62431c73927fa162c2f89533302a1cd41c783ad076257d450b9817146a047c24e95652f3e290412b826313ca05043538329068a4ebc27b94888fb717c4a9998150e6a0eb41d88a19149e1eec4e898172bea28e42c5811f2b96183a3ddc20504951ed64e88dad147114661c183851315106e1cd8165801e4b4c007899711c602f420d8a03070a0eb41d8873913f2059426584f709da13cc48789f113ea071c09f84fd0f6a10e44f487bb10a220843ad8425021e0f044f78507093a196438687150a3227fc3968c1513aa25ac1b1828a8f6b10440b2c9eb0836280c4fc800f132e238c05e8385075a0ec40b28c1b087a27c404e89f5087213f40e784cd13d2218c487850f027e411c428834510421d6ca448425021e0f04647441b90d61f6c4fa841b121e132c26787b490d71f6c4fa872711c6073c9e9885112da1f6c4fa88e3039e003c4cb872709f650241c289f910c210e443589e913fe20a449d4863816e25aa3edc41b03ae243a20dc41b038e238a20dc41b131227fc391940913f2003c4cb838510d64f544fa886311561f6ca9082c1115e04f484c83af07621e2c25089ef022e26eca4a89f109ce13043869442a92b26244ff89f927aa27d420d949509420c7c0ab86bd09ae57b2a4ad3d5086e27d2431c5012929106e9ea89f5083612844f7441b88360664a87898913fe1c8c4fc800f132e0e14a04886b07620ebc4ea944713e213f443188392e5d106ea87940907620ebc4ea944713e2135c09f898913fe1c8c435800f132e0e144fc84fd10ca204c2579429104e4f544fa84a1083627baa87d3d513ea525621b89e8a8130ebc1d886a330354f564fc898913fe1c8c435800f132e0e141d783b109f6072c26e93d310a221644329539303527e600789970bc217a44fc843913d142660078997017a238a4c4c98913ea13740e58727001e00841d5853f075e0ec44f59409288e275409e834b0d464f4c9ea885110a61f643c195212b360b0407a846f08ee4f94906821f13760bc484c540993d626244fa89f112764b4626e81cb0e4e5024a4a93d2931310f44b6c9f911c6003c968436f89d20592007c00f06de53c43d5d7e512010dbe00787ab2a1e0dba4a3c09d2f7d0dbebf2836e925313ec27f850114261284505485b875a0ec451c95cb26ad0dbe1b781c7302a152429b85450a7e0eb41d8896d1312140405f892910b6257c1c181dd12ee576442889470eb6043c08b935712e6572e382849c928f0ebc1d8813f027a25d4a23896292530dbc49482b92a6a260249ac935288e251aad5c35526b1543e1cd800e945f272c6d68a2ea8571964430436f91a20dbcb8988f286df53c4464836f11ee2344a15972511f950aea3388dd14ae095ca038367035a52021b7c36f11f216f4468436f8e62132ca7888c90396605447393d310b2177c28083ad076250ac46e838111a20dbc43286610cbe51a646c8dad11d90dbe1d783b10d361a8c35388fd11de1cf41b79675099150aea3388d0a6f31cb4286526583aa53ca88cc3ab075a0ec4947926508ca4a323d5c00f29e21eaa816d02d148e1cc4525502d8e561cb452248bb86ce1d123d5c00f004e006460d97e5017116f63a086be87d724246d6891882cb0ebc1d88de8827704ec26f84dd144104ee48a84d9123d003e1d583af205a105409d870f205a4de448788e30be2607c4b585db0e0e003c4fa9469140602740e385bc801f0ec41d784c113e204fc0e389f9302a27a405f873109a24f4cae588530f06306c04e92e300ae003cac496e11405003e4fc873109a2071cc0a89e9017e4b8c09f93d310a61e0c0b2803310a22084a1583eb12d622ec14683a10d425dc4bdf89d501b6098c00787990f5654bc4449118a6f30ebc816896b07565cc2816c13b0be2145cc15486b875a0ec4330865f137636b44f74519a59219ac4dd89ef022e4de4287413b8a3217fc471981513d2) (q (ReplayFast.packedGroup 6 0x5ac223d8150872267c47482b3144d05ae2a4853700ea195c039816b069618e439186a30d9e22743ec8371aa420b04174416b8a9214dc03a8657027a1a8c0398723069618e4bab86cf114e1e1c451883301ea4f5c23e816b27c6071c0078165026600f41d6837118fa02a21b8c22127ce25ac8864075af3e01d421e837111d2289c4b882bb1f890dc603a8371088e13cc21e84a109aa5724b28839b02ca0d1c477980f05c204cca8348ef80e60eac1d8927524fa163cb824447888e01d403984f3087a572447781d7122a248448c858f07824462477c4a100e9111e03a8447086e1ea60eb8912888f0dc403a807307560eb42238a0709aa13cc21e8a152b92163cb3f927d0266603a223c43700e90fae2218a0a86f301cc1d683b113090dc60398371147e287c03a84f3086e5724507858f22320f042508a2c86e310f403ac07312461ce403a8a3d0e5a25d447781cf0a2a215444783712af205921b8c073147a1cb41d683b1236a129c38a8dad0c1e25bc4e4407592460c7c0158021004e10e403a800f02ca03341c3837102aa129c0ec91be80eb0de4479873900e60eac1d683af0762073403a841514060d1c25391b51b5a1c544e5954b2da901d61c78a21082201d41bb96a280eb1ce4013801901720dd403a86e686f30fac1bc844700e62454ada88530f0621443ec84d108360d1c9f1933701ea0b04628444780e60fac1bc89152b6a214c3c184d107560ebc20a809d28ee106a1bcc4f7256e0de44b843eb87d613dc1bb97d887d71334039930b0e5a10e435384fd0e720e041d683b1088e0fac48989191b5a24243d4800f120a17a44bc47a98e5a465c42a8851111e2184afa85db2a95111e26681410d4e01cc1d583af2b6a214442987d9107e1e0ca1b84af088e11144ab828d001e0d1c9f19477266e4cec194846d010a0c449bd825f0f520b124abc4cd00e64c2c1cd8165068e4cec18893d5055e51a2491c073075a0ec48168923144e291451f930b099a28cc6d689cd0a1a2154447841b0cc20c4499d8683068e18c44c097271241248e8168923143e28f44ab891b277a214c3c1841b09b651dc04e8c5b12e9255e82382bb11dd248e4918957087d26ce221919a92af23ccc0a82b31349248e816892312ad261632f8661221125e6430956492af1a9c27e838100e623a498584cd28d219844ab886110a24de24abc5df0bc2239cc0a88d49247050435384fd070201cc0e7974b10a2248c32f955912ad248e491807292af21842ef85e113f2281a491c4fd13f65d2c42e8851039e0eb41d8892312f2218432c849d021e1e2c05e80bf12ad25e62ef85e112af26fcc0a93d492475d2c42a888f2c36106a47cc5df0bd226b2461c3ad0762197c33093ae890f418c838846b20f101d61d683b12d1101ce0398a4b00ea5cbc0074075936601cc52582b311f101ceb928a471452230c1d083af076217fc03994472f3e2794527872700ea13bc491946f277901d6b92807307620ebc1d69689098101ce21c8a1700ea003c4d985e9070a29040398a4f0d425c9452387271452133427d83ad076214348da942b10a101d64c29725148e28a452084cd232e214c3c18073149e01d41d583af082a027405b8923069a5682039d725148e28a452084cd0a9214dc2a2853f0d7a23e40e7850f10aa223ca9a807302c901d6520848709ee248c20d9725148e28a426681cb146a215444786bd0a9214dc2a2853f00e725e447c9725148e1cd41d683b1094e46d415a8dad0e2a255c4e7807300e928d6b92850f148d121eb928a47145229042668439142e152429b8657149e13e435088f92e62565451a885510a2110c41c883f095e067c2435731875a0ec46d689cf0d425c945238a29099a23e4aca8851107e5cc4257813902822794085835d03a65dc6208818aae635c94523959510a20e0c3508727021610e450b9725148e13ec51483ab075a0ebc1d8973108de11b4939926908322184baec65923695cc65148439142e5c9452384fb07560eb41d783b12e6246d432c88610832434c23590f0ae630eac1d690e708d64342b92c43d2e495cbe15d88f8ae4b28a42a485372b925cbc32b8a4f2e4a2904275892309be139cb28c3ab075a0ec4b42981102664d8cb2883df07b64462b97c36f14825c9621b9725142d3fd67f78ff507b2402ab92ca29075a0ec42508a350782110c28b928b09aa075c49157218b2a0c4cb65557983b255e2b70c8511042215441c972f0782069421055b58e5a56d23dac3ad0762197c3da56d9875e0ec443095390d42323ab46d20f245642ec7459132905320a421c88e6abdb0d6c16482e2ab9718c420f55bb801e05944db95352b370acc52648298bd220a2ac3d815125d5596428850c938b19844e2550f945e3d1c60d858f1e6953ce9328164945f0eb41d8865f0cc228baa66c35d29994f861a593e0937f0eb41d889bf1b5a282aa34c3ad076251a2a4ac72d075a0ec434195870f6b19843da54098b1e27329eac3ad0762262c6d689a087d70eb41d8865f0cc20faa303c0b70c0d4ebe5168dad139142661ec8680a08f0dc40b24fc5ae4a05927a3c37f070a003c4d24c8f947a511c4f04c1b8bbe178450998151349305615d82b3001e0594ad189b2967723b44fdc2bb056627ea501c4f7123d27fe2a485370a8a14fc48f89e112ee074c08597fc93f7) (ReplayFast.packedGroup 6 0x54921f4c07301ba18e41d883af0056279ca238a43099a142c2a485370cae0eac1d688fd094e36b44e883e90cfe604c7638f0087d31ed4b6583112b750d9620b843e8643037403983210c72107450c432186420d94c0a83e9134a10e447982b314890fa61b283e9083b60544db84392b3623f21f4c0730e5a0d94c0a80dd075e0ec426c937910aa223c1f48439083a511c46197b3147d107601589e3131e0acc46e43e980e6037426c937910a6220c42a888f0e5a0d9419086a10d9e0d1406e843900e60eb41d783b1236a129c32c87050e2a36b434095eb086a502418881ad073a05921b2c32101ba00ac03983af076228644ec8a130e46511c27d84d926f2283c42a885110a621643508839111e20fc44197510d9e0d141b289bf0743197c22183798912067c9ec43658e460e0c330868110ca57ac3008311142a1d140b2432181ba152429b8657005601cc1d783b1087a10dc50a95c9143227642c78639288e283c28b927681bb03742238a0681bb037421e8a2711d20aec159898881bb28ac1d7802b13b6152429b865707560c8448a835d07d2037493992410d8e49c206ec3e900e628ac1d883af0056276ca238a1f1442133c9bc8851104220fca1481a108421a8425680dd09fa1c8c1bc836510c217942f18855111e22fc1d0841d0c6e18cc3c688312dc2113a20ec07314561c8c1bc909887d32884190891500e628ac1d883af0056276ca238a1f099e4de427e872310a21a841bc836510c20d742ef85e50bc6214c44188bf0a9214dc32b83a1075a106420e844507d216ec0398723117e0e8431b863310be1fdc1dc95df006e53fc474444587560eb4934923f0d8e499a1f4c6a10e4601041f48e810d990fa631b8633274d0c861d883af0056276ca238a1f09fa01cc51587231442133c9bc88510d420de41b2886110a61e0c41f85490a6e195c0ab887b09f20c821b2c37f070a2622190c3b1075e00ac4ed9447143e0fa426788bf00e60e841d583ad0bca10642f492632526267c31b8633001e217c59481d58fee4c3a0b5c3af0a2e4a9a0b4c6af06c6468209dc66106221a0a06bc14706ca50d203ac02b06be0dd44b1402b80ea075c01540758056035c03a816511920aec21e892080eb035c9ac8367120100ae01580d700e604ec48f8915095e1eac0b2402b827605acb32802b144228f42698444805705acb32813b01ae01cc01594eb143e133c0b489c308fa0da40b2402b80e604ec39186a30a9214dc03a8657063e00ac01385450c7213642578169001e0b6413e91fd23a60c84297416b899601cc09d87230d460e040b481d506f228844e184fb02d5075626584ef094e01cc09d83ad076211140ea8659291d075626581d509f61c8c351838112f107562578165001e18e426587230d460eb41d783b10bb607542f084350376143424e88530e0a220c367834527ed178647c89ef13310756257816503aa132c35185e1068a52022f0c6390e4614be3679611114d12be35181d1187111f61a483112675111609d80730c721a8c2a4853700ea195c1d583ad145e28f427e8141088a12bca14847d148a10e4509852f083249a423685bb8216439a297c7230d460e04430889d29d253ca23ec6390e46543a222ca2f0c721c8c3518381107e204c44e886529d21b3c60d8165068a1d14522416b888a281cb0887f110ca17a44cf800f069205aa222d8150872267c4748a272e9617849c24169875a0ec4297413b81ae01d403983ad076228ac492813b1b5a28e40eb8a4926166074521413b80ea035c492847d00ea274406b8925027601cc3da8a2b070213ec396878b14860504266937910a220fc4309437095e111450c981502d1111622285bb099a4de442a888f118a0e841d583ad0bd2179420c89b7001e0c44a4a863b08d64c8c933478b80ea035cc0e892488fb075c524416b86221fd20b4c16b136d04ee1d783b10d361a9c6e08a4281af01d41c08073075e0ec406b8a2b027605a4524872d03964f4c428885d0fe611f434d86a7148613240d9878b02ca216c23f84a68f1701cc03a80d702d229240e5872d070228ac09d93d310ba1fcc1d883ad068e1fd4188877d93a214be6d684a688fb1f6439684fb0f6a04f41c0886102d626dc00783470fea0c44194831513a2095ca59895882d717a42f08a19087229320b4c07300ea035c0b581690e5625b20b5c3af07621a6c3539599148505a603a80d702d210dc50c416980ea035c4b6807501ae23f4280807300ea035c3da83810bbe219441380bf0942504451c413b8f6a0eb41d783b10996135426d8a43149253442608437087a06cc386869b1432293424e85010bbe1cac51c8c2b10c9035e0ab838100e60eb41d783b10d461c8c06b84cb0276135c26f843d143e0de44748a2729a2130421b81b3036a1c34503904128ea127428088652c0a287206bc16b01ae071c47440d788fa24a40b58a0706f20d2c03987230d4604f41c088ef133e003c3be85db0bbe178c2f281690fc6035ca0e878a82d305ac45f834b00e61c8c35183a111521b3c99e86d10c6614bc43685d281af0d2c09e87890fc605a49f09463010600e406b825f295603fa3bec34b0e461a8c09e8381115e599c3c487f30fc618dc0b493e12cba1df4a9048ef86961a8c09e838107560ebc2f488af10ca1e2442c816927a60274b368a2088fb)))) (q (q (ReplayFast.packedGroup 6 0x53d2010c73f27f90066015800f0b4a289c1d5802b001e0c841d88019241a0eb49048695242a3ae417b85a5139a0e0c01080270a8a14fc1d78f0108ce128c252810b14665c145228921022e0f04a2381cb142a278c2879815027a21444d6821f04fa1d6c8c58295235d0066015869506420eac1d880191e0204cc19083ab075a410c235841a803300ac00785a5144d003e00782f7088e23dc46c816b2b0e24bc473802b0e7e128c4768665022e5174b1a400f890a0bdc00782ab056a27aa007c4470032008403f848505ee14fc10e8321005614dc01383ab075a0ebc6b88fbb1fa635d47ea8fd703f60f647ee86950b56182c82185d91fbe157c15a87a5001e05947df96490e89121617b8933119600ac251836f2b4625144a48165302e561c49e444785ee00ac25184a5088e253c49989451292232cc0b84391279111e17b80210a7e0874116832107560eb48c683db2315106613f94e286473f541ec8fdc86030f6c1ef921c85ef05ac20c82f70042006403f830100565f0c17b93e7094a04740b593950be200ac39f832107560ec419184471e021a54307444786421212180c02b2f860bdc9f39815094a4f9408e816b075a0ec46d68321075604cc223832305be410c1808485944224544ed834728fd0c0620d846b0601111e0998443823a17f2180c32107560eb49048fd3225608dc3dd42f7805605acba694f5064200ac2d293e52f8605ac1c784a52e9a5beca3f83451d861cfc12a8135050600ac336838b0042009c2a2827d06720c0417b871e883310641d683b11b5a110c223447d849216aa223c32100560eac1d683b10266289cb828f012432483434a83d92459110e01583af0762511c4f184a5148a110c1a28349068e293484d892088870c84a3f4419823a00ac19084a5148a289c2fe84192bde248220dc32107560eb41d89219241a0f6c7ec4419823a00ac19185fd2ddd0fae33289b287d3074c085977128690c8601588b907d60c841f4981512520e541c9802b0fb60ebc1d882b5127a128c25280bf0f7625144a489430de2605c28a893310a219b441084250df61bdc2458485033e110ca5b893487d700ac19083e9302a0e541c988cb11ce128c2528243048223b4b1688f286430c841b7c4a500550c861f49815072a0e4c015867b07d60c8460a8a1509465d341b74321b02a00ac47388f311ee128cba68d9711da0c8446c43eb87d200ac39f85a527f90fa61c7802b259624bc1f488d5094612944d096fb2a3221444108439133202fc1e084250bb654ca1f4d2cb072a0e4c01582af09461294476882911e50dbe4e68a45292228ca190d497288905ae45c802a81bb1cfc2d2869881af1cdc56040758fa21e4a039c66d061500ae03980dd005613dcb8680d712c501ce0b584a702d60374039843f302a0e6c969407386420eb41d8811f093a1c3438a87050cb20374208836f0836037403980750dc501ce26586312a9601cc397816b0a9214dc2a2853f0d02225442c937912ed0dbe62d80dc86430eb41d8811f093a1c3438280dd004e0eac00c83af082a1b9c1ba80b882d712840b5832101ba0dbc03983b1086e13cc21e8a070f52283c50a95c909aa163c957432182d603741b78437140e0fac507416b81ba0dbc015816b09e610f4b8295c90642276ca8e8970864301cc2c7911907822cea0b5c0dd005605ac1e089df2a3a25ca0b5c3b1075a145c94580dd06de01cc21e81d72b924a342c78a27147e135449040dd805601cc1d683af0762037419083e902d6279c52494471486106451c8443087a2934ae4858f07824a3220cc16b07d21284524416b81ba00ac20c816b09be111c23e841902d6037426f81d7123511f603985490a6e195c06e86390832134c23e96f2883311f406e80730c721c8c1f483210a02152429b865700560eb41d783b113c23d1c5179447147a5d4494c889d2db21064956447d87d2037401583af076205ac2698c8f02d6037426986c109be01cc31c8723064214042a485370cae00ac21e95c9088e230c51f85df0b1e3db479a4447875e0ec4a2384eb121505ae23e85490a6e195c06e80730c7212b428c816b0642143420c87230a02128429786a10d9e111c44e88610cbe2712297c32100560f041d783b113d1111e25685490a6e195c06e80730c7214640b583210a1a106439185010d9e227422388608a33145c7b044478942111a286c3ad0a2e4a4a256c0dd00e618e439183e90642140401583af076227847a38a2f288e28f435086cf1146227444796d92bd617a44d2800f06220c544e58949059208149e4447d88fa0fa41a2802b0a9214dc2a2853f095a05941a6891f12ee02dc4ff44ad87620eb40ec943d073911f606e80730c72145c2a485370cae0eac1d6843d2b925a121f4c3ad07620fa46d6850b094d111e01580730cb2197c4ef84458592510a1f4c07301ba111c26c937910aa223c01583e913721984af5831102ca5f944b143e980e6037422384d926f2215444783e90cc21114af543e987620ebca23807301ba111c26c937910a6220c1f4872d13921a84367834508fa003c1a6890912be02dcc10447d80e61cb422380dd09b24de435088590a160c8428083ad076214644c585e92eba2192223c3e900e603741d883af0056279ca238a43099a4de442a888f292a142c1d6877d088b0c440b2841d86aa) (q (ReplayFast.packedGroup 6 0x13ac1b383751401077e27587f512cd030601280c105660abc0ef895712f9077e01280c1055e0da415984eb03be0d9c1ad8547117a24344e9843d28e227ca1b4c4eb06e60da427540c1818213ac46683670872151a29bc65f2bad14363569638821f3bd4975958c818303042ff810f119a20a42a3410f804a0acc060c0c1021e1434275853906ce13ac1ad89d28a1b043c2868025055e259a286c0c109d60d544b0410f8182236c466835b09d503064a4850d129e009427580c1055e14dc087836713e514de27583671219043e4a484eb06ce009406082af1292077c45e853713622802060c9490a1a253c275802511ca23c428080c11052043c1ba88fa821f237c463813d039613ac1a28025070a07b40f495d905e6214446b810f0eb520a61c78828929325244668025055e255ea9a89668a1b13ac012850d12ae0abc1b9896692af13ac1b988cc92932524275494f89d610f44a4c54706ce25f24a2c1b7035e5d224a1c06b2b8124f60a986b906b659ba49ac1530d72548c22f833e926723cc0c6492f8132171c13c492983a64ea40c54927819200b2492c1cf1955248e18896a692430d7c1358db30a99247e1a181c305324ffa48dc197271912c609f81cb0961246606880351bba5c623d3c7a72ba9245e2cf83210d62055248ac5e92d69244e397854b06221984b144911a0da183a485c54d032a169a484c57d03d21594348868b2ea617142a6447d8afa11f2327c57f2e8917862f083ea801f003c3274907801e3bea482c00f29a5240e00797d09203003c7af48fd801e3ada358c00f0d6119be007866e91f3003c5fd4151801e054247bc00f1ab923d6007973a91e7003ca4548ef801e4cca476c00f2e35199e0078666828b003c0a248eb801e512a474c00f22b9239e007903091bb003c83548d9801e2aa246ac00f2d1d0b5600782d491a7003cadf483b801e20ea468c00f2631232e00795ae9193003ca5c48c5801e54b2461c00f2a1123060079458917f003c99c48b9801e4dda45ac00f293d22be00788b49157003c9e548a9801e4bfa451c00f269d227e007934090f7003c9704865801e4b7a016c00f00591536007854c90bf163ca95485b8d8a175241bc29b050a001241ad31d0baa49cc362926c8f871f0cac2482989d60d9c46f47f586d6261a3f1c1ed03d2265a3edd0bd045242020dcc1b7037118ee0e5863a8d3f072c34f453f869a14fa3e8c46513751eee33097208f6b010c6c947ab818e58ca3d4c5652e291e9644f973e8ae715cc9a8478b8e6a5b92314c6291e091e262f897c48efb03b47b346f18abe5aca376c5631d0d1b062ab977c824304846db4419811e1062341c00f051a00949f44669839e4b8a31dc72726d1180601d8c7c8bcb1ca4a7445e38c42383a2b9c23b2d3d152e39795f486d30da44b34547804a151c15782b313ed151eb6280248a730abc012452f8e7651e2275c4eb28d60094b5e8967055e2332275c52f09d639ac01282b1055e07b447a82e50b4a5ea2275c52f09d6009429c8e6b0b4a27dc15988de8a7307b4753452f89d607ac141892700490e760d5839c89d73ccc275410f821e0c12275c1ed07363a9a014c29f0e0e06b499f402589d600a4012852f087d0bce35181d1070613ec09e95d909ba214499d87d90eb60bcc193452f83d207ac9a2430d86ee50d2153c4d5114100a606585fb054d00960eb84eb2a6e07ac0f4829f036a1c3ca67854b005200942a3830d0802139c26284a1270d0c36275953703d2533c0f59345053e02ec38a830d037606d4387854b0052007c28b84c708c214bc29c88e511ea235c76b88ea8a7313aca9b81eb03d20a7c28b801f299e1c3c0da95f7098e02ec38a830d03da0d0c2ed853909fe15cc0e385e3137a28144eb8a0d0706199408b813d09aa1a9c376934c8bc7152c01484611f86271c4e084d5210d178641b88a08ae724447e189068a7313aca9b81e9299e07ac14f8539002e145c38781b525ca007c0dd854b0052131c230852f1436105448b81c709d607a40f59345146223040f6829f036a54dc387834313ba533c5048025002e027405c8573146e0aecb7189ec8a5f1c54b4144eb89d6256a28cc10b1b9d13ae0f5828309d60dd44da44eb868a14bc481835b131a04f428c89a309ba5a2c04e84eb2b11146621e85188b7743c423590e889d71e2427545498d5a1b92297c3730a5d146628c899313520aec469454583da07a49e4453f89ae275229bc3752d7914be0f580b705111466bf2895a8a1b07b4085836905c513ae0e584dd10ba51b21dec1ed03d60d7c1de44ad8e1a1c141aa9675067d10961e08821106a109437d9622814b1cb4052448586e60bb2223c57d04924e6a20dc48d29510ec634686930e3d0ebea5497fb26010eb6239846d24550eae334858886df012403f4321801e1acc35b915c85ef55ec7e7861b20110a5626a84df09b635420b5c1cb0392071c5674165afce2e5a015cbcf160a2eec7e08bd4804f5facbc497f314e100860108fe307ba491a010c3db07b23fa2007c16b0042003c01582bb094a23ca010c021001e22ac4684021805600842de81648043142c00785ff052900661ee9208801f003c00c802b05ee009c126802125ad009e01580270b7a05941b78295887e60549654027804e26020fdd05507b2413a013c02b00321cfca9a816527fa) (ReplayFast.packedGroup 6 0x1c3406b4a09811a02e2503d06d2a65281639c97d4940713ac39c88dd0c1d2806238925e93ff007447a49fbaece09ea0c7c1b5035a063a4fcc70d0e061a624fbc8cd0c4e0baa4f9d24f07be3f924f7c1d3237d0b5e16b854c8ccf199c34549ed892a0f424f5d05b1efe0f7c82e49e98e8a4fd43a085a693cf11cc6c149e5826a04b40e149e391e6070a4f0c0e50059277e44f86e093bb1ac44d149db87120b3c46d802c93b34c14a9749d7950a2a041888a9093a7054426249d1854221da4e7c6b10981273611a952e939709fc17649c980724d943b695f2938f0bbc10149c58f3207ba4e1d57505d12706abf81ee937f016cae7407380e60c2c2bc85a6937b2a841548ace937714ec6eb49b98ac257824dbc06104920dba4dac55d0ac244124d9c5c71bae24ba4d6c03b1b8926a62db8e9282db16dc0b649a58b5e568c0b249179cbe548c6b0476b80721dac000401f803a007c00d8599122d268e2e18400934312fc0dc499faf8616b42bc930093331ac42634997a5fa47124c9c5ad2ece21d41c4827c931f10f425285ae91f70e2419085088ef3036c0af803911f61de4080498da05644cc0af90809317477406c90ba829f053c0a5802c931300c4ace449b8936526a4c3cb372bb126160d6944e9303031421f497d8e5a073c03b945a92f3041c0868682873b0b241aa839c92ef09bc0a7946525d125d626f8506908301a403281c283bf184c0ef45818b022104b10416f82de070a4b9c97312ea43e423890d492eb119423390dc92e72cc487f4971812a070a377c6a306961bba4b7c29b2d3525b632b896b0c3a187c305860d0a1125aea2b8656923f15740f84187830e247a4a1c187128524260c389088c9f061c327490b830e242a1d8c1870761259e0c3945492c7061c5794961830e60124afc18722c517660c385d892b7061c7854959830e50522fcc1870bf1253e0c39762921b061cba14145830e051246dc1872ce518960c38624919b061cba948c7830e5d1a45fc1871f5922d60c3940a9147061c9644875830e5742411c1871c49189e0c386268f87061c45f475b830e53da3a7c18711691c7e0c3936a853b061c14e4195830e065238bc187272d1a2e0c388a28c7f061c345463d830e4cd2290c18725ed03860c380e08a13061c38f41c3830e070a283c723298d141609e86a3297d140e0e4834729264f8a270c2a905562b2a240c18712860f4a001c00b0006028a22ece3d0cad0fd642484e0830f061c76141bf88ee12020c3c63d030e06fcac083f50a42101471d41bf92ce06fc31e95811b4d06fe31e9581007a140c284843f0bfe3a047284187830e18fc46389670a12141c747863d076e06fc79584771c0106fe31e83b30746061c0df85070e2e1414284875b1daa4ecc6ed8e1f119a3b7c9cc845d1d6a0c242a1802303ce111c2008e7f1e8215d402d822b05e202143a7475b8c7a0e8c0c381bf0a0e1c5c282850908ee11ac6fa8da11c1a258c76f939908ba079c184854301aa008c22384011bce381c02d82f1010a1f0a384c061049250ba321c5ff11bd18f64ac863c8c7f04cc0c3463d9c5e259c6dd88231e1e0fd429085030a12158421f84050bfe3bcc784931f0b574ca498e41b18a7a14d42d541878a06141c0c384a70d2a3b0a0c3c7090a061c5c0c3895b1e2246d434c93752749061e0c38d9b0362140c2838d7b274a3aa46c3895f094e184c33d863c830f208c4b081b1047600d41fa85210e12140c28387170a0a129c33d8699274a36347549375129e15840f9879710ea1d6c31f86430d7a13e40c388db1db61b1c78448db87b6528a3adc75b0c260f6c78b41b1837e06c44868d691bc23b0c6c6937511b638d24b3c3f5082214824b1c5070a0a37ba4b0c1bf036224346ba8df51d8636349ba8ebf07b63aea4afcd9b1b0e11ac6bd495b8a0e14249a385312acd25661fa840d0a41255e011827a929f366c78783db1e5525261788202921b03d409b48fb900220ac6bf48f185e23bba472c23710c5237e2be85aa88c7118c20048db87b638ba46bc4cf160d22162aa804107710fd61fa8ec28e230c5465943f5918e1c2438884cb0dc20fd446b888516c9235e2818505052a235c26684d316e1235e2828503052a2db426c8b68910b0fd42818505110a2d745af48858a06141426e84d71a650fd61fa8823918e3b0a1fac10b037e140c28381b10a0a22141fa8ec31c3e129c33d81371bc20ba474a8e0d0c2618f4aa08dfc8c7b157c9fc882287eb0fd444281b10216055c0df87090a06141c38b8505094e19ec07e81370d321decaa087fb05d218f49878e950c263be21fac885021606fc38485030a0e06c438b88d70ef61fec46d84a7026e1a64aa083f51cad236e01f8e5691af22140ab80fc919b141c28280d501b611747aa48858216221423a846908e63d547888f0e910b387c23384711c1a3c446fe43f587ea3c3a31ed365110a190c31e85611ca1231e34a93ce917b30dc2678c2e905313642668c428feb2b6c26c8aea8f3f006c03f475b8c26185477c8edf1d3d1b9623086210d521b92245c665299614e4245861b0f3e38222a3c8b9120914e6332919a895b0d2499d439d895a470418487030739113e329864b0a990da615782b5172905fe13f817f25f1077e06d846d089d030627580c103be23ec1ba88cc83bf030401282af03be))) (q (ReplayFast.packedGroup 6 0x19b446151b984d605524d9c28d136546de1b3828a9aa70bb46a982e8a2c70ae48b14edf807a3b7a8d3c03b007e40728cdc0632bed46368c68bbb28fe2f3a8c6cbaf17760d245ea5163856e2b3a8aecaf917062e2431d8b78a25b2c345f08be914ae2ed288cc8b905494426a7388c8a20f164c2c78bc4a1d34a1423a927ca1cb084c2a6475d91121d74ac650e38356062a267c50b099d23ee39f88fa9d6f11bc75b44b189a212c247bc4eb11ed05160e98144820708dc0814d7b853235ea09dc72f0275217e395885e920b54dc48249038a66240a462c0c1118922a606088a89c3f1acc70f4d578e56355a4bbc0c312ed435639693bc8f57046c3d5471783f21c5a868c4ff2989040e01a81028d4b13543524f498e563d22852c34b2ead0b560f682d4918759ac46148dd89d6237284dcc1916fa0ad454442d782960b5a84cd57504d6260a630c0c118c11c463888ca1062633e2843d19f177629c41578b90a0df2f3c5ea869f160941ae174877d05d91e7e009879ea0bf182c30681b8a0b75ac43938d1490f70c24b35887aa09f0a14820827ca08f11a461c927aa0830a14196828aa0631c8ca2f48ebacd623aa816d20f24360f6c7ed500fa5024a4c1ed900e9f5b3eb490d4ba197a62e845dd501791da27c61ba89f084db09b414242d789d60b5c1a04ff781da070a7f2cdc5290e4c725dbc73f0d312cf65aa831316792bfe5db8afe973b2eb45ce831117692edeb52834d068e2eda57fcb0f15fe2c0270fc2d106791e9e14787a6867f5a6c00d961685af09ac16b833e98c322ac70f4b2f98c251dc5974fe391da46827eac09504f939ae9598c2f27be25ca503c75b12c1241e4778508801f16947358739143e537c4838a07032a003a7e2c8ab0a113f0ebf8920e9f5b0f649194c1b983614227d4c73f120d18ee1a5863a9f3f3dfc7d3822d220d3e5e39c86e69f0717c49ce4f7f844608dc11a8fba9edb0ba41af82d89ecf210410d4f6194561b1c8214f5f86963032205c34708153d5635791a09e8f3d1c7aa914504763fa27aac23d048e3ea27a3d207225208fc7e8466f8e1a19ba7a1c10d020e00b2604d6a918460c3c6044f418cee129a78bcf1716f53aee4798eba9e57548c22f8d9a8e2f0d3c38b463d8a76150c33c863c9e2f2e0c5c48fc115f13c462698c3c9e1f0544261477988d21de2785d50d16093c267ed9233047e44ca782c44506f53bee26d84d9161d3be646686569de7010c8154edf8082405a339c6730b113b6e11291a69dab17c4b804ec789465a5a621c47318853b0e5868afd06222c0275fd0a523ae11d48e74b6d899a2db275dc14f06f5100604b815108013ade019935a9d6b3fc480a846b200d3aa638a93009d4f12e427c4e9f8b8a1422743c7e30bd71cfc48394df0c1e1a642f5844e93db250c4f681c29cff04741c586771b5a253c28480ef097f06cc24e84bf08c138ee5d58bc706222fa219ac3351c760e243278e3b0666120272bc5790cf1394600d93829c7b5d9413b4e3b84ee09d429d91b68c5718ac1724de1871a37841504defa7521e8c6f74e358e5a4f04a8b4e2f89de373a712c02304e9387e2e4854c9c1f025413d4e0d8e561a1a6abc72d0e46355a5a3c55f0ac62d1c8bf4e078aca1b544864e0186861acc5ae4dfd89b6520a6fac24b1bdf15f445f4de7821a20ea6f0c4190bb1354e164837a96d70a6c12544cf9aa613742678b6a9bbb43941ed8fa09bb719dc4694dc18d661adc47e4dbb87121424615c63d185519be2e4866e9b6f484c7ef83db243d36a626e96e683bf4c3c9ed81de9b4f11ac7a14da1a7de1a64336821e866b171419a4d9b8d7258926c9c7390c1d0cd619a82769b1b18949c349118e7e24426c3c94307a9360e42082168dbb1984bda46d78dae1b726bdcda9035a35ea6bfce2108b535eea1d853b117d35d62ab8a8a9ad306b44bc87a2830f0b240c34d09871a0a8497480651a1132ce032821c93ff006c4ff4ad799663e0c1ef8ad69abb14f49c34d51808a22d2684c7170439279e2b189e69967417c83283dd1f01323e23091b498fb31448a8847522ad3146239847722f1310e51c92be987311cc4b94c2f92e611dc9594c2b8d6615324ffc01113fd306ea4286730a9930562a1827a97f7073c49286f51ca52e5e2698d04955f2b245708311155d2d9626684d91a111fd63fa84cd099e2b8a5aec6b70a992cee837906907b63e3259bc46d08ee41d2598c625160f1d6c9c34af3a1ee11ac8824ac1a03a409c23590208dbb1b742844aa9955211cc23a92149553483c23b9236949f11c485d4a4d8c9e0f4a525ca4b21b23e7c1ed90e29497292c1ef83d91f2d292e7ca83dd21a1292687090d707b63e72523c6750ce21532263c151098d291613d8a438a860b622e1c5c30a112906065843e947f113c1744a3da90a4eb251cc47708ea49fa4e1d12b226a0f6489649019202270a51bd12b226611cc8404a3581e61a0a519c62b0d7528c647786e6945f0a94516c1ad037625e409b44f18bea22e4278827a94573f4490183db2409126e7be904d07b6413a035c06b093528a604880cc944f074c0c54a21a09e0f7482a4a1f8e161c743074a1da37a46e41ec91ba94374a5450cd6191fe20f647fb4a17891a0f4250ac3d9243d284e09581310385283e085892893e700844f9923e941b162444f4a0b93e2) (q (ReplayFast.packedGroup 6 0x537c2039301087a0bd471d8ec3174a1c9c26e9659116e2bfc1a6813f283e2efa17ac45d1412094c21e910d2a6a00643a1934504fe098c17a474396061b920adc15b0e72282422e80c10877235430742f5ac862bfcb6f415b930a4ea4504953508ba094c208809d221a10ec97e972329be4c0471d8ec302b610f45d2415ba526071c39395d909ba214c42b87830eea5efc5ce835b2d924b6c31886e5260a2e3c5cf8385017a19840698e3507be435c8cc924502b60bd4984443b88ba4434aae89852a6a094c97e97230dca006458184a10e8610ec4634b03877e4c2cc0084392586214441097f716060abc7e08b9a9413117469d804b141252ec0458dfc9a7711741298c34995f33d465783111a7537f650f8a128d4f0344ba744b18d4e12c26d3c72d2bd232fe3968680929f047c4a74aa98122284a492cff70ec91b9696f8a7a88bb4dec060845d09034e649ce445da6f6092ca9a858b08ba041c08692cb25c22aa41a2837506b60b847bf86e50af61202372c43d210e369c98590430dca4b7c37a8661124a18e465f4da79d864a4c71d8ba5173a4b7c31c86ee8dcb4c2c37296d1039a2f02240d3cb2c0e5544bb395350182369c34d8713090204e47ea8285013a41bc6fe930b25be6004492c92528fe2f1a6fecec31bfa2e926d3c4a70926182c306850920be096481684c5210e33846d38f62a05b52c427c4aa9a6f6092c22e8107021a4b2c97096070c16463497b845d155218349bd824b020e043496592e10c164634298960705065f6c97182e50672264a554c60b26f6092c22e8107021a4b2c8c692e101ea581ca9a860d0b1603047bf828b05064b8cacb82e5013a0cdc19c8481087a10442038509283e19648438aa919c22e948164aa9ada24b2455492df16da4f0cb1f86391c754b265158ec32cb238ea8c6d7670eca362414582830af2208cab4445d88ba1a748c0c7a303b6129a3e7c9390f9d413e57d8dd3855e294264ed7ff14d91f3e2ff87ce8dcb4c2c96f95d72c7e2f0222ec45d193a4dec1ba955d0c16183497f835b130a4bf4a9a86e50af215ec43a93d505d11b9612597670dca2564aba8f7f00462e84827841112e53276aae860d26f6092c9e78875130a4bf4bb3860b05c632744ac80232ae1327619c828288bb55749bd824b2a6a182c306845d06ea0d6c97f82e92aba26144ac95751efe03a478081db23191b963b282e888bb55749d4824b2c0e18349e785310af215ec43a93d505ce11746c486d30d5a10f435e898525fa5d9c9bd95350c1a17fc8da86e5004609f41438407210e36dc515902d0baa21a49788c9d2d9a374a64ed2c925a646042398c9d21294f569ea93d9887a46d29ead5750d7232529e7c76505d94f2e250843b079d301660f8c47062230129e0c1db0f454ef644f86e2a76710e4bd14de79286070c048802c890304c45098481128603146f353af887a129a518c73914614e9e5f7831117d54e9651692fca73b0dcc507406f90ca01ba9ccc10b26ed4e5e5239300a70b198c5de537b849654d49bc8107021a4b2c8e25379849630d6a9a8985132d300e6018c35062230629bbc0b101564dae432939492e302444b853698baa4ca448f5149802a45229adc0b3015a219275bc12b11b652ea33fc67f0aa63ada56dc3d51b0e006c0aa4323969a33cc26b8cfa8603296c56d84d715c5006600c830106454d4631c8a70a69f117c7804a31818228c29a6c8ef26594d1e2478962a68303042f54fbd848208ac1218fbca6734e1c78052b386724aca874c73f0182189c87488e8a66b0b44002933386b60b92315c62b25c54c8e2dc8616895b29dc5378a7d095a29b298cca6f28fe29da985ca6f14ee52b453e51819f7e08b48c04aa994de29441a68a7c949f2aa48598a4f21811f163e28e9f2b4d006690880191fa5398601e8e7a947b398451e40998b8e02644ee8c1a91af137446b4f6d9eda0bb2982c2af06222e2a581cb0328922bea30bc55d0c2e4cc297fc8cd2f4d44262f89108a5f309acb6452f782d24b8a970d76727920b6c14192e105154b8e172959305d94b8613f84492ad14b7e5e282af17314b5e05a8050a5a7463c1168fd6a59717c448252c99fa608b48c552bdaa9207ca93bc01d24ed4ade60496ea80eb0c7403a81f2a567171435d4f678e2e3d9a945cfb5251501ae0358434a52b15ec21a5293afba29ea7d2c57b1b0d281e50381c29eff3e7c7bf8fa4a51b21d42a6528b8d3a0f3cae38583061549ee2be97c8a4ef006c0aa8840a4db5a049c046478b82171431f464181d20b62291c6470a461902933d6c32271493e26b8ae8a4873f6c3628fde96db0a5426c8b6ca47f11a49214ca5aac65322506d5a5141917866528d0519fa1784666522d8ac24b0290fc45f12e5486661b8c19069a2c6a871d1a7266106060d990e282ef06040bb81c2a08f05442644ff78daa21d2735c02d01d303a47fb45898bda16224cbc9972be125ce735897308ea411a902c7190e161a62883d107243143a62e28284940f26845034363850a0a2c1b18e5e8d931b2490290e88b8724bc1ab8e5e8b7f16fc2e1521d82be536a90dc8b91dd1469e02191a6a20f16548838d10a433441c5e152058d9256e423992bc863311dc18c5203866e4776ad882d8a3af295c5d650e584ce43928e9c5c50761473ea02937f0dd546f61ba8a0aa377) (ReplayFast.packedGroup 6 0x2f8e27d84ff0a02348a463cde1118e2f8a874c2ab18ed43462f895e485af008c16b827c94bb134c52e4215842a230a14bcd892b060a5a83cca6b14e229dc5378a7d14f64a4c838c66103a2394a837c13d0655418614c8a28a0bf3e4c866823f2105413ebf182ec8eeb1dd4805823d1f65410e47980f293b71c244ed44f183d613c27d4c095240530be060911896db30bc2658b6c9d8701947614b2f8a162cba703c6b725f135ee0da8d7a9bf315047d449038182240a6f7c035006200dc8178071258a4dd481b49e183da2782245c1170915061e1c581868cdf1c5433744bf8e1a12fa65ec6db1c0d276eaae8dee89e313c4b2a496d83da276a490c56512d90ef61de892098730e0c8684ba5997a2e92617c3b3185d2db61d98c3892af37e45b68956987b312461e84d7164140b65fe8a930566313212fd02320f211bc8384083810655ac9b9825e938300ec4e0501796220acc5914ff9a5aa48527fbc2bb14a53f9e015850893a300144e84549951a311415d8c1e89d31cec27485489fab081434e4fc7a9ce084438a88ea9f870acc55d49318e0a24c27dec6392fd92d8e0e79452967f2cfc5b1831116993eee7f08fd308d63f6246cc11d148e23627cfc2d912ee087a7b1c72b0c112b1e18a83131555115622a96bf158e0d1c53245e18bc233d278bc2bb2db93c2e030836e9df75dbcbfa8be69d870a6410b4d6f840e35ba61ac20711911fd63fa8c349553146c3a446eda49a49641ec92448aa72aa437691570aa6454a503c491091e281a6f3c0951bcd3ade01a80789bc72d0c6f14ea187b23f1a0f1c1e32d752d0ea028b429cd75cf406380cb07a12d0e5a18fb50a62594a722c34719ad01be037802c9bfb06d421a4de19df628126b8c683053d35be14d88c8986b30d456e4d3b83961452670cbe917c213745864c3595e2134c5744bfb968658825eacfed01a20bca57bcd591a2a0aec57b44f589ea181a5e7c03700823e3a243d36301a2121a5d7c1f9069e07ac14c820704ca39aa055c0ab016200b25d0d25524892e5e24789729727034481d4b4996922bfcbb782b92d7d2d0ea028fb511525cb414f4a35853e06d40dd8a34967b06d40d6818a96731a0c9744b37a8a2577a597cd570e4e1cc46ac4927818a249a584c0e912b11996b4e8cc10cca352a0bec17d02e6070a55fcac914b60d1c55f4aa98dda15842ab9284941350b4261493f941224fc5544b05893e0f42581c625271d2b067f3924507be4962554d76122ad28065009246941345e4baf9150940b3c2c5e749eb972e343a4abcb7109a62da24a0c0ef2df124fe238846522e524c638687150e32306a3e7c2c9088a1c3419e47758476091c8ba4743a6ee24a22f4d73327ba43d423590d888770d5479942e79ff24a5c93483dd250900ae2e2833912ae2562010c02100564d020b0c5ff160a2504538893f179e2f54a388bae805700843ba80c1202e4e9401085a5094a3dfc3ba802b050a54d434780c10c1623ec2408e5f02c2557407a84150996600cb68850f10a61f3c3c18c9d27c6413a0c2c5b70c2d058634780c111f60a1414586950bb2171487496491faa2aa4174402b80421dd406090171efe027401084a3005619ec173834f04b205840c2800d0f2e1f4c4438d6f07b64ecc75042e780421a3c305873f0a1200842cc80c10b3e1ac42d2868f0c1623ec7bf809d0d2a129425187752a6a5f0c240862b1bc2421c670980315fe5b4421d850f10a61f3c3c18c9d055e2cbcaac8b92852f1ac4264402b8e863dfc3ba85e9050a00842d284a3094a54d4145802b025604c42cf8599018212041ba835b020e043498592cb052e397c20a843909f20f3c358849b0bb203446b8402b8eea030424082e70eea54d401085a5094a128c2cc876500551dd601085a50d1e16643b2859f2f86030472287752a6a182c47d85d90d16042c1bd862a8eeb00842d28c3485cf00842d29535130a128c2cc876505ce4bf484342e7a69e0b9a2f4c5e90e87008439f860f0bde3b1c00c45e98bd202dc01085e90b32128c3a18f7f04fe17fc21c83cf080e36dcb1891b30ea91d0e010824b0d2a1a3c2cf8599094654d439f80c1277a3e7c21c83cf14562bfc47d9335115500ae7bf837505d24d3c01545e9804217a4388c73f2fa917a6388810b0e2203042f447118042169472293790d8704c475b45e9a6b64e52010c02102160084aae81d3275226148df93ae88bb36344b942f395822cdc830906882b71d0c76140218042056c1ba802108ba280a0f3c7111741056e22e8a0500431174129953502b617fc3ba94df087a10e49808a091f7a4a4c71d8ba51d86073caec84dd10a2214c3ec88210f0627ac0678021068a0d6c5ce87cf2a420bcc0f3893128dd008641084fb0e4e4a4c143825714ae2e7413186e5260a2e7c5dc97f7171e0e0c33085e9077e008443086c3143527ae56b97bf077e2e741ad828713d6098c1a697f694131174129877502b610f4a9a85ff2c86591c98580d11f7603447e98fdd2c020a2cb2083451d261ed42db87990f2a54f47eb87fd10da10149b785d51f862fec463c4df16111dd621e845d2a6a231c12994df0ee9231e12996431e2d1dd698092b68e872cf418a830f168510ee5288b3914d90bd656a84dd14b1056e22e80c11412056c39c843a82b71174129815b01ea54d4208809d221a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x480489389b723124c648f587b50f2a21b43cc87fd0eda1e443ce92f10446238c02190ad23fe060c2038405209647f4b4993dd08e646b48fc90af1d6617549cc852723e6058c8f28fcf0146001c100828d0562170c497937915a93f3e4db9189224e088c06882b31f9e38241a891f0a3e71ed43cc876d0086158c111800128fa0acc003887c9d67137c00080d102663f3a0c1d127136e462498c91eb0f6a1e5443687911002088c47190ad23fe47ccaee8eb3082247f423986cb09be134c85791e52b1a060c8d6827f0a8d3ace89389b723121ed43ca886d0ac647cc98e87990eda1e44400879d0446412c75989191b7a0acc7e784171c12583c8f85319936e46248938223081e100c206904b240247cc8fe91e3ad5e15742db808516221e449cc880129dd42b64db9189224e088c85691eb081e100c900904b23e618144d450ad8b1626dc1ef83d91f9e47c41268126936f26dc8ff90ad0c0a4802856d20123c6100c8f985b7224e26dc8ff82391d2642b28f1d127136e47fc11c855723d600343ca886d263a0f648f997cd23e142b6207904a936f449c9f3904b007626dc7e78237138a1db485691eb27ce412c4db8fcf01a2449c2019318a15b4f9c82589b71f9e03448938237001a1e643b68eb307b647c403693de9d67412c98c9126936f4f9c82591271d6609244db870900c2111c9d391eb0ac6478caf187990ffa01fc9e797b7008e17c4306920126de4c546c690aca3c7449c11a91e2a7cf4fdc9f391f100da15f41ea82e5262a378c047827f075252d485753e787b64f9a9fbcfcf27eb092473753e980c201fa9f3c40f23d54e9e9f28446a63326b48f952bda74e59e2946c15f1621025e04b89e4a49b1cf439c95f0a37f159434a8b252f4d4646355944ca02f0a641414ff789d61cdc2ce85a32779396e016820b05b1379e082959e987b0a0c0fe86468c93192447e41138e0a044a593c6d90da6194443a85a8964b1b6436988cd25192c8e2ae92bc962f1b8458b86ab0d5223f2590cedf07712c7621b8d6096375bf41dc4b19924e284a58bc9f90dc12c569458dac962300ec72d95e280d706ec03548eb924e2c444754b13987a4642588c7152ff610d257cc5650a1223bc77c4a53a99e019a47fc0052a6621da2a3c547164223fc21e8b2286f3225441e881306f123fe2a38b211fee077458b47898492533a2a5c1f9299d151e58a8b230a8e54d458b45478a96151c58a8b2316262c9c52981cf0f122c9418886611ca62c6a3c4c38f1bce0014a99454b8a962c5c5298b1516460ad457c96770d0708143c481211ad219c603e86828a972c54a9a8b228a8f2c7458a8b232a6a2c5c3c58855111e1ce45298005055e2c440078b252a9654d458b8739000a23fc2a58b13040a44fc3c486710c1e16840908d6900fa151a58aca53162a0aec58c4b1d94a62be415a8b1987362c5a58acb151626294c2ff8b19163a19dcb05913f202d2c6658a8b1314a60acca6e8b1116324934b054b15964e46fc5928a53039e365c42a888f26322c6c1a28a53039e18e4655813b0d462c5c1aa8b14a6332c9c42a888f163618e409d9525162d46fead18a5305762c5a130c5b904c13b7e8d38edea0f315842b1921492d715944b54a4382be2702502d54d1485231e4638a04895b12b49a08a7a895b29c433d843d14ee537c256953514de4a4ca2182c914da12bc53e8a6706ea280a256c43d0cf6537ca9a9319068a280c8df9079088a12b29efc57b2f8d4f762328528a77f18e49df901092bf07ac432827b04f21a0c4af53db8d2a24829eac4f703254f3e00a801d00fd2fae5f5969117fd4e1602e80cc8ce712343395297836a4a5a844c2e7149611dc23a964c9bcf422457c4495a6c612546f351d7a70a2e7a3e3cb0123ae2f1a291c6c50a461f1c97a53cb89ee1ba29dbc5c504f14eceb1e8c20a74b145c4b9539d88221ba2248c491160d4ace31392b30a113d7e7af8c24821f12ac0874a0d8dc24edc50649a38a1a268c37053998aba5084b57537b8c9e0f5293ed27d0c0a49fa9bcc36308294dde943901507b64a625c0c45f05d12dfe5bd8b7d17062dfc5bc8b8103a2556277fceff262937d66fa8254a6e7300c60c5349aac20b926a1c6d90da606e265accfb196a0c446a15045a08a0bb25a3cb47269148fe239923ea6c707a4036802ca69f483c1d690ba917f07e41a787a3275222fa784c6950b5d1dd63ba8f08a66b1a74988d7c3094d380616e8e00a6171ae49854c178622305a985d4b12a45291604a80e9066e2912984c0e9066e256297cc93109394bde16782e2a5df250420a52e18d8e286a231c0ef012e12f42315055a46642f40af9054a5a72e7471d815b14ae2e92521d4a904a10cb61968a4326211ad6a91937f04f61ad4260522d83e61a2491652c9838603a47d451a3812a0a1261ed70922ea08948d14b1f963e30f2558c66115614a5e0dd80f3124d4a1613582829b531c9c28a4b579b522d5a934cb2118920d2c6075261807e185a92ac0052f8a21da926c205299d480e9018a90a48b001443b838d0a11480e9778c4a98fb31f48425043818200b482180b8a37f29dc26c8a7ca367501c65982a0a31b2a0c5468a85152612bc548517996f62ddc57c8b890dba2e1a88cc08b0199306660c947f18610e961d183a524c13786234920c9a471dcc0f18639258d) (ReplayFast.packedGroup 6 0x57527bac6212aa138667ba96131c3149b62be926ca72f123476947db8fb64252864d0cb219211944715379a01a034483b534782be4032143c257050d4c662568a78a60b27244384d61882a10e46b052ed98f22f1c1558ad4a5ab2cbc9e9510587be4332881c41121952bae20690ca94cb0c0453284d515d5268e4d18414a1ff15f445450f98a7a535410e50a9913e1b9a7dec0271f7a3bea84fc23b2aad424e24784a6a0c3194484f47e38fc6424a361d1fd0d8523662ad931c8a8b151446c402b8e0600aa3e1d1fd0f853f169db943e9e3b1cec8544de78232379a035c71500d50d661ac8f1c9dbf0ecc76f433f85360cfa7d4c06520c103b60768fa8874b0e9c1d24179818207e41a787391f8905be02580b902f247f40b74b6383a22d8a245c48b2a293e7e00d8f9e813307ac04c50f1a68e3632492c6db1249439e34a92fe96cb0c5498249eb96ca27aa015c70f005543960f590e4a1bb054c35c96c8a18313cc37450a98d5a589a84fc3751415424e33688d2a11713744a3d5d914ae214c12b8783128e0a12813c20b1e853e8e04e86689f3725c413c425f84be387670e800308d241d270ec46708ea40825d8c4671f352696b6089a5212611a48b949a588ce11d48454949892639aa499d73904a915460e9893288bb00bc05c92c486cb0b1c6de416d9e860bb2040c2e925b655d2001d09302da43c404090dd00063e8c01b910507be0f6c88190e70af60d94813841121fe117411d90c088bb16dc2ad81f311c61e443ca880110da57744b984d3091a0fb420b83ce86cb4414001855082db000c7d1808121ba269488183db21ce15ecbe68427213e0f3c1138405091a2db4471400382da409c5d8816d204e01140608003082243fc040845d0ad6424c86e8e1d06ca439c0318135025a236c0168949085e1d6c07490f90fa2060a1b2c45d220602041ec90dc82db424c04090dd220a156c1b290ff25da05b4878836521261174881808121ba238c1ec897321ce12342138e8e86cb145c1b2840521e10d96882909301024374021845d2206000c16383651b79394644f8520936b109cafd49a5a5aa0206849840321e2103487f9105081e409c04089b502d90206040845d1f46159c0018221044e237c84f455192323e8a040d3972632424c88280812d5e1e4440091030aae39420b6c0852d5e15440b6408181023e8c8499103044208a4785909e8aa316dc58884d727310b1e2ab881f10021e6c43481f50b264c72040d39722064414302855101a200c47f29318800726947d19379204e034401891050bfe424c11b89b52e321e443cc87950f7a1db43dc82bf051a239473a8003014614ac2d990a9010209f413c831f20820b1c0c15379a12626947d18237136a00d40f9879510da44142ff931d1763101c87849a5a12611748818bb100c2427c114806321ce26942ff937922092ec65d890e7134a4414024807f0442424c2ff9379a6f23a4c9cbc40f204d4de688285b72633100c8784bb1824e2ec422e824ca5db117488182392125269686e845d07b2440a4a4c45d220610fc2508e8f21ce0f6497290dc910f27fc03f445d88ba550486e445da20a04d409689a500f601f48498249213e1ed43cc87fd0f221e7486082210182387422e90270822236c87f802d27ba43e4aa780f121ce25240c1445d88ba269411090930492427c86087b50f2220043cb87d3110e39a409a812d0f321ff49788e1d013a4dbcb4990a912e24bb4250843f299e375c13c52ed934a424c124909f0f6a1e443ce90c104420eccbd684a721ce4e94101845f05e2060a443c67b09461294443843f0306238c20b845f16da1044202902721e236f488249a588ba16bc0d893cf134a049cad184a3094a4e1c013843f16da39fe20286ea88bb17fc306860b220a550486e92ed2632092438493f5088e4f3c81390932182437470e823511c63a4c2dc85b7215243c414c89e5080a39fc22e5319a20a550486e85ff213e4c6487885ab21254c66306860b220a550486e92ed21ce427c98c855b21261e7c2ba805b0446010c43e828d051e42a42e392db04f94c662ba805b0bfe3874110859b0b42424c860800d0b561e44878879d04063ac417890a90306189c9d652eda20a17fc0938d772126092487885ab213d4b561ef90dc9ca316dc0428b1127320fcc20684d721fd1c5e12687172981277672889dca24f188424844cf83760c2465942a3899e5c3a10fd4070546449c10f5295a4fe40341ed9290a49f1374927522bacb64a542d34125824a0c126d0c73f1b413fe69158ff9246d48ae96a922b08d6483a96ad2d508ce4832966c0ad00594646b788d388beb17d48c8520196a63c5c52c45c9880e17228fed1fd069e07e41c6838723ff554c0b251fd8e3a1c2c30791f9869e07e40999375004147ce9668c5c9e23183c0b24e679cce09f2414c8291e2231228f8c20d272d47ae01e92eca3cb5a642b28621115546b6060935aa313042c0e99189082253b28c4c1d329992d5e5ab97109b67087429e8640948f36cc5234aeda2c62bb27fbc09d05153f8e27586511fc5282e7fb8a0a9eaf4c7c3cc876d0f22200401d85b7010a0fcca1180a709523d5a893c59b04a942be2b4804ca15b08ec745504b8af63f3e2b295ac9d6716bc9e68020936f158401a823b03e5170e11295e08b5715742d587b48307)) (q (ReplayFast.packedGroup 6 0x25cc652823509de2dfa4f8c0610e12368443b49e987ee1baa4f1c2b51525102e2a3840b1ebd264e17392e113e5251635789f0842b161410a417385c6234c1678e66820b026c082810902e62c622ecc09b0bb1241e3868c2a8e97026c097874e8e3b004c01186708e331fbc3f587cb0fb22ad417e438d90a61e0c42887d9071a5efa389c64d0caa1532376c5170dd91c2e04d81d313c51ace1ba865105d919c661a89048c3344fc102871504960a9409086708bc7163c71a45ab8cba4c822bbd4df07e5116633e8d892982537ca2188d305ba5f6a219d5ed2d5a3d0a1f9c09b0e72241c307438daade518a106c35b04190e2e04d848d0bc50e2619b871f12d90e1e04d813511690d3e1fb843485af129432b41bf81aa06fa13ac1d311ed08c6700837a845708ac861840f0462433411590c3203609d4aa08f9284eb420c11b822b21862bac11590c3219e420c8f18403218d08c686786050b1609d482f9083219e0b5c86385b704623a4c80d42d78456100c8614275a10608ac86190cf081e100c206901b218e432c8f1822104523c2c84b42318456103c861422ba10609d4866822b04623e4c867860504720f6400690c50f2a161c4da886d11b2431a13ac2311f2608ac03084eb04921e7caed816c845f1fdc9b7422ba12e08c47c990cf04564334117860507b2431484185ab218e10cc21389b5080a3a3c33990c88457425c1188f93216208ac84187b50f221e741a782d7218a09d497d838884eb026c84187b50f22431402d8575216208ac3ce8eb12146080c17782f1215603b429d85772a4a0e1c1459569067221d42ec860d0a362aa421f8275284a325486443898136420c3da879100b615d4858822b0f3a080c17890ab1d62428c17783890516001401583870e8a14821c4d0b10456016c84187b50f221e742ba8eb12146023c10182f121560bbc20890c90c5a03c484c8fc508c10e1e1c490ce85af08c47c99097216208ac84187b50f221e741a790cf2f5a15ecb07869d082e0e1c14790a325f627a416b8389a23624bc2d590c6870f4bec1188f932c1e105c2bd90b113d208c47c9812705ae23fc95e42d7a1061ed43ca886d0f321ff43c88801008608c47c990cf05060a2cbed91a505ae16cc2e390c72bba22441f684d322050b5e275854d04fa1acc16b434fa12e0a34a678e092c1e4312118c23121050cd624f843e850300840b242318462441213bcf5513f509d68678517082210fc80d8417080a5abc8638f690f2108c611b800d0f22200413b82750462432a13ac09b04ee08dc13a800509d6238c238800307b615949ed90c50af6394213bc09b219e08dc006879510da17fc46c90c7080a432c47184710baa000c35e93da84eb0a2c11b809b001a1e5443690cf080e238c86395dd0d7a10449ed90cb04b311c40014231a19e145c2028411087e431c6e4901a841b13ac33684490c6a470410686530c962d720fec09b1f35070603d8136837b01ec03e814e836f081c6b841af813e1d2a0c5c15f01f90366201843481370e341c380d902ca287caa1809a81b3026c389870b07160e34aa187168137026c2c5834f03f21c74385838d070e0934788409b813603640c5828b013a4f9a0c5c18b1d0a0e341a7838704b2446c71187b51d2e1e542d5886d1d1a175420286cb1d21062e1c6834f03f20e1c8e28389071609dc13a854300460b64aa982e281b347f406c825701360d3c1c481af036e0e341c381fd013a062c1408547051e2fb45f783471dc903668fe8257013609640d781b7050607f404e818b0a8e0d3c1c4838d070e0a3cb498bef17da4bc41a387910f6a38a204dc0d9037a026c0fe809d07120e341428e5f0382105411886df05871a544b5423185862d1c0fe809d082a09641188e19066a0d3c12c87b50f2a21b43c88801071a0e1cbf380850b6e2c441f995dd02ae12a435e851709f10b0e1c683870ee507061c68389013607f404e82851cbe096401e834f0bfe07041618b4708b22c8430c87f9044621b4726931d1c6d0b0e2b2834f03f21c4c385838d00421e7c34a8992838317fc1c68389013607f404e82851cbe030412c803d036e08842d085a503820b0c30c8459052e0dcc21e84828c33238cc048e4c88b30d3c1188e190b560cd670184771e790b0e79c81fc838317fc1c68389013607f404e82851cbe096401e86bd2c6e07047268e3704623a020e0c34f0f6a4cac70c409b83fa027406083890e1606bc1c58719071a0e1c8e288770b4216942cd843d08720b0c20a809b04ee09d419a854300460b640e084ed191d0706bd382e881371c4c0e081b718c2026c0d784a716661164162c07b00fa00b2161c38d070e21dc8e2843d17ee08840fe83891cbe10144a2854706f61af472084db2d0d06f60de80d88527158c01e81f30f2a21b43c892f1274e39d20dec34f03f20e341c391f923fd036606c82e11c923dbc06c82db1d5a0d3c0fc838b071a0e1c111824d1d96481495b82f117520dd45cf8bab16ca4d4206cc34f03f20e341c380d9049a471206cc34f04b239243da87910f7a38549f3803d06e60dd406c96131edd03661a78e490446356c0fc838b070e18c416e8ead049a3b2c06c82f1058606f41628afd173e2eac149861902be0e54b334f5b891a129a720ce411eb63a442dc9398a7cf47f40fe53b781b203e29d3d31b0566) (q (ReplayFast.packedGroup 6 0x176c2f78c7b017e503a1dec37529aa1f3c1de8444871b13741c643f3953632140128c3519022fcc2ff953518da0ad45c896872fbe0fcc643886b165a107c085837308b21684827486b9336267454d80251f8251c41888c5f18aa0d6c22496ad204e57b21f9cc81153600942bb83f30b1623bc32c886b1c6930f662d8375082228c45014c3583ba10f43b94bf397e61dca60dc36705d92fcea92836717e52d0e2e283b0941b03a417449df8caa1934462495b96c64f0a370ca8d15124f14548425f84be013462d86e08e3f157471346e1887a1b8412f90490e76076c252956128c2551400a87a30e3e0954af8471f92b21c7c9f582e28dc313ccb8f825f0182412439d843d086e4b9437486e113be004c35494e3185659a487f904909e65c7c21e825f0e7603044ef86e90dc24b9400994e31856256c21b8a0d2cd20824af8495b89e65c7c0eb8c1b04be1ba439d86e125ca004ca7184031bd200541af81550a3a10dc4ad8b432cd130ae00292e910ed306e12f84f30e761434ad28f4d0f852ede0fa922c97633e3c7cc8fa11ef2478c7ce4bab841206e25bfc55d16fd22ce06888b297533e849a38f8a864f04f41934b7f8ab244e25aed36100062ec47ce49a58a8e07240e38a8484bf1cec27985670ad21ba4824843d06ea21dcaf88b331cf2088414697370dc214342a786bd094a0ba420784032c063254015825f134a578c3c8879525e221b45ae8b7f111243bc94f846925492dfe85391d108d247325aecef50baa163c75f4b3382660952320d08f0082454a04dc09b0c812cc604d8db2964f026c893421f8136087a592c09b1ca1025e04d809692e3026c4b84b1981362c92584c09b1aa12c1e04d91be9607026c5934af981362be257fc09b26f5125604d849495fb026c9844a4581362912248c09b09212bae04d92b295b7026c6fa4ac181364b22503c09b140d2ad604d8b0282fb026c0be4a4d81362c2250fc09b21e1253e04d894e924b026c4924a1381364bfa4fdc09b21cd27de04d8ada8133026c04c402b813600aa4f8c09b1ecd27be04d8d8c93db026c7d249e5813649da074c09b01d105de04d817692cf026c58345bf813616fa4b1c09b1835258604d8ef892bf026c4fb495b813627b236bc09b0dad256604d8cbc92af026c6c349438136284a490c09b13c9243604d8a4c9217026c6c14909813627ba333c09b0ccd210604d884091f3026c49048e98136250a46dc09b1211193e04d864e919b026c48543b181360ec245ac09b12cd21d604d89628f87026c4b0475b8136256a3a7c09b12b11c7e04d890c8c8f026c46d46258136189231fc09b1199189e04d88b48b83026ca6145b5813621d2290c09b0c4d142604d875a89e3026c3a7438981361c7a0cac09b03290ce604d863e81c3026c0704337813614220e1c09b038509e604d8b30843b08743d48f1c843b026c28d86ad1e3a21d42b2852083d7026c39c86ad10e905ce031884280db087413f84f102e604bc03681eb04c604cca92956105aa56f457f85b5094239ac4f941eb80da05cc0f5808f025e087413f813304f10b56b0397a684f3012c16f8d8910ca5494ab0828104325824b4097a729be0592036c17303d6023c0978f4300f60954125806d2f4e188430e93d912d504be0b9812f04f2095403d82d484f3026c0f586470c9623f2097c695043a04bc13f952503d609e216ac08f03d63d0a097c4f102e6087413f826305be4f9416a91932b7a3b0c030812f0f850b56a928aff082219ec25288c724b2450c92d85572ab505ce1c48173094a087434a825509e256f4857827f2a4a07ac2da82798bd605920b9c21d04fe0b8c04d81eb011e01141c4821d04fe04d4349868d0d2a0b542e081b500ba09e445a802d019605cc12642d58136098c19b83390e3e22d416a87168b83188c0228389011e07ac2e0802d05b20184be145c1aa8a0e2410e93cf003a188c13f808f013a194c16588c52ad2399c61e824c871313c410e827f1b12327c82785690aca0e240ed813504fe549412a95bd0b6a55a4af68219050116d6463827f04c62bfc2088ac08713087413f904f0aca327c05a809b0a6a0b8c04781eb10ca16d41c4868b0b8200b407480cb04f1170600e89ff00c23aa416c438981360e22278c0b7043909e604d81b51f52093445a421d811e598c0478279193e569c2788ee329ca170482783550bf2095410e45f981364f6a14ac9572a0a0a5469b84dd1a65170604784f129ca09e464f95a71b12159412a85c106aa3b8c10ec9851b12265c10e97bb2301170604794e504aa261477182e3059208744cb81d92b562cca278c279193e569c04780b312be0d7497b42798136023c3298279231213c48e9827a84f30374a5e86930d1a026c13c85c11d3d09e604d86530c96023c0f58279089e22e42fc8fe708320b8a455c4dd039657649a197be84b311cc12c468b813625c413e41b9aeb630ba06ed5a30d1627c406e82ed0d2a1cfc06094d50ca623e206ec09b0cda27c439f93e50596535425297c301820b7c086810b0d3203749f788af0b3e23a49ba86c3142622ac0ca85bf03721ac4b0e42758136074c46d82748d171a2c4f8d5f12e9a21da345c09b000a4f9416e866d088a1294be180c10e7e2edc2cf93ef0d160dec22197c30216128c9f2845f059619b422294d513e244fc785909b2672) (ReplayFast.packedGroup 6 0xee43ff879b136e0fb47ae84b31e610fb604b87bf1da10da604b8e430f7e393a0eac18b020a025c6dc8f0706d23bf20dfc18b020a025c0df8db91e0e3bf40ea8369aee6101c77841d5837e35e40c58efd012e11d4bc541bf8316025c0df847107da0da20dfc8e9031606fc7ae8e43008612cc45641bf91d2025c57280410f7e365404b80410f7e06fc7b593f51cee01145778f250a5a1d340ea4aef8182062c27e84fb1aee0d4403197ad1e1e5e6a0dfc045012e01043df80c107b23c94031812d026a191c0df802c95cb5e0c04b80430f7e386c0998d9491d3025c0c581051b9611c443780431b4922b62038f308f7f157c3df486f812e157c0828dd51b961efe58d978689673c8cbbf418b820a025c20884051baa36e46e1977f103e20043cd87f7261e367c0828da5020a025c6da8133136e357a082c09709661564082818b007a5e041dc87cd0ff62124bc387bf1e5a10147a247bf820a062c04b84b30ab21f3427f84fb0f7e21bc2028e050a2e2bbc697486f807a15641dc87fb10925e1c3ff88478f364c7c72147bf812e12cc082818b007a15641dc87ff0f36213c3fd88492f0e1efc2028e428f7f00f42ac83b90ffe1e6c42787cd1c71062e08284b3012e2b944378403081a3cc4bc3884d0efe062c572886f081a100c79887bf10de2b9408284b3012e22b4796978d105a211cbc3840d1e6122b6201886f95ca3bc408284b3012e14044748efd0d8a5e1c424886f115a3a246368b1d1e3a0fdc68f4c6d98da0fdc63fc50109f6346a636c4fd09f634ca474c8e915cb041404b84b30a0236f440f879b15ca4c7c7164c55a80a4642572c40d0a0236f440d88492f0e390c4abc5010d4d202640488e9880a3bc2404c5011c5a1a9e6de8ded103d041604b84b30ab2315457286a7020a14042028d9d1de1041657286a70a2e025c25985590a0200f4bc0847712ae20246368405020a23a2636cf151c160f6c0998d8490131404202848d1011255e27e84ff09f635242768d448a5b140427f852c820b2b94353851712ae030408280e7080a145c27d810d124e250c25b8e9909f2123421c839b0dd65ae24abc50109fa13ec7708d2a8d4f31544ab809709663bf41b4803d2f023d141f6803d0a020f6c78d84630d4e3cc2572cc5512ae025c259809d15ca3bf41b4803d2f023d1477e841508c631b478d4c5f88c63c6c27e84fb18be0fdc2148d4f0f860f6434b8f5898bf140427d97a117c52b96572809695df04cc2468d8107b63c4a572cae50a2e18e428084fb09462bbc69484391aaa311cbf282bb1a192b9628b84ff09f6129c5f1843915ca351cad182bb19f931564ab84b3081a1404721931f0f2220046de8c7e92af025c25985590a021b14238846708ea1efc77b84031013367479647bf8966025c36284cb0ab2027428087bf1012255c20188e892af140420195470a6a55446ce8f1290133bb423184148f7f1b142ac87bf1bf638b4362803b026635e4b8c88090a4f140427f8057046e0f24293871e8f7f100c28087bf11d3367470247bfa6ea14046ce8f3702660f746c044b3812e140427e84b31e0e1efc727840d1eba11d470d840326ea3cec7b58085265e0fba417c0850a0213f4bba8c5e8f7f12cc78384031e761efc2b38f6b2f22393a3dfc08509663c1c28084fd07de206c42495471c36317c2068f5c8967025c2af84b31e4a1efc7a7848d08c63cec3e68c5508e2386c9c78f5d1d3214f425b813112ad118e246842707a22f8c231851d11d11efe04b855f08d61f34bc68f3b105e10143fd86f11eb912ce01e80970abe12cc7a7846b0f7e5e32259c3db1b2a025c2af8c831eba145c2598477190112ce27e84fb0f9a34cc2598f3a9907025c27e84fb0de211c43fd884909c6057c640c1331c3531fe2018f30956b189455a939f091e12d419b4c7b9e060f746bc4c6d87b60fb262fc4fd09f65de262ac4770f9930d627e84fb1b025e5c6c54815810a5dec98189888f9b5dec40a95de86a70e441a943ed8266362a123c3ed1ace091c72543ed847a08ec6c8436988e211dc708436586d22f041558c72812f025c7bb42279b7a4bac46c40979caa025c1b28f0d044e0f6c794422787da376404b80350a02089c79f8dbd2e9e207c03b979c844f025c1b28f0d07be3dc42bd84272f9a10141e78e7d1eca123411388e308ca3d4a1f6c3ed0f222004bbf8c3487db025c01a855d2b650d961b2840f1bb10d9604b840312323cfa04bcd9907da376428080971ee255047868365080a3cfc6de8dcd103d0d96aa08f0d1eca04cc6c78002812f0fb46ec80971e1a10342018f651e7e478c11082291e1639f204bc3ed1bb200ec28080971eca10141b28f3e812f0fb46ec80970f321ff49b7813304b1025e1f687cc8127024c04b43ed87da103c78643ed87da30d62038f3e87db011428084fd09fe16dc1f6881f102e1e6c401800d04425ca44218f2900a601841e485751cf92fcebb3960709d65e9c2b2948d16312e463518cca8b53159434a85a880d301a41058ac0815302a48ab4b2d82663aca54dc46521ed22fe45f8020933b1a2c142499b807e54a20bac04502ea189a435c0c100fa01ec38545ef818210bc031870a8bb7421c2d2877288b30fccad1908707e62a6cad18c6d08b20aec641445987e6129464095a318da1cd454d84a32a2e31fc42895331042)))) (q (q (ReplayFast.packedGroup 6 0x20a25ec66b0d2621d424e43ff81ce01541d980971c365ebc22b93970bf23c94122c3d91ed506461168f588247039c02a8e1b08e63d72084c4fd09f614046938e2f01cf025c170812300aa0ecc20a809707fe13c4310938f0322030407382df2f6212f4145854681cf039c0a481088323149c0c8812300aa0ecc28084fb1a56105427d81910a02346c1ff80f5012e18c437c81a3033a1bcc2778b5b097a4f5c1a282448a4f0ffc0918055076613b420a41099212042449344f1824601541d9841507fe048ca238191020a015401e850109f613b427784bd16be24745ad8b7108722dbc1b48055076a025c09182df07463cb479d8ea5037e186c2e588310f1a17e42c68f36897b0ffc27684cb032203d404b86310df2068c0ce86f309f612f40b387810f0e1f6445386cf19be0ca412b8285189112f60c883ff09de13ec27689af236e49a21ffc19109fa13ec2808d2709fe351404b8a3b020a128c5748d4f026610e46a682b90b1e2f6415980d1191236442fd94cf0412159459285f88323140427e84ff086e06441eec4a11a41091616f97b08323025c0c8862109424e3a0c8c123086e03d4273944703ae37a41ee4123824610dc07a8123012e0b841ff852f03220914bd883dd8942025c31886f90a02068c0ce86f309fe345c5ac8d2507ba334a1ffc50109fa2c741448c26824712f4be684fd09f614040918d2707fe284402a83b3087e3d0c0318020897b12f40918055076604cc010843e897b114c251812309f6140427e8d2707fe2844098843f09e246d425e88411e8513c627e84fb0a02349c1fe8a1108a6025c3828715126215943074123812e048c1fb953e82470fdc213840508a6015404b84fd09f628ec21c83fb07f22ba46a682b917b2149c24e91b5036606ac091869509e20952293c4fd09f634cc51d83b3012e19ac4988d4f026615942c797b92cfd114e27e84ff09f62f8c1fb8d4487bb0d2c9eb424585be025a116c3d900ab041402a822d012e100c1229545012e55841ee8e051c36255c6ef43dd881a0f7461a852708a6390c4178e388a4f3d744178f3a88a713f427d89571cba3cc43cc815f1096138a1eec0970ad24b9400a83dd1e62390c4ab8f5c87bb025c23484530ade18849c3848d0a4e0f74bd289571b0115be79689571e9d149e79289571e25114e04b8d671c7e0f743109387091a38ca122cf371ed6255c725422d80aa100c02a8105045a3cec04b95611c0a1034798815f048a360406880010eda1e64b8c8e38848b551404b422d812e1034ab09545045a20546ca422d812e140427e84fb1b7a255c40d8ddf1c8621240af84e503171af42fc405580aa3c0c082822d0d96398c78382451af238b478397190f221e643a68763031509166bb8eed0a5a202c3cd8e2d04465aba116c10508a6015478184150afa025c3b280971e0e5f3477682491af238b4018822d0f221a543a688f90d7a149a116d7191c59062e731852d1dda4f7c6bb80531af200c4068822d00f10156783810500aa1e5c71696af047a3ae202ac7bf1de23c1c22981050c0a062c6bc83dd01a2091477684272f9a118c73180550ae21e9c3d08e89051a245a0c5c84908a63bf4082818b1dda38b475c856f0a0213fc01d823d03ea1e443cc874d0eda04cc1e4921d1bf51efe229941a8c9f124c19b461188d25dda0c5c4531dfa041404b8f0703163b6436589b50c221b5436d864e8d97114c20a46119d72025c28084fb084e5f344da8e8f2516398c6c4849f195a0b741788e9c88a7114c78343398aca183419c85b50b59114e404810486d35dec981958a831713f427d81630d961392082c0970316367c08295611b7106fe30d80df12b904160828d5f031604cc6cf4105812e04142fc83df1ba1041635e81bf1b4a13f427d80430a5204143fd83f51b9506fe6ea809707660da40df856516890da604b84fd09fe184431086231b8e36c423280df1b96114c202882d06d2370a0dfc6bd1baa0ecc0c58d9f012e06fc6e8869505c22cb46d284eb0442010c006871f0f2216cc3a6854d0afa15ec6d5852d1b7d06fe35e8dd50ab6025c28084fd09f606fc6e384651b96101428b84ed0da6370c51d8d270b9e232c1d8858f1a9d06fe0c58d9f2aa20f646df418b81ea025c0c58dcb037e37442b285f90d2a1af46ea83ed1b725514201825f1b4a370c2ae85cf0bfe10fc4c2922a87db13f427d84730082156cb7f41bf837e36fc1f683d91b710fb604b954507ba357a1b4c8192efd06fe0df8d5f00660f7c6dc84031b8636946ea82c72efd06fe0c58dcb012e13fc27d95451b7211cc44287f710565ddc6e3848d1d1e10dc697418b831610346dc418b8316025c2368dc70c42145c0df8dd10aca17e434a86d30db21b7c25385b509d6123c46641bf8a2e025c1ef83d91abe36fc8cd848d0c520ec4253418b881a36e40208105880a370c2598dd4812f04140c581bf012e10346e54097820a06fc1b48d9f1baa062c04b84752ee6100c6e14369820a06fc6d283690266357a1b4c105037e062c9ba8dd11baa100c6e1977f2f1e207a0dfc40f0317041404b81bf031636e47838e2d06d21e444db8eb886d3200420381d5aefe3bc20c5c1d5037e062c04b847108d63d747a28e4306d21e4440083db2efe3c6c2318f3086d326dc76441d5831607540df803710de0da404b855f080e) (q (ReplayFast.packedGroup 6 0x35f46b382470246362c00687990ffa14a49ee84731b0a3dd46b1419d844e039c041819d2f0a089c04180e7033a38cc02a86c10f321ff41168473034508b60738885044d067602a81630182011404b812300c6101cb948133005a088409a80d502ba0674020822d271238e42598e4e833b015406080451c22377c7058465033908b62aa86c10f22555c40084731e625dfc7ae422781ce020c02a8f211b22392c0918063008a158cb948f59026603040b182211c2e00b4239979881cf025c113954501cd089e02a8097215e35e20eac40f1dd9068e2088f1a833b020c02a850109fa13fc20385290fee2004415844d001603541f7802d00c63c4a0c8c0c11e85020e0c88097010617e435e805509fa13ec208819d03463d74aed81331cee386c296847307ea201a0cec055082206441ed8097010617e435e81470ab606740ea852d100a2064bbf8d811e6204cc1f68e0483ab35b4736813307da37920cec0970d2a1594aed857d1b02169c2ff85ce8323025c04186950aca04247838191103e205c3cd88030a5a398caed93cd1af2088471680350d11020e04181090339020e0ea81090106039e7818eb91c5a04cc6fd86c10f2220040c8408380aa07540a383d90ab63cdcbbf881f102e1e6c40180e70a5a39cc03088430106392a0eac1d507b20f6c6c841d5821231ea0d1c1091e0e0f6c6ca419d848a3c1a0c8c055080e07547834163811602344904147880e0152091c41100a904262078054820b015404b810505be103c74e410580aa103c6fd410185be3aba073c3d90a5a025c07397ab2bb604cc6f240e78a5a0f6c6b680e707b23642073c0970aca1a549e68d951ace0884021868881070884af0405582121014091810500aa13f427d81470202020c0af84e3108a212441587fb0c224dbc0848f2508c63d3a041c0830a3604240738055012e37fc213862f02c6358c1ef8e170aca1a542bd97a30b4e16b4249860b15f10406082805501ce025c11681011c2e386c9b7819d0fed04060828055007a140427e84ff09f6057c2718845109a21243a6877f0ff6577c28f83c9001204020a3c12300aa04140a381631e360f647ac81a30e9a1fdc9b78f5c82c7020c28d8109012e109c03195f7264a2c14486863f1a321ab432b41479b16390c0738e1100aa158c0a38ec9047657820a3c123020a2cdc02a412380aa051c239846d1e8a058c78d819100aa051c239846d1e8a058c78d81050246068c423880a8347025c1ed852d1b16576c736414781ce015404b8e1108ca382c0b18dff045a385c0a38845033b1d341ed852d1ac6576c6f2416388c604220a3c09701ce0154708810502120ecc27e84fb0bf21af4272812302c637dc492837506be377c110937f052637aa084c109028d05762468e8f085e0e2a0a1c46d2eed042604184e70106140427e84ff086e0f72041c0e700aa041404b850109fa13ec041810916d2050c1da819d0346120c27c86bd044e05747028d9d1c35089e2808ee71b3a3b720d1c147033b042427e84fb00aa050c0418b690a02349c08280970856109c202819d02be10a478d862108c20f6c07789211b1506760a1810909fa13ec02a840501ce0ecc0418b6902c637dc2808d2707f2109c57484391a9a0ae45ec8a3b012e37fc70883d9052a385c3248958828713f427d8d330213041404b86310df214040d186f309f60674265840509da050ca238109044e346c69e83ff19aa10e40ae8add0d9e22743ec832904ae3152113c19d09da10140738105012e089c7028e1b2ef616dc40085f910d255b470b422782860674202805507660414bd7846d1e5a255c71f4109828606742028083020a015401e84fb16be04241b4846d1e59050e0ce84ed080a020c04b850109fe13ec220822716ce2d6c21c82c30285089e04b819d09da1014265810500aa00f431886ff0df21bcc27d822718fe34f421c8add1a720ae447183ff02ba1b3c45288791c7212cc3e685550c110ffe073810500aa00f470284b31c35089e04b819d09da101402a81050a02114c5f183ff087e17fc11385f9091a3cdc1ec8f1288a701541da819d09da101421c8453096e039c02a83b3020a025c871879105862004bbd8f37045a0f7c7898d81085e2482229c10500aa025c2808e391c9e089c16186051c9510a602a810502be149a0cec4530bfe020c0738055020a140427e84ff09f610e45ad8429097a06749b78e610fee14ac415844b1c16057c7a2419d897a140427d808308a610e45ad816301ce01541d980970c621be40d1819d0de637dc2788d2b27ae137c293c46d1e8913c628084fb06ea30a225ec0550766114c280843909f6020c5ad8c29082a058c5f180e718fe115c6fb836719d212f41ba8d2a897b140427d808316b6058c0738055076637dc5f1809709be5eec62f86dd1959058e073810502ba058c708442981ce10a40824453828e0fdc21f44299c36057c7ae414780aa0ecc20a408382ae015404b84fd09fe13ec041840509de13dc6a28d33021211b42fc8143820a015401e83691e6e3cb411697948213039c0828055007a0da4702408380aa0ecc20a84fd021213ec1fb8ae9087235342298427085610a40738193068a57140ab810500aa00f404b86310dfe1bf437c81a30de624240a1814719b612f46a7858f0d02222c44987d910f20ca47b182b30b72) (ReplayFast.packedGroup 6 0xccc0aa84a9010e02a41e485d310d221c4415876307ba3ec47d582f708d6112a1eecdef00f2034468143c9a2be0e2e8aa83db1f6d021e3aa838b0206021a1c5cff11d6a238a1b5c49b1b6e3a4cb18423184624dd40b782490b4a168421c843d0c161834a9a859b01824d3420a8fb502560304253894f0132153414283fd1dfe4e7c1b58ff918325a1c90c820702890dae18589d71052121a185d687040a300a118c5a511f20b84518416f825604c432380c102de01947a1416f8b4a012c0b780b7026210f425397df0256191c4a180e126c6038432385a10b3603043068411080e281c24e92f9139e46e4337416f825604c432380c10d8605bc03288c080d3019403441fd8042039eaed86950aca039c09987652c0e4f3c16a85ed0af2267c492882305b20b8a073c43d0bf206540738a3107160b7418540e7abb61a54aa99535026a01ec03e84a7023e1a742cd82212a8a03042ff85652b520dac50995832f4e327c18587210e0646d4073904f14a60d140fe835b06e61a2c14a82852d1a02740b18bf9027208c459f9417195d08c69e8951b123e1d543c885b90f7a46ac8c188f1239507f609a80c107923aec0fe855104610e2e2cd80c10d2a159439c88cd15f21884b8191b48617576c34a95532a6a04d403d807d094e047c34e954501821964382870d0e2a123c50982e301ce0dd41e4838b061609ca1c5c38b14250f260b1904287170b7407786310b16358451a8c030526269460284db278659e21bbc6bd00d90dae2d297de86d30a2c194c06d05050c2e06088e705871ce40ca829d1461065636f8c3d03290a7606086950aca2be44b082e106ea0dac14e86bd04420d142ff8695087a129c247936927a2306214ec6bd044217fcb74829326d22632139d137044209cc17090be84e748d434a856504e60a4cad4958323c248bc2349366852703bc1ba854684e748d40af90572dd2279c90942718d2a1ea473497cb160d09162af8f88843f023ca7241b99e2e5b5a0cac0ef1fc6237439c84eb037210448a48ee329121ba4373843d087206542b286ad094e4e0c3e1811f25f106e646e84eb037246847cb85650672103458c821f048a554c01082e300f601f40de82cf005a592c4904245843e237439c81b9066e3e5c8d085172f9e19dc2b284eb163203bc2a386590b163f8c31886e10672103432685b50736092413882df059e3e7c028802d040e0912138c5470dc209c4122cbf71c6a59e210fc8dd0e7206e419b8f972342145cbe784970aca13ac19c864d0b6a091410f8131080a31844b8875b040e3d0a10fc8dd0372468419c824504921ce419b8f970a2e5f3c33b856509d62c6417189850e9e007413985c7043d091646e873903720cdc7cb91a10a2e5f3c33b83392aa60b8c3a7840504e506e67f188dd073613ac35586af0d5223bc12286e90aca4f340dc91c4848b13ac47786af0d561ab407788dd07361b4c149824513ca04c41764293aed24712139c73911ba041c4af8119003a00540778547073626947f1858b09d646847cb85b5066e18c42b287650fca132c28b865918c2129c3708677091e124c171904705260b041678273180a2ae451542938a2e0b0426584eb00f601f409a904712e200b420882cf051626942a3818d0dc209cc6028ab903fe311a139c50f1c6a214462093ab29ae304a123d2df056a43a2122c7392eb2091c08681070489091e2be873909d60bb4171808306060652122c57d043613ac01688af16720254139808312860bb2116d5f102ca098c141418f90d617f2080c42d079d00961468025117103be08080ef0c9a0ddc08582e309ee042c0e9837729124e840c794cd2746191c04d804511860184185410186ee0402113d3a32742063c435405580aa3cd20acc05502b1075602a9538837f0154a5b41a780aa069a0d1c05510c1067636d86d5066d063660f8da71845057603087a30431051e4f0887a8287074c0c695c5036a21ac9d441238e6e2c5a084c29d13e1041654682b51705040608593d481df0ddc9e540e7898a06cc9d481c100fa274a04bc0970af610e4afd8fb50041025e2b384392aaa4e0a041c5650c7e153202ac12301ce020c04b85650af61a542d380ef01ce0304041857b012e159402a850109fa13ec203843d0872273c6934083810638cc04180550346020c02a80e7081e3bb40218f25012e1a540808f150c42051cbd38f130d7a563a080c08300aa103c776809727ba1fdc4158143037e37fc16f8ea281cf020c02a80e703aa020c073815d1e41039e084810501ce01c42808123033a089c7ac8ecd1e96091c23281011e6e109cbe68251179104060738ecd215a385c04b87d10201089e0ae8104833b04140ce80e6821304140738109033b0f7c725410981ce01c4084841b0ae5042608280e702120f7c7664109812e4e5c08280e701e200343cb83df0fa63abc20d80ef121e39ca082c0e700e2025c27f810902463c0c7168eb91dfa08fc0828ef7091a4e5c20d845f04a2398ca708e9d05e22e8a082c1091e06039c716823f0aae06740848f0301ce38b472e8791105606fc082419d81b611a4aab40ef8246025c310848d272e118c22d801d01de504c6c483d482bb0f7c073c0e70106015404b84fd033a35cc75e8123080e3b240998ec1026a37cc0ae84731da23b1478f9776833b039c0418097033a))) (q (ReplayFast.packedGroup 6 0x82000c43900024dd406685a10b36088406085ff01461034306860b081e100c04b802f258a02647d98f8713523ff204cc099204643ac48c908c8133166c11085ff057e02641d385b70526218c292817d206a45b48ad8dc5010a036c02b8768813303042ff92a70132459215fc5590526459444c929a852716dc98e886310e205f4b0a903484e716cc4c182e881471034066800104e64dd4110900d21fa00cc207840320ee4a9404280a30ece1d8403c805300ae4e0c9484273881a103c9bc40318b4216940608af90e72560a017cf4d06d5000626585a10b36030400092e5002a1834305836a80031684b7480c109960004318934d26ea166c201843d139e050c14a400189964dd42d085a50b3603042c58001000600c4305860d080610f42fc8af9139e129c077839b146230f432c8677134a0d14149818d26e6136c9d884d52daa32e2000c02f0002132c06685a10b4a166c06096e925ca004400a82bf0062182c199860d0bf2020c1cd8a31187a092c2d982c304e641cc234830a8587033412585a5073617fc161830b11ca0bda199c02f01a2000217bc46906650afe26585a10b4a166c11080c10bfe2e4c306860b087a10e41b584a72706047c97c85b310c6034483e429d807e0bda017c40f005e132c9ba80cd04420a745d48fa1202a3e2c01c84032002562c3b6879913723eda14ec5ff019a00bc14e937504420f7442d82bf10e65e747c743dd9f72478c2019002857f17fc066802f053a057c23a930510b50a769ba82211ef23e342ac885b10e61e6caf08f7a805f132c9ba80cd044217fc85787e5006200bc14e82bf1ef23e147bd846901b615740f993690c2e4c1c3c8852b09ae114215fc4cb07ba057c15f8fb123c6100c7fd43dd88062ec215fc46901b61de46f884031f5d0a762658ba9200e3e847c58fb708d227244e24001819a0f7400083e3215e1f94017829d200e0afc7c543e3819a4dd41ee8001087a132c2d0859b01820f8c1fa924f07da10244e743f587ba132c066937500022d741fa90071f42103c06d876b1f150fd61f180cd07ba0004265937516ba1b140019009081e036c3b58f8c87db132c5d486c51f1a057c00143e38182132c9a68001087a0ecc2c58af107ca204442b878b2a6a2b52000c001053b183426583dd0b424b94008860b0b4a166c06084392706100c21e89cf094e46d43fa95351b5a52249a6829d187a275a1eec4cb0b4216942cd80c107b9000626585a10b4a166c060800107bb4b9400a860d2fbe0dae50f89ef0f86266424789a08063168497280150b4a166c0608ed323ca560c2478739033a42a2000d375019a000401890af20e640942348a8918b60f72018c221081e387481c902520fa4b1417b907280034dd4110803100020afc1f6836b01b6057c3b5436b87da088400190910ac2578c3cc876d135a100c1b543dd87ba0f8a1f6c46708d2000a1f1cae314b6137421e8adc87bb132c21e8dcf0fe90afe9ba87e50026027411085ff07ba424430081ef214e1e643ca876d0f7226b415f89b321dd0f7606d815f08d21daa000d37522e243dc0af8c6900010dae8b482f721dd0cce068903285ef26e43cc93650f2220ac32292e709ae4c320bec0d1206905be07882e8819b039c12485a5018255040be807d00f654d409980cd02c6104421e802d0172089c174834501e225cc99a9372819b04cca9a807b00fa05f40739541168e182c30682490b4216942cd8221018217fc17482ed0a4215342d9836b0efa248419980d501e20bdc25080cd02ae1544202816f18060bcc6528e9313362c4487742f78b361684306860b01ce04cc174824902fa14841b582ed2a6a169417b81d7094d0dae096813500f601f406093010d060484164870d0eb600b40498c6085ef03042cd85a10a9a169431e8e57119a0dea066c60b0c1a039c09982e90a420bb4a9a807b00fa05f412485a10b36030434e877d124226942a383330f1e23bc9a684cb0872039c09982e90b361684306860b00fa01ec124869d05da14843be8921066603c40119541094254d40be80710b4a08842c5960f019a0a840b78a3d13ae301460183a50a1e0bcc42a80a1013e203c17b83e286670304290854d005a1d3c483964a85ef03540788ca5137e46720bec60b0c1a039c12485a10b360304099813505ee1a7417682e906b614843a78a4d0a9a008c481817c85ef10f42d284a6832b41043a7417d88724e120b7c0e705d20bb407883451e02306204cc0830b662392043cfb50c1a1694bef80870b4209240608985275254d40b780990a2e10140be870d094e258c4848677091e16cc26484f918b608842ff836b06162f544eb417d810e09242d285a10a2e4ea44c2860d2fbe166c06083370d6223bc253890909f102660b78087049216942d08fb50c1a5f7c2cd80c1082a02642df854d087a18948da4099882a54d44c297df02fa22fc28e8195050a02642534195ad0e2e5c253417da80e02649d7416f810e09242d29535130a1834bef859b0182162c318808302de10540a185bf0b8e19641429407134a59e445f8da70a3a2fda0b7c19513f5021e2d28231010e065447c40878b4a5f7c9ba8b47046210e47da816f026204ac2d285a10492088406085ff0b16183428b8ab5094e10148da92f9162a11fc33785b31f5225c44a180e102fa2bf47a182e500a6) (q (ReplayFast.packedGroup 6 0x233c395839b073a53c45498a832bce151c09e95d90dde18ec34f88510c6618dc30181d50b56295a121c037020a54d45c24105806e04141aa803704864d6462295a3189609dc60387bb151d09de01b839d020b04142a394f1006d090ea9a8036820b00dca9a8c11020a06360ee8036820b00dc0ec897f12f6311499f924d1362313201bc00501824714af88037249a063408297670486020c19c857d0d5e5da2121c18d020a5d9c12195f1006e471414e9759132e4d14bb480c304ed0a760c681052ece57c401b91c5000a004400d801d167209ec13bc35f04ed090eaf88037031a04141218005018249348e294e72ece084c041843d087214349c18eff094d090e0c681052ece265c0da95f1238a00dc72c9768831b00dcaf8924d2fa9041601b924d2be2030400282310c1d00deaf881050e7e47140608005031a183c39f859f0b3217648d989070b8a00da0c6c0dd020b57c40828bf5020a308c84d8c250c722a145bd81cf09b206342a386ef181a0a7495b8243088a19644ad429da026394c1908bfe831b0414612909b18462a140e7850b0c722dec8e2800502160afc95b829d0486539c221818d024e19648da8843279e38bc23042bf950a073c5bd8595277d041684d82bf170e2e2431c8a67039a57c41618105095e13648088b7910aa223c09d8b77088a19649e1858b29bd0b0e21e95f0857f0afc18a82c321360bdc185833320e20412199c1d70dba151a17bd5f105ee0afc18a82b50586426c28581d1231a394c190c65908890c2e5bb82b515010bde21e81048587278c61242bf95220ad4611429da9aa4ada139d54f091a00744f78697094d01e621f8fb500f109b61b996ab2fb602c446942458da61b6419b412584160492118c8ed0bb107ce1b289bd14ed07968ca923a835b461411491de821f08cc88840999cfe10fa04bcd431d4d022641b8128803f022400f87108113007c20780010c16022404b92fd036a06b45848020812f166400085d90e1a025c06e8cb28113007c0009806803f4d0434a84112682182c05780b5016e103c04480990c1617640008843003e0e1a04cc0c10bb20c84000802101320334315841924f5033610891ba8133008445d80c11bf2167c2ec86b106421a3c000947b043249b41418eff05b63a544b985da80cb019488c40978e7e03042f893fd25d223ec3e2408988723ed420797f9004101e6b07802080af0b1cac640379c7a09ea01ac05d086900c62ae89b90d8a5522017c0af04d900060668001004200dc01784391f6a0f22017c0370b4a015cbef80350132000421e802f27a2424c018402f8b4a015c01780cd006e2f3cbef80350b3603042ff8e7b0b66020c39c85f8806f1694bef8035005e166c1108563001a1e54436803700f2015c0668001004200bc044809721ee106c6ee4097aeda00ba044c0791b1e00ba03cc057005e03340008021013201e487e900d246a42b4958841b252901e6110802f001a1e5443685630b4a5f7c01a859b006f17e406085ff0d7a1ce404185b30ba100d608785a5019a00040178079012e5f7c5a3803522fe3edc8af8471006e0ee43fb882b005e11c42cd843901120f3c8b4847f091a45c430984ab089500d62ff8001005e01e404b810f087a1694bef8b47013200d401b81e50ff221b446c885b22d602248b041e58772091449f8f5b22c100d62ff80cd005e01e404b80990069043e2ff80cd005e01e404b8099021e0f6c01acfb910b621c43fe930f006a3e3a087c0cd000201e41c54097805e033403c80991f66025c059c3db22b5025e0178001019a01e404c8fb3006e1694bef91770b3617fc21c8089079e4594246893f1d0102262d0859b0182183421c83cf13ba193a03cc02f0442238c02b807900022d1c01780990b42166c4b98221001a1e5443685ff04e6174a043c25911c501e604c8079010e00d487e4087844200bc00687990ffa010c1228079013200d40014079844200bc04c80011886238a017c099000216842d2859b04420304017915524fe5f7c02b90db00f24a1c51c829d13b249e406a860d06d501e6017800100ae436c2d2843d2fbe026493f9155044201e48f49367094e11a493c848f006101e62d280990b42166c06086230a9a0afc64f4057813200d2017c099005e00d61189552805f00040438b47018202649a685a5087a5f7c06685a10b3608842ff802f0c1a025c044854d275a20d443888730ec61e6ca9a803522a23eac8428c7d22ae452c01986c500ae01e461b8cfb04ce0abc1f94089929e129a017c02f0002021c5a380c101321694bef80cd0b42166c11085ff0c1a025c20383a5106a21cc436879b006a45447d5908522ae444c8a5914d00661b140f28057021e02248a7875301aa0daa017c001019a10e40174087800202cc21c8087000207f2059c1f3016617e42d297df0b36030439c88ef0b92020a0f9c099146217e201ac1f32bc200d47ca40b3811e1694bef8099000203342d0859b044203042ff957d04fe02cc35e873901de0b742ea808322921174434840710560dac2d98b23229e4f448a8911d1aca4532059c2c304fe55f404785a5087a026400080cd0b42088406095830d6a247c8a88b1f01664daa161c5ff0f2a21b40c585d4857f0b7451842938f2e14ac3ac417da4d6226493940a3806a315a04cc43900020334208802f810e) (ReplayFast.packedGroup 6 0xbdc2148f7d1fbe112c13f8fd11f4e11347e980430bfe3f84363932b03ed112e2258fbe889b007c190444b9fa617fc7d38043264510a604e828b1fa63e9c01e8fdf1fa6158c010857d0bfe0dd4ac093310c2e1e542db886d1fae175421e81bf1fc23eec3628ce31fb510865ef8bc326264cea20cc6952f4d10265408bff0576301a1ffc1332a8a0bb2073c0e71e110ff634986d92b050c862b28320806b018c01a43fb887e0fec21a40d9924e03621fac25507e7000434a82d58aca48820f5c695037e0b54b3881eb0b5d0fc634a81bf0af615e46c4825f23690fb62bd92f287c713aca6c870a87bb2d8c0b58b50875b002c545416f875a05ba0efc55d242505be0b7801d2eb208842be81df0ace0c8433d83dd2272100c2069137225e44cc5bf852283bf0074223803707c644e4b18912b2952553c23f81df22610f8e00e9759044205bc1eec03701aa27620b7c16f075b15f40df429da69e0eb46f0416f802a500401b816f246106362be832082f704ac2be964502f606340008119023a06ec0d581e905d20f7434b8005053a1d3a1eec2e92f96026c82281c3a5b630aa0d9c9e9087d05ee2b2818d0afa591400081bb0642568c0bd418d8afa59140d981ab0492047456d8001037607a40c68565118a150c22785a6831b15f4b2281b30356092408e8adb000204640e1812b094a1a5c17494a10319070e2be9645023a046409580012f961c6a0bdc00511b630aa0b8c17102f6070a1e4d64f19ee34fc18a8bd10c320ee6b768ade874f010c5e743a5808200fcb15438b8a7614cc190433188ae379a197c3c108410b4634a829726ea159c17682e903da0e2c19882c905a20cbc2ec9707119622e4aa0843f0a3a2b6a1cec45f0d3a55d21c5c38b000a17621c5c69526ea0ba434b85670e1e4b9400a80dd0e9d0a5e00080a50ace0304305860d07160a5c6fc86b111da1c349ba840f050a17145758a3e852f0004b038567279a4fc4190860b0c1a0e2c386843d01824dd4201840f05ee4b9425391b5002a12fc3e19301032a07ac14b82e8871717641c0c5b506410dae39787291ab106be14580a481ef00e407b81ae86cb22c44dc435f808a25b21aac01d270d0ce6597851486030c0453284df14b90cce41488bd186101e69498ac700f10c862d680010b4d0c2e18582f70ace16bc2d3857d2a82092a185c40f05150b1e16582e8853b37042ec427784420292121d4a9049508fe0038eb6845f0114145418d8a421ec416c418b87060dfc1c08c96814f128c9c3407994f62b4c1878ab6806701e4aa2803280f318c4201840f006600dc03c9057244e00e4206923502be562c3b68799109e44da03cc40d0066103c01b807920a6488c01c85b72266185c3029541246501e603c9051014e1db43cc884f225d029e0af803908ea029c0058df1225d01e6362855925ea21c4439876d0f36213c815815f0072562a019c0331fc248f401b840d246e2dfc89c80790472550491d4033a27200dc019840d246e062c91d840f0ace41640af84032452562c3b78873247a2dfc8f1931d0442190c933418b881a48dc01b8557047e01e62019229081e4a3482c4037831600dc20690b2806f42fc0c580370822406201bc277006e00f42ad83b3031601e42ff80010c161834202843d216e02147f2931d1d02034443488711f2220043b693cf2ed6562c25481570f86120c7804079845e3e441d9818b09960f6c85a96610af610147e790b7031a4dbc3fb88011b7a105c03c422f845e092484a9081058e1ed2117c5af094606c49e780c10766062c14e827110024ce41174037813a062c1218f9104ee00dc18582210b5e3cccbf381271cfe36ba185c09d04ee00dc840800d058f1e44400829d831636bc20b84051b7a42da01bc0010e8a0a2c01b4277a10200f40c590bd07b242d420290b7010a16dc16383f1082e3ed43ed8e930bfe36ba121c24307be42f2121c3b30615062e0c58243217a0a7485983df07b23e4485a827708290a768408243217a08e40c59019217642fc8f18320848742fc14e8f912102062c80c891904860c8620190b6853b42040c590bb053a0294aa0828b21660c8411190950afa06fc52795808643021c49285f8853b0a7485a818b203242ec85f90810aba088412495e323c642543c890b700b615d43ce840304023ac4859828d2142021c49783630bf10a7685f90810316406485d81271aee08848f190b684ef420413b97cd0fb6238a13bd7cd04ed062e20790bb217e42048598043031642f414e8239265207d20c5d0b30086101c85b85b704863e449fa90950446021c0c5871e853b181414e430b8486420217bc00101490b0e2bd81be857f0304298853b23e10a7646c8407216d09de8cd8063080a109c4da90bb07a219cc23290b884e74fa48c94243a16608dc47183db216a15ec0c681bf9f9e00043b2418d8af63c04527848d0a2e040413940a5806e568c0528a67031a2e0c0e782430bfe2fc43958b75006e0014ba588510fb209dc1cd839d29e22e245bc915d0a8e0e04351834b283a180c09e81bf0cb2068a13bc243014a17fc5f88b770cc2090c0528a67031a2e0cba588510bfe2fc4395803707365494a788b8906aa2de48ae860303a9029612185ff16ea0a345f8818d006e0ae45468591057209dc5408313014a0e6c44a94f115262164aec854684ef))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c74592b906a24a645a395e10f321db43c8907d074607847b980711b1e238c95f96f3080a4ab4101805b1622033c25f80f72a6a10e41e2805917722f2c0ac919680b74a1c00687990ffa1db43c8817f20fa0e8c5a381e1255a080caef8b1101ee0f6402d92c1049246a2101c28f20f905fe02f8843044201149438b47026603040b18003005a5e642088c4280bf0044029806300be01740309299235215d40998003079e0f4491e82252a822d1caf087910f3a080c17881831d62088c8ec817f05d90f461e7806325324b0420783d9250d0f3e09980612352018c94c805d124248f411283d108060f3a1e8d23d044a000c5a392872bc23a2c3c892b90f3a080c17782f1030618b483543cf8266000c83e83cf02be4ab404289c0879f103495f43c7846a48f2147c9ad2559088e01f82230aea21f4af0828d051e1e448ec879d138e2b02198c55d2c3d0c3634a8d890b51037e1e783d10a7a0d5206ec0dd188a037c0ee80a5000a495443b80c31ad2081403e812111e9037e60380dd188a077461080df0622129462540df81ba31140ee8c21151e0abc1868547180e041425084a5186630ec6258665278e1b74626873b01be21dc05283452d9e1abc92286e30c3a395c33c82090499037e08b81c9072e07fc3f788390f96122406f846708de140a186c30d01bb0cc4ad18c330662308406e8a8f10ee301ca8c88551072128c2858c3b1cd60fac0d98c3e866330cc625833109b23084a929357151e0d1439e81cf189a139465543319866312c1e38a8f039e1444429888306623084a929357068a1cf4626850709cb1a8c81f43319896142c05283310622301c7ea84a686630cc41e38c3289b30e3c43b448b9cd606ca1e3c4db09b20f1c2a34331871e4cec052834509ca0cc46038449040a21da198d33b232e215444784e5063e1f2c41c8345020a07441c78a8f055e13c4625813b0c62037c61d83311866404c62686af0dc5037ea65853901be122a278c345231227d49d944e5871e5b3c60880ef069231321e3c0ef18990cc6285838f0e92312c38381d10a160e3ca3f80a510ee0d140778fd5157a301c33083c7271a052c19843c78cc20b3c198cc45018258fc05288770b1625dc33e84b2861b075c622419380025f7c2bb418182161d0a056c4f70302042c056818909de325417140ad83ae0f1c5e084e5032633d427884f7088218c40608181008a01ec4798d0d0216074c468830d299a0d1416e8d0f2d62333435180ad005a129c1988d0513d61b3ca13949c89ef13c40eb83c7178213940608181008a01ec27b88d105ba379c96644f788220602278c1d7083e307a0ccc89511161ddc3e480d303320bea272c10b130a075c1e38bc1030203049ad818e878f0f1c13b419383260f1e05b81808327075c2a4801f0303075c0c08373183d06060eb81931a1a042c5138181167a063c9ca83c701ce55140a481d329f259c467a8bc1094e16543d98ba5024e3bfa0c9c10b144e060459e81d7031e4e541e380ef0292064c26581d327f60304251868d0ca6192c34985e127ca037490d8aeb0511049605d8fa31679012e1ad82c92bda5ab4092804b029e3aac46144e38e1a130226bc90b23251316311809a82eb53340ba94ec897f10c42d744bd8e6a416a259c02d040e24121dec3bd08890dae0088fc6850f157498d41c1823607020dbc011036d03ae075828680733b7c01c426b8d6e09aa080c73306d5028e2bf81008087010c05144ab8c165c1a0d4c1b5035107960dd81e4820b0884082449d87fe48fc5d0449987662c8224ac1ed1cb507a60f484948923054c985430589d6291a13cca0704f108f60dd8b26835306a452241e5835612420b4c2c90609043e0f28169047a043a119c037093208f4119907e8933423c112909c892f5f94052447da99e05921d5c3ab09460f42234c46921f6436423290f488d32a1c239980a850f12646ae974082d33b6c8be4145814a05145f097132d8e051421e8be0828b2e1c2318b0d02d22fa42858ce1028a2ed4234847d17ca29ec09e834b2832027452b8367050d11f62318b0d028a2ed40b48be912aa25442ff89b088d305a45f48145176a118c586895512a25b1c2ff947114f505160a286e5028a2e6453d82b32a6a2f920a2c16917d2519c13196c7028a501a0b4c16907365fb20b4cb872a6a2f142318b0d17a6136c8cb88530f06254c1ba88d51b2605a45da8ff728ed05a61ba81690d5e2fcc7cb43bd8cea0ef2231d4a5014905160a280c7014a1af421e8979130a210c231825704c644b20a2c0c7037602944a9814506e65362231c28501491186237853e88bb331c7418cf288af192c32988c488a729b45d682bb1765005e00082548027005c00980111e85114606093cf0f3e1d2a218c69708611136889875d229910c619e81b102661a54252812d087e11342fd8ee9086241ac490444da79e0cf40d880a7094a1a5409995410bb2113435c91890d5e13e44b9843b004d113619e85d90d2a04cc9e7844d0e9e0ba2226c4a32f5a1a3c09a84a50d2a04cc98080dd13b611f4176837503664d7219ec0c10e7e1664000859f279e04cc34a868f0c1608c42ec8dbb0d620ba43a78aeb050a0372135c26b0679112e47f80a487f30fe421a442981923d0a17bc6211afd036606080d9087d00e68d3902f007242120fbc0210afa) (q (ReplayFast.packedGroup 6 0x2a400480e700821dfc07c80d501664e5c153826122b60f648ba42618efe010407c80d5015202cc004967101ea12dc09a838910860b741458a270a8d02ce054800900821dfc07c80d5001603f423682a70fce1e6c3b787ad1b4645b4898862328fa40cc059911705ba45041bb8352816701148b88261063e0b64b9485171cde36b498840a9801201043bf80f9001603f43cd876f01ea0ecc05480b31b463292059cc9508ee368ca3e8c51207612dc022838681531e6c3bf80fd08da11dc1d98da322e6117c24680a8801301043bf80fd08ee4edc3cd80f50766088400680090166060c652847708be12348be83d922c102ce3cd8221001a02cc3bf80fd08da0104153916d01f2002c3b7841128fa40ca059c0090f36088400680410efe03e406a93b7272e02cc0f6d12507b2447a059c77f008203e406a80b3001203d4126806105ba07b431081e5058a01f413a97db0a8d0cbe09a8971058902ce004879b04420034020877f01f2035407e846d276e0ecc0598825272e0c9e7d883df22dd0c361868ea11f990c361ed83df23dd08067e483df23ed02ce236847701ea060c05996f707be4022059c3b308be1234173400980821dfc9db82a701fa03e400480d50f360884006875f016609240608001044211b423b80f5061a15940df869504e214ec29e856d1b121514891910b05b208040778359051a06e2186c18322e60bb41ce835b06ba151a059c0410efe4edc15380fd08ee11b43cd8221001a000405942c38c5a0562059c3b30166060c8b9862d02b202a2059c2c3037e1ea429d853d0a822c1c05942a788e603f2121d7ad0485061e14289d08293101c21a40cf97a2033c58581d717be05245ed84cd14f2073c085818717860a9c5f3830d028a1444257863910aa2ecc4478b85027657b45d3430d819e2c2c8c48bb302922f6c53c81d717be073c5e8955909462f5a153c0cf0619061e0678b0b02d30db406e4149819e2c2c0a4816909de50d20b4c0cf16160dcc05240cf97a229e44a6894b038e0e340a281691766033c5ef84db0a22214c3c189b117ce0e6c5e19477014a02741ba81ae819f05a45d9832717ae0e340a2865f17a2055c0ed81dd2626061c76780cf17b6135499386a501ea2f9c5c287a306ea16bc1d783ff0dd9033e153838d03ba05145e1872f02ae05a49898bb3064e2f5c53c81c717a212a41a88be709be179428290a5114e209c1578437019e1d741978bcc86a314bc1ba80dc854f0e340a28bd10c722f9c3188b8503ff0dd48604187871a05140ee8bc30e5e055c0b4931317660c9c5eb865f17a229e40e3839710fe07fc3f88be70c62204c0c382a717b5061e2748375014905a61938bd717a20e8c5f3816917be4b441a8416987462f9c1938bd7071a051432f8bd103b607745e1887f069a3b3c352811d088a05a45ed870d0b0a054c0c343a3814a0e6c1d1438d894a2f7c4a6894b071a10ec1cd8bb313622f9a1c6ca79038e2f441938bd7094a2f7c26d850f10a220fc1c68bb3114205942458bda871b29e40e38bd1064e2f5c2528bdf09b6143c42a88392f822e9c1f5853917b61104248432789420e345f3839b17a22f7c26d8157170a128c1938ecf07461082193c38d17ce2f7c1cd8bc317a2136c8cb88530f06214441087d9170a055c53c83bd262a2ecc98982c128ee0abc19393ed266e059406786f704ae1d74a02842317990e8e3f48164871b2f7c53c894b038e25344d88bb317a246c45d384a3028a404c20e8ece86a32f6c20e835117090e0e1ad82630f9d0d562de80a486a33a0c0b2430d81de2c2a178cae115920c5453841e78bfe04940f382f115c20c5453886190ee50bc609282bb03cf2b240f380bf05e1079e564807103ce0bc621b8ce483cf33e42c782b9177656447ea8cf12822165ca064125955e049465782f11942079cb27843719ca02fc2508ed719e10bc65578125195e0aec18641e7824a10f4657412598060f140f38aaf018201ec092837505e2593c1a883550e3a05b431882bb19f2328433085e286ab079c060812505e20e8a1a8c1e7024a142c383870f2da60e04387870701820bc4a50871685e3000446a8576824b2abc0f3807d00f601c428580c1097a0bc41a885f10e3a21940c8835506e6063c46884cb02490d561a88cb5167e576455781cf0f620e34663835519b10d460f382f10002142c25e8cb5155e01c40e78459298202f46c4841f167e576426e8669013a0abc145838d06b6331a178caaf2dda593c55782bb0a1612f465a8aaf19f232841a886610b1e0e0c9618e3510a218c40d1841f0bbe2cfc67284dd294e0bc21e2c1e7155e03042408017167e593c1e28cb509ba5bb43d882f0878b2abc0f380172dda0dd400b8a2d04aa1fa44ef97cb25c50e8eb768aae86ab0c4464c43518d421a8c22e430d887a593a178c1c728060aec67d838d198d0a3e9f19343232d089604a8920837306e490042239802305c61642039dd6368ca9790d8837306e4bf741e1a59e31941578ac282ff0b2c7334159891a0d54aa740f78aca2c0c18640b381663eca02fd54507e9016e7698b8080b345fc02c804928020164207833100b2100c956907d00b2012420692bf00be01fc1108133251a000a02cd287026604d400183c71d164ae402c92c107b24a64738848d0a7a3a3c217896680b305fc0998003250e) (ReplayFast.packedGroup 6 0x1d496d41c1a9e2151a0dfd42713a90686832860520cd050e0f08c5d1f86078466741418216050a07fc2cf0d5e5bd416240f3a79e189c3cf8154805300a415040e78b7e1052063c1cd03a22a3203ac0e70002077c2b286950a360e0403a86af12d501d603a81c1037e039c00085650d2a596cbe5838b175501d62b286950716039c000904b01820684be581c1118a06ec97c81bf0afa22a41318257018e06d405d965b0e3a07b40ef851b07021a6c21b828d03d609c41f8858b294a092c099807501e60b1203ac13300e20884060863105820b7416c828b045e035404e84071e1e07f407f93d103320e440a0880d11160f941da83b72cbe01d4395885f19461a020a0c7d9104205046628ccf282233220a0d06f065605045a74199853a00da07fc0ff024a4e4455f86850576066465041fd845612744ec8125225107b62b2869501ce00040e081bf0af2596ca5741c181ce000434a81df2f96159416b81eb01ce000443b81c103be1a541c589592a3a55c20e0c0e70002030413881a107e202bc20a8093038107ae0ee81df837e15e40d080e70002412c70941c187e6039a0d0c0e700021a542b281a1026648820d0c5650d2a560c0d0862106ea039c0f2800101820a0c91082e301e20cba0d3c3a52109068631086950aca560c0738001209606fc1c5965b12b215f40d08c952ce2246c011827b073627420d0c21d087e0fdc6fe942481cf069c07381a0835b2c041558a58834b250c0838154833f0694206840f08063f7c7ed8f7d1fae1a5414b819f0b5d069ea3083f1002a07aa0d2c3f30343159434a8eb2833f08848f18fa68337158c0ef418f86ea549c37441838cda4e020c0c4f3031d04fe06080010c1604fc14b8181030610f401093cf02664cd47b6418f9e821b5a0c1c29703f9060600080a518b615f40df8375273905a630580c1046104fe29e85430a6a199cb03410982125f946194109804e03fe06e80ff19ee04241cd8d40821303fc67b816916c2288c51281dd2a4a34e41ab89b119ad03fe07f81830212128c6984109871e2b7cb76813f1a721cd423f80ff03060dfc0b48b612e9a32c408b81091cd61f040d98d34827f03fc252818281ff066c69f872f027e1fbc447818f1a6253ec318865f0d0e162c3e5816916c203fc0c08d4129960dd4b5b419b871e2b7cb7680c1033e168c2ce84a51a72066c39b83750ca24ef20cfc6191962063c698816916c246f41268d4103f251ccb2e418f8946063a0cdcd4102d23f045b0418f9a7e04fc3f884a11a7e1cbc42c8d3902d234ec5b0413f8e5e0e3c56f816916c2071cb2e83970ee604fc6a0416995be03bc6a0816919ee0734394810b03ae066c69c84cb27a621743f98c33033e047c0d081a5072e0d14a6c818e834b067c0b48cf70946060a0d0c169004d067e56f816919ee067c15a80ce833f075c69c8d3115be05a467b81cd01de3504394819b09964f4c42a8839033e32c433183bf01320abc22c419f82d2075c253974d0ee5066e0858607186504fe3f48e4482130424bf28cf68213066c0d08adf017a116405f8d1d294e335ca6781f9280a095c0848b61040e17ec38e80bb01820d1c09f818308ae3d0c17486b30582128c6a0951f1a622b643ee413f8e32226cb538d4120c234fa084c10901de53c46a08cf70e520d2438c839681ff2b7cb2e87ef0f96060407f8661034a02f405f82fd08b2152c68e40ffacba1fbc3e5818101fe067c09e813f05f6335c69a82c106b65ec207fc1812cba1fc43c3834d15be07341bf81a7035a044408b8d3101fe54440e040ff94462894050809f0eae1dec07f816709ba07062508d38835b04540c0c1811961060e1c783c8830339e41c7877282f358bc012410986e60db467b810919620c3c08580cf044e10440544109821203041b9818103a6042c08e93b5045e0dac1f1410986da0ee207ec39d12e5037e24680de81f3018c57f40f7943e12ecab940b38d561aa447e89f88153042c0e981c1125201f447b408381061a44190400981661dfc07e847700824edc0548183001203e406a846d054e1e6c07a80e7021203dc073939707664df40f6800d035a170c9aa91868213039c06a81790c423b4cb3881e5091e042489191fb26aa262a084c4b5096e04d44908109099e14c41fe417981ce03de8fb912126aa476a059c77f01fa11dc02093b70152060c00480f901aa11b415380f7016605e4ae9820082f33f241d983df04c247da059c79b00821dfc9db80fd01f2035400480a908ee060c9cb80b303d60c9a059c77f01fa010407c80d508ee4edc054818300120a9c23680f70c4259c425a93971da6123c18680b3083103de7e591f5272e0f6c8f640b38d2a15940bc93b8815301043bf80f901aa02a407a879b01fa0a9c23680b301ee002411d9397048207ac13a424183d61dd211dc3b3200a4e2c9a7823b001903de0548623001201043bf80f901aa09047699671091e12d41a8831b01ee10642b2817886371e6c3bf804101f2035405480b304824e5c18d43518f361dfc02080f901aa002405480b304824e5c1d98261064f443413a431bab7a09d61d9800d1049090605980a900121dfc07e846d0f361f5c12082751b464b747d883db22b109d61d98261221a00341934261804203da120c2ef1b463ec4898824106360f7c33d916f05ba2fca059c79b1b46))) (q (ReplayFast.packedGroup 6 0x167c03a813f094612946fc873f003e0a5c305833d004217641969645061e0f5c2fe821709f2121c0b040ab80e22c0453781cf0216074c9ca87a30236047c08c8b9f177a36a4c0b8855177220e48eb83bf015610e406740ab94de142c2ff82b3171e2dec04c80ab2b89051e11582d707f1008e08688c90046051a1c0d54508290dfe14c88c4834f073452f4043874e010c0d340c195da458c685400f8182003a100c0c10401078606081e080d30304034432f81820cba162c0c10589020e060808281670304059437d818212ca1bbc0c10e2501be060806e8097030402540ab818202aa136c0c104d9048e060812286bb030451f435981824daa0dec0c10379053e060814e82db03040b64357818223aa1a9c0c1098d0d460608f0e86930304493433781821202199c0c108010cc60608eba865b03046dd43278182113a18dc0c111f90c3e06086b082a303040a8430d8182239a17ec0c111a50bee060883a85af0304465423181822192016c0c1005908ae060854c842f08c45ee88d717b1064e920913b249216dc1be400f801e064a07dc7ff001603ea0f4c163017103ae23981e6818b0bb410b822b049a3ed42c382bf0946128403e80c72a4a13ac17181e9018a032c07541e9826a01f427580e9058a07a4bed8c2a857f5eb4a54824c8457018c42181ae842f5eb42bd84a306410626302885a830711cc73d4173830649b2026c411009a4cb409f9722809b195402680c111ce194415f818904560dd405a80af1f2e5224356889f00ea10e421e817300423ed410a8217003a09820b9c1731cde1622115c22b1d66364a15fc73900ea4ff2130d671236908ae054879f29c906260008d93003e5f7a0a5c11d015217f2018c3650a5600c2006d2070296417492e8189248e003411591451b1e496428b84051eae494a0a5d25d001a08ac0c492470082104492c8473029622420c4d25d081e103492c83ff20ba100c92991451e8e478a0abd66d087d003659981af081e0034923414b8ffe1e6c4e69144801b49742ad841124b20ecc006925f1402055c98b814a801b104492c800d0456363c8a2400da28a49742ad84110766003409989f2801b0ecc00687990ffa14a47ba9256801b4d4c0068fe9044205ca0abc411080e49649298f2724b9052e2949144828355d48da4105887201f403d8001015210f4060812d026a041412682851f520cbc2e084f8820b030420a8093005a10e4000824d050a3ea42e08d60811b02348d140c7887200047da824c815352940548251014902a623194a503a6042c06394ed025a0414b048061000201f40a080a910d60afcb9194df081a4b64461944301260b741304105818e0184a52814b068a04140a080a48297074c08594ed05c602a459e8b30820b111c206937d018e042ca5281570bfe052c01b84391f6a270cafc8105075a27020a5c447099603042f594df025a074c08580c729da03bc03094a524ca10f495b8c0513ae302403e886b039e143c96c88551bc620cc0a5802d01aa10f4a529265081a4df42658157018217fc2029373236a1104480863108f211ec0048a8b10e657fc88a85d28297275c60281cf0996143c429888301864af427782d726e5031ea52804527ea101cb9180c100c210f417d8189098e0d741a285eb29be39bc479809d01de499403881631242230c05d814b0e424dcc199918d0cd2031a17dc04500c2030447983e885af463414682af2cf230945c88506818f311c60f8c051892303c06386390d4640c2153c4392ff10a065278ed30331052e0a5825380025c8c38b42518002093211dc23b05d908b61c88b5683df45e45be41c38d4625d20c3c5dd2641052e00093fc81ff030421940f9818206f407f938c81d753046ed84a681cb3fd4b3d83df2b8503860e281d1267e29ba06cc00d03de3bac01d906481930004129406b82962482027c337092603e201ac04f094a030421f8403006a01ac4c0842880d710349ba8133094655844fc95470a6a3884085906d0a62038421a9349295227dc1ad8251014900d62528403087e013c064806b2a8a00d2035c4a301b252a420684a5087e10b40278403026e4ea408d806b07da03ac9798a0509860ba41d880d726be10ec23e40d9809e129421f84030192030421a85f30bee28fa064c4a3081a03044c28049073e5514aa092970a6a0a02053c07505d1013e064810b009e4dd4aa381330946039429a80a705be27e4a85853105b63ccc20684a50806036426094a913ee094411640c98192103425280c10946103c22f843f0806070c03a868d0d2615a416e86232a8a3ccc46582a701ae10d457594a9030d0a9e9d484c283870324252843f006a100c25180e9026e4ea43d181c313da10d43758adb0955070e252843f00d6046c8368699086a1d041ea853d05b21c6c0e140358806128c1cf954120da14c421a803507a9032625281bb087e260406580c9026e01241cf954106de46ec29894c0853b1584198428193f235fa13ac375202e277a138c09d18b509be00e807b0ce22dac0db42618ad631820bbc6d702ee13e2120c705091e27ba11dc2e925b63894196423189525c2c46b84d1161d089ea678dd6843b163c2c9814480d304ac098897100d220ea0c6c5670319080635889d283fb51ec19b41ed821a27820f5c7892c1d049e0939621050107861378f4303bf) (q (ReplayFast.packedGroup 6 0x7641cc802b03b2001405280e3002604ac4b8875b020e0df2071c0a5000a00ac071814ba6ae1c14a5797d30e124c02071c0a500ea0ba401581dd2b460764000823b1482029400097cb013500ae052800101ba162c0028877029630ac92a82a504ae10240fc8249040e01d404a93a901c64dfc17482c1010200ac26485d905da580c1a2866112262a146068c1d28721f743f087cb10b20bfcba581172c76307a071c14b014a00046158877000a0a9410381e0812b004c0858943012a038c0a8814f02a9052e052800110ee28b4052800110ee032c78c80a5000221dc00282490542030c1c5827b03be0294000897910ed04fe2718a08824f072c0e38a8c821b043402840ed82d62d8c0d383dc81c317ecb0b40bd82aa12dc97740ab80de16ba041c1a3014a0a2c20780bd027e052c15581a30566033c3a28083140607b409380ab132502f6052813f02960aac15980cf03460a2c04e874500de051405e8071087a175c0f940ab827e052c15581a30566033c04180ab140601bc0108d89043102ae09f814b05560acc06780830346280c09f814b05560acc06781a30e8a07b409f814b05560acc067808329be5c8c15781a3014a1d1449b893900de051405e91c101c20a2c04e843d03e626c405585d6810701bc09f814b0556051415781a3014a0acc067874502ca4a140418b9f0cc20a0c10a81ad05ca0bb40768450842b04fc0a582ab0566033c2c581a30e8a01bc0a286311c6a0cb2041d6db0c6a11242be808282cb068c05282832fb601bc1c5827c8297068ca92806f0296068c052816500ea313c0d6c30b071600849c0942f0c6a5c720a5c14b034606b4a928a6e835b464c0d180a52fb656f41179431042a54ea0a5c13f071e0aa42568164827f01bc0d68aa50296068c05282910e8a2a6418a813f14062a9c2ca8247001a0cdc1a68a54827f01bc0d68aa50296068c148874515320c5409f8aa7048e0c94b10857d031a36dc1908f60864b2a943a28a99062a04fc5538f7f048f10f40549513154106b61489535052206b40a582b5034601bc0528247087231ac05f80771fee175a175c22f27d106b60d682912a6a07ca148c49702c9052e05297e505d62bec14881ed02ca2e3c53481ad172a073c037814502962e2c5b2901308b10bae14881ed171e1e940d68b95125a24ac534806f028a26c47e08b8d16ca46c4253429182ca068c09f8a02835b068c9ac8290834702940d681a306ce0594175843d17290bae0d680a503460d9c1ba81ed0f4a24b449582eb13620d520d1c0a506ce0d54175832503460abc052837525d90bae0d680a506ce0dcc1754355814a0d9c0d680a506b60382192c1ad03460acc06782af2a6a24e449b8325136207ca192c1ad03460acc21e80ce834701bc0d68145014a0d9c1b9835b06ea0bac53780e103da1cbc1928a7703462144aec4325814a0d9c148c43d02c9068e03781450fb2068ca9086590cc20b04a218a6a835b02941b380a52fce1e941b9835b06ea06b414882b516564bb462e8325065b10f40f94325932a26444d84291835a02941ba83732fce01bc52a8a99154e2a9418a965d03921fc442c843d269607ca0d6c0a506ea0d6c1b9834500de0aa415592ed035a2aec56987230522138432f81a3113a070c8cf4291855201bc1558ad3014a0dd4976835b15760dcc0d68345210e070c453885921aa12840f941a38d460e143ec81a30522518a175cafb1ba62c020f6cbc717360abc53e40e1993a2eb2037c0a501c201bc2de816482372ef415d8a728233100c375843e81af0464067406f823601bc07080a503da533ca02826704c610dc175870d0c3e128ca5481b301ae1aea175c11b03da17ec1d8417396923bec0678453118e5d5408c411b81c23c64070806f20da0334052835513f2046c13282eb06e606c42518e6b094a1bac04c81b3080606940b982e885d703840d884a31cd6129405281ed0dd602640d98407080653f40d2817305d507b60708f188363032c78c411b84c60d6cbe094411a1101be052806f02360b6c141806f02360b6c16f80a501c2099413181ed06d606c4971411b814a046c192827f05da1944097432580de029471880a50b7a01bc08d9405081e0c94070843e864b038424f8027042f117c9d24173a43e009a08dc0a52866038425280a50b7a01d417683751df612149f9811b019e114c08c8a5702d338ac53b411b81c2129405285bd00ea0bb41ba8efb090a4fcc08d80c105720adc5598a588237038405285bd00ea0bb41ba8efb068a12149f9806f058205a45308ac315a2072408d4169814a16f407082b516a6333c0e3811b8d460c943f08859014a16f407084a5004e4044060406f814e01d403780e105ca55f4066d4051e3101be21880a5050a099400980cd299e041c4bc8a2f1d8e01ba066c0a5050a0994b5593f300260384066975925ba04c44f284a50365046652882bb160103869a0860b0b3e046c6fc873f02321a3c2ec84a509460cb41878a7114ee29cc5368a7501c2556208cd3410232046e08d801f1bf21cfc052859f02d2182c19e81730d1e01d414b85d9065a0084187828504ca0a6457596ab034a0ba20b9c01f067a182c39f80a502e6228c9c08f7e82e7007c19e860b02d2167c6fc873f0e1a0c3c1428f7f15d605ca0b0d65d14a9046e39f860f23263a1c7c141198d1e) (ReplayFast.packedGroup 6 0x18e01d8063026600da051c03d1de5018e21e81a7033600cc07a8041014606b4019803b00c6466c15381b0814717fc05191371d0244ba0d8c3d30b060ecc50b8f01048a36220d6c3b303f6270c0d48f570357285491c41a9a44a0f6490b40a38bfe238c8878e810145069e0cd8033076600ec0229729034e17fc20384111cde04cc01b89c31f5a11cc471910f00822c4c05185b70305069e20381a700760114b94843f0dd6020a0d3c411007612849e780330766077401381330501066e4c7803b033612fc306860b0862581c25393cf0872583c03a80a501060a144438047026a1c6c34e8dad053209e20cdc19b0075067e965808283374fd402293cf010601bc96585ae806700ec0198093034e0206895819b242600140cf85ff000202a4040833d050a020c13193cf094e581c0998075006e485442788990e361e54906869d10da0a6498e89211282482a040d12b033e17fc909813300ea4fd401b9215266a00fc44c9323241a02048d7419fa256066c00280ab0442067c05782c501aa04cc03a80372aae1044527419f81560924110912b0336484c002904d05160a14af187910f2a2004436843f1ea2533c90583631cbe10141fb8361033d069e04980330076068e03a9215087a0014252898f03ba068c0ff8d22834744ac83c82492316088414681eb049e4822049c033007648449098605225608e474d8133006e57843ca886d2e2e1754143920b0d7a46bc20384050126413490781a3019e09340d384370a3a2c747d4812d0b820b120d3c405080e10fc21583f70546571443541a382be10f40548547020a231a0cfc295241d015e362805682f740a40af8b1282e30ba4164906a806700ec09980328147463c8978229244900ee7ef8fa702e2068c7f0817b1efa00ec0518fd3081a100c921958f1fad05ee051840f1fa505c60518fd302e2103c7be417181463f4c0bd8fd723c605c20bdc0a308063f4a0b8c40d1fb5015e23a805681473f7c7d39581014605c47ed83b308e211947f08fd9033e3dd400c4171882210147eb83b31efa3e9c0b886a70042105c0ab40a387663e9c01b8fd3034e028c0b8817a834f3e9c7e980370822363c7ed41a3833e56f20bdcf7f11c5028e7e9847708da11cc7f08fd91fb6067c28b8019091a129c31480a3076105c67be8fa7034e3f4c01e806f010602941458285053205c47ee95bd03ea1e4440081a282e33e9c7e9819f02f63f84b09803702e207dc2d741a79fa6156c11096af0f221e643ca88010ffa21b40d1819f1fc21bc47ed84050a2e3d447eb41a380325f347da8dc91fad067615d810883270dd40b2416b82ca05a61ba800482cb01bc3288a0a812f1c3c04b415da2c605a20a7c34b038504a6096832e824f1c5412041158aca063a088c5692b0503de00d836a81cf00740db40e380de5fb2066c1ab0479030e0948082812f1c3404b40b986961412050c15d0435027e0378fbc80b301649bb409582160d6202bc55d263e0a4ca114029ad560292002c0a500520954052805700520934103809529be5c8c04f843d2fae54d473c8005025a01f409980c7015202841978b388143028405c82e3059e050205cc37b06620b74b4a806a81431e3c176409580ae0254a02843f014a015c002809525d228b44bc81bb036a030c162953100fa0a84104940501ba027c0148e7903ba075c2509603017219e42c780a128c20ba4176825f0e0102860509737000a146c28b924508d21b2407b8380814314cc1cf851b0a2e039a04ac09f00ae02940148e790142076c2508e6b049a1eac1048d7b012a038c0968921019a25c40de8c150cf1028602b80a5005239e412682071af60254050894904aa033604f8057014a00a473c8005124206f40d48e0f05c60ba40ce8c9e8143015c05280291cf209346bd80e3124206f48e7843e813f015c0148005014a54cc1268209040e128c06681b1012a52a404f8f1925b6473a04fcb43064d015e01480a5029e00e4a9a839b2b46095403881c101ba480c2c781dd207a40b409395d909ba21544288853101e1f643c1839907ca0544377952106324f8201cc02910ee029401c80a904a900e643b80a5000a54cc21e8bf70052364c25e967929be5c8c2a38d3b10aa214442e87cb0f5e1fcc12a824d166601ec096807d013e00e420582e3037a0b3c19783408073029400288772a6600a46c9972329be59e421e8bf7097a151c69d88550f9621443d7885d0fe60954126807b00fa027c05080a50052095403e81e916660ffc01c800d018e04b403d94df000a364c21e814f04421114461875b0126287420a819309f20f64254913d24a2015c92540a190ee02940148255000a54cc6c9972329be59e421e8bf7097a151c69d88550f9621443d7885d0fe6093403d807d013e2ccca608531209d027e0fc8071134a151c1a28f0506f60cc45f5831f1242198449180bb1af625944b48a8517de30942eb8343013e028416082cf05f20bfc1a48223022204544c388811229053e01489fd0149038e0148255014900ae4c083fa80530294015800501c6053c01492e9049228b20a7c075014a00ac1cd81d903ba000406e8005207a40b4a7883990a8e049c26e95d910a2214c3ec87830296053c1b88151ac1a2a0a0a7d525068a076407a813302ce04e456d414ba6ae1c14a92811d06120b6c0a540e38056)))) (q (q (ReplayFast.packedGroup 6 0x2860008aa2812b000464d407f80023192033c0011a95018e0008c8a80a7000459a404d80022d02020c00118b100f60008cba804700046604021800226aa00fc001134d00760008cfe8037000468940198002330a00bc0011925005600085ae8023000421f400f801e00040088b53056a2982008c2b9056e2962007c00101ad002605580018022000498080630003000405280172e46002400a801100421034996801f00023dfc21e800f11760a2c142835b2d560d1412b92d30fda51fc3e34017802a0134008c0110002005c1088082802f006400a94df0082004400782850012000400b808304ca008c46182e925ae0eec16690e48033010400f8011001e0a2c1ad8285002a0024000838b031a0064a178265001e04340c882c72211006600d821104f900460078041050a095c14583452d560d6c62d88bb002a002400f843d00023b0c00c815b174a0044ade96072eb2007438d80f51286049409c91c68033000496e80150bfe00ec00c95bd007a034498c4019802a00ec00092dd001e007c0c6975900a6126c0819630802b006400a80638cee007c9d740158032537c00080710336007cb039535279e00240998014803300049e7879f0012007c21e800f02660ba4176801926020104142835b0e36477429e94cf2bf6050200cc00102664f3c004806121f2006438d80a48033000476a8f0b001204cc176953501521e7c00f800f088a00646a98739030210e44d1401980023c2c0998135279e02a43cf801f087a003c14280190532248405e8439162a129a00cc00f000226ec05040158e364ada004c07500fe0024202840d002a537c00f80011b12019c04a9535087a007c000843929be003c020828506b65aac12b801900e2018ca2192d28033000421e801f00423ed4a2192d3003101fe007800100fd0256000800f035d01fe16e81ae802338ec52b8b9c8013003c000800905c206ba004c01f002a362400894df001e00040d782dd0012019eade8067232500260078001035e10e4a6f801f00123ed4267806728863e0c10c97bd280e358400c8a4b15ae039428c815f02b5019ea21939a8013537c00f843d0002008418380a9001254d402080ed118e056c5d28e3b06b6251c5ce4011802a10e4a6f97230806004200ac30d1b250046a3080150022007c21e81111b1213041e98260809b0a5c010400980e2000421c800880830004052403d9442003e0078001008a39bc9e7819e803f0004037400f803e003a00bc00121a1003e00b8075001d005e00080830be2573405280170162025200bc43d082200040528083001e17c4ae680170262101c306843900ce129c3d88979034a09e409f40178002029404189851396501a007c001087a029402680b70872103c20880211f6a0394ade88c68003028c00b8001007a031c1268061008a10f403f840f009a5c8c0078411080e0d4c14a800504fe04cc02090d707b24382020c5ff015a0f64020929122b64c8c8e140ad8bfe454493f886724c101fe000824d007a007ca6f8017087a031c21c8005050604d48da81291f521422035c0372f32270a01ec017007a01ac00097d7020a0012035c03d000217c41268017000a0124103871d050a19c40c8805f8532551409a8a0c807b005c002828500f600f4aa28133026a04a421c8a29141900f601e80011b26041201ec03d05160004a6f944305ba2444bef403d8e0e094a018c0ad1655003e21c800f0062000401e80c91f6a40dc2078824807b00f42ff8031000240dc203840f0822459c8a991750b6e04cc84786410305003e000824d013a005c0028285001e3ea40998135025203a41749545020900f6018800122f500c60008031007a017c83d8085000a0944145843d0872005ca6f82851f520884599812d026a04a488089710b8201ac521896f02ee4aea02fc0a3019a017c03f40cd8146013401e803107ce000412880b5087a104400b972300c24aec1a9829480ff54d40519149007a00048ea807f009a08841bd86c32202033416e8d9b01be104cb3892831d164ad206fc0a3009a00f400092bb087a0a52066c03d0002440401f804d00fe028c1bd831f006208845db879125e24db203fc0a3009a000401e8031044200343a2807f23aa0a0c2059341063e387c9b692f10f2207c42a78657053901fe3a28001001a028c026803d247200c41f3807f04a202d412a843d08225c8c03092bb06a608b203fc0a300bf087c00b403d8bfe088412d8031800200c401e92a8806300c401ec03d080e0a14002403d8002171c00b824d087201847d4807d06662482018c0010aba08842ff80312546017c876803f2bc24da499187990d7a47243fe843d082210e4206926f007a4c3c23692ab253a037c066928907b63ffc05484f9025204d403f85c08063000401890ed00bf00045994031800208842ff8d8f006249bc02f92aa81f717a406f8a4b08ee0b9a01ec0010442238c81b8001044217fc01e88e322f500f601e88e31d02459a051c0a9002d01fe7d4824c801300ec099819b034e01fc01983b326fa00ec9e78037014612643ff8009131a05ec47140a3806e0ecc527819908e64e5c7d64009806e0024019407f80660ecc9be803b014601847da807f008e00dc7d681fb02be11cc24c80fb23d5018e21c81a7033600cc1d9841500c63ed41d985ff0146270c0d481850355) (q (ReplayFast.packedGroup 6 0x3b40dd828321160d6c0a1408d826204cc013824b002628b41038943011a0bea058c27d28f65a6c2ec838a804732a401182bb156d009e004801b015a020c07a80b10f62042c099800f2b7a009c53b8a6d09b60a3a058c0830012024c0e1801b015a038c07a810b026628b4250800f2b7a009c04f894303920d340678a7309be04e40b3878510bd02b615a82bb019d02ae21b80de80ef0c0408482bb064500b60c1802701ce092c12a816f00590176052837303ae017403b82eb2669006e037801a80bb110c19b92b6808f3cbc86a401b8036038a00ed4cf0021006e00d80cb01820074065801b02f6029402e897d0f760efc02380bd018e020c008838303661bac05680ab07ce12c202ec0a5002a017403bc37303a6042c19b93cf02ea5cac176405d86e6032c02e8442803b06f400a80cb150a2b4c00e8373066e01761759192803b033400d8acf150a032c0768a591b2e21544288853111e20fc3c18883026e0ab45558a9907062aec09e805d06ea01dc6d386312e3e13b4265801d159901de6cb88510fb2196437a9443058205a4195405d95762964066873111c22b5417a8455038d0076a6a8a8506ea0ef455d85b107ce17d4182930104260ddc115971f081a2d1200dc0cb0126006c00e81d703b601dc56a8ac914b22a1426f84a5002a2b4c31c84a11596217c44a888d107a204c44183a1029e2b3455d81531d0624f426b401d80de0072023c2b90195007602e84a1008e00741d981d7279e06f400a801b0196145c0588e6f034e08cc0758b12816302c43648ed308d102c65a681e720a9011e02e80150196011c139405d802a56f4065401d8036032c00e8133026a12942508033002a06f402e823522a5017600a81d7279e1e7c1cf954506de3c2c0f3853500ba0e24119810f12ce05c40aa846f08ea139c957401d8196129400a95bc803702c40558437020a139c06680cb00ee024c00d81d7094a031c00a81bd0942007408483c109be4a3c747900a8163042403780930036134c25480b1037a1c8c31c84a1003a0504a95865f06f1032e0898bbd019e038c33d81bd01ca2f1c0498bc114de0acc5c78b7b2586215440780150022032c1df83cd0796109c1f085f507662d1411590f9299d044e06780e301ca2f1c0498bc114de0acc5c78b7b25862154447883908fe217c318971f06ea026408983bf29524c048eb41198e5618e426f952b111a224c44188792a061b32072c0e502322ef40678b7b01c619ec0de872b14de075c5808bbb0c72137ca958895111a20f440988830742053c1598bbf175a2e3c27381de82331284072cbc1019e038c33d81bd14de073c35e81e310aa223c39580e50bce1bec04f868081cb2dec07294a5160103965e080cf01c619ec53782b3171e2dec0e786bd03c6214c441878310a224e407287b11759039626e85cd030e295c0d288aa8197032c251814481970394537850b0cf6067c00a974b056621445c7883f01961bac0d983e7023202645df8211177613342d8892102662eb436484690c42065a108c21120150396537850b00e2128c00a82b3171e06cc08c8099177e0394108c4cd177505e6abb8178833f19ec0cf40b3816617141878a3284173994008409181220892102c1d7002217ec0658149235a17ba0ffd2791fe24a0c86d867f250d07ee87e8a9b21b507e62fd80cb0291077e1318f2a837f134c0df88a083ab09a401641c78d46061cbdf86d114ae4cf40d2c65d0cb64c820c3c7d90e625efc35195210da207541a58a571e924dc430a818682471944091416984ae0a0a09bc6610626164470640f3806e484c23b923c816b0b7490f409389e600140b4873b03ae097c860951d0a5e1b9c355851d00ea0a0c58e84152ad202bc05a809304ea0932049c0f3046204dc51681a480d701c49be803700d6024c51b89e71f59067e2ca8172817f02c421b8ced0bbe2b4c0eb8b55038e067c68a8725017e077c668813d0d4607e46548c39094234020fcc0b115a60ae40a2861902ed067e0cf83750a5d077e0a986b918465b2456980b104c64e4a047c1e7021100fe362803f06ca14ac38f408b811e02bc04581de838b54849f082c10751052e102820b049202242be83210716001408e8285031e17f412b814b01fe06ec0dc81430d16518c0e281db0fc2060442c81e283ef2b8c08482bb19f505ce10e80ce800300040b9419d8002067208cc001023107d6000833483e7000416a41578002055a01ac0010069050e00081428213000408440cf8002033a0f6c0011265037600080dc83d7000469141e98002114a015c00100550406000810083c7000419c4099800202620d9c00103650786000922083bf000461541d980024b5204fc001013d06e600081b88387000477d40c1800203020e0c0012f9506f60009106837700040f141b780022aa20dac00111bd06c60008b2e835b000457b40278002009a0d5c0011aad01ce000807283530004bdb40e38002038a0cfc0012c05066e00095fc830b0004573418380021dca0c0c0012d7105ee00096a082ef0004963415f800254020adc00119b9050600093ba827f00043a4411180022b0a086c00118e904160008cea81bf000469640d7800232da066c00115a103260008a60818f00045a940bd8002329a058c0011a2102b60008cce8157000468340a980023242051c00115e9) (ReplayFast.packedGroup 6 0xc40c0400198b646dc012802705160d6c14282572d56008400f807304ca02343188001003e008410187930ea21e543dc87910f7a01c4126807d1cf20b1414d82990462011c16e828d26fa04fc09a82790b82120c14a820b033211a4c06927d24c6479c93a82bd07860c44777408d850a09948db8c5b027e0a2c1ad856b05d202049e7807f00390206132824d058a0b4c1bf4063825a04d464f868a804b46dcb55828b06b6316c1428021006a2dcc040864b00c6099c012832713fe02341bf806e811b533c1d5406380c60a12040c28b06b65aac14282e9026a128c04880110102533c14c8e6b01d224840d98154810300d4039407f850a25bc2b582e9032a1484872830303f901ce8db96ab05160d6c1428c5b00c7397c20a84cb00a703b40c081bb0372251c0a1404ba03a3d448694047ab0204940194041a336013c008842f0416025c4904035826a00d2010c0750012008425282ed0082048c00f8069168e07c43cb87d30f221e7417485a30b3a19ec124807b00fa128c22f80b5057e0804ac0810901020c740ce8ae30fea56dc8cc82b11c11010625284a3057e568c014c099007100860108075016200a401cc2ed000a0604242835b06ea00c65b181b90286422c0dd402980120924a678011004301d425081dd05d201a422f93a52b0204240f381a2803f00c412b8021003e088400d80a5046a0ad415b802905160d6c62d808c8063007c14282768043088424b401f844239bc0049192802f007c0ee8017003e00842528c768043005c00f809318f2116431c8bef021a142c01884df094231bc42f8895111a20f440988830742053c638807f09ce0d6c49a401f8042005c0588bef007201041ad801e8083008400b80b100822fba01cc021008e00e47998053002e2fbc05b80470042005c59595d910aa20e401c80530d7a007c025806d0165012e041801717de11641068c5321ba31c4251804a80a7008402380391e66005c1458bee80970fac63740478042005c0238bef008231e2023cf330096008600b80b118e5005e00b8021008e01cc1c78180802f014c22c80630c72005c05082bb2cae225c0eb87f302c10286188801701420aec54a40a188b2018c31c8017071e075c15d8005037202844468883029e14fc54b893d153d028600b845900c618e442f84a11539018e049838f0375014e010838f02ed011e6468047018d0086010805301de0332010c05300c602a44a280a100422a9c26e8a548143018c05480830142008454f81530d720d6cb7a8e072f62526418d8255059e0b12054cc0b002d028602981d1002e144c42988830f06214441f8063128a11640108aa714aa028423087de81432a9c5948a5480c7014c0b5801e80a7005c15d84a51541008615d801781ba008400b809300c60106041837520c201cc06040218d7a008402080cb018e018c02980132781014e041807b0d7a032c063806303ae014c1a680a90042010439480a1039a0e3c06e80ff00fe11640f586a3027a137ca5f956f2149008606580a900421162065c4a50d7a032c029834d01ba018c00f835b05060a2c04e965901ea04bc4e540cba312075c00f806280431af433d86dd018e014c0eb8062803f02c40dd80cb00fe033406f80a1003e0084a38805281bf02c45b1807f0d46037c15d8b2b06961374aec885110a61f643c18883038a18c49b840df81622d8c03f908b14a90336a5280cb818e02c4225407f828601fc06580c718c61d1c35f8bec819701fc633809300e6318a03fc07f028616f40a840c182ca011e1cd8c77008e02a2039c04b018201cc5f7804701b9030602580c70182011c5f783750199011e15d80468183063c06e40b380260bb2039c0c701de012c396863108b201cc029810d21aa2154447813b00820ef403f8271018101ce318804b008e5d2c42a888f057601cc42f8c6e80e7031c023804b010618c4065974b10aa223c1ba8655023e163c00680b3030a07cc124807281970d1406580cd818e1ba42088c5b018d032e1a297db01060d14023804b018e032c17186312e96215444780cd058a0b2c0598184819b0fd404140cb81060d1416f80cb067603e413581910496083c1bb40cb88b2032c26d80f523e61cb409e8271116d032e07781b8818f012c01c81ba80975f941cd803917f9011e5528039154e011c39e86bf14fd011e54c80ef14aa0284395808314fe316c04e80c1152e012c54a8661062211642c7804681830d1c09e97e908b100e601c8a7f00720304a528a54818300e406397e50181031e0e581d114aa0db454c4039818e53c40bb803901ba031c35e80c9ad56107c1b9832880735d2c42a888f0b1e031c39394f10072572c04194f100721a0432c866104da0612063c0c701623c5c02940c78162073c060c083007205dc26e86bd03b2251c42a8143111e0d6c145804b030a07ac059c661027632fc2c7810c81635f9400240a3851a397a046c0c90222028c3ea80cc80d301a42b3954103c2092c0374069831a159c0da840f0afa4dd403a82d105d20a1482080b30bb2066c19f82cd05ad009e0d5810103623432009c0052fca009c009813304aa092c03a812b02620234060897100d24ccc05840c1811a060c08581b9020e04c409580270266095403a93750496004c05e818f03d606ec14284df0c8e10449b1900e817b06e425281930302))) (q (ReplayFast.packedGroup 6 0x47234043800244d201fc001226500f610380168077082400b40378532005a019c267002d00b600091368043000489c401d8002423a007c28d04f9001e000917c800745d4000c0130042001c067806f028a0294001800105c60ba41a2863106e65f941ad83750036003c0f4976f015a0724377815d09424f0408d8079003a14da010c00104aa000c00980a68007000c01084968007000c207802d004206ba016c0210036000c03482c100020d14ade80cf014a01bc07180ad066e1ccc1ad837514fa29440f481c92a421f643f5889d072e053c1784021800601a4010401f975e399a004c2cf03a9000e00380090006004c00f40098042029400180090042004c1768623005a00cc96e8001145a5f6c14582830f6225bc26281db02920042019c2ed04260a2c141826706ee01b2016d525000228b46178a2f053e2dcc5a2871500da4c041458a0f03dd00860008254803f01d41764009810600041fa80b300070b6c16e80070006008400f8009000a0d9c016802100061044000835b11c62db4078862d01164b5c24a402d800a000c010801f00120dd41b3837306b6000c208802d12e603c4316845f03ca049caba9147037606e426f80532502127c0f5402d80060d9c4e58001006652cca02801101164b5c2528125005900ce1b38182804f0c0c17e401f800215ac12a80cf003e009cb1092dd17f60b3487280a4804f000450d8605010e1044b3e401f80020954067856b082249f400f80272c424b742c082cd21ca2df2013c00114360b9c01f8a4a80430014000824b130a000c4e5829f0105007e4b9841b2111007603781728017067c0714007800208dc11a803a800700040018221001256f2001c0072b02002c00e83db168e438c3cc83df04b20004028801f0012092c0108003006e11ac01390f305862922013c00308d61014013891900960b0c86f4027a0420b0c80f40218eda1d8c00080432c2611b4010898901a2557a010cb3b083641d200fc56b004d007600080f3007a117c2468ddd2c260162005d581000201440198fed001203c43168159192a117c125800b0022055c0fa851b0112287a005c57d069200841a74007803a2d1c87187990eda007c003876300020024125800b009a2624068823e809b015c80e400b8afa00245a390e30f2a21b43c888010002014428b84050022002c078862d02b20d2421a8021828e168c0444007a0ce26240038102803b2d1c871801f0f2a21b43cc876d0002095406781a1004249f400e88b30006062486c401d803a4a0a010cb4721c61e5443687911002008428b840525063d44937401f968e01340008ff10f2a21b43c888010a2e101400f4057a0d200fc831404d80023e047f88f951fe6015c7f7404b8b7642b423b92a0807b2bcc85684772571002e28b8011082e2d1c000803d003e0134025800b05e63d5c0be404da09a3d44905403da50e436c8339271010a0fbc44c84a9192a49e2013c00111c603ec01385e8806700044718fed01e2016c24682e72c26292a010c01d0042413420285171eae482a010c001003a15ac028851700220084013c0f10c5a325402d834905ae12341a740218002154c06c879110021e544368405003e00841798f5724e6434c33f926a8043154c00084050022105c00f804b0017427c00580db103a49aa00fcf811ea23faa00ec0011432484c0ff848d01e2016a000c133000a00740008049279e0dbc97294610a6a020c07b871a800300040ed8021003a012403d8437081e007c1458285049a0d6c7d480272a8a0ba2013c09b175e35aa00fc01d081e00040ed8049023a57b430c92e50a66267200ec0050002024c00e836905d9007600084a12e26008400f8027003a00cc9e7805b0a2e05cc234403380025c4c013801d086e1284747801f0042017c0578411058a01ac00f80210002080c3cb87d30f2a1ee427a835b004e5c4c00e805f015e0b1406a81db00fa08c42508033012601b42038411013a01ec1268d890c620d1421b8e8f00e224ec03994c1051a00f431089672e6a0bdc05d869b0046006415e83170b1e1cac33080550bbe180c5a58ce7023233ba00cc10106220e4c00c858f05762ac455685df00a9008e0498023035a02fc080839300ce2b140468a628033013404a8019011b137c05c40678576034c05580670ee2045c212403d84061e543dc879125e211a41a8803d035a54f412e81fb111235d426f92a480e7027431882ef0c320c5c00b8065116a040415785c102720c040dd81b905620e4c0ad94be80bf093404984a10066327c21b805e807b163c15e831102be035c01e81bf0031017e1428fa9124204a40ab814d2fc100ce10b82e8804f1294000401d803e01c4471808f0065000600280210002009c02f801d049a09d4039401d9cde0072039c05f004e0004036804680bf008400080af00be0dd4171828301060dd4126807b058a03e40bf405f80be005c00097e5015e011400f807100e64f3c00d81451cde069c008840706220abc1ab8a6a80e70004bf280af016e0b14012835b25ed017e01380012fca02dc0b5806d05060d6c01240278002272c0138047a80a0042013c2ed06ea0d6c00080b72fca0092000c021003e0a148db828b18b65aac1ad8001004e0124018824d00be35ba018c0ed019e057400781e92116070a013c28b06b65aac62d91b7004b) (q (ReplayFast.packedGroup 5 0xbb4000800f002a0dd4bf2800b013e001a000c013000201d400182ed04fe0004004800f03da045417481c118360dcc1ad80110a3a4f044c2809a8023004401280528013000c208840700020bb405780b705d2011400781a900d2306c1ad837501fa01ec162812101e20d440928077007d000e000800f000607cc007800100060a2c1ad91b700d2092c17480090296022caba808d02490026001800f00020ba4125828b236e0d6c03481c1083602340a5812502de0b62001c00100d201d4174800f03520bb41ad838b236e316c0db8003001203f40968135050a25c41138011011e00840fb40098a2e00a2001c0690486583c6bb919b085e013c1428493082a2bac25c89208003095400f8163058a04d4bf28411008a027412680172a8a18c40388221001e00ac04380590012021403980a50162062c20380ab002212840368125009a014431085091afe116c05d869b0952008c00c8001004e00742398002804f1814ab687b7057900260968135008a058c030802d05060b8c0048027012500b6007806b026a5f94208837306b60dd401281b7086e019402f827900a100ae1268017057e161c7da80c52f76019c13f8052803f46dc12680172a8a003c1458c5b2d560a14044835b036e007c20a97cd0146021c0428037024a014409a8278803f5514007851700c6010404b4017802e103c142809105160d6c024824d05d201840138135003d005e00b82e9049a306c00789cb02c60114162802701e2378c0468125010d005e1768375049a018460d800f050a02440db8285049a003c044856b05da0d6c174807f0a42029a007c06f0026003c00b85a3094a00b405480570132092c01e808305d21a5c29080e10021005e007867d049a095400b80a10076129401a809516e6011c0c8808100660d72007c4a5001e568c00980750071003e12a807b0326003c1ad828b2fb60ca40b6400f8326093425280c904aa00d45b9807b0cfa568c01780672f26016c29d802b001e02ca017c545005e1f8a016c24900fa0042010c02d00421b1401f400980120d7c14440a7814e0b2c049401782f2005a023c047002d0096146802480c70a3403140b3851a02f2040c081002d00e614680388163081400b40ab83f2005a054ca2d002d029e1bf8016814b09d400b40a184de005a000c0010899026622b8016812f026400b4065851a019204ac71d002d024e1468e66811b0004652408b800258c2043c0011385021673c801681075d3400b407da99e005a039c7b1002d01ae14680c280cf0a34a60405f851a060a02dc28d2c2d016600095fe80af231400b4053a80a005a028c00127a1013600091148097) (ReplayFast.packedGroup 2 0x5001e000400a80090096000c31880432fca001c00d80e3072a0e440568315001a01e406782e105ba0dd41ad97bb023a0c249e481c303d200c4a5486590d464f04aa280550c060162004c0012fca002a003c001001e0db402e40038026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39587 : (runProg 6 (evenMask 217) (s39587,get4 s39587 0) p39587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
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
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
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
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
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
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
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
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [18, 57] [30] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6709 := (m.poolC false [53, 57] [30] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h72 h76 h82 h88 h90 h92 h100 h102 h104 h106 h108 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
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
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39587 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R Z6861 u118 118),(R u1 Z4 1)⟩,⟨Z940,Z4550,(R Z7632 u118 118),Z940⟩,⟨Z1923,(R Z5344 u22 22),Z1923,Z1923⟩,⟨Z2860,Z6136,Z2860,Z2860⟩⟩,⟨⟨Z194,Z3845,(R (R Z7041 u82 82) u92 92),Z194⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4786 u22 22) u72 72),Z7765,(R (R Z1123 u82 82) u88 88)⟩,⟨Z2203,(R Z5490 u106 106),Z2203,Z2203⟩,⟨(R Z3092 u44 44),Z6298,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4128 u22 22),(R Z7170 u118 118),(R Z484 u26 26)⟩,⟨Z1381,Z5062,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5741,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),Z6558,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z713,(R Z4304 u22 22),(R Z7295 u92 92),Z713⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5203 u22 22),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z5999,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,Z6721,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,Z6895,(R u65 Z27 65)⟩,⟨Z970,(R Z4660 u106 106),(R Z7659 u92 92),Z970⟩,⟨(R Z1999 u40 40),(R Z5370 u22 22),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2946 113),(R Z6170 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z258,Z3875,(R Z7070 u92 92),Z258⟩,⟨(R Z1177 u88 88),(R Z4809 u72 72),Z7807,(R Z1177 u88 88)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5601 u106 106),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3127 63),Z6414,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4180,(R Z7221 u82 82),(R u79 Z550 79)⟩,⟨Z1452,(R Z5084 u22 22),Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z5823,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,Z6591,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),Z4348,Z7387,(R u15 Z732 15)⟩,⟨Z1659,(R Z5240 u106 106),Z1659,Z1659⟩,⟨Z2686,Z6032,Z2686,Z2686⟩,⟨Z3501,(R Z6746 u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,Z6929,(R u1 Z44 1)⟩,⟨(R u24 Z987 24),Z4704,Z7689,(R u24 Z987 24)⟩,⟨Z2083,(R Z5410 u22 22),Z2083,Z2083⟩,⟨(R Z2988 u26 26),(R Z6218 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z3951,(R Z7117 u92 92),(R u15 Z320 15)⟩,⟨Z1235,(R Z4845 u72 72),(R Z7852 u118 118),Z1235⟩,⟨Z2342,Z5650,Z2342,Z2342⟩,⟨Z3185,(R Z6463 u92 92),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z634 15),(R Z4227 u106 106),(R Z7242 u82 82),(R u15 Z634 15)⟩,⟨Z1497,Z5124,Z1497,Z1497⟩,⟨(R u113 Z2533 113),(R Z5851 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3297 127),Z6628,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4442 u106 106),(R Z7451 u118 118),(R u79 Z754 79)⟩,⟨(R u36 Z1770 36),Z5264,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2739 113),Z6070,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3557,Z6783,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,Z6995,(R u65 Z117 65)⟩,⟨(R Z1048 u22 22),(R Z4765 u72 72),Z7733,(R Z1048 u22 22)⟩,⟨(R Z2134 u106 106),Z5448,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3025 63),Z6254,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4007 u72 72),Z7141,(R u65 Z434 65)⟩,⟨(R u90 Z1333 90),(R (R Z4887 u72 72) u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2369 u38 38),Z5705,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3224 u118 118),Z6519,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z690,(R Z4266 u22 22),(R Z7264 u82 82),Z690⟩,⟨Z1534,(R Z5175 u106 106),Z1534,Z1534⟩,⟨(R u49 Z2550 49),Z5958,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3352,Z6697,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4500,(R (R Z7576 u92 92) u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z5308,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u63 Z2815 63),(R Z6104 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3595,(R Z6828 u92 92),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,Z6873,(R u1 Z9 1)⟩,⟨Z950,Z4626,(R Z7643 u92 92),Z950⟩,⟨(R u102 Z1957 102),(R Z5350 u22 22),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2880 u40 40),Z6146,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3854,(R Z7045 u82 82),(R u1 Z213 1)⟩,⟨(R (R Z1127 u82 82) u118 118),(R (R (R Z4792 u22 22) u72 72) u106 106),Z7773,(R (R Z1127 u82 82) u118 118)⟩,⟨(R Z2212 u44 44),Z5499,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3097 u44 44),Z6311,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u76 Z496 76),Z4140,(R Z7180 u82 82),(R u76 Z496 76)⟩,⟨(R Z1390 u92 92),Z5069,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5746,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R Z6564 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z717,(R Z4312 u22 22),Z7331,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5207 u22 22),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,Z6014,Z2645,Z2645⟩,⟨Z3458,Z6728,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R Z6901 u82 82),(R u65 Z31 65)⟩,⟨Z974,(R Z4668 u106 106),(R Z7666 u92 92),Z974⟩,⟨(R u104 Z2006 104),(R Z5393 u22 22),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),(R Z6190 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3879,Z7081,(R (R Z273 u22 22) u38 38)⟩,⟨(R u24 Z1187 24),(R Z4826 u72 72),(R Z7815 u118 118),(R u24 Z1187 24)⟩,⟨Z2295,Z5606,Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z6434,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4192 u22 22),(R (R Z7227 u82 82) u92 92),(R u76 Z593 76)⟩,⟨Z1471,Z5090,Z1471,Z1471⟩,⟨(R u49 Z2515 49),Z5833,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),Z6599,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4358,(R Z7397 u118 118),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5245,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2695,Z6038,Z2695,Z2695⟩,⟨Z3521,(R Z6753 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,Z6943,(R u65 Z65 65)⟩,⟨Z1006,Z4720,(R Z7695 u118 118),Z1006⟩,⟨Z2095,(R Z5414 u22 22),Z2095,Z2095⟩,⟨Z2992,(R Z6222 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z344 79),(R Z3980 u72 72),Z7122,(R u79 Z344 79)⟩,⟨(R u90 Z1262 90),(R (R Z4852 u72 72) u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2347,Z5657,Z2347,Z2347⟩,⟨Z3196,(R Z6479 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),Z4240,(R Z7247 u82 82),(R u79 Z648 79)⟩,⟨Z1504,Z5135,Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z5859,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3316,Z6662,Z3316,Z3316⟩⟩,⟨⟨(R u15 Z761 15),Z4452,Z7465,(R u15 Z761 15)⟩,⟨Z1791,(R Z5285 u106 106),Z1791,Z1791⟩,⟨(R Z2750 u118 118),Z6086,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3572,Z6812,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,Z7000,(R u65 Z128 65)⟩,⟨Z1057,(R Z4769 u72 72),Z7740,Z1057⟩,⟨Z2143,Z5453,Z2143,Z2143⟩,⟨(R u127 Z3049 127),Z6270,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4024 u72 72) u106 106),Z7146,(R u65 Z446 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z4894 u72 72),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2377,Z5728,Z2377,Z2377⟩,⟨(R Z3228 u118 118),Z6530,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z695,(R Z4271 u22 22),(R (R Z7270 u82 82) u118 118),Z695⟩,⟨(R u90 Z1538 90),Z5183,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2575 113),(R Z5964 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,(R Z6702 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4524,(R Z7595 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,Z5312,Z1885,Z1885⟩,⟨(R u63 Z2826 63),Z6110,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,Z6836,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R Z6881 u118 118),(R u65 Z19 65)⟩,⟨Z960,Z4634,(R Z7649 u92 92),Z960⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5360 u22 22),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2912,Z6155,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R (R Z7051 u82 82) u118 118),(R u65 Z232 65)⟩,⟨(R u24 Z1133 24),(R (R Z4797 u22 22) u72 72),(R Z7792 u118 118),(R u24 Z1133 24)⟩,⟨(R u108 Z2219 108),Z5506,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3108,Z6334,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z524 15),Z4158,(R Z7187 u82 82),(R u15 Z524 15)⟩,⟨Z1401,(R Z5073 u22 22),Z1401,Z1401⟩,⟨(R Z2477 u44 44),Z5750,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3255 127),Z6570,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z721,Z4325,(R Z7339 u92 92),Z721⟩,⟨(R u24 Z1617 24),(R Z5215 u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2665,Z6019,Z2665,Z2665⟩,⟨Z3488,(R Z6736 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3704,(R Z6908 u82 82),(R u1 Z36 1)⟩,⟨Z978,Z4682,(R Z7677 u92 92),Z978⟩,⟨(R u104 Z2013 104),(R (R Z5399 u22 22) u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2965,(R Z6198 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z290,Z3883,(R Z7107 u92 92),Z290⟩,⟨(R u24 Z1191 24),(R Z4832 u72 72),(R Z7838 u118 118),(R u24 Z1191 24)⟩,⟨Z2319,(R Z5635 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R Z6442 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4203,(R (R Z7232 u82 82) u92 92),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1480,Z5097,Z1480,Z1480⟩,⟨(R u113 Z2525 113),(R Z5840 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),Z6615,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4363,(R Z7425 u92 92),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5254,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2699 u100 100),Z6051,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3538,(R Z6758 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3758,(R Z6974 u92 92),(R Z87 u82 82)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z4751 u72 72),(R Z7703 u118 118),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2108,Z5431,Z2108,Z2108⟩,⟨(R u90 Z3004 90),(R (R Z6228 u82 82) u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z3988 u22 22) u72 72),Z7128,(R u24 Z365 24)⟩,⟨(R u90 Z1268 90),(R Z4856 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2352,Z5661,Z2352,Z2352⟩,⟨Z3201,(R (R Z6487 u92 92) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),Z4245,(R Z7253 u82 82),(R u79 Z659 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5144,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2542 49),Z5865,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,Z6670,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z768 15),Z4468,(R Z7484 u118 118),(R u15 Z768 15)⟩,⟨(R Z1813 u100 100),(R Z5295 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2775 u22 22),Z6091,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3582,(R Z6818 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z141,Z3816,Z7023,Z141⟩,⟨Z1064,(R (R Z4777 u72 72) u106 106),(R Z7746 u118 118),Z1064⟩,⟨Z2153,Z5459,Z2153,Z2153⟩,⟨(R u127 Z3057 127),Z6282,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4034 u72 72),Z7151,(R u65 Z452 65)⟩,⟨Z1343,(R Z4900 u72 72),Z1343,Z1343⟩,⟨Z2384,(R Z5732 u106 106),Z2384,Z2384⟩,⟨(R u63 Z3234 63),Z6539,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z703,(R (R Z4288 u22 22) u106 106),(R (R Z7281 u82 82) u118 118),Z703⟩,⟨Z1542,Z5189,Z1542,Z1542⟩,⟨(R u49 Z2598 49),(R Z5982 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,Z6707,Z3392,Z3392⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4536,Z7604,(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1894 u38 38),(R Z5319 u22 22),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2841 127),(R Z6122 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3618,(R Z6846 u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R Z6889 u92 92),(R u65 Z23 65)⟩,⟨Z965,Z4648,(R Z7654 u92 92),Z965⟩,⟨Z1989,(R (R Z5366 u22 22) u106 106),Z1989,Z1989⟩,⟨(R u49 Z2927 49),(R Z6162 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,Z7058,(R u65 Z239 65)⟩,⟨Z1167,(R Z4802 u72 72),(R Z7796 u118 118),Z1167⟩,⟨Z2230,(R Z5591 u106 106),Z2230,Z2230⟩,⟨(R Z3119 u92 92),(R Z6402 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4168,(R Z7198 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1416 u26 26),(R Z5080 u22 22),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u104 Z2494 104),(R Z5818 u106 106),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3259 127),Z6586,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4340,Z7358,(R u15 Z727 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5220,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2678,Z6027,Z2678,Z2678⟩,⟨Z3495,Z6740,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R (R Z6915 u82 82) u118 118),(R u1 Z40 1)⟩,⟨(R u24 Z983 24),Z4692,(R (R Z7685 u92 92) u118 118),(R u24 Z983 24)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5403 u22 22),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2977,(R Z6203 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R Z294 u72 72),Z3922,(R Z7112 u92 92),(R Z294 u72 72)⟩,⟨(R u24 Z1201 24),(R Z4837 u72 72),(R Z7842 u118 118),(R u24 Z1201 24)⟩,⟨Z2331,Z5643,Z2331,Z2331⟩,⟨(R u127 Z3166 127),(R Z6455 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4211,(R (R Z7237 u82 82) u92 92),Z618⟩,⟨Z1491,Z5101,Z1491,Z1491⟩,⟨(R u113 Z2529 113),(R Z5847 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R Z6622 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4424,Z7434,(R u79 Z750 79)⟩,⟨(R Z1737 u38 38),Z5260,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),Z6063,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3547,(R Z6763 u82 82),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R Z6981 u92 92),(R u1 Z103 1)⟩,⟨Z1037,(R Z4757 u72 72),Z7727,Z1037⟩,⟨Z2125,Z5440,Z2125,Z2125⟩,⟨Z3018,Z6234,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),(R Z4000 u72 72),Z7134,(R u1 Z414 1)⟩,⟨Z1287,(R Z4882 u72 72),Z1287,Z1287⟩,⟨Z2360,(R Z5691 u106 106),Z2360,Z2360⟩,⟨Z3215,Z6495,Z3215,Z3215⟩⟩,⟨⟨Z676,Z4252,(R Z7259 u82 82),Z676⟩,⟨Z1530,Z5166,Z1530,Z1530⟩,⟨(R u49 Z2546 49),Z5872,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z6691,Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4484,(R Z7488 u118 118),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1821 36),Z5303,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6099,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3589,(R Z6823 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3829,Z7033,(R Z162 u12 12)⟩,⟨Z1072,(R Z4781 u72 72),(R Z7757 u118 118),Z1072⟩,⟨(R Z2157 u44 44),Z5463,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3068,Z6289,Z3068,Z3068⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4044 u72 72),Z7162,(R (R Z480 u12 12) u26 26)⟩,⟨Z1363,(R Z5057 u22 22),Z1363,Z1363⟩,⟨(R Z2397 u106 106),(R Z5736 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3239 63),Z6548,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z708,(R Z4300 u22 22),(R Z7289 u82 82),Z708⟩,⟨Z1546,(R Z5196 u22 22),Z1546,Z1546⟩,⟨(R u113 Z2622 113),Z5991,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,Z6713,Z3412,Z3412⟩⟩,⟨⟨Z917,Z4544,Z7622,Z917⟩,⟨(R u102 Z1900 102),(R Z5324 u22 22),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2850 127),Z6130,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3635,Z6855,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z6862,(R u1 Z5 1)⟩,⟨Z941,Z4552,(R Z7633 u92 92),Z941⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5345 u22 22) u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u24 Z2863 24),Z6138,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R Z7042 u82 82),(R u1 Z200 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z4787 u22 22) u72 72),(R Z7766 u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2204,(R Z5491 u106 106),Z2204,Z2204⟩,⟨(R Z3094 u44 44),(R Z6302 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4130,Z7171,(R (R Z485 u12 12) u26 26)⟩,⟨Z1382,Z5065,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5742,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),Z6559,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z714,(R Z4306 u22 22),Z7303,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5204 u22 22),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z6006,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,Z6722,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3683,Z6897,(R u65 Z28 65)⟩,⟨(R u24 Z971 24),(R Z4661 u106 106),(R Z7663 u92 92),(R u24 Z971 24)⟩,⟨(R Z2001 u40 40),(R Z5371 u22 22),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),(R Z6174 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3876,Z7071,(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R Z4810 u72 72),Z7812,(R Z1179 u88 88)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5602,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3128 63),Z6415,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4184,(R Z7223 u82 82),(R u79 Z551 79)⟩,⟨Z1468,(R Z5085 u22 22),Z1468,Z1468⟩,⟨(R u49 Z2511 49),Z5824,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),(R Z6594 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4354,Z7392,(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5241,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2688,(R Z6034 u82 82),Z2688,Z2688⟩,⟨Z3506,Z6747,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R Z6930 u118 118),(R u1 Z45 1)⟩,⟨(R u24 Z988 24),Z4708,Z7691,(R u24 Z988 24)⟩,⟨Z2084,(R Z5411 u22 22),Z2084,Z2084⟩,⟨(R Z2989 u26 26),(R Z6219 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),Z3966,Z7118,(R u79 Z340 79)⟩,⟨(R Z1256 u26 26),(R Z4846 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2343,Z5651,Z2343,Z2343⟩,⟨Z3186,(R Z6470 u92 92),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z645 79),(R Z4228 u106 106),(R Z7244 u82 82),(R u79 Z645 79)⟩,⟨Z1499,Z5125,Z1499,Z1499⟩,⟨(R u113 Z2534 113),(R Z5852 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),Z6658,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4444 u106 106),Z7457,(R u79 Z757 79)⟩,⟨(R u36 Z1771 36),Z5265,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2743 113),Z6071,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3559,(R Z6791 u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,Z6997,(R u65 Z118 65)⟩,⟨Z1051,(R Z4766 u72 72),Z7737,Z1051⟩,⟨Z2135,Z5450,Z2135,Z2135⟩,⟨(R u63 Z3036 63),Z6255,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4008 u72 72),Z7142,(R u65 Z437 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R Z4888 u72 72) u106 106),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R Z2370 u38 38),Z5706,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3225 u118 118),Z6522,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z691,(R Z4268 u22 22),(R Z7266 u82 82),Z691⟩,⟨Z1535,(R Z5176 u106 106),Z1535,Z1535⟩,⟨(R u49 Z2551 49),Z5959,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,Z6698,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4504,(R Z7577 u92 92),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5309,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u63 Z2820 63),Z6106,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3596,Z6829,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z6878,(R u1 Z12 1)⟩,⟨Z951,Z4628,(R Z7644 u92 92),Z951⟩,⟨(R u102 Z1959 102),(R Z5351 u22 22),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u104 Z2891 104),Z6147,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3858,(R Z7047 u82 82),(R u65 Z221 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R Z4793 u22 22) u72 72),Z7783,(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R Z2214 u44 44),Z5503,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3099,Z6314,Z3099,Z3099⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4144,(R Z7184 u82 82),(R u90 (R u76 Z497 76) 90)⟩,⟨(R Z1392 u92 92),Z5070,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2454,Z5747,Z2454,Z2454⟩,⟨(R u127 Z3252 127),Z6566,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z718,Z4320,(R Z7333 u92 92),Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5209,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z6015,Z2647,Z2647⟩,⟨Z3460,(R Z6729 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,(R (R Z6905 u82 82) u92 92),(R u65 Z32 65)⟩,⟨(R u24 Z975 24),(R Z4672 u106 106),(R Z7674 u92 92),(R u24 Z975 24)⟩,⟨(R u104 Z2007 104),(R Z5394 u22 22),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2956 113),(R Z6194 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z281,Z3880,Z7096,Z281⟩,⟨(R u24 Z1188 24),(R Z4827 u72 72),Z7816,(R u24 Z1188 24)⟩,⟨Z2300,Z5607,Z2300,Z2300⟩,⟨(R u127 Z3152 127),Z6436,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4193,(R (R Z7228 u82 82) u92 92),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1473,Z5091,Z1473,Z1473⟩,⟨(R u49 Z2518 49),Z5834,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),Z6600,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4359,Z7419,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5246,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2696 u100 100),Z6039,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3524,(R Z6754 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3747,Z6970,(R u65 Z66 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4724,Z7697,(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2104,(R Z5415 u22 22),Z2104,Z2104⟩,⟨(R u90 Z2995 90),(R Z6223 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3984 u72 72),Z7124,(R u79 Z346 79)⟩,⟨(R u90 Z1264 90),(R Z4853 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2348,Z5658,Z2348,Z2348⟩,⟨Z3197,(R Z6482 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),Z4241,(R Z7248 u82 82),(R u79 Z656 79)⟩,⟨Z1510,Z5140,Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z5860,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,Z6663,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z762 15),Z4456,Z7475,(R u15 Z762 15)⟩,⟨Z1808,Z5288,Z1808,Z1808⟩,⟨Z2755,Z6087,Z2755,Z2755⟩,⟨Z3575,Z6814,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,Z7006,(R u65 Z129 65)⟩,⟨Z1058,(R Z4771 u72 72),Z7742,Z1058⟩,⟨Z2144,Z5456,Z2144,Z2144⟩,⟨(R u127 Z3050 127),Z6278,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4026 u72 72),Z7148,(R u65 Z447 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4897 u72 72),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2378,Z5729,Z2378,Z2378⟩,⟨(R Z3229 u118 118),Z6534,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z696,(R Z4272 u22 22),(R Z7271 u82 82),Z696⟩,⟨(R u90 Z1539 90),Z5184,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R (R Z2593 u82 82) u118 118),Z5966,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3376,(R Z6703 u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4528 u106 106),Z7596,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,(R Z5314 u22 22),Z1886,Z1886⟩,⟨(R u127 Z2834 127),Z6111,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3614,Z6840,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3658,Z6882,(R u65 Z20 65)⟩,⟨Z961,Z4636,(R (R Z7650 u92 92) u118 118),Z961⟩,⟨(R u102 Z1968 102),(R Z5361 u22 22),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2920 49),Z6156,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3862,(R Z7052 u82 82),(R u65 Z233 65)⟩,⟨(R u24 Z1136 24),(R (R Z4798 u22 22) u72 72),Z7793,(R u24 Z1136 24)⟩,⟨(R u108 Z2223 108),Z5507,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3109 108),Z6336,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z525 15),Z4160,(R Z7192 u82 82),(R u15 Z525 15)⟩,⟨Z1403,(R Z5075 u22 22),Z1403,Z1403⟩,⟨(R Z2478 u40 40),Z5751,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3256 127),Z6571,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z722,Z4326,(R Z7340 u92 92),Z722⟩,⟨(R u24 Z1623 24),Z5217,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u36 Z2666 36),(R Z6022 u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3489,Z6737,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R Z6911 u82 82),(R u1 Z37 1)⟩,⟨Z979,Z4684,(R Z7682 u92 92),Z979⟩,⟨Z2015,(R (R Z5400 u22 22) u106 106),Z2015,Z2015⟩,⟨Z2966,(R Z6199 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u102 Z291 102),Z3884,(R Z7108 u92 92),(R u102 Z291 102)⟩,⟨(R u24 Z1192 24),(R Z4834 u72 72),Z7839,(R u24 Z1192 24)⟩,⟨Z2326,(R Z5636 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z6446,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4204,(R (R Z7234 u82 82) u92 92),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1481,Z5098,Z1481,Z1481⟩,⟨(R u113 Z2526 113),(R Z5843 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),Z6616,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4364,(R Z7426 u92 92),(R u79 Z747 79)⟩,⟨Z1712,Z5255,Z1712,Z1712⟩,⟨Z2700,(R Z6054 u92 92),Z2700,Z2700⟩,⟨Z3540,(R Z6760 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3759,(R Z6978 u92 92),Z88⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z4752 u22 22) u72 72),Z7709,(R (R Z1021 u88 88) u92 92)⟩,⟨Z2109,Z5432,Z2109,Z2109⟩,⟨(R u90 Z3006 90),(R Z6230 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z375 u40 40),(R Z3990 u72 72),Z7129,(R Z375 u40 40)⟩,⟨(R u90 Z1271 90),(R Z4857 u72 72),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2354,Z5681,Z2354,Z2354⟩,⟨Z3209,(R Z6490 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z660 79),Z4246,(R Z7254 u82 82),(R u79 Z660 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5145,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),Z5867,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,Z6671,Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4470,Z7485,(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1814 u100 100),(R Z5296 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6094 u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3585,(R Z6819 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3817,(R Z7025 u118 118),(R u36 Z148 36)⟩,⟨Z1065,(R Z4778 u72 72),Z7747,Z1065⟩,⟨Z2154,Z5460,Z2154,Z2154⟩,⟨(R u127 Z3061 127),Z6283,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,(R Z4036 u72 72),Z7159,Z455⟩,⟨Z1344,(R Z4901 u72 72),Z1344,Z1344⟩,⟨(R u102 Z2388 102),(R Z5733 u106 106),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3235 63),Z6540,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z704,(R Z4292 u22 22),(R Z7282 u82 82),Z704⟩,⟨(R u90 Z1543 90),Z5191,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2608 49),(R Z5983 u92 92),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3394,(R Z6709 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R Z887 u22 22),Z4538,Z7611,(R Z887 u22 22)⟩,⟨(R Z1896 u38 38),(R (R Z5320 u22 22) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6123 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3619,Z6847,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3666,Z6890,(R u65 Z24 65)⟩,⟨Z966,(R Z4650 u106 106),(R Z7656 u92 92),Z966⟩,⟨Z1990,(R Z5367 u22 22),Z1990,Z1990⟩,⟨(R u49 Z2932 49),(R Z6163 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,Z3868,Z7062,Z244⟩,⟨Z1168,(R (R Z4806 u72 72) u106 106),Z7804,Z1168⟩,⟨Z2235,Z5595,Z2235,Z2235⟩,⟨Z3124,Z6410,Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4172,(R Z7199 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5081 u22 22) u106 106),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z5819 u106 106),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3260 127),Z6587,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4341 u106 106),(R Z7360 u118 118),(R u15 Z728 15)⟩,⟨(R Z1655 u92 92),Z5221,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2680,Z6028,Z2680,Z2680⟩,⟨Z3496,Z6742,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3721,(R Z6916 u82 82),(R u1 Z41 1)⟩,⟨Z984,Z4694,(R Z7686 u92 92),Z984⟩,⟨(R u104 Z2064 104),(R Z5405 u22 22),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2979,(R Z6204 u82 82),Z2979,Z2979⟩⟩,⟨⟨Z300,Z3930,(R Z7114 u92 92),Z300⟩,⟨(R u24 Z1202 24),(R Z4838 u72 72),(R Z7849 u118 118),(R u24 Z1202 24)⟩,⟨Z2338,Z5644,Z2338,Z2338⟩,⟨Z3175,(R Z6456 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z619 15),Z4212,(R Z7238 u82 82),(R u15 Z619 15)⟩,⟨Z1494,Z5115,Z1494,Z1494⟩,⟨(R u113 Z2530 113),(R Z5848 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R Z6623 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4428,Z7435,(R u79 Z751 79)⟩,⟨(R u102 Z1757 102),(R Z5261 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2712 49),Z6064,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3551,(R Z6767 u92 92),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,Z6982,(R u1 Z104 1)⟩,⟨(R Z1044 u22 22),(R (R Z4761 u72 72) u106 106),(R Z7728 u118 118),(R Z1044 u22 22)⟩,⟨(R Z2130 u106 106),Z5442,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3019 63),Z6242,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4002 u72 72),(R Z7135 u118 118),(R u1 Z415 1)⟩,⟨(R u90 Z1320 90),(R (R Z4884 u72 72) u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2361,Z5698,Z2361,Z2361⟩,⟨Z3216,Z6496,Z3216,Z3216⟩⟩,⟨⟨Z677,(R Z4254 u22 22),(R Z7261 u82 82),Z677⟩,⟨(R u90 Z1531 90),Z5168,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2547 49),Z5943,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R Z6694 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4488 u106 106),(R Z7572 u92 92),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 Z1822 36),Z5304,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2806,Z6100,Z2806,Z2806⟩,⟨Z3591,(R Z6825 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3830,(R Z7034 u118 118),(R u76 Z175 76)⟩,⟨Z1074,(R Z4782 u72 72),Z7758,Z1074⟩,⟨(R Z2159 u44 44),(R Z5481 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3071,Z6290,Z3071,Z3071⟩⟩,⟨⟨(R Z481 u12 12),(R Z4046 u72 72),Z7167,(R Z481 u12 12)⟩,⟨Z1364,Z5058,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5737 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),Z6554,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z709,(R Z4301 u22 22),(R (R Z7290 u82 82) u118 118),Z709⟩,⟨Z1550,(R Z5197 u22 22),Z1550,Z1550⟩,⟨(R u113 Z2623 113),Z5992,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,(R Z6714 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z922,Z4545,Z7627,Z922⟩,⟨(R u102 Z1901 102),(R Z5325 u22 22),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2852 127),Z6131,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3637,Z6857,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,Z6870,(R u1 Z6 1)⟩,⟨Z948,(R Z4622 u106 106),(R Z7634 u92 92),Z948⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5348 u22 22),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u24 Z2872 24),Z6139,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z201 1),Z3848,(R Z7043 u82 82),(R u1 Z201 1)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R Z4788 u22 22) u72 72),Z7767,(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R Z2210 u44 44),(R Z5492 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3095 u44 44),Z6306,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u76 Z486 76),Z4132,(R Z7172 u118 118),(R u76 Z486 76)⟩,⟨(R Z1388 u92 92),(R Z5066 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5743,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6562 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z715,(R Z4308 u22 22),(R Z7320 u92 92),Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5205 u22 22),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z6007,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,Z6725,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R Z6899 u118 118),(R u65 Z29 65)⟩,⟨Z972,(R Z4663 u106 106),(R Z7664 u92 92),Z972⟩,⟨(R Z2002 u40 40),(R Z5372 u22 22),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),(R Z6182 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3877,Z7079,(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R Z4811 u72 72),(R Z7813 u118 118),(R Z1180 u88 88)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5604,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u63 Z3136 63),Z6419,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4188,(R Z7224 u82 82),(R u79 Z555 79)⟩,⟨Z1469,(R Z5086 u22 22),Z1469,Z1469⟩,⟨(R u49 Z2513 49),Z5827,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3266 63),(R Z6595 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4356,(R Z7395 u118 118),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5243,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2691,(R Z6035 u82 82),Z2691,Z2691⟩,⟨Z3517,(R Z6748 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3742,Z6931,(R u65 Z62 65)⟩,⟨(R u24 Z989 24),Z4712,Z7693,(R u24 Z989 24)⟩,⟨Z2089,(R Z5412 u22 22),Z2089,Z2089⟩,⟨(R Z2990 u26 26),(R Z6220 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),Z3970,Z7119,(R u79 Z341 79)⟩,⟨(R Z1259 u26 26),(R Z4847 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2344,Z5655,Z2344,Z2344⟩,⟨Z3194,(R Z6471 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),Z4232,(R Z7245 u82 82),(R u79 Z646 79)⟩,⟨Z1500,Z5127,Z1500,Z1500⟩,⟨(R u113 Z2535 113),Z5853,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3299 127),Z6659,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z758,Z4448,Z7458,Z758⟩,⟨(R u36 Z1772 36),Z5266,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2744 113),Z6078,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3560,Z6792,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z6998,(R u65 Z126 65)⟩,⟨Z1052,(R Z4767 u72 72),Z7738,Z1052⟩,⟨Z2141,Z5451,Z2141,Z2141⟩,⟨(R u63 Z3037 63),Z6258,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4018 u72 72),(R Z7143 u118 118),(R u65 Z440 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z4890 u72 72),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R Z2372 u38 38),(R Z5725 u106 106),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3226,(R Z6526 u118 118),Z3226,Z3226⟩⟩,⟨⟨Z693,(R Z4269 u22 22),(R Z7268 u82 82),Z693⟩,⟨Z1536,(R Z5177 u106 106),Z1536,Z1536⟩,⟨(R u113 Z2569 113),(R Z5962 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,Z6699,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4508,Z7587,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5310,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u63 Z2823 63),Z6107,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3602,Z6830,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3652,(R Z6879 u118 118),(R u1 Z14 1)⟩,⟨Z952,Z4630,(R Z7646 u92 92),Z952⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5352 u22 22),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u104 Z2902 104),Z6148,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z225 65),Z3859,(R Z7049 u82 82),(R u65 Z225 65)⟩,⟨Z1129,(R (R Z4795 u22 22) u72 72),Z7784,Z1129⟩,⟨(R u108 Z2217 108),Z5504,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3100 108),Z6318,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4146,(R Z7185 u82 82),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1393,Z5071,Z1393,Z1393⟩,⟨(R (R Z2475 u40 40) u44 44),Z5748,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),Z6567,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z719,Z4322,(R Z7334 u92 92),Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5210,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2653 36),Z6016,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3465,Z6730,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3701,(R Z6906 u82 82),(R u65 Z34 65)⟩,⟨(R u24 Z976 24),Z4676,(R Z7675 u92 92),(R u24 Z976 24)⟩,⟨(R u104 Z2009 104),(R Z5395 u22 22),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2958 113),(R Z6195 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3881,Z7101,(R u102 Z282 102)⟩,⟨(R u24 Z1189 24),(R Z4830 u72 72),(R Z7817 u118 118),(R u24 Z1189 24)⟩,⟨Z2316,Z5628,Z2316,Z2316⟩,⟨(R u127 Z3153 127),Z6438,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4195,(R (R Z7229 u82 82) u92 92),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1478,(R Z5095 u106 106),Z1478,Z1478⟩,⟨(R u49 Z2519 49),Z5835,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3270 63),Z6607,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4360,Z7422,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5247,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2697 u100 100),Z6042,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3525,(R Z6755 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3749,(R Z6972 u92 92),(R u65 Z68 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4728,Z7701,(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2105,(R Z5416 u22 22),Z2105,Z2105⟩,⟨(R u90 Z2998 90),(R (R Z6226 u82 82) u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z3986 u22 22) u72 72),Z7125,(R Z349 u72 72)⟩,⟨(R u90 Z1265 90),(R Z4854 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2349,Z5659,Z2349,Z2349⟩,⟨Z3198,(R Z6483 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z657 79),Z4243,(R Z7249 u82 82),(R u79 Z657 79)⟩,⟨Z1516,(R Z5141 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2540 113),Z5863,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R Z6666 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z766 15),Z4460,(R Z7477 u118 118),(R u15 Z766 15)⟩,⟨Z1809,Z5289,Z1809,Z1809⟩,⟨Z2764,Z6088,Z2764,Z2764⟩,⟨Z3579,Z6815,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R Z7007 u118 118),(R u65 Z130 65)⟩,⟨Z1059,(R Z4772 u72 72),Z7744,Z1059⟩,⟨Z2145,(R Z5457 u106 106),Z2145,Z2145⟩,⟨(R u127 Z3051 127),Z6279,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4028 u72 72),Z7149,(R u65 Z449 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z4898 u72 72),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u102 Z2382 102),Z5730,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3232 63),Z6535,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z697,(R Z4284 u22 22),(R Z7279 u82 82),Z697⟩,⟨Z1540,Z5186,Z1540,Z1540⟩,⟨Z2594,Z5967,Z2594,Z2594⟩,⟨Z3378,Z6705,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4530,Z7601,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),(R Z5315 u22 22),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2837 127),Z6118,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3615,Z6842,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R Z6883 u118 118),(R u65 Z21 65)⟩,⟨Z963,Z4640,(R Z7651 u92 92),Z963⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5362 u22 22),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u49 Z2921 49),Z6158,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R Z7056 u92 92),(R u65 Z237 65)⟩,⟨Z1141,(R Z4800 u72 72),(R Z7794 u118 118),Z1141⟩,⟨(R u108 Z2224 108),Z5508,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3111 108),Z6338,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4164 u106 106),(R Z7194 u82 82),(R u15 Z529 15)⟩,⟨Z1412,(R Z5076 u22 22),Z1412,Z1412⟩,⟨(R (R Z2479 u40 40) u44 44),Z5752,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),Z6579,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z723,Z4327,(R Z7342 u92 92),Z723⟩,⟨(R u24 Z1624 24),Z5218,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u36 Z2667 36),(R Z6023 u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3491,Z6738,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R Z6913 u82 82),(R u1 Z38 1)⟩,⟨(R u24 Z981 24),Z4688,(R (R Z7683 u92 92) u118 118),(R u24 Z981 24)⟩,⟨Z2029,(R (R Z5401 u22 22) u106 106),Z2029,Z2029⟩,⟨Z2971,(R Z6200 u82 82),Z2971,Z2971⟩⟩,⟨⟨(R u102 Z292 102),Z3885,(R Z7109 u92 92),(R u102 Z292 102)⟩,⟨(R u24 Z1199 24),(R Z4835 u72 72),(R Z7840 u118 118),(R u24 Z1199 24)⟩,⟨Z2327,(R Z5637 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3164 127),Z6448,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4208,(R (R Z7235 u82 82) u92 92),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1482,Z5099,Z1482,Z1482⟩,⟨(R u113 Z2527 113),(R Z5844 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),Z6618,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4366,(R Z7431 u92 92),(R u79 Z748 79)⟩,⟨(R u36 Z1726 36),Z5256,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2705 49),(R Z6055 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3545,(R Z6761 u82 82),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R Z6979 u92 92),(R u1 Z91 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z4753 u72 72),Z7719,(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2121,(R Z5436 u106 106),Z2121,Z2121⟩,⟨(R u90 Z3009 90),(R Z6231 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z406,(R Z3992 u72 72),Z7131,Z406⟩,⟨Z1273,(R Z4858 u72 72),Z1273,Z1273⟩,⟨Z2355,(R Z5689 u106 106),Z2355,Z2355⟩,⟨Z3210,(R Z6492 u92 92),Z3210,Z3210⟩⟩,⟨⟨Z669,Z4247,(R (R Z7255 u82 82) u118 118),Z669⟩,⟨(R u90 Z1527 90),Z5146,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2544 49),Z5869,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3322,Z6672,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z787 79),Z4472,(R Z7486 u118 118),(R u79 Z787 79)⟩,⟨(R Z1815 u100 100),(R Z5297 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6095 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3586,(R Z6820 u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3823,Z7026,(R u36 Z154 36)⟩,⟨Z1070,(R Z4779 u72 72),Z7755,Z1070⟩,⟨Z2155,Z5461,Z2155,Z2155⟩,⟨(R u127 Z3062 127),(R Z6286 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,(R Z4038 u72 72),Z7160,Z459⟩,⟨Z1349,(R Z4902 u72 72),Z1349,Z1349⟩,⟨(R u102 Z2389 102),(R Z5734 u106 106),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3237 63),Z6546,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z706,(R Z4296 u22 22),(R Z7287 u82 82),Z706⟩,⟨(R u90 Z1544 90),(R Z5193 u22 22),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2610 49),(R Z5984 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R Z6710 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R Z888 u26 26),Z4540,Z7619,(R Z888 u26 26)⟩,⟨Z1897,(R Z5321 u22 22),Z1897,Z1897⟩,⟨(R u127 Z2847 127),(R Z6124 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3620,Z6852,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,Z6891,(R u65 Z25 65)⟩,⟨Z967,(R Z4652 u106 106),(R Z7657 u92 92),Z967⟩,⟨Z1993,(R Z5368 u22 22),Z1993,Z1993⟩,⟨(R u113 Z2940 113),Z6166,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,Z3873,Z7065,Z247⟩,⟨Z1174,(R Z4807 u72 72),Z7805,Z1174⟩,⟨Z2241,Z5596,Z2241,Z2241⟩,⟨(R u63 Z3125 63),Z6411,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4173,(R Z7217 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5082 u22 22),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5820 u106 106),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3261 127),Z6588,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4343 u106 106),Z7361,(R u15 Z730 15)⟩,⟨(R Z1656 u88 88),Z5235,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2682,Z6030,Z2682,Z2682⟩,⟨Z3498,Z6744,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,Z6922,(R u1 Z42 1)⟩,⟨Z985,Z4696,(R (R Z7687 u92 92) u118 118),Z985⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5408 u22 22),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2986,(R Z6210 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z308 15),Z3931,(R Z7115 u92 92),(R u15 Z308 15)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z4841 u72 72),Z7850,(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2339,Z5648,Z2339,Z2339⟩,⟨Z3177,(R Z6459 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),Z4224,(R Z7239 u82 82),(R u15 Z621 15)⟩,⟨Z1495,Z5116,Z1495,Z1495⟩,⟨(R u113 Z2531 113),(R Z5849 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),Z6626,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4438,Z7441,(R u79 Z752 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5262,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2719 49),Z6066,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,Z6776,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,Z6989,(R u65 Z115 65)⟩,⟨(R Z1045 u22 22),(R Z4763 u72 72),(R Z7730 u118 118),(R Z1045 u22 22)⟩,⟨(R Z2131 u106 106),Z5443,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3023 63),(R Z6246 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4004 u72 72),Z7136,(R u1 Z424 1)⟩,⟨(R u90 Z1321 90),(R (R Z4885 u72 72) u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2364,Z5699,Z2364,Z2364⟩,⟨Z3219,Z6503,Z3219,Z3219⟩⟩,⟨⟨Z688,(R Z4256 u22 22),(R Z7262 u82 82),Z688⟩,⟨(R u90 Z1532 90),(R Z5173 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2548 49),Z5954,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,(R Z6695 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z794 79),Z4490,(R Z7574 u92 92),(R u79 Z794 79)⟩,⟨(R u36 Z1828 36),Z5306,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2811 63),(R Z6102 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3593,(R Z6826 u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3831,(R Z7036 u118 118),(R u76 Z181 76)⟩,⟨Z1075,(R Z4783 u72 72),Z7763,Z1075⟩,⟨(R Z2162 u44 44),Z5484,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3075,Z6291,Z3075,Z3075⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4048 u72 72),(R Z7168 u118 118),(R (R Z482 u12 12) u26 26)⟩,⟨Z1366,Z5060,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5739,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),Z6555,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z710,(R Z4302 u22 22),(R Z7291 u82 82),Z710⟩,⟨Z1553,(R (R Z5201 u22 22) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2624 113),Z5995,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,(R Z6719 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z938,Z4547,Z7629,Z938⟩,⟨(R u102 Z1905 102),(R Z5326 u22 22),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2855,Z6132,Z2855,Z2855⟩,⟨Z3639,Z6859,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R Z6872 u118 118),(R u1 Z8 1)⟩,⟨Z949,(R Z4624 u106 106),(R Z7640 u92 92),Z949⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5349 u22 22),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u24 Z2874 24),Z6140,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u1 Z206 1),Z3849,(R Z7044 u82 82),(R u1 Z206 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z4791 u22 22) u72 72),(R Z7768 u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2211 u44 44),(R Z5493 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3096 u44 44),Z6310,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4138,(R (R Z7176 u82 82) u92 92),(R u90 (R u76 Z488 76) 90)⟩,⟨(R Z1389 u92 92),Z5068,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5744,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6563 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z716,(R Z4310 u22 22),Z7329,Z716⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5206 u22 22),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z6008,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,Z6727,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,Z6900,(R u65 Z30 65)⟩,⟨Z973,(R Z4664 u106 106),(R (R Z7665 u92 92) u118 118),Z973⟩,⟨(R u104 Z2004 104),(R Z5392 u22 22),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2953 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3878,(R Z7080 u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨Z1181,(R Z4812 u72 72),Z7814,Z1181⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z5605,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R u63 Z3140 63),Z6426,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4190 u22 22),(R Z7226 u82 82),(R u79 Z557 79)⟩,⟨Z1470,(R Z5087 u22 22),Z1470,Z1470⟩,⟨(R u49 Z2514 49),Z5828,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),Z6598,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4357,Z7396,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5244,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2694 u100 100),(R Z6036 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3519,(R (R Z6752 u82 82) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3745,(R Z6934 u92 92),(R u65 Z63 65)⟩,⟨Z990,Z4716,Z7694,Z990⟩,⟨Z2090,(R Z5413 u22 22),Z2090,Z2090⟩,⟨(R Z2991 u26 26),(R Z6221 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3978 u72 72),Z7120,(R u79 Z343 79)⟩,⟨(R Z1260 u26 26),(R Z4848 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2345,(R Z5656 u106 106),Z2345,Z2345⟩,⟨Z3195,(R Z6478 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),Z4236,(R (R Z7246 u82 82) u118 118),(R u79 Z647 79)⟩,⟨Z1503,Z5134,Z1503,Z1503⟩,⟨(R u113 Z2536 113),Z5857,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3300 127),Z6660,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4450,(R Z7459 u118 118),(R u15 Z760 15)⟩,⟨(R u36 Z1773 36),Z5267,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2745 113),Z6079,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3561,Z6809,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R Z6999 u118 118),(R u65 Z127 65)⟩,⟨Z1053,(R (R Z4768 u22 22) u72 72),(R Z7739 u118 118),Z1053⟩,⟨Z2142,Z5452,Z2142,Z2142⟩,⟨(R u127 Z3045 127),Z6262,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4020 u72 72),Z7144,(R u65 Z441 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z4891 u72 72),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u102 Z2376 102),Z5726,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3227 u118 118),(R Z6527 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z694,(R Z4270 u22 22),(R Z7269 u82 82),Z694⟩,⟨(R u90 Z1537 90),Z5179,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2570 113),(R Z5963 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3373,Z6700,Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4512,Z7593,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,Z5311,Z1871,Z1871⟩,⟨(R u63 Z2824 63),Z6108,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3604,Z6835,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3654,Z6880,(R u1 Z18 1)⟩,⟨Z953,Z4632,(R Z7648 u92 92),Z953⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5359 u22 22),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6154,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3860,(R Z7050 u82 82),(R u65 Z226 65)⟩,⟨(R u24 Z1130 24),(R (R Z4796 u22 22) u72 72),Z7791,(R u24 Z1130 24)⟩,⟨(R u108 Z2218 108),Z5505,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3105 108),Z6326,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z512,Z4148,(R (R Z7186 u82 82) u118 118),Z512⟩,⟨Z1399,Z5072,Z1399,Z1399⟩,⟨(R (R Z2476 u40 40) u44 44),Z5749,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),Z6568,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z720,Z4324,(R Z7335 u92 92),Z720⟩,⟨Z1606,Z5211,Z1606,Z1606⟩,⟨(R u36 Z2664 36),Z6018,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3467,(R Z6731 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3703,(R Z6907 u82 82),Z35⟩,⟨(R u24 Z977 24),Z4680,(R (R Z7676 u92 92) u118 118),(R u24 Z977 24)⟩,⟨(R u104 Z2010 104),(R (R Z5398 u22 22) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2961,(R Z6196 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u102 Z283 102),Z3882,Z7106,(R u102 Z283 102)⟩,⟨(R u24 Z1190 24),(R (R Z4831 u72 72) u106 106),Z7837,(R u24 Z1190 24)⟩,⟨Z2318,(R Z5634 u106 106),Z2318,Z2318⟩,⟨(R u127 Z3154 127),Z6439,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4196,(R (R Z7230 u82 82) u92 92),(R u76 Z602 76)⟩,⟨Z1479,Z5096,Z1479,Z1479⟩,⟨(R u49 Z2524 49),(R Z5839 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),Z6614,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4361,(R Z7424 u92 92),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5251 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2698 u100 100),Z6050,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3536,(R Z6756 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R Z6973 u92 92),(R u65 Z70 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4732,Z7702,(R (R Z1019 u82 82) u88 88)⟩,⟨Z2107,(R Z5417 u22 22),Z2107,Z2107⟩,⟨Z3002,(R (R Z6227 u82 82) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z3987 u22 22) u72 72),(R Z7126 u118 118),(R u24 Z356 24)⟩,⟨(R u90 Z1267 90),(R Z4855 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2351,Z5660,Z2351,Z2351⟩,⟨Z3200,(R (R Z6486 u92 92) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),Z4244,(R Z7251 u82 82),(R u79 Z658 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5143,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2541,Z5864,Z2541,Z2541⟩,⟨Z3319,(R Z6667 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z767 15),Z4464,Z7483,(R u15 Z767 15)⟩,⟨(R Z1812 u100 100),(R Z5294 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2774 u38 38),Z6090,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3581,Z6817,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z139,Z3814,Z7008,Z139⟩,⟨Z1063,(R Z4773 u72 72),Z7745,Z1063⟩,⟨Z2146,Z5458,Z2146,Z2146⟩,⟨(R u127 Z3056 127),Z6280,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4032 u72 72),(R Z7150 u118 118),(R u65 Z450 65)⟩,⟨Z1341,(R Z4899 u72 72),Z1341,Z1341⟩,⟨(R u102 Z2383 102),Z5731,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3233 63),Z6538,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z702,(R (R Z4286 u22 22) u106 106),(R Z7280 u82 82),Z702⟩,⟨Z1541,Z5187,Z1541,Z1541⟩,⟨(R u49 Z2597 49),Z5978,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,Z6706,Z3380,Z3380⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4532,Z7602,(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1893 u38 38),(R Z5316 u22 22),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2840 127),Z6120,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3616,Z6844,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R Z6884 u82 82),(R u65 Z22 65)⟩,⟨Z964,Z4644,(R Z7652 u92 92),Z964⟩,⟨Z1977,(R Z5365 u22 22),Z1977,Z1977⟩,⟨(R u49 Z2926 49),Z6159,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3864,Z7057,(R u65 Z238 65)⟩,⟨Z1155,(R Z4801 u72 72),Z7795,Z1155⟩,⟨(R u108 Z2225 108),Z5587,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3114 108),(R Z6342 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4166,(R Z7196 u82 82),(R u15 Z531 15)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z5077 u22 22),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z5817 u106 106),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3258 127),Z6580,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4328,Z7356,(R u15 Z726 15)⟩,⟨Z1629,Z5219,Z1629,Z1629⟩,⟨Z2669,Z6026,Z2669,Z2669⟩,⟨Z3493,Z6739,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R Z6914 u82 82),(R u1 Z39 1)⟩,⟨(R u24 Z982 24),Z4690,(R Z7684 u92 92),(R u24 Z982 24)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5402 u22 22) u106 106),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2976,(R Z6202 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u102 Z293 102),Z3886,(R Z7110 u92 92),(R u102 Z293 102)⟩,⟨(R u24 Z1200 24),(R Z4836 u72 72),Z7841,(R u24 Z1200 24)⟩,⟨Z2328,Z5640,Z2328,Z2328⟩,⟨(R u127 Z3165 127),(R Z6454 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4209,(R (R (R Z7236 u82 82) u92 92) u118 118),(R (R u76 Z612 76) u92 92)⟩,⟨Z1490,Z5100,Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R Z5846 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),Z6619,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4368,(R (R Z7432 u92 92) u118 118),(R u79 Z749 79)⟩,⟨(R u36 Z1727 36),Z5257,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u49 Z2706 49),Z6062,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3546,(R (R Z6762 u82 82) u118 118),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R (R Z6980 u92 92) u118 118),(R u1 Z92 1)⟩,⟨Z1023,(R Z4756 u72 72),Z7720,Z1023⟩,⟨Z2122,Z5439,Z2122,Z2122⟩,⟨(R Z3012 u106 106),(R Z6232 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3998 u72 72),Z7133,(R u1 Z408 1)⟩,⟨Z1280,(R Z4879 u72 72),Z1280,Z1280⟩,⟨Z2358,(R Z5690 u106 106),Z2358,Z2358⟩,⟨Z3213,Z6494,Z3213,Z3213⟩⟩,⟨⟨Z671,Z4248,(R Z7256 u82 82),Z671⟩,⟨Z1528,Z5147,Z1528,Z1528⟩,⟨(R u49 Z2545 49),Z5870,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3323,Z6690,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z788 79),Z4482,Z7487,(R u79 Z788 79)⟩,⟨Z1817,Z5300,Z1817,Z1817⟩,⟨(R (R Z2778 u22 22) u38 38),Z6098,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3587,(R Z6821 u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3828,(R Z7032 u118 118),(R u36 Z160 36)⟩,⟨Z1071,(R Z4780 u72 72),Z7756,Z1071⟩,⟨Z2156,Z5462,Z2156,Z2156⟩,⟨(R u127 Z3063 127),(R Z6287 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z466,(R Z4040 u72 72),(R Z7161 u118 118),Z466⟩,⟨Z1355,(R Z4903 u72 72),Z1355,Z1355⟩,⟨(R u102 Z2394 102),(R Z5735 u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3238 63),Z6547,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z707,(R Z4298 u22 22),(R (R Z7288 u82 82) u118 118),Z707⟩,⟨(R u90 Z1545 90),(R Z5195 u22 22),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2621 113),Z5990,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,(R Z6711 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z4542,Z7620,(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z1899 102),(R Z5323 u22 22),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2849 127),Z6127,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3632,(R Z6854 u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,Z6892,(R u65 Z26 65)⟩,⟨Z969,(R Z4656 u106 106),(R (R Z7658 u92 92) u118 118),Z969⟩,⟨(R Z1998 u40 40),(R Z5369 u22 22),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2943 113),Z6168,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z249,Z3874,Z7067,Z249⟩,⟨(R Z1176 u88 88),(R Z4808 u72 72),(R Z7806 u118 118),(R Z1176 u88 88)⟩,⟨(R u108 Z2274 108),Z5597,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3126 63),Z6412,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4176,(R Z7218 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1447,(R Z5083 u22 22),Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R Z5822 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),Z6590,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4344 u106 106),Z7374,(R u15 Z731 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5236,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2684,Z6031,Z2684,Z2684⟩,⟨Z3500,Z6745,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,Z6928,(R u1 Z43 1)⟩,⟨Z986,Z4700,Z7688,Z986⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),(R Z5409 u22 22),(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,⟨(R Z2987 u26 26),(R Z6211 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3946 u106 106),(R (R Z7116 u92 92) u118 118),(R u15 Z309 15)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z4842 u72 72) u106 106),(R Z7851 u118 118),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2340,Z5649,Z2340,Z2340⟩,⟨Z3182,(R Z6460 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z622 15),(R Z4225 u106 106),(R Z7240 u82 82),(R u15 Z622 15)⟩,⟨Z1496,(R Z5120 u106 106),Z1496,Z1496⟩,⟨(R u113 Z2532 113),(R Z5850 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),Z6627,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4440,Z7445,(R u79 Z753 79)⟩,⟨Z1765,Z5263,Z1765,Z1765⟩,⟨(R u113 Z2738 113),Z6067,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3555,(R Z6781 u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,Z6992,(R u65 Z116 65)⟩,⟨(R Z1046 u22 22),(R Z4764 u72 72),Z7731,(R Z1046 u22 22)⟩,⟨(R Z2133 u106 106),(R Z5447 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3024 63),Z6250,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4006 u72 72),Z7137,(R u1 Z426 1)⟩,⟨(R u90 Z1324 90),(R (R Z4886 u72 72) u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2367,Z5704,Z2367,Z2367⟩,⟨Z3222,Z6510,Z3222,Z3222⟩⟩,⟨⟨Z689,(R Z4264 u22 22),(R (R Z7263 u82 82) u118 118),Z689⟩,⟨(R u90 Z1533 90),(R Z5174 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2549 49),Z5955,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,(R Z6696 u118 118),Z3328,Z3328⟩⟩,⟨⟨Z811,Z4492,(R Z7575 u92 92),Z811⟩,⟨(R u36 Z1834 36),Z5307,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2814 63),(R Z6103 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3594,(R (R Z6827 u92 92) u118 118),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3842,(R Z7037 u82 82),(R (R Z190 u72 72) u100 100)⟩,⟨Z1110,(R (R Z4784 u22 22) u72 72),(R Z7764 u118 118),Z1110⟩,⟨Z2189,(R Z5488 u106 106),Z2189,Z2189⟩,⟨Z3086,Z6292,Z3086,Z3086⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4126 u22 22),Z7169,(R (R Z483 u12 12) u26 26)⟩,⟨Z1367,Z5061,Z1367,Z1367⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5740,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),Z6556,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z711,(R Z4303 u22 22),(R (R Z7292 u82 82) u118 118),Z711⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5202 u22 22),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z5998,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,Z6720,Z3420,Z3420⟩⟩,⟨⟨Z939,Z4548,Z7631,Z939⟩,⟨(R u102 Z1906 102),(R Z5341 u22 22),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2859,Z6135,Z2859,Z2859⟩,⟨Z3641,Z6860,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39587 ok39587)
